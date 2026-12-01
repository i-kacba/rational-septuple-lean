#!/usr/bin/env bash
# Compile a Lean file inside the pinned formal-conjectures project and print axioms of every
# theorem/lemma it declares. Local imports are built automatically (recursively): a module
# `A.B` is looked up as ROOT/lean/A/B.lean, then next to the importing file (<dir>/A/B.lean).
# Usage: check.sh FILE.lean
set -euo pipefail
FILE="$(realpath "$1")"
LEANROOT="$(realpath "$(dirname "$0")")"
FC="$(realpath "$LEANROOT/../../open-math-agents/.oma/formal-conjectures")"
export PATH="$HOME/.elan/bin:$PATH"
TMP="$(mktemp --suffix=.lean)"
MODS="$(mktemp -d)"
trap 'rm -rf "$TMP" "$MODS"' EXIT

is_external() {
  case "$1" in
    Mathlib|Mathlib.*|FormalConjectures|FormalConjectures.*|FormalConjecturesUtil|FormalConjecturesUtil.*|\
    FormalConjecturesForMathlib|FormalConjecturesForMathlib.*|Batteries|Batteries.*|Aesop|Aesop.*|Qq|Qq.*|\
    Std|Std.*|Lean|Lean.*|Init|Init.*|Plausible|Plausible.*|ProofWidgets|ProofWidgets.*|ImportGraph|ImportGraph.*|\
    LeanSearchClient|LeanSearchClient.*|Cli|Cli.*) return 0 ;;
  esac
  return 1
}
declare -A BUILT=()
build_module() {  # $1 = module name, $2 = directory of the importing file
  local mod="$1" from="$2" rel src base dep
  [ -n "${BUILT[$mod]:-}" ] && return 0
  rel="${mod//.//}.lean"
  if [ -f "$LEANROOT/$rel" ]; then src="$LEANROOT/$rel"; base="$LEANROOT"
  elif [ -f "$from/$rel" ]; then src="$from/$rel"; base="$from"
  else echo "check.sh: cannot find local module $mod" >&2; exit 1; fi
  for dep in $(grep -oP '^import \K\S+' "$src"); do
    is_external "$dep" || build_module "$dep" "$(dirname "$src")"
  done
  mkdir -p "$MODS/$(dirname "$rel")"
  (cd "$FC" && LEAN_PATH="$MODS${LEAN_PATH:+:$LEAN_PATH}" lake env lean --root="$base" -o "$MODS/${rel%.lean}.olean" "$src") \
    || { echo "check.sh: building local module $mod failed" >&2; exit 1; }
  BUILT[$mod]=1
}
for dep in $(grep -oP '^import \K\S+' "$FILE"); do
  is_external "$dep" || build_module "$dep" "$(dirname "$FILE")"
done
export LEAN_PATH="$MODS${LEAN_PATH:+:$LEAN_PATH}"

cat "$FILE" > "$TMP"
echo >> "$TMP"
# append #print axioms for each declared theorem/lemma (names qualified by the first namespace)
NS="$(grep -m1 -oP '^namespace \K\S+' "$FILE" || true)"
for n in $(grep -oP '^(theorem|lemma) \K[^ :({\[]+' "$FILE"); do
  if [ -n "$NS" ]; then echo "#print axioms $NS.$n" >> "$TMP"; else echo "#print axioms $n" >> "$TMP"; fi
done
cd "$FC"
if out="$(timeout 1800 lake env lean "$TMP" 2>&1)"; then status=0; else status=$?; fi
printf '%s\n' "$out"
if [ $status -ne 0 ]; then echo "CHECK: FAILED (lean exit $status)"; exit 1; fi
if printf '%s\n' "$out" | grep -qE "sorryAx|declaration uses 'sorry'"; then echo "CHECK: FAILED (sorry)"; exit 1; fi
bad="$(printf '%s\n' "$out" | grep -oP "depends on axioms: \[\K[^\]]*" | tr ',' '\n' | sed 's/ //g' | grep -vE '^(propext|Classical.choice|Quot.sound)$' | sort -u || true)"
if [ -n "$bad" ]; then echo "CHECK: FAILED (axioms: $bad)"; exit 1; fi
echo "CHECK: OK"

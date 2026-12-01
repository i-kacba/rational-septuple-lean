#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$src")
fc=$(realpath "$root/../open-math-agents/.oma/formal-conjectures")
modules=$(mktemp -d "$src/.lean-modules.XXXXXX")
trap 'rm -rf -- "$modules"' EXIT
mkdir "$modules/Septuple"
export PATH="$HOME/.elan/bin:$PATH"
cd "$fc"
for module in ReflectionStatements TwistedFour SignedScale TwistedNormalization; do
  lake env lean --root="$src" -o "$modules/$module.olean" "$src/$module.lean"
done
lake env lean --root="$root/lean" -o "$modules/Septuple/Reflection.olean" "$root/lean/Septuple/Reflection.lean"
export LEAN_PATH="$modules${LEAN_PATH:+:$LEAN_PATH}"
"$root/lean/check.sh" "$src/ReflectionProofs.lean"

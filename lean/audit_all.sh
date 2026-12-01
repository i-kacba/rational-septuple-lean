#!/usr/bin/env bash
# Re-check every Lean file of the attack with lean/check.sh; one line per file in lean/audit_all.tsv.
# Run from the work root (e.g. ./hl.sh run lean audit bash audit_all.sh  -> runs inside lean/).
cd "$(dirname "$0")/.." || exit 1
export PATH="$HOME/lts-septuple/cas/bin:$HOME/.elan/bin:$PATH"
export CHECK_CACHE="${CHECK_CACHE:-$HOME/lts-septuple/olean-cache}"
OUT=lean/audit_all.tsv
printf 'file\tdecls\tresult\n' > "$OUT"
find lean/Septuple lean/Disproof refl honest regconf -maxdepth 1 -name '*.lean' | sort | while read -r f; do
  n=$(grep -cE '^(private )?(theorem|lemma) ' "$f")
  r=$(timeout 3600 bash lean/check.sh "$f" 2>&1 | tail -1)
  printf '%s\t%s\t%s\n' "$f" "$n" "$r" >> "$OUT"
done
echo "AUDIT DONE" >> "$OUT"

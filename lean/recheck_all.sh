#!/usr/bin/env bash
# Re-check every Lean file of the attack; one line per file into lean/recheck.log
cd "$(dirname "$0")/.."
LOG=lean/recheck.log; : > "$LOG"
tot=0
for f in lean/Septuple/*.lean lean/Disproof/*.lean refl/*.lean honest/HonestFacts.lean; do
  n=$(grep -cE '^(theorem|lemma) ' "$f"); r=$(lean/check.sh "$f" 2>&1 | tail -1)
  tot=$((tot+n)); echo "$(date -u +%T) $f thms=$n $r" >> "$LOG"
done
echo "TOTAL theorems=$tot" >> "$LOG"

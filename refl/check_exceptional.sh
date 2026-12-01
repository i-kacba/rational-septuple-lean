#!/usr/bin/env bash
# Replay rows through the central checker, sharing the generated statements in two batches.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$src")
mods=$(mktemp -d "$src/.exceptional-check.XXXXXX")
trap 'rm -rf -- "$mods"' EXIT
export LEAN_NUM_THREADS=1
cp "$src/ExceptionalIdentities.lean" "$mods/ExceptionalIdentities.lean"
if (( $# == 0 )); then
  "$root/lean/check.sh" "$src/ExceptionalIdentities.lean" > "$src/exceptional_id_check.log"
  "$root/lean/check.sh" "$src/ExceptionalCharts.lean" > "$src/ExceptionalCharts.log"
  "$root/lean/check.sh" "$src/ExceptionalBoundary.lean" > "$src/ExceptionalBoundary.log"
  "$root/lean/check.sh" "$src/ExceptionalNear43.lean" > "$src/ExceptionalNear43.log"
  "$root/lean/check.sh" "$src/ExceptionalZero.lean" > "$src/ExceptionalZero.log"
  set -- "$src"/Exceptional{MirrorA,MirrorB,Four,Strong,Batch*,Multi*}.lean
fi
python - "$mods" "$@" <<'PY'
from pathlib import Path
import sys
destination=Path(sys.argv[1]);files=[Path(p) for p in sys.argv[2:]]
for j in range(2):
    selected=files[j::2]
    if not selected:continue
    body='import Septuple.C0Census\nimport ExceptionalIdentities\n\n'
    for p in selected:body+=p.read_text().split('import ExceptionalIdentities\n',1)[1]
    (destination/f'Rows{j}.lean').write_text(body)
PY
pids=()
for file in "$mods"/Rows*.lean; do
  "$root/lean/check.sh" "$file" > "$src/exceptional_$(basename "$file" .lean).log" &
  pids+=("$!")
done
result=0
for pid in "${pids[@]}"; do wait "$pid" || result=1; done
exit "$result"

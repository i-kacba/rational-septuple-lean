#!/usr/bin/env bash
# Build lean/Septuple/<Name>.lean = verbatim TorsionSpec header + proofs + `end TorsionSpec`, then check it.
set -euo pipefail
cd "$(dirname "$0")/../.."
name="$1"
out="lean/Septuple/$name.lean"
{ cat lean/torsion_work/spec_header.lean; echo; cat "lean/torsion_work/$name.proofs.lean"; echo; echo "end TorsionSpec"; } > "$out"
taskset -c 0-2 lean/check.sh "$out"

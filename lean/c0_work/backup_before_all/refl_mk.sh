#!/usr/bin/env bash
# Build lean/Septuple/<Name>.lean = header + <Name>.proofs.lean + `end ReflectionStatements`, then check it.
set -euo pipefail
cd "$(dirname "$0")/../.."
name="$1"
out="lean/Septuple/$name.lean"
{ cat lean/refl_work/header.lean; echo; cat "lean/refl_work/$name.proofs.lean"; echo; echo "end ReflectionStatements"; } > "$out"
taskset -c 0-2 lean/check.sh "$out"

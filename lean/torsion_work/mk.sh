#!/usr/bin/env bash
# Build lean/Septuple/<Name>.lean = `import Septuple.TorsionSpec` (the report's definitions, verbatim, in
# lean/Septuple/TorsionSpec.lean) + `namespace TorsionSpec` + <Name>.proofs.lean + `end TorsionSpec`, then check it.
set -euo pipefail
cd "$(dirname "$0")/../.."
name="$1"
out="lean/Septuple/$name.lean"
{ echo 'import Septuple.TorsionSpec'; echo; echo 'namespace TorsionSpec'; echo; echo 'open DiophantineTuple'; echo
  cat "lean/torsion_work/$name.proofs.lean"; echo; echo "end TorsionSpec"; } > "$out"
taskset -c 0-2 lean/check.sh "$out"

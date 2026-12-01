#!/bin/sh
set -eu
py=../venv/bin/python
mkdir -p results
"$py" dkp_descent.py 0 1 2 01 02 12 > results/dkp_verified.hl.log
"$py" -c 'from cypari2 import Pari; p=Pari(); x=p("x"); print(p.hyperellratpoints(3*x*(9*x**4+106*x**3+225*x**2-432*x+864),200000))' > results/dkp_points.log
"$py" paper122_control.py > results/paper122_control.log
./paper122 paper122.control.mod paper122.control.hits 1 0 >> results/paper122_control.log
rg '^0 0 2$' paper122.control.hits >> results/paper122_control.log
"$py" paper122_replay.py interp.hits > results/paper122_exact.log
cp interp.hl.log results/paper122_screen.log
cp enumfixed.hl.log verify.hl.log corrections.hl.log results/
cp random1.fixed.summary.json results/
"$py" validate_known.py random1.fixed.jsonl > results/known_validation.log

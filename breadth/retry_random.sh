#!/bin/sh
set -eu
py=../venv/bin/python
export PYTHONPATH=deps
"$py" pilot.py triples500_fixed.txt ids random1.retry2.jsonl --ids random1.retry.ids --workers 1 --effort 4 --timeout 12
"$py" samples.py random1 random1cert.jsonl random1.extra.jsonl random1.retry.jsonl random1.retry2.jsonl
"$py" summary.py random1.fixed.jsonl
"$py" validate_known.py random1.fixed.jsonl > results/known_validation.log
cp random1.fixed.summary.json results/

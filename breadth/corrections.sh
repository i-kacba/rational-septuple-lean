#!/bin/sh
set -eu
export PYTHONPATH=deps
py=../venv/bin/python
for label in random1 first10
do
    "$py" pilot.py triples500_fixed.txt ids "$label.extra.jsonl" --ids "$label.extra.ids" --workers 1
done
"$py" samples.py random1 random1cert.jsonl random1.extra.jsonl
"$py" pilot.py triples500_fixed.txt ids random1.retry.jsonl --ids random1.retry.ids --workers 1 --effort 2 --timeout 5
"$py" samples.py random1 random1cert.jsonl random1.extra.jsonl random1.retry.jsonl
"$py" summary.py random1.fixed.jsonl

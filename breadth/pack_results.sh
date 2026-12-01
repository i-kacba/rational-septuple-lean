#!/bin/sh
set -eu
py=../venv/bin/python
mkdir -p results
"$py" summary.py random1.fixed.jsonl first10.fixed.jsonl > results/breadth_summary.log
"$py" validate_known.py random1.fixed.jsonl first10.fixed.jsonl > results/known_validation.log
"$py" witnesses.py results/new_witnesses.json random1.fixed.summary.json first10.fixed.summary.json > results/new_witnesses.log
"$py" paper122_control.py > results/paper122_control.log
./paper122 paper122.control.mod paper122.control.hits 1 0 >> results/paper122_control.log
rg '^0 0 2$' paper122.control.hits >> results/paper122_control.log
cp random1.fixed.summary.json first10.fixed.summary.json results/
cp random1cert.hl.log first10.hl.log first10_follow.hl.log random_retry.hl.log results/
cp dkpd2.hl.log dkplower2.hl.log results/
cp random1.retry.ids first10.retry.ids results/
gzip -c random1.fixed.jsonl > results/random1.fixed.jsonl.gz
gzip -c first10.fixed.jsonl > results/first10.fixed.jsonl.gz

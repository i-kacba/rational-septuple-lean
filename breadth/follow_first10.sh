#!/bin/sh
set -eu
py=../venv/bin/python
export PYTHONPATH=deps
first_pid=$(cat first10.hl.pid)
deadline=$(( $(date +%s) + 3600 ))
while kill -0 "$first_pid" 2>/dev/null
do
    [ "$(date +%s)" -lt "$deadline" ]
    sleep 5
done
"$py" samples.py first10 first10.jsonl first10.extra.jsonl
"$py" pilot.py triples500_fixed.txt ids first10.retry.jsonl --ids first10.retry.ids --workers 5 --effort 2 --timeout 5
cp first10.retry.ids first10.retry1.ids
"$py" samples.py first10 first10.jsonl first10.extra.jsonl first10.retry.jsonl
"$py" pilot.py triples500_fixed.txt ids first10.retry2.jsonl --ids first10.retry.ids --workers 5 --effort 4 --timeout 12
"$py" samples.py first10 first10.jsonl first10.extra.jsonl first10.retry.jsonl first10.retry2.jsonl
"$py" summary.py first10.fixed.jsonl

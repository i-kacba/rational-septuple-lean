#!/usr/bin/env bash
cd "$(dirname "$0")"
for t in 0 1 2; do timeout 3600 ../venv/bin/python ufibre.py 200 30000 3 $t uf_200big_$t.txt > log_uf_200big_$t.txt 2>&1 & done
wait
for t in 0 1 2; do timeout 3600 ../venv/bin/python ufibre.py 2200 3000 3 $t uf_2200_$t.txt 1500 > log_uf_2200_$t.txt 2>&1 & done
wait
echo done > phase3.done

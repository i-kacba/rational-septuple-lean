#!/usr/bin/env bash
# waits for the H=10^4 box sieve, then runs the u-fibre search and the 3-of-4 near-miss sieve (3 procs each)
cd "$(dirname "$0")"
until [ "$(grep -l '^DONE' log_regsieve_10000_0.txt log_regsieve_10000_1.txt log_regsieve_10000_2.txt 2>/dev/null | wc -l)" -ge 3 ]; do sleep 20; done
for t in 0 1 2; do timeout 7200 ../venv/bin/python ufibre.py 1500 3000 3 $t uf_1500_$t.txt > log_uf_1500_$t.txt 2>&1 & done
wait
for t in 0 1 2; do timeout 7200 ./nearmiss 1200 3 $t 3 > nm_1200_$t.txt 2> log_nm_1200_$t.txt & done
wait
echo PHASE2DONE > phase2.done

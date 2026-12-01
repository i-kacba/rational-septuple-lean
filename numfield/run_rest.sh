#!/bin/sh
# Remaining work (compute-host, <= 4 processes): 3 killed rows (fast fallback), big-row eliminants, Row I deeper search.
xargs -P 2 -n 1 ./one_row.sh < keys_retry.txt > logs/retry.log 2>&1 &
timeout 5400 ../venv/bin/python -W ignore big_rows_eliminant.py 455,560,586,602,612 455,560,586,605,612 455,560,581,602,614 455,560,581,601,615 455,560,586,589,611 455,560,586,603,611 455,560,586,608,611 > logs/big_rows.log 2>&1 &
timeout 5400 ../venv/bin/python -W ignore galois_stable_I.py 1200 > logs/rowI_1200.log 2>&1 &
wait
echo RESTDONE

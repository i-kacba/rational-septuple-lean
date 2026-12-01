#!/bin/sh
# Extract + analyze one five-mark mirror row: ./one_row.sh KEY  (KEY like 455,560,562,564,578)
k="$1"; f="rows/row_$(echo "$k" | tr , _).json"
PY=../venv/bin/python
[ -f "$f" ] || timeout 5400 $PY -W ignore extract.py "$k" 5000 rows > "logs/extract_$k.log" 2>&1
[ -f "$f" ] && timeout 7200 $PY -W ignore analyze.py "$f" > "logs/analyze_$k.log" 2>&1
echo "DONE $k $?"

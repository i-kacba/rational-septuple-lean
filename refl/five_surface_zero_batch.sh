#!/bin/sh
set -eu
for n do
  case $n in
    1) log=surface-zero-row1.hl.log ;;
    7) log=surface-zero-row7.hl.log ;;
    *) log=surface-zero-audit$((n%3)).hl.log ;;
  esac
  timeout 110 ../venv/bin/python -u five_surface_zero_genus.py "$n" "$log" || echo "unfinished row index $n"
done

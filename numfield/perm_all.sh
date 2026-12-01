#!/bin/sh
# Run galois_perm.py on every analyzed row lacking a _perm.json (sequential, 1 core).
for f in rows/*_orbits.json; do
  r="${f%_orbits.json}.json"; o="${f%_orbits.json}_perm.json"
  [ -f "$o" ] && continue
  timeout 1800 ../venv/bin/python -W ignore galois_perm.py "$r" > "logs/perm_$(basename "$r" .json).log" 2>&1
  echo "PERM $r $?"
done
echo PERMDONE

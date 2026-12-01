#!/bin/sh
# Run one_row.sh over keys.txt with 4 workers (compute-host).
xargs -P 4 -n 1 ./one_row.sh < "${1:-keys.txt}"
echo ALLDONE

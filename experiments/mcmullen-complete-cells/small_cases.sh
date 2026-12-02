#!/bin/sh
# small_cases.sh SECONDS: runs both walks for SECONDS on each small case and prints the fewest
# complete cells each one reached (the first rows of the table in README.md).
set -e
cd "$(dirname "$0")"
seconds=${1:-60}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -O2 -o "$tmp/om_walk" om_walk.c -lm
cc -O3 -march=native -o "$tmp/matrix_walk" matrix_walk.c -lm
for case in "5 3" "6 3" "7 4" "8 4" "9 5" "10 5" "13 6"; do
  set -- $case
  python3 gen_matrix.py $1 $2 1 > "$tmp/start"
  "$tmp/om_walk" "$tmp/start" $seconds 1 > "$tmp/om.out" || true
  "$tmp/matrix_walk" "$tmp/start" $seconds 1 2000000 0.1 1.0 0.05 200 - 30 > "$tmp/matrix.out" || true
  echo "$1 elements, rank $2: oriented matroids: $(grep -a 'FOUND\|not found' "$tmp/om.out" | cut -d';' -f1 | cut -d, -f1); real matrices: $(grep -a 'FOUND\|not found' "$tmp/matrix.out" | cut -d, -f1)"
done

#!/bin/sh
# Parallel randomized-restart driver.
# Usage: drive.sh n u node_budget nseeds tag
# Launches seeds 1..nseeds with up to 16 concurrent workers via xargs.
# A found solution lands in results/<tag>_sol_<seed>.txt; logs in results/<tag>_<seed>.log
set -u
n="$1"; u="$2"; budget="$3"; nseeds="$4"; tag="$5"
cd "$(dirname "$0")"
mkdir -p results
seq 1 "$nseeds" | xargs -P 16 -I{} sh -c '
  seed={}
  out="results/'"$tag"'_sol_${seed}.txt"
  if ls results/'"$tag"'_sol_*.txt >/dev/null 2>&1; then exit 0; fi
  ${BIN:-./search} '"$n"' '"$u"' "$seed" '"$budget"' "$out" > "results/'"$tag"'_${seed}.log" 2>&1
  echo "seed $seed exit $?"
'
echo "driver done for $tag"
ls results/${tag}_sol_*.txt 2>/dev/null || echo "no solution for $tag"

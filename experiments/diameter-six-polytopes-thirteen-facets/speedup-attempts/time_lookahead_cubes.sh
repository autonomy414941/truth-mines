#!/bin/bash
# Timing test for cube-and-conquer: solve CNF once for each cube of CUBES, a cube file from
# march_cu ("a l1 l2 ... 0" lines), with the cube's literals added as unit clauses, JOBS at a time;
# then solve CNF plus the negation of every cube as one clause each. If all of these formulas are
# unsatisfiable, so is CNF: a model of CNF satisfies some cube or falsifies every cube.
# No proofs are written; this only measures. Writes "cube result milliseconds" lines to OUT/times
# and prints the total, the longest cube and the time of the last formula.
# Usage: time_lookahead_cubes.sh CNF CUBES JOBS OUT (needs cadical on PATH)
# The cubes were made with march_cu from https://github.com/marijnheule/CnC at commit 705b60c,
# built with -fcommon, as: march_cu CNF -d 8 -o CUBES
set -u
cnf=$1; cubes=$2; jobs=$3; out=$4
mkdir -p "$out"; : > "$out/times"
read -r _ nv nc < <(grep -m1 '^p cnf' "$cnf" | cut -d' ' -f2-)
one() {
  i=$1; shift
  f=$out/cube$i.cnf
  { echo "p cnf $nv $((nc + $#))"; grep -v '^[pc]' "$cnf"; for l in "$@"; do echo "$l 0"; done; } > "$f"
  s=$(date +%s%N); nice -n 19 cadical -q "$f" > /dev/null 2>&1; r=$?; e=$(date +%s%N)
  echo "$i $r $(( (e - s) / 1000000 ))" >> "$out/times"; rm -f "$f"
}
export -f one; export cnf out nv nc
grep '^a ' "$cubes" | sed 's/^a //; s/ 0$//' | awk '{print NR, $0}' | xargs -P "$jobs" -L 1 bash -c 'one "$@"' _
m=$(grep -c '^a ' "$cubes")
{ echo "p cnf $nv $((nc + m))"; grep -v '^[pc]' "$cnf"
  grep '^a ' "$cubes" | sed 's/^a //; s/ 0$//' | awk '{s = ""; for (j = 1; j <= NF; j++) s = s (-$j) " "; print s "0"}'
} > "$out/cover.cnf"
s=$(date +%s%N); nice -n 19 cadical -q "$out/cover.cnf" > /dev/null 2>&1; r=$?; e=$(date +%s%N)
echo "cover $r $(( (e - s) / 1000000 ))" >> "$out/times"; rm -f "$out/cover.cnf"
awk '$1 != "cover" {n++; t += $3; if ($3 > m) m = $3; r[$2]++} $1 == "cover" {c = $2 " " $3 / 1000 " s"}
     END {printf "cubes %d, total %.0f s, longest %.0f s, exit codes", n, t / 1000, m / 1000
          for (k in r) printf " %s:%d", k, r[k]; print "; all cubes negated: exit " c}' "$out/times"

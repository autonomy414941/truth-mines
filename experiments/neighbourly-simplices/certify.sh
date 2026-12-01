#!/bin/bash
# Re-derive T3 <= 5 and T4 <= 10, in this order: the second step uses the
# first bound as the side bound.  Every cube that counting does not exclude
# is solved by CaDiCaL, and its LRAT proof is checked by lrat-check while it
# streams, so no proof is stored.
#
#   CADICAL=/path/to/cadical LRAT_CHECK=/path/to/lrat-check ./certify.sh [workdir]
#
# Each output line is a cube and either the reason it is excluded, or the
# solver answer and 1 if lrat-check printed VERIFIED.
set -u
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-certify-work}
mkdir -p "$work" && cd "$work" || exit 1

solve() {
  rm -f "$1.fifo" && mkfifo "$1.fifo"
  "$LRAT_CHECK" "$1.cnf" < "$1.fifo" > "$1-lratcheck.log" 2>&1 &
  "$CADICAL" --lrat=true --binary=false "$1.cnf" "$1.fifo" > "$1-cadical.log" 2>&1
  wait
  rm -f "$1.fifo"
  echo "$1 $(grep '^s ' "$1-cadical.log" | cut -d' ' -f2) $(grep -c '^c VERIFIED' "$1-lratcheck.log")"
}

# k, number of words, bound on the sides (the previous T)
for spec in "3 6 2" "4 11 5"; do
  set -- $spec
  python3 "$here/cube_bounds.py" "$1" "$2" "$3" | while read -r a b N reason; do
    name="k$1-R$2-$a-$b"
    if [ "$N" = excluded ]; then
      echo "$name excluded by $reason"
      continue
    fi
    python3 "$here/largest_column_cubes.py" "$1" "$2" "$N" "$a" "$b" --no-triangle --side-max "$3" \
      --dimacs "$name.cnf" > /dev/null && solve "$name"
  done
done

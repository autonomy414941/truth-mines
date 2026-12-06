#!/bin/bash
# Re-derive T3 <= 5 and T4 <= 10, in this order: the second step uses the
# first bound as the side bound.  Every cube that counting does not exclude
# is solved by CaDiCaL, and its LRAT proof is checked by the formally verified
# cake_lpr checker before removing the temporary proof file.
#
#   CADICAL=/path/to/cadical CAKE_LPR=/path/to/cake_lpr ./certify.sh [workdir]
#
# Each output line is a cube and either the reason it is excluded, or the
# solver answer and 1 if cake_lpr printed "s VERIFIED UNSAT".  The exit status
# is 1 unless every non-excluded cube is unsatisfiable with a verified proof.
set -u
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-certify-work}
PYTHON=${PYTHON:-python3}
CADICAL=${CADICAL:-cadical}
CAKE_LPR=${CAKE_LPR:-cake_lpr}
mkdir -p "$work" && cd "$work" || exit 1

failed=0

solve() {
  rm -f "$1.lrat"
  "$CADICAL" --lrat=true --binary=false "$1.cnf" "$1.lrat" > "$1-cadical.log" 2>&1
  "$CAKE_LPR" "$1.cnf" "$1.lrat" > "$1-cake_lpr.log" 2>&1
  rm -f "$1.lrat"
  answer=$(grep -m1 '^s ' "$1-cadical.log" | cut -d' ' -f2)
  verified=$(tr '\r' '\n' < "$1-cake_lpr.log" | grep -cx 's VERIFIED UNSAT')
  echo "$1 $answer $verified"
  [ "$answer" = UNSATISFIABLE ] && [ "$verified" = 1 ] || failed=1
}

# k, number of words, bound on the sides (the previous T)
for spec in "3 6 2" "4 11 5"; do
  set -- $spec
  bounds=$("$PYTHON" "$here/cube_bounds.py" "$1" "$2" "$3") || exit 1
  while read -r a b N reason; do
    [ -n "${a:-}" ] || continue
    name="k$1-R$2-$a-$b"
    if [ "$N" = excluded ]; then
      echo "$name excluded by $reason"
      continue
    fi
    if "$PYTHON" "$here/largest_column_cubes.py" "$1" "$2" "$N" "$a" "$b" --no-triangle --side-max "$3" \
      --dimacs "$name.cnf" > /dev/null; then
      solve "$name"
    else
      echo "$name failed to generate CNF"
      failed=1
    fi
  done <<< "$bounds"
done
exit "$failed"

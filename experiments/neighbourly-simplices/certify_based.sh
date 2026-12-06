#!/bin/bash
# Re-derive b4 <= 9: write the chirotope formula of each of the 66 ten-word codes in
# ten-word-codes.txt, solve it with CaDiCaL, and check the LRAT proof with the formally
# verified cake_lpr checker before removing the temporary proof file.  Each output line
# is a code, the solver answer, 1 if cake_lpr printed "s VERIFIED UNSAT", and the
# SHA-256 prefix of the CNF.  The exit status is 1 unless every formula is unsatisfiable
# with a verified proof.
#
#   CADICAL=/path/to/cadical CAKE_LPR=/path/to/cake_lpr ./certify_based.sh [workdir]
set -u
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-certify-based-work}
PYTHON=${PYTHON:-python3}
CADICAL=${CADICAL:-cadical}
CAKE_LPR=${CAKE_LPR:-cake_lpr}
mkdir -p "$work" && cd "$work" || exit 1
"$PYTHON" "$here/based_family_chirotope.py" "$here/ten-word-codes.txt" --dimacs . > /dev/null || exit 1
failed=0
for cnf in code-*.cnf; do
  name=${cnf%.cnf}
  rm -f "$name.lrat"
  "$CADICAL" --lrat=true --binary=false "$cnf" "$name.lrat" > "$name-cadical.log" 2>&1
  "$CAKE_LPR" "$cnf" "$name.lrat" > "$name-cake_lpr.log" 2>&1
  rm -f "$name.lrat"
  answer=$(grep -m1 '^s ' "$name-cadical.log" | cut -d' ' -f2)
  verified=$(tr '\r' '\n' < "$name-cake_lpr.log" | grep -cx 's VERIFIED UNSAT')
  echo "$name $answer $verified $(sha256sum "$cnf" | cut -c1-16)"
  [ "$answer" = UNSATISFIABLE ] && [ "$verified" = 1 ] || failed=1
done
exit "$failed"

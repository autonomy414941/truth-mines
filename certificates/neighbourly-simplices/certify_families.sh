#!/bin/bash
# Re-derive that the tree code C_5, the SAT-found 21-word code and the four-word obstruction
# are the codes of no neighbourly family of 4-simplices in R^4.  For each code,
# family_chirotope.py adds Grassmann-Pluecker relations until the formula is unsatisfiable and
# writes the refuted clauses; CaDiCaL refutes them again and the formally verified cake_lpr
# checker verifies the LRAT proof before removing the temporary proof file.  Each output line
# is a code, the solver answer, 1 if cake_lpr printed "s VERIFIED UNSAT", and the SHA-256
# prefix of the CNF.  The exit status is 1 unless every formula is unsatisfiable with a
# verified proof.
#
#   CADICAL=/path/to/cadical CAKE_LPR=/path/to/cake_lpr ./certify_families.sh [workdir]
set -u
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-certify-families-work}
PYTHON=${PYTHON:-python3}
CADICAL=${CADICAL:-cadical}
CAKE_LPR=${CAKE_LPR:-cake_lpr}
mkdir -p "$work" && cd "$work" || exit 1
"$PYTHON" "$here/tree_code.py" 5 > tree-code-21.txt || exit 1
cp "$here/sat-found-21-word-code.txt" "$here/four-word-obstruction-code.txt" .
failed=0
for code in tree-code-21 sat-found-21-word-code four-word-obstruction-code; do
  rm -f "$code.cnf" "$code.lrat"
  "$PYTHON" "$here/family_chirotope.py" "$code.txt" --dimacs "$code.cnf" > "$code-rounds.log" || exit 1
  if ! grep -q ': UNSAT$' "$code-rounds.log" || [ ! -s "$code.cnf" ]; then
    echo "$code was not refuted"
    failed=1
    continue
  fi
  "$CADICAL" --lrat=true --binary=false "$code.cnf" "$code.lrat" > "$code-cadical.log" 2>&1
  "$CAKE_LPR" "$code.cnf" "$code.lrat" > "$code-cake_lpr.log" 2>&1
  rm -f "$code.lrat"
  answer=$(grep -m1 '^s ' "$code-cadical.log" | cut -d' ' -f2)
  verified=$(tr '\r' '\n' < "$code-cake_lpr.log" | grep -cx 's VERIFIED UNSAT')
  echo "$code $answer $verified $(sha256sum "$code.cnf" | cut -c1-16)"
  [ "$answer" = UNSATISFIABLE ] && [ "$verified" = 1 ] || failed=1
done
exit "$failed"

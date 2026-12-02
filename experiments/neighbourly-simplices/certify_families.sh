#!/bin/bash
# Re-derive that the tree code C_5, the SAT-found 21-word code and the four-word obstruction
# are the codes of no neighbourly family of 4-simplices in R^4.  For each code,
# family_chirotope.py adds Grassmann-Pluecker relations until the formula is unsatisfiable and
# writes the refuted clauses; CaDiCaL refutes them again and lrat-check checks the LRAT proof
# while it streams.  Each output line is a code, the solver answer, 1 if lrat-check printed
# VERIFIED, and the SHA-256 prefix of the CNF.  The exit status is 1 unless every formula is
# unsatisfiable with a verified proof.
#
#   CADICAL=/path/to/cadical LRAT_CHECK=/path/to/lrat-check ./certify_families.sh [workdir]
set -u
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-certify-families-work}
mkdir -p "$work" && cd "$work" || exit 1
python3 "$here/tree_code.py" 5 > tree-code-21.txt || exit 1
cp "$here/sat-found-21-word-code.txt" "$here/four-word-obstruction-code.txt" .
failed=0
for code in tree-code-21 sat-found-21-word-code four-word-obstruction-code; do
  rm -f "$code.cnf"
  python3 "$here/family_chirotope.py" "$code.txt" --dimacs "$code.cnf" > "$code-rounds.log" || exit 1
  if ! grep -q ': UNSAT$' "$code-rounds.log" || [ ! -s "$code.cnf" ]; then
    echo "$code was not refuted"
    failed=1
    continue
  fi
  rm -f "$code.fifo" && mkfifo "$code.fifo"
  "$LRAT_CHECK" "$code.cnf" < "$code.fifo" > "$code-lratcheck.log" 2>&1 &
  "$CADICAL" --lrat=true --binary=false "$code.cnf" "$code.fifo" > "$code-cadical.log" 2>&1
  wait
  rm -f "$code.fifo"
  answer=$(grep '^s ' "$code-cadical.log" | cut -d' ' -f2)
  verified=$(tr '\r' '\n' < "$code-lratcheck.log" | grep -c '^c VERIFIED')
  echo "$code $answer $verified $(sha256sum "$code.cnf" | cut -c1-16)"
  [ "$answer" = UNSATISFIABLE ] && [ "$verified" = 1 ] || failed=1
done
exit "$failed"

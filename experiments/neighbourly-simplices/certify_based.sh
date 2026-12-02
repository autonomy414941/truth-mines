#!/bin/bash
# Re-derive b4 <= 9: write the chirotope formula of each of the 66 ten-word codes in
# ten-word-codes.txt, solve it with CaDiCaL, and check the LRAT proof with lrat-check while it
# streams.  Each output line is a code, the solver answer, 1 if lrat-check printed VERIFIED,
# and the SHA-256 prefix of the CNF.  The exit status is 1 unless every formula is
# unsatisfiable with a verified proof.
#
#   CADICAL=/path/to/cadical LRAT_CHECK=/path/to/lrat-check ./certify_based.sh [workdir]
set -u
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-certify-based-work}
mkdir -p "$work" && cd "$work" || exit 1
python3 "$here/based_family_chirotope.py" "$here/ten-word-codes.txt" --dimacs . > /dev/null || exit 1
failed=0
for cnf in code-*.cnf; do
  name=${cnf%.cnf}
  rm -f "$name.fifo" && mkfifo "$name.fifo"
  "$LRAT_CHECK" "$cnf" < "$name.fifo" > "$name-lratcheck.log" 2>&1 &
  "$CADICAL" --lrat=true --binary=false "$cnf" "$name.fifo" > "$name-cadical.log" 2>&1
  wait
  rm -f "$name.fifo"
  answer=$(grep '^s ' "$name-cadical.log" | cut -d' ' -f2)
  verified=$(tr '\r' '\n' < "$name-lratcheck.log" | grep -c '^c VERIFIED')
  echo "$name $answer $verified $(sha256sum "$cnf" | cut -c1-16)"
  [ "$answer" = UNSATISFIABLE ] && [ "$verified" = 1 ] || failed=1
done
exit "$failed"

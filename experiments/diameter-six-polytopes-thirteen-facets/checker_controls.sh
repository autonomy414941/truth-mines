#!/bin/bash
# Positive and negative controls for the solver and the proof checker, on type 10 of (6,12,7).
# cake_lpr must accept CaDiCaL's proof, reject four corrupted versions of it and two empty-clause
# proofs for a satisfiable formula; CaDiCaL must find the formula satisfiable, with a model that
# satisfies every clause, once its final clause (P_k not within distance k - 1) is removed.
# Needs python3, cadical and cake_lpr on PATH. Runs in about a minute.
set -u
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
failures=0
fail() { echo "FAIL $1"; failures=$((failures + 1)); }
# verdict NAME EXPECTED CNF PROOF: EXPECTED is accept (stdout exactly "s VERIFIED UNSAT", exit 0,
# nothing on stderr) or reject (anything else, a crash included)
verdict() {
  cake_lpr "$3" "$4" > out.txt 2> err.txt
  rc=$?
  if printf 's VERIFIED UNSAT\n' | cmp -s - out.txt && [ $rc -eq 0 ] && [ ! -s err.txt ]; then
    got=accept
  else
    got=reject
  fi
  if [ "$got" = "$2" ]; then echo "ok   $1: $got"; else fail "$1: $got"; fi
}
changed() {  # changed ORIGINAL COPY NAME: a control is void if its corruption changed nothing
  if cmp -s "$1" "$2"; then fail "$3: the corrupted file equals the original"; return 1; fi
}
cd "$tmp"
python3 -E -B "$here/encode_path.py" 6 12 7 "$(sed -n 10p "$here/paths/d6-n12-k7.txt")" f.cnf
cadical -q --lrat=true --binary=false f.cnf f.lrat > /dev/null
[ $? -eq 20 ] || { echo "FAIL solver did not report unsatisfiable"; exit 1; }
verdict "proof as written" accept f.cnf f.lrat
head -n -1 f.lrat > cut.lrat
changed f.lrat cut.lrat "last line removed" && verdict "last line removed" reject f.cnf cut.lrat
last=$(tail -1 f.lrat)
# the last line must derive the empty clause ("ID 0 hints 0") from at least two hints
if echo "$last" | awk '{exit !($2 == "0" && NF >= 5 && $NF == "0")}'; then
  { head -n -1 f.lrat; echo "$last" | awk '{print $1, 0, $3, 0}'; } > hint.lrat
  changed f.lrat hint.lrat "empty clause with only its first hint" &&
    verdict "empty clause with only its first hint" reject f.cnf hint.lrat
else
  fail "the proof does not end with an empty clause derived from at least two hints"
fi
line=$(awk '$2 != "d" && $2 != "0" {c++; if (c == 1000) {print NR; exit}}' f.lrat)
awk -v L="$line" 'NR == L {$2 = -$2} {print}' f.lrat > flip.lrat
changed f.lrat flip.lrat "a literal of a derived clause negated" &&
  verdict "a literal of a derived clause negated" reject f.cnf flip.lrat
m=$(head -1 f.cnf | cut -d" " -f4)
h=$(awk -v M="$m" '$2 != "d" {s = 0; for (i = 2; i <= NF; i++) {
      if ($i == 0) {s = 1; continue} if (s && $i > 0 && $i <= M) {print $i; exit}}}' f.lrat)
awk -v H="$h" 'NR == H + 1 {$1 = -$1} {print}' f.cnf > flip.cnf
changed f.cnf flip.cnf "a literal of a used input clause negated" &&
  verdict "a literal of a used input clause negated" reject flip.cnf f.lrat
printf 'p cnf 1 1\n1 0\n' > sat.cnf
printf '2 0 1 0\n' > p1.lrat
printf '2 0 0\n' > p2.lrat
verdict "satisfiable formula, empty clause with a hint" reject sat.cnf p1.lrat
verdict "satisfiable formula, empty clause without hints" reject sat.cnf p2.lrat
n=$(head -1 f.cnf | cut -d" " -f4)
{ echo "p cnf $(head -1 f.cnf | cut -d" " -f3) $((n - 1))"; sed -n "2,${n}p" f.cnf; } > open.cnf
cadical -q open.cnf > model.txt
rc=$?
# the model the solver prints must satisfy every clause
if [ $rc -eq 10 ] && awk 'FNR == NR { if ($1 == "v") for (i = 2; i <= NF; i++) val[$i] = 1; next }
      FNR == 1 { next }
      { ok = 0; for (i = 1; i < NF; i++) if ($i in val) ok = 1; if (!ok) bad++ }
      END { exit bad > 0 }' model.txt open.cnf; then
  echo "ok   without the final clause: satisfiable, and the model satisfies every clause"
else
  fail "without the final clause: exit $rc or a model that violates a clause"
fi
if [ $failures -eq 0 ]; then echo "all controls passed"; else echo "$failures control(s) failed"; exit 1; fi

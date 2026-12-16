#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
ext="$here/extension-round"
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O2 "$ext/quarter-free-aux-general.cpp" -o "$scratch/aux"
"$scratch/aux" 1 6 35
python3 -E -B "$ext/verify-quarter-1-6-35.py"
"$cxx" -std=c++20 -O2 "$ext/prime-audit/mixed-centering-cap.cpp" -o "$scratch/mixed"
"$scratch/mixed" 2 1 6 35
"$scratch/mixed" 3 1 6 35
python3 -E -B "$ext/prime-audit/mixed-centering-cap.py"
"$cxx" -std=c++20 -O2 "$ext/ordinary-valuation-round/ordinary-cycles.cpp" -o "$scratch/ordinary"
"$scratch/ordinary" 4096 4097 4108 already_excluded_free_aux
python3 -E -B "$ext/ordinary-valuation-round/verify-almost-level-ordinary.py"
python3 -E -B "$ext/ordinary-valuation-round/verify-almost-level-mixed.py"
(cd "$ext/moving-resonance-round"; python3 -E -B resonance-and-low-rank-checks.py)
(cd "$ext/broad-resonance-round"; python3 -E -B energy-criterion-checks.py)
(cd "$ext/harmonic-next-order-round"; python3 -E -B exact-next-order-checks.py)
if [ "${1:-quick}" = full ]; then
    python3 -E -B "$ext/replay-scale-smt.py" --export "$scratch/smt"
    (cd "$ext/harmonic-rational-round"
     for k in 0 1 2 3; do python3 -E -B fast-eliminants.py "$k" reduced; done
     python3 -E -B exact-energy-crossings.py)
fi

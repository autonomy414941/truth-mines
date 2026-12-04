#!/bin/bash
# Runs the brute-force checks of this directory and records the exit status of every stage.
#
# Usage: run_checks.sh GENG OUTDIR [quick|full|cross]
#   GENG    path of nauty's geng
#   OUTDIR  directory for the outputs (created if missing)
#   quick   small orders only, a few seconds (default)
#   full    check_atom_theorem on all orders listed in README.md, a few hours on one core
#   cross   the three implementations on the same graphs, about an hour on one core
#
# Needs g++ and python3. Each stage writes OUTDIR/<name>.out and appends one line
# "<name> generator=<status> checker=<status>" to OUTDIR/status.txt. The cross stages run
# check_atom_theorem, verify_atom_theorem.py and independent_check.py on the same graphs and
# compare their counts with compare_summaries.py. The script exits with status 1 if any stage
# has a nonzero status.
set -u -o pipefail
if [ $# -lt 2 ]; then
    echo "usage: run_checks.sh GENG OUTDIR [quick|full|cross]" >&2
    exit 2
fi
GENG=$1
OUT=$2
MODE=${3:-quick}
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"
: > "$OUT/status.txt"
g++ -O2 -Wall -o "$OUT/check_atom_theorem" "$HERE/check_atom_theorem.cpp" || exit 1
FAIL=0

# regular DEGREE ORDER [steps]: all connected regular graphs of this degree and order
regular() {
    local name="regular-d$1-n$2${3:+-steps}"
    "$GENG" -q -c -d"$1" -D"$1" "$2" 2>/dev/null | "$OUT/check_atom_theorem" ${3:-} > "$OUT/$name.out"
    local status=("${PIPESTATUS[@]}")
    echo "$name generator=${status[0]} checker=${status[1]}" >> "$OUT/status.txt"
    if [ "${status[0]}" != 0 ] || [ "${status[1]}" != 0 ]; then FAIL=1; fi
}

# planted DEGREE PARTS CUT COUNT SEED [steps]: random regular graphs with a planted cut
planted() {
    local name="planted-d$1-p${2//,/-}-c$3${6:+-steps}"
    python3 "$HERE/planted_cut_graphs.py" --degree "$1" --parts "$2" --cut "$3" --count "$4" --seed "$5" \
        | "$OUT/check_atom_theorem" ${6:-} > "$OUT/$name.out"
    local status=("${PIPESTATUS[@]}")
    echo "$name generator=${status[0]} checker=${status[1]}" >> "$OUT/status.txt"
    if [ "${status[0]}" != 0 ] || [ "${status[1]}" != 0 ]; then FAIL=1; fi
}

# cross NAME: the three implementations on OUTDIR/NAME.g6, then a comparison of their counts
cross() {
    "$OUT/check_atom_theorem" steps < "$OUT/$1.g6" > "$OUT/$1.cpp.out"
    local cpp=$?
    python3 "$HERE/verify_atom_theorem.py" --steps < "$OUT/$1.g6" > "$OUT/$1.python.out"
    local python=$?
    python3 "$HERE/independent_check.py" < "$OUT/$1.g6" > "$OUT/$1.independent.out"
    local independent=$?
    python3 "$HERE/compare_summaries.py" "$OUT/$1.cpp.out" "$OUT/$1.python.out" \
        "$OUT/$1.independent.out" > "$OUT/$1.compare.out"
    local compare=$?
    echo "$1 generator=$2 cpp=$cpp python=$python independent=$independent compare=$compare" \
        >> "$OUT/status.txt"
    if [ "$2" != 0 ] || [ $cpp != 0 ] || [ $python != 0 ] || [ $independent != 0 ] || [ $compare != 0 ]; then
        FAIL=1
    fi
}

# cross_regular DEGREE ORDER
cross_regular() {
    local name="cross-regular-d$1-n$2"
    "$GENG" -q -c -d"$1" -D"$1" "$2" > "$OUT/$name.g6" 2>/dev/null
    cross "$name" $?
}

# cross_planted DEGREE PARTS CUT COUNT SEED
cross_planted() {
    local name="cross-planted-d$1-p${2//,/-}-c$3"
    python3 "$HERE/planted_cut_graphs.py" --degree "$1" --parts "$2" --cut "$3" --count "$4" --seed "$5" \
        > "$OUT/$name.g6"
    cross "$name" $?
}

python3 "$HERE/independent_check.py" --self-test > "$OUT/independent-self-test.out"
STATUS=$?
echo "independent-self-test checker=$STATUS" >> "$OUT/status.txt"
if [ $STATUS != 0 ]; then FAIL=1; fi

if [ "$MODE" = quick ]; then
    for n in 4 6 8 10 12; do regular 3 "$n" steps; done
    for n in 5 6 7 8 9 10; do regular 4 "$n" steps; done
    for n in 6 8 10; do regular 5 "$n" steps; done
    planted 5 7,7 3 20 1 steps
    planted 5 6,8 4 20 2 steps
    cross_regular 3 8
    cross_regular 4 8
    cross_planted 5 6,6 4 3 21
elif [ "$MODE" = full ]; then
    for n in 4 6 8 10 12 14 16; do regular 3 "$n" steps; done
    regular 3 18
    for n in 5 6 7 8 9 10 11 12 13; do regular 4 "$n" steps; done
    regular 4 14
    for n in 6 8 10 12; do regular 5 "$n" steps; done
    regular 5 14
    for n in 7 8 9 10 11 12; do regular 6 "$n" steps; done
    regular 6 13
    for n in 8 10 12; do regular 7 "$n" steps; done
    planted 5 7,7 3 2000 1 steps
    planted 5 6,8 4 2000 2 steps
    planted 5 7,9 3 1000 3 steps
    planted 5 8,8 4 1000 4 steps
    planted 5 6,6,6 6 300 5 steps
    planted 5 7,7,6 5 100 6
    planted 6 7,7 4 2000 7 steps
    planted 6 8,8 4 1000 8 steps
    planted 6 7,7,7 6 40 9
    planted 7 8,8 4 1000 10 steps
    planted 7 8,8 6 1000 11 steps
    planted 7 9,9 3 60 12 steps
    planted 7 9,9 5 300 13 steps
    planted 5 6,6,6 4 300 14 steps
elif [ "$MODE" = cross ]; then
    for n in 4 6 8 10 12 14; do cross_regular 3 "$n"; done
    for n in 5 6 7 8 9 10 11 12; do cross_regular 4 "$n"; done
    for n in 6 8 10 12; do cross_regular 5 "$n"; done
    for n in 7 8 9 10 11; do cross_regular 6 "$n"; done
    for n in 8 10; do cross_regular 7 "$n"; done
    cross_planted 5 6,6 4 200 21
    cross_planted 5 6,8 4 100 22
    cross_planted 5 7,7 3 100 23
    cross_planted 6 7,7 4 100 24
    cross_planted 5 6,6,6 4 5 25
else
    echo "unknown mode $MODE" >&2
    exit 2
fi
cat "$OUT/status.txt"
exit $FAIL

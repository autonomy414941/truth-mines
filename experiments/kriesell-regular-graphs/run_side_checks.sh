#!/bin/bash
# Runs the side test of Proposition G and the search behind Corollary 7 of README.md, and
# records the exit status of every stage.
#
# Usage: run_side_checks.sh GENG OUTDIR [quick|full]
#   GENG    path of nauty's geng
#   OUTDIR  directory for the outputs (created if missing)
#   quick   sides with at most 8 vertices, a few seconds (default)
#   full    all sides of Corollary 7 and the comparisons listed in README.md, about an hour
#           on one core
#
# Needs g++ and python3. Each stage writes its outputs to OUTDIR and appends one line to
# OUTDIR/status.txt. The script exits with status 1 if a stage has a nonzero status, if two
# implementations print different lists, or if some atom side has all its edges passing.
#
# Stages:
#   sides-rR-kK-aA   check_atom_sides on all candidates for an atom side with A vertices and K
#                    ports for the degree R: the connected graphs with A vertices, (R*A - K)/2
#                    edges and all degrees between R - K/2 (rounded up) and R
#   cross-rR-kK-aA   check_atom_sides, verify_atom_sides.py and independent_side_check.py list
#                    the passing edges of the same candidates; the three lists must be identical
#   graphs-...       verify_atom_sides.py graphs: Proposition G against brute force on the atoms
#                    of regular graphs
#   cuts-nN          verify_atom_sides.py cuts: the same argument against brute force on all
#                    vertex sets of all connected graphs with N vertices and minimum degree 2
set -u -o pipefail
if [ $# -lt 2 ]; then
    echo "usage: run_side_checks.sh GENG OUTDIR [quick|full]" >&2
    exit 2
fi
GENG=$1
OUT=$2
MODE=${3:-quick}
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"
: > "$OUT/status.txt"
g++ -O2 -Wall -o "$OUT/check_atom_sides" "$HERE/check_atom_sides.cpp" || exit 1
python3 "$HERE/independent_side_check.py" --self-test > "$OUT/independent-self-test.out"
STATUS=$?
echo "independent-self-test checker=$STATUS" >> "$OUT/status.txt"
FAIL=$STATUS

# candidates DEGREE PORTS VERTICES: the candidates for an atom side, in graph6 format
candidates() {
    "$GENG" -q -c -d$(( $1 - $2 / 2 )) -D"$1" "$3" $(( ($1 * $3 - $2) / 2 )):$(( ($1 * $3 - $2) / 2 )) 2>/dev/null
}

# sides DEGREE PORTS VERTICES [first]
sides() {
    local name="sides-r$1-k$2-a$3"
    candidates "$1" "$2" "$3" | "$OUT/check_atom_sides" "$1" ${4:-} > "$OUT/$name.out"
    local status=("${PIPESTATUS[@]}")
    local passing
    passing=$(tail -n 1 "$OUT/$name.out" | sed -n 's/.* all_edges_pass=\([0-9]*\).*/\1/p')
    echo "$name generator=${status[0]} checker=${status[1]} all_edges_pass=${passing:-missing}" \
        >> "$OUT/status.txt"
    if [ "${status[0]}" != 0 ] || [ "${status[1]}" != 0 ] || [ "${passing:-missing}" != 0 ]; then FAIL=1; fi
}

# cross DEGREE PORTS VERTICES
cross() {
    local name="cross-r$1-k$2-a$3"
    candidates "$1" "$2" "$3" > "$OUT/$name.g6"
    local generator=$?
    "$OUT/check_atom_sides" "$1" list < "$OUT/$name.g6" > "$OUT/$name.cpp.out"
    local cpp=$?
    python3 "$HERE/verify_atom_sides.py" sides "$1" list < "$OUT/$name.g6" > "$OUT/$name.python.out"
    local python=$?
    python3 "$HERE/independent_side_check.py" "$1" list < "$OUT/$name.g6" > "$OUT/$name.independent.out"
    local independent=$?
    local different=0
    cmp -s "$OUT/$name.cpp.out" "$OUT/$name.python.out" || different=1
    cmp -s "$OUT/$name.cpp.out" "$OUT/$name.independent.out" || different=1
    echo "$name generator=$generator cpp=$cpp python=$python independent=$independent different=$different" \
        >> "$OUT/status.txt"
    if [ $generator != 0 ] || [ $cpp != 0 ] || [ $python != 0 ] || [ $independent != 0 ] || [ $different != 0 ]; then
        FAIL=1
    fi
}

# graphs_regular DEGREE ORDER
graphs_regular() {
    local name="graphs-regular-d$1-n$2"
    "$GENG" -q -c -d"$1" -D"$1" "$2" 2>/dev/null | python3 "$HERE/verify_atom_sides.py" graphs > "$OUT/$name.out"
    local status=("${PIPESTATUS[@]}")
    echo "$name generator=${status[0]} checker=${status[1]}" >> "$OUT/status.txt"
    if [ "${status[0]}" != 0 ] || [ "${status[1]}" != 0 ]; then FAIL=1; fi
}

# graphs_planted DEGREE PARTS CUT COUNT SEED
graphs_planted() {
    local name="graphs-planted-d$1-p${2//,/-}-c$3"
    python3 "$HERE/planted_cut_graphs.py" --degree "$1" --parts "$2" --cut "$3" --count "$4" --seed "$5" \
        | python3 "$HERE/verify_atom_sides.py" graphs > "$OUT/$name.out"
    local status=("${PIPESTATUS[@]}")
    echo "$name generator=${status[0]} checker=${status[1]}" >> "$OUT/status.txt"
    if [ "${status[0]}" != 0 ] || [ "${status[1]}" != 0 ]; then FAIL=1; fi
}

# cuts ORDER
cuts() {
    local name="cuts-n$1"
    "$GENG" -q -c -d2 "$1" 2>/dev/null | python3 "$HERE/verify_atom_sides.py" cuts 4 > "$OUT/$name.out"
    local status=("${PIPESTATUS[@]}")
    echo "$name generator=${status[0]} checker=${status[1]}" >> "$OUT/status.txt"
    if [ "${status[0]}" != 0 ] || [ "${status[1]}" != 0 ]; then FAIL=1; fi
}

if [ "$MODE" = quick ]; then
    sides 5 4 6
    sides 5 3 7
    sides 5 4 8
    sides 6 4 7
    sides 6 4 8
    cross 5 4 6
    cross 5 3 7
    cross 6 4 7
    graphs_regular 3 8
    graphs_regular 3 10
    cuts 5
elif [ "$MODE" = full ]; then
    for a in 7 9 11; do sides 5 3 "$a"; done
    for a in 6 8 10; do sides 5 4 "$a"; done
    sides 5 4 12 first
    for a in 7 8 9 10 11; do sides 6 4 "$a"; done
    sides 6 4 12 first
    for a in 7 9; do cross 5 3 "$a"; done
    for a in 6 8 10; do cross 5 4 "$a"; done
    for a in 7 8 9 10; do cross 6 4 "$a"; done
    cross 7 4 8
    cross 7 5 9
    cross 7 6 8
    for n in 8 10 12 14; do graphs_regular 3 "$n"; done
    for n in 9 10 11; do graphs_regular 4 "$n"; done
    graphs_planted 5 7,7 3 40 31
    graphs_planted 5 6,8 4 40 32
    graphs_planted 6 7,7 4 40 33
    for n in 5 6 7; do cuts "$n"; done
else
    echo "unknown mode $MODE" >&2
    exit 2
fi
cat "$OUT/status.txt"
exit $FAIL

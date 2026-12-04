#!/bin/bash
# Runs the brute-force checks of this directory and records the exit status of every stage.
#
# Usage: run_checks.sh GENG OUTDIR [quick|full]
#   GENG    path of nauty's geng
#   OUTDIR  directory for the outputs (created if missing)
#   quick   small orders only, a few seconds (default)
#   full    all orders listed in README.md, a few hours on one core
#
# Needs g++ and python3. Each stage writes OUTDIR/<name>.out and appends one line
# "<name> generator=<status> checker=<status>" to OUTDIR/status.txt. The script exits with
# status 1 if any stage has a nonzero status.
set -u -o pipefail
if [ $# -lt 2 ]; then
    echo "usage: run_checks.sh GENG OUTDIR [quick|full]" >&2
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

if [ "$MODE" = quick ]; then
    for n in 4 6 8 10 12; do regular 3 "$n" steps; done
    for n in 5 6 7 8 9 10; do regular 4 "$n" steps; done
    for n in 6 8 10; do regular 5 "$n" steps; done
    planted 5 7,7 3 20 1 steps
    planted 5 6,8 4 20 2 steps
else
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
    planted 6 7,7,7 6 100 9
    planted 7 8,8 4 1000 10 steps
    planted 7 8,8 6 1000 11 steps
    planted 7 9,9 3 300 12 steps
    planted 7 9,9 5 300 13 steps
fi
cat "$OUT/status.txt"
exit $FAIL

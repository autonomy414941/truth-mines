#!/bin/bash
# Certify one path type: write its CNF with both writers, compare the files, let CaDiCaL write an
# LRAT proof (compressed with zstd as it is written), feed the proof to cake_lpr, and append one
# row to WORKDIR/dD-nN-kK.tsv (format of certificates/).
# ENCODING is base (the default) or ridges (the base clauses plus the ridge clauses of
# encode_path.py); refuting either formula rules out the type.
# cake_lpr is the CakeML proof checker, verified in HOL4; it exits 0 whether or not the proof
# checks, so the verdict is its output: exactly the line "s VERIFIED UNSAT", and nothing on stderr.
# A row counts only if it reads: identical, solver exit 20, checker exit 0, VERIFIED_UNSAT.
# cake_lpr keeps every clause index a proof adds, so a long proof needs a large heap: checks run
# after solving, at most CHECKERS of one case at a time in one WORKDIR (default 1), each with a
# heap of CAKE_LPR_HEAP MiB (default 8192), and a proof waits for its check on disk.
# Every file of one run lives in its own fresh directory, so runs never share files; the solver
# log and the checker's output are kept as WORKDIR/dD-nN-kK/TYPE.{solve,check,check.err}.
# The last column is the seconds spent solving plus checking, without the wait between them.
# A run whose solver or checker dies before opening its proof pipe can wait forever; it writes no
# row.
# Usage: certify.sh D N K TYPE WORKDIR [ENCODING]
# Needs python3, zstd, flock, cadical (3.1.0 was used) and cake_lpr (commit 033aad5 was used) on
# PATH.
set -u
here=$(cd "$(dirname "$0")" && pwd)
d=$1; n=$2; k=$3; i=$4; work=$5; encoding=${6:-base}
case $encoding in base) extra=() ;; ridges) extra=(ridges) ;; *) echo "unknown encoding" >&2; exit 2 ;; esac
name=d$d-n$n-k$k
mkdir -p "$work/$name" "$work/$name.checkers"
run=$(mktemp -d "$work/$name/$i.run.XXXXXX") || exit 1
trap 'rm -rf "$run"' EXIT
a=$run/first.cnf; b=$run/second.cnf; written=$run/written.lrat; packed=$run/proof.lrat.zst
proof=$run/proof.lrat; check=$run/check
row() {
  printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n" "$i" "$encoding" "$1" "$2" "$3" "$4" "$5" "$6" \
    >> "$work/$name.tsv"
}
path=$(sed -n "${i}p" "$here/paths/$name.txt")
if [ -z "$path" ] ||
   ! nice -n 19 python3 -E -B "$here/encode_path.py" "$d" "$n" "$k" "$path" "$a" "${extra[@]}" ||
   ! nice -n 19 python3 -E -B "$here/encode_path_second.py" "$d" "$n" "$k" "$path" "$b" "${extra[@]}"; then
  row none failed none none NOT_VERIFIED 0
  exit 1
fi
if cmp -s "$a" "$b"; then writers=identical; else writers=different; fi
rm -f "$b"
sha=$(sha256sum "$a" | cut -d" " -f1)
mkfifo "$written" "$proof" || { row "$sha" "$writers" none none NOT_VERIFIED 0; exit 1; }
start=$(date +%s)
nice -n 19 zstd -1 -q -c < "$written" > "$packed" &
packer=$!
nice -n 19 ionice -c 3 cadical -q --lrat=true --binary=false "$a" "$written" > "$run/solve" 2>&1
solver_exit=$?
: <> "$written"  # lets the packer finish even if the solver never opened the proof file
wait "$packer"; packer_exit=$?
seconds=$(($(date +%s) - start))
checker_exit=none
if [ "$solver_exit" = 20 ] && [ "$packer_exit" = 0 ]; then
  while :; do
    for s in $(seq 1 "${CHECKERS:-1}"); do
      exec {slot}> "$work/$name.checkers/$s"
      flock -n "$slot" && break 2
      exec {slot}>&-
    done
    sleep 20
  done
  start=$(date +%s)
  nice -n 19 zstd -d -q -c "$packed" > "$proof" &
  unpacker=$!
  nice -n 19 cake_lpr --CML_HEAP_SIZE="${CAKE_LPR_HEAP:-8192}" --CML_STACK_SIZE=1024 "$a" "$proof" \
    > "$check" 2> "$check.err"
  checker_exit=$?
  : <> "$proof"  # lets the unpacker stop even if the checker never opened the proof
  wait "$unpacker"
  exec {slot}>&-
  seconds=$((seconds + $(date +%s) - start))
fi
if [ "$checker_exit" = 0 ] && printf 's VERIFIED UNSAT\n' | cmp -s - "$check" && [ ! -s "$check.err" ]
then
  verdict=VERIFIED_UNSAT
else
  verdict=NOT_VERIFIED
fi
cp "$run/solve" "$work/$name/$i.solve"
[ -e "$check" ] && cp "$check" "$work/$name/$i.check" && cp "$check.err" "$work/$name/$i.check.err"
row "$sha" "$writers" "$solver_exit" "$checker_exit" "$verdict" "$seconds"
[ "$writers" = identical ] && [ "$solver_exit" = 20 ] && [ "$checker_exit" = 0 ] &&
  [ "$verdict" = VERIFIED_UNSAT ]

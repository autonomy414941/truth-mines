#!/bin/bash
# Certify every path type of one case that has no accepted row in WORKDIR/dD-nN-kK.tsv, JOBS at a
# time. Rows that are not accepted are moved to dD-nN-kK.rejected.tsv and their types run again.
# Use a fresh WORKDIR for a new run: rows already there are trusted by type number.
# Usage: certify_all.sh D N K JOBS WORKDIR [ENCODING]   (base or ridges; see certify.sh)
# Afterwards, sort the rows under the header of certificates/ to compare with the recorded table.
set -u
here=$(cd "$(dirname "$0")" && pwd)
d=$1; n=$2; k=$3; jobs=$4; work=$5; encoding=${6:-base}
name=d$d-n$n-k$k
mkdir -p "$work"; touch "$work/$name.tsv"
accepted='NF == 8 && ($2 == "base" || $2 == "ridges") && $3 ~ /^[0-9a-f]+$/ && length($3) == 64 && $4 == "identical" && $5 == "20" && $6 == "0" && $7 == "VERIFIED_UNSAT"'
awk -F'\t' "!($accepted)" "$work/$name.tsv" >> "$work/$name.rejected.tsv"
awk -F'\t' "$accepted" "$work/$name.tsv" > "$work/$name.tsv.new"; mv "$work/$name.tsv.new" "$work/$name.tsv"
total=$(wc -l < "$here/paths/$name.txt")
for i in $(seq 1 "$total"); do
  cut -f1 "$work/$name.tsv" | grep -qx "$i" || echo "$i"
done | xargs -P "$jobs" -I{} "$here/certify.sh" "$d" "$n" "$k" {} "$work" "$encoding"

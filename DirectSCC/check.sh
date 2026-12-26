#!/usr/bin/env bash
# Run from the repository root with lake env after building the imported dependencies.
set -euo pipefail
out=.lake/build/lib/lean
mkdir -p "$out/DirectSCC"
export LEAN_PATH="$(pwd)/$out:${LEAN_PATH:-}"
for source in Anchor DirectSCC/{Native,Normal,Compare,Onto,Trace,Transport,Runout,Tests,Equivalence,Canonical,Graph,Collar,Goal}
do
    echo "Checking $source"
    lean -DautoImplicit=false -o "$out/$source.olean" "$source.lean"
done
lean -DautoImplicit=false AuditSCC.lean

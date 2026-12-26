#!/usr/bin/env bash
# From the repository root, after the imports of Anchor and Flow are built.
set -euo pipefail
out=${FLOW_OUT:-.lake/build/lib/lean}
mkdir -p "$out/DirectSCC/Flow"
export LEAN_PATH="$(realpath "$out"):${LEAN_PATH:-}"
for name in Anchor DirectSCC/Flow/{Hess,Jet,Radial,Energy,NoFocal,Stop,Geometry,Backwards,Coordinate,Pieces,Terminal,Leg,Regular,Entry,Expansion,Signed,Tidal,Wronskian,Frame,Gram,Bound,Fan,Density,Corner,Distance,Rays,Separated,Weighted,Volume,ChartArea,LocalDensity,Area,Contraction,Packing,Shell,Development}
do
    echo "Checking $name"
    lean -DautoImplicit=false -o "$out/$name.olean" "$name.lean"
done
lean -DautoImplicit=false DirectSCC/FlowAudit.lean

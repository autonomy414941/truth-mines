#!/usr/bin/env bash
# Run from the root once the imports of DirectSCC/Goal and Flow have been built.
set -euo pipefail
out=${BLUE_OUT:-.lake/build/lib/lean}
mkdir -p "$out/DirectSCC/Blueshift"
export LEAN_PATH="$(realpath "$out"):${LEAN_PATH:-}"
for name in World Pairing Variation Oriented Chain Advance Light Split EndFrame Move \
  Contact Dual Signal Visible Selection Arrival Amplification Footprint Frozen \
  Front Luzin Mass Retreat Onset Crossing Range Velocity Spectrum Gain \
  Development Vertical Observer Patch Strip Alternative
do
    file=DirectSCC/Blueshift/$name
    echo "Checking $file"
    lean -DautoImplicit=false -o "$out/$file.olean" "$file.lean"
done
lean -DautoImplicit=false DirectSCC/BlueAudit.lean

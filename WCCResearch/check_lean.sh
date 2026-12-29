#!/usr/bin/env bash
# Run from a worktree on this research branch. Only generated inputs live in .lake.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
draft=3dd0deae0e0b35eb6d4beb056ba453212b2854a8
sha=6862c8d69e106868ce9a650b4b7ca043504c78121d1a2b934458ce508118fd7f
spec=TruthMines/Results/WeakCosmicCensorship/Statement
out=.lake/build/lib/lean
inp=.lake/wcc-inputs
mkdir -p "$inp/$(dirname "$spec")" "$out/$(dirname "$spec")" "$out/WCCResearch"
git show "$draft:$spec.lean" > "$inp/$spec.lean"
echo "$sha  $inp/$spec.lean" | sha256sum -c -
if test -e "$spec.lean" && ! cmp -s "$spec.lean" "$inp/$spec.lean"
then
  echo "A different specification exists in this worktree. Use the research branch in a separate worktree." >&2
  exit 1
fi
lake build TruthMines.Core.Geometry.Lorentzian.MGHD.Development \
  TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Maximal \
  TruthMines.Core.Geometry.Lorentzian.Hypersurface.ChartData \
  TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondTensor
lake env lean -R "$inp" -o "$out/$spec.olean" "$inp/$spec.lean"

modules=(WeightedJets JetLimits JetConvergence PositiveJets PositiveLimit GDeltaEmbedding Christoffel
  ConnectionLimits SecondLimits RicciLimits FixedContractions ConstraintLimits DataBaire)
audit="$inp/AuditWCC.lean"
echo module > "$audit"
for name in "${modules[@]}"
do
  echo "Checking $name"
  lake env lean -DautoImplicit=false -DwarningAsError=true \
    -o "$out/WCCResearch/$name.olean" "WCCResearch/$name.lean"
  echo "import WCCResearch.$name" >> "$audit"
done
cat >> "$audit" <<'LEAN'
open TruthMines.Results.WeakCosmicCensorship.Weighted
#print axioms embedding_jet
#print axioms data_metrizable
#print axioms realizes_and_tendsto
#print axioms Realizes.decay
#print axioms convergence
#print axioms positive_gdelta
#print axioms mem_of_constraints
#print axioms complete_of_embedding_gdelta
#print axioms gamma_actual
#print axioms gamma_smooth
#print axioms coefficient_rate_formula
#print axioms SliceLimit.dk
#print axioms SliceLimit.ricci
#print axioms SliceLimit.invGram
#print axioms equations_limit
#print axioms constraints_of_positive_limit
#print axioms range_jet
#print axioms data_complete
#print axioms data_baire
#print axioms claim_iff_residual
LEAN
lake env lean -R "$inp" "$audit" | tee "$inp/axioms.txt"
python3 - "$inp/axioms.txt" "$audit" <<'PY'
import pathlib, re, sys
out, spec = (pathlib.Path(x).read_text() for x in sys.argv[1:])
blocks = re.findall(r'depends on axioms\s*:\s*\[([^\]]*)\]', out)
if len(blocks) + out.count('does not depend on any axioms') != spec.count('#print axioms'):
    raise SystemExit('Incomplete axiom audit')
for block in blocks:
    other = set(map(str.strip, block.split(','))) - {'propext', 'Classical.choice', 'Quot.sound'}
    if other:
        raise SystemExit(f'Additional dependencies in audit {other}')
print(f"Checked {spec.count('#print axioms')} declarations against the standard axiom list")
PY

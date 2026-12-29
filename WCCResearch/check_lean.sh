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
  ConnectionLimits SecondLimits RicciLimits FixedContractions ConstraintLimits DataBaire FlatDatum
  TailSpaces TailClass AffineTrials OpenTrials TrialsByEnd RoundCuts ReferenceRule)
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
#print axioms euclidean_jet
#print axioms data_nonempty
#print axioms zeroExtension_isometry
#print axioms smallJets_second
#print axioms sameEnd_sameTail
#print axioms closure_exact_subset
#print axioms tailClass_polish
#print axioms tailClass_baire
#print axioms complete_iff_trials
#print axioms censored_iff_per_development
#print axioms OpenTests.success_iff
#print axioms OpenTests.obstruction
#print axioms dense_exactPool_of_gluing
#print axioms residual_success_iff_byEnd
#print axioms claim_of_byEnd
#print axioms obstruction_of_failure
#print axioms radialNormal_outward
#print axioms coordinateBall
#print axioms coordinateBall_nested
#print axioms round_obstruction
#print axioms claim_of_round_byEnd
#print axioms censored_iff_profile
#print axioms matches_finite
#print axioms rule_of_claim
#print axioms claim_iff_rule
#print axioms claim_iff_rule_byEnd
#print axioms claim_iff_achieved_byEnd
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

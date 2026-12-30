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
  TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalCharacter \
  TruthMines.Core.Geometry.Lorentzian.CausalRelations.Boundary \
  TruthMines.Core.Geometry.Lorentzian.CauchyNeighborhood \
  TruthMines.Core.Geometry.Lorentzian.Hypersurface.ChartData \
  TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondTensor \
  TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness \
  TruthMines.Results.VacuumTrappedSurfaces.MaximalVacuumDevelopment
lake env lean -R "$inp" -o "$out/$spec.olean" "$inp/$spec.lean"

modules=(WeightedJets JetLimits JetConvergence PositiveJets PositiveLimit GDeltaEmbedding Christoffel
  ConnectionLimits SecondLimits RicciLimits FixedContractions ConstraintLimits DataBaire FlatDatum
  TailSpaces TailClass AffineTrials OpenTrials TrialsByEnd RoundCuts ReferenceRule
  DisjointBase OpenFibers FiberCategory TailProjection TailCategory BaireHull
  PolishWitness ReferencePatches NestedTrials SparseTrials TrialGame AffineGame TailNorm JetLifting
  DefiningJets DomainTopology ShapeSpace ShapeCuts FrontTransfer NativeWitness AllReferences
  BorelWitness ResidualReports LetterTrials RectangleTrials CertificateGame SingleSample
  LocalTests MovingChoices ContinuousReports ContinuousCertificates
  TraceBudget ProperTimeExcess DurationLimits ConeVolume Reception PointConeDensity
  TerminalDistance TerminalContinuity ClockBudget
  GraphChanges NormalSelection ClockPacking
  PastRecords
  PastProducts EventTests
  RayExhaustion PhaseClock RayOrder RayDeparture MarkedOrder FrontEndpoints IntegerTrials
  TerminalTangent StrictEntry RimLabels LabelEvents ContactTimes RimBudgets SampledTrials)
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
#print axioms Slices.piece_basis
#print axioms Slices.candidates_countable
#print axioms Slices.dense_on_fibers
#print axioms Slices.residual_on_fibers
#print axioms Slices.residual_iff_fibers
#print axioms vanishing_closed
#print axioms factor_eq
#print axioms continuous_tailMap
#print axioms tailMap_eq
#print axioms classMap_eq
#print axioms classMap_fiber_polish
#print axioms classMap_open
#print axioms dense_sameEnd_in_class
#print axioms tailRange_baire
#print axioms residual_iff_patch
#print axioms residual_iff_classes
#print axioms claim_iff_classes
#print axioms claim_of_menu_on_classes
#print axioms Slices.merge_on_pieces
#print axioms Slices.residual_largeAt
#print axioms Slices.largeAt_le_baire
#print axioms Slices.nested_witness
#print axioms Slices.refine_at
#print axioms Slices.make_witness
#print axioms Slices.projection_gdelta
#print axioms Slices.meetsAll_baire
#print axioms Slices.meetsAll_where
#print axioms Slices.patches_iff
#print axioms meetsAll_censored
#print axioms meetsAll_eq_censored
#print axioms censored_baire_of_menu
#print axioms allTests_by_class
#print axioms nested_iff_allTests
#print axioms claim_of_nested_classes
#print axioms claim_iff_nested_classes
#print axioms models_exist
#print axioms samples_exist
#print axioms residual_of_samples
#print axioms claim_of_samples
#print axioms claim_iff_samples
#print axioms Slices.can_reply
#print axioms Slices.survive_moves
#print axioms Slices.survive_success
#print axioms Slices.loses_in_failure
#print axioms Slices.not_blocked_iff
#print axioms Slices.pointTable_iff
#print axioms atlas_exists
#print axioms playable_iff_allTests
#print axioms claim_of_playable
#print axioms claim_iff_playable
#print axioms losing_patch
#print axioms eventual_of_factor_lt
#print axioms factor_le_of_eventual
#print axioms factor_lt_iff
#print axioms jetBound_iff
#print axioms tail_lt_iff
#print axioms tailClose_iff
#print axioms embedded_nhds
#print axioms jetBall_basis
#print axioms tailClose_basis
#print axioms eventually_tailClose
#print axioms exactLift_iff_jetGluing
#print axioms Domains.scalar_polish
#print axioms Domains.coherent
#print axioms Domains.actual_closed
#print axioms Domains.smooth_polish
#print axioms Domains.connected_by_dense
#print axioms Domains.connected_gdelta
#print axioms Domains.valid_gdelta
#print axioms Domains.shape_polish
#print axioms Domains.domain_boundary
#print axioms Domains.dual_spec
#print axioms Domains.unit_unique
#print axioms Domains.has_shape
#print axioms Domains.shape_represents
#print axioms Domains.transfer_reference
#print axioms Domains.observed_iff
#print axioms Domains.censored_iff_observed
#print axioms Domains.fixed_represents
#print axioms Domains.claim_iff_observed
#print axioms Domains.censored_baire
#print axioms Domains.claim_iff_fixed_table
#print axioms Transfer.future
#print axioms Transfer.lateral_eq
#print axioms Transfer.push_phase
#print axioms Transfer.phase_trajectory
#print axioms Transfer.on_lateral
#print axioms Transfer.trial_of_embedding
#print axioms Transfer.complete_of_embedding
#print axioms native_exists
#print axioms trial_to_maximal
#print axioms verified_iff_witness
#print axioms complete_to_censored
#print axioms censored_iff_oneDevelopment
#print axioms censored_iff_oneReference
#print axioms claim_iff_native
#print axioms solvable_iff
#print axioms claim_iff_labels
#print axioms claim_iff_rectangles
#print axioms record_continuous
#print axioms record_injective
#print axioms matches_iff
#print axioms claim_iff_single_sample
#print axioms Slices.coded_iInter
#print axioms Slices.coded_iUnion
#print axioms Slices.borel_coded
#print axioms Slices.projection_borel
#print axioms Slices.hits_baire
#print axioms Slices.residual_persistent
#print axioms Slices.Persistent.lift
#print axioms Slices.Labels.residual_of_play
#print axioms Slices.Labels.cannot_lose
#print axioms Slices.Labels.play_iff_residual
#print axioms Slices.rectangle_labels
#print axioms Slices.Labels.pullback
#print axioms Slices.local_test
#print axioms Slices.local_tests
#print axioms Slices.choose_local
#print axioms Slices.good_requests
#print axioms Slices.Live.next
#print axioms Slices.Sections.project
#print axioms Slices.Small.closed
#print axioms Slices.nested_limit
#print axioms Slices.select_moving
#print axioms Slices.sections_metric
#print axioms Slices.sections_gdelta
#print axioms Slices.sections_borel
#print axioms claim_iff_section
#print axioms witnessSet_gdelta
#print axioms claim_iff_continuous_samples
#print axioms Domains.completed_gdelta
#print axioms Domains.claim_iff_continuous_references
#print axioms Flow.defect
#print axioms Flow.weight_bound
#print axioms Flow.weight_strict
#print axioms Flow.weight_max
#print axioms Flow.critical
#print axioms Flow.critical_strict
#print axioms Flow.moment_suffices
#print axioms Flow.trial_slack
#print axioms Flow.retained_mass
#print axioms Flow.radius_shrink
#print axioms Flow.extinct
#print axioms Flow.excess
#print axioms Flow.lsc_continuity
#print axioms Flow.clipped
#print axioms Flow.lsc_integral
#print axioms Flow.l1_formula
#print axioms Flow.l1_centers
#print axioms Flow.duration_centers
#print axioms Flow.radial_chord
#print axioms Flow.radial_volume
#print axioms Flow.root_cube_le
#print axioms Flow.cone_young
#print axioms Flow.cone_optimization
#print axioms Flow.sky_volume
#print axioms Flow.cone_speed
#print axioms Flow.reception_factors
#print axioms Flow.reception_young
#print axioms Flow.reception_optimization
#print axioms Flow.reception_integral
#print axioms Flow.reception_bound
#print axioms Flow.radial_const
#print axioms Flow.radial_mono
#print axioms Flow.ConeProfile.bounds
#print axioms Flow.ConeProfile.mean_decreases
#print axioms Flow.ConeProfile.mean_tends
#print axioms Flow.density_limit
#print axioms Flow.TimeBound.dist_bdd
#print axioms Flow.TimeBound.le_remaining
#print axioms Flow.TimeBound.remaining_nonneg
#print axioms Flow.TimeBound.remaining_bdd
#print axioms Flow.TimeBound.gap_le
#print axioms Flow.TimeBound.gap_nonneg
#print axioms Flow.TimeBound.concat_remaining
#print axioms Flow.TimeBound.remaining_gap
#print axioms Flow.TimeBound.gap_self
#print axioms Flow.TimeBound.gap_eq_inf_diff
#print axioms Flow.TimeBound.gap_reverse
#print axioms Flow.TimeBound.gap_inclusions
#print axioms Flow.TimeBound.gap_saturation
#print axioms Flow.simultaneous_interiors
#print axioms Flow.moving_tests
#print axioms Flow.moving_upper_limits
#print axioms Flow.inverse_cube_tangent
#print axioms Flow.inverse_cube_budget
#print axioms Flow.clock_denominator
#print axioms Flow.clock_inverse_cube
#print axioms Flow.small_clock_bound
#print axioms Flow.slack_budget
#print axioms Flow.changed_residual
#print axioms Flow.all_changes
#print axioms Flow.residual_by_changes
#print axioms Flow.NormalFamily.passes_open
#print axioms Flow.NormalFamily.normal_selected
#print axioms Flow.contact_packing
#print axioms Flow.one_contact
#print axioms Flow.proper_time_shape
#print axioms Flow.slope_inverse
#print axioms Flow.record_before
#print axioms Flow.late_record
#print axioms Flow.finite_record
#print axioms Flow.split_product
#print axioms Flow.all_labels_open
#print axioms Flow.uniform_budget_gap
#print axioms Flow.residual_late_iff
#print axioms Flow.claim_of_late_events
#print axioms Rays.increment
#print axioms Rays.has_exhaustion
#print axioms Rays.phase_continuous
#print axioms Rays.phaseDomain_open
#print axioms Rays.phase_exhaustion
#print axioms Rays.time_valid
#print axioms Rays.phase_future
#print axioms Rays.affine_order
#print axioms Rays.causal_closure
#print axioms Rays.front_shadow
#print axioms Rays.patch_tangent
#print axioms Rays.patch_departure
#print axioms Rays.above_slice
#print axioms Rays.marked_time
#print axioms Rays.no_marked_piece
#print axioms Rays.marked_acausal
#print axioms Rays.at_time
#print axioms Rays.prior
#print axioms Rays.zone_future
#print axioms Rays.initial_gap
#print axioms Rays.meet
#print axioms Rays.bracket
#print axioms Rays.safeEnd_iff
#print axioms Rays.trial_of_integer
#print axioms Rays.integer_of_trial
#print axioms Rays.complete_iff_integer
#print axioms Rays.claim_iff_integer
#print axioms Rays.synchronized
#print axioms Rays.same_foot
#print axioms Rays.source_of_closure
#print axioms Rays.affine_piece
#print axioms Rays.strict_entry
#print axioms Rays.rim_compact
#print axioms Rays.rim_inhabited
#print axioms Rays.sample_dense
#print axioms Rays.normal_continuous
#print axioms Rays.outward_continuous
#print axioms Rays.inward_continuous
#print axioms Rays.observe_eq
#print axioms Rays.observe_continuous
#print axioms Rays.endSet_closed
#print axioms Rays.crossingSet_closed
#print axioms Rays.contact_after
#print axioms Rays.contact_before
#print axioms Rays.contact_unique
#print axioms Rays.valid_observation
#print axioms Rays.contact_right
#print axioms Rays.contact_left
#print axioms Rays.contact_open
#print axioms Rays.contact_continuous
#print axioms Rays.compact_budget
#print axioms Rays.window_closed
#print axioms Rays.window_iff
#print axioms Rays.endSet_mono
#print axioms Rays.window_mono
#print axioms Rays.outgoing_budget
#print axioms Rays.incoming_budget
#print axioms Rays.all_samples
#print axioms Rays.trial_of_sampled
#print axioms Rays.sampled_of_trial
#print axioms Rays.complete_iff_sampled
#print axioms Rays.claim_iff_sampled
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

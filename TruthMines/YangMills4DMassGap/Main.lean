module

public import TruthMines.YangMills4DMassGap.SUNHaar
public import TruthMines.YangMills4DMassGap.SUNCasimir
public import TruthMines.YangMills4DMassGap.Lattice4DWilson
public import TruthMines.YangMills4DMassGap.PlaquetteIncidence
public import TruthMines.YangMills4DMassGap.TimeReflectionAction
public import TruthMines.YangMills4DMassGap.OSReflectionPositivity
public import TruthMines.YangMills4DMassGap.TimeShiftAndZeroSlice
public import TruthMines.YangMills4DMassGap.FoldedSliceDecomposition
public import TruthMines.YangMills4DMassGap.SliceCorrelatorHankel
public import TruthMines.YangMills4DMassGap.CenterNeutralClusterGap
public import TruthMines.YangMills4DMassGap.LinkReflectionPositivity
public import TruthMines.YangMills4DMassGap.ContinuumMassGapBridge
public import TruthMines.YangMills4DMassGap.MultiTimeOSHilbert
public import TruthMines.YangMills4DMassGap.JointPatchShellDetectabilityAndBoxFlowContinuumBridge
public import TruthMines.YangMills4DMassGap.OverlappingBlockJointPatchShellAndContinuumBridge
public import TruthMines.YangMills4DMassGap.OpenBoxSmoothedFlowAndRankWitnessContinuumBridge
public import TruthMines.YangMills4DMassGap.PositiveCouplingPatchShellPerturbationAndUnifiedBridge
public import TruthMines.YangMills4DMassGap.PositiveLyapunovAndArbitraryDensityPatchShellBridge
public import TruthMines.YangMills4DMassGap.BoundaryInterfaceReductionAndFiniteTensorEnclosure
public import TruthMines.YangMills4DMassGap.RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge
public import TruthMines.YangMills4DMassGap.ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization
public import TruthMines.YangMills4DMassGap.ZeroSliceSpectralChordAndPeeling
public import TruthMines.YangMills4DMassGap.ZeroSliceSpatialFlowAndContinuumBridge
public import TruthMines.YangMills4DMassGap.SingleTorusPartitionDefectAndHolonomyContraction
public import TruthMines.YangMills4DMassGap.SingleTorusStrongCouplingAndFidelityCriteria
public import TruthMines.YangMills4DMassGap.SingleTorusAxialGaugeAndMutualInfoBounds
public import TruthMines.YangMills4DMassGap.SingleTorusSemigroupOrbitAndCenterTwist
public import TruthMines.YangMills4DMassGap.SingleTorusZeroFluxSemigroupAndChiSqBridge
public import TruthMines.YangMills4DMassGap.SingleTorusClockShiftToronAndAbelianObstruction
public import TruthMines.YangMills4DMassGap.SingleTorusExteriorSquareAndQuadraticDoubling
public import TruthMines.YangMills4DMassGap.SingleTorusElectricFluxFourierAndFourAxisBootstrap
public import TruthMines.YangMills4DMassGap.SingleTorusAnisoTransferAndFourAxisBootstrap
public import TruthMines.YangMills4DMassGap.SingleTorusOddSliceSubmersionAndWeingartenBridge
public import TruthMines.YangMills4DMassGap.SingleTorusBalancedTubeUrsellAndBesselBridge
public import TruthMines.YangMills4DMassGap.SingleTorusTransferGapAndOSContinuumBridge

/-!
# Four-Dimensional `SU(N)` Lattice Yang–Mills Theory and Active Two-Scale `(J)_{d_blk} + (U)_δ` Continuum Architecture (Draft)

Umbrella entrypoint for the active 21-module 4D `SU(N)` Wilson lattice Yang–Mills suite in Lean 4
(`0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only),
with obstructed one-sweep Kaczmarz and flat-bisection linear-gap wrapper modules retired following
audit verification.

## 1. Unconditional Machine-Checked Foundations (`13` Modules)
- **Compact `SU(N)` Haar Measure, `𝔰𝔲(N)` Generators, and 4D Periodic Wilson Measure**:
  `SUNHaar`, `SUNCasimir`, `Lattice4DWilson` (`partitionFunction_pos`), `PlaquetteIncidence`.
- **Site & Link-Hyperplane Osterwalder–Seiler Reflection Positivity and OS Quotient Hilbert Space**:
  `TimeReflectionAction`, `OSReflectionPositivity` (`wilsonExpectationC_siteReflect_pos`),
  `TimeShiftAndZeroSlice`, `FoldedSliceDecomposition`, `SliceCorrelatorHankel`,
  `CenterNeutralClusterGap` (`hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialBoundarySlices`),
  `LinkReflectionPositivity` (`wilsonExpectationC_linkReflect_pos`), `ContinuumMassGapBridge`
  (`twoLoopLatticeSpacing`), and `MultiTimeOSHilbert` (`OSQuotientSpace`,
  `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound`).

## 2. Active Two-Scale `(J)_{d_blk} + (U)_δ` Constructive Route (`8` Modules)
- **Direct Overlapping-Block `(J)_{d_blk}` (`HasJointPatchShellCoercivity`) and 4D-to-3D Boundary
  Interface Reduction**:
  `JointPatchShellDetectabilityAndBoxFlowContinuumBridge`
  (`exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness`),
  `OverlappingBlockJointPatchShellAndContinuumBridge` (`HasJointPatchShellCoercivity`,
  `hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell` with
  `q_J = √(480713295600 / 480714242939) < 1`, `-log q_J ≈ 9.85346 × 10^{-7}`),
  `PositiveCouplingPatchShellPerturbationAndUnifiedBridge`
  (`hasJointPatchShellCoercivity_target_of_abs_beta_le` for `b ≥ 24, L_ν ≥ 40 b`,
  `exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank`),
  `PositiveLyapunovAndArbitraryDensityPatchShellBridge`, and
  `BoundaryInterfaceReductionAndFiniteTensorEnclosure`
  (`hasJointPatchShellCoercivity_iff_boundaryReduced`,
  `card_patchRetainedBoundaryLinks_canonical_le_cubic`).
- **Open-Box / Zero-Slice Wilson Flow, Smoothed Two-Sample Marginal-Rank Witness `(U)_δ`, and
  Unconditional Unscaled Correlated `χ²_D` Smoothed-Rank Positivity**:
  `OpenBoxSmoothedFlowAndRankWitnessContinuumBridge` (`openBoxLieFlow`,
  `smoothedMarginalRankWitness`), `RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge`
  (`osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling`), and
  `ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization`
  (`twoBoxSmoothedRankFunctional_chiSqCorrelated_ge`,
  `abs_unitaryExp_plaquetteDefect_sub_quadratic_le`), and zero-slice spectral chord reductions
  (`ZeroSliceSpectralChordAndPeeling`, `ZeroSliceSpatialFlowAndContinuumBridge`).
- **Boundary-Pin-Free Single-Torus Partition-Defect Cascade & Multi-Octave Balanced-Tube Coarsening**:
  `SingleTorusPartitionDefectAndHolonomyContraction` through
  `SingleTorusBalancedTubeUrsellAndBesselBridge` (`su2GeodesicMidpoint_inv`,
  `isBalancedRGWeight_and_integral_iterFourAxisOctaveWeight`,
  `singleTorusPartitionDefect_su2_pow_two_mul_eq_iterFourAxisOctave`,
  `nonWrappingUrsell_singleTorus_cancel`, `modifiedBesselRatio_su2_le_rational`, and
  `singleTorusPartitionDefect_su2_macroscopic_cascade_of_iterOctave_wrapping`).

## 3. Remaining Unproved Gaps (Why the Millennium Problem Remains Open Here)
The continuum master bridges (`exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness`,
`exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank`, and
`exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_chiSqGaussianCoupling`) remain
**conditional** on three substantive open problems:
1. **All-Exterior, All-Direction Physical-Scale Closure of Direct `(J)_{d_blk}` as `β → ∞`**:
   Proving `HasJointPatchShellCoercivity` at `θ = 57/1000` (equivalently the `Y`-null Schur-complement
   operator inequality `Y (θ - α_s H)_+ ≤ (X² + η X) + Y (α_s H - θ)_+`, or its sufficient heat
   bound `θ ‖e^{-τ H} Y^{1/2} f‖² ≤ ⟨f, (X² + η X) f⟩` at `τ = α_s / (2 θ)`) uniformly across all
   frozen exteriors and all `L²` directions at physical block scale
   `b(β_k) = ⌊⌈d_blk / a(β_k)⌉ / 2⌋ → ∞` (`a(β) = C_N β^{51/121} exp(-12 π² β / (11 N²))`).
2. **Physical-Scale Positive Lower Bound on `(U)_δ` as `β → ∞`**:
   Establishing a uniform positive correlation lower bound at physical time separation `δ > 0`
   (`m(β_k) ~ δ / a(β_k) → ∞`) for a unit-variance zero-slice or pair-sampled smoothed-rank
   witness simultaneously along the same physical scale `a(β_k) → 0` where Direct `(J)` holds.
3. **Zero-Atom Exclusion (`ker T = {0}`) and Full Continuum `ℝ⁴` OS / Wightman Reconstruction**:
   Excluding a time-zero contact atom `w_0 · 1_{n=0}` in the discrete-mesh correlator `C(n)` so
   that `T = e^{-δ H}` is injective on its cyclic span, and completing `SO(4)`-invariant `ℝ⁴`
   Schwinger / Wightman reconstruction across all compact simple gauge groups.
-/

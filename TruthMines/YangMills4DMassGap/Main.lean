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
public import TruthMines.YangMills4DMassGap.HybridShellHealingLinearGapAndQuadrantDependenceBridge
public import TruthMines.YangMills4DMassGap.ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization
public import TruthMines.YangMills4DMassGap.KaczmarzBlockSweepContractionAndPatchPoincareBridge

/-!
# Four-Dimensional `SU(N)` Lattice Yang–Mills Theory and Active Two-Scale `(J)_{d_blk} + (U)_δ` Continuum Architecture (Draft)

Umbrella entrypoint for the minimal active 23-module 4D `SU(N)` Wilson lattice Yang–Mills suite in
Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}`).

## 1. Unconditional Machine-Checked Foundations (`13` Modules)
- **Compact `SU(N)` Haar Measure, `𝔰𝔲(N)` Quadratic Casimir, and 4D Periodic Wilson Measure**:
  `SUNHaar`, `SUNCasimir` (`sum_suGenerator_sq`), `Lattice4DWilson` (`partitionFunction_pos`,
  `wilsonExpectationC_polyakovLoop_eq_zero`), `PlaquetteIncidence`.
- **Site & Link-Hyperplane Osterwalder–Seiler Reflection Positivity and OS Quotient Hilbert Space**:
  `TimeReflectionAction`, `OSReflectionPositivity` (`wilsonExpectationC_siteReflect_pos`),
  `TimeShiftAndZeroSlice`, `FoldedSliceDecomposition`, `SliceCorrelatorHankel`,
  `CenterNeutralClusterGap` (`hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialBoundarySlices`),
  `LinkReflectionPositivity` (`wilsonExpectationC_linkReflect_pos`), `ContinuumMassGapBridge`,
  and `MultiTimeOSHilbert` (`OSQuotientSpace`,
  `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound`).

## 2. Active Two-Scale `(J)_{d_blk} + (U)_δ` Constructive Route (`10` Modules)
- **Macroscopic Overlapping-Block `(J)_{d_blk}` Contraction, 4D-to-3D Boundary Interface Reduction,
  Bounded-Hinge Doob–Lyapunov Shell Healing, and Constant-1 Kaczmarz One-Sweep Contraction**:
  `JointPatchShellDetectabilityAndBoxFlowContinuumBridge`,
  `OverlappingBlockJointPatchShellAndContinuumBridge`
  (`hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell`),
  `PositiveCouplingPatchShellPerturbationAndUnifiedBridge`
  (`hasJointPatchShellCoercivity_target_of_abs_beta_le`),
  `PositiveLyapunovAndArbitraryDensityPatchShellBridge`,
  `BoundaryInterfaceReductionAndFiniteTensorEnclosure`
  (`hasJointPatchShellCoercivity_iff_boundaryReduced`,
  `card_patchRetainedBoundaryLinks_canonical_le_cubic`),
  `HybridShellHealingLinearGapAndQuadrantDependenceBridge` (`boundedHingeLyapunov`,
  `hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov`), and
  `KaczmarzBlockSweepContractionAndPatchPoincareBridge`
  (`regionGibbsProject_sq_sub_foldBlockSweep_le_sum_residual_sq`,
  `hasJointPatchShellCoercivity_of_boundaryReduced_oneSweep_contraction_and_lyapunov`).
- **Open-Box Lie-Exponential Wilson Flow, Smoothed Marginal-Rank Witness `(U)_δ`, Quantitative
  Two-Box `L¹`-Coupling Stability, and Unconditional Correlated `χ²_D` Smoothed-Rank Positivity**:
  `OpenBoxSmoothedFlowAndRankWitnessContinuumBridge` (`openBoxLieFlow`,
  `smoothedMarginalRankWitness`), `RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge`
  (`osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling`), and
  `ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization`
  (`twoBoxSmoothedRankFunctional_chiSqCorrelated_ge`).

## 3. Remaining Unproved Gaps (Why the Millennium Problem Remains Open Here)
The continuum master theorems
`exists_continuum_osQuotient_massGap_of_oneSweepContraction_and_rescaledCoupling` and
`exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_chiSqGaussianCoupling` remain
**conditional** on two unproved weak-coupling (`β → ∞`) hypotheses, together with full continuum
`ℝ⁴` reconstruction beyond subsequential `OSQuotientSpace` contraction:
1. **Non-Perturbative UV-to-IR Crossover Closure of `(J)_{d_blk}` as `β → ∞`**:
   Discharging `(J)_{d_blk}` (e.g., via one-sweep 3D-boundary contraction `ρ_z(U) ≤ 43/100` paired
   with `boundedHingeLyapunov` vortex-seam healing) along physical block sizes
   `b(β_k) = ⌈d_blk / (2 a(β_k))⌉ → ∞`. Because `(J)_{d_blk}` implies a physical mass gap
   `m_gap ≥ (-ln q_J) / d_blk > 0`, it fails on perturbative UV blocks `d_blk ≪ ξ_phys` and holds
   only once `d_blk` reaches the non-perturbative IR confinement scale where `g_eff²(d_blk) = O(1)`.
2. **Multi-Scale UV Renormalization & Running-Coupling Control of `(U)_δ` as `β → ∞`**:
   Discharging the rescaled two-box `L¹`-coupling bound `hcoup` between the 4D `SU(N)` open-box
   flowed defect `Y_±` and a positively correlated limiting law (such as `chiSqCorrelatedMinus/Plus`)
   along `m(β_k) ~ δ / a(β_k) → ∞`, across Lüscher gradient-flow running-coupling growth and
   UV large-field fluctuations over `|B_±| ~ m(β_k)⁴` plaquettes.
3. **Full `ℝ⁴` Euclidean / Wightman QFT Reconstruction**:
   Upgrading subsequential discrete-mesh semigroup contraction on `OSQuotientSpace hΓ` to a
   subsequence-unique `SO(4)`-invariant `ℝ⁴` Osterwalder–Schrader / Wightman field theory.
-/

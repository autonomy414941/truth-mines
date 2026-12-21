module

public import TruthMines.YangMills4DMassGap.CasimirPlaquetteScaling
public import TruthMines.YangMills4DMassGap.StaticPotentialConfinement
public import TruthMines.YangMills4DMassGap.UnconditionalLoopConfinement
public import TruthMines.YangMills4DMassGap.FoldedSliceDecomposition
public import TruthMines.YangMills4DMassGap.LinkReflectionPositivity
public import TruthMines.YangMills4DMassGap.CenterNeutralClusterGap
public import TruthMines.YangMills4DMassGap.ContinuumMassGapBridge
public import TruthMines.YangMills4DMassGap.SingleLinkDobrushin
public import TruthMines.YangMills4DMassGap.VolumeUniformClusterGap
public import TruthMines.YangMills4DMassGap.UniqueInfiniteVolumeLimit
public import TruthMines.YangMills4DMassGap.MultiTimeOSHilbert
public import TruthMines.YangMills4DMassGap.ContinuumSpectralAndOctahedral
public import TruthMines.YangMills4DMassGap.TwoSliceAndReferenceScaleBridge
public import TruthMines.YangMills4DMassGap.GeneralObservableCoercivity
public import TruthMines.YangMills4DMassGap.HypercubicSymmetryAndRungCoercivity
public import TruthMines.YangMills4DMassGap.ActionSusceptibilityAndThermodynamics
public import TruthMines.YangMills4DMassGap.CorrelatorBetaDerivativeAndThermalBridge
public import TruthMines.YangMills4DMassGap.WeakCouplingFreeEnergyAndStringTensionRate
public import TruthMines.YangMills4DMassGap.SUNLieBallAndExactFreeEnergy
public import TruthMines.YangMills4DMassGap.ChessboardPeierlsAndGaussianBochnerCorrelator
public import TruthMines.YangMills4DMassGap.ExactPeriodicChessboardAndPolymerPeierls
public import TruthMines.YangMills4DMassGap.CombGaugeSmallFieldAndTorellonBridge
public import TruthMines.YangMills4DMassGap.ToronModuliObstructionAndMaxwellRGLinearization
public import TruthMines.YangMills4DMassGap.ToronModuliClassificationAndSmallFieldCoercivity
public import TruthMines.YangMills4DMassGap.SpecialUnitaryRGFlowAndGlobalToronCoercivity
public import TruthMines.YangMills4DMassGap.DecimatedLatticeRGAndTwistedToronCoercivity
public import TruthMines.YangMills4DMassGap.InterScaleRGFluctuationAndTemporalCorrelatorRatio
public import TruthMines.YangMills4DMassGap.BlockAxialHaarIntegrationAndEffectiveRGAction
public import TruthMines.YangMills4DMassGap.MultiscaleConditionalRGVarianceAndUVFiberCoercivity
public import TruthMines.YangMills4DMassGap.QuadraticRGVarianceAndEffectiveOSCorrelator
public import TruthMines.YangMills4DMassGap.CoarseZeroMomentumGlueballSusceptibilityAndCollarCoercivity
public import TruthMines.YangMills4DMassGap.OctahedralRGSymmetryAndMultiscaleContinuumBridge
public import TruthMines.YangMills4DMassGap.CoarseEffectiveRGSusceptibilityAndOSQuotientBridge
public import TruthMines.YangMills4DMassGap.PhysicalScaleRGCollarContractionAndDimensionalTransmutation
public import TruthMines.YangMills4DMassGap.MultiscaleRGSemigroupAndCylinderWallSmoothness
public import TruthMines.YangMills4DMassGap.ConstructiveIntermediateDirichletAndCollarCoercivity
public import TruthMines.YangMills4DMassGap.MultiSiteCollarCoercivityAndStaticVarianceAmplification
public import TruthMines.YangMills4DMassGap.JointPatchShellDetectabilityAndBoxFlowContinuumBridge
public import TruthMines.YangMills4DMassGap.OpenBoxSmoothedFlowAndRankWitnessContinuumBridge
public import TruthMines.YangMills4DMassGap.OverlappingBlockJointPatchShellAndContinuumBridge
public import TruthMines.YangMills4DMassGap.PositiveCouplingPatchShellPerturbationAndUnifiedBridge
public import TruthMines.YangMills4DMassGap.PositiveLyapunovAndArbitraryDensityPatchShellBridge
public import TruthMines.YangMills4DMassGap.JointPatchShellMatrixCriteriaAndTwoBoxRankComparisonBridge
public import TruthMines.YangMills4DMassGap.BoundaryInterfaceReductionAndFiniteTensorEnclosure
public import TruthMines.YangMills4DMassGap.HybridShellHealingLinearGapAndQuadrantDependenceBridge
public import TruthMines.YangMills4DMassGap.RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge
public import TruthMines.YangMills4DMassGap.KaczmarzBlockSweepContractionAndPatchPoincareBridge
public import TruthMines.YangMills4DMassGap.ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization

/-!
# 4D `SU(N)` Lattice Yang–Mills Theory: Non-Perturbative Bounds, All-Order OS Hankel Reflection Positivity, Block-Transfer Contraction, Strong-Coupling `ℤ⁴` Dobrushin Limit, and Continuum Bridge

Umbrella entry module re-exporting the machine-checked four-dimensional `SU(N)` Wilson lattice
gauge theory suite (`TruthMines.YangMills4DMassGap`):

1. **Compact `SU(N)` Haar Measure, `𝔰𝔲(N)` Lie Algebra, and 4D Wilson Gibbs Measure**
   (`SUNHaar`, `SUNCasimir`, `Lattice4DWilson`):
   - Unique normalized Haar probability measure `sunHaar N` on `SU(N)` (`N ≥ 1`), `ℤ_N` center
     phases `centerPhase N k` with character cancellation `∑_k ω^k = 0` (`N ≥ 2`), and explicit
     `N²`-element Hermitian traceless `𝔰𝔲(N)` generator family `suGenerator N α` (`exp(i t B) ∈ SU(N)`)
     satisfying the quadratic Casimir identity `∑_α (T_α)² = ((N - 1/N) : ℂ) • 1` (`sum_suGenerator_sq`).
   - Four-dimensional periodic tori `Site4D L = ∀ μ : Fin 4, ZMod (L μ)`, oriented plaquettes
     `Plaquette4D L`, product Haar measure `configHaar N L` (`IsOpenPosMeasure`), Wilson action
     `wilsonAction β U = β ∑_p (1 - (1/N) Re Tr(U_p))`, local `SU(N)` gauge invariance
     (`wilsonExpectation_of_gaugeInvariant`), and unbroken temporal `ℤ_N` center symmetry
     `wilsonExpectationC_polyakovLoop_eq_zero` at all `β ∈ ℝ` (`N ≥ 2`).

2. **Exact `SU(N)` Dyson–Schwinger Identity, Plaquette Positivity, and UV Scaling**
   (`PlaquetteIncidence`, `DysonSchwingerIdentity`, `CasimirPlaquetteScaling`,
   `PlaquetteThermodynamics`):
   - Exact single-link Haar integration-by-parts identity `dysonSchwinger_link` on `SU(N)` and
     volume-uniform all-coupling bounds `0 < avgPlaquette N L β < 1` (`β > 0`, `N ≥ 2`, `L_μ ≥ 2`),
     `avgPlaquette N L β ≤ 12 β / ((N² - 1) + 12 β)`,
     `1 - avgPlaquette N L β ≥ (N² - 1) / ((N² - 1) + 12 β)` (`plaquetteDefect_ge_casimir_ratio`),
     and volume-uniform weak-coupling UV ordering `exists_beta_plaquetteDefect_le`.

3. **Simon–Yaffe `ℤ_N^R` Perimeter-Type Decay, 4D OS Site-Reflection Positivity, and Unconditional Bachas Concavity**
   (`WilsonLoopDefs`, `CenterVortexDecay`, `TimeReflectionAction`, `OSReflectionPositivity`,
   `WilsonLoopLogConvexity`, `HypercubicAxisSwap`, `StaticPotentialConfinement`,
   `UnconditionalLoopConfinement`):
   - Multi-slab conditional `ℤ_N^R` center-vortex factorization and isotropic Simon–Yaffe
     perimeter-type decay `‖⟨W_{R×T}⟩_β‖ ≤ min((1 - e^{-12β})^R, (1 - e^{-12β})^T)`
     (`norm_wilsonExpectationC_rectWilsonLoop_le_min`).
   - Exact 4D `SU(N)` OS site-hyperplane reflection positivity (`wilsonExpectationC_siteReflect_pos`),
     unconditional all-coupling Wilson-loop positivity `rectWilsonLoop_even_pos_all_couplings`,
     unconditional 4D `SU(N)` Bachas spatial concavity `finiteStaticPotential_concave_unconditional`,
     unconditional two-axis Simon–Yaffe static-potential floor
     `finiteStaticPotential_ge_max_centerRate_unconditional`, two-sided log-per-area bounds
     `rectWilsonLoop_logPerArea_twoSided_bounds`, and thermodynamic/large-`T` Wilson-measure
     subsequential static-potential limit `exists_subseq_wilson_staticPotentialProfile`
     (witnessing `IsStaticPotentialProfile V` directly from 4D `SU(N)` Wilson-loop expectations).

4. **Center-Neutral Block-Transfer Contraction, All-Order OS Hankel Positivity, and Non-Collapsing Continuum Bridge**
   (`TimeShiftAndZeroSlice`, `SliceCorrelatorHankel`, `LinkReflectionPositivity`,
   `FoldedSliceDecomposition`, `CenterNeutralClusterGap`, `ContinuumMassGapBridge`):
   - Sampled and unit-step OS Hankel matrix positive-semidefiniteness
     (`sliceConnectedCorrelator_hankel_sampled_complex_nonneg`,
     `sliceConnectedCorrelator_hankel_complex_nonneg`), exact 4D `SU(N)` link-hyperplane
     (mid-plane) reflection positivity (`wilsonExpectationC_linkReflect_pos`), all-order shifted
     OS Hankel positivity (`sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg`,
     `sliceConnectedCorrelator_shiftedHankel_complex_nonneg`), all-time correlator non-negativity,
     unit-step three-point log-convexity, unit-step monotonicity, parity-free block-transfer decay
     (`sliceConnectedCorrelator_nonneg_all_times`, `sliceConnectedCorrelator_unit_logConvex`,
     `sliceConnectedCorrelator_unit_antitone`, `sliceConnectedCorrelator_ge_pow_unit_ratio`,
     `sliceConnectedCorrelator_unit_le_of_blockTransferContraction`), strict all-coupling
     (`β > 0`) positive-time non-vanishing on every even-time 4D torus (`L_0 = 2M`, `2 ≤ M`,
     `∀ μ, 2 ≤ L μ`: `zeroSliceSpatialPlaquette_correlator_pos`,
     `zeroSliceCubicScalarPlaquette_correlator_pos`), and **4D-volume-uniform all-coupling (`β > 0`)
     localized mid-plane reflection-series unit-step lower bounds**
     (`zeroSliceSpatialPlaquette_correlator_zero_sq_le_one`,
     `zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one`: constants completely independent of
     `L 0, L 1, L 2, L 3`), single-plane and `S₃`-symmetric cubic
     spatial-plaquette witnesses (`zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`,
     `sliceConnectedCorrelator_zeroSliceCubicScalarPlaquette_spatialPerm`), exact `ℤ_N`
     center-neutrality `IsZeroSliceSpatialObservable.temporalCenterTwist_eq`, folded-slice
     conditional Gibbs transfer `foldedTransfer`, and thickness-`ℓ` block transfer
     `blockFoldedTransfer` (`HasBlockTransferContraction`,
     `sliceConnectedCorrelator_le_of_blockTransferContraction`,
     `sliceConnectedCorrelator_even_le_of_blockTransferContraction` via OS log-convex endpoint
     interpolation `logConvex_pow_le_endpoints`), direct multiscale slab collapse
     `blockFoldedTransfer_eq_foldedTransfer_last`, Elitzur pure-gauge zero-mode annihilation
     `blockFoldedTransfer_sub_pastGaugeProject_eq_zero` (`2 ≤ ℓ`, all `β ∈ ℝ`), and exact
     two-region gauge-invariant equivalences (`hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance`,
     centered covariance–variance `hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance`
     with spatial-volume-uniform witness `hasCenteredGaugeInvariantSlabCovarianceDecay_zero_coupling`,
     and interior-slab conditional-variance Poincaré floor
     `hasBlockTransferContraction_iff_slabConditionalVarianceFloor` via
     `wilsonExpectation_foldedTransfer_pythagoras`), together with two-replica inner conditional
     resampling `foldedCondVariance` (`foldedCondVariance_eq_foldedTransfer_sub_sq`, outer 3D collar
     localization `foldedCondVariance_congr_spatialBoundarySlice`,
     `hasSpatialCollarConditionalVarianceFloor_iff_twoReplica`), exact outer-rung disjointness
     `actionRung_update_of_isPastFoldedLink`, and the volume-free single-link / multi-link Glauber
     orthogonal telescope with explicit residual, two-sided `e^{±12 β}` Haar-variance sandwich,
     exhaustive multi-sweep residual decay across all spatial-collar observables, and all-coupling
     plaquette-disjoint undistorted collapse (`linkHaarVariance`,
     `linkHaarVariance_eq_half_twoReplica`,
     `wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum`,
     `wilsonExpectation_foldedCondVariance_nil_residual`,
     `pastLinkGibbsFluctSum_le_exp_twelve_mul_pastLinkHaarVarSum`,
     `exp_neg_twelve_mul_pastLinkHaarVarSum_le_foldedCondVariance`,
     `exp_neg_twelve_mul_linkHaarVariance_le_blockFoldedTransfer_fluct`,
     `iteratedPastFoldedLinkList_residual_and_haarVarSum_bounds_of_spatialCollar`,
     `pastLinkHaarVarSum_eq_sum_of_plaquetteDisjoint`,
     `exp_neg_twelve_mul_sum_linkHaarVariance_le_blockFoldedTransfer_fluct`,
     `wilsonVariance_eq_half_twoReplica`,
     `pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct`,
     `hasSpatialCollarConditionalVarianceFloor_of_pastLinkGibbsFluctSum_ratio`,
     `link_mem_boundaryFinset_coord0`,
     `sharedIncidentPlaquettes_empty_of_foldedBoundarySlices`).
   - Two-loop `SU(N)` asymptotic-freedom exponent `51 / 121` (`twoLoopExponent_eq`), full all-order
     Stieltjes double-Hankel reflection positivity `IsStieltjesHankelPositiveCorrelator`
     (`continuum_sliceCorrelator_stieltjesHankelPositive`,
     `continuum_positiveTimeOrigin_stieltjesHankelPositive`), log-convex prefactor self-improvement
     (`IsContinuumOSCorrelator.le_mul_exp_of_eventually_le`,
     `IsContinuumOSCorrelator.le_mul_pow_of_forall_lt`), **unconditional subsequential positive-time
     continuum correlator existence** (`exists_subseq_positiveTimeOrigin_cubicPlaquette_stieltjes`
     via Tychonoff compactness of `[0, 1]^ℕ` with zero limit or contraction hypotheses; fixed-`δ`
     single-observable limit), **4D-macroscopic-physical-spacetime (`D_time ≤ M' a(β_k)`,
     `D_phys ≤ L'_i a(β_k)`), macroscopic-physical-volume (`D_phys ≤ L'_i a(β_k)`), and
     spatial-volume-uniform fixed-physical-thickness (`ℓ = ⌈d_blk / a⌉`,
     `tendsto_ceil_div_twoLoopLatticeSpacing_mul`) subsequential single-channel continuum mass-gap
     constructions** (`tendsto_uvContactHorizon_zero_of_correlator_zero_ge`,
     `exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_doubling`,
     `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling`,
     `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling`,
     `exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlab_and_doubling`,
     `exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlabConditionalVarianceFloor_and_doubling`:
     two-sided finite positive single-channel effective-mass sandwich
     `0 < (-ln q₀) / d_blk ≤ m_gap ≤ (-ln c₀) / δ < +∞`),
     conditional single-channel continuum bridges
     (`continuum_infinitePhysicalVolume_unit_massGap_of_blockTransferContraction`,
     `sliceConnectedCorrelator_positiveTimeOrigin_le_of_blockTransferContraction`,
     `continuum_positiveTimeOrigin_massGap_of_blockTransferContraction`,
     `continuum_positiveTimeOrigin_cubicPlaquette_massGap`,
     `continuum_positiveTimeOrigin_cubicPlaquette_massGap_of_gaugeInvariantSlabCovariance`), and
     UV sub-criticality limits `singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero` and
     `cylinderMassGap_div_twoLoopSpacing_tendsto_zero`.

5. **Strong-Coupling Single-Link Dobrushin Contraction and Self-Improved Unit-Prefactor `L²(ℋ_OS)` Spectral Gap on `ℤ⁴` (`0 < β < 1 / 72`)**
   (`SingleLinkDobrushin`, `VolumeUniformClusterGap`, `UniqueInfiniteVolumeLimit`):
   - Single-link `SU(N)` heat-bath operator `linkGibbsUpdate` with self-oscillation annihilation
     `linkOsc_linkGibbsUpdate_self`, neighbor Dobrushin bound `linkOsc_linkGibbsUpdate_ne_le`,
     `L`- and `N`-independent 4D hypercubic shared-plaquette degree `sum_sharedIncidentPlaquettes_le_eighteen`,
     and temporally weighted row contraction `weighted_dobrushin_row_sum_le` (`≤ 72 β e^γ`).
   - Finite-torus `C⁰` oscillation-weighted exponential clustering
     `abs_sliceConnectedCorrelator_le_volumeUniformDecay` and disjoint-support covariance decay
     `abs_wilsonCovariance_le_volumeUniformDecay` (`72 β e^γ < 1`), cubic scalar-plaquette
     exponential decay `zeroSliceCubicScalarPlaquette_volumeUniform_expDecay`, volume-uniform
     zero-time variance lower bounds `zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform`
     and `zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform`, **all-coupling (`β > 0`)
     4D-volume-uniform positive-time ratio lower bounds**
     (`zeroSliceSpatialPlaquette_correlator_ratio_ge_volumeUniform`,
     `zeroSliceCubicScalarPlaquette_correlator_ratio_ge_volumeUniform`), **unconditional discharge
     of the continuum UV contact-term horizon (`huv_log`)** under `(m_k² β_k) / M_k → 0`
     (`tendsto_cubicPlaquette_uvContactHorizon_zero`), **positive-time single-step OS log-convexity
     telescoping & macroscopic half-interval `[m / 2, m]` reduction**
     (`sliceConnectedCorrelator_ge_pow_posTime_unit_ratio`,
     `sliceConnectedCorrelator_posTime_step_and_doubling_of_halfInterval_ratio`), and
     **`huv_log`-free 4D-macroscopic-spacetime (`D_time ≤ M' a_k`, `D_phys ≤ L'_i a_k`) continuum
     mass-gap sandwiches from positive-time unit-step ceilings or `[m_k / 2, m_k]` half-interval
     lower bounds**
     (`exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_posTimeStepCeiling_uvDischarged`,
     `exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlabConditionalVarianceFloor_and_posTimeStepCeiling_uvDischarged`,
     `exists_subseq_positiveTimeOrigin_massGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio_uvDischarged`,
     `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlab_and_doubling_uvDischarged`,
     `exists_subseq_positiveTimeOrigin_massGap_of_macroscopicPhysicalSlabConditionalVarianceFloor_and_doubling_uvDischarged`).
   - Box-to-torus interior heat-bath intertwining `linkGibbsUpdate_restrictToBox`, finite-volume
     Dobrushin comparison `abs_wilsonExpectation_restrictToBox_sub_le`, universal `C⁰` local
     zero-slice observable convergence (`IsLocalZeroSliceBoxObservable`,
     `tendsto_infiniteVolumeLocalCrossCorrelator_of_exhausting`), **self-improved unit-prefactor
     infinite-volume `L²(ℋ_OS)` contraction at the full doubled rate `-ln(72β) > 0`**
     (`infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap`,
     `abs_infiniteVolumeLocalCrossCorrelator_le_sharp_l2`,
     `unique_infiniteVolume_zeroSlicePlaquette_sharp_massGap`,
     `unique_infiniteVolume_zeroSliceCubicPlaquette_sharp_massGap`:
     `0 ≤ G_Φ(τ) ≤ G_Φ(0) * (72 * β) ^ τ` across all `C⁰` local zero-slice observables on `ℤ⁴`),
     and **strict all-time infinite-volume `ℤ⁴` positive-time non-vanishing, explicit two-sided
     exponential bounds, and single-channel `ℤ⁴` effective-mass convergence**
     (`unique_infiniteVolume_zeroSlicePlaquette_twoSided_and_effectiveMass`,
     `unique_infiniteVolume_zeroSliceCubicPlaquette_twoSided_and_effectiveMass`).

6. **All-Sector Multi-Time Osterwalder–Schrader Hilbert-Space (`ℋ_OS` / `Ω^⊥`) Semigroup Contraction**
   (`MultiTimeOSHilbert`):
   - Automatic `IsContinuumOSCorrelator` and `Antitone` upgrade from bounded Stieltjes double-Hankel
     positivity (`IsStieltjesHankelPositiveCorrelator.isContinuumOSCorrelator_of_bddAbove`,
     requiring no periodic-torus mirror symmetry `F ∘ siteReflectConfig = F`).
   - Multi-time positive-window gauge-invariant observables `IsMultiTimePosWindowObservable r F`
     (supporting both temporal and spatial links in `IsClosedPosHalfLink r`), vacuum-subtracted OS
     sesquilinear inner product `osCrossCorrelator` and diagonal matrix element `osCorrelator`,
     unshifted and shifted OS Hankel positive-semidefiniteness, unit-step log-convexity, parity-free
     all-sector OS Cauchy–Schwarz (`osCrossCorrelator_sq_le_mul`), UV-regularized time-shifted states
     `IsMultiTimePosWindowObservable.timeShift` (`osCrossCorrelator_timeShift`), and non-zero-slice
     witnesses `temporalPlaquette01` (temporal-spatial electric plaquette `F_{01}`,
     `not_isZeroSliceSpatialObservable_temporalPlaquette01`) and `twoSlicePlaquetteDiff` (odd-parity
     two-slice difference `P_{12}(1) - P_{12}(0)` with `twoSlicePlaquetteDiff_linkReflectConfig` and
     `osCorrelator_twoSlicePlaquetteDiff_zero_eq`).
   - Finite-torus, zero-temperature, and continuum all-sector `Ω^⊥` OS Hilbert-norm semigroup
     contraction (`abs_osCrossCorrelator_le_of_blockTransferContraction`,
     `zeroTemp_allSector_osHilbert_contraction_of_centeredSlabCovariance`,
     `continuum_allSector_osHilbert_contraction_of_physicalSlabRate`: unit-prefactor decay at rate
     `(-ln q₀) / d_blk > 0` across every multi-time channel `(F, G)`, eliminating `Var_β(F) / ‖P_{Ω^⊥} F‖²`
     and annihilating OS null vectors).
   - Subsequence-free infinite-volume `ℤ⁴` convergence and self-improved unit-prefactor operator-norm
     contraction across all `C⁰` local multi-time box observables (`IsLocalMultiTimeBoxObservable`,
     `tendsto_infiniteVolumeOSCrossCorrelator_of_exhausting`,
     `infiniteVolumeOSCorrelator_stieltjes_and_sharp_massGap`,
     `abs_infiniteVolumeOSCrossCorrelator_le_sharp`: `|⟨P_{Ω^⊥} Φ, T_{ℤ⁴}^τ P_{Ω^⊥} Ψ⟩_{ℋ_OS}| ≤
     (72 * β)^τ ‖P_{Ω^⊥} Φ‖ ‖P_{Ω^⊥} Ψ‖`), together with strict non-degeneracy of the odd-parity
     multi-time sector `twoSlicePlaquetteDiff` in `ℋ_OS(ℤ⁴)` across the entire Dobrushin regime
     `0 < β < 1 / 72`, `N ≥ 2` (`infiniteVolumeOSCorrelator_twoSlicePlaquetteDiff_zero_pos`:
     `0 < (1 - 72 β)² e^{-12β} haarTraceVariance N ≤ ‖P_{Ω^⊥} D_P‖_{ℋ_OS(ℤ⁴)}²`).
   - Joint multi-channel OS block-Hankel Gram families (`IsJointMultiChannelOSGramFamily`,
     `isJointMultiChannelOSGramFamily_expDecay_witness`,
     `IsJointMultiChannelOSGramFamily.stieltjes_diag`,
     `osCrossCorrelator_jointHankel_sampled_complex_nonneg`,
     `osCrossCorrelator_jointShiftedHankel_sampled_complex_nonneg`), complexified multi-time
     null-space quotient pre-Hilbert space `OSQuotientSpace hΓ = ((ℕ × ι) →₀ ℂ) ⧸ 𝒩` with
     strict positive-definiteness (`osQuotientNormSq_nonneg_and_eq_zero_iff`) and self-adjoint
     quotient semigroup contraction (`osQuotientShift_semigroup_and_contraction`), finite-torus
     multi-time OS log-convex chord bounds (`osCorrelator_pow_le_chord`,
     `osCorrelator_rescaled_le_of_osNormBound`,
     `osCorrelator_rescaled_le_of_osNormBound_and_blockTransfer`), **two-stage OS-norm-bounded
     common-subsequence 4D `SU(N)` continuum compactness vs. contraction**
     (`exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound`,
     `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound`,
     `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction`), **unified non-trivial
     continuum `OSQuotientSpace` construction** adjoining the positive-time-shifted cubic-plaquette
     anchor channel `Option ι` (`Γ none none 0 = 1`, `c_half² ≤ Γ none none 1`, two-sided continuum
     mass-gap sandwich, and all-sector contraction under `htemp_sched`, `hmacro_4d_slab`, and
     `hhalf_ratio`:
     `exists_subseq_nonTrivial_continuum_osQuotient_massGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio`),
     and **subsequence-free `ℤ⁴` joint multi-channel quotient contraction** across `0 < β < 1 / 72`
     (`infiniteVolume_jointMultiChannel_osQuotient_contraction`).

7. **Exact Quotient Operator-Norm Spectral Gap `Δ_OS(δ)`, Full 48-Element Octahedral (`O_h`) Clover Plaquette, and Mesh-Independent Continuous-Time Continuum Limit**
   (`ContinuumSpectralAndOctahedral`):
   - Self-adjoint quotient time-shift operator norm `osQuotientShiftOpNorm` and finite-channel-family quotient
     spectral gap `osQuotientSpectralGap` (`Δ_OS(δ) = (-ln ‖T_1‖_op) / δ`) on `OSQuotientSpace hΓ` (scoped to the quotient subspace generated by the chosen finite multi-time channel family `ι` / `Option ι`),
     exact power identity `osQuotientShiftOpNorm_eq_pow` (`‖T_n‖_op = ‖T_1‖_op ^ n` whenever
     `∃ Ψ₀ ≠ 0`), two-sided unit-step operator-norm sandwich
     `0 < c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ≤ exp(-δ * ((-ln q₀) / d_blk)) < 1`, and
     explicit four-term separation between the all-sector quotient spectral gap and the
     single-channel anchor effective mass
     `0 < (-ln q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ≤ m_gap ≤ (2 * (-ln c_half)) / δ`,
     decoupling target-sequence slab contraction (`hseq_slab` in
     `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_seqSlab_and_osNormBound`
     and `exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_seqSlab_and_halfIntervalRatio`)
     from uniform macroscopic-torus slab contraction
     (`exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio`).
   - Spatial coordinate reflections `spatialReflectConfig` preserving `configHaar` and
     `wilsonAction`, constructive proof that the 3-plaquette positive-quadrant observable
     `zeroSliceCubicScalarPlaquette 0` breaks spatial reflection symmetry
     (`exists_zeroSliceCubicScalarPlaquette_spatialReflectConfig_ne`), and construction of the
     12-plaquette vertex-sharing spatial clover `zeroSliceOctahedralScalarPlaquette` (`card_cloverIdx = 12`)
     invariant under all `2³ = 8` spatial reflections, all `3! = 6` spatial axis permutations, all
     `48` elements of the semidirect-product signed octahedral group `OctahedralGroup48`
     (`O_h ≅ S₃ ⋉ (ℤ/2ℤ)³`, `card_octahedralGroup48 = 48`, `instGroupOctahedralGroup48`, genuine `MulAction`
     `instMulActionOctahedralGroup48Site`, injective group homomorphism `octahedralToPermHom_injective`
     on `spIsoTorus L₀ L_s` for `3 ≤ L_s`, contravariant pullback `octahedralActConfig_mul`,
     `zeroSliceOctahedralScalarPlaquette_octahedralAct`), and entrywise link complex conjugation
     `chargeConjConfig` (`C = +1`, `zeroSliceOctahedralScalarPlaquette_chargeConjConfig`,
     `osCrossCorrelator_eq_zero_of_chargeConj_even_odd`; forming the 96-element direct product
     `OctahedralChargeGroup96 = OctahedralGroup48 × ℤ_2^{(C)}` with `card_octahedralChargeGroup96 = 96`,
     `octahedralChargeActConfig_mul`, and `octahedralChargeActConfig_chargeConj_kernel_on_C_even`
     separating the faithful 48-element spatial `O_h` site action from the `ℤ_2^{(C)}` kernel on
     `C = +1` states, certifying lattice `A_1^{++}` quantum numbers as distinct from continuum
     `SO(3)` spin `J = 0^{++}` since cubic `A_1` subduces `J = 0, 4, 6, ...`), together with its 4D-volume-uniform
     all-coupling (`β > 0`) unit-step lower bound
     `zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_one` (via
     `plaquetteAvg_correlator_zero_sq_le_one`), zero-time variance floor
     `zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform`, volume-uniform
     single-block variance contraction
     `wilsonVariance_blockFoldedTransfer_octahedralPlaquette_le_volumeUniform`, all-time positivity
     `zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge`, and unconditional UV
     contact-horizon discharge `tendsto_octahedralPlaquette_uvContactHorizon_zero`.
   - Lattice-spacing-uniform positive-time single-step floor and equicontinuity
     (`posTimeStepCorrelator`, `sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity`),
     continuous-time two-sided exponential sandwich and complete mesh independence
     (`continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap`), and two-stage continuous-time
     subsequential compactness and mass-gap theorems (`H_cont : ℝ → ℝ` with uniform convergence on
     every `[0, T]`, `IsStieltjesHankelPositiveCorrelator` on every real mesh `Δt > 0`, and
     `(-ln H_cont(t)) / t → m_gap` alongside `continuumEffectiveMass Δt (fun n => H_cont(n Δt)) → m_gap`
     for every `Δt > 0`) in
     `exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_halfIntervalRatio`,
     `exists_subseq_continuousTime_positiveTimeOrigin_massGap_of_seqSlab_and_uvHorizon`,
     `exists_subseq_continuousTime_cubicPlaquette_massGap_of_seqSlab_and_halfIntervalRatio`,
     `exists_subseq_continuousTime_octahedralPlaquette_massGap_of_seqSlab_and_halfIntervalRatio`,
     `exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap`,
     finite-torus and continuum `(q₀, d_blk, c_half, δ)` compatibility gates
     (`halfIntervalRatio_sq_le_of_centeredSlabCovariance`,
     `octahedralPlaquette_halfIntervalRatio_sq_le_of_centeredSlabCovariance`,
     `continuum_slab_and_halfInterval_compatibility_of_octahedralPlaquette`), exact temporal-crown
     axial gauge elimination, separation-`ℓ` if-and-only-if 3D spatial-boundary-slice Markov
     reduction, and single-collar conditional-fluctuation variance-ratio floor
     (`gaugeInvariant_congr_comp_and_boundary_of_not_past_pred`,
     `gaugeInvariant_congr_midpointSpatialSlice_of_not_past_pred`,
     `hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialBoundarySlices`,
     `blockFoldedTransfer_congr_spatialBoundarySlice`,
     `HasSpatialCollarConditionalVarianceFloor`,
     `hasSpatialBoundarySliceCovarianceDecay_iff_spatialCollarVarianceFloor`,
     `hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor`,
     `exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices`),
     and spatially isotropic (`spIsoTorus`) 48-element `O_h` / 96-element `O_h × ℤ_2^{(C)}`
     lattice-`A_1^{++}`-certified continuum mass-gap sandwiches, separated multi-clover block
     fluctuation bounds, two-sided log-convex step-ratio sandwiches on `[m / 2, m]` (with
     left-endpoint reverse implication and strict two-exponential non-equivalence counterexample
     for right-endpoint step ceilings), and half-interval logarithmic step-ratio sum reformulations
     (`wilsonExpectation_blockFoldedTransfer_fluct_sum_octahedralPlaquette_ge`,
     `halfIntervalLogStepSum`,
     `halfIntervalLogStepSum_le_iff_exp_neg_mul_le`,
     `halfIntervalLogStepSum_sandwich_of_logConvex`,
     `halfIntervalLogStepSum_le_of_leftEndpoint_step`,
     `halfIntervalLogStepSum_octahedralPlaquette_sandwich`,
     `twoExpLogConvexProfile_pos_and_logConvex`,
     `twoExpLogConvexProfile_rightStepBounded_but_halfIntervalLogStepSum_atTop`,
     `continuum_collarFloor_and_halfIntervalLogStepSum_compatibility_of_octahedralPlaquette`,
     `exists_subseq_spIso_octahedralCertified_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices`,
     `exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor`,
     `exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor_and_logStepSum`),
     together with the **half-interval-free direct single-step continuous-time bridge** at reference
     time `δ` (`sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity_of_singleStep`
     bounding `posTimeStepCorrelator` variation by `K((t - s) + a)`,
     `exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_singleStep`,
     `exists_subseq_continuousTime_octahedralPlaquette_massGap_of_spatialCollarVarianceFloor_and_singleStep`
     yielding `0 < (-ln q₀) / d_blk ≤ m_gap ≤ K` without any `[m / 2, m]` assumption), the
     **doubled-reference (`2 * δ`, `2 * m_k`) unified finite-channel-family `OSQuotientSpace` +
     continuous-time `H_cont` corollary** directly from the single-step ceiling at `m_k`
     (`halfIntervalLogStepSum_two_mul_le_of_singleStep`,
     `exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_at_twoDelta_of_singleStep`),
     and `twoExpLogConvexProfile_doubledHalfInterval_and_normalizedStep_tendsto_exp`.

8. **Plaquette-Disjoint Heat-Bath Commutativity, Fixed-Order Two-Slice (`1 ≤ k`) & Separated Zero-Slice (`k = 0`) Bilinear Clover Contractions, Multiscale Thickness-Increment / Collective Slab-Residual Decomposition, and Common-Subsequence `δ` vs. `2δ` Reference-Scale Mass-Gap Invariance**
   (`TwoSliceAndReferenceScaleBridge`):
   - Exact commutativity of single-link Gibbs heat-bath updates across plaquette-disjoint links
     (`linkGibbsUpdate_comm_of_sharedIncidentPlaquettes_empty`) and exact order-invariance of
     two-link sweeps and fluctuation sums (`pastLinkGibbsFluctSum_pair_comm_of_sharedIncidentPlaquettes_empty`),
     together with arbitrary-time-slice 12-plaquette octahedral clover `sliceOctahedralScalarPlaquette`
     and deterministic fixed-order, variance-normalized (`wilsonVariance`), 4D-volume-uniform
     contractions across:
     (i) all interior two-slice collars `{x_0 = k, x_0 = 2M - k}` (`1 ≤ k`, `1 ≤ ℓ`, `k + ℓ ≤ M`)
     for linear combinations (`wilsonVariance_blockFoldedTransfer_twoSliceOctahedralClover_le_volumeUniform`,
     prefactor `(1 / 288) * exp(-12 * β) * haarTraceVariance N`), 4-parameter **nonlinear
     cross-slice bilinear polynomials**
     `H = c_+ P_oct(k, x_+) + c_- P_oct(2M - k, x_-) + c_× P_oct(k, x_+) P_oct(2M - k, x_-) + c_0`
     (`pastLinkGibbsFluctSum_and_blockFoldedTransfer_twoSliceBilinearOctahedralClover_ge_wilsonVariance`,
     deterministically bounding both `pastLinkGibbsFluctSum N L [e_+, e_-] β H` and
     `pastLinkGibbsFluctSum N L [e_-, e_+] β H` from below by
     `(1 / 1152) * exp(-12 * β) * haarTraceVariance N * wilsonVariance N L β H`), and shifted
     cross-slice products `c_× (P_+ - a_+) (P_- - a_-)`
     (`pastLinkGibbsFluctSum_shiftedProduct_twoSliceOctahedralClover_ge_wilsonVariance`); and
     (ii) the `k = 0` (`s = 0`) merged zero-slice `IsFoldedBoundarySpatialLink M 0` across
     spatially separated zero-slice bilinear `O_h`-clover polynomials
     (`link_mem_boundaryFinset_coord`, `zeroSliceClover_disjoint_and_indep_of_coord3_sep`,
     concrete `4 ≤ L 3` witness `zeroSliceClover_coord3_shift_two_sep`, and
     `pastLinkGibbsFluctSum_and_blockFoldedTransfer_zeroSliceSeparatedBilinearOctahedralClover_ge_wilsonVariance`),
     paired with the exact orthogonal block-thickness increment decomposition across `1 ≤ ℓ₁ ≤ ℓ₂`
     (`blockFoldedTransfer_fluct_eq_add_thickness_increment`), the collar-only single-slice
     ceiling / collective slab-residual lower bound
     (`collarOnly_pastLinkGibbsFluctSum_ceiling_and_collectiveSlabResidual_ge`), the **conditional
     consistency check** (under `hsingle_step` and `htemp_sched`) bounding fixed-thickness (`ℓ₀ ≥ 2`),
     even-position (`2 * s`) single-slice (`ℓ = 1`) / arbitrary-length collar-only, and past-algebra
     per-rung (`∀ m < M_k`) variance-ratio floors by `O(a(β_k)) → 0`
     (`fixedThickness_and_evenPosition_collarOnly_varianceRatio_le_of_singleStep`,
     `continuum_no_uniform_fixedThickness_or_evenPosition_collarOnly_floor_of_singleStep`,
     `pastPerRungFloor_ceiling_of_singleStep`, with sharp compatibility `γ_phys ≤ B_step / δ`),
     the `ℓ`-rung interior-slab decomposition and `↔` equivalence between per-rung conditional-variance
     floors and one-step folded-transfer spectral-gap contraction
     (`blockFoldedTransfer_fluct_eq_sum_unitRungs_and_interiorSlabUpdates`,
     `wilsonVariance_beyondUnitStep_and_slabContraction_of_perRungFloor`,
     `perRungConditionalVarianceFloor_iff_foldedTransferVarianceContraction`,
     `hasSpatialCollarConditionalVarianceFloor_of_spacingScaledPerRungFloor`), and **unconditional
     `e^{-12β}`-free polynomial `Ω((1 + β)^{-3})` Dyson–Schwinger conditional-Gibbs and one- and
     multi-rung folded-transfer coercivity** across all `SU(N)` (`N ≥ 2`) and 4D torus volumes
     (`plaquette_defect_le_six_mul_avgPlaquette_defect`,
     `exists_beta_individualPlaquette_ge_half`,
     `dysonSchwinger_linkGibbsUpdate_secondVar_indexedPlaquette`,
     `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_cube`,
     `weakCoupling_inv_beta_cube_coercivity_singlePlaquette`,
     `pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint`,
     `allCoupling_polynomial_coercivity_octahedralClover_and_twoSliceLinear`,
     `sliceZeroMomentumOctahedralClover`,
     `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_cube`), upgraded to **sharp
     `Ω(β⁻²)`**, 4D-volume-uniform, **`N`-uniform** conditional-Gibbs and extensive zero-momentum
     `A_1^{++}` coercivity via the exact non-perturbative fourth-moment Dyson–Schwinger identity
     (`wilsonExpectation_pow_four_firstVar_eq_three_mul`, `abs_actionSecondVar_suGenerator_le`,
     `linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq`,
     `weakCoupling_inv_beta_sq_coercivity_singlePlaquette`,
     `wilsonVariance_sliceZeroMomentumOctahedralClover_eq_sum_spatialCov` rewriting `Var_β(O_zm(τ))`
     as the exact 3D spatial sum `∑_y Cov_β(P_oct(τ, 0), P_oct(τ, y))`,
     `weakCoupling_extensive_zeroMomentum_octahedralClover_inv_beta_sq` giving unconditional
     `1 / V_3`-free `((N² - 1) c_zm²) / (1492992 N² β²)` absolute fluctuation bounds and
     `χ_max`-conditional variance-ratio contraction whenever `∑_y Cov_β(P_oct(0, 0), P_oct(0, y)) ≤ χ_max`,
     and `blockFoldedTransfer_iterated_rungLoss_product` tracking exact per-rung variance loss and
     rung-dependent multiplicative contraction `Var_β(T_ℓ h) ≤ (∏_{j=0}^{ℓ-1} (1 - η j)) Var_β(h)`
     across time-evolved states `T_j h`), plus **time-evolved `L²(μ_β)` projection calculus, exact
     midpoint reflection identity `Var_β(T_j O) = C_O(2j)` (`L 0 = 4j, j ≥ 2`), UV-vs-IR rung-`j`
     Hankel-defect balance, and unconditional `Ω(β⁻²)` positive-time correlator drops** across all
     `1 ≤ τ ≤ 2M - 1` (`foldedTransfer_selfAdjoint_and_orthProj_past`,
     `blockFoldedTransfer_rungFluct_inner_eq_cov_diff`,
     `wilsonVariance_blockFoldedTransfer_ge_correlator_ratio`,
     `wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator`,
     `quarterTorus_uvIr_rungLoss_balance`,
     `positiveTime_sliceConnectedCorrelator_drop_ge_inv_beta_sq`), and **general `C²` observable
     `Ω(β⁻²)` conditional-Gibbs coercivity, nonlinear / degree-`n` plaquette monomials, and
     perimeter-scaled `Ω((R + T - 1) / β²)` arbitrary-size planar rectangular Wilson loop
     correlator drops** (`GeneralObservableCoercivity`: `dsCasimirKernel`,
     `wilsonExpectation_sq_dsCasimirKernel_le`, `linkGibbsUpdate_fluct_ge_dsCasimirKernel_inner_sq_div`,
     `dysonSchwinger_general_C2_secondVar`, `linkGibbsUpdate_fluct_general_C2_ge_inv_beta_sq`,
     `hasSingleLinkCasimirEigen_linkGibbsUpdate`,
     `pastLinkGibbsFluctSum_ge_length_mul_of_casimirEigen`,
     `nonlinear_plaquette_mul_indep_inv_beta_sq`, `separatedPlaquetteProduct_inv_beta_sq`,
     `planarRectLoopHolonomy`, `planarRectWilsonLoopRe`, `planarRectWilsonLoopRe_gaugeTransform`,
     `planarRectWilsonLoopRe_perimeter_pastLinkGibbsFluctSum_ge_inv_beta_sq`,
     `spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq`).
   - **Full 4D Hypercubic `S₄` Axis-Permutation Symmetry, Spatial-Direction OS Reflection
     Positivity, 4D-to-3D Susceptibility Bridge, and Universal Multi-Link Casimir-Kernel
     Rung-`j` (`T_j h`) IR Coercivity** (`HypercubicSymmetryAndRungCoercivity`):
     - Exact 4D hypercubic `S₄ = Equiv.Perm (Fin 4)` symmetry of `configHaar`, `wilsonAction`,
       `partitionFunction`, `wilsonExpectation`, `wilsonCovariance`, and `wilsonVariance`
       (`permuteDim`, `permuteLinkEquiv`, `permutePlaquetteEquiv`, `pullPermute`,
       `measurePreserving_pullPermute`, `wilsonExpectation_pullPermute`,
       `wilsonCovariance_pullPermute`, `wilsonVariance_pullPermute`).
     - Spatial-direction OS reflection positivity along every axis `μ ∈ Fin 4`
       (`axisConnectedCorrelator`, `axisConnectedCorrelator_nonneg_and_unit_logConvex`), exact 4D
       axis-isotropy on symmetric tori (`hypercubic_axisConnectedCorrelator_eq_temporal`), and
       the 4D-to-3D susceptibility bridge (`hypercubic_4dSusceptibility_eq_sum_temporal_and_bounds`:
       `χ_4D = ∑_{r < 2M} C^{(0)}(r)`, `C^{(0)}(0) ≤ χ_4D ≤ (2M) C^{(0)}(0)`, and
       `χ_4D ≤ C^{(0)}(0) / (1 - q)` under exponential decay).
     - Universal `C²`-free Casimir-kernel covariance coercivity for arbitrary continuous
       observables (`wilsonExpectation_dsCasimirKernel_eq_zero`,
       `linkGibbsUpdate_fluct_ge_dsCasimirKernel_cov_sq_div`,
       `dsCasimirKernel_update_eq_of_sharedIncidentPlaquettes_empty`,
       `pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div`,
       `blockFoldedTransfer_rungFluct_ge_sum_dsCasimirKernel_cov_sq_div`), spatial-translation
       commutation with `foldedTransfer` and `blockFoldedTransfer`
       (`foldedTransfer_configTranslate_spatial`, `blockFoldedTransfer_configTranslate_spatial`),
       and extensive `1 / (L 1 * L 2 * L 3)`-free IR rung-`j` (`T_j h`) coercivity
       `((L 1 * L 2 * L 3) / 9) * (Cov_β(T_j h, dsCasimirKernel β e_j)² / (288 (N² - 1) β²)) ≤ Δ_j`
       for every spatially translation-invariant continuous observable `h` and every rung `j < M`
       (`blockFoldedTransfer_rungFluct_extensive_inv_beta_sq_of_spatialInvariant`).
   - **Exact 4D `SU(N)` Fluctuation–Dissipation Theorem, Sharp `Ω(β⁻²)` Specific-Heat Floor,
     and `blockFoldedTransfer` Covariance Self-Adjointness** (`ActionSusceptibilityAndThermodynamics`):
     - Exact β-differentiation under the 4D Haar integral (`hasDerivAt_integral_mul_boltzmannWeight`,
       `hasDerivAt_partitionFunction`, `hasDerivAt_wilsonExpectation`: `d/dβ ⟨F⟩_β = Cov_β(F, P_tot)`),
       exact fluctuation–dissipation identity `hasDerivAt_avgPlaquette`
       (`d/dβ avgPlaquette N L β = plaquetteSusceptibility4D N L β = Var_β(P_tot) / |Plaq(L)|`),
       universal Cauchy–Schwarz response bound `deriv_wilsonExpectation_sq_le_plaquetteSusceptibility4D_mul_variance`,
       exact FTC integral identity `intervalIntegral_plaquetteSusceptibility4D_eq`, and MVT upper
       bound `exists_beta_plaquetteSusceptibility4D_le`.
     - Exact single-link conditional-variance Pythagoras (`wilsonVariance_eq_linkGibbsUpdate_fluct_add`),
       arbitrary-list multi-link telescope (`pastLinkGibbsFluctSum_le_wilsonVariance`), exact
       action–Casimir covariance identity (`wilsonCovariance_totalPlaquetteSum_dsCasimirKernel`),
       volume-uniform sharp `Ω(β⁻²)` plaquette-susceptibility lower bound
       `plaquetteSusceptibility4D_ge_inv_beta_sq`
       (`((N² - 1) / (1296 N² β²)) * avgPlaquette(β)² ≤ χ_plaq^{4D}(β)`), strict positivity
       `plaquetteSusceptibility4D_pos`, strict monotonicity `avgPlaquette_strictMonoOn_Ioi`, and
       volume-uniform weak-coupling specific-heat floor `specificHeat4D_ge_const_of_weakCoupling`
       (`(N² - 1) / (5184 N²) ≤ C_v^{4D}(N, L, β)` for all `β ≥ β₀` and all `L_μ ≥ 2`).
     - Exact `L²(μ_β)` self-adjointness of `foldedTransfer` and `blockFoldedTransfer` inside
       `wilsonCovariance` (`wilsonCovariance_foldedTransfer_left`,
       `wilsonCovariance_blockFoldedTransfer_left`), and zero-slice Casimir-kernel intertwining
       `wilsonCovariance_blockFoldedTransfer_zeroSlice_dsCasimirKernel`:
       `Cov_β(T_j h, K_DS(e₀)) = Cov_β(h, foldedTransfer M (j - 1) β (K_DS(e₀)))` for every spatial
       link `e₀` at `t = 0`.
   - **Exact `β`-Derivatives of Connected Correlators and Effective Mass, Free-Energy Density
     Strict Convexity & Casimir Logarithmic Bound, and Unconditional Action-to-Spatial
     Susceptibility & Mass-Gap Ceiling** (`CorrelatorBetaDerivativeAndThermalBridge`):
     - Exact `β`-derivatives of Wilson covariance, variance, axis/temporal connected 2-point
       correlators, lattice effective mass `m_eff(β, τ) = -ln(C(β, τ+1) / C(β, τ))`, 4D plaquette
       susceptibility (exact 3rd central cumulant / skewness), and 4D specific heat
       (`hasDerivAt_wilsonCovariance`, `hasDerivAt_wilsonVariance`,
       `hasDerivAt_axisConnectedCorrelator`, `hasDerivAt_sliceConnectedCorrelator`,
       `hasDerivAt_effectiveMass_of_pos`, `hasDerivAt_plaquetteSusceptibility4D`,
       `hasDerivAt_specificHeat4D`).
     - 4D free-energy density `freeEnergyDensity4D N L β = (1 / |Plaq(L)|) ln Z(N, L, β)` with
       exact derivative `d/dβ f = avgPlaquette - 1` (`hasDerivAt_freeEnergyDensity4D`), global
       convexity on `ℝ` (`convexOn_freeEnergyDensity4D_univ`), strict convexity on `(0, ∞)`
       (`strictConvexOn_freeEnergyDensity4D_Ioi`), volume-uniform two-sided sandwich
       `-β ≤ f(N, L, β) ≤ 0` (`neg_beta_le_freeEnergyDensity4D_and_nonpos`), and volume-uniform
       Casimir logarithmic upper bound
       `f(N, L, β) ≤ -((N² - 1) / 12) ln(1 + 12 β / (N² - 1))`
       (`freeEnergyDensity4D_le_neg_casimir_log`).
     - Exact hyperplane plaquette partition identity (`sum_axisHyperplanePlaquetteSum_eq_two_mul_totalPlaquetteSum`),
       variance domination by spatial-hyperplane sums (`wilsonVariance_totalPlaquetteSum_le_sum_axisHyperplane`,
       `wilsonVariance_totalPlaquetteSum_le_four_mul_spatial_of_symmetric`), exact 4D-action to
       spatial-hyperplane susceptibility bridge
       `(3 / 2) χ_plaq^{4D}(β) ≤ (1 / (2M)³) ∑_{r < 2M} C_{O₀}(r)`
       (`three_halves_plaquetteSusceptibility4D_le_spatial_4dSusceptibility_div_vol3`),
       unconditional `Ω(β⁻²)` lower bound on the 4D spatial-hyperplane susceptibility
       `((N² - 1) / (864 N² β²)) avgPlaquette(β)² ≤ (1 / (2M)³) ∑_{r < 2M} C_{O₀}(r)`
       (`spatial_4dSusceptibility_div_vol3_ge_inv_beta_sq`), and unconditional exponential-decay
       mass-gap ceiling `1 - q ≤ (2/3) (C_{O₀}(0) / (2M)³) / χ_plaq^{4D}(β) ≤
       (864 N² β² / ((N² - 1) avgPlaquette(β)²)) (C_{O₀}(0) / (2M)³)`
       (`one_sub_decayRate_le_of_plaquetteSusceptibility4D`).
   - **Constructive Two-Sided `-Θ_N(ln β)` 4D Free-Energy Asymptotics, Infinite-Volume
     Free-Energy Limit, `O(ln β / β)` Plaquette-Defect & String-Tension Decay, and Explicit
     `β ≥ 1024 N⁵` Thresholds** (`WeakCouplingFreeEnergyAndStringTensionRate`):
     - Exact unitary Frobenius–defect identity `1 - Re Tr(W) / N = ‖W - I_N‖_F² / (2 N)`
       (`frobNormSq_sub_one_of_mem_unitaryGroup`, `plaquetteDefect_eq_frobNormSq_div`), quadratic
       plaquette-defect subadditivity (`plaquetteDefect_le_two_div_dim_mul_sum_frobNormSq`), and
       constructive compact `SU(N)` Haar Frobenius-ball lower bound
       `(K^{2 N²})⁻¹ ≤ (sunHaar N).real (sunFrobBall N (8 N² / K²))` (`sunFrobBall_measureReal_ge`).
     - Exact 4D link-to-plaquette count ratio `3 |Link4D L| = 2 |Plaquette4D L|`
       (`three_mul_card_link4D_eq_two_mul_card_plaquette4D`), constructive two-sided `-Θ_N(ln β)`
       volume-uniform free-energy enclosure
       `-1 - (4 N² / 3) ln 2 - (2 N² / 3) ln(1 + 64 N β) ≤ freeEnergyDensity4D N L β ≤ -((N² - 1) / 12) ln(1 + 12 β / (N² - 1))`
       (`freeEnergyDensity4D_ge_neg_constructive_log`, `freeEnergyDensity4D_twoSided_log_bounds`),
       1-Lipschitz equicontinuity (`abs_freeEnergyDensity4D_sub_le`), and subsequential
       infinite-volume thermodynamic free-energy limit
       `exists_subseq_thermodynamic_freeEnergyDensity4D`.
     - Free-energy convexity slope duality `1 - avgPlaquette N L β ≤ -freeEnergyDensity4D N L β / β`
       (`plaquetteDefect_le_neg_freeEnergyDensity4D_div_beta`), constructive two-sided
       `Ω(β⁻¹)`-to-`O(ln β / β)` plaquette-defect rate (`plaquetteDefect_twoSided_weakCoupling_rate`),
       explicit closed-form coupling threshold `β ≥ 1024 N⁵` (`avgPlaquette_ge_half_of_ge_explicit`,
       `specificHeat4D_and_spatialSusceptibility_ge_explicit`), and quantitative `O(ln β / β)`
       decay of the finite-loop log-per-area string tension
       `rectWilsonLoop_logPerArea_le_weakCoupling_rate`.
   - **Exact `(N² - 1)`-Dimensional `SU(N)` Lie-Algebra Haar Scaling, Comb Spanning-Tree Gauge
     Fixing, Exact `-((N² - 1)/4) ln β` 4D Free-Energy Slope & Log-Free `Θ_N(β⁻¹)` Plaquette
     Defect** (`SUNLieBallAndExactFreeEnergy`):
     - Two-sided `(N² - 1)`-dimensional `SU(N)` Haar Frobenius-ball volume sandwich
       (`sunFrobBall_measureReal_twoSided_lieDim`) via an explicit real Lie-algebra exponential
       chart `sunLieExp` and compact volumetric packing, plus single-link Gaussian Haar integral
       upper bound `integral_exp_neg_frobNormSq_le_lieDim` (`O_N(β^{-(N² - 1)/2})`).
     - 4D comb axial spanning-tree gauge fixing (`combTreeGauge`,
       `integral_gaugeInvariant_eq_combTreeProject`) fixing `(L₀ L₁ L₂ L₃ - 1)` tree links to `I_N`,
       and Stage-1 triangular Haar peeling (`inhomogeneousPartition_le_stage1_peeling`).
     - Exact `-((N² - 1)/4) ln β` 4D free-energy lower and upper bounds
       (`freeEnergyDensity4D_ge_exact_lie_slope`, `freeEnergyDensity4D_le_exact_lie_slope`),
       `O_N(1)`-tight thermodynamic free-energy limit `thermodynamic_freeEnergyDensity4D_exact_lie_slope`,
       and log-free `Θ_N(β⁻¹)` weak-coupling plaquette-defect and string-tension rate bounds
       (`plaquetteDefect_twoSided_inv_beta`, `rectWilsonLoop_logPerArea_le_inv_beta`).
   - **4D Periodic Block-Link Chessboard Reflection Positivity, Balaban Large-Field Peierls
     Exponential Concentration, and Gaussian Bochner–Fourier Elimination of `e^{-cβ}` Positive-Time
     Correlator Collapse** (`ChessboardPeierlsAndGaussianBochnerCorrelator`):
     - 1D Gaussian Bochner–Fourier representation of mid-plane crossing kernels (`cexp_gaussCoordFactor_eq_integral`),
       unitary sphere cancellation (`prod_gaussCoordFactor_eq_exp_neg_card_mul_prod`), and
       coordinate-by-coordinate inductive Bochner transfer (`bochnerPairC_prod_gaussCoordFactor_sq_le`,
       `plaquetteAvg_correlator_zero_sq_le_poly_mul_restPair_one`).
     - 4D periodic block-link reflection-positivity chessboard replication (`plaqWeightExp_chessboard_4D`)
       combined with Stage-1 Haar peeling cancellation (`wilsonExpectation_plaqWeightExp_le_of_avoid_axis3`),
       proving `β`- and `L`-uniform **Balaban large-field Peierls exponential concentration**
       (`balaban_largeField_peierls_exp_le_const`, `balaban_largeField_markov_tail_le`) and
       unconditional polynomial / `O_N(1)` bounds on `restPair`
       (`restPair_spatialPlaquette_le_const_of_log_le`, `restPair_one_one_le_poly_of_spatialBox`).
     - Unconditional polynomial-in-`β` equal-time-to-unit-time correlator ratio bounds
       (`zeroSliceSpatialPlaquette_correlator_zero_sq_le_sharp_poly_one_of_log_le`,
       `zeroSliceSpatialPlaquette_correlator_zero_sq_le_poly_one`,
       `zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_poly_one`,
       `zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_poly_one`), polynomial-in-`β⁻¹`
       positive-time correlator survival and `O_N(ln β)` lattice effective-mass ceiling
       (`weakCoupling_positiveTime_correlator_poly_lower_and_log_mass_ceiling`), and logarithmic-schedule
       continuum UV contact-term horizon vanishing
       `tendsto_octahedralPlaquette_uvContactHorizon_zero_of_log_schedule` under
       `((m_k)² ln β_k) / M_k(0) → 0`.
   - **Exact 4D Periodic Reflection-Positivity Chessboard Theorem, Multi-Plaquette Kotecký–Preiss /
     Balaban Polymer Peierls Concentration, Large-Field Percolation Suppression & Constructive
     Weak-Coupling Survival** (`ExactPeriodicChessboardAndPolymerPeierls`):
     - Exact 1D & 4D periodic reflection-positivity chessboard theorem (`periodic_chessboard_1d`,
       `planePlaqExpect_chessboard_4D`) via finite-maximizer constant-run doubling across arbitrary
       even torus side lengths `L μ = 2 * M μ` (`2 ≤ M μ`, with **zero power-of-two `2^r`
       restriction**) and arbitrary signed/inhomogeneous weights, combining OS site reflection
       (in-plane axes) and mid-plane link reflection (orthogonal axes).
     - Multi-plaquette polymer Peierls concentration (`singlePlane_polymer_peierls_exp_le`,
       `polymer_largeField_peierls_exp_le`, `polymer_largeField_simultaneous_prob_le`) and all-order
       joint multi-plaquette Frobenius curvature `O_N(β^{-k |Γ|})` moment scaling
       (`joint_plaquette_frobNormSq_moment_le`) under spatial logarithmic extent
       `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (requiring **no** `Real.log β ≤ L 0` temporal
       hypothesis), together with 4D-volume-uniform connected polymer growth
       `card_connectedPlaqPolymers_le` (`≤ 625 ^ (m - 1)`) and volume-independent exponential
       suppression of macroscopic connected large-field disorder / vortex clusters
       (`connected_largeField_polymer_cluster_prob_le`).
     - Pointwise anisotropic `O_N(β⁻¹)` individual-plaquette defect bound
       `individual_plaquetteDefect_le_inv_beta`, anisotropic even-torus rectangular Wilson-loop
       `O_N(β⁻¹)` log-per-area string-tension upper bound
       `anisotropic_rectWilsonLoop_logPerArea_le_inv_beta` (under `Real.log β ≤ (L 3 : ℝ)` alone),
       and constructive (`∃ β₀`-free) all-time polynomial positive-time correlator survival
       `constructive_weakCoupling_correlator_poly_survival_all_times` for all
       `β ≥ constructiveWeakCouplingThreshold N` and all Euclidean time lags `0 ≤ τ ≤ M 0`.
   - **Comb-Gauge Small-Field Concentration, Two-Sided `Θ_N(β⁻²)` Glueball Variance & `Θ_N(1)`
     Specific-Heat Scaling, Non-Abelian Cylinder Torellon–Collar Confinement Bridge, and
     Logarithmic-Schedule Continuum Mass-Gap Bridge** (`CombGaugeSmallFieldAndTorellonBridge`):
     - Explicit comb spanning-tree gauge transformation `combGaugeMap` / `combGaugeFix`
       (`combGaugeFix_properties`), deterministic comb-sheet Stokes inequality
       `frobNormSq_combGaugeFix_sub_one_le_combSheet`, and 4D-volume-independent `O_N(D_sp² / β)`
       link fluctuation decay & sub-Gaussian small-field 4D box concentration
       `combGaugeFix_weakCoupling_smallField_box_concentration`.
     - Constructive two-sided `Θ_N(β⁻²)` equal-time glueball variance bounds
       `weakCoupling_glueball_variance_twoSided_inv_beta_sq` and two-sided `Θ_N(1)` 4D specific-heat
       & susceptibility tail-integral bounds
       `weakCoupling_plaquetteSusceptibility_integral_and_specificHeat_twoSided`.
     - Unbroken all-axis `ℤ_N` center symmetry `wilsonExpectationC_axisPolyakovLoopC_eq_zero`,
       non-Abelian periodic cylinder trace-difference & Torellon–Collar confinement bridge
       `spatialPolyakovLoop_timeShift_and_collarVariance_bridge` (`𝔼_β[‖P_i‖²] ≤ stage1CancelRate N · (ℓ L_{i+1})² / ((1 - q) β)`),
       and 2-torus holonomy commutator & single-plane Peierls `'t Hooft` vortex-twist exponential
       suppression `torus2D_holonomy_commutator_and_vortex_suppression`.
     - Logarithmic-schedule (`((m_k)² ln β_k) / M_k → 0`) even-`spIsoTorus` 96-element
       `O_h × ℤ_2^{(C)}` (`A_1^{++}`)-certified continuous-time continuum mass-gap bridge
       `exists_subseq_spIso_A1ppCertified_continuousTime_massGap_of_singleStep_and_logSchedule`.
   - **Periodic-Torus Toron Flat-Connection Moduli & Bakry–Émery Obstruction, 4D RG Coarse
     Block-Plaquette & Block-Link Small-Field Stability, and `SU(N)`-to-Maxwell Action
     Linearization** (`ToronModuliObstructionAndMaxwellRGLinearization`):
     - Exact comb-gauge-fixed periodic-torus flat-connection (`toron`) characterization
       `toronFlatConfig_combGauge_and_flatness_iff` (`wilsonAction β (toronFlatConfig W) = 0 ↔
       ∀ μ < ν, W μ * W ν = W ν * W μ`) and dual weak-coupling obstruction
       `combGauge_toronModuli_and_bakryEmery_obstruction` (continuous `4`-parameter zero-action
       Cartan toron valley inside `combGaugeFix U = U`, plus strict negativity
       `-(12 β / N) + N < 0` of `Hess(S_W(β)) + Ric_{SU(N)}` at critical interior-link midpoint
       `θ = π` for all `β > N² / 12`, ruling out global single-scale Bakry–Émery log-concavity).
     - `b × b` coarse RG block-plaquette non-Abelian surface Stokes bound, `O_N(b⁴ / β)` variance,
       `O_N(b⁸ / β²)` fourth-moment scaling, and single-plane Peierls sub-Gaussian tail
       `coarseBlockPlaquette_stokes_and_peierls_concentration` (isolating `b⁴ ≪ β`), paired with
       deterministic Balaban / APE block-averaged link near-unitarity & invertibility (`IsUnit Ū`,
       `Ū.det ≠ 0`) and 7-path 4D stapled link exponential concentration
       `rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration`.
     - Exact `SU(N)` skew-Hermitian Frobenius Pythagoras & 4-link curvature linearization
       `unitary_skewHermitian_pythagoras_and_plaquette_linearization`, proving non-perturbative
       `O_N(D_p⁴ / β²)` `L²(μ_β)` curvature linearization and `O_N(D_p² / √β) → 0` `L¹(μ_β)`
       convergence of the `β`-scaled 4D `SU(N)` Wilson plaquette action density to the free Maxwell
       quadratic gauge action in comb gauge (`combGauge_nonAbelian_to_maxwell_action_linearization`).
   - **Complete 4D Toron Flat-Connection Moduli Classification & Lüscher Commutator Action,
     Time-Uniform Box Maxwell / Balaban Small-Field Coercivity, and Exact Newton–Schulz Unitary
     Polar RG Blocking** (`ToronModuliClassificationAndSmallFieldCoercivity`):
     - Exact Lüscher non-perturbative quartic toron commutator action on `toronFlatConfig W`,
       canonical comb-gauge toron projection `combToronModes` / `combToronProjection` with global
       4D Poincaré–Stokes inequality across all bulk and wrapping links, complete zero-action flat
       connection classification (`wilsonAction β U = 0 ↔ combGaugeFix U = combToronProjection U ∧
       ∀ μ < ν, [W_μ(U), W_ν(U)] = 0`), and dynamical `O_N(β⁻¹)` / sub-Gaussian Peierls localization
       onto `(SU(N)⁴)_{comm}` (`luscher_toron_commutator_action_and_moduli_classification`,
       `weakCoupling_toron_commutator_and_moduli_localization`).
     - Exact discrete Maxwell 1st cohomology `H¹(𝕋⁴)` (`ker(discreteExteriorDeriv) = {linearToron1Form τ}`
       on comb-tree-vanishing 1-forms) & global torus Poincaré inequality
       `discreteMaxwell_hodgeToron_cohomology_and_poincare`, together with Euclidean-time-uniform
       (`R_0`-free) strict 4D box Maxwell Poincaré and constructive Balaban small-field non-Abelian
       Wilson action coercivity `combGauge_box_timeUniform_maxwell_and_balaban_coercivity`.
     - Exact Newton–Schulz unitary polar RG block-link projection `rgPolarUnitaryProj` (strict
       `U(N)` unitarity, dimension-free closeness `q / (√2 (1 - q))`, unconditional two-sided
       `U(N)` gauge covariance, and 7-path 4D stapled block-link concentration
       `rgPolarUnitaryProj_exact_unitarity_and_staple_stability`) and coarse unitary RG-blocked
       plaquette holonomy `rgPolarBlockedPlaquette` with unconditional local `SU(N)` gauge invariance
       and 4D-volume-uniform `O_N(1 / β)` expected defect
       `rgPolarBlockedPlaquette_gaugeInvariance_and_weakCoupling_stability`.
   - **Exact Special-Unitary (`SU(N)`) Iterated Lattice RG Flow, Perimeter-Renormalized Wilson
     Loops, and Global Periodic-Torus Toron-Quotient Coercivity**
     (`SpecialUnitaryRGFlowAndGlobalToronCoercivity`):
     - Complex Hadamard determinant inequality, sharp unitary determinant Lipschitz bound
       `‖U.det - 1‖ ≤ √N ‖U - I_N‖_F`, and dimension-free (`N`-independent) special-unitary
       (`det = 1`) polar-determinant RG projection `rgSUNProj`
       (`unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability`).
     - Endomorphic single-step & `k`-step 4D `SU(N)` RG flow `rgCoarseGaugeConfig` /
       `rgIteratedGaugeConfig` on `GaugeConfig N L` with unconditional `k`-step local `SU(N)` gauge
       equivariance, unbroken `k`-step `ℤ_N` center confinement symmetry
       `⟨axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)⟩_β = 0`, exact flat-connection &
       commuting-toron fixed-point preservation, action-controlled global `L²(𝕋⁴)` link drift,
       `k`-fold Wilson action stability (`rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability`),
       and perimeter-only `O_N((R + T) / √β)` rectangular `R × T` Wilson-loop RG renormalization
       stability (`rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization`).
     - Variationally sharp all-slice Lüscher holonomy-commutator lower bound
       `(β / (2 N)) · allSliceToronCommutatorEnergy U ≤ wilsonAction β U`, global periodic-torus
       non-Abelian Poincaré–Lüscher coercivity modulo `(SU(N)⁴)_{comm}`, and `O_N(1 / β)` weak-coupling
       global moduli localization & `k`-step coarse action expectation bounds
       (`global_toronQuotient_and_allSlice_luscher_action_coercivity`,
       `weakCoupling_global_toronQuotient_and_rgIterated_action_localization`).
   - **Genuine Scale-Decimated Multi-Scale (`2^k • M → M`) `SU(N)` Lattice RG Blocking, Lüscher
     Twisted Covariant Exterior Derivative `d_W` Cohomology & Root-Mode Mass Lifting, and
     Infinite-Time-Horizon (`L_0`-Uniform) Periodic-Cylinder Balaban Coercivity**
     (`DecimatedLatticeRGAndTwistedToronCoercivity`):
     - Genuine `2×` and `2^k×` dyadic scale-decimated `SU(N)` lattice RG blocking operators
       `rgDecimatedGaugeConfig : GaugeConfig N (fun α => 2 * M α) → GaugeConfig N M` and
       `rgDyadicGaugeConfig k : GaugeConfig N (dyadicLattice k M) → GaugeConfig N M` with
       unconditional coarse-sublattice `SU(N)` gauge equivariance, single-hyperplane `ℤ_N`
       center-twist pushforward with unbroken `ℤ_N` Polyakov confinement symmetry across **all**
       `N ≥ 2` (including `SU(2)`) and all dyadic scales `k ∈ ℕ`, exact preservation `W ↦ W` of
       fundamental-group toron holonomies `toronFlatConfig W`, `(4 · (5 + 30240 N))^k` multi-scale
       action stability, and `O_N((R + T) / √β)` rescaled `(R, T)` vs. `(2R, 2T)` rectangular
       Wilson-loop RG matching (`rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling`,
       `rgDecimatedGaugeConfig_weakCoupling_plaquette_and_rescaled_wilsonLoop_matching`,
       `rgDyadicGaugeConfig_multiscale_tower_symmetry_and_action_scaling`).
     - Lüscher twisted covariant exterior derivative `twistedToronExteriorDeriv W A` (`d_W A`)
       around arbitrary toron backgrounds `W : Fin 4 → SUN N`, complete Zariski-tangent 1st
       cohomology `ker(d_W)` characterization & `W`-independent global `𝕋⁴` Poincaré inequality on
       comb-tree-vanishing 1-forms, explicit `4 (‖τ_{i_0 i_1}‖² + ‖τ_{i_1 i_0}‖²)` non-Cartan root
       zero-mode mass lifting by `π / 2` Cartan backgrounds, and exact quartic non-Abelian
       plaquette curvature linearization around `(SU(N)⁴)_{comm}`
       (`twistedToronExteriorDeriv_cohomology_modeLifting_and_plaquette_linearization`).
     - Infinite-time-horizon (`L_0`-uniform) full periodic-Euclidean-time cylinder (`x_0 ∈ ZMod (L 0)`
       unrestricted, closing the wrapping temporal seam `(x 0).val + 1 = L 0`) & global `𝕋⁴`
       (`S_max¹`) non-Abelian Balaban small-field quadratic coercivity around `combToronProjection U`
       with spatial-only constant `C_sp = (R_1 + R_2 + R_3)(R_1 + 1)(R_2 + 1)(R_3 + 1)` completely
       independent of `L_0` and exponential Peierls suppression of cylinder coercivity failure
       (`periodicCylinder_timeUniform_and_global_twistedToron_balaban_coercivity`).
   - **Balaban Block-Axial Inter-Scale `SU(N)` RG Fluctuation Separation, Volume-Free UV Mass
     Coercivity & Effective Action Sandwich, and Positive-Time Temporal Correlator Step-Ratio &
     Dyadic RG Matching** (`InterScaleRGFluctuationAndTemporalCorrelatorRatio`):
     - `2⁴` hypercube block-axial spanning-tree gauge fixing `blockAxialGaugeFix` trivializing
       `15 · ∏_α M_α` intra-block links per step, coarse-to-fine prolongation section
       `prolongCoarseConfig` / `prolongDyadicConfig k` (`rgDyadicGaugeConfig k (prolongDyadicConfig k V) = V`
       on flat configurations, exact `4^k · wilsonAction β V` tree-level action scaling), and exact
       non-Abelian inter-scale factorization
       `blockAxialGaugeFix U e = interScaleFluctuation U e * prolongCoarseConfig (rgDecimatedGaugeConfig U) e`
       (`blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling`).
     - Coarse-block adjoint covariance, flat/toron annihilation, **unconditional 4D-volume-independent
       (`M`-free) global UV mass coercivity**
       `∑_e ‖interScaleFluctuation U e - I_N‖_F² ≤ ((706176 N²) / β) · wilsonAction β U`, two-sided
       effective Wilson action sandwich, multi-scale `k`-step `dyadicTotalFluctuationSq k` vacuum
       equivalence `wilsonAction β U = 0 ↔ wilsonAction β (rgDyadicGaugeConfig k U) = 0 ∧ dyadicTotalFluctuationSq k U = 0`,
       and weak-coupling sub-Gaussian Peierls tail & `O_N(1 / β)` variance bounds
       (`interScaleFluctuation_adjointCovariance_volumeFree_coercivity_and_action_sandwich`,
       `interScaleFluctuation_weakCoupling_peierls_and_multiscale_dyadic_tower`).
     - Universal periodic-torus midpoint turnaround `1 ≤ C(M_0 + 1) / C(M_0)`, positive-time
       monotone step-ratio hierarchy `C(1)/C(0) ≤ C(τ_1 + 1)/C(τ_1) ≤ C(τ_2 + 1)/C(τ_2) ≤ 1`,
       secant-to-single-step root sharpening `exp(-ln(C(t_0)/C(m))/(m - t_0)) ≤ C(m + 1)/C(m)`,
       constructive (`∃ β₀`-free, `e^{-cβ}`-free) polynomial consecutive & multi-step ratio lower
       bounds across `0 ≤ τ < M_0`, Euclidean `timeShiftConfig` equivariance (`2^k · τ ↦ τ`),
       all-scale OS log-convexity of `O ∘ pureDyadicGaugeConfig k`, and `3520 √(N c_Stage1(N) / β)`
       weak-coupling connected temporal correlator matching between `O ∘ rgDecimatedGaugeConfig`
       and `O ∘ pureDecimatedGaugeConfig`
       (`temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds`,
       `dyadicRG_timeShift_equivariance_and_rescaled_temporalCorrelator_matching`).
   - **Balaban Block-Axial Haar Gauge Elimination, Exact Wilson-Balaban Effective RG Action,
     Orthogonal UV-IR Conditional Variance Decomposition, and Zero-Momentum Glueball Step-Ratio
     Positivity** (`BlockAxialHaarIntegrationAndEffectiveRGAction`):
     - Exact `15 + 4 + 45 = 64` block-axial link partition (`blockTreeProject`,
       `isCoarseBackboneLink`, `isUVChordLink`, `spliceCoarseBackbone`, `dressCoarseProlongation`),
       exact Haar gauge elimination `int F(blockAxialGaugeFix U) = int F(blockTreeProject U)`, and
       Fubini-Haar coarse-backbone x UV-fiber factorization
       (`blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination`).
     - Exact coarse effective RG Boltzmann weight & action (`effectiveRGBoltzmannWeight`,
       `effectiveRGAction`), partition-function conservation, coarse observable & even-time
       correlator pushforward, coarse `SU(N)^M` gauge & time-shift symmetry, unbroken `Z_N`
       Polyakov confinement, and 45-stage boundary-loss-free block-axial UV plaquette DAG peeling
       giving the matching two-sided `45(N^2 - 1)` Lie-dimensional effective action sandwich
       (`effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich`).
     - Conditional RG fiber expectation & variance (`condRGExpectation`, `condRGVariance`),
       `L^2(mu_beta)` UV-IR orthogonality, non-perturbative Law of Total Variance, orthogonal
       even-time two-point correlator decomposition
       (`condRGExpectation_orthogonal_uvIr_variance_and_correlator_decomposition`), `3(16^k - 1)`
       multi-scale dyadic UV peeling cascade eliminating comb-tree boundary surface loss down to
       the topological `3(N^2 - 1)` global toron count, coarse effective-RG OS spectral
       positivity & log-convexity inheritance, all-coupling (`beta > 0`) all-time strict
       positivity & step-ratio hierarchy of `sliceZeroMomentumOctahedralClover 0`, and 576x
       sharpened constructive (`exists beta_0`-free) `1 / (2592 N^2 beta^2)` susceptibility &
       `1 / (5184 N^2 beta^2)` positive-time drop bounds
       (`dyadicEffectiveRGTower_degreeOfFreedom_cascade_and_zeroMomentum_glueball_positivity`).
   - **Multi-Scale Conditional RG Variance Cascade, UV-Chord Glauber Coercivity & Two-Sided
     Glueball Sandwiches, and 4D-Volume-Uniform `O_{N, k}(1 / beta)` Macroscopic-Lag Correlator
     Approximation** (`MultiscaleConditionalRGVarianceAndUVFiberCoercivity`):
     - Exact non-Abelian backbone bridge `pureDecimatedGaugeConfig U ec = interScaleFluctuation U (coarseBackboneEmbed ec) * rgDecimatedGaugeConfig U ec`,
       pure `45`-chord inter-scale fluctuation `pureInterScaleFluctuation` reconstructing
       `blockAxialGaugeFix U` via `dressCoarseProlongation`, fiberwise & global `L^2(mu_beta)`
       Pythagorean variational identities, and constructive `O_N(1 / beta)` conditional RG
       variance, prolongation discrepancy, and even-time correlator bounds
       (`pureInterScaleFluctuation_backbone_bridge_and_condRGVariance_inv_beta_upper`).
     - Pointwise UV-chord invariance of `pureDecimatedGaugeConfig`, multi-link UV-chord Glauber
       orthogonal conditional-variance floor, universal UV-chord boundary coverage of every `1 x 1`
       plaquette, and constructive (`exists beta_0`-free) two-sided polynomial sandwiches for
       single plaquettes (`1 / (1152 N^2 beta^2)`), `S_3`-cubic clovers (`1 / (10368 N^2 beta^2)`),
       `O_h`-octahedral clovers (`1 / (165888 N^2 beta^2)`), and the 4D-volume-uniform (`M`-free)
       floor `(N^2 - 1) / (2592 N^2 beta^2)` on `effectiveRGExpectation beta (condRGVariance beta (sliceZeroMomentumOctahedralClover 0))`
       (`condRGVariance_uvChord_glauber_coercivity_and_twoSided_glueball_sandwich`).
     - Arbitrary-depth `k`-scale cast-free Wilson-Balaban effective-RG martingale tower
       (`rgScaleLattice`, `pureRGDecimate`, `prolongRGScale`, `iteratedPushWeight`,
       `iteratedCondExpectation`, `iteratedExpectedUVVarianceSum`), `k`-scale Tower Law,
       `L^2(mu_w)` orthogonality, `k`-scale Martingale Law of Total Variance, `k`-scale
       Pythagorean Variational Identity, and macroscopic-lag (`2^k * tau`) orthogonal temporal
       correlator cascade (`multiscaleEffectiveRG_martingale_variance_and_correlator_cascade`).
     - Color-independent `4^k` pure-decimation Wilson action stability
       `wilsonAction beta (pureRGDecimate k U) <= 4^k * wilsonAction beta U`, multi-scale
       block-axial gauge telescope `multiscaleBlockAxialGaugeFix k`, all-coupling (`beta > 0`)
       global `((64^k - 1) / 63)` & `2^k`-sublattice `((8^k - 1) / 7)` UV coercivity, and
       **4D-volume-uniform (`M`-independent)** constructive `O_{N, k}(1 / beta)` decay of
       `iteratedExpectedUVVarianceSum k`, `k`-scale prolongation discrepancy, and macroscopic-lag
       (`2^k * tau`) effective-RG temporal correlator approximation uniformly across all `tau : Nat`
       (`multiscaleCondRGVariance_volumeFree_inv_beta_decay_and_correlator_approximation`).
   - **Quadratic Plaquette Curvature RG Scaling (`Theta_{N, k}(1 / beta^2)`), All-Scale Effective-RG
     Osterwalder-Schrader Spectral Positivity & Perimeter Variance Growth, and Macroscopic-Slab
     Collar / Step-Ratio Bridges** (`QuadraticRGVarianceAndEffectiveOSCorrelator`):
     - Rung-by-rung non-negative UV variance cascade `rgRungUVVariance`, exact quadratic unitary
       trace curvature `Re Tr(g) / N = 1 - ||g - I_N||_F^2 / (2 N)`, `k`-scale prolongation
       plaquette dichotomy & `4^k` action scaling, and **sharp 4D-volume-uniform `Theta_{N, k}(1 / beta^2)`**
       two-sided multi-scale conditional RG variance & macroscopic-lag (`2^k * tau`) correlator
       sandwiches with `U2_k = (72 (1 + 256^k) exp(c_1(N)/6)) / beta^2` (`N^2`-free upper bound!)
       matching the `Omega_N(1 / beta^2)` UV-chord Glauber floors across all `k >= 1`
       (`quadraticPlaquetteCurvature_and_sharp_inv_beta_sq_multiscale_condRGVariance`).
     - All-scale (`forall k : Nat`) zero-slice spatial decimation pullback & exact non-Abelian
       `2^k x 2^k` rectangular Wilson-loop identification, coarse effective-RG OS spectral
       positivity, unit-coarse-step (`Delta tau = 1`, fine lag `2^k`) three-point log-convexity,
       midpoint turnaround & step-ratio hierarchy, and constructive (`beta >= constructiveMultiscaleThreshold N k`)
       perimeter-growing two-sided `k`-scale effective-RG variance sandwich
       `((2^k + (2^k - 1)) : Real) * ((N^2 - 1) / (2304 N^2 beta^2)) <= Var_{w_k}(P_y) <= (72 * 256^k exp(c_1(N)/6)) / beta^2`
       (`multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth`).
     - Quarter-torus (`M 0 = 4`, `L_k 0 = 4 * 2^k`) macroscopic `2^k`-rung `blockFoldedTransfer`
       3D spatial collar UV-IR variance-loss decomposition & `Omega_N(2^k / beta^2)` perimeter
       collar fluctuation, plus exact `beta^2`-cancelled coarse-to-fine macroscopic-lag (`2^k * tau`)
       single-step & multi-step effective-mass floors `exp(-ln(C_var_ub / c_IR) / (2^k tau)) <= C_F(2^k tau + 1) / C_F(2^k tau) <= 1`
       instantiated unconditionally for `zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`,
       `zeroSliceOctahedralScalarPlaquette`, and `sliceZeroMomentumOctahedralClover 0`
       (`multiscaleSlabCollarVariance_decomposition_and_macroscopicLag_stepRatio_bridge`).
   - **Direct Coarse-Scale Effective-RG Temporal Correlator Polynomial Lower Bounds, Arbitrary-Size
     Rectangular Wilson-Loop Sharp Perimeter Bochner Transfer, and `L^2(w_k)` Covariance Projection**
     (`CoarseEffectiveRGCorrelatorFloorAndStepRatioBridge`):
     - Arbitrary-size `R x T` spatial rectangular Wilson loop sharp `2 N^2 (R + T)`-degree
       Bochner-Fourier inequality
       `(C_{W_{R x T}}(0))^2 <= rectLoopSharpPolyConst N R T * beta ^ (2 N^2 (R + T)) * C_{W_{R x T}}(1)`
       eliminating the exponential `e^{2(R + T) beta}` UV factor via 4D chessboard Peierls
       concentration on box `![2, R + 1, T + 1, 1]`, plus all-time (`0 <= tau <= M 0`) constructive
       polynomial survival and consecutive step-ratio floors
       (`planarRectWilsonLoopRe_sharp_perimeter_bochner_and_allTime_correlator_survival`).
     - Direct 4D-volume-uniform (`M`-independent) constructive polynomial lower bounds on coarse
       effective-RG temporal correlators `weightedConnectedCorrelator wk (zeroSliceSpatialPlaquette y) tau`
       across all scale depths `k : Nat` and all coarse times `0 <= tau <= M 0` (plus all-time
       `forall tau : Nat` strict positivity, coarse step-ratio sandwiches, and closed-loop
       unconditional macroscopic-lag `2^k * tau` fine step-ratio bounds discharging `c_IR` directly
       in Module #45's bridge: `coarseEffectiveRG_correlator_allTime_poly_lower_and_stepRatio_bounds`).
     - Exact `k`-scale `L^2(w_k)` covariance projection identity
       `Cov_{w_k}(E_k, G) = Cov_beta(F, G o pureRGDecimate k)`, Cauchy-Schwarz coarse variance
       projection floor `(Cov_beta(F, G o pureRGDecimate k))^2 <= Var_{w_k}(E_k) * Var_{w_k}(G)`,
       and constructive `O_{N, k}(1 / beta^2)` two-sided coarse temporal correlator envelopes across
       all canonical `0^{++}` glueball channels
       (`iteratedCondExpectation_covariance_projection_and_coarseCorrelator_floors`).
   - **4D-Volume-Uniform `Omega_N(2^k / beta^2)` Coarse Zero-Momentum `0^{++}` Glueball
     Susceptibility, Four-Edge Rectangular Wilson-Loop Casimir Covariance, Quarter-Torus `2^k`-Rung
     3D Collar Coercivity, and All-Scale Weak-Coupling All-Time Positivity**
     (`CoarseZeroMomentumGlueballSusceptibilityAndCollarCoercivity`):
     - Orientation-reversal holonomy inversion, all-four-edge `HasSingleLinkCasimirEigen` (`-((N^2 - 1) / N)`),
       general `C^2` Dyson-Schwinger Casimir-kernel covariance, and constructive all-plane
       `2^k x 2^k` rectangular Wilson-loop alignment & `O_N(256^k / beta^2)` quadratic concentration
       (`planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance`).
     - Exact axis-`1` coarse-backbone 4-plaquette Casimir covariance formula, 4D-volume-uniform
       (`M`-independent) `Omega_N(2^k / beta^2)` coarse zero-momentum `0^{++}` glueball
       (`sliceZeroMomentumOctahedralClover 0`) positive-time correlator drops, variance &
       susceptibility floors, `beta^2`-cancelled multiplicative contractions, and quarter-torus
       (`M 0 = 4`) `2^k`-rung 3D slab collar fluctuation bounds
       (`coarseZeroMomentumGlueball_2pow_susceptibility_and_collarCoercivity`).
     - All-scale (`forall k : Nat`), weak-coupling (`2 <= beta`), all-time (`forall t, tau : Nat`)
       strict positivity `0 < weightedConnectedCorrelator wk O_zm tau`, unconditional OS midpoint
       turnaround & consecutive step-ratio monotonicity, and strict coarse glueball effective mass
       `0 < -Real.log (C_c 1 / C_c 0)`
       (`coarseZeroMomentumGlueball_allScale_weakCoupling_allTime_positivity_and_hierarchy`).
   - **Full 96-Element `O_h x Z_2^(C)` (`A_1^(++)`) & 4D Hypercubic `S_4` Multi-Scale RG
     Equivariance, Coarse Octahedral `0^(++)` Glueball `Omega_N(2^k / beta^2)` Coercivity & All-Time
     Polynomial Survival, and `huv_log`-Free Dyadic Effective-RG Continuum Mass-Gap Bridge**
     (`OctahedralRGSymmetryAndMultiscaleContinuumBridge`):
     - Cast-free torus reindexing `reindexSite` / `reindexGaugeConfig` (`spIsoTorus_eq_rgScaleLattice`,
       `spIsoPureRGDecimate k`), all-scale (`forall k : Nat`) equivariance of `pureRGDecimate k`,
       `iteratedPushWeight k (boltzmannWeight beta)`, and `iteratedCondExpectation k (boltzmannWeight beta)`
       under `chargeConjConfig`, `spatialReflectConfig i`, all `24` 4D hypercubic permutations
       `pullPermute N _ sigma`, and all `96` elements of `OctahedralChargeGroup96 = O_h x Z_2^(C)`
       (`A_1^(++)` quantum-number preservation along `F |-> E_k` and `C = +1` vs. `C = -1` coarse
       `L^2(w_k)` superselection orthogonality:
       `multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry`).
     - Exact axis-`1` coarse-backbone Casimir covariance (`0` checkerboard loss across all `k : Nat`),
       4D-volume-uniform (`M`-independent) `Omega_N(2^k / beta^2)` positive-time drops & two-sided
       variance sandwiches (`8x` sharper at `k = 0`), `Real.log beta <= L`-free multi-loop localized
       Bochner-Fourier polynomial transfer, all-time (`0 <= tau <= M_half 0` and `forall tau : Nat`)
       polynomial survival & strict positivity (`2 <= beta`), and closed-loop macroscopic-lag
       (`2^k * tau`) fine step-ratio bounds for `zeroSliceCubicScalarPlaquette` and 96-element
       `A_1^(++)` `zeroSliceOctahedralScalarPlaquette`
       (`coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival`).
     - Canonical physical dyadic RG scale selector `dyadicPhysicalRGScale d_RG a` (`dyadicFloorLog2`,
       `d_RG / 2 < (2^k : Real) * a <= d_RG`), coarse effective-RG OS midpoint-to-all-time
       exponential upgrade (`C^{w_k}_O(M_0) <= q_RG^{M_0} Var(O) => C^{w_k}_O(tau) <= q_RG^tau Var(O)`),
       and **`huv_log`-free, `htemp_log_sched`-free, `hsingle_step`-free continuous-time `A_1^(++)`
       continuum mass-gap bridge** (`0 < (-ln q_RG) / d_RG <= (-ln q_RG) / delta_RG <= m_gap <= (-ln c_step) / delta_RG`)
       for both macroscopic physical-scale `O_oct o spIsoPureRGDecimate k_n` and microscopic
       `zeroSliceOctahedralScalarPlaquette 0` via `E_eff n`
       (`dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge`).
   - **Coarse Effective-RG 4D/3D Spacetime Susceptibility, Mass-Tilted Susceptibility `<->`
     Exponential Clustering Equivalence, Spatial-Direction Coarse OS Positivity, `V3_c`-Free
     Zero-Momentum `0^(++)` Glueball Contraction, and Unshifted-`delta_RG` Multi-Channel
     `OSQuotientSpace` Continuum Mass-Gap Bridge**
     (`CoarseEffectiveRGSusceptibilityAndOSQuotientBridge`):
     - All-scale (`forall k : Nat`) 4D coarse lattice translation (`configTranslate z`)
       equivariance of `pureRGDecimate k`, `iteratedPushWeight k`, and `iteratedCondExpectation k`,
       exact 4D-to-3D coarse temporal susceptibility identity & reflection-folded decomposition
       (`coarseTimeSumObservable`, `coarseTemporalSusceptibility`, `coarseMassTiltedSusceptibility`),
       sharp `(1 + q_RG) / (1 - q_RG)` ceiling & converse Markov-OS `Xi_RG / (2 tau)` decay, exact
       two-way (`<->`) equivalence between uniform exponential coarse midpoint decay and uniform
       finite mass-tilted coarse RG susceptibility, and spatial-direction (`mu : Fin 4`) coarse OS
       positivity, log-convexity & 4D hypercubic isotropy (`weightedAxisConnectedCorrelator`,
       `coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence`).
     - Universal (`m`- and `M`-independent) 1D and 3D `L^1` periodic torus geometric-sum bounds
       `<= (1 + q_sp)/(1 - q_sp)` and `<= ((1 + q_sp)/(1 - q_sp))^3` (`torusAxisDist`,
       `torusSpatialL1Dist`), exact all-lag 3D spatial & 4D spacetime two-point covariance
       decompositions for `sliceZeroMomentumOctahedralClover 0`, unconditional `Omega_N(2^k / beta^2)`
       3D & 4D coarse susceptibility floors, and `V3_c`-free (`M`-independent), `beta`-independent
       multiplicative positive-time contraction under equal-time spatial clustering
       (`coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction`).
     - Unshifted-`delta_RG in [d_RG / 2, d_RG]`, factor-2-free, `huv_log`-free, `htemp_sched`-free,
       `hsingle_step`-free, `huv_os`-free multi-channel `OSQuotientSpace hGamma` + continuous-time
       `H_cont` continuum mass-gap bridge (`Gamma none none r = H_cont (r * delta_RG)`,
       `|Gamma o1 o2 r| <= q_RG^r`, `C = +1` vs. `C = -1` Hilbert-space superselection
       orthogonality, `c_RG <= ||T_1||_op <= q_RG < 1`,
       `0 < (-ln q_RG) / d_RG <= (-ln q_RG) / delta_RG <= Delta_OS(delta_RG) <= m_gap <= (-ln c_RG) / delta_RG`),
       plus the lossless `Xi_exp`-free mass-tilted coarse RG susceptibility master corollary
       `0 < mu_RG / d_RG <= mu_RG / delta_RG <= Delta_OS(delta_RG) <= m_gap <= (-ln c_RG) / delta_RG`
       (`dyadicPhysicalRGScale_susceptibility_and_osQuotient_continuum_massGap_bridge`).
   - **Two-Loop Asymptotic-Freedom RG Scale-Depth & Perturbative Anti-Screening, Physical-Block
     3D Collar-to-Coarse Contraction & Transverse Spacetime Isotropy, and `c_RG`-Free Multi-Channel
     `OSQuotientSpace` Continuum Mass-Gap & Non-Triviality Equivalence**
     (`PhysicalScaleRGCollarContractionAndDimensionalTransmutation`):
     - Exact dyadic physical-scale additivity `dyadicPhysicalRGScale (2^m * d_RG) a = dyadicPhysicalRGScale d_RG a + m`,
       closed-form logarithm of `twoLoopLatticeSpacing N Lambda_L beta`, non-asymptotic two-sided
       two-loop RG running-step & dimensional-transmutation block-size sandwiches, exact
       asymptotic-freedom linear running slope `12 pi^2 / (11 N^2 ln 2)`, computable UV perturbative
       RG horizon `uvPerturbativeRGScale N beta` (`1 / (4 ln 2)` logarithmic growth, scale separation
       `r_UV(beta) / k_phys(beta) -> 0`), and unconditional (`beta`-only, 4D-volume-uniform)
       `Omega_N(beta^{-7/4})` variance, positive-time drop, and 4D susceptibility lower bounds
       (`beta^2 Var_{w_{r_UV(beta)}}(O_{0^{++}}) >= c_anti(N) beta^{1/4} -> +infty`:
       `asymptoticFreedom_dyadicPhysicalRGScale_and_uvPerturbative_antiScreening`).
     - Coarse spatial-boundary-collar covariance contraction `HasCoarseSpatialBoundaryCovarianceDecay`
       and planar spatial clover `zeroSlicePlanarSpatialClover`, proving that physical-block (`2^k`)
       `HasSpatialCollarConditionalVarianceFloor` simultaneously yields step-by-step and antipodal
       `(0, M_0)` coarse collar contraction, all-channel coarse exponential clustering &
       susceptibility ceilings, and simultaneous microscopic `1 x 1` fine-lattice even-time
       exponential clustering (with converse sufficiency of single-pair antipodal `(0, M_0)` coarse
       collar contraction), plus all-lag coarse OS positive-semidefinite bilinear Cauchy-Schwarz and
       4D-symmetric `Equiv.swap 0 1` equal-time 3D spatial dominance of `O_oct` by
       `weightedAxisConnectedCorrelator wk 1 O23`
       (`coarseEffectiveRG_physicalBlockCollar_and_transverseIsotropy_reduction`).
     - Single-input (`c_RG`-free & per-channel-hypothesis-free) variance-normalized multi-channel
       `OSQuotientSpace hGamma` construction from physical-block 3D spatial-collar contraction alone
       (`|Gamma o1 o2 r| <= q_RG^(r + 1)`, `(Gamma o o 0)^(r + 1) <= Gamma o o r`,
       `osQuotientShiftOpNorm hGamma hbd 1 <= q_RG < 1`, simultaneous physical-unit microscopic
       fine-lattice clustering at rate `(-ln q_RG) / d_RG`), exact 3-way `0^(++)` non-triviality
       equivalence `osChannelClass hGamma none != 0 <-> 0 < Gamma none none 0 <-> exists c_RG > 0, ...`,
       automatic spectral-gap sandwich for any surviving channel, and per-channel-hypothesis-free
       `H_cont` + `OSQuotientSpace` unification
       (`physicalScaleCollar_varianceNormalized_osQuotient_and_nontriviality_iff`).
   - **Multi-Scale RG Semigroup Composition, Non-Abelian 3D Cylinder-Wall Loop Smoothness,
     Constructive Intermediate-Scale Dirichlet & Multi-Site/Two-Slice Schur-Clustered Collar
     Coercivity, and Sharpened `8^k / beta` Static-Variance Continuum Mass-Gap Closure**
     (`MultiscaleRGSemigroupAndCylinderWallSmoothness`,
     `ConstructiveIntermediateDirichletAndCollarCoercivity`,
     `MultiSiteCollarCoercivityAndStaticVarianceAmplification`):
     - Exact `(m + r)` multi-scale Wilson-Balaban RG semigroup composition (`rgScaleLattice_add`),
       sub-horizon UV convergence + simultaneous `Omega_N(beta^{-15/8})` anti-screening at
       `halfUVPerturbativeRGScale`, non-Abelian 3D cylinder-wall Wilson-loop curvature bound
       (`temporalWallPlaquette`), `4^k`-sharpened `N^2`-cancelled `O_N(64^k / beta^2)` single-step
       `L^2(mu_beta)` loop smoothness, exact coarse temporal Dirichlet identity
       (`coarseUnitStepDirichletEnergy`) & dyadic subdivision survival sandwich, and inter-scale
       coarse collar amplification (`r_n -> k_n`)
       (`multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence`,
       `cylinderWall_loopSmoothness_and_dyadicSubdivision_survival_sandwich`,
       `interScale_collarAmplification_and_dirichletSmoothness_continuum_massGap_bridge`).
     - Multi-step `L^2(mu_beta)` temporal telescoping (`<= T^2 * E_beta[(F - F o T^1)^2]`),
       constructive `4^m`-sharpened (`64^m * 256^r / beta^2`) intermediate-scale coarse Dirichlet
       energy ceiling, unconditional two-sided `Omega_N(2^r / beta^2)` Dirichlet sandwich, and
       color-free (`N`-independent) `384 / beta -> 0` sub-horizon ceiling + `Omega_N(beta^{-15/8})`
       floor (`constructiveIntermediateScale_dirichletSmoothness_and_subHorizon_sandwich`);
       zero-loss amplification of fine-lattice `HasSpatialCollarConditionalVarianceFloor` from
       intermediate dyadic thickness `2^r` (`1 <= r <= k`) to physical thickness `2^k` and
       unconditional `beta`-independent (`beta^{-2}`-cancelled) `blockFoldedTransfer`
       conditional-variance ratio floors across all collar thicknesses `1 <= ell <= 2^k M_half 0`
       (`spatialPlaquetteCollarContractionFactor`, `cubicGlueballCollarContractionFactor`,
       `octahedralGlueballCollarContractionFactor`,
       `intermediateScale_fineCollar_amplification_and_betaFree_varianceRatio_coercivity`); and
       complete elimination of dynamic/time-shifted hypotheses (`coarseUnitStepDirichletEnergy`,
       `c_RG`, `hsingle_step`) via purely static equal-time (`t = 0`) coarse variance scaling
       `staticGlueballVarianceDirichletFloor` (`O_N(128^{k_n} / beta_n^2) << O_N(256^{k_n} / beta_n^2)`,
       headroom `Omega_N(2^{k_n}) -> +infty`) closing
       `0 < gamma_phys <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= K_phys`
       (`staticVarianceAndIntermediateFineCollar_continuum_massGap_bridge`).
     - Universal matrix trace-Frobenius inequality `(X.trace.re / N - Y.trace.re / N)^2 <= frobNormSq (X - Y) / N`,
       Stokes-area-free `N`-cancelled `(96 * (R^2 + S^2) * exp(c_1(N)/6)) / beta` single-step loop
       smoothness & unified UV-IR `min (O_N(64^m * 256^r / beta^2)) (O_N(4^m * 16^r / beta))`
       intermediate-scale coarse temporal Dirichlet envelope, and full 4-edge (`4 * (2^k - 2)`),
       3-spoke cubic (`3 * (2^k - 1)`), and 6-spoke 3D octahedral (`6 * (2^k - 1)`) `2x` / `3x` / `6x`
       sharpened static coarse variance & `beta`-free `blockFoldedTransfer` contraction factors
       (`sharpenedSpatialPlaquetteCollarContractionFactor`,
       `sharpenedCubicGlueballCollarContractionFactor`,
       `sharpenedOctahedralGlueballCollarContractionFactor`,
       `directTraceCylinderWall_and_multiSpoke_staticVariance_amplification`);
       sign-cancellation-free arbitrary-coefficient (`forall c_0`, `forall c_plus c_minus`)
       multi-site & joint two-slice (`{x_0 = k_0, x_0 = 2 Mfine - k_0}`) `beta`-free
       `blockFoldedTransfer` variance-ratio floors on `L^infty`-separated coarse sublattices
       (`IsCoarseLInfSeparated`, `multiSiteTwoSliceCollarContractionFactor`) plus the
       `|S|`-independent, 4D-volume-uniform Schur `ell^2 -> ell^2` spatial-clustering upgrade
       (`schurClusteredTwoSliceCollarContractionFactor`,
       `multiSiteAndTwoSliceCollar_betaFree_varianceRatio_and_schurClustering`); and the
       unified UV-IR `sharpenedStaticGlueballVarianceFloor` (`O_N(8^{k_n} / beta_n)` vs.
       `O_N(128^{k_n} / beta_n^2)` and `O_N(256^{k_n} / beta_n^2)`, achieving
       `24 * 16^{k_n} / beta_n -> +infty` reduction and `Omega_N(32^{k_n} / beta_n) -> +infty`
       headroom beneath `V_ceil`) closing `osChannelClass hGamma none != 0` and
       `0 < gamma_phys <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= K_phys`
       (`sharpened8PowStaticVariance_and_fineCollar_continuum_massGap_bridge`).
   - Common-subsequence `δ` vs. `2δ` continuous-time shift-ratio identity, quantitative floor
     `exp(-B_step) ≤ H_δ(δ)`, and physical effective-mass equality
     `exists_subseq_spIso_singleStep_delta_and_twoDelta_shiftIdentity_and_same_massGap`:
     along a single extracted subsequence `φ`, both continuous-time correlators `H_δ` (normalized
     at `m_k`, `m_k a_k → δ`) and `H_{2δ}` (normalized at `2 m_k`, `2 m_k a_k → 2δ`) converge
     uniformly on every compact `[0, T]` with `0 < exp(-B_step) ≤ H_δ(δ)`, two-sided continuous-time
     exponential sandwiches `exp(-(B_step / δ) * t) ≤ H_δ(t), H_{2δ}(t) ≤ exp(-((-ln q₀) / d_blk) * t)`,
     exact shift-ratio relation `H_{2δ}(t) = H_δ(t + δ) / H_δ(δ)` for all `t ≥ 0`, and identical
     physical effective mass `m_gap(2δ) = m_gap(δ)` bounded by
     `0 < (-ln q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd (2 * δ) ≤ m_gap ≤ B_step / δ` within
     the unified `Option ι` finite-channel-family quotient `OSQuotientSpace hΓ`.
   - Joint patch-and-shell overlapping-block detectability, radius-6 mod-5 `A₄` rational certificate,
     and renormalization-free (`Z ≡ 1`) two-scale continuum OS mass-gap bridge
     (`JointPatchShellDetectabilityAndBoxFlowContinuumBridge`):
     exact rational `LDLᵀ` four-square decomposition `mod5Sigma_eq_four_rational_squares` with
     pivots `(1, 9/25, 7/180, 1/28)` and `L²(μ_β)` positivity
     `wilsonExpectation_mod5Sigma_quadratic_nonneg`; kernel-verified `996`-tuple radius-6 `A₄`-patch
     certificate (`radius6_certificate_exact_checks`, `radius6_gamma_eq_and_pos`:
     `d₀ = 44455583 / 788232500`, `L = 8682000 / 5922871`, `γ₆ = 947339 / 534125884 > 0` at
     `θ = 57 / 1000`); positive-square auxiliary spectral-gap reduction
     `jointPatchShell_positiveSquare_auxGap_of_globalSum`; arbitrary-order Anshu–Arad–Vidick
     overlapping-projector detectability and two-collar bulk contraction
     (`orderedProjectorSweep_telescoping_normSq`, `orderedProjectorSweep_detectability_le`,
     `hasSpatialBoundarySliceCovarianceDecay_of_overlappingProjectorDetectability`,
     `hasCenteredGaugeInvariantSlabCovarianceDecay_of_overlappingProjectorDetectability`); and
     renormalization-free `2 × 2` OS Hankel sandwich `c₀² ≤ osCorrelator N L β F 0 ≤ 1`
     (`osCorrelator_zero_ge_sq_of_variance_le_one`) wired into the two-scale continuum OS mass-gap
     and finite-mass-ceiling theorem
     `exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness`.
   - Multi-step open-box 4D `SU(N)` Lie-exponential Wilson flow, exact steepest-descent action
     derivative, continuous smoothed marginal-rank witness (`Var_β ≤ 1`), and concrete two-scale
     continuum OS mass-gap bridge (`OpenBoxSmoothedFlowAndRankWitnessContinuumBridge`):
     traceless Hermitian `𝔰𝔲(N)` force projection `suForceProj` with `SU(N)` adjoint conjugation
     equivariance (`suForceProj_conj_sun`, `sunExp_conj_sun`); exact single-link steepest-descent
     Wilson-action derivative `hasDerivAt_boxWilsonAction_singleLink_flow_zero`
     (`-(1 / N) ∑_{i, j} ‖(suForceProj M)_{i j}‖² ≤ 0`); `S`-step open-box Lie-group exponential
     Wilson flow `openBoxLieFlow` and flowed plaquette defect `openBoxFlowPlaquetteDefect` with
     all-step 4D OS positive-window locality
     `isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect`; and continuous odd clamped
     marginal-rank witness `smoothedMarginalRankWitness` (`F_ε(U) = √3 · 𝔼_{U' ∼ μ_β}[K_ε(Y(U) - Y(U'))]`,
     `ε > 0`) resolving the empirical-CDF discontinuity obstruction on compact `GaugeConfig N L`
     with exact mean zero (`wilsonExpectation_smoothedMarginalRankWitness_eq_zero`), `S₃`
     triple-cyclic universal variance bound `wilsonVariance_smoothedMarginalRankWitness_le_one`
     (`Var_β(F_ε) ≤ 1`), and concrete end-to-end continuum OS mass-gap theorem
     `exists_continuum_osQuotient_twoSidedMassGap_of_openBoxFlow_smoothedRank`.
   - Concrete 4D `SU(N)` region conditional Gibbs projections, non-divisible periodic range-metric
     overlapping block geometry, finite-volume `ker(H) = ℝ · 1` moment-ratio spectral-gap bootstrap,
     and paired `(J) + (U)` continuum OS mass-gap sandwich
     (`OverlappingBlockJointPatchShellAndContinuumBridge`):
     arbitrary-region `SU(N)` conditional Gibbs expectations `regionGibbsProject` and residuals
     `regionGibbsResidual` (`regionGibbsProject_subset_left`, `regionGibbsProject_subset_right`,
     `regionGibbsProject_gaugeTransform`, `regionGibbsProject_zero_comm`, and all-coupling
     plaquette-disjoint Fubini commutation `regionGibbsProject_comm_of_plaquetteDisjoint`,
     `regionGibbsResidual_comm_of_plaquetteDisjoint`); 4D periodic `BlockGrid4D k` range metric
     `gridRangeDist` and rational-radius `9 / 10` link blocks `overlapBlockLinks` without requiring
     `k μ ∣ L μ` (`exists_mem_overlapBlockLinks`,
     `arePlaquetteDisjoint_overlapBlockLinks_of_two_le`, `card_gridRangeDist_le = (R + 1)^5 - R^5`,
     `card_gridRangeDist_eq_one = 30`, two-collar separation
     `not_both_foldedBoundarySpatialCollars_of_mem_overlapBlockLinks`), instantiating
     `WilsonOverlappingProjectorFamily` directly via `overlapBlockProjectorFamily` and
     `overlapBlockConflictBool_degree_le_thirty`; 4D grid-summed local `9,031`-block
     `HasJointPatchShellCoercivity` reduction `auxBlockHamiltonian_sq_ge_of_jointPatchShell`
     (`all996_nat_verified` with zero axioms, unconditional all-torus `β = 0` witness
     `hasJointPatchShellCoercivity_zero_coupling` at `θ = 1 / 4`); 100%-coverage Efron–Stein +
     monotone moment-ratio spectral-gap bootstrap `auxBlockHamiltonian_dirichlet_ge_of_sq_ge`
     upgrading `H² ≥ γ H` directly to `⟨u, H u⟩ ≥ γ ‖u‖²` on `1⊥`, 30-neighbor collar contraction
     `hasSpatialBoundarySliceCovarianceDecay_of_jointPatchShell`, and full 4D bulk slab decay
     `hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell`; and canonical `5`-divisible
     block grids `canonicalBlockGridCount` wired with bounded-variance positive-window overlap
     `osCorrelator_zero_sandwich_of_boundedVariance_and_stepFloor` into the two-sided continuum OS
     mass-gap theorems
     `exists_subseq_continuum_osQuotient_massGap_of_jointPatchShell_and_boundedWindow` and
     `exists_subseq_continuum_osQuotient_massGap_of_targetJointPatchShell_and_boundedWindow`
     (`q_J = jointPatchShellTargetContraction = √(480713295600 / 480714242939) < 1`).
   - Volume-uniform two-coupling Holley–Stroock perturbation of Joint Patch-Shell coercivity,
     unconditional positive-coupling all-torus 4D bulk slab contraction, and unified concrete
     `(J) + (U)` continuum OS mass-gap master bridge
     (`PositiveCouplingPatchShellPerturbationAndUnifiedBridge`):
     4D-volume-independent incident-plaquette and `9,031`-block patch+shell cardinality bounds
     (`card_regionIncidentPlaquettes_le_six_mul_card`, `card_overlapBlockLinks_le`,
     `card_patchShellLinks_le`, `card_regionIncidentPlaquettes_patchShellLinks_le ≤ 280900224 * b^4`),
     exact relative conditional-Gibbs factorization
     `regionGibbsProject_sub_eq_project_residual` (`(P_{S, β₂} - P_{S, β₁}) f = P_{S, β₂}(Q_{S, β₁} f)`)
     and `regionGibbsProject_superset_sq_residual_sub_le`, two-coupling `(J)` transfer
     `hasJointPatchShellCoercivity_of_near_coupling`, unconditional all-torus interacting
     positive-coupling satisfaction of `(J)` and 4D bulk slab decay across
     `|β| ≤ jointPatchShellPositiveCouplingRadius b` (`β_J(b) > 0` independent of `L` and `N`,
     `hasJointPatchShellCoercivity_target_of_abs_beta_le`,
     `hasCenteredGaugeInvariantSlabCovarianceDecay_of_abs_beta_le_jointPatchShell`), and unified
     concrete `(J) + (U)` continuum OS mass-gap master bridge
     `exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank`.
   - Doob–Lyapunov positive ground-state shell healing criterion and sweep-free arbitrary-density /
     Taylor-polynomial finite-model enclosure for Joint Patch-Shell coercivity
     (`PositiveLyapunovAndArbitraryDensityPatchShellBridge`):
     conditional Doob–Lyapunov residual drift bound `regionGibbsProject_sq_residual_ge_lyapunov_drift`
     and positive test-function sufficient criterion `hasJointPatchShellCoercivity_of_positive_lyapunov`;
     arbitrary-density Bayes–Kallianpur–Striebel region projections `weightedRegionProject` and
     measure-independent single-block and commuting-pair variational characterizations
     (`weightedRegionProject_sq_residual_le_of_compl`,
     `weightedRegionProject_sq_doubleResidual_le_of_comm`), sweep-free radius-6 multiplicative
     enclosure `hasJointPatchShellCoercivity_of_weightedModel_enclosure` (`sweepFreePatchShellFactor`,
     `jointPatchShellGap_sweepFree_oneMicro_pos`,
     `hasCenteredGaugeInvariantSlabCovarianceDecay_of_weightedModel_oneMicro`), and volume-free
     strictly positive degree-`m` Taylor plaquette polynomial truncation
     `patchTaylorBoltzmannWeight` (`one_sub_truncExpPoly_mul_exp_neg_bounds`,
     `patchTaylorBoltzmannWeight_ratio_bounds`).
   - Perron–Schur positive-vector matrix criteria, reversible Feynman–Kac occupation bounds, and
     4D-volume-free two-box marginal comparison for `(U)`
     (`JointPatchShellMatrixCriteriaAndTwoBoxRankComparisonBridge`):
     two-sided Perron–Schur diagonal-scaling sum-of-squares identity
     `perronSchur_quadratic_eq_sum_squares` and pairwise residual-cosine coercivity
     `hasJointPatchShellCoercivity_of_perronSchur_certificate`
     (`hasCenteredGaugeInvariantSlabCovarianceDecay_of_perronSchur_certificate`); reversible
     positivity-preserving sub-Markov semigroup contraction `IsWilsonSubMarkovSymmetric`
     (`l2_sq_le_of_sup_one_le`, `dirichlet_ge_of_sup_one_le`, `potentialSandwich`, `iterate`) and
     certified `T = 3, τ = 1 / 4, m_3 ≥ 75 / 1000` chord bound
     `occupationChordLowerBound_three_quarter_gt`; and `L¹` observable perturbation, volume-free
     two-box marginal total-variation comparison
     `osCorrelator_smoothedMarginalRankWitness_ge_of_twoBox_marginal_tv`, threshold quadrant
     concordance `osCorrelator_smoothedMarginalRankWitness_ge_of_threshold_concordance`, and
     upgraded two-scale master bridge
     `exists_continuum_osQuotient_massGap_of_jointPatchShell_and_twoBoxMarginalComparison`.
   - Exact non-perturbative 4D-to-3D block-boundary interface reduction, single-vertex star gauge
     absorption, `O(b³)` surface-area scaling, and compact `SU(N)` finite-anchor 3D-interface
     shifted-Taylor enclosure (`BoundaryInterfaceReductionAndFiniteTensorEnclosure`):
     mask-cell Fubini commutation `regionGibbsProject_patchDiscardedInteriorLinks_comm_block`,
     automatic discarded-sector coercivity `patchShell_coercivity_of_blockProject_eq_zero`, exact
     4D-to-3D equivalence `hasJointPatchShellCoercivity_iff_boundaryReduced`, global 3D-skeleton
     gap bound `auxBlockHamiltonian_dirichlet_ge_of_globalSkeletonSqGe`, single-site star Haar
     gauge projection `vertexStarGaugeProject` (`regionGibbsProject_comp_vertexStarGaugeProject`,
     `regionGibbsProject_pureGaugeStarFluctuation_eq_zero`), strict `O(b³)` 3D interface ceiling
     `card_patchRetainedBoundaryLinks_canonical_le_cubic` (`≤ 255982518000 * b ^ 3`), unconditional
     finite `(h / 2)`-anchor dictionary `exists_finiteSUNAnchorNet` and continuous `conv(SU(N))`
     partition-of-unity interpolant `anchorInterpMatrix` (`posTaylorAnchorInterfaceWeight`,
     `boltzmannWeight_posTaylorAnchorInterfaceWeight_splice_sandwich`), boundary-reduced weighted
     enclosure `hasJointPatchShellCoercivity_of_weightedBoundaryReducedEnclosure`,
     `hasJointPatchShellCoercivity_of_canonicalAnchorInterfaceTaylorModel`, and continuum OS
     mass-gap bridge
     `exists_continuum_osQuotient_massGap_of_finiteAnchorInterface_and_openBoxSmoothedRank`.
   - Bounded smooth-hinge shell healing, first-order linear-to-quadratic patch gap relaxation,
     arbitrary-margin Galerkin finite-subspace sufficiency, and exact Fubini–Hoeffding–Lehmann
     positive-quadrant-dependence (`PQD`) bounds for `(U)`
     (`HybridShellHealingLinearGapAndQuadrantDependenceBridge`):
     tail-safe globally bounded smooth-hinge Lyapunov family `boundedHingeLyapunov`
     (`regionGibbs_one_sub_div_boundedHingeLyapunov_ge`,
     `regionGibbs_one_sub_div_ge_of_bounds`), exact completing-the-square linear-gap identity
     `regionGibbsProject_activePatch_linearGap_exact_identity` (`patchLinearDiffQuad`,
     `rad6WeightW_sub_twoThirds_rad6WeightY_ge`), 3D-boundary-reduced hybrid coercivity
     `hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov`
     (`hasCenteredGaugeInvariantSlabCovarianceDecay_of_boundaryReduced_hybrid_linearGap_and_lyapunov`),
     arbitrary-margin Galerkin transfer `hasJointPatchShellCoercivity_of_boundaryReduced_galerkin_margin`,
     exact Hoeffding–Lehmann identity `osCorrelator_smoothedMarginalRankWitness_eq_hoeffding_covariance`,
     weak-correlation `PQD` lower bound `osCorrelator_smoothedMarginalRankWitness_ge_of_approx_pqd`,
     and unified master bridge
     `exists_continuum_osQuotient_massGap_of_boundaryReducedHybrid_and_approxPQD`.
   - Rescaled two-box smoothed-rank weak-convergence stability, sharp latent-factor Gaussian
     positivity for `(U)`, and additive-loss-free sweep-free 3D-interface enclosure for `(J)`
     (`RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge`):
     exact affine scale/shift covariance `smoothedMarginalRankWitness_affine_rescale`, normalized
     Wilson Gibbs measure `wilsonProbMeasure` (`integral_wilsonProbMeasure_eq_wilsonExpectation`),
     three-replica functional `twoBoxSmoothedRankFunctional`
     (`osCorrelator_smoothedMarginalRankWitness_eq_rescaledFunctional`), quantitative `L¹`-coupling
     stability `osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling`, sharp finite-`ε`
     latent-factor / correlated `χ²_{D_c}` positivity
     `twoBoxSmoothedRankFunctional_latentFactor_ge_regression_sq` (`smoothedRankScore_cov_self_ge_giniDiff`),
     automatic plaquette-product block commutation
     `weightedRegionProject_posTaylorAnchorInterfaceWeight_comm`, additive-loss-free 3D-interface
     multiplicative enclosure `hasJointPatchShellCoercivity_of_sweepFreeBoundaryReducedEnclosure`
     (`hasJointPatchShellCoercivity_of_sweepFreeCanonicalAnchorInterface_oneMicro`), and unified
     continuum OS mass-gap master bridge
     `exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_rescaledCoupling`.
   - Exact Kaczmarz alternating-projection Pythagorean variance bound (`constant = 1`) and
     one-sweep block-contraction criterion for 3D-boundary-reduced `(J)`
     (`KaczmarzBlockSweepContractionAndPatchPoincareBridge`):
     order-independent sequential block-sweep bound
     `regionGibbsProject_sq_sub_foldBlockSweep_le_sum_residual_sq`
     (`regionGibbsProject_sq_sub_canonicalActivePatchSweep_le_linearDiffQuad`, with zero `4,651`-block
     or `16`-color factor loss!), 1-sweep centered `L²` contraction to first-order Poincaré gap
     `one_sub_sq_mul_var_le_sq_sub_foldBlockSweep` (`kaczmarz_fortyThreePercent_contraction_ge`
     certifying `ρ ≤ 43 / 100`), 3D-boundary-reduced one-sweep contraction + Lyapunov healing
     `hasJointPatchShellCoercivity_of_boundaryReduced_oneSweep_contraction_and_lyapunov`
     (`hasCenteredGaugeInvariantSlabCovarianceDecay_of_boundaryReduced_oneSweep_contraction_and_lyapunov`),
     and unified master bridge
     `exists_continuum_osQuotient_massGap_of_oneSweepContraction_and_rescaledCoupling`.
   - Concrete multivariate Gaussian / correlated `χ²_{D_c}` smoothed-rank positivity, fourth-order
     `SU(N)` plaquette-defect expansion, and unified continuum OS mass-gap bridge
     (`ConcreteGaussianChiSqRankPositivityAndOpenBoxLinearization`):
     exact raw moments `integral_stdNormal_pow_two`..`integral_stdNormal_pow_eight` and centered
     `χ²_1` cumulants of `gaussianReal 0 1`, `D`-dimensional orthogonal reflection invariance
     `measurePreserving_orthoReflectVec` (`measurePreserving_orthoReflect2D`), concrete correlated
     `D`-component Gaussian / `χ²_D` pairs `chiSqCorrelatedMinus` / `chiSqCorrelatedPlus`
     (`integral_correlatedGaussianMinus_mul_Plus_eq`,
     `twoBoxSmoothedRankFunctional_chiSqCorrelated_eq_latent`), closed-form Gini lower bound
     `chiSqLatentPhi_giniDiff_ge`, exact conditional Gaussian regression identity
     `chiSqLatentPhi_conditional_regression_eq`, unconditional `χ²_D` smoothed-rank positivity
     `twoBoxSmoothedRankFunctional_chiSqCorrelated_ge`
     (`canonicalChiSqRankLowerBound`,
     `osCorrelator_smoothedMarginalRankWitness_ge_of_chiSqGaussian_coupling`), trivial-vacuum
     stationarity and `i 𝔰𝔲(N)` linearization `suForceProj_I_smul_eq_self` /
     `openBoxLieFlow_one_eq_one`, non-asymptotic fourth-order Lie-exponential defect bound
     `abs_unitaryExp_plaquetteDefect_sub_quadratic_le`
     (`abs_two_mul_beta_sunExp_defect_sub_frobSq_le`), and unified two-scale master bridge
     `exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_chiSqGaussianCoupling`.
-/

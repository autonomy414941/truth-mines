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
     `rectWilsonLoop_logPerArea_twoSided_bounds`, and asymptotic string-tension recovery
     `asymptoticStringTension_linearPlusPerimeter_eq` (`σ > 0` confining vs `σ = 0` screened).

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
     `sliceConnectedCorrelator_unit_antitone`,
     `sliceConnectedCorrelator_unit_le_of_blockTransferContraction`), and strict all-coupling
     (`β > 0`) positive-time non-vanishing on every even-time 4D torus
     (`zeroSliceSpatialPlaquette_correlator_pos`,
     `zeroSliceCubicScalarPlaquette_correlator_pos`), single-plane and `S₃`-symmetric cubic
     spatial-plaquette witnesses (`zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`,
     `sliceConnectedCorrelator_zeroSliceCubicScalarPlaquette_spatialPerm`), exact `ℤ_N`
     center-neutrality `IsZeroSliceSpatialObservable.temporalCenterTwist_eq`, folded-slice
     conditional Gibbs transfer `foldedTransfer`, and thickness-`ℓ` block transfer
     `blockFoldedTransfer` (`HasBlockTransferContraction`,
     `sliceConnectedCorrelator_le_of_blockTransferContraction`,
     `sliceConnectedCorrelator_even_le_of_blockTransferContraction` via OS log-convex endpoint
     interpolation `logConvex_pow_le_endpoints`).
   - Two-loop `SU(N)` asymptotic-freedom exponent `51 / 121` (`twoLoopExponent_eq`), full all-order
     continuum Hankel reflection positivity `IsHankelPositiveCorrelator`
     (`continuum_sliceCorrelator_hankelPositive`), non-collapsing positive-time (`0 < G 1`)
     two-sided exponential clustering and effective-mass convergence
     (`continuumOSCorrelator_pos_and_twoSided_of_pos_one`), true block-transfer continuum mass-gap
     scaling (`continuum_massGap_of_blockTransferContraction`), and UV sub-criticality limits
     `singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero` and
     `cylinderMassGap_div_twoLoopSpacing_tendsto_zero`.

5. **Strong-Coupling Single-Link Dobrushin Contraction and Unique Infinite-Volume `ℤ⁴` Spatial-Plaquette Correlator (`0 < β < 1 / 72`)**
   (`SingleLinkDobrushin`, `VolumeUniformClusterGap`, `UniqueInfiniteVolumeLimit`):
   - Single-link `SU(N)` heat-bath operator `linkGibbsUpdate` with self-oscillation annihilation
     `linkOsc_linkGibbsUpdate_self`, neighbor Dobrushin bound `linkOsc_linkGibbsUpdate_ne_le`,
     `L`- and `N`-independent 4D hypercubic shared-plaquette degree `sum_sharedIncidentPlaquettes_le_eighteen`,
     and temporally weighted row contraction `weighted_dobrushin_row_sum_le` (`≤ 72 β e^γ`).
   - Volume- and `N`-uniform `C⁰` all-observable exponential clustering
     `abs_sliceConnectedCorrelator_le_volumeUniformDecay` (`72 β e^γ < 1`), cubic scalar-plaquette
     exponential decay `zeroSliceCubicScalarPlaquette_volumeUniform_expDecay`, and volume-uniform
     zero-time variance lower bound `zeroSliceSpatialPlaquette_correlator_zero_ge_volumeUniform`
     (`0 < e^{-12β} * haarTraceVariance N ≤ C_{P_{12}}(0) ≤ 1`).
   - Box-to-torus interior heat-bath intertwining `linkGibbsUpdate_restrictToBox`, finite-volume
     Dobrushin comparison `abs_wilsonExpectation_restrictToBox_sub_le`, exponential Cauchy bound
     `abs_sliceConnectedCorrelator_zeroSliceSpatialPlaquette_sub_le`, and unique subsequence-free
     infinite-volume `ℤ⁴` connected spatial-plaquette two-point correlator
     `infiniteVolumePlaquetteCorrelator N β` (`unique_infiniteVolume_zeroSlicePlaquette_massGap`,
     with full all-order `IsHankelPositiveCorrelator` and exponential decay at rate
     `dobrushinMassGap β = -(1/2) ln(72β) > 0` for `0 < β < 1 / 72`).
-/

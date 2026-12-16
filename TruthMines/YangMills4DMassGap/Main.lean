module

public import TruthMines.YangMills4DMassGap.CasimirPlaquetteScaling
public import TruthMines.YangMills4DMassGap.StaticPotentialConfinement
public import TruthMines.YangMills4DMassGap.UnconditionalLoopConfinement
public import TruthMines.YangMills4DMassGap.ContinuumMassGapBridge

/-!
# 4D `SU(N)` Lattice Yang–Mills Theory: Non-Perturbative Bounds, Reflection Positivity, and Continuum Mass-Gap Bridge

Umbrella entry module re-exporting the machine-checked four-dimensional `SU(N)` Wilson lattice
gauge theory suite (`TruthMines.YangMills4DMassGap`):

1. **Compact `SU(N)` Haar Measure, `𝔰𝔲(N)` Lie Algebra, and 4D Wilson Gibbs Measure**
   (`SUNHaar`, `SUNCasimir`, `Lattice4DWilson`):
   - Unique normalized Haar probability measure `sunHaar N` on `SU(N)` (`N ≥ 1`), `ℤ_N` center
     phases `centerPhase N k` with character cancellation `∑_k ω^k = 0` (`N ≥ 2`), and explicit
     `N²`-element `𝔰𝔲(N)` generator family `suGenerator N α` satisfying the quadratic Casimir
     identity `∑_α (T_α)² = ((N - 1/N) : ℂ) • 1` (`sum_suGenerator_sq`).
   - Four-dimensional periodic tori `Site4D L = ∀ μ : Fin 4, ZMod (L μ)`, oriented plaquettes
     `Plaquette4D L`, product Haar measure `configHaar N L` (`IsOpenPosMeasure`), Wilson action
     `wilsonAction β U = β ∑_p (1 - (1/N) Re Tr(U_p))`, local `SU(N)` gauge invariance
     (`wilsonExpectation_of_gaugeInvariant`), and unbroken temporal `ℤ_N` center symmetry
     `wilsonExpectationC_polyakovLoop_eq_zero` at all `β ∈ ℝ` (`N ≥ 2`).

2. **Exact `SU(N)` Dyson–Schwinger Identity and All-`β` Casimir Plaquette UV Scaling**
   (`PlaquetteIncidence`, `DysonSchwingerIdentity`, `CasimirPlaquetteScaling`):
   - Exact single-link Haar integration-by-parts identity `dysonSchwinger_link` on `SU(N)` and
     volume-uniform all-coupling bounds `0 ≤ avgPlaquette N L β` (`β ≥ 0`),
     `avgPlaquette N L β ≤ 12 β / ((N² - 1) + 12 β)`, and
     `1 - avgPlaquette N L β ≥ (N² - 1) / ((N² - 1) + 12 β)` (`plaquetteDefect_ge_casimir_ratio`).

3. **All-`β` `ℤ_N^R` Center-Vortex Area-Decay Floor, 4D OS Reflection Positivity, and Static Potential Concavity**
   (`WilsonLoopDefs`, `CenterVortexDecay`, `TimeReflectionAction`, `OSReflectionPositivity`,
   `WilsonLoopLogConvexity`, `HypercubicAxisSwap`, `StaticPotentialConfinement`):
   - Multi-slab conditional `ℤ_N^R` center-vortex factorization and isotropic exponential decay
     `‖⟨W_{R×T}⟩_β‖ ≤ min((1 - e^{-12β})^R, (1 - e^{-12β})^T)` (`norm_wilsonExpectationC_rectWilsonLoop_le_min`).
   - Exact 4D `SU(N)` link-reflection positivity (`wilsonExpectationC_mul_conj_siteReflect_re_nonneg`),
     Wilson-loop reflection-positivity Cauchy–Schwarz and three-point log-convexity along both axes,
     strict all-coupling static-potential confinement floor `finiteStaticPotential_ge_centerRate`,
     single-hypothesis 4D `SU(N)` Bachas spatial concavity `finiteStaticPotential_concave_even`,
     and asymptotic string-tension lower bound `staticPotential_tendsto_stringTension_and_lowerBound`.

4. **Glueball Slice-Correlator OS Hankel Positivity and Two-Loop RG Continuum Mass-Gap Bridge**
   (`TimeShiftAndZeroSlice`, `SliceCorrelatorHankel`, `ContinuumMassGapBridge`):
   - Dihedral reflection–translation relation `siteReflectConfig_timeShiftConfig`, connected
     two-point slice-correlator OS Hankel positive-semidefiniteness
     (`sliceConnectedCorrelator_hankel_complex_nonneg`, `sliceConnectedCorrelator_hankel_real_nonneg`),
     even-time log-convexity (`sliceConnectedCorrelator_even_logConvex`), and strictly positive
     `0^{++}` spatial-plaquette glueball variance `zeroSliceSpatialPlaquette_correlator_zero_pos`.
   - Two-loop `SU(N)` asymptotic-freedom exponent `51 / 121` (`twoLoopExponent_eq`), continuum OS
     effective-mass descent (`continuumEffectiveMass_nonneg_and_antitone`), RG-scaled physical
     mass-gap transfer (`continuum_sliceCorrelator_exponential_massGap`), and exact single-slab
     UV rate-deficit limit `singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`.
-/

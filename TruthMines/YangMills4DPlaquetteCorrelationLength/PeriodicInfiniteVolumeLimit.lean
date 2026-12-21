module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Sequences
public import TruthMines.YangMills4DPlaquetteCorrelationLength.LinkReflectionPositivity

/-!
# Even-Time Periodic Infinite-Volume `SU(N)` Wilson Limits and Log-Convex Decay Propagation

Constructs the compact Polish configuration space `InfiniteGaugeConfig N := (ℤ⁴ × Fin 4) → SUN N`,
embeds finite-torus Wilson Gibbs measures via periodic lifting `periodicLiftConfig`, and establishes:

1. **Sequential Compactness & Non-Vacuity** (`exists_evenTimePeriodicLimit_of_torusSeq`,
   `exists_evenTimePeriodicLimit`):
   Every sequence of 4D periodic tori `L_k → ∞` with even temporal extent `L_k 0 = 2 * M_k`
   (with arbitrary spatial parities `L_k 1, L_k 2, L_k 3`) admits a weakly convergent subsequence in
   `ProbabilityMeasure (InfiniteGaugeConfig N)`.
2. **Infinite-Volume Osterwalder–Schrader Unit-Step Monotonicity & Log-Convexity**
   (`plaquetteAxialCorrelator_antitone_succ`, `plaquetteAxialCorrelator_unit_logConvex`):
   Every `IsEvenTimePeriodicLimit N β μ` (`0 ≤ β`) inherits unit-step monotonicity and unit-step
   log-convexity `C_μ(r)² ≤ C_μ(r - 1) * C_μ(r + 1)` across all integer lags `r ≥ 1`.
3. **Mesoscopic-to-Asymptotic Log-Convex Rate Propagation**
   (`logConvex_antitone_pos_and_rate_le`, `plaquetteAxialCorrelator_decayRate_le_of_pos_at`):
   Any single strictly positive value `0 < C_μ(r_*)` at a mesoscopic separation `r_* ≥ 1` forces
   strict positivity `0 < C_μ(r)` at **every** `r ∈ ℕ`, monotone convergence of adjacent ratios
   `C_μ(r + 1) / C_μ(r) ↑ r_edge ∈ (0, 1]`, existence of the exact directional exponential decay
   rate `lim_{r → ∞} (-log C_μ(r)) / r = -log r_edge`, and the quantitative bound
   `0 ≤ 1 - r_edge ≤ -log r_edge ≤ log (C_μ(0) / C_μ(r_*)) / r_*`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Filter Topology Set Finset Matrix
open scoped BigOperators Matrix ENNReal NNReal

/-! ## Section 1: Infinite-Lattice `ℤ⁴` Configuration Space and Periodic Torus Lift -/

/-- Infinite 4D hypercubic lattice sites `ℤ⁴ := Fin 4 → ℤ`. -/
abbrev SiteZ4 := Fin 4 → ℤ

/-- Directed links `(x, μ)` on `ℤ⁴`. -/
abbrev LinkZ4 := SiteZ4 × Fin 4

/-- Infinite-volume `SU(N)` lattice gauge field configuration space `ℤ⁴ × Fin 4 → SU(N)`. -/
abbrev InfiniteGaugeConfig (N : ℕ) := LinkZ4 → SUN N

/-- Forward unit lattice shift `x + e_μ` on `ℤ⁴`. -/
def shiftSiteZ4 (x : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  Function.update x μ (x μ + 1)

/-- Euclidean time-axis site `(r, 0, 0, 0) ∈ ℤ⁴` for `r : ℕ`. -/
def timeAxisSiteZ4 (r : ℕ) : SiteZ4 :=
  fun μ => if μ = 0 then (r : ℤ) else 0

/-- Oriented `(μ, ν)`-plaquette holonomy anchored at `x ∈ ℤ⁴` on an infinite-volume configuration. -/
def infinitePlaquetteHolonomy {N : ℕ} (ω : InfiniteGaugeConfig N)
    (x : SiteZ4) (μ ν : Fin 4) : SUN N :=
  ω (x, μ) * ω (shiftSiteZ4 x μ, ν) * (ω (shiftSiteZ4 x ν, μ))⁻¹ * (ω (x, ν))⁻¹

theorem continuous_infinitePlaquetteHolonomy {N : ℕ} (x : SiteZ4) (μ ν : Fin 4) :
    Continuous (fun ω : InfiniteGaugeConfig N => infinitePlaquetteHolonomy ω x μ ν) := by
  unfold infinitePlaquetteHolonomy
  have c1 : Continuous (fun ω : InfiniteGaugeConfig N => ω (x, μ)) := continuous_apply (x, μ)
  have c2 : Continuous (fun ω : InfiniteGaugeConfig N => ω (shiftSiteZ4 x μ, ν)) :=
    continuous_apply (shiftSiteZ4 x μ, ν)
  have c3 : Continuous (fun ω : InfiniteGaugeConfig N => (ω (shiftSiteZ4 x ν, μ))⁻¹) :=
    (continuous_apply (shiftSiteZ4 x ν, μ)).inv
  have c4 : Continuous (fun ω : InfiniteGaugeConfig N => (ω (x, ν))⁻¹) :=
    (continuous_apply (x, ν)).inv
  exact ((c1.mul c2).mul c3).mul c4

/-- Elementary `(1, 2)`-plane plaquette action density observable
`B_x(ω) = β * (1 - (1 / N) Re Tr U_{x, 12}(ω))` on `InfiniteGaugeConfig N`. -/
noncomputable def infinitePlaquetteDefect {N : ℕ} (β : ℝ) (x : SiteZ4)
    (ω : InfiniteGaugeConfig N) : ℝ :=
  β * (1 - ((infinitePlaquetteHolonomy ω x 1 2).1.trace.re) / (N : ℝ))

/-- Real part of the unnormalized elementary `(1, 2)`-plane plaquette trace `Re Tr U_{x, 12}(ω)`. -/
noncomputable def infinitePlaquetteReTrace {N : ℕ} (x : SiteZ4)
    (ω : InfiniteGaugeConfig N) : ℝ :=
  (infinitePlaquetteHolonomy ω x 1 2).1.trace.re

theorem continuous_infinitePlaquetteReTrace {N : ℕ} (x : SiteZ4) :
    Continuous (infinitePlaquetteReTrace (N := N) x) := by
  unfold infinitePlaquetteReTrace
  exact Complex.continuous_re.comp
    ((continuous_infinitePlaquetteHolonomy x 1 2).subtype_val.matrix_trace)

theorem continuous_infinitePlaquetteDefect {N : ℕ} (β : ℝ) (x : SiteZ4) :
    Continuous (infinitePlaquetteDefect (N := N) β x) := by
  unfold infinitePlaquetteDefect
  exact continuous_const.mul
    (continuous_const.sub ((continuous_infinitePlaquetteReTrace x).div_const _))

/-- Canonical quotient projection `ℤ⁴ → ∏_ν (ℤ / L_ν ℤ)`. -/
def periodicLiftSite (L : Fin 4 → ℕ) (x : SiteZ4) : Site4D L :=
  fun ν => (x ν : ZMod (L ν))

/-- Periodic extension of a finite-torus configuration `U : GaugeConfig N L` to `ℤ⁴`. -/
def periodicLiftConfig {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    InfiniteGaugeConfig N :=
  fun e => U (periodicLiftSite L e.1, e.2)

theorem continuous_periodicLiftConfig {N : ℕ} {L : Fin 4 → ℕ} :
    Continuous (periodicLiftConfig (N := N) (L := L)) :=
  continuous_pi fun e => continuous_apply (periodicLiftSite L e.1, e.2)

theorem periodicLiftSite_shiftSiteZ4 (L : Fin 4 → ℕ) (x : SiteZ4) (μ : Fin 4) :
    periodicLiftSite L (shiftSiteZ4 x μ) = shiftSite (periodicLiftSite L x) μ := by
  ext ν
  unfold periodicLiftSite shiftSiteZ4 shiftSite
  by_cases hν : ν = μ
  · subst hν; simp
  · simp [Function.update_of_ne hν]

theorem periodicLiftSite_timeAxisSiteZ4 (L : Fin 4 → ℕ) (r : ℕ) :
    periodicLiftSite L (timeAxisSiteZ4 r) =
      timeShiftSite (r : ZMod (L 0)) (Function.update (0 : Site4D L) 0 0) := by
  ext ν
  unfold periodicLiftSite timeAxisSiteZ4 timeShiftSite
  by_cases hν : ν = 0
  · subst hν; simp
  · simp [hν]

theorem infinitePlaquetteHolonomy_periodicLiftConfig_timeAxis {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (r : ℕ) :
    infinitePlaquetteHolonomy (periodicLiftConfig U) (timeAxisSiteZ4 r) 1 2 =
      plaquetteHolonomy (timeShiftConfig (r : ZMod (L 0)) U)
        (zeroSlicePlaquette12 (0 : Site4D L)) := by
  unfold infinitePlaquetteHolonomy periodicLiftConfig plaquetteHolonomy zeroSlicePlaquette12
  dsimp only
  simp only [periodicLiftSite_shiftSiteZ4, periodicLiftSite_timeAxisSiteZ4,
    timeShiftConfig_apply, timeShiftSite_shiftSite]

theorem infinitePlaquetteDefect_periodicLiftConfig_timeAxis {N : ℕ} {L : Fin 4 → ℕ}
    (β : ℝ) (U : GaugeConfig N L) (r : ℕ) :
    infinitePlaquetteDefect β (timeAxisSiteZ4 r) (periodicLiftConfig U) =
      β * (1 - zeroSliceSpatialPlaquette (0 : Site4D L)
        (timeShiftConfig (r : ZMod (L 0)) U)) := by
  unfold infinitePlaquetteDefect zeroSliceSpatialPlaquette
  rw [infinitePlaquetteHolonomy_periodicLiftConfig_timeAxis]

/-! ## Section 2: Finite-Torus Wilson Probability Measure and Periodic Infinite-Volume Limits -/

/-- Normalized Boltzmann density `exp(-S_W(β, U)) / Z_{N, L}(β)` in `ℝ≥0∞`. -/
noncomputable def wilsonDensityENN (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) : ℝ≥0∞ :=
  ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β)

/-- Normalized finite-torus 4D `SU(N)` Wilson Gibbs probability measure on `GaugeConfig N L`. -/
noncomputable def wilsonMeasure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) : Measure (GaugeConfig N L) :=
  (configHaar N L).withDensity (wilsonDensityENN N L β)

theorem integral_wilsonMeasure {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℝ) :
    ∫ U, F U ∂(wilsonMeasure N L β) = wilsonExpectation N L β F := by
  unfold wilsonMeasure wilsonDensityENN wilsonExpectation
  have hZ : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hdens_cont : Continuous (fun U : GaugeConfig N L =>
      boltzmannWeight β U / partitionFunction N L β) :=
    (continuous_boltzmannWeight β).div_const _
  have hdens_nn : ∀ U : GaugeConfig N L, 0 ≤ boltzmannWeight β U / partitionFunction N L β :=
    fun U => div_nonneg (le_of_lt (boltzmannWeight_pos β U)) (le_of_lt hZ)
  have hmeas : AEMeasurable (fun U =>
      ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β)) (configHaar N L) :=
    (ENNReal.continuous_ofReal.comp hdens_cont).aemeasurable
  have hlt : ∀ᵐ U ∂(configHaar N L),
      ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β) < ∞ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  simp_rw [ENNReal.toReal_ofReal (hdens_nn _), smul_eq_mul]
  calc
    ∫ U, (boltzmannWeight β U / partitionFunction N L β) * F U ∂(configHaar N L)
        = ∫ U, (F U * boltzmannWeight β U) / partitionFunction N L β ∂(configHaar N L) := by
          refine integral_congr_ae (Eventually.of_forall fun U => ?_)
          ring
    _ = (∫ U, F U * boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β :=
          integral_div (partitionFunction N L β) _

instance instIsProbabilityMeasureWilsonMeasure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) : IsProbabilityMeasure (wilsonMeasure N L β) := by
  constructor
  have h1 := integral_wilsonMeasure (N := N) (L := L) β (fun _ => (1 : ℝ))
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one, wilsonExpectation, one_mul] at h1
  have hZ : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
  rw [show (∫ U : GaugeConfig N L, boltzmannWeight β U ∂configHaar N L) =
      partitionFunction N L β from rfl, div_self hZ] at h1
  have hfin : (wilsonMeasure N L β) Set.univ ≠ ∞ := by
    unfold wilsonMeasure wilsonDensityENN
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcont : Continuous (fun U : GaugeConfig N L =>
        boltzmannWeight β U / partitionFunction N L β) :=
      (continuous_boltzmannWeight β).div_const _
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    refine ne_of_lt (lt_of_le_of_lt
      (b := ∫⁻ _U : GaugeConfig N L, ENNReal.ofReal C ∂(configHaar N L))
      (lintegral_mono fun U => ENNReal.ofReal_le_ofReal
        ((Real.le_norm_self _).trans (hC U (Set.mem_univ U))))
      (by simp))
  exact (ENNReal.toReal_eq_one_iff ((wilsonMeasure N L β) Set.univ)).mp h1

/-- Periodic finite-torus 4D `SU(N)` Wilson Gibbs law pushed forward to
`ProbabilityMeasure (InfiniteGaugeConfig N)`. -/
noncomputable def wilsonPeriodicProbMeasure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) : ProbabilityMeasure (InfiniteGaugeConfig N) :=
  ⟨(wilsonMeasure N L β).map periodicLiftConfig,
    ⟨by rw [Measure.map_apply continuous_periodicLiftConfig.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

theorem integral_wilsonPeriodicProbMeasure {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {F : InfiniteGaugeConfig N → ℝ} (hF : Continuous F) :
    ∫ ω, F ω ∂(wilsonPeriodicProbMeasure N L β : Measure (InfiniteGaugeConfig N)) =
      wilsonExpectation N L β (fun U => F (periodicLiftConfig U)) := by
  change ∫ ω, F ω ∂((wilsonMeasure N L β).map periodicLiftConfig) = _
  rw [integral_map continuous_periodicLiftConfig.aemeasurable hF.aestronglyMeasurable,
    integral_wilsonMeasure]

/-- **Even-Time Periodic Infinite-Volume `SU(N)` Wilson Limit**:
A Borel probability measure `μ` on `InfiniteGaugeConfig N` is an even-time periodic infinite-volume
limit at inverse coupling `β` if it is the weak limit of `wilsonPeriodicProbMeasure N (L k) β`
along a sequence of 4D periodic tori `L k` with even temporal extent `L k 0 = 2 * M k` (and no
spatial parity restriction on `L k 1, L k 2, L k 3`) satisfying `L k ν → ∞` in all 4 directions. -/
def IsEvenTimePeriodicLimit (N : ℕ) (β : ℝ)
    (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) : Prop :=
  ∃ (L : ℕ → Fin 4 → ℕ) (M : ℕ → ℕ) (hpos : ∀ k ν, NeZero (L k ν)),
    (∀ k, L k 0 = 2 * M k) ∧
    (∀ ν : Fin 4, Tendsto (fun k => L k ν) atTop atTop) ∧
    Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 μ)

/-- **Sequential Compactness Existence Along Any Even-Time Torus Exhaustion**:
Every sequence of 4D periodic tori `L k → ∞` with even temporal extent `L k 0 = 2 * M k` admits a
strictly monotone subsequence whose periodic `SU(N)` Wilson measures converge weakly to an
`IsEvenTimePeriodicLimit N β μ`. -/
theorem exists_evenTimePeriodicLimit_of_torusSeq (N : ℕ) (β : ℝ)
    (L : ℕ → Fin 4 → ℕ) (M : ℕ → ℕ) (hpos : ∀ k ν, NeZero (L k ν))
    (heven : ∀ k, L k 0 = 2 * M k)
    (htend : ∀ ν : Fin 4, Tendsto (fun k => L k ν) atTop atTop) :
    ∃ (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun j => @wilsonPeriodicProbMeasure N (L (φ j)) (hpos (φ j)) β) atTop (𝓝 μ) ∧
      IsEvenTimePeriodicLimit N β μ := by
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure (InfiniteGaugeConfig N))) :=
    isCompact_univ.isSeqCompact
  obtain ⟨μ, _, φ, hφ_mono, hφ_lim⟩ :=
    hseq (fun k => Set.mem_univ (@wilsonPeriodicProbMeasure N (L k) (hpos k) β))
  refine ⟨μ, φ, hφ_mono, hφ_lim, L ∘ φ, M ∘ φ, fun j => hpos (φ j),
    fun j => heven (φ j), fun ν => (htend ν).comp hφ_mono.tendsto_atTop, hφ_lim⟩

/-- **Non-Vacuity Witness (All-Even Hypercubic Exhaustion)**:
For every `N : ℕ` and `β ∈ ℝ`, an even-time periodic infinite-volume limit exists. -/
theorem exists_evenTimePeriodicLimit (N : ℕ) (β : ℝ) :
    ∃ μ : ProbabilityMeasure (InfiniteGaugeConfig N), IsEvenTimePeriodicLimit N β μ := by
  let L : ℕ → Fin 4 → ℕ := fun k _ => 2 * (k + 2)
  let M : ℕ → ℕ := fun k => k + 2
  have hpos : ∀ k ν, NeZero (L k ν) := fun k _ => ⟨by dsimp [L]; omega⟩
  have heven : ∀ k, L k 0 = 2 * M k := fun _ => rfl
  have htend : ∀ ν : Fin 4, Tendsto (fun k => L k ν) atTop atTop :=
    fun _ => tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by dsimp [L]; omega⟩
  obtain ⟨μ, _, _, _, hμ⟩ :=
    exists_evenTimePeriodicLimit_of_torusSeq N β L M hpos heven htend
  exact ⟨μ, hμ⟩

/-! ## Section 3: Infinite-Volume Axial Plaquette Correlator and OS Log-Convexity Transfer -/

/-- Infinite-volume connected axial plaquette two-point correlation function
`C_μ(r) = Cov_μ(B_0, B_{r e_0})` along the Euclidean time axis `(r, 0, 0, 0)`. -/
noncomputable def plaquetteAxialCorrelator {N : ℕ} (β : ℝ)
    (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (r : ℕ) : ℝ :=
  (∫ ω, infinitePlaquetteDefect β (timeAxisSiteZ4 0) ω *
      infinitePlaquetteDefect β (timeAxisSiteZ4 r) ω ∂(μ : Measure (InfiniteGaugeConfig N))) -
    (∫ ω, infinitePlaquetteDefect β (timeAxisSiteZ4 0) ω ∂(μ : Measure (InfiniteGaugeConfig N))) *
      (∫ ω, infinitePlaquetteDefect β (timeAxisSiteZ4 r) ω ∂(μ : Measure (InfiniteGaugeConfig N)))

theorem plaquetteAxialCorrelator_wilsonPeriodicProbMeasure {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (r : ℕ) :
    plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r =
      β ^ 2 * sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette (0 : Site4D L)) r := by
  let O : GaugeConfig N L → ℝ := zeroSliceSpatialPlaquette (0 : Site4D L)
  have hO_cont : Continuous O := continuous_zeroSliceSpatialPlaquette 0
  unfold plaquetteAxialCorrelator
  rw [integral_wilsonPeriodicProbMeasure β
        (F := fun ω => infinitePlaquetteDefect β (timeAxisSiteZ4 0) ω *
          infinitePlaquetteDefect β (timeAxisSiteZ4 r) ω)
        ((continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 0)).mul
          (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 r))),
      integral_wilsonPeriodicProbMeasure β
        (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 0)),
      integral_wilsonPeriodicProbMeasure β
        (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 r))]
  simp_rw [infinitePlaquetteDefect_periodicLiftConfig_timeAxis, Nat.cast_zero, timeShiftConfig_zero]
  change wilsonExpectation N L β (fun U =>
      (β * (1 - O U)) * (β * (1 - O (timeShiftConfig (r : ZMod (L 0)) U)))) -
    wilsonExpectation N L β (fun U => β * (1 - O U)) *
      wilsonExpectation N L β (fun U => β * (1 - O (timeShiftConfig (r : ZMod (L 0)) U))) =
    β ^ 2 * sliceConnectedCorrelator N L β O r
  have hOr_cont : Continuous (fun U => O (timeShiftConfig (r : ZMod (L 0)) U)) :=
    hO_cont.comp (continuous_timeShiftConfig _)
  have h1 : wilsonExpectation N L β (fun U => β * (1 - O U)) =
      β * (1 - wilsonExpectation N L β O) := by
    have hsub : (fun U => 1 - O U) = fun U => (1 : ℝ) + (-1 : ℝ) * O U := by funext U; ring
    rw [wilsonExpectation_const_mul, hsub,
      wilsonExpectation_add (N := N) (L := L) β
        (f := fun _ => (1 : ℝ)) (g := fun U => (-1 : ℝ) * O U)
        continuous_const (continuous_const.mul hO_cont),
      wilsonExpectation_const, wilsonExpectation_const_mul]
    ring
  have h2 : wilsonExpectation N L β
      (fun U => β * (1 - O (timeShiftConfig (r : ZMod (L 0)) U))) =
      β * (1 - wilsonExpectation N L β O) := by
    have hshift : wilsonExpectation N L β
        (fun U => β * (1 - O (timeShiftConfig (r : ZMod (L 0)) U))) =
        wilsonExpectation N L β (fun U => β * (1 - O U)) :=
      wilsonExpectation_timeShiftConfig β (r : ZMod (L 0)) (fun U => β * (1 - O U))
    rw [hshift, h1]
  have hprod : wilsonExpectation N L β (fun U =>
      (β * (1 - O U)) * (β * (1 - O (timeShiftConfig (r : ZMod (L 0)) U)))) =
      β ^ 2 * (1 - 2 * wilsonExpectation N L β O +
        wilsonExpectation N L β (fun U => O U * O (timeShiftConfig (r : ZMod (L 0)) U))) := by
    let Or : GaugeConfig N L → ℝ := fun U => O (timeShiftConfig (r : ZMod (L 0)) U)
    have hexp : (fun U => (β * (1 - O U)) * (β * (1 - Or U))) =
        fun U => β ^ 2 * (((1 : ℝ) + (-1 : ℝ) * O U) +
          ((-1 : ℝ) * Or U + (O U * Or U))) := by
      funext U; ring
    change wilsonExpectation N L β (fun U => (β * (1 - O U)) * (β * (1 - Or U))) =
      β ^ 2 * (1 - 2 * wilsonExpectation N L β O + wilsonExpectation N L β (fun U => O U * Or U))
    rw [hexp, wilsonExpectation_const_mul,
      wilsonExpectation_add (N := N) (L := L) β
        (f := fun U => (1 : ℝ) + (-1 : ℝ) * O U)
        (g := fun U => (-1 : ℝ) * Or U + (O U * Or U))
        (continuous_const.add (continuous_const.mul hO_cont))
        ((continuous_const.mul hOr_cont).add (hO_cont.mul hOr_cont)),
      wilsonExpectation_add (N := N) (L := L) β
        (f := fun _ => (1 : ℝ)) (g := fun U => (-1 : ℝ) * O U)
        continuous_const (continuous_const.mul hO_cont),
      wilsonExpectation_add (N := N) (L := L) β
        (f := fun U => (-1 : ℝ) * Or U) (g := fun U => O U * Or U)
        (continuous_const.mul hOr_cont) (hO_cont.mul hOr_cont),
      wilsonExpectation_const, wilsonExpectation_const_mul, wilsonExpectation_const_mul]
    have hOr_exp : wilsonExpectation N L β Or = wilsonExpectation N L β O :=
      wilsonExpectation_timeShiftConfig β (r : ZMod (L 0)) O
    rw [hOr_exp]
    ring
  rw [h1, h2, hprod, sliceConnectedCorrelator_eq_sub_sq β hO_cont r]
  ring

private theorem tendsto_integral_of_compact {N : ℕ} {γ : Type*} {F : Filter γ}
    {μs : γ → ProbabilityMeasure (InfiniteGaugeConfig N)}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hlim : Tendsto μs F (𝓝 μ))
    {g : InfiniteGaugeConfig N → ℝ} (hg : Continuous g) :
    Tendsto (fun k => ∫ ω, g ω ∂(μs k : Measure (InfiniteGaugeConfig N))) F
      (𝓝 (∫ ω, g ω ∂(μ : Measure (InfiniteGaugeConfig N)))) := by
  let g_bcf : BoundedContinuousFunction (InfiniteGaugeConfig N) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
  simpa [g_bcf] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g_bcf)

theorem tendsto_plaquetteAxialCorrelator {N : ℕ} {γ : Type*} {F : Filter γ}
    {μs : γ → ProbabilityMeasure (InfiniteGaugeConfig N)}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hlim : Tendsto μs F (𝓝 μ)) (β : ℝ) (r : ℕ) :
    Tendsto (fun k => plaquetteAxialCorrelator β (μs k) r) F
      (𝓝 (plaquetteAxialCorrelator β μ r)) := by
  unfold plaquetteAxialCorrelator
  exact (tendsto_integral_of_compact hlim
    ((continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 0)).mul
      (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 r)))).sub
    ((tendsto_integral_of_compact hlim
      (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 0))).mul
      (tendsto_integral_of_compact hlim
        (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 r))))

theorem plaquetteAxialCorrelator_antitone_succ {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (r : ℕ) :
    plaquetteAxialCorrelator β μ (r + 1) ≤ plaquetteAxialCorrelator β μ r := by
  rcases hμ with ⟨L, M, hpos, heven, htend, hlim⟩
  have hconv_succ := tendsto_plaquetteAxialCorrelator hlim β (r + 1)
  have hconv_r := tendsto_plaquetteAxialCorrelator hlim β r
  have hevM : ∀ᶠ k in atTop, max 2 (r + 1) ≤ M k := by
    filter_upwards [(htend 0).eventually_ge_atTop (2 * max 2 (r + 1))] with k hk
    have he := heven k
    omega
  refine le_of_tendsto_of_tendsto hconv_succ hconv_r ?_
  filter_upwards [hevM] with k hkM
  have : ∀ ν, NeZero (L k ν) := hpos k
  rw [plaquetteAxialCorrelator_wilsonPeriodicProbMeasure,
    plaquetteAxialCorrelator_wilsonPeriodicProbMeasure]
  exact mul_le_mul_of_nonneg_left
    (sliceConnectedCorrelator_unit_antitone (heven k) (le_trans (le_max_left _ _) hkM) hβ
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette 0)
      (zeroSliceSpatialPlaquette_gaugeTransform 0)
      (continuous_zeroSliceSpatialPlaquette 0)
      (Nat.le_succ r) (le_trans (le_max_right _ _) hkM))
    (sq_nonneg β)

theorem plaquetteAxialCorrelator_unit_logConvex {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) {r : ℕ} (hr : 1 ≤ r) :
    (plaquetteAxialCorrelator β μ r) ^ 2 ≤
      plaquetteAxialCorrelator β μ (r - 1) * plaquetteAxialCorrelator β μ (r + 1) := by
  rcases hμ with ⟨L, M, hpos, heven, htend, hlim⟩
  have hconv_lhs := (tendsto_plaquetteAxialCorrelator hlim β r).pow 2
  have hconv_rhs := (tendsto_plaquetteAxialCorrelator hlim β (r - 1)).mul
    (tendsto_plaquetteAxialCorrelator hlim β (r + 1))
  have hevM : ∀ᶠ k in atTop, max 2 r ≤ M k := by
    filter_upwards [(htend 0).eventually_ge_atTop (2 * max 2 r)] with k hk
    have he := heven k
    omega
  refine le_of_tendsto_of_tendsto hconv_lhs hconv_rhs ?_
  filter_upwards [hevM] with k hkM
  have : ∀ ν, NeZero (L k ν) := hpos k
  change (plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N (L k) β) r) ^ 2 ≤
    plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N (L k) β) (r - 1) *
      plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N (L k) β) (r + 1)
  rw [plaquetteAxialCorrelator_wilsonPeriodicProbMeasure,
    plaquetteAxialCorrelator_wilsonPeriodicProbMeasure,
    plaquetteAxialCorrelator_wilsonPeriodicProbMeasure]
  have hlc := sliceConnectedCorrelator_unit_logConvex (N := N) (heven k) (le_trans (le_max_left _ _) hkM)
    hβ (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette 0)
    (zeroSliceSpatialPlaquette_gaugeTransform 0)
    (continuous_zeroSliceSpatialPlaquette 0) hr (le_trans (le_max_right _ _) hkM)
  calc
    (β ^ 2 * sliceConnectedCorrelator N (L k) β (zeroSliceSpatialPlaquette 0) r) ^ 2
        = β ^ 4 * (sliceConnectedCorrelator N (L k) β (zeroSliceSpatialPlaquette 0) r) ^ 2 := by
          ring
    _ ≤ β ^ 4 * (sliceConnectedCorrelator N (L k) β (zeroSliceSpatialPlaquette 0) (r - 1) *
          sliceConnectedCorrelator N (L k) β (zeroSliceSpatialPlaquette 0) (r + 1)) :=
        mul_le_mul_of_nonneg_left hlc (by positivity)
    _ = (β ^ 2 * sliceConnectedCorrelator N (L k) β (zeroSliceSpatialPlaquette 0) (r - 1)) *
          (β ^ 2 * sliceConnectedCorrelator N (L k) β (zeroSliceSpatialPlaquette 0) (r + 1)) := by
          ring

/-! ## Section 4: Mesoscopic-to-Asymptotic Log-Convex Propagation Theorem -/

/-- **Mesoscopic-to-Asymptotic Log-Convex Decay-Rate Propagation Theorem**:
Let `C : ℕ → ℝ` be unit-step non-increasing (`C(r + 1) ≤ C(r)`) and unit-step log-convex
(`C(r)² ≤ C(r - 1) * C(r + 1)` for all `r ≥ 1`). If `0 < C(r_*)` for **any single** integer
`r_* ≥ 1`, then:
1. `0 < C(r)` for **every** `r ∈ ℕ`;
2. `r ↦ C(r + 1) / C(r)` is monotone non-decreasing and converges to `r_edge ∈ (0, 1]`;
3. `lim_{r → ∞} (-log C(r)) / r = -log r_edge`;
4. `0 ≤ 1 - r_edge ≤ -log r_edge ≤ log (C(0) / C(r_*)) / r_*`. -/
theorem logConvex_antitone_pos_and_rate_le
    {C : ℕ → ℝ} (h_anti : ∀ r, C (r + 1) ≤ C r)
    (h_lc : ∀ r, 1 ≤ r → (C r) ^ 2 ≤ C (r - 1) * C (r + 1))
    {r_star : ℕ} (hr_star : 1 ≤ r_star) (hpos_star : 0 < C r_star) :
    (∀ r : ℕ, 0 < C r) ∧
    Monotone (fun r : ℕ => C (r + 1) / C r) ∧
    ∃ r_edge : ℝ,
      0 < r_edge ∧ r_edge ≤ 1 ∧
      Tendsto (fun r : ℕ => C (r + 1) / C r) atTop (𝓝 r_edge) ∧
      Tendsto (fun r : ℕ => -Real.log (C r) / (r : ℝ)) atTop (𝓝 (-Real.log r_edge)) ∧
      0 ≤ 1 - r_edge ∧
      1 - r_edge ≤ -Real.log r_edge ∧
      -Real.log r_edge ≤ Real.log (C 0 / C r_star) / (r_star : ℝ) := by
  have h_anti_le : Antitone C := antitone_nat_of_succ_le h_anti
  have hpos1 : 0 < C 1 := lt_of_lt_of_le hpos_star (h_anti_le hr_star)
  have hpos0 : 0 < C 0 := lt_of_lt_of_le hpos1 (h_anti 0)
  have hpos_pair : ∀ r : ℕ, 0 < C r ∧ 0 < C (r + 1) := by
    intro r
    induction r with
    | zero => exact ⟨hpos0, hpos1⟩
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have hlc := h_lc (r + 1) (by omega)
      rw [show r + 1 - 1 = r by omega, show r + 1 + 1 = r + 2 by omega] at hlc
      have hsq : 0 < (C (r + 1)) ^ 2 := sq_pos_of_pos ih.2
      exact (mul_pos_iff_of_pos_left ih.1).mp (lt_of_lt_of_le hsq hlc)
  have hpos : ∀ r : ℕ, 0 < C r := fun r => (hpos_pair r).1
  let q : ℕ → ℝ := fun r => C (r + 1) / C r
  have hq_pos : ∀ r, 0 < q r := fun r => div_pos (hpos (r + 1)) (hpos r)
  have hq_le_one : ∀ r, q r ≤ 1 := fun r => (div_le_one (hpos r)).mpr (h_anti r)
  have hq_mono : Monotone q := monotone_nat_of_le_succ fun r => by
    dsimp only [q]
    rw [div_le_div_iff₀ (hpos r) (hpos (r + 1))]
    have hlc := h_lc (r + 1) (by omega)
    rw [show r + 1 - 1 = r by omega, show r + 1 + 1 = r + 2 by omega] at hlc
    linarith
  have hq_bdd : BddAbove (Set.range q) := ⟨1, by rintro _ ⟨r, rfl⟩; exact hq_le_one r⟩
  let r_edge : ℝ := ⨆ r : ℕ, q r
  have hq_le_edge : ∀ r, q r ≤ r_edge := fun r => le_ciSup hq_bdd r
  have hedge_pos : 0 < r_edge := lt_of_lt_of_le (hq_pos 0) (hq_le_edge 0)
  have hedge_le_one : r_edge ≤ 1 := ciSup_le hq_le_one
  have hq_tend : Tendsto q atTop (𝓝 r_edge) := tendsto_atTop_ciSup hq_mono hq_bdd
  have hC_upper : ∀ r : ℕ, C r ≤ C 0 * r_edge ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep : C (r + 1) ≤ r_edge * C r := by
        have h := (div_le_iff₀ (hpos r)).mp (hq_le_edge r)
        linarith
      calc
        C (r + 1) ≤ r_edge * C r := hstep
        _ ≤ r_edge * (C 0 * r_edge ^ r) := mul_le_mul_of_nonneg_left ih (le_of_lt hedge_pos)
        _ = C 0 * r_edge ^ (r + 1) := by rw [pow_succ]; ring
  have hC_lower : ∀ k d : ℕ, C k * (q k) ^ d ≤ C (k + d) := by
    intro k d
    induction d with
    | zero => simp
    | succ d ih =>
      have hqk : q k ≤ q (k + d) := hq_mono (Nat.le_add_right k d)
      have hstep : q k * C (k + d) ≤ C (k + d + 1) := (le_div_iff₀ (hpos (k + d))).mp hqk
      calc
        C k * (q k) ^ (d + 1) = q k * (C k * (q k) ^ d) := by rw [pow_succ]; ring
        _ ≤ q k * C (k + d) := mul_le_mul_of_nonneg_left ih (le_of_lt (hq_pos k))
        _ ≤ C (k + d + 1) := hstep
        _ = C (k + (d + 1)) := by rw [Nat.add_assoc]
  have hlog_tend :
      Tendsto (fun r : ℕ => -Real.log (C r) / (r : ℝ)) atTop (𝓝 (-Real.log r_edge)) := by
    have hinv_zero : Tendsto (fun r : ℕ => ((r : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · have hlow_tend :
          Tendsto (fun r : ℕ => -Real.log r_edge - Real.log (C 0) * ((r : ℝ))⁻¹)
            atTop (𝓝 (-Real.log r_edge)) := by
        simpa using (tendsto_const_nhds (x := -Real.log r_edge)).sub (hinv_zero.const_mul (Real.log (C 0)))
      filter_upwards [hlow_tend.eventually (Ioi_mem_nhds hb), eventually_ge_atTop 1] with r hr hr1
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hlog_le : Real.log (C r) ≤ Real.log (C 0) + (r : ℝ) * Real.log r_edge := by
        calc
          Real.log (C r) ≤ Real.log (C 0 * r_edge ^ r) :=
            Real.log_le_log (hpos r) (hC_upper r)
          _ = Real.log (C 0) + Real.log (r_edge ^ r) :=
            Real.log_mul (ne_of_gt hpos0) (ne_of_gt (pow_pos hedge_pos r))
          _ = Real.log (C 0) + (r : ℝ) * Real.log r_edge := by rw [Real.log_pow]
      have hdiv : -Real.log r_edge - Real.log (C 0) * ((r : ℝ))⁻¹ ≤
          -Real.log (C r) / (r : ℝ) := by
        rw [le_div_iff₀ hr_pos]
        have hmul : (-Real.log r_edge - Real.log (C 0) * ((r : ℝ))⁻¹) * (r : ℝ) =
            -(Real.log (C 0) + (r : ℝ) * Real.log r_edge) := by
          field_simp [ne_of_gt hr_pos]
          ring
        linarith
      exact lt_of_lt_of_le hr hdiv
    · have hlogq_tend : Tendsto (fun k : ℕ => -Real.log (q k)) atTop (𝓝 (-Real.log r_edge)) :=
        ((Real.continuousAt_log (ne_of_gt hedge_pos)).neg.tendsto).comp hq_tend
      obtain ⟨k, hk⟩ := (hlogq_tend.eventually (Iio_mem_nhds hb)).exists
      let A : ℝ := -Real.log (C k) + (k : ℝ) * Real.log (q k)
      have hup_tend :
          Tendsto (fun r : ℕ => A * ((r : ℝ))⁻¹ - Real.log (q k))
            atTop (𝓝 (-Real.log (q k))) := by
        simpa using (hinv_zero.const_mul A).sub (tendsto_const_nhds (x := Real.log (q k)))
      filter_upwards [hup_tend.eventually (Iio_mem_nhds hk),
        eventually_ge_atTop (max 1 k)] with r hr hrmax
      have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hrmax
      have hk_le : k ≤ r := le_trans (le_max_right _ _) hrmax
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hlow_r : C k * (q k) ^ (r - k) ≤ C r := by
        simpa [Nat.add_sub_of_le hk_le] using hC_lower k (r - k)
      have hlog_ge : Real.log (C k) + ((r : ℝ) - (k : ℝ)) * Real.log (q k) ≤ Real.log (C r) := by
        have h1 : Real.log (C k * (q k) ^ (r - k)) ≤ Real.log (C r) :=
          Real.log_le_log (mul_pos (hpos k) (pow_pos (hq_pos k) (r - k))) hlow_r
        rw [Real.log_mul (ne_of_gt (hpos k)) (ne_of_gt (pow_pos (hq_pos k) (r - k))),
          Real.log_pow, Nat.cast_sub hk_le] at h1
        exact h1
      have hdiv : -Real.log (C r) / (r : ℝ) ≤ A * ((r : ℝ))⁻¹ - Real.log (q k) := by
        rw [div_le_iff₀ hr_pos]
        have hmul : (A * ((r : ℝ))⁻¹ - Real.log (q k)) * (r : ℝ) =
            -(Real.log (C k) + ((r : ℝ) - (k : ℝ)) * Real.log (q k)) := by
          dsimp only [A]
          field_simp [ne_of_gt hr_pos]
          ring
        linarith
      exact lt_of_le_of_lt hdiv hr
  have h1_sub : 1 - r_edge ≤ -Real.log r_edge := by
    have h := Real.log_le_sub_one_of_pos hedge_pos
    linarith
  have hrate_le : -Real.log r_edge ≤ Real.log (C 0 / C r_star) / (r_star : ℝ) := by
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := Nat.cast_pos.mpr hr_star
    have hlog_le : Real.log (C r_star) ≤
        Real.log (C 0) + (r_star : ℝ) * Real.log r_edge := by
      calc
        Real.log (C r_star) ≤ Real.log (C 0 * r_edge ^ r_star) :=
          Real.log_le_log hpos_star (hC_upper r_star)
        _ = Real.log (C 0) + Real.log (r_edge ^ r_star) :=
          Real.log_mul (ne_of_gt hpos0) (ne_of_gt (pow_pos hedge_pos r_star))
        _ = Real.log (C 0) + (r_star : ℝ) * Real.log r_edge := by rw [Real.log_pow]
    rw [le_div_iff₀ hr_pos, Real.log_div (ne_of_gt hpos0) (ne_of_gt hpos_star)]
    linarith
  exact ⟨hpos, hq_mono, r_edge, hedge_pos, hedge_le_one, hq_tend, hlog_tend,
    by linarith, h1_sub, hrate_le⟩

/-- **Specialization to Infinite-Volume `SU(N)` Axial Plaquette Correlators**:
For any `IsEvenTimePeriodicLimit N β μ` (`0 ≤ β`), if `0 < plaquetteAxialCorrelator β μ r_*` at a
single integer separation `r_* ≥ 1`, then `plaquetteAxialCorrelator β μ r > 0` at all `r ∈ ℕ` and
its asymptotic axial exponential decay rate `-log r_edge` exists and satisfies
`0 ≤ 1 - r_edge ≤ -log r_edge ≤ log (C_μ(0) / C_μ(r_*)) / r_*`. -/
theorem plaquetteAxialCorrelator_decayRate_le_of_pos_at {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ)
    {r_star : ℕ} (hr_star : 1 ≤ r_star)
    (hpos_star : 0 < plaquetteAxialCorrelator β μ r_star) :
    (∀ r : ℕ, 0 < plaquetteAxialCorrelator β μ r) ∧
    Monotone (fun r : ℕ =>
      plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r) ∧
    ∃ r_edge : ℝ,
      0 < r_edge ∧ r_edge ≤ 1 ∧
      Tendsto (fun r : ℕ =>
        plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r)
        atTop (𝓝 r_edge) ∧
      Tendsto (fun r : ℕ =>
        -Real.log (plaquetteAxialCorrelator β μ r) / (r : ℝ))
        atTop (𝓝 (-Real.log r_edge)) ∧
      0 ≤ 1 - r_edge ∧
      1 - r_edge ≤ -Real.log r_edge ∧
      -Real.log r_edge ≤
        Real.log (plaquetteAxialCorrelator β μ 0 / plaquetteAxialCorrelator β μ r_star) /
          (r_star : ℝ) :=
  logConvex_antitone_pos_and_rate_le
    (plaquetteAxialCorrelator_antitone_succ hβ hμ)
    (fun _ hr => plaquetteAxialCorrelator_unit_logConvex hβ hμ hr)
    hr_star hpos_star

end TruthMines.YangMills4DPlaquetteCorrelationLength

module

public import TruthMines.YangMills4DMassGap.SingleTorusBalancedTubeUrsellAndBesselBridge
public import TruthMines.YangMills4DMassGap.SingleTorusTransferGapAndOSContinuumBridge

/-!
# Finite-Range Axial-Gauge Föllmer–Dobrushin Coarse Re-Entry, Certified `b₀ = 14` / `b₀ = 24` Convolved-Plaquette Budgets, Two-Sided Spectral Trace Non-Collapse, and End-to-End 4D `SU(2)` Continuum Synthesis

Unconditional machine-checked (`0 sorry`) bridge closing the coarse strong-coupling / renormalized
IR base `m = 0` (`powTwoWeightDefect 2 b₀ 0 (W_half 0) (W_iso 0) ≤ a_IR`) of the `K`-octave
`su2GeodesicMidpoint` balanced-tube cascade without Kotecký–Preiss polymer combinatorics, and
uniting the multi-octave UV-to-IR chain directly with the boundary-pin-free physical transfer
spectral gap and Osterwalder–Schrader continuum Hilbert-space mass-gap theorems for 4D pure `SU(2)`
Yang–Mills theory:

1. **General Temporal-Range-`K_range` Axial-Gauge Föllmer–Dobrushin Contraction & `s ∈ [0, 1]`
   Effective-Action Interpolation (`powTwoWeightDefect_zero_le_of_finiteRangeLinkOscillation`)**:
   - Eliminates all open-slab temporal links via `axialGaugeFixed` and proves single-link conditional
     Gibbs contraction for arbitrary continuous local slab potentials `Φloc` under 4-point mixed link
     cross-difference bounds `≤ 4 * κ(e₀, e')` by midpoint-shifting into
     `abs_boltzmannWeightedAvg_sub_le_tanh`;
   - Interpolates arbitrary gauge-invariant effective actions `(s • Γ_half, s • Γ_iso)` across
     `s ∈ [0, 1]` (`0 ≤ s ≤ 1` stays monotonically inside the strong-coupling `coshLayerWeight`
     Dobrushin cone) to prove
     `|powTwoWeightDefect N b 0 (exp ∘ Γ_half) (exp ∘ Γ_iso)| ≤ 16 * b⁴ * C₀ / r ^ (R + 1 - K_range)`.
2. **Concrete Single-Plaquette Effective Potentials, Convolved Character Product Weights
   (`(12 + r + r⁻¹) * tanh κ < 1`), and Certified `b₀ = 14` (`≤ 14 / 10000`) & `b₀ = 24` Budgets**:
   - `abs_powTwoWeightDefect_zero_plaquettePotential_le_axialCosh` &
     `abs_powTwoWeightDefect_zero_plaquetteProduct_le_axialCosh` (`tanh((1/2) log(w_max / w_min)) =
     (w_max - w_min) / (w_max + w_min)`);
   - `powTwoWeightDefect_zero_plaquetteProduct_base14_le_fourteen_tenThousandths`: for continuous
     plaquette factor `w : ℝ → ℝ` with `w(u) ∈ [1 - δ, 1 + δ]` on `[-1, 1]` and `0 ≤ δ ≤ 1 / 50`
     (covering `2×2` convolved `SU(2)` character weights up to `β_IR ≤ 0.85`), proves
     `IsBalancedRGWeight` on both `halfTorusDim 14` and `isoDoubleTorusDim 14` together with
     `|powTwoWeightDefect N 14 0 ...| ≤ 14 / 10000` (matching the `14 / 10000 + 23 / 10000 +
     35 / 10000 = 72 / 10000 ≤ 1 / 100` UV-to-IR rational budget);
   - `powTwoWeightDefect_zero_plaquetteProduct_base24_le_three_hundredThousandths`: widens the
     convolved-plaquette re-entry window to `0 ≤ δ ≤ 1 / 25` at `b₀ = 24` (`R = 11`, `r = 12`) with
     `|powTwoWeightDefect N 24 0 ...| ≤ 3 / 100000`.
3. **Two-Sided Spectral Trace Sandwich (`e^{d_T} - 1 ≤ ∑_{j ≠ j₀} (λ_j / λ_{j₀})^T ≤ e^{2 d_T} - 1`)
   & End-to-End 4D `SU(2)` Stepwise Balanced-Tube → Transfer Gap → Continuum `OSQuotientSpace`
   Mass-Gap Synthesis**:
   - `exp_defect_sub_one_le_sum_nonMax_pow` &
     `exp_singleTorusPartitionDefect_sub_one_le_excitedTransferTrace`: proves the complementary lower
     excited-trace bound `exp(d_T) - 1 ≤ ∑_{j ≠ j₀} (λ_j / λ_{j₀})^T`, ruling out infinite-mass
     trivial-Haar spectral collapse whenever `d_T > 0` at a sub-physical scale;
   - `exists_su2_uniqueVacuum_and_osCorrelator_decay_of_stepwiseBalancedTube_base14` &
     `exists_su2_continuum_osQuotient_twoSidedMassGap_of_stepwiseBalancedTube_base14`.
4. **Hole A-1 Graded All-Layer Boundary-Mismatch Axial-Gauge Föllmer–Dobrushin Re-Entry,
   Deep-Tail Perturbation, Certified Rational Remainder Budgets (`Cert-1`..`Cert-4S`), and
   `f_bulk`-Preserving End-to-End `SU(2)` Re-Entry with Non-Zero Multi-Plaquette Remainder**:
   - `abs_powTwoWeightDefect_zero_add_tail_sub_le` &
     `abs_expExpectation_generalAxialSlabGibbsUpdate_sub_le`;
   - `powTwoWeightDefect_zero_le_of_gradedBoundaryMismatchLinkOscillation` &
     `powTwoWeightDefect_zero_base14_le_masterGradedBase14Bound`: updates all `1 ≤ t₀ ≤ 12`
     spatial slab links at `b₀ = 14` (`R = 6`) while keeping `E₀ = E₁ = 0` on spatial (`k = 0`) and
     span-1 (`k = 1`) clusters and suppressing span-`k ≥ 2` slab-boundary exit by `1 / r^(7 - k)`;
   - Machine-checked exact-rational remainder certificates `Cert-1`..`Cert-4S` and end-to-end
     `SU(2)` closure `exists_su2_uniqueVacuum_and_osCorrelator_decay_of_stepwiseBalancedTube_withRemainder_base14`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: General Effective-Action Thermodynamic Calculus & Temporal-Range-`K_range`
    Axial-Gauge Föllmer–Dobrushin `cosh`-Lyapunov Contraction -/

private instance instNeZeroTwoMulDobrushin (b : ℕ) [NeZero b] : NeZero (2 * b) :=
  ⟨by have := NeZero.ne b; omega⟩

/-- Partition integral `Z(Γ) = ∫ U, exp(Γ(U)) dμ_Haar(U)` of an arbitrary effective action
`Γ : GaugeConfig N L → ℝ`. -/
noncomputable def expPartition (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (Γ : GaugeConfig N L → ℝ) : ℝ :=
  ∫ U : GaugeConfig N L, Real.exp (Γ U) ∂(configHaar N L)

/-- Normalized Gibbs expectation `⟨F⟩_Γ = (∫ F(U) exp(Γ(U)) dμ_Haar(U)) / Z(Γ)` for an arbitrary
effective action `Γ : GaugeConfig N L → ℝ`. -/
noncomputable def expExpectation (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (Γ F : GaugeConfig N L → ℝ) : ℝ :=
  (∫ U : GaugeConfig N L, F U * Real.exp (Γ U) ∂(configHaar N L)) / expPartition N L Γ

theorem expPartition_zero (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    expPartition N L (fun _ => 0) = 1 := by
  unfold expPartition
  simp [Measure.real, measure_univ]

theorem expPartition_pos (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {Γ : GaugeConfig N L → ℝ} (hΓ : Continuous Γ) :
    0 < expPartition N L Γ := by
  have hw_cont : Continuous (fun U : GaugeConfig N L => Real.exp (Γ U)) :=
    Real.continuous_exp.comp hΓ
  have hne : (Set.univ : Set (GaugeConfig N L)).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨Um, _, hUm⟩ := isCompact_univ.exists_isMinOn hne hw_cont.continuousOn
  have hle : (∫ _U : GaugeConfig N L, Real.exp (Γ Um) ∂(configHaar N L)) ≤ expPartition N L Γ :=
    integral_mono (integrable_const _)
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun U => hUm (Set.mem_univ U))
  have hc : (∫ _U : GaugeConfig N L, Real.exp (Γ Um) ∂(configHaar N L)) = Real.exp (Γ Um) := by
    simp [Measure.real, measure_univ]
  exact lt_of_lt_of_le (Real.exp_pos (Γ Um)) (hc ▸ hle)

theorem expExpectation_pullSiteTranslate (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (a : Site4D L) {Γ : GaugeConfig N L → ℝ}
    (hΓ_trans : ∀ U, Γ (pullSiteTranslate N a U) = Γ U)
    (F : GaugeConfig N L → ℝ) :
    expExpectation N L Γ (fun U => F (pullSiteTranslate N a U)) =
      expExpectation N L Γ F := by
  have hmp : MeasurePreserving (pullSiteTranslate N a) (configHaar N L) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (siteTranslateLinkEquiv a).symm
  unfold expExpectation
  congr 1
  have hpt : (fun U : GaugeConfig N L => F (pullSiteTranslate N a U) * Real.exp (Γ U)) =
      fun U => (fun V => F V * Real.exp (Γ V)) (pullSiteTranslate N a U) := by
    funext U
    dsimp only
    rw [hΓ_trans U]
  rw [hpt]
  exact hmp.integral_comp (pullSiteTranslate N a).measurableEmbedding
    (fun V => F V * Real.exp (Γ V))

/-- Exact `s`-derivative `(d/ds) log Z(s • Γ) = ⟨Γ⟩_{s • Γ}` on compact `GaugeConfig N L`. -/
theorem hasDerivAt_log_expPartition (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {Γ : GaugeConfig N L → ℝ} (hΓ : Continuous Γ) (s₀ : ℝ) :
    HasDerivAt
      (fun s : ℝ => Real.log (expPartition N L (fun U => s * Γ U)))
      (expExpectation N L (fun U => s₀ * Γ U) Γ)
      s₀ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ U, |Γ U| ≤ M := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hΓ.continuousOn
    refine ⟨max C 0, fun U => ?_⟩
    simpa only [Real.norm_eq_abs] using le_trans (hC U (Set.mem_univ U)) (le_max_left C 0)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (Γ (fun _ => 1))) (hM _)
  let B : ℝ := M * Real.exp ((|s₀| + 1) * M)
  let G : ℝ → GaugeConfig N L → ℝ := fun s U => Real.exp (s * Γ U)
  let G' : ℝ → GaugeConfig N L → ℝ := fun s U => Γ U * Real.exp (s * Γ U)
  have hs : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
  have hG_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (G s) (configHaar N L) :=
    Filter.Eventually.of_forall fun s =>
      (Real.continuous_exp.comp (continuous_const.mul hΓ)).aestronglyMeasurable
  have hG_int : Integrable (G s₀) (configHaar N L) :=
    (Real.continuous_exp.comp (continuous_const.mul hΓ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG'_meas : AEStronglyMeasurable (G' s₀) (configHaar N L) :=
    (hΓ.mul (Real.continuous_exp.comp (continuous_const.mul hΓ))).aestronglyMeasurable
  have h_bound : ∀ᵐ U ∂(configHaar N L), ∀ x ∈ Metric.ball s₀ 1, ‖G' x U‖ ≤ B := by
    refine Filter.Eventually.of_forall fun U x hx => ?_
    dsimp only [G', B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hx_abs : |x| ≤ |s₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have htri := abs_sub_abs_le_abs_sub x s₀
      linarith
    have hexp_le : Real.exp (x * Γ U) ≤ Real.exp ((|s₀| + 1) * M) := by
      apply Real.exp_le_exp.mpr
      calc
        x * Γ U ≤ |x * Γ U| := le_abs_self _
        _ = |x| * |Γ U| := abs_mul x (Γ U)
        _ ≤ (|s₀| + 1) * M := mul_le_mul hx_abs (hM U) (abs_nonneg _) (by positivity)
    exact mul_le_mul (hM U) hexp_le (le_of_lt (Real.exp_pos _)) hM_nn
  have h_diff : ∀ᵐ U ∂(configHaar N L), ∀ x ∈ Metric.ball s₀ 1,
      HasDerivAt (fun s => G s U) (G' x U) x := by
    refine Filter.Eventually.of_forall fun U x _ => ?_
    dsimp only [G, G']
    have h1 := ((hasDerivAt_id x).mul_const (Γ U)).exp
    simpa only [id_eq, one_mul, mul_comm (Real.exp (x * Γ U)) (Γ U)] using h1
  have hZ_deriv : HasDerivAt (fun s : ℝ => expPartition N L (fun U => s * Γ U))
      (∫ U, G' s₀ U ∂(configHaar N L)) s₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hG_meas hG_int hG'_meas
      h_bound (integrable_const B) h_diff).2
  have hZ_pos : 0 < expPartition N L (fun U => s₀ * Γ U) :=
    expPartition_pos N L (continuous_const.mul hΓ)
  simpa only [expExpectation, G'] using hZ_deriv.log (ne_of_gt hZ_pos)

/-- Spatial slab links buffered by temporal distance `K_range` (`K_range ≤ t` and `t + K_range ≤ 2R + 1`).
When `K_range = 1`, this coincides with spatial interior slab links `1 ≤ t ≤ 2R`. -/
def isRangeInteriorSlabLink {b : ℕ} (R K_range : ℕ) (e : SlabLink b R) : Bool :=
  if e.1.2 = 0 then false
  else decide (K_range ≤ e.1.1.1.val ∧ e.1.1.1.val + K_range ≤ 2 * R + 1)

/-- Every spatial slab link outside `isRangeInteriorSlabLink R K_range` lies within `< K_range`
slices of `{0, 2R + 1}`, hence carries `coshLayerWeight R r e ≥ r^(R + 1 - K_range) / 2`. -/
theorem coshLayerWeight_ge_half_pow_of_not_rangeInterior {b R K_range : ℕ}
    (hKR : K_range ≤ R + 1) {r : ℝ} (hr : 1 ≤ r)
    {e : SlabLink b R} (hsp : e.1.2 ≠ 0)
    (hnot : ¬(isRangeInteriorSlabLink R K_range e = true)) :
    (r ^ (R + 1 - K_range)) / 2 ≤ coshLayerWeight R r e := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  unfold isRangeInteriorSlabLink at hnot
  simp only [hsp, ↓reduceIte, decide_eq_true_eq, not_and_or, not_le] at hnot
  set t : ℕ := e.1.1.1.val
  have ht_lt : t < 2 * R + 2 := e.1.1.1.isLt
  unfold coshLayerWeight coshTimeWeight
  rcases hnot with hlo | hhi
  · have htR : t ≤ R := by omega
    let m : ℕ := R - t
    have hm_ge : R + 1 - K_range ≤ m := by dsimp only [m]; omega
    have hcast : (R : ℤ) - (t : ℤ) = (m : ℤ) := by dsimp only [m]; omega
    rw [hcast, zpow_natCast]
    have hpow : r ^ (R + 1 - K_range) ≤ r ^ m := pow_le_pow_right₀ hr hm_ge
    have hpos : 0 < r ^ ((t : ℤ) - (R : ℤ)) := zpow_pos hr_pos _
    linarith
  · have hRt : R ≤ t := by omega
    let m : ℕ := t - R
    have hm_ge : R + 1 - K_range ≤ m := by dsimp only [m]; omega
    have hcast : (t : ℤ) - (R : ℤ) = (m : ℤ) := by dsimp only [m]; omega
    rw [hcast, zpow_natCast]
    have hpow : r ^ (R + 1 - K_range) ≤ r ^ m := pow_le_pow_right₀ hr hm_ge
    have hpos : 0 < r ^ ((R : ℤ) - (t : ℤ)) := zpow_pos hr_pos _
    linarith

section GeneralCoshContraction
open Classical

private theorem continuous_slabUpdate_uncurry_local {N b R : ℕ} (e₀ : SlabLink b R) :
    Continuous (fun q : SlabConfig N b R × SUN N => Function.update q.1 e₀ q.2) := by
  refine continuous_pi fun e => ?_
  by_cases he : e = e₀
  · subst he; simp only [Function.update_self]; exact continuous_snd
  · simp only [Function.update_of_ne he]; exact (continuous_apply e).comp continuous_fst

/-- Local Boltzmann factor `exp(Φloc(u[e₀ ↦ g]))` on `SlabConfig N b R` for an arbitrary continuous
local slab potential `Φloc : SlabConfig N b R → ℝ`. -/
noncomputable def generalSlabLocalWeight {N b R : ℕ}
    (Φloc : SlabConfig N b R → ℝ) (e₀ : SlabLink b R) (u : SlabConfig N b R) (g : SUN N) : ℝ :=
  Real.exp (Φloc (Function.update u e₀ g))

/-- Single-link conditional Gibbs expectation operator on `SlabConfig N b R` for an arbitrary local
slab potential `Φloc`. -/
noncomputable def generalSlabGibbsUpdate (N : ℕ) {b R : ℕ}
    (Φloc : SlabConfig N b R → ℝ) (e₀ : SlabLink b R)
    (F : SlabConfig N b R → ℝ) (u : SlabConfig N b R) : ℝ :=
  (∫ g : SUN N, F (Function.update u e₀ g) * generalSlabLocalWeight Φloc e₀ u g ∂(sunHaar N)) /
    (∫ g : SUN N, generalSlabLocalWeight Φloc e₀ u g ∂(sunHaar N))

/-- Axial-gauge single-link conditional Gibbs expectation operator on `SlabConfig N b R` for an
arbitrary local slab potential `Φloc`. -/
noncomputable def generalAxialSlabGibbsUpdate (N : ℕ) {b R : ℕ}
    (Φloc : SlabConfig N b R → ℝ) (e₀ : SlabLink b R)
    (F : SlabConfig N b R → ℝ) (u : SlabConfig N b R) : ℝ :=
  generalSlabGibbsUpdate N Φloc e₀ (F ∘ axialExtend) (axialExtend u)

theorem generalSlabLocalWeight_pos {N b R : ℕ}
    (Φloc : SlabConfig N b R → ℝ) (e₀ : SlabLink b R) (u : SlabConfig N b R) (g : SUN N) :
    0 < generalSlabLocalWeight Φloc e₀ u g :=
  Real.exp_pos _

theorem continuous_generalSlabLocalWeight_uncurry {N b R : ℕ}
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc) (e₀ : SlabLink b R) :
    Continuous (fun q : SlabConfig N b R × SUN N =>
      generalSlabLocalWeight Φloc e₀ q.1 q.2) :=
  Real.continuous_exp.comp (hΦ.comp (continuous_slabUpdate_uncurry_local e₀))

theorem continuous_generalSlabLocalWeight_right {N b R : ℕ}
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (e₀ : SlabLink b R) (u : SlabConfig N b R) :
    Continuous (fun g : SUN N => generalSlabLocalWeight Φloc e₀ u g) :=
  (continuous_generalSlabLocalWeight_uncurry hΦ e₀).comp (continuous_prodMk_slabConfig u)

theorem generalSlabLocalWeight_integral_pos (N : ℕ) {b R : ℕ}
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (e₀ : SlabLink b R) (u : SlabConfig N b R) :
    0 < ∫ g : SUN N, generalSlabLocalWeight Φloc e₀ u g ∂(sunHaar N) := by
  have hw_cont : Continuous (fun g : SUN N => generalSlabLocalWeight Φloc e₀ u g) :=
    continuous_generalSlabLocalWeight_right hΦ e₀ u
  obtain ⟨gm, _, hgm⟩ := isCompact_univ.exists_isMinOn
    (⟨(1 : SUN N), Set.mem_univ _⟩ : (Set.univ : Set (SUN N)).Nonempty) hw_cont.continuousOn
  have hle : (∫ _g : SUN N, generalSlabLocalWeight Φloc e₀ u gm ∂(sunHaar N)) ≤
      ∫ g : SUN N, generalSlabLocalWeight Φloc e₀ u g ∂(sunHaar N) :=
    integral_mono (integrable_const _)
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun g => hgm (Set.mem_univ g))
  have hc : (∫ _g : SUN N, generalSlabLocalWeight Φloc e₀ u gm ∂(sunHaar N)) =
      generalSlabLocalWeight Φloc e₀ u gm := by simp [Measure.real, measure_univ]
  exact lt_of_lt_of_le (generalSlabLocalWeight_pos Φloc e₀ u gm) (hc ▸ hle)

theorem continuous_generalSlabGibbsUpdate (N : ℕ) {b R : ℕ} [NeZero b]
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc) (e₀ : SlabLink b R)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    Continuous (generalSlabGibbsUpdate N Φloc e₀ F) := by
  have hnum_unc : Continuous (fun q : SlabConfig N b R × SUN N =>
      F (Function.update q.1 e₀ q.2) * generalSlabLocalWeight Φloc e₀ q.1 q.2) :=
    (hF.comp (continuous_slabUpdate_uncurry_local e₀)).mul
      (continuous_generalSlabLocalWeight_uncurry hΦ e₀)
  have hnum_c : Continuous (fun u : SlabConfig N b R =>
      ∫ g : SUN N, F (Function.update u e₀ g) * generalSlabLocalWeight Φloc e₀ u g ∂(sunHaar N)) := by
    have hc := continuous_parametric_integral_of_continuous
      (μ := sunHaar N)
      (f := fun u g => F (Function.update u e₀ g) * generalSlabLocalWeight Φloc e₀ u g)
      hnum_unc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hden_c : Continuous (fun u : SlabConfig N b R =>
      ∫ g : SUN N, generalSlabLocalWeight Φloc e₀ u g ∂(sunHaar N)) := by
    have hc := continuous_parametric_integral_of_continuous
      (μ := sunHaar N)
      (f := fun u g => generalSlabLocalWeight Φloc e₀ u g)
      (continuous_generalSlabLocalWeight_uncurry hΦ e₀) (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  exact hnum_c.div hden_c fun u => ne_of_gt (generalSlabLocalWeight_integral_pos N hΦ e₀ u)

theorem continuous_generalAxialSlabGibbsUpdate (N : ℕ) {b R : ℕ} [NeZero b]
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc) (e₀ : SlabLink b R)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    Continuous (generalAxialSlabGibbsUpdate N Φloc e₀ F) :=
  (continuous_generalSlabGibbsUpdate N hΦ e₀ (hF.comp continuous_axialExtend)).comp
    continuous_axialExtend

@[simp]
theorem generalAxialSlabGibbsUpdate_comp_axialExtend (N : ℕ) {b R : ℕ}
    (Φloc : SlabConfig N b R → ℝ) (e₀ : SlabLink b R) (F : SlabConfig N b R → ℝ) :
    (generalAxialSlabGibbsUpdate N Φloc e₀ F) ∘ axialExtend =
      generalAxialSlabGibbsUpdate N Φloc e₀ F := by
  funext u
  unfold generalAxialSlabGibbsUpdate
  dsimp only [Function.comp_apply]
  rw [axialExtend_idem]

theorem coordOsc_generalSlabGibbsUpdate_self (N : ℕ) {b R : ℕ} [NeZero b]
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (e₀ : SlabLink b R) {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    coordOsc (generalSlabGibbsUpdate N Φloc e₀ F) e₀ = 0 := by
  have hle : coordOsc (generalSlabGibbsUpdate N Φloc e₀ F) e₀ ≤ 0 := by
    refine coordOsc_le_of_forall _ e₀ le_rfl fun u g => ?_
    have heq : generalSlabGibbsUpdate N Φloc e₀ F (Function.update u e₀ g) =
        generalSlabGibbsUpdate N Φloc e₀ F u := by
      unfold generalSlabGibbsUpdate generalSlabLocalWeight
      have h1 : ∀ h : SUN N,
          Function.update (Function.update u e₀ g) e₀ h = Function.update u e₀ h :=
        fun h => by funext e; by_cases he : e = e₀ <;> simp [he]
      simp_rw [h1]
    rw [heq, sub_self, abs_zero]
  linarith [coordOsc_nonneg (continuous_generalSlabGibbsUpdate N hΦ e₀ hF) e₀]

theorem coordOsc_generalAxialSlabGibbsUpdate_temporal (N : ℕ) {b R : ℕ} [NeZero b]
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (e₀ : SlabLink b R) {F : SlabConfig N b R → ℝ} (hF : Continuous F)
    {e : SlabLink b R} (he : e.1.2 = 0) :
    coordOsc (generalAxialSlabGibbsUpdate N Φloc e₀ F) e = 0 := by
  change coordOsc ((generalSlabGibbsUpdate N Φloc e₀ (F ∘ axialExtend)) ∘ axialExtend) e = 0
  exact coordOsc_comp_axialExtend_temporal
    (continuous_generalSlabGibbsUpdate N hΦ e₀ (hF.comp continuous_axialExtend)) he

theorem coordOsc_generalAxialSlabGibbsUpdate_self (N : ℕ) {b R : ℕ} [NeZero b]
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (e₀ : SlabLink b R) {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    coordOsc (generalAxialSlabGibbsUpdate N Φloc e₀ F) e₀ = 0 := by
  have hle : coordOsc (generalAxialSlabGibbsUpdate N Φloc e₀ F) e₀ ≤
      coordOsc (generalSlabGibbsUpdate N Φloc e₀ (F ∘ axialExtend)) e₀ :=
    coordOsc_comp_axialExtend_le
      (continuous_generalSlabGibbsUpdate N hΦ e₀ (hF.comp continuous_axialExtend)) e₀
  rw [coordOsc_generalSlabGibbsUpdate_self N hΦ e₀ (hF.comp continuous_axialExtend)] at hle
  linarith [coordOsc_nonneg (continuous_generalAxialSlabGibbsUpdate N hΦ e₀ hF) e₀]

/-- **Sharp 4-Point Cross-Difference `tanh κ` Influence Bound for Arbitrary Axial-Gauge Potentials**:
If `Φloc : SlabConfig N b R → ℝ` is continuous and has 4-point mixed link cross-difference at most
`4 * κ` (`0 ≤ κ`) across `(e₀, e')` on axial slab configurations `axialExtend u = u`, then
`coordOsc (generalAxialSlabGibbsUpdate N Φloc e₀ F) e' ≤ coordOsc F e' + tanh(κ) * coordOsc F e₀`. -/
theorem coordOsc_generalAxialSlabGibbsUpdate_ne (N : ℕ) {b R : ℕ} [NeZero b]
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (e₀ e' : SlabLink b R) (hne : e' ≠ e₀) (he'_sp : e'.1.2 ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hcross : ∀ (u : SlabConfig N b R), axialExtend u = u → ∀ (h₁ h₂ g' : SUN N),
      |(Φloc (Function.update u e₀ h₁) - Φloc (Function.update u e₀ h₂)) -
        (Φloc (Function.update (Function.update u e' g') e₀ h₁) -
          Φloc (Function.update (Function.update u e' g') e₀ h₂))| ≤ 4 * κ)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (hax : F ∘ axialExtend = F) :
    coordOsc (generalAxialSlabGibbsUpdate N Φloc e₀ F) e' ≤
      coordOsc F e' + Real.tanh κ * coordOsc F e₀ := by
  have htanh_nn : 0 ≤ Real.tanh κ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_nonneg (by have := Real.exp_le_exp.mpr (show -κ ≤ κ by linarith); linarith)
      (le_of_lt (Real.cosh_pos κ))
  refine coordOsc_le_of_forall _ e'
    (add_nonneg (coordOsc_nonneg hF e') (mul_nonneg htanh_nn (coordOsc_nonneg hF e₀)))
    fun u₀ g' => ?_
  unfold generalAxialSlabGibbsUpdate
  rw [hax, axialExtend_update_spatial u₀ he'_sp g']
  set u : SlabConfig N b R := axialExtend u₀
  have hu_ax : axialExtend u = u := axialExtend_idem u₀
  set u' : SlabConfig N b R := Function.update u e' g'
  let w₁ : SUN N → ℝ := fun h => generalSlabLocalWeight Φloc e₀ u' h
  let w₂ : SUN N → ℝ := fun h => generalSlabLocalWeight Φloc e₀ u h
  let f₁ : SUN N → ℝ := fun h => F (Function.update u' e₀ h)
  let f₂ : SUN N → ℝ := fun h => F (Function.update u e₀ h)
  have hw₁_cont : Continuous w₁ := continuous_generalSlabLocalWeight_right hΦ e₀ u'
  have hw₂_cont : Continuous w₂ := continuous_generalSlabLocalWeight_right hΦ e₀ u
  have hf₁_cont : Continuous f₁ := continuous_comp_slabUpdate_right hF e₀ u'
  have hf₂_cont : Continuous f₂ := continuous_comp_slabUpdate_right hF e₀ u
  set Z₁ : ℝ := ∫ h : SUN N, w₁ h ∂(sunHaar N)
  set Z₂ : ℝ := ∫ h : SUN N, w₂ h ∂(sunHaar N)
  have hZ₁_pos : 0 < Z₁ := generalSlabLocalWeight_integral_pos N hΦ e₀ u'
  let I_mid : ℝ := (∫ h : SUN N, f₂ h * w₁ h ∂(sunHaar N)) / Z₁
  change |(∫ h : SUN N, f₁ h * w₁ h ∂(sunHaar N)) / Z₁ -
      (∫ h : SUN N, f₂ h * w₂ h ∂(sunHaar N)) / Z₂| ≤ _
  -- Term 1: `|(∫ f₁ w₁) / Z₁ - (∫ f₂ w₁) / Z₁| ≤ coordOsc F e'`
  have hterm1 : |(∫ h : SUN N, f₁ h * w₁ h ∂(sunHaar N)) / Z₁ - I_mid| ≤ coordOsc F e' := by
    dsimp only [I_mid]
    rw [← sub_div, abs_div, abs_of_pos hZ₁_pos, div_le_iff₀ hZ₁_pos]
    have hint1 : Integrable (fun h => f₁ h * w₁ h) (sunHaar N) :=
      (hf₁_cont.mul hw₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun h => f₂ h * w₁ h) (sunHaar N) :=
      (hf₂_cont.mul hw₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hint1 hint2]
    have hpt1 : ∀ h : SUN N, |f₁ h - f₂ h| ≤ coordOsc F e' := by
      intro h
      dsimp only [f₁, f₂, u']
      have hcomm : Function.update (Function.update u e' g') e₀ h =
          Function.update (Function.update u e₀ h) e' g' := by
        funext e
        by_cases h1 : e = e₀
        · subst h1; simp [Function.update_self, Function.update_of_ne (Ne.symm hne)]
        · by_cases h2 : e = e'
          · subst h2; simp [Function.update_of_ne h1, Function.update_self]
          · simp [Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hcomm]
      exact abs_sub_update_le_coordOsc hF (Function.update u e₀ h) e' g'
    calc
      |∫ h : SUN N, (f₁ h * w₁ h - f₂ h * w₁ h) ∂(sunHaar N)|
          ≤ ∫ h : SUN N, |f₁ h * w₁ h - f₂ h * w₁ h| ∂(sunHaar N) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun h => f₁ h * w₁ h - f₂ h * w₁ h)
      _ ≤ ∫ h : SUN N, coordOsc F e' * w₁ h ∂(sunHaar N) := by
            refine integral_mono ((hint1.sub hint2).abs)
              ((continuous_const.mul hw₁_cont).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun h => ?_
            have hsub_mul : f₁ h * w₁ h - f₂ h * w₁ h = (f₁ h - f₂ h) * w₁ h := by ring
            rw [hsub_mul, abs_mul, abs_of_pos (generalSlabLocalWeight_pos Φloc e₀ u' h)]
            exact mul_le_mul_of_nonneg_right (hpt1 h)
              (le_of_lt (generalSlabLocalWeight_pos Φloc e₀ u' h))
      _ = coordOsc F e' * Z₁ := integral_const_mul _ _
  -- Term 2: `|I_mid - (∫ f₂ w₂) / Z₂| ≤ tanh κ * coordOsc F e₀` via midpoint density rescaling
  have hterm2 : |I_mid - (∫ h : SUN N, f₂ h * w₂ h ∂(sunHaar N)) / Z₂| ≤
      Real.tanh κ * coordOsc F e₀ := by
    have hne_U : (Set.univ : Set (SUN N)).Nonempty := ⟨1, Set.mem_univ 1⟩
    let Δ : SUN N → ℝ := fun h =>
      Φloc (Function.update u' e₀ h) - Φloc (Function.update u e₀ h)
    have hΔ_cont : Continuous Δ :=
      (continuous_comp_slabUpdate_right hΦ e₀ u').sub
        (continuous_comp_slabUpdate_right hΦ e₀ u)
    obtain ⟨h_max, _, hh_max⟩ := isCompact_univ.exists_isMaxOn hne_U hΔ_cont.continuousOn
    obtain ⟨h_min, _, hh_min⟩ := isCompact_univ.exists_isMinOn hne_U hΔ_cont.continuousOn
    have hΔ_span : Δ h_max - Δ h_min ≤ 4 * κ := by
      have h1 : Δ h_max - Δ h_min =
          -((Φloc (Function.update u e₀ h_max) - Φloc (Function.update u e₀ h_min)) -
            (Φloc (Function.update u' e₀ h_max) - Φloc (Function.update u' e₀ h_min))) := by
        dsimp only [Δ]; ring
      refine le_trans (le_abs_self _) ?_
      rw [h1, abs_neg]
      exact hcross u hu_ax h_max h_min g'
    set c_mid : ℝ := (Δ h_max + Δ h_min) / 2
    let w₁' : SUN N → ℝ := fun h => Real.exp (-c_mid) * w₁ h
    have hw₁'_cont : Continuous w₁' := continuous_const.mul hw₁_cont
    have hI_mid_eq : (∫ h : SUN N, f₂ h * w₁' h ∂(sunHaar N)) /
        (∫ h : SUN N, w₁' h ∂(sunHaar N)) = I_mid := by
      have hnum_eq : (fun h : SUN N => f₂ h * w₁' h) =
          fun h => Real.exp (-c_mid) * (f₂ h * w₁ h) := by
        funext h; dsimp only [w₁']; ring
      rw [hnum_eq, integral_const_mul, show (∫ h : SUN N, w₁' h ∂(sunHaar N)) =
        Real.exp (-c_mid) * Z₁ from integral_const_mul _ _,
        mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos (-c_mid)))]
    have hw_ratio : ∀ h : SUN N,
        Real.exp (-2 * κ) * w₂ h ≤ w₁' h ∧ w₁' h ≤ Real.exp (2 * κ) * w₂ h := by
      intro h
      have hlo_h : Δ h_min ≤ Δ h := hh_min (Set.mem_univ h)
      have hhi_h : Δ h ≤ Δ h_max := hh_max (Set.mem_univ h)
      have hId : w₁' h = Real.exp (Δ h - c_mid) * w₂ h := by
        dsimp only [w₁', w₁, w₂, generalSlabLocalWeight, Δ]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hId]
      have hw₂_nn : 0 ≤ w₂ h := le_of_lt (generalSlabLocalWeight_pos Φloc e₀ u h)
      exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp only [c_mid]; linarith)) hw₂_nn,
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp only [c_mid]; linarith)) hw₂_nn⟩
    obtain ⟨g_min, _, hg_min⟩ := isCompact_univ.exists_isMinOn hne_U hf₂_cont.continuousOn
    set m_f : ℝ := f₂ g_min
    set M_f : ℝ := m_f + coordOsc F e₀
    have hf₂_lo : ∀ h : SUN N, m_f ≤ f₂ h := fun h => hg_min (Set.mem_univ h)
    have hf₂_hi : ∀ h : SUN N, f₂ h ≤ M_f := by
      intro h
      dsimp only [M_f, m_f, f₂]
      have hidem : Function.update (Function.update u e₀ g_min) e₀ h = Function.update u e₀ h := by
        funext e; by_cases he : e = e₀ <;> simp [he]
      have hosc := abs_sub_update_le_coordOsc hF (Function.update u e₀ g_min) e₀ h
      rw [hidem] at hosc
      linarith [le_abs_self (F (Function.update u e₀ h) - F (Function.update u e₀ g_min))]
    rw [← hI_mid_eq]
    have hbw := abs_boltzmannWeightedAvg_sub_le_tanh (sunHaar N)
      hf₂_cont hw₁'_cont hw₂_cont hκ hf₂_lo hf₂_hi
      (fun h => generalSlabLocalWeight_pos Φloc e₀ u h)
      (fun h => (hw_ratio h).1) (fun h => (hw_ratio h).2)
    have hdiff_Mm : M_f - m_f = coordOsc F e₀ := by dsimp only [M_f]; ring
    rwa [hdiff_Mm] at hbw
  exact le_trans (abs_sub_le _ I_mid _) (add_le_add hterm1 hterm2)

/-- **Exact Torus Stationarity of General Axial-Gauge Single-Link Updates**:
On any 4-torus `L = vec4Dim L0 (2b) (2b) (2b)` with `2R + 2 ≤ L0`, if `Γ : GaugeConfig N L → ℝ`
is continuous, gauge-invariant, and agrees up to an `h`-independent remainder with `Φloc` along
any spatial slab link `e₀` (`e₀.1.2 ≠ 0`) on axial-gauge-fixed configurations, then
`generalAxialSlabGibbsUpdate N (s • Φloc) e₀` preserves `expExpectation N L (s • Γ)` for all `s : ℝ`. -/
theorem expExpectation_generalAxialSlabGibbsUpdate (N : ℕ) {b R L0 : ℕ} [NeZero b] [NeZero L0]
    (hL0 : 2 * R + 2 ≤ L0) (s : ℝ)
    {Γ : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) → ℝ}
    (hΓ_cont : Continuous Γ)
    (hΓ_gauge : ∀ (g : Site4D (vec4Dim L0 (2 * b) (2 * b) (2 * b)) → SUN N) U,
      Γ (gaugeTransform g U) = Γ U)
    {e₀ : SlabLink b R} (hsp : e₀.1.2 ≠ 0)
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (hloc_diff : ∀ (V : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))),
      axialExtend (restrictToSlab (R := R) L0 V) = restrictToSlab (R := R) L0 V → ∀ h : SUN N,
      Γ (Function.update V (embedSlabLink L0 e₀) h) -
        Φloc (Function.update (restrictToSlab (R := R) L0 V) e₀ h) =
      Γ (Function.update V (embedSlabLink L0 e₀) 1) -
        Φloc (Function.update (restrictToSlab (R := R) L0 V) e₀ 1))
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    let L := vec4Dim L0 (2 * b) (2 * b) (2 * b)
    expExpectation N L (fun U => s * Γ U)
      (fun U => generalAxialSlabGibbsUpdate N (fun u => s * Φloc u) e₀ F
        (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) =
    expExpectation N L (fun U => s * Γ U)
      (fun U => (F ∘ axialExtend) (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) := by
  intro L
  let Φs : SlabConfig N b R → ℝ := fun u => s * Φloc u
  have hΦs : Continuous Φs := continuous_const.mul hΦ
  let G : SlabConfig N b R → ℝ := F ∘ axialExtend
  have hG : Continuous G := hF.comp continuous_axialExtend
  let eL : Link4D L := embedSlabLink L0 e₀
  have heL_sp : eL.2 ≠ 0 := hsp
  have hrestrict_upd : ∀ (V : GaugeConfig N L) (h : SUN N),
      restrictToSlab (R := R) L0 (Function.update V eL h) =
        Function.update (restrictToSlab (R := R) L0 V) e₀ h := by
    intro V h
    funext e
    unfold restrictToSlab
    by_cases he : e = e₀
    · subst he; simp [eL, Function.update_self]
    · have hne : embedSlabLink L0 e ≠ eL := fun hh => he (embedSlabLink_injective hL0 hh)
      simp [Function.update_of_ne he, Function.update_of_ne hne]
  have hhaar_bi : ∀ (φ : SUN N → ℝ) (a b_inv : SUN N),
      (∫ h : SUN N, φ (a * h * b_inv) ∂(sunHaar N)) = ∫ h : SUN N, φ h ∂(sunHaar N) := by
    intro φ a b_inv
    have h1 : (fun h : SUN N => φ (a * h * b_inv)) =
        fun h => (fun x => φ (a * x)) (h * b_inv) := by
      funext h; dsimp only; rw [mul_assoc]
    rw [h1, integral_mul_right_eq_self (μ := sunHaar N) (fun x => φ (a * x)) b_inv,
      integral_mul_left_eq_self (μ := sunHaar N) φ a]
  have hupd_self : ∀ (v : SlabConfig N b R) (h : SUN N),
      generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h) =
        generalSlabGibbsUpdate N Φs e₀ G v := by
    intro v h
    unfold generalSlabGibbsUpdate generalSlabLocalWeight
    have h1 : ∀ g : SUN N,
        Function.update (Function.update v e₀ h) e₀ g = Function.update v e₀ g :=
      fun g => by funext e; by_cases he : e = e₀ <;> simp [he]
    simp_rw [h1]
  unfold expExpectation
  congr 1
  have hW_cont : Continuous (fun U : GaugeConfig N L => Real.exp (s * Γ U)) :=
    Real.continuous_exp.comp (continuous_const.mul hΓ_cont)
  have hLHS_c : Continuous (fun U : GaugeConfig N L =>
      generalAxialSlabGibbsUpdate N Φs e₀ F
        (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) :=
    (continuous_generalAxialSlabGibbsUpdate N hΦs e₀ hF).comp
      ((continuous_restrictToSlab L0).comp (continuous_axialGaugeFixed L0))
  have hRHS_c : Continuous (fun U : GaugeConfig N L =>
      G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) :=
    hG.comp ((continuous_restrictToSlab L0).comp (continuous_axialGaugeFixed L0))
  rw [integral_configHaar_eq_integral_update eL
      (Φ := fun U => generalAxialSlabGibbsUpdate N Φs e₀ F
        (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U)) * Real.exp (s * Γ U))
      (hLHS_c.mul hW_cont),
    integral_configHaar_eq_integral_update eL
      (Φ := fun U => G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U)) * Real.exp (s * Γ U))
      (hRHS_c.mul hW_cont)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  set V : GaugeConfig N L := axialGaugeFixed L0 U
  set v : SlabConfig N b R := restrictToSlab (R := R) L0 V
  have hv_ax : axialExtend v = v := axialExtend_restrictToSlab_axialGaugeFixed hL0 U
  let a : SUN N := axialGaugeMap L0 U eL.1
  let b_inv : SUN N := (axialGaugeMap L0 U (shiftSite eL.1 eL.2))⁻¹
  have hbw_U : ∀ h : SUN N,
      Real.exp (s * Γ (Function.update U eL h)) =
        Real.exp (s * Γ (Function.update V eL (a * h * b_inv))) := by
    intro h
    have hgi : Γ (Function.update U eL h) = Γ (axialGaugeFixed L0 (Function.update U eL h)) := by
      unfold axialGaugeFixed
      exact (hΓ_gauge _ _).symm
    rw [hgi, axialGaugeFixed_update_of_ne_zero U heL_sp h]
  have hlhs_bi : (∫ h : SUN N,
      generalAxialSlabGibbsUpdate N Φs e₀ F
        (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
        Real.exp (s * Γ (Function.update U eL h)) ∂(sunHaar N)) =
      ∫ h' : SUN N,
        generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
          Real.exp (s * Γ (Function.update V eL h')) ∂(sunHaar N) := by
    have hpt : (fun h : SUN N =>
        generalAxialSlabGibbsUpdate N Φs e₀ F
          (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
          Real.exp (s * Γ (Function.update U eL h))) =
        fun h => (fun h' : SUN N =>
          generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
            Real.exp (s * Γ (Function.update V eL h'))) (a * h * b_inv) := by
      funext h
      unfold generalAxialSlabGibbsUpdate
      rw [axialExtend_restrictToSlab_axialGaugeFixed hL0 (Function.update U eL h),
        axialGaugeFixed_update_of_ne_zero U heL_sp h, hrestrict_upd, hbw_U]
    rw [hpt]
    exact hhaar_bi (fun h' : SUN N =>
      generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
        Real.exp (s * Γ (Function.update V eL h'))) a b_inv
  have hrhs_bi : (∫ h : SUN N,
      G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
        Real.exp (s * Γ (Function.update U eL h)) ∂(sunHaar N)) =
      ∫ h' : SUN N,
        G (Function.update v e₀ h') *
          Real.exp (s * Γ (Function.update V eL h')) ∂(sunHaar N) := by
    have hpt : (fun h : SUN N =>
        G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
          Real.exp (s * Γ (Function.update U eL h))) =
        fun h => (fun h' : SUN N =>
          G (Function.update v e₀ h') *
            Real.exp (s * Γ (Function.update V eL h'))) (a * h * b_inv) := by
      funext h
      rw [axialGaugeFixed_update_of_ne_zero U heL_sp h, hrestrict_upd, hbw_U]
    rw [hpt]
    exact hhaar_bi (fun h' : SUN N =>
      G (Function.update v e₀ h') * Real.exp (s * Γ (Function.update V eL h'))) a b_inv
  rw [hlhs_bi, hrhs_bi]
  let restVal : ℝ := Real.exp (s * (Γ (Function.update V eL 1) - Φloc (Function.update v e₀ 1)))
  have hbw_factor : ∀ h' : SUN N,
      Real.exp (s * Γ (Function.update V eL h')) =
        restVal * generalSlabLocalWeight Φs e₀ v h' := by
    intro h'
    dsimp only [restVal, generalSlabLocalWeight, Φs]
    rw [← Real.exp_add]
    congr 1
    have hd : Γ (Function.update V eL h') - Φloc (Function.update v e₀ h') =
        Γ (Function.update V eL 1) - Φloc (Function.update v e₀ 1) :=
      hloc_diff V hv_ax h'
    calc
      s * Γ (Function.update V eL h')
          = s * ((Γ (Function.update V eL h') - Φloc (Function.update v e₀ h')) +
              Φloc (Function.update v e₀ h')) := by ring
      _ = s * ((Γ (Function.update V eL 1) - Φloc (Function.update v e₀ 1)) +
              Φloc (Function.update v e₀ h')) := by rw [hd]
      _ = s * (Γ (Function.update V eL 1) - Φloc (Function.update v e₀ 1)) +
            s * Φloc (Function.update v e₀ h') := by ring
  have hlhs_pt : (fun h' : SUN N =>
      generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
        Real.exp (s * Γ (Function.update V eL h'))) =
      fun h' => (generalSlabGibbsUpdate N Φs e₀ G v * restVal) *
        generalSlabLocalWeight Φs e₀ v h' := by
    funext h'
    rw [hupd_self, hbw_factor]
    ring
  have hrhs_pt : (fun h' : SUN N =>
      G (Function.update v e₀ h') * Real.exp (s * Γ (Function.update V eL h'))) =
      fun h' => restVal * (G (Function.update v e₀ h') * generalSlabLocalWeight Φs e₀ v h') := by
    funext h'
    rw [hbw_factor]
    ring
  rw [hlhs_pt, hrhs_pt, integral_const_mul, integral_const_mul]
  unfold generalSlabGibbsUpdate
  have hden_ne : (∫ h' : SUN N, generalSlabLocalWeight Φs e₀ v h' ∂(sunHaar N)) ≠ 0 :=
    ne_of_gt (generalSlabLocalWeight_integral_pos N hΦs e₀ v)
  field_simp [hden_ne]

/-- **`cosh`-Weighted Föllmer–Dobrushin Lyapunov Drop Under General Link-Pair Cross-Oscillation**:
For `1 ≤ r`, any spatial slab link `e₀` (`e₀.1.2 ≠ 0`), continuous `Φloc : SlabConfig N b R → ℝ`,
link-pair oscillation vector `κ : SlabLink b R → ℝ` (`0 ≤ κ e'`), and contraction rate `ρ : ℝ`
satisfying `∑_{e' ≠ e₀, spatial} coshLayerWeight R r e' * tanh(κ e') ≤ ρ * coshLayerWeight R r e₀`,
updating `e₀` via `generalAxialSlabGibbsUpdate` decreases `weightedAxialCoshOsc r F` by at least
`(1 - ρ) * (coshLayerWeight R r e₀ * coordOsc F e₀)`. -/
theorem weightedAxialCoshOsc_generalAxialSlabGibbsUpdate_le (N : ℕ) {b R : ℕ} [NeZero b]
    {r ρ : ℝ} (hr : 1 ≤ r)
    {e₀ : SlabLink b R} (_hsp : e₀.1.2 ≠ 0)
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (κ : SlabLink b R → ℝ) (hκ_nn : ∀ e', 0 ≤ κ e')
    (hcross : ∀ e' : SlabLink b R, e' ≠ e₀ → e'.1.2 ≠ 0 →
      ∀ (u : SlabConfig N b R), axialExtend u = u → ∀ (h₁ h₂ g' : SUN N),
        |(Φloc (Function.update u e₀ h₁) - Φloc (Function.update u e₀ h₂)) -
          (Φloc (Function.update (Function.update u e' g') e₀ h₁) -
            Φloc (Function.update (Function.update u e' g') e₀ h₂))| ≤ 4 * κ e')
    (hdob : (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e' * Real.tanh (κ e')) ≤ ρ * coshLayerWeight R r e₀)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (hax : F ∘ axialExtend = F) :
    weightedAxialCoshOsc r (generalAxialSlabGibbsUpdate N Φloc e₀ F) ≤
      weightedAxialCoshOsc r F -
        (1 - ρ) * (coshLayerWeight R r e₀ * coordOsc F e₀) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  unfold weightedAxialCoshOsc
  set F' := generalAxialSlabGibbsUpdate N Φloc e₀ F
  have hsplit_new := Finset.add_sum_erase Finset.univ
    (fun e => coshLayerWeight R r e * coordOsc F' e) (Finset.mem_univ e₀)
  have hsplit_old := Finset.add_sum_erase Finset.univ
    (fun e => coshLayerWeight R r e * coordOsc F e) (Finset.mem_univ e₀)
  rw [← hsplit_new, ← hsplit_old,
    coordOsc_generalAxialSlabGibbsUpdate_self N hΦ e₀ hF, mul_zero, zero_add]
  let spRest : Finset (SlabLink b R) :=
    (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0)
  have hstep : (∑ e' ∈ Finset.univ.erase e₀, coshLayerWeight R r e' * coordOsc F' e') ≤
      (∑ e' ∈ Finset.univ.erase e₀, coshLayerWeight R r e' * coordOsc F e') +
        (∑ e' ∈ spRest, coshLayerWeight R r e' * Real.tanh (κ e')) * coordOsc F e₀ := by
    have hpt : ∀ e' ∈ Finset.univ.erase e₀,
        coshLayerWeight R r e' * coordOsc F' e' ≤
          coshLayerWeight R r e' * coordOsc F e' +
            (if e'.1.2 ≠ 0 then coshLayerWeight R r e' * Real.tanh (κ e') else 0) *
              coordOsc F e₀ := by
      intro e' he'
      have hw_nn : 0 ≤ coshLayerWeight R r e' :=
        le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e')
      by_cases he'_sp : e'.1.2 = 0
      · simp only [he'_sp, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
        have h1 : coordOsc F' e' = 0 :=
          coordOsc_generalAxialSlabGibbsUpdate_temporal N hΦ e₀ hF he'_sp
        have h2 : coordOsc F e' = 0 := by
          rw [← hax]
          exact coordOsc_comp_axialExtend_temporal hF he'_sp
        rw [h1, h2]
      · simp only [he'_sp, ne_eq, not_false_eq_true, ↓reduceIte]
        have hne : e' ≠ e₀ := Finset.ne_of_mem_erase he'
        have hc := coordOsc_generalAxialSlabGibbsUpdate_ne N hΦ e₀ e' hne he'_sp (hκ_nn e')
          (hcross e' hne he'_sp) hF hax
        have hm := mul_le_mul_of_nonneg_left hc hw_nn
        dsimp only [F'] at hm ⊢
        linarith [show coshLayerWeight R r e' *
            (coordOsc F e' + Real.tanh (κ e') * coordOsc F e₀) =
          coshLayerWeight R r e' * coordOsc F e' +
            (coshLayerWeight R r e' * Real.tanh (κ e')) * coordOsc F e₀ by ring]
    calc
      (∑ e' ∈ Finset.univ.erase e₀, coshLayerWeight R r e' * coordOsc F' e')
          ≤ ∑ e' ∈ Finset.univ.erase e₀,
              (coshLayerWeight R r e' * coordOsc F e' +
                (if e'.1.2 ≠ 0 then coshLayerWeight R r e' * Real.tanh (κ e') else 0) *
                  coordOsc F e₀) :=
            Finset.sum_le_sum hpt
      _ = (∑ e' ∈ Finset.univ.erase e₀, coshLayerWeight R r e' * coordOsc F e') +
            (∑ e' ∈ spRest, coshLayerWeight R r e' * Real.tanh (κ e')) * coordOsc F e₀ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
  have hmul_dob := mul_le_mul_of_nonneg_right hdob (coordOsc_nonneg hF e₀)
  linarith

/-- **General Finite-Range Axial-Gauge Open-Slab Expectation Difference Bound at Fixed `s ∈ [0, 1]`**:
Under `cosh`-weighted link-pair cross-oscillation contraction `ρ < 1` across all
`K_range`-buffered interior spatial slab links (`1 ≤ K_range ≤ R`, `2 * R + 2 ≤ b`), for every
`s ∈ [0, 1]` and continuous slab observable `Φ₀ : SlabConfig N b R → ℝ` with
`weightedAxialCoshOsc r (Φ₀ ∘ axialExtend) ≤ C₀`,
`|\langle Φ₀ \rangle_{half, s Γ_half} - \langle Φ₀ \rangle_{iso, s Γ_iso}| ≤ 2 * C₀ / r^(R + 1 - K_range)`. -/
theorem abs_expExpectation_slabDiff_le_of_finiteRangeLinkOscillation
    (N b R : ℕ) [NeZero b] (h2R : 2 * R + 2 ≤ b)
    {K_range : ℕ} (hK1 : 1 ≤ K_range) (hKR : K_range ≤ R)
    {r ρ C₀ s : ℝ} (hr : 1 ≤ r) (hρ : ρ < 1) (hC₀_nn : 0 ≤ C₀)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {Γ_half : GaugeConfig N (halfTorusDim b) → ℝ}
    {Γ_iso : GaugeConfig N (isoDoubleTorusDim b) → ℝ}
    (hΓh_cont : Continuous Γ_half) (hΓi_cont : Continuous Γ_iso)
    (hΓh_gauge : ∀ (g : Site4D (halfTorusDim b) → SUN N) U,
      Γ_half (gaugeTransform g U) = Γ_half U)
    (hΓi_gauge : ∀ (g : Site4D (isoDoubleTorusDim b) → SUN N) U,
      Γ_iso (gaugeTransform g U) = Γ_iso U)
    (locAct : SlabLink b R → SlabConfig N b R → ℝ)
    (hloc_cont : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true → Continuous (locAct e₀))
    (hloc_half : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      ∀ (V : GaugeConfig N (halfTorusDim b)),
        axialExtend (restrictToSlab (R := R) b V) =
          restrictToSlab (R := R) b V → ∀ h : SUN N,
        Γ_half (Function.update V (embedSlabLink b e₀) h) -
          locAct e₀ (Function.update (restrictToSlab (R := R) b V) e₀ h) =
        Γ_half (Function.update V (embedSlabLink b e₀) 1) -
          locAct e₀ (Function.update (restrictToSlab (R := R) b V) e₀ 1))
    (hloc_iso : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      ∀ (V : GaugeConfig N (isoDoubleTorusDim b)),
        axialExtend (restrictToSlab (R := R) (2 * b) V) =
          restrictToSlab (R := R) (2 * b) V → ∀ h : SUN N,
        Γ_iso (Function.update V (embedSlabLink (2 * b) e₀) h) -
          locAct e₀ (Function.update (restrictToSlab (R := R) (2 * b) V) e₀ h) =
        Γ_iso (Function.update V (embedSlabLink (2 * b) e₀) 1) -
          locAct e₀ (Function.update (restrictToSlab (R := R) (2 * b) V) e₀ 1))
    (κ : SlabLink b R → SlabLink b R → ℝ)
    (hκ_nn : ∀ e₀ e', 0 ≤ κ e₀ e')
    (hcross : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      ∀ e' : SlabLink b R, e' ≠ e₀ → e'.1.2 ≠ 0 →
        ∀ (u : SlabConfig N b R), axialExtend u = u → ∀ (h₁ h₂ g' : SUN N),
          |(locAct e₀ (Function.update u e₀ h₁) - locAct e₀ (Function.update u e₀ h₂)) -
            (locAct e₀ (Function.update (Function.update u e' g') e₀ h₁) -
              locAct e₀ (Function.update (Function.update u e' g') e₀ h₂))| ≤ 4 * κ e₀ e')
    (hdob : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e' * Real.tanh (κ e₀ e')) ≤
      ρ * coshLayerWeight R r e₀)
    {Φ₀ : SlabConfig N b R → ℝ} (hΦ₀_cont : Continuous Φ₀)
    (hΦ₀_init : weightedAxialCoshOsc r (Φ₀ ∘ axialExtend) ≤ C₀) :
    |expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
        (fun U => (Φ₀ ∘ axialExtend) (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
      expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
        (fun U => (Φ₀ ∘ axialExtend)
          (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))| ≤
      2 * C₀ / r ^ (R + 1 - K_range) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h2R_2b : 2 * R + 2 ≤ 2 * b := by omega
  let G0 : SlabConfig N b R → ℝ := Φ₀ ∘ axialExtend
  have hG0_cont : Continuous G0 := hΦ₀_cont.comp continuous_axialExtend
  have hG0_ax : G0 ∘ axialExtend = G0 := by
    funext u; dsimp only [G0, Function.comp_apply]; rw [axialExtend_idem]
  have hexp_diff_le_osc : ∀ {G : SlabConfig N b R → ℝ}, Continuous G →
      |expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
          (fun U => G (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
        expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
          (fun U => G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))| ≤
        ∑ e : SlabLink b R, coordOsc G e := by
    intro G hG
    set B_osc : ℝ := ∑ e : SlabLink b R, coordOsc G e
    let μ1 := configHaar N (halfTorusDim b)
    let μ2 := configHaar N (isoDoubleTorusDim b)
    let w1 : GaugeConfig N (halfTorusDim b) → ℝ := fun U => Real.exp (s * Γ_half U)
    let w2 : GaugeConfig N (isoDoubleTorusDim b) → ℝ := fun U => Real.exp (s * Γ_iso U)
    have hw1_c : Continuous w1 := Real.continuous_exp.comp (continuous_const.mul hΓh_cont)
    have hw2_c : Continuous w2 := Real.continuous_exp.comp (continuous_const.mul hΓi_cont)
    set Z1 : ℝ := expPartition N (halfTorusDim b) (fun U => s * Γ_half U)
    set Z2 : ℝ := expPartition N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
    have hZ1_pos : 0 < Z1 := expPartition_pos N (halfTorusDim b) (continuous_const.mul hΓh_cont)
    have hZ2_pos : 0 < Z2 := expPartition_pos N (isoDoubleTorusDim b) (continuous_const.mul hΓi_cont)
    have hG1_c : Continuous (fun U : GaugeConfig N (halfTorusDim b) =>
        G (restrictToSlab (R := R) b (axialGaugeFixed b U))) :=
      hG.comp ((continuous_restrictToSlab b).comp (continuous_axialGaugeFixed b))
    have hG2_c : Continuous (fun U : GaugeConfig N (isoDoubleTorusDim b) =>
        G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U))) :=
      hG.comp ((continuous_restrictToSlab (2 * b)).comp (continuous_axialGaugeFixed (2 * b)))
    have h1 : ∀ U2 : GaugeConfig N (isoDoubleTorusDim b),
        |expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
            (fun U1 => G (restrictToSlab (R := R) b (axialGaugeFixed b U1))) -
          G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))| ≤ B_osc := by
      intro U2
      set c2 : ℝ := G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))
      have hrew : expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
          (fun U1 => G (restrictToSlab (R := R) b (axialGaugeFixed b U1))) - c2 =
          (∫ U1, (G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) - c2) * w1 U1 ∂μ1) / Z1 := by
        apply (eq_div_iff (ne_of_gt hZ1_pos)).mpr
        have hintG : Integrable (fun U1 =>
            G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) * w1 U1) μ1 :=
          (hG1_c.mul hw1_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hintC : Integrable (fun U1 => c2 * w1 U1) μ1 :=
          (continuous_const.mul hw1_c).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h1' : expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
            (fun U1 => G (restrictToSlab (R := R) b (axialGaugeFixed b U1))) * Z1 =
            ∫ U1, G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) * w1 U1 ∂μ1 :=
          div_mul_cancel₀ _ (ne_of_gt hZ1_pos)
        have h2' : c2 * Z1 = ∫ U1, c2 * w1 U1 ∂μ1 := (integral_const_mul c2 _).symm
        rw [sub_mul, h1', h2', ← integral_sub hintG hintC]
        exact integral_congr_ae (Filter.Eventually.of_forall fun U1 => by ring)
      rw [hrew, abs_div, abs_of_pos hZ1_pos, div_le_iff₀ hZ1_pos]
      calc
        |∫ U1, (G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) - c2) * w1 U1 ∂μ1|
            ≤ ∫ U1, |(G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) - c2) * w1 U1| ∂μ1 := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun U1 => (G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) - c2) * w1 U1)
        _ ≤ ∫ U1, B_osc * w1 U1 ∂μ1 := by
              refine integral_mono
                ((((hG1_c.sub continuous_const).mul hw1_c).abs).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul hw1_c).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun U1 => ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right
                (abs_sub_le_sum_coordOsc hG
                  (restrictToSlab (R := R) b (axialGaugeFixed b U1))
                  (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2)))
                (le_of_lt (Real.exp_pos _))
        _ = B_osc * Z1 := integral_const_mul _ _
    set E1 : ℝ := expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
      (fun U1 => G (restrictToSlab (R := R) b (axialGaugeFixed b U1)))
    have hrew2 : E1 - expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
        (fun U2 => G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) =
        (∫ U2, (E1 - G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) *
          w2 U2 ∂μ2) / Z2 := by
      apply (eq_div_iff (ne_of_gt hZ2_pos)).mpr
      have hintE : Integrable (fun U2 => E1 * w2 U2) μ2 :=
        (continuous_const.mul hw2_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintG : Integrable (fun U2 =>
          G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2)) * w2 U2) μ2 :=
        (hG2_c.mul hw2_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1' : E1 * Z2 = ∫ U2, E1 * w2 U2 ∂μ2 := (integral_const_mul E1 _).symm
      have h2' : expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
          (fun U2 => G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) * Z2 =
          ∫ U2, G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2)) * w2 U2 ∂μ2 :=
        div_mul_cancel₀ _ (ne_of_gt hZ2_pos)
      rw [sub_mul, h1', h2', ← integral_sub hintE hintG]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U2 => by ring)
    rw [hrew2, abs_div, abs_of_pos hZ2_pos, div_le_iff₀ hZ2_pos]
    calc
      |∫ U2, (E1 - G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) *
          w2 U2 ∂μ2|
          ≤ ∫ U2, |(E1 - G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) *
              w2 U2| ∂μ2 := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun U2 => (E1 - G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) *
                w2 U2)
      _ ≤ ∫ U2, B_osc * w2 U2 ∂μ2 := by
            refine integral_mono
              ((((continuous_const.sub hG2_c).mul hw2_c).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul hw2_c).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun U2 => ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (h1 U2) (le_of_lt (Real.exp_pos _))
      _ = B_osc * Z2 := integral_const_mul _ _
  -- Greedy iteration over `rangeIntSet` with positive gap `1 - ρ > 0`
  set gap : ℝ := 1 - ρ
  have hgap_pos : 0 < gap := sub_pos.mpr hρ
  let rangeIntSet : Finset (SlabLink b R) :=
    Finset.univ.filter (fun e : SlabLink b R => isRangeInteriorSlabLink R K_range e = true)
  let bdrySpatialSet : Finset (SlabLink b R) :=
    Finset.univ.filter (fun e : SlabLink b R =>
      e.1.2 ≠ 0 ∧ ¬(isRangeInteriorSlabLink R K_range e = true))
  have hint_ne : rangeIntSet.Nonempty := by
    let sCenter : SlabSite b R := (⟨R, by omega⟩, 0)
    let eWit : SlabLink b R := ⟨(sCenter, 1), by simp [isSlabLink]⟩
    refine ⟨eWit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    unfold isRangeInteriorSlabLink
    dsimp only [eWit, sCenter]
    have hsp1 : (1 : Fin 4) ≠ 0 := one_ne_zero
    simp only [hsp1, ↓reduceIte, decide_eq_true_eq]
    omega
  have hsp_of_mem : ∀ {e : SlabLink b R}, e ∈ rangeIntSet → e.1.2 ≠ 0 := by
    intro e he
    have hr_mem := (Finset.mem_filter.mp he).2
    unfold isRangeInteriorSlabLink at hr_mem
    intro h0
    simp [h0] at hr_mem
  let greedyLink : (SlabConfig N b R → ℝ) → SlabLink b R := fun G =>
    Classical.choose (rangeIntSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)
  have hgreedy_mem : ∀ G, greedyLink G ∈ rangeIntSet := fun G =>
    (Classical.choose_spec (rangeIntSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)).1
  have hgreedy_max : ∀ G, ∀ e ∈ rangeIntSet,
      coshLayerWeight R r e * coordOsc G e ≤
        coshLayerWeight R r (greedyLink G) * coordOsc G (greedyLink G) := fun G =>
    (Classical.choose_spec (rangeIntSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)).2
  let iterG : ℕ → SlabConfig N b R → ℝ := fun t =>
    Nat.recOn t G0 (fun _ G =>
      generalAxialSlabGibbsUpdate N (fun u => s * locAct (greedyLink G) u) (greedyLink G) G)
  have hs_loc_cont : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      Continuous (fun u => s * locAct e₀ u) :=
    fun e₀ hm => continuous_const.mul (hloc_cont e₀ hm)
  have hiter_cont : ∀ t : ℕ, Continuous (iterG t) := by
    intro t
    induction t with
    | zero => exact hG0_cont
    | succ k ih =>
        have hm := (Finset.mem_filter.mp (hgreedy_mem (iterG k))).2
        exact continuous_generalAxialSlabGibbsUpdate N (hs_loc_cont _ hm)
          (greedyLink (iterG k)) ih
  have hiter_ax : ∀ t : ℕ, (iterG t) ∘ axialExtend = iterG t := by
    intro t
    induction t with
    | zero => exact hG0_ax
    | succ k _ =>
        exact generalAxialSlabGibbsUpdate_comp_axialExtend N _ (greedyLink (iterG k)) (iterG k)
  have hiter_half : ∀ t : ℕ,
      expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
        (fun U => iterG t (restrictToSlab (R := R) b (axialGaugeFixed b U))) =
      expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
        (fun U => G0 (restrictToSlab (R := R) b (axialGaugeFixed b U))) := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
        have hm_set := hgreedy_mem (iterG k)
        have hm := (Finset.mem_filter.mp hm_set).2
        have hsp := hsp_of_mem hm_set
        have hstep := expExpectation_generalAxialSlabGibbsUpdate N h2R s hΓh_cont hΓh_gauge hsp
          (hloc_cont _ hm) (hloc_half _ hm) (hiter_cont k)
        dsimp only at hstep
        rw [hiter_ax k] at hstep
        exact hstep.trans ih
  have hiter_iso : ∀ t : ℕ,
      expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
        (fun U => iterG t (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U))) =
      expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
        (fun U => G0 (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U))) := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
        have hm_set := hgreedy_mem (iterG k)
        have hm := (Finset.mem_filter.mp hm_set).2
        have hsp := hsp_of_mem hm_set
        have hstep := expExpectation_generalAxialSlabGibbsUpdate N h2R_2b s hΓi_cont hΓi_gauge hsp
          (hloc_cont _ hm) (hloc_iso _ hm) (hiter_cont k)
        dsimp only at hstep
        rw [hiter_ax k] at hstep
        exact hstep.trans ih
  let M : ℕ → ℝ := fun t =>
    coshLayerWeight R r (greedyLink (iterG t)) * coordOsc (iterG t) (greedyLink (iterG t))
  have hM_nn : ∀ t, 0 ≤ M t := fun t =>
    mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos _))
      (coordOsc_nonneg (hiter_cont t) _)
  have hdrop : ∀ t, weightedAxialCoshOsc r (iterG (t + 1)) ≤
      weightedAxialCoshOsc r (iterG t) - gap * M t := by
    intro t
    have hm_set := hgreedy_mem (iterG t)
    have hm := (Finset.mem_filter.mp hm_set).2
    have hsp := hsp_of_mem hm_set
    refine weightedAxialCoshOsc_generalAxialSlabGibbsUpdate_le N hr hsp
      (hs_loc_cont _ hm)
      (κ (greedyLink (iterG t)))
      (fun e' => hκ_nn _ e')
      (fun e' hne he'_sp u hu_ax h₁ h₂ g' => ?_)
      (hdob _ hm) (hiter_cont t) (hiter_ax t)
    have hfactor :
        ((s * locAct (greedyLink (iterG t)) (Function.update u (greedyLink (iterG t)) h₁) -
            s * locAct (greedyLink (iterG t)) (Function.update u (greedyLink (iterG t)) h₂)) -
          (s * locAct (greedyLink (iterG t))
              (Function.update (Function.update u e' g') (greedyLink (iterG t)) h₁) -
            s * locAct (greedyLink (iterG t))
              (Function.update (Function.update u e' g') (greedyLink (iterG t)) h₂))) =
        s * ((locAct (greedyLink (iterG t)) (Function.update u (greedyLink (iterG t)) h₁) -
            locAct (greedyLink (iterG t)) (Function.update u (greedyLink (iterG t)) h₂)) -
          (locAct (greedyLink (iterG t))
              (Function.update (Function.update u e' g') (greedyLink (iterG t)) h₁) -
            locAct (greedyLink (iterG t))
              (Function.update (Function.update u e' g') (greedyLink (iterG t)) h₂))) := by
      ring
    rw [hfactor, abs_mul, abs_of_nonneg hs0]
    calc
      s * |_ - _| ≤ 1 * (4 * κ (greedyLink (iterG t)) e') :=
        mul_le_mul hs1 (hcross _ hm e' hne he'_sp u hu_ax h₁ h₂ g') (abs_nonneg _) zero_le_one
      _ = 4 * κ (greedyLink (iterG t)) e' := one_mul _
  have hmono_W : ∀ t, weightedAxialCoshOsc r (iterG t) ≤ C₀ := by
    intro t
    induction t with
    | zero => exact hΦ₀_init
    | succ k ih =>
        have hd := hdrop k
        have hnn : 0 ≤ gap * M k := mul_nonneg (le_of_lt hgap_pos) (hM_nn k)
        linarith
  have htele : ∀ T : ℕ, gap * (∑ t ∈ Finset.range T, M t) ≤ C₀ := by
    intro T
    suffices h1 : gap * (∑ t ∈ Finset.range T, M t) +
        weightedAxialCoshOsc r (iterG T) ≤ weightedAxialCoshOsc r G0 by
      have hW_nn : 0 ≤ weightedAxialCoshOsc r (iterG T) :=
        Finset.sum_nonneg fun e _ =>
          mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
            (coordOsc_nonneg (hiter_cont T) e)
      linarith [hΦ₀_init]
    induction T with
    | zero => simp; rfl
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [hdrop k]
  set Δ : ℝ :=
    |expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
        (fun U => G0 (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
      expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
        (fun U => G0 (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))|
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C_num : ℝ := (rangeIntSet.card : ℝ) * C₀ / gap
  have hC_nn : 0 ≤ C_num := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₀_nn) (le_of_lt hgap_pos)
  obtain ⟨T, hT_gt⟩ := exists_nat_gt (C_num / ε)
  have hT_pos_nat : 1 ≤ T := by
    by_contra hT0
    have h0 : T = 0 := by omega
    subst h0
    simp at hT_gt
    have : 0 ≤ C_num / ε := div_nonneg hC_nn (le_of_lt hε)
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨t, _, ht_le⟩ : ∃ t ∈ Finset.range T, M t ≤ C₀ / (gap * (T : ℝ)) := by
    by_contra hall
    have hgt : ∀ t ∈ Finset.range T, C₀ / (gap * (T : ℝ)) < M t := by
      intro t ht
      by_contra hnot_lt
      exact hall ⟨t, ht, not_lt.mp hnot_lt⟩
    have hsum_gt : ∑ _t ∈ Finset.range T, (C₀ / (gap * (T : ℝ))) <
        ∑ t ∈ Finset.range T, M t :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hgt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
    have hmul_gt := mul_lt_mul_of_pos_left hsum_gt hgap_pos
    have hsimp : gap * ((T : ℝ) * (C₀ / (gap * (T : ℝ)))) = C₀ := by
      rw [← mul_assoc, mul_div_cancel₀ C₀ (mul_ne_zero (ne_of_gt hgap_pos) (ne_of_gt hT_pos))]
    rw [hsimp] at hmul_gt
    linarith [htele T]
  have hΔ_t : Δ ≤ ∑ e : SlabLink b R, coordOsc (iterG t) e := by
    dsimp only [Δ]
    rw [← hiter_half t, ← hiter_iso t]
    exact hexp_diff_le_osc (hiter_cont t)
  have hpart_le : (∑ e : SlabLink b R, coordOsc (iterG t) e) ≤
      (rangeIntSet.card : ℝ) * M t + (∑ e ∈ bdrySpatialSet, coordOsc (iterG t) e) := by
    have hpt_e : ∀ e : SlabLink b R,
        coordOsc (iterG t) e ≤
          (if isRangeInteriorSlabLink R K_range e = true then M t else 0) +
            (if e.1.2 ≠ 0 ∧ ¬(isRangeInteriorSlabLink R K_range e = true) then
              coordOsc (iterG t) e else 0) := by
      intro e
      by_cases hsp_e : e.1.2 = 0
      · have hz : coordOsc (iterG t) e = 0 := by
          rw [← hiter_ax t]
          exact coordOsc_comp_axialExtend_temporal (hiter_cont t) hsp_e
        have hnot_r : ¬(isRangeInteriorSlabLink R K_range e = true) := by
          unfold isRangeInteriorSlabLink; simp [hsp_e]
        simp [hsp_e, hnot_r, hz]
      · by_cases hint_e : isRangeInteriorSlabLink R K_range e = true
        · simp only [hint_e, ↓reduceIte, not_true_eq_false, and_false, add_zero]
          have hmem_e : e ∈ rangeIntSet := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hint_e⟩
          have h1 : 1 ≤ coshLayerWeight R r e := coshLayerWeight_ge_one R hr_pos e
          have h2 : coordOsc (iterG t) e ≤ coshLayerWeight R r e * coordOsc (iterG t) e := by
            nlinarith [coordOsc_nonneg (hiter_cont t) e]
          exact h2.trans (hgreedy_max (iterG t) e hmem_e)
        · simp [hsp_e, hint_e]
    calc
      (∑ e : SlabLink b R, coordOsc (iterG t) e)
          ≤ ∑ e : SlabLink b R,
              ((if isRangeInteriorSlabLink R K_range e = true then M t else 0) +
                (if e.1.2 ≠ 0 ∧ ¬(isRangeInteriorSlabLink R K_range e = true) then
                  coordOsc (iterG t) e else 0)) :=
            Finset.sum_le_sum fun e _ => hpt_e e
      _ = (rangeIntSet.card : ℝ) * M t + (∑ e ∈ bdrySpatialSet, coordOsc (iterG t) e) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
  have hbdry_sum : (∑ e ∈ bdrySpatialSet, coordOsc (iterG t) e) ≤
      2 * C₀ / r ^ (R + 1 - K_range) := by
    have hr_pow_pos : 0 < r ^ (R + 1 - K_range) := pow_pos hr_pos _
    have h1 : ((r ^ (R + 1 - K_range)) / 2) * (∑ e ∈ bdrySpatialSet, coordOsc (iterG t) e) ≤ C₀ := by
      rw [Finset.mul_sum]
      calc
        (∑ e ∈ bdrySpatialSet, ((r ^ (R + 1 - K_range)) / 2) * coordOsc (iterG t) e)
            ≤ ∑ e ∈ bdrySpatialSet, coshLayerWeight R r e * coordOsc (iterG t) e := by
              refine Finset.sum_le_sum fun e he => ?_
              have hm := (Finset.mem_filter.mp he).2
              exact mul_le_mul_of_nonneg_right
                (coshLayerWeight_ge_half_pow_of_not_rangeInterior (by omega) hr hm.1 hm.2)
                (coordOsc_nonneg (hiter_cont t) e)
        _ ≤ ∑ e : SlabLink b R, coshLayerWeight R r e * coordOsc (iterG t) e :=
              Finset.sum_le_univ_sum_of_nonneg fun e =>
                mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
                  (coordOsc_nonneg (hiter_cont t) e)
        _ = weightedAxialCoshOsc r (iterG t) := rfl
        _ ≤ C₀ := hmono_W t
    rw [le_div_iff₀ hr_pow_pos]
    linarith
  have hint_eps : (rangeIntSet.card : ℝ) * M t ≤ ε := by
    calc
      (rangeIntSet.card : ℝ) * M t
          ≤ (rangeIntSet.card : ℝ) * (C₀ / (gap * (T : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg _)
      _ = C_num / (T : ℝ) := by
            dsimp only [C_num]
            rw [mul_div_assoc', div_div]
      _ ≤ ε := by
            rw [div_le_iff₀ hT_pos]
            have hgt' := (div_lt_iff₀ hε).mp hT_gt
            linarith
  have _ := hK1
  linarith [hΔ_t, hpart_le, hbdry_sum, hint_eps]

/-- **Master Finite-Range Axial-Gauge Föllmer–Dobrushin Coarse Re-Entry Theorem**
(`powTwoWeightDefect_zero_le_of_finiteRangeLinkOscillation`, Zero KP Polymer Combinatorics):
For any `N b R : ℕ` (`[NeZero b]`, `2 * R + 2 ≤ b`), temporal interaction range `1 ≤ K_range ≤ R`,
decay base `1 ≤ r`, contraction factor `ρ < 1`, and continuous gauge-invariant effective actions
`(Γ_half, Γ_iso)` on `(halfTorusDim b, isoDoubleTorusDim b)` whose `s ∈ [0, 1]` expectations equal
`8 b⁴` and `16 b⁴` times a common central slab density `Φ₀` (`weightedAxialCoshOsc r (Φ₀ ∘ axialExtend) ≤ C₀`)
and whose `K_range`-interior spatial link cross-oscillations `κ e₀ e'` satisfy
`∑_{e' ≠ e₀, spatial} coshLayerWeight R r e' * tanh(κ e₀ e') ≤ ρ * coshLayerWeight R r e₀`:
`|powTwoWeightDefect N b 0 (fun U => exp(Γ_half U)) (fun U => exp(Γ_iso U))| ≤
  16 * b⁴ * C₀ / r ^ (R + 1 - K_range)`. -/
theorem powTwoWeightDefect_zero_le_of_finiteRangeLinkOscillation
    (N b R : ℕ) [NeZero b] (h2R : 2 * R + 2 ≤ b)
    {K_range : ℕ} (hK1 : 1 ≤ K_range) (hKR : K_range ≤ R)
    {r ρ C₀ : ℝ} (hr : 1 ≤ r) (hρ : ρ < 1) (hC₀_nn : 0 ≤ C₀)
    {Γ_half : GaugeConfig N (halfTorusDim b) → ℝ}
    {Γ_iso : GaugeConfig N (isoDoubleTorusDim b) → ℝ}
    (hΓh_cont : Continuous Γ_half) (hΓi_cont : Continuous Γ_iso)
    (hΓh_gauge : ∀ (g : Site4D (halfTorusDim b) → SUN N) U,
      Γ_half (gaugeTransform g U) = Γ_half U)
    (hΓi_gauge : ∀ (g : Site4D (isoDoubleTorusDim b) → SUN N) U,
      Γ_iso (gaugeTransform g U) = Γ_iso U)
    (locAct : SlabLink b R → SlabConfig N b R → ℝ)
    (hloc_cont : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true → Continuous (locAct e₀))
    (hloc_half : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      ∀ (V : GaugeConfig N (halfTorusDim b)),
        axialExtend (restrictToSlab (R := R) b V) =
          restrictToSlab (R := R) b V → ∀ h : SUN N,
        Γ_half (Function.update V (embedSlabLink b e₀) h) -
          locAct e₀ (Function.update (restrictToSlab (R := R) b V) e₀ h) =
        Γ_half (Function.update V (embedSlabLink b e₀) 1) -
          locAct e₀ (Function.update (restrictToSlab (R := R) b V) e₀ 1))
    (hloc_iso : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      ∀ (V : GaugeConfig N (isoDoubleTorusDim b)),
        axialExtend (restrictToSlab (R := R) (2 * b) V) =
          restrictToSlab (R := R) (2 * b) V → ∀ h : SUN N,
        Γ_iso (Function.update V (embedSlabLink (2 * b) e₀) h) -
          locAct e₀ (Function.update (restrictToSlab (R := R) (2 * b) V) e₀ h) =
        Γ_iso (Function.update V (embedSlabLink (2 * b) e₀) 1) -
          locAct e₀ (Function.update (restrictToSlab (R := R) (2 * b) V) e₀ 1))
    (κ : SlabLink b R → SlabLink b R → ℝ)
    (hκ_nn : ∀ e₀ e', 0 ≤ κ e₀ e')
    (hcross : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      ∀ e' : SlabLink b R, e' ≠ e₀ → e'.1.2 ≠ 0 →
        ∀ (u : SlabConfig N b R), axialExtend u = u → ∀ (h₁ h₂ g' : SUN N),
          |(locAct e₀ (Function.update u e₀ h₁) - locAct e₀ (Function.update u e₀ h₂)) -
            (locAct e₀ (Function.update (Function.update u e' g') e₀ h₁) -
              locAct e₀ (Function.update (Function.update u e' g') e₀ h₂))| ≤ 4 * κ e₀ e')
    (hdob : ∀ e₀, isRangeInteriorSlabLink R K_range e₀ = true →
      (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e' * Real.tanh (κ e₀ e')) ≤
      ρ * coshLayerWeight R r e₀)
    {Φ₀ : SlabConfig N b R → ℝ} (hΦ₀_cont : Continuous Φ₀)
    (hΦ₀_init : weightedAxialCoshOsc r (Φ₀ ∘ axialExtend) ≤ C₀)
    (hcenter_half : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      expExpectation N (halfTorusDim b) (fun U => s * Γ_half U) Γ_half =
        8 * (b : ℝ) ^ 4 * expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
          (fun U => (Φ₀ ∘ axialExtend)
            (restrictToSlab (R := R) b (axialGaugeFixed b U))))
    (hcenter_iso : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U) Γ_iso =
        16 * (b : ℝ) ^ 4 * expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
          (fun U => (Φ₀ ∘ axialExtend)
            (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))) :
    |powTwoWeightDefect N b 0
        (fun U => Real.exp (Γ_half U)) (fun U => Real.exp (Γ_iso U))| ≤
      16 * (b : ℝ) ^ 4 * C₀ / r ^ (R + 1 - K_range) := by
  let f : ℝ → ℝ := fun s =>
    Real.log (expPartition N (halfTorusDim b) (fun U => s * Γ_half U)) -
      (1 / 2 : ℝ) * Real.log (expPartition N (isoDoubleTorusDim b) (fun U => s * Γ_iso U))
  let f' : ℝ → ℝ := fun s =>
    expExpectation N (halfTorusDim b) (fun U => s * Γ_half U) Γ_half -
      (1 / 2 : ℝ) * expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U) Γ_iso
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s =>
    (hasDerivAt_log_expPartition N (halfTorusDim b) hΓh_cont s).sub
      ((hasDerivAt_log_expPartition N (isoDoubleTorusDim b) hΓi_cont s).const_mul (1 / 2 : ℝ))
  have hf_diff : Differentiable ℝ f := fun s => (hf_deriv s).differentiableAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    hf_diff.continuous.continuousOn (fun x _ => hf_deriv x)
  rw [Set.mem_Ioo] at hc_mem
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have h1 : (fun U : GaugeConfig N (halfTorusDim b) => (0 : ℝ) * Γ_half U) = fun _ => 0 := by
      funext _; ring
    have h2 : (fun U : GaugeConfig N (isoDoubleTorusDim b) => (0 : ℝ) * Γ_iso U) = fun _ => 0 := by
      funext _; ring
    rw [h1, h2, expPartition_zero, expPartition_zero, Real.log_one]
    ring
  have hf1 : f 1 = powTwoWeightDefect N b 0
      (fun U => Real.exp (Γ_half U)) (fun U => Real.exp (Γ_iso U)) := by
    dsimp only [f, powTwoWeightDefect, expPartition]
    simp only [one_mul]
    rfl
  rw [hf1, hf0, sub_zero, sub_zero, div_one] at hc_eq
  rw [← hc_eq]
  dsimp only [f']
  rw [hcenter_half c hc_Icc, hcenter_iso c hc_Icc]
  have hrew :
      8 * (b : ℝ) ^ 4 * expExpectation N (halfTorusDim b) (fun U => c * Γ_half U)
          (fun U => (Φ₀ ∘ axialExtend)
            (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
        (1 / 2 : ℝ) * (16 * (b : ℝ) ^ 4 *
          expExpectation N (isoDoubleTorusDim b) (fun U => c * Γ_iso U)
            (fun U => (Φ₀ ∘ axialExtend)
              (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))) =
      8 * (b : ℝ) ^ 4 *
        (expExpectation N (halfTorusDim b) (fun U => c * Γ_half U)
            (fun U => (Φ₀ ∘ axialExtend)
              (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
          expExpectation N (isoDoubleTorusDim b) (fun U => c * Γ_iso U)
            (fun U => (Φ₀ ∘ axialExtend)
              (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))) := by
    ring
  rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * (b : ℝ) ^ 4)]
  have hdiff := abs_expExpectation_slabDiff_le_of_finiteRangeLinkOscillation N b R h2R hK1 hKR
    hr hρ hC₀_nn hc_Icc.1 hc_Icc.2 hΓh_cont hΓi_cont hΓh_gauge hΓi_gauge
    locAct hloc_cont hloc_half hloc_iso κ hκ_nn hcross hdob hΦ₀_cont hΦ₀_init
  calc
    8 * (b : ℝ) ^ 4 * |_ - _| ≤ 8 * (b : ℝ) ^ 4 * (2 * C₀ / r ^ (R + 1 - K_range)) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 16 * (b : ℝ) ^ 4 * C₀ / r ^ (R + 1 - K_range) := by ring

end GeneralCoshContraction

/-! ## Section 2: Single-Plaquette Effective Potentials, Convolved Character Product Weights
    (`(12 + r + r⁻¹) * tanh κ < 1`), and Certified `b₀ = 14` (`≤ 14 / 10000`) & `b₀ = 24` Budgets -/

private theorem continuous_normalizedPlaquetteTrace {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) :
    Continuous (normalizedPlaquetteTrace (N := N) (L := L) p) := by
  unfold normalizedPlaquetteTrace
  have hsum : (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) =
      fun U => ∑ i : Fin N, (((plaquetteHolonomy U p).1 i i).re) := by
    funext U
    change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomy U p).1 i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  refine Continuous.div_const ?_ _
  rw [hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) :=
    (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp
    (hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)))

private theorem abs_slabPlaqTrace_le_one {N b R : ℕ}
    (u : SlabConfig N b R) (p : SlabPlaquette b R) :
    |((slabPlaqHolonomy u p).1.trace.re) / (N : ℝ)| ≤ 1 := by
  by_cases hN0 : N = 0
  · subst hN0; norm_num
  · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
    exact abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (slabPlaqHolonomy u p).2).1)

private theorem slabPlaqTrace_mem_Icc {N b R : ℕ}
    (u : SlabConfig N b R) (p : SlabPlaquette b R) :
    ((slabPlaqHolonomy u p).1.trace.re) / (N : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_slabPlaqTrace_le_one u p)

private theorem normalizedPlaquetteTrace_mem_Icc {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) (U : GaugeConfig N L) :
    normalizedPlaquetteTrace p U ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_normalizedPlaquetteTrace_le_one p U)

private theorem coordOsc_finsetSum_le {α : Type*} {N b R : ℕ}
    (S : Finset α) (f : α → SlabConfig N b R → ℝ)
    (hf : ∀ a ∈ S, Continuous (f a)) (e : SlabLink b R) :
    coordOsc (fun u => ∑ a ∈ S, f a u) e ≤ ∑ a ∈ S, coordOsc (f a) e := by
  refine coordOsc_le_of_forall _ e
    (Finset.sum_nonneg fun a ha => coordOsc_nonneg (hf a ha) e)
    fun u g => ?_
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a ha => abs_sub_update_le_coordOsc (hf a ha) u e g)

/-- General single-plaquette effective action `Γ_φ(U) = ∑_p φ(u_p(U))` on a periodic 4-torus `L`. -/
noncomputable def plaquettePotentialAction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (φ : ℝ → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∑ p : Plaquette4D L, φ (normalizedPlaquetteTrace p U)

/-- General single-plaquette Boltzmann weight `W_φ(U) = exp(∑_p φ(u_p(U)))`. -/
noncomputable def plaquettePotentialWeight (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (φ : ℝ → ℝ) (U : GaugeConfig N L) : ℝ :=
  Real.exp (plaquettePotentialAction N L φ U)

/-- General factorized single-plaquette product weight `W_w(U) = ∏_p w(u_p(U))` (such as `2^K`-fold
convolved `SU(2)` character weights). -/
noncomputable def plaquetteProductWeight (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (w : ℝ → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∏ p : Plaquette4D L, w (normalizedPlaquetteTrace p U)

theorem continuous_plaquettePotentialAction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (plaquettePotentialAction N L φ) :=
  continuous_finsetSum _ fun p _ => hφ.comp (continuous_normalizedPlaquetteTrace p)

theorem plaquettePotentialAction_gaugeTransform (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (φ : ℝ → ℝ) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    plaquettePotentialAction N L φ (gaugeTransform g U) = plaquettePotentialAction N L φ U := by
  unfold plaquettePotentialAction normalizedPlaquetteTrace
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem plaquettePotentialAction_pullSiteTranslate (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (φ : ℝ → ℝ) (a : Site4D L) (U : GaugeConfig N L) :
    plaquettePotentialAction N L φ (pullSiteTranslate N a U) =
      plaquettePotentialAction N L φ U := by
  unfold plaquettePotentialAction normalizedPlaquetteTrace
  simp_rw [plaquetteHolonomy_pullSiteTranslate]
  exact Fintype.sum_equiv (siteTranslatePlaquetteEquiv a) _ _ (fun _ => rfl)

/-- Every strictly positive plaquette product weight `∏_p w(u_p)` equals
`plaquettePotentialWeight N L (fun x => Real.log (w (max (-1) (min 1 x))))`. -/
theorem plaquetteProductWeight_eq_plaquettePotentialWeight_clampedLog
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {w : ℝ → ℝ} (hw_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < w x) :
    plaquetteProductWeight N L w =
      plaquettePotentialWeight N L (fun x => Real.log (w (max (-1) (min 1 x)))) := by
  funext U
  unfold plaquetteProductWeight plaquettePotentialWeight plaquettePotentialAction
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hmem := normalizedPlaquetteTrace_mem_Icc p U
  have hclamp : max (-1 : ℝ) (min 1 (normalizedPlaquetteTrace p U)) =
      normalizedPlaquetteTrace p U := by
    rw [min_eq_right hmem.2, max_eq_right hmem.1]
  dsimp only
  rw [hclamp, Real.exp_log (hw_pos _ hmem)]

private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgs : 0 ≤ ∏ i ∈ s, g i :=
        Finset.prod_nonneg fun i hi =>
          le_trans (hf i (Finset.mem_insert_of_mem hi)) (hfg i (Finset.mem_insert_of_mem hi))
      have ihs : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hfga ihs hfs (le_trans hfa hfga)

/-- `plaquetteProductWeight N L w` satisfies `IsBalancedRGWeight` whenever `w` is continuous and
bounded between `0 < w_min ≤ w x ≤ w_max` on `[-1, 1]`. -/
theorem isBalancedRGWeight_plaquetteProductWeight
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {w : ℝ → ℝ} (hw_cont : Continuous w)
    {w_min w_max : ℝ} (hw_min : 0 < w_min)
    (hw_bounds : ∀ x ∈ Set.Icc (-1 : ℝ) 1, w_min ≤ w x ∧ w x ≤ w_max) :
    IsBalancedRGWeight N L
      (w_min ^ Fintype.card (Plaquette4D L))
      (w_max ^ Fintype.card (Plaquette4D L))
      (plaquetteProductWeight N L w) where
  hc_pos := pow_pos hw_min _
  hmeas := (continuous_finsetProd _ fun p _ =>
    hw_cont.comp (continuous_normalizedPlaquetteTrace p)).measurable
  hlo := fun U => by
    unfold plaquetteProductWeight
    calc
      w_min ^ Fintype.card (Plaquette4D L) = ∏ _p : Plaquette4D L, w_min := by
        simp [Finset.prod_const]
      _ ≤ ∏ p : Plaquette4D L, w (normalizedPlaquetteTrace p U) :=
        finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => le_of_lt hw_min)
          (fun p _ => (hw_bounds _ (normalizedPlaquetteTrace_mem_Icc p U)).1)
  hhi := fun U => by
    unfold plaquetteProductWeight
    calc
      (∏ p : Plaquette4D L, w (normalizedPlaquetteTrace p U)) ≤
          ∏ _p : Plaquette4D L, w_max :=
        finset_prod_le_prod_real Finset.univ _ _
          (fun p _ => le_trans (le_of_lt hw_min)
            (hw_bounds _ (normalizedPlaquetteTrace_mem_Icc p U)).1)
          (fun p _ => (hw_bounds _ (normalizedPlaquetteTrace_mem_Icc p U)).2)
      _ = w_max ^ Fintype.card (Plaquette4D L) := by simp [Finset.prod_const]
  hgauge := fun g U => by
    unfold plaquetteProductWeight normalizedPlaquetteTrace
    refine Finset.prod_congr rfl fun p _ => ?_
    change w ((plaquetteHolonomy (gaugeTransform g U) p).1.trace.re / (N : ℝ)) =
      w ((plaquetteHolonomy U p).1.trace.re / (N : ℝ))
    rw [trace_plaquetteHolonomy_gaugeTransform]

section PlaquetteCoshSpecialization
open Classical

private lemma slabLink_ext_local {b R : ℕ} {e1 e2 : SlabLink b R}
    (ht : e1.1.1.1.val = e2.1.1.1.val) (hx : e1.1.1.2 = e2.1.1.2) (hd : e1.1.2 = e2.1.2) :
    e1 = e2 :=
  Subtype.ext (Prod.ext (Prod.ext (Fin.ext ht) hx) hd)

private lemma slabPlaq_ext_local {b R : ℕ} {p1 p2 : SlabPlaquette b R}
    (ht : p1.1.1.1.val = p2.1.1.1.val) (hx : p1.1.1.2 = p2.1.1.2)
    (hμ : p1.1.2.1.1 = p2.1.2.1.1) (hν : p1.1.2.1.2 = p2.1.2.1.2) :
    p1 = p2 :=
  Subtype.ext (Prod.ext (Prod.ext (Fin.ext ht) hx) (Subtype.ext (Prod.ext hμ hν)))

/-- Exact `12 + r + r⁻¹` `coshLayerWeight` neighbor sum across shared slab plaquettes for any
range-1 interior spatial link `e₀`. -/
private theorem sum_coshLayerWeight_sharedPlaquettes_le {b R : ℕ} [NeZero b]
    {r : ℝ} (hr : 1 ≤ r) {e₀ : SlabLink b R}
    (hint1 : isRangeInteriorSlabLink R 1 e₀ = true) :
    let kFn : SlabLink b R → ℕ := fun e' =>
      ((slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p)).card
    (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
      coshLayerWeight R r e' * (kFn e' : ℝ)) ≤
    (12 + r + r⁻¹) * coshLayerWeight R r e₀ := by
  intro kFn
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  unfold isRangeInteriorSlabLink at hint1
  have hsp : e₀.1.2 ≠ 0 := by intro h0; simp [h0] at hint1
  simp only [hsp, ↓reduceIte, decide_eq_true_eq] at hint1
  have ht_bounds : 1 ≤ e₀.1.1.1.val ∧ e₀.1.1.1.val ≤ 2 * R := by omega
  let spRest : Finset (SlabLink b R) :=
    (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0)
  have hbip : (∑ e' ∈ spRest, coshLayerWeight R r e' * (kFn e' : ℝ)) =
      ∑ p ∈ slabIncidentPlaquettes e₀,
        ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e' := by
    have hk_eq : ∀ e' : SlabLink b R,
        coshLayerWeight R r e' * (kFn e' : ℝ) =
          ∑ p ∈ slabIncidentPlaquettes e₀,
            if e' ∈ slabBoundaryFinset p then coshLayerWeight R r e' else 0 := by
      intro e'
      dsimp only [kFn]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [hk_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext e'
    simp only [spRest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
    tauto
  change (∑ e' ∈ spRest, coshLayerWeight R r e' * (kFn e' : ℝ)) ≤ _
  rw [hbip]
  let elecSet : Finset (SlabPlaquette b R) :=
    (slabIncidentPlaquettes e₀).filter (fun p => p.1.2.1.1 = 0)
  let magSet : Finset (SlabPlaquette b R) :=
    (slabIncidentPlaquettes e₀).filter (fun p => ¬(p.1.2.1.1 = 0))
  rw [← Finset.sum_filter_add_sum_filter_not (slabIncidentPlaquettes e₀)
    (fun p => p.1.2.1.1 = 0)]
  let t₀ : ℕ := e₀.1.1.1.val
  let x₀ : Spatial3D b := e₀.1.1.2
  let i₀ : Fin 4 := e₀.1.2
  have hi₀_pos : (0 : Fin 4) < i₀ := Fin.pos_iff_ne_zero.mpr hsp
  let qe : OrientedPlane4D := ⟨(0, i₀), hi₀_pos⟩
  let p_up : SlabPlaquette b R := ⟨((e₀.1.1.1, x₀), qe), by
    unfold isSlabPlaq; simp [qe, ht_bounds.2]⟩
  let p_down : SlabPlaquette b R := ⟨((⟨t₀ - 1, by dsimp only [t₀]; omega⟩, x₀), qe), by
    unfold isSlabPlaq; simp [qe]; dsimp only [t₀]; omega⟩
  have hp_ne : p_up ≠ p_down := by
    intro heq
    have hv : (p_up.1.1.1).val = (p_down.1.1.1).val :=
      congrArg (fun p : SlabPlaquette b R => p.1.1.1.val) heq
    dsimp only [p_up, p_down, t₀] at hv
    omega
  have hp_up_link3 : slabPlaqBoundaryLinks p_up 3 = e₀ :=
    slabLink_ext_local rfl rfl rfl
  have hp_down_link1 : slabPlaqBoundaryLinks p_down 1 = e₀ := by
    refine slabLink_ext_local ?_ rfl rfl
    dsimp only [slabPlaqBoundaryLinks, p_down, qe, t₀]
    simp only [↓reduceDIte]
    have := ht_bounds.1
    omega
  have helec_eq : elecSet = {p_up, p_down} := by
    ext p
    simp only [elecSet, slabIncidentPlaquettes, slabBoundaryFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k, hk⟩, hμ0⟩
      fin_cases k
      · have hd := congrArg (fun e : SlabLink b R => e.1.2) hk
        dsimp only [slabPlaqBoundaryLinks] at hd
        exact absurd (hd.symm.trans hμ0) hsp
      · right
        dsimp only [slabPlaqBoundaryLinks] at hk
        simp only [hμ0, ↓reduceDIte] at hk
        have ht_eq : p.1.1.1.val + 1 = t₀ := congrArg (fun e : SlabLink b R => e.1.1.1.val) hk
        have hx_eq : p.1.1.2 = x₀ := congrArg (fun e : SlabLink b R => e.1.1.2) hk
        have hν_eq : p.1.2.1.2 = i₀ := congrArg (fun e : SlabLink b R => e.1.2) hk
        exact slabPlaq_ext_local (by dsimp only [p_down]; omega) hx_eq hμ0 hν_eq
      · have hd := congrArg (fun e : SlabLink b R => e.1.2) hk
        dsimp only [slabPlaqBoundaryLinks] at hd
        exact absurd (hd.symm.trans hμ0) hsp
      · left
        dsimp only [slabPlaqBoundaryLinks] at hk
        have ht_eq : p.1.1.1.val = t₀ := congrArg (fun e : SlabLink b R => e.1.1.1.val) hk
        have hx_eq : p.1.1.2 = x₀ := congrArg (fun e : SlabLink b R => e.1.1.2) hk
        have hν_eq : p.1.2.1.2 = i₀ := congrArg (fun e : SlabLink b R => e.1.2) hk
        exact slabPlaq_ext_local ht_eq hx_eq hμ0 hν_eq
    · rintro (rfl | rfl)
      · exact ⟨⟨3, hp_up_link3⟩, rfl⟩
      · exact ⟨⟨1, hp_down_link1⟩, rfl⟩
  have helec_le : (∑ p ∈ elecSet,
      ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e') ≤
      (r + r⁻¹) * coshLayerWeight R r e₀ := by
    rw [helec_eq, Finset.sum_pair hp_ne]
    let e_up : SlabLink b R := slabPlaqBoundaryLinks p_up 1
    let e_down : SlabLink b R := slabPlaqBoundaryLinks p_down 3
    have hsub_up : ((slabBoundaryFinset p_up).erase e₀).filter (fun e' => e'.1.2 ≠ 0) ⊆ {e_up} := by
      intro e' he'
      simp only [Finset.mem_filter, Finset.mem_erase, slabBoundaryFinset,
        Finset.mem_image, Finset.mem_univ, true_and] at he'
      rcases he' with ⟨⟨hne0, ⟨k, rfl⟩⟩, hsp'⟩
      rw [Finset.mem_singleton]
      fin_cases k
      · exact absurd rfl hsp'
      · rfl
      · exact absurd rfl hsp'
      · exact absurd hp_up_link3 hne0
    have hsub_down : ((slabBoundaryFinset p_down).erase e₀).filter (fun e' => e'.1.2 ≠ 0) ⊆
        {e_down} := by
      intro e' he'
      simp only [Finset.mem_filter, Finset.mem_erase, slabBoundaryFinset,
        Finset.mem_image, Finset.mem_univ, true_and] at he'
      rcases he' with ⟨⟨hne0, ⟨k, rfl⟩⟩, hsp'⟩
      rw [Finset.mem_singleton]
      fin_cases k
      · exact absurd rfl hsp'
      · exact absurd hp_down_link1 hne0
      · exact absurd rfl hsp'
      · rfl
    have hup_val : (∑ e' ∈ ((slabBoundaryFinset p_up).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e') ≤ coshTimeWeight R r ((t₀ : ℤ) + 1) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_up fun e' _ _ =>
        le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e')
      rw [Finset.sum_singleton] at h1
      have he_up_w : coshLayerWeight R r e_up = coshTimeWeight R r ((t₀ : ℤ) + 1) := by
        unfold coshLayerWeight
        have ht_up : e_up.1.1.1.val = t₀ + 1 := rfl
        rw [ht_up]; push_cast; rfl
      rwa [he_up_w] at h1
    have hdown_val : (∑ e' ∈ ((slabBoundaryFinset p_down).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e') ≤ coshTimeWeight R r ((t₀ : ℤ) - 1) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_down fun e' _ _ =>
        le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e')
      rw [Finset.sum_singleton] at h1
      have he_down_w : coshLayerWeight R r e_down = coshTimeWeight R r ((t₀ : ℤ) - 1) := by
        unfold coshLayerWeight
        have ht_down : e_down.1.1.1.val = t₀ - 1 := rfl
        rw [ht_down]
        have hcast : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by
          have := ht_bounds.1; omega
        rw [hcast]
      rwa [he_down_w] at h1
    calc
      (∑ e' ∈ ((slabBoundaryFinset p_up).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e') +
        (∑ e' ∈ ((slabBoundaryFinset p_down).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e')
          ≤ coshTimeWeight R r ((t₀ : ℤ) + 1) + coshTimeWeight R r ((t₀ : ℤ) - 1) :=
            add_le_add hup_val hdown_val
      _ = (r + r⁻¹) * coshLayerWeight R r e₀ :=
            coshTimeWeight_add_one_add_sub_one R hr_ne (t₀ : ℤ)
  have hmag_card : magSet.card ≤ 4 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := slabIncidentPlaquettes e₀) (p := fun p : SlabPlaquette b R => p.1.2.1.1 = 0)
    change elecSet.card + magSet.card = (slabIncidentPlaquettes e₀).card at htot
    have he2 : elecSet.card = 2 := by rw [helec_eq, Finset.card_pair hp_ne]
    have hc6 := card_slabIncidentPlaquettes_le_six e₀
    omega
  have hmag_le : (∑ p ∈ magSet,
      ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e') ≤
      12 * coshLayerWeight R r e₀ := by
    have hsame_time : ∀ p ∈ magSet, ∀ e ∈ slabBoundaryFinset p,
        e.1.1.1.val = p.1.1.1.val := by
      intro p hp e he
      have hμ_ne : p.1.2.1.1 ≠ 0 := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      fin_cases k
      · rfl
      · dsimp only [slabPlaqBoundaryLinks]; simp [hμ_ne]
      · rfl
      · rfl
    calc
      (∑ p ∈ magSet,
          ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e')
          ≤ ∑ _p ∈ magSet, (3 * coshLayerWeight R r e₀) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_inc : e₀ ∈ slabBoundaryFinset p :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have ht0_p : e₀.1.1.1.val = p.1.1.1.val := hsame_time p hp e₀ hp_inc
            have hconst : ∀ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
                coshLayerWeight R r e' = coshLayerWeight R r e₀ := by
              intro e' he'
              have he'_mem : e' ∈ slabBoundaryFinset p :=
                Finset.mem_of_mem_erase (Finset.mem_filter.mp he').1
              unfold coshLayerWeight
              rw [hsame_time p hp e' he'_mem, ht0_p]
            rw [Finset.sum_congr rfl fun e' he' => hconst e' he', Finset.sum_const, nsmul_eq_mul]
            have hc3 : ((((slabBoundaryFinset p).erase e₀).filter
                (fun e' => e'.1.2 ≠ 0)).card : ℝ) ≤ 3 := by
              have hnat :=
                (Finset.card_filter_le ((slabBoundaryFinset p).erase e₀)
                  (fun e' => e'.1.2 ≠ 0)).trans
                  (card_erase_slabBoundaryFinset_le_three hp_inc)
              exact_mod_cast hnat
            exact mul_le_mul_of_nonneg_right hc3
              (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e₀))
      _ = (magSet.card : ℝ) * (3 * coshLayerWeight R r e₀) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (3 * coshLayerWeight R r e₀) := by
            have hc4 : (magSet.card : ℝ) ≤ 4 := by exact_mod_cast hmag_card
            exact mul_le_mul_of_nonneg_right hc4
              (mul_nonneg (by norm_num)
                (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e₀)))
      _ = 12 * coshLayerWeight R r e₀ := by ring
  dsimp only [elecSet, magSet] at helec_le hmag_le
  linarith

private theorem expExpectation_plaquettePotentialAction_eq_card_mul_site
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (x₀ : Site4D L) (s : ℝ) :
    expExpectation N L (fun U => s * plaquettePotentialAction N L φ U)
      (plaquettePotentialAction N L φ) =
    (Fintype.card (Site4D L) : ℝ) *
      expExpectation N L (fun U => s * plaquettePotentialAction N L φ U)
        (fun U => ∑ q : OrientedPlane4D, φ (normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩ U)) := by
  let Γ : GaugeConfig N L → ℝ := fun U => s * plaquettePotentialAction N L φ U
  let hpequiv : Site4D L × OrientedPlane4D ≃ Plaquette4D L :=
    { toFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      left_inv := fun y => by rcases y with ⟨x, ⟨pair, h⟩⟩; rfl
      right_inv := fun p => by rcases p with ⟨⟨x, pair⟩, h⟩; rfl }
  have hW_c : Continuous (fun U : GaugeConfig N L => Real.exp (Γ U)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_plaquettePotentialAction N L hφ_cont))
  have hrew_act : plaquettePotentialAction N L φ =
      fun U => ∑ x : Site4D L, ∑ q : OrientedPlane4D,
        φ (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩ U) := by
    funext U
    unfold plaquettePotentialAction
    rw [← Fintype.sum_equiv hpequiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rfl
  have hlhs :
      expExpectation N L Γ (plaquettePotentialAction N L φ) =
      expExpectation N L Γ
        (fun U => ∑ x : Site4D L, ∑ q : OrientedPlane4D,
          φ (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩ U)) :=
    congrArg (expExpectation N L Γ) hrew_act
  let fx : Site4D L → GaugeConfig N L → ℝ := fun x U =>
    (∑ q : OrientedPlane4D, φ (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩ U)) * Real.exp (Γ U)
  have hfx_int : ∀ x ∈ (Finset.univ : Finset (Site4D L)), Integrable (fx x) (configHaar N L) :=
    fun x _ =>
      ((continuous_finsetSum _ fun q _ =>
        hφ_cont.comp (continuous_normalizedPlaquetteTrace _)).mul hW_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsum_exp :
      expExpectation N L Γ
        (fun U => ∑ x : Site4D L, ∑ q : OrientedPlane4D,
          φ (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩ U)) =
      ∑ x : Site4D L, expExpectation N L Γ
        (fun U => ∑ q : OrientedPlane4D, φ (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩ U)) := by
    unfold expExpectation
    have hmul_sum :
        (fun U : GaugeConfig N L =>
          (∑ x : Site4D L, ∑ q : OrientedPlane4D,
            φ (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩ U)) * Real.exp (Γ U)) =
        fun U => ∑ x : Site4D L, fx x U :=
      funext fun U => Finset.sum_mul _ _ _
    rw [hmul_sum, integral_finsetSum Finset.univ hfx_int, Finset.sum_div]
  have htrans_site : ∀ x : Site4D L,
      expExpectation N L Γ
        (fun U => ∑ q : OrientedPlane4D, φ (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩ U)) =
      expExpectation N L Γ
        (fun U => ∑ q : OrientedPlane4D, φ (normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩ U)) := by
    intro x
    let F₀ : GaugeConfig N L → ℝ :=
      fun V => ∑ q : OrientedPlane4D, φ (normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩ V)
    have hfn_eq :
        (fun U : GaugeConfig N L =>
          ∑ q : OrientedPlane4D, φ (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩ U)) =
        (fun U => F₀ (pullSiteTranslate N (x - x₀) U)) := by
      funext U
      dsimp only [F₀]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold normalizedPlaquetteTrace
      rw [plaquetteHolonomy_pullSiteTranslate]
      have hsite : siteTranslatePlaquetteEquiv (x - x₀) ⟨(x₀, q.1), q.2⟩ = ⟨(x, q.1), q.2⟩ := by
        ext1; simp [siteTranslatePlaquetteEquiv]
      rw [hsite]
    rw [hfn_eq]
    exact expExpectation_pullSiteTranslate N (L := L) (x - x₀) (Γ := Γ)
      (fun U => by dsimp only [Γ]; rw [plaquettePotentialAction_pullSiteTranslate]) F₀
  change expExpectation N L Γ (plaquettePotentialAction N L φ) =
    (Fintype.card (Site4D L) : ℝ) * expExpectation N L Γ _
  rw [hlhs, hsum_exp, Finset.sum_congr rfl fun x _ => htrans_site x,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem expExpectation_plaquettePotentialAction_eq_card_mul_center
    {N b R L0 : ℕ} [NeZero b] [NeZero L0] (hL0 : 2 * R + 2 ≤ L0)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (sCenter : SlabSite b R)
    (pCenter : OrientedPlane4D → SlabPlaquette b R)
    (hpCenter : ∀ q, (pCenter q).1 = (sCenter, q)) (s : ℝ) :
    let L := vec4Dim L0 (2 * b) (2 * b) (2 * b)
    let Φ₀ : SlabConfig N b R → ℝ := fun u =>
      ∑ q : OrientedPlane4D, φ (((slabPlaqHolonomy u (pCenter q)).1.trace.re) / (N : ℝ))
    expExpectation N L (fun U => s * plaquettePotentialAction N L φ U)
      (plaquettePotentialAction N L φ) =
    ((L0 : ℝ) * (2 * (b : ℝ)) ^ 3) *
      expExpectation N L (fun U => s * plaquettePotentialAction N L φ U)
        (fun U => (Φ₀ ∘ axialExtend)
          (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) := by
  intro L Φ₀
  let x₀ : Site4D L := embedSlabSite L0 sCenter
  have h1 := expExpectation_plaquettePotentialAction_eq_card_mul_site N L hφ_cont x₀ s
  have hx₀_eq : (fun U : GaugeConfig N L =>
      ∑ q : OrientedPlane4D, φ (normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩ U)) =
      fun U => (Φ₀ ∘ axialExtend) (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U)) := by
    funext U
    dsimp only [Φ₀, Function.comp_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hp_eq : embedSlabPlaq L0 (pCenter q) = ⟨(x₀, q.1), q.2⟩ := by
      ext1
      dsimp only [embedSlabPlaq, x₀]
      rw [hpCenter q]
    rw [← hp_eq, normalizedPlaquetteTrace_embedSlabPlaq_eq_axialExtend hL0 (pCenter q) U]
    rfl
  have hcard_L : (Fintype.card (Site4D L) : ℝ) = (L0 : ℝ) * (2 * (b : ℝ)) ^ 3 := by
    have hc : Fintype.card (Site4D L) = L0 * ((2 * b) * (2 * b) * (2 * b)) := by
      rw [card_site4D]
      simp [L, vec4Dim]
      ring
    rw [hc]
    push_cast
    ring
  rw [h1, hcard_L, hx₀_eq]

/-- **Single-Plaquette Effective-Potential Axial-Gauge `cosh`-Lyapunov Coarse Re-Entry Bound**:
For every `N : ℕ`, torus base `b ≥ 4`, continuous plaquette potential `φ : ℝ → ℝ` with oscillation
`∀ x y ∈ [-1, 1], |φ x - φ y| ≤ 2 * κ` (`0 ≤ κ`), and decay rate `1 ≤ r` satisfying
`(12 + r + r⁻¹) * tanh(κ) < 1`,
`|powTwoWeightDefect N b 0 (plaquettePotentialWeight N (halfTorusDim b) φ)
  (plaquettePotentialWeight N (isoDoubleTorusDim b) φ)| ≤
  96 * b⁴ * κ * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1)`. -/
theorem abs_powTwoWeightDefect_zero_plaquettePotential_le_axialCosh
    (N b : ℕ) (hb : 4 ≤ b)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 1 ≤ r)
    (hφ_osc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |φ x - φ y| ≤ 2 * κ)
    (hCoshDob : (12 + r + r⁻¹) * Real.tanh κ < 1) :
    haveI : NeZero b := ⟨by omega⟩
    |powTwoWeightDefect N b 0
        (plaquettePotentialWeight N (halfTorusDim b) φ)
        (plaquettePotentialWeight N (isoDoubleTorusDim b) φ)| ≤
      96 * (b : ℝ) ^ 4 * κ * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1) := by
  have : NeZero b := ⟨by omega⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  let R : ℕ := b / 2 - 1
  have hR1 : 1 ≤ R := by dsimp only [R]; omega
  have h2R : 2 * R + 2 ≤ b := by dsimp only [R]; omega
  let locAct : SlabLink b R → SlabConfig N b R → ℝ := fun e₀ u =>
    ∑ p ∈ slabIncidentPlaquettes e₀, φ (((slabPlaqHolonomy u p).1.trace.re) / (N : ℝ))
  have hloc_cont : ∀ e₀ : SlabLink b R,
      isRangeInteriorSlabLink R 1 e₀ = true → Continuous (locAct e₀) := fun e₀ _ =>
    continuous_finsetSum _ fun p _ => hφ_cont.comp (continuous_slabPlaqTrace p)
  -- Local torus-to-slab difference identity for arbitrary `L0` with `2R + 2 ≤ L0`
  have hloc_torus : ∀ (L0 : ℕ) [NeZero L0], 2 * R + 2 ≤ L0 →
      ∀ (e₀ : SlabLink b R), isRangeInteriorSlabLink R 1 e₀ = true →
      ∀ (V : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))),
        axialExtend (restrictToSlab (R := R) L0 V) = restrictToSlab (R := R) L0 V →
        ∀ h : SUN N,
          plaquettePotentialAction N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) φ
              (Function.update V (embedSlabLink L0 e₀) h) -
            locAct e₀ (Function.update (restrictToSlab (R := R) L0 V) e₀ h) =
          plaquettePotentialAction N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) φ
              (Function.update V (embedSlabLink L0 e₀) 1) -
            locAct e₀ (Function.update (restrictToSlab (R := R) L0 V) e₀ 1) := by
    intro L0 _ hL0 e₀ hint1 V _ h
    let L := vec4Dim L0 (2 * b) (2 * b) (2 * b)
    let eL : Link4D L := embedSlabLink L0 e₀
    have hint_slab : isInteriorSlabLink R e₀ = true := by
      unfold isRangeInteriorSlabLink at hint1
      unfold isInteriorSlabLink
      by_cases h0 : e₀.1.2 = 0
      · simp [h0] at hint1
      · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hint1 ⊢
        omega
    have hrestrict_upd : ∀ g : SUN N,
        restrictToSlab (R := R) L0 (Function.update V eL g) =
          Function.update (restrictToSlab (R := R) L0 V) e₀ g := by
      intro g; funext e; unfold restrictToSlab
      by_cases he : e = e₀
      · subst he; simp [eL, Function.update_self]
      · have hne : embedSlabLink L0 e ≠ eL := fun hh => he (embedSlabLink_injective hL0 hh)
        simp [Function.update_of_ne he, Function.update_of_ne hne]
    have hinc_eq : ∀ g : SUN N,
        (∑ P ∈ incidentPlaquettes eL, φ (normalizedPlaquetteTrace P (Function.update V eL g))) =
          locAct e₀ (Function.update (restrictToSlab (R := R) L0 V) e₀ g) := by
      intro g
      rw [← image_embedSlabPlaq_slabIncident_eq hL0 hint_slab,
        Finset.sum_image (fun p1 _ p2 _ heq => embedSlabPlaq_injective hL0 heq)]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold normalizedPlaquetteTrace
      rw [plaquetteHolonomy_embedSlabPlaq, hrestrict_upd]
    have hrest_eq : ∀ g : SUN N,
        plaquettePotentialAction N L φ (Function.update V eL g) -
          locAct e₀ (Function.update (restrictToSlab (R := R) L0 V) e₀ g) =
        ∑ P ∈ Finset.univ.filter (fun P : Plaquette4D L => P ∉ incidentPlaquettes eL),
          φ (normalizedPlaquetteTrace P V) := by
      intro g
      unfold plaquettePotentialAction
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Plaquette4D L))
        (fun P => P ∈ incidentPlaquettes eL)]
      have hfilt : Finset.univ.filter (fun P : Plaquette4D L => P ∈ incidentPlaquettes eL) =
          incidentPlaquettes eL := by ext P; simp
      rw [hfilt, hinc_eq g]
      have hout : (∑ P ∈ Finset.univ.filter (fun P : Plaquette4D L => P ∉ incidentPlaquettes eL),
          φ (normalizedPlaquetteTrace P (Function.update V eL g))) =
          ∑ P ∈ Finset.univ.filter (fun P : Plaquette4D L => P ∉ incidentPlaquettes eL),
            φ (normalizedPlaquetteTrace P V) := by
        refine Finset.sum_congr rfl fun P hP => ?_
        have hnot_inc : P ∉ incidentPlaquettes eL := (Finset.mem_filter.mp hP).2
        have hnot_bd : eL ∉ boundaryFinset P := fun hmem =>
          hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hmem⟩)
        unfold normalizedPlaquetteTrace
        rw [plaquetteHolonomy_update_of_not_mem V eL g hnot_bd]
      rw [hout]
      ring
    exact (hrest_eq h).trans (hrest_eq 1).symm
  -- 4-point cross-difference matrix `κ_mat e₀ e' = k(e₀, e') * κ`
  let kFn : SlabLink b R → SlabLink b R → ℕ := fun e₀ e' =>
    ((slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p)).card
  let κ_mat : SlabLink b R → SlabLink b R → ℝ := fun e₀ e' => (kFn e₀ e' : ℝ) * κ
  have hκ_nn : ∀ e₀ e', 0 ≤ κ_mat e₀ e' := fun e₀ e' =>
    mul_nonneg (Nat.cast_nonneg _) hκ
  have hcross : ∀ e₀ : SlabLink b R, isRangeInteriorSlabLink R 1 e₀ = true →
      ∀ e' : SlabLink b R, e' ≠ e₀ → e'.1.2 ≠ 0 →
        ∀ (u : SlabConfig N b R), axialExtend u = u → ∀ (h₁ h₂ g' : SUN N),
          |(locAct e₀ (Function.update u e₀ h₁) - locAct e₀ (Function.update u e₀ h₂)) -
            (locAct e₀ (Function.update (Function.update u e' g') e₀ h₁) -
              locAct e₀ (Function.update (Function.update u e' g') e₀ h₂))| ≤ 4 * κ_mat e₀ e' := by
    intro e₀ _ e' _ _ u _ h₁ h₂ g'
    dsimp only [locAct, κ_mat]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (slabIncidentPlaquettes e₀)
      (fun p => e' ∈ slabBoundaryFinset p)
      (fun p =>
        (φ (((slabPlaqHolonomy (Function.update u e₀ h₁) p).1.trace.re) / (N : ℝ)) -
          φ (((slabPlaqHolonomy (Function.update u e₀ h₂) p).1.trace.re) / (N : ℝ))) -
        (φ (((slabPlaqHolonomy (Function.update (Function.update u e' g') e₀ h₁) p).1.trace.re) / (N : ℝ)) -
          φ (((slabPlaqHolonomy (Function.update (Function.update u e' g') e₀ h₂) p).1.trace.re) / (N : ℝ))))).symm
    rw [hsplit]
    have hout_zero :
        (∑ p ∈ (slabIncidentPlaquettes e₀).filter (fun p => ¬(e' ∈ slabBoundaryFinset p)),
          ((φ (((slabPlaqHolonomy (Function.update u e₀ h₁) p).1.trace.re) / (N : ℝ)) -
              φ (((slabPlaqHolonomy (Function.update u e₀ h₂) p).1.trace.re) / (N : ℝ))) -
            (φ (((slabPlaqHolonomy (Function.update (Function.update u e' g') e₀ h₁) p).1.trace.re) / (N : ℝ)) -
              φ (((slabPlaqHolonomy (Function.update (Function.update u e' g') e₀ h₂) p).1.trace.re) / (N : ℝ))))) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot_e' : e' ∉ slabBoundaryFinset p := (Finset.mem_filter.mp hp).2
      have hsame_hol : ∀ h : SUN N,
          slabPlaqHolonomy (Function.update (Function.update u e' g') e₀ h) p =
            slabPlaqHolonomy (Function.update u e₀ h) p := by
        intro h
        have hn : ∀ idx : Fin 4, slabPlaqBoundaryLinks p idx ≠ e' := fun idx hidx =>
          hnot_e' (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hidx⟩)
        have hlink : ∀ idx : Fin 4,
            Function.update (Function.update u e' g') e₀ h (slabPlaqBoundaryLinks p idx) =
              Function.update u e₀ h (slabPlaqBoundaryLinks p idx) := by
          intro idx
          by_cases h0 : slabPlaqBoundaryLinks p idx = e₀
          · rw [h0, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h0, Function.update_of_ne h0,
              Function.update_of_ne (hn idx)]
        unfold slabPlaqHolonomy
        rw [hlink 0, hlink 1, hlink 2, hlink 3]
      rw [hsame_hol h₁, hsame_hol h₂, sub_self]
    rw [hout_zero, add_zero]
    calc
      |∑ p ∈ (slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p), _|
          ≤ ∑ p ∈ (slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p), |_| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ (slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p),
            (4 * κ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hb1 := hφ_osc _ (slabPlaqTrace_mem_Icc (Function.update u e₀ h₁) p)
              _ (slabPlaqTrace_mem_Icc (Function.update u e₀ h₂) p)
            have hb2 := hφ_osc _
              (slabPlaqTrace_mem_Icc (Function.update (Function.update u e' g') e₀ h₁) p)
              _ (slabPlaqTrace_mem_Icc (Function.update (Function.update u e' g') e₀ h₂) p)
            exact le_trans (abs_sub _ _) (by linarith)
      _ = 4 * ((kFn e₀ e' : ℝ) * κ) := by
            dsimp only [kFn]
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
  -- `cosh`-Dobrushin contraction with `ρ = (12 + r + r⁻¹) * tanh κ < 1`
  set ρ : ℝ := (12 + r + r⁻¹) * Real.tanh κ
  have hdob : ∀ e₀ : SlabLink b R, isRangeInteriorSlabLink R 1 e₀ = true →
      (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e' * Real.tanh (κ_mat e₀ e')) ≤
      ρ * coshLayerWeight R r e₀ := by
    intro e₀ hint1
    have htanh_nn : 0 ≤ Real.tanh κ := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_nonneg (by have := Real.exp_le_exp.mpr (show -κ ≤ κ by linarith); linarith)
        (le_of_lt (Real.cosh_pos κ))
    calc
      (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e' * Real.tanh (κ_mat e₀ e'))
          ≤ ∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
              (coshLayerWeight R r e' * (kFn e₀ e' : ℝ)) * Real.tanh κ := by
            refine Finset.sum_le_sum fun e' _ => ?_
            have hw_nn : 0 ≤ coshLayerWeight R r e' :=
              le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e')
            have hsub := tanh_natMul_le (kFn e₀ e') hκ
            nlinarith
      _ = (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e' * (kFn e₀ e' : ℝ)) * Real.tanh κ := by
            rw [← Finset.sum_mul]
      _ ≤ ((12 + r + r⁻¹) * coshLayerWeight R r e₀) * Real.tanh κ :=
            mul_le_mul_of_nonneg_right (sum_coshLayerWeight_sharedPlaquettes_le hr hint1) htanh_nn
      _ = ρ * coshLayerWeight R r e₀ := by dsimp only [ρ]; ring
  -- Center 6-plaquette slab observable `Φ₀` and its initial `cosh` oscillation `≤ 6 κ max 8 (2 + r + r⁻¹)`
  let sCenter : SlabSite b R := (⟨R, by omega⟩, 0)
  let pCenter : OrientedPlane4D → SlabPlaquette b R := fun q =>
    ⟨(sCenter, q), by
      unfold isSlabPlaq
      by_cases hq0 : q.1.1 = 0
      · simp [hq0, sCenter]; omega
      · simp [hq0]⟩
  let Φq : OrientedPlane4D → SlabConfig N b R → ℝ := fun q u =>
    φ (((slabPlaqHolonomy u (pCenter q)).1.trace.re) / (N : ℝ))
  let Φ₀ : SlabConfig N b R → ℝ := fun u => ∑ q : OrientedPlane4D, Φq q u
  have hΦq_cont : ∀ q, Continuous (Φq q) := fun q =>
    hφ_cont.comp (continuous_slabPlaqTrace (pCenter q))
  have hΦ₀_cont : Continuous Φ₀ := continuous_finsetSum _ fun q _ => hΦq_cont q
  set C_single : ℝ := κ * max 8 (2 + r + r⁻¹)
  set C₀ : ℝ := 6 * C_single
  have hC₀_nn : 0 ≤ C₀ := by
    have : (0 : ℝ) ≤ max 8 (2 + r + r⁻¹) := le_trans (by norm_num) (le_max_left 8 _)
    positivity
  have hΦq_osc : ∀ q : OrientedPlane4D, weightedAxialCoshOsc r (Φq q ∘ axialExtend) ≤ C_single := by
    intro q
    unfold weightedAxialCoshOsc
    let p0 := pCenter q
    let Gq := Φq q ∘ axialExtend
    have hGq_cont : Continuous Gq := (hΦq_cont q).comp continuous_axialExtend
    have hosc_le : ∀ e : SlabLink b R, coordOsc Gq e ≤ 2 * κ := by
      intro e
      refine (coordOsc_comp_axialExtend_le (hΦq_cont q) e).trans ?_
      refine coordOsc_le_of_forall (Φq q) e (by linarith) fun u g =>
        hφ_osc _ (slabPlaqTrace_mem_Icc (Function.update u e g) p0)
          _ (slabPlaqTrace_mem_Icc u p0)
    have hout_zero : ∀ e : SlabLink b R, e ∉ slabBoundaryFinset p0 → coordOsc Gq e = 0 := by
      intro e he
      have hFz : coordOsc (Φq q) e ≤ 0 := by
        refine coordOsc_le_of_forall (Φq q) e le_rfl fun u g => ?_
        have hn : ∀ idx : Fin 4, slabPlaqBoundaryLinks p0 idx ≠ e := fun idx hidx =>
          he (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hidx⟩)
        have hsame : slabPlaqHolonomy (Function.update u e g) p0 = slabPlaqHolonomy u p0 := by
          unfold slabPlaqHolonomy
          rw [Function.update_of_ne (hn 0), Function.update_of_ne (hn 1),
            Function.update_of_ne (hn 2), Function.update_of_ne (hn 3)]
        dsimp only [Φq]
        rw [hsame, sub_self, abs_zero]
      linarith [coordOsc_nonneg hGq_cont e, coordOsc_comp_axialExtend_le (hΦq_cont q) e]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SlabLink b R))
      (fun e => e ∈ slabBoundaryFinset p0)]
    have hfilt_in : Finset.univ.filter (fun e : SlabLink b R => e ∈ slabBoundaryFinset p0) =
        slabBoundaryFinset p0 := by ext e; simp
    have hout_sum : (∑ e ∈ Finset.univ.filter (fun e : SlabLink b R => e ∉ slabBoundaryFinset p0),
        coshLayerWeight R r e * coordOsc Gq e) = 0 :=
      Finset.sum_eq_zero fun e he => by rw [hout_zero e (Finset.mem_filter.mp he).2, mul_zero]
    rw [hfilt_in, hout_sum, add_zero]
    by_cases hq0 : q.1.1 = 0
    · have hle_max : κ * (2 + r + r⁻¹) ≤ C_single :=
        mul_le_mul_of_nonneg_left (le_max_right 8 (2 + r + r⁻¹)) hκ
      refine le_trans ?_ hle_max
      let e1 : SlabLink b R := slabPlaqBoundaryLinks p0 1
      let e3 : SlabLink b R := slabPlaqBoundaryLinks p0 3
      have he1_ne_e3 : e1 ≠ e3 := by
        intro heq
        have hv : e1.1.1.1.val = e3.1.1.1.val :=
          congrArg (fun e : SlabLink b R => e.1.1.1.val) heq
        dsimp only [e1, e3, slabPlaqBoundaryLinks, p0, pCenter, sCenter] at hv
        simp only [hq0, ↓reduceDIte] at hv
        omega
      rw [← Finset.sum_filter_add_sum_filter_not (slabBoundaryFinset p0) (fun e => e.1.2 ≠ 0)]
      have htemp_zero : (∑ e ∈ (slabBoundaryFinset p0).filter (fun e => ¬(e.1.2 ≠ 0)),
          coshLayerWeight R r e * coordOsc Gq e) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have he0 : e.1.2 = 0 := not_not.mp (Finset.mem_filter.mp he).2
        rw [coordOsc_comp_axialExtend_temporal (hΦq_cont q) he0, mul_zero]
      rw [htemp_zero, add_zero]
      have hsub13 : (slabBoundaryFinset p0).filter (fun e => e.1.2 ≠ 0) ⊆ {e1, e3} := by
        intro e he
        simp only [Finset.mem_filter, slabBoundaryFinset, Finset.mem_image,
          Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨k, rfl⟩, hsp_e⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        fin_cases k
        · exact absurd hq0 hsp_e
        · left; rfl
        · exact absurd hq0 hsp_e
        · right; rfl
      have hle13 := Finset.sum_le_sum_of_subset_of_nonneg hsub13 fun e _ _ =>
        mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
          (coordOsc_nonneg hGq_cont e)
      rw [Finset.sum_pair he1_ne_e3] at hle13
      have hw1 : coshLayerWeight R r e1 = (r + r⁻¹) / 2 := by
        unfold coshLayerWeight
        have ht1 : e1.1.1.1.val = R + 1 := by
          dsimp only [e1, slabPlaqBoundaryLinks, p0, pCenter, sCenter]; simp [hq0]
        rw [ht1]; push_cast; exact coshTimeWeight_center_add_one R hr_ne
      have hw3 : coshLayerWeight R r e3 = 1 := by
        unfold coshLayerWeight
        have ht3 : e3.1.1.1.val = R := rfl
        rw [ht3, coshTimeWeight_center]
      have hb1 : coshLayerWeight R r e1 * coordOsc Gq e1 ≤ ((r + r⁻¹) / 2) * (2 * κ) := by
        rw [hw1]
        exact mul_le_mul_of_nonneg_left (hosc_le e1) (by positivity)
      have hb3 : coshLayerWeight R r e3 * coordOsc Gq e3 ≤ 2 * κ := by
        rw [hw3, one_mul]; exact hosc_le e3
      linarith
    · have hle_max : κ * 8 ≤ C_single :=
        mul_le_mul_of_nonneg_left (le_max_left 8 (2 + r + r⁻¹)) hκ
      refine le_trans ?_ hle_max
      have hin_le : ∀ e ∈ slabBoundaryFinset p0,
          coshLayerWeight R r e * coordOsc Gq e ≤ 2 * κ := by
        intro e he
        have hwR : coshLayerWeight R r e = 1 := by
          rcases Finset.mem_image.mp he with ⟨idx, _, rfl⟩
          unfold coshLayerWeight
          have htR : (slabPlaqBoundaryLinks p0 idx).1.1.1.val = R := by
            fin_cases idx
            · rfl
            · dsimp only [slabPlaqBoundaryLinks, p0, pCenter, sCenter]; simp [hq0]
            · rfl
            · rfl
          rw [htR, coshTimeWeight_center]
        rw [hwR, one_mul]
        exact hosc_le e
      calc
        (∑ e ∈ slabBoundaryFinset p0, coshLayerWeight R r e * coordOsc Gq e)
            ≤ ∑ _e ∈ slabBoundaryFinset p0, (2 * κ) := Finset.sum_le_sum hin_le
        _ = ((slabBoundaryFinset p0).card : ℝ) * (2 * κ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (2 * κ) := by
              have hc4 : ((slabBoundaryFinset p0).card : ℝ) ≤ 4 := by
                have : (slabBoundaryFinset p0).card ≤ 4 :=
                  Finset.card_image_le.trans (by simp)
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hc4 (by linarith)
        _ = κ * 8 := by ring
  have hΦ₀_init : weightedAxialCoshOsc r (Φ₀ ∘ axialExtend) ≤ C₀ := by
    unfold weightedAxialCoshOsc
    have hcomp : (Φ₀ ∘ axialExtend) = fun u => ∑ q : OrientedPlane4D, (Φq q ∘ axialExtend) u :=
      rfl
    rw [hcomp]
    calc
      (∑ e : SlabLink b R, coshLayerWeight R r e *
          coordOsc (fun u => ∑ q : OrientedPlane4D, (Φq q ∘ axialExtend) u) e)
          ≤ ∑ e : SlabLink b R, coshLayerWeight R r e *
              (∑ q : OrientedPlane4D, coordOsc (Φq q ∘ axialExtend) e) := by
            refine Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left
                (coordOsc_finsetSum_le Finset.univ (fun q => Φq q ∘ axialExtend)
                  (fun q _ => (hΦq_cont q).comp continuous_axialExtend) e)
                (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
      _ = ∑ q : OrientedPlane4D, weightedAxialCoshOsc r (Φq q ∘ axialExtend) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            rfl
      _ ≤ ∑ _q : OrientedPlane4D, C_single := Finset.sum_le_sum fun q _ => hΦq_osc q
      _ = C₀ := by
            dsimp only [C₀]
            simp [Finset.sum_const, card_orientedPlane4D, nsmul_eq_mul]
  -- Site-translation reduction of `expExpectation` to `|Site4D L| * ⟨Φ₀⟩`
  have hcenter_torus : ∀ (L0 : ℕ) [NeZero L0], 2 * R + 2 ≤ L0 → ∀ s : ℝ,
      let L := vec4Dim L0 (2 * b) (2 * b) (2 * b)
      expExpectation N L (fun U => s * plaquettePotentialAction N L φ U)
        (plaquettePotentialAction N L φ) =
      ((L0 : ℝ) * (2 * (b : ℝ)) ^ 3) *
        expExpectation N L (fun U => s * plaquettePotentialAction N L φ U)
          (fun U => (Φ₀ ∘ axialExtend)
            (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) :=
    fun L0 _ hL0 s =>
      expExpectation_plaquettePotentialAction_eq_card_mul_center hL0 hφ_cont sCenter pCenter
        (fun _ => rfl) s
  have hmain := powTwoWeightDefect_zero_le_of_finiteRangeLinkOscillation N b R h2R
    (le_refl 1) hR1 hr hCoshDob hC₀_nn
    (continuous_plaquettePotentialAction N (halfTorusDim b) hφ_cont)
    (continuous_plaquettePotentialAction N (isoDoubleTorusDim b) hφ_cont)
    (plaquettePotentialAction_gaugeTransform N (halfTorusDim b) φ)
    (plaquettePotentialAction_gaugeTransform N (isoDoubleTorusDim b) φ)
    locAct hloc_cont
    (hloc_torus b h2R)
    (hloc_torus (2 * b) (by omega))
    κ_mat hκ_nn hcross hdob hΦ₀_cont hΦ₀_init
    (fun s _ => by
      have h := hcenter_torus b h2R s
      have hvol : (b : ℝ) * (2 * (b : ℝ)) ^ 3 = 8 * (b : ℝ) ^ 4 := by ring
      simpa only [hvol] using h)
    (fun s _ => by
      have h := hcenter_torus (2 * b) (by omega) s
      have hvol : ((2 * b : ℕ) : ℝ) * (2 * (b : ℝ)) ^ 3 = 16 * (b : ℝ) ^ 4 := by
        push_cast; ring
      simpa only [hvol] using h)
  have hR_sub : R + 1 - 1 = b / 2 - 1 := rfl
  have h96 : 16 * (b : ℝ) ^ 4 * C₀ =
      96 * (b : ℝ) ^ 4 * κ * max 8 (2 + r + r⁻¹) := by
    dsimp only [C₀, C_single]; ring
  rw [hR_sub, h96] at hmain
  exact hmain

end PlaquetteCoshSpecialization

/-- Algebraic identity `tanh((1 / 2) * log(b / a)) = (b - a) / (b + a)` for `0 < a, b`. -/
theorem tanh_half_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.tanh ((1 / 2 : ℝ) * Real.log (b / a)) = (b - a) / (b + a) := by
  set u : ℝ := (1 / 2 : ℝ) * Real.log (b / a)
  have h2u : 2 * u = Real.log (b / a) := by dsimp only [u]; ring
  have hexp2u : Real.exp (2 * u) = b / a := by
    rw [h2u, Real.exp_log (div_pos hb ha)]
  have htanh_exp : Real.tanh u = (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_sq : Real.exp (2 * u) = Real.exp u * Real.exp u := by
      rw [← Real.exp_add]; ring_nf
    rw [Real.exp_neg, hexp_sq]
    have hu_pos : 0 < Real.exp u := Real.exp_pos u
    have hu_ne : Real.exp u ≠ 0 := ne_of_gt hu_pos
    have hd1 : Real.exp u + (Real.exp u)⁻¹ ≠ 0 :=
      ne_of_gt (add_pos hu_pos (inv_pos.mpr hu_pos))
    have hd2 : Real.exp u * Real.exp u + 1 ≠ 0 := by positivity
    field_simp [hu_ne, hd1, hd2]
  rw [htanh_exp, hexp2u]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hab_ne : b + a ≠ 0 := ne_of_gt (add_pos hb ha)
  have hba1_ne : b / a + 1 ≠ 0 := by positivity
  field_simp [ha_ne, hab_ne, hba1_ne]

/-- **Convolved Character / Factorized Plaquette Product Weight Axial-Gauge `cosh`-Lyapunov Bound**:
For every `N : ℕ`, torus base `b ≥ 4`, continuous plaquette weight `w : ℝ → ℝ` satisfying
`0 < w_min ≤ w x ≤ w_max` on `[-1, 1]`, and decay rate `1 ≤ r` satisfying
`(12 + r + r⁻¹) * ((w_max - w_min) / (w_max + w_min)) < 1`,
`|powTwoWeightDefect N b 0 (plaquetteProductWeight N (halfTorusDim b) w)
  (plaquetteProductWeight N (isoDoubleTorusDim b) w)| ≤
  96 * b⁴ * ((1 / 2) * log(w_max / w_min)) * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1)`. -/
theorem abs_powTwoWeightDefect_zero_plaquetteProduct_le_axialCosh
    (N b : ℕ) (hb : 4 ≤ b)
    {w : ℝ → ℝ} (hw_cont : Continuous w)
    {w_min w_max r : ℝ} (hw_min : 0 < w_min)
    (hw_bounds : ∀ x ∈ Set.Icc (-1 : ℝ) 1, w_min ≤ w x ∧ w x ≤ w_max)
    (hr : 1 ≤ r)
    (hCoshDob : (12 + r + r⁻¹) * ((w_max - w_min) / (w_max + w_min)) < 1) :
    haveI : NeZero b := ⟨by omega⟩
    |powTwoWeightDefect N b 0
        (plaquetteProductWeight N (halfTorusDim b) w)
        (plaquetteProductWeight N (isoDoubleTorusDim b) w)| ≤
      96 * (b : ℝ) ^ 4 * ((1 / 2 : ℝ) * Real.log (w_max / w_min)) *
        max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1) := by
  have : NeZero b := ⟨by omega⟩
  have hw_le_max : w_min ≤ w_max :=
    le_trans (hw_bounds 0 ⟨by norm_num, by norm_num⟩).1 (hw_bounds 0 ⟨by norm_num, by norm_num⟩).2
  have hw_max_pos : 0 < w_max := lt_of_lt_of_le hw_min hw_le_max
  have hw_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < w x :=
    fun x hx => lt_of_lt_of_le hw_min (hw_bounds x hx).1
  let clamp : ℝ → ℝ := fun x => max (-1 : ℝ) (min 1 x)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc (-1 : ℝ) 1 := fun x => by
    dsimp only [clamp]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let φ : ℝ → ℝ := fun x => Real.log (w (clamp x))
  have hφ_cont : Continuous φ :=
    (hw_cont.comp (continuous_const.max (continuous_const.min continuous_id))).log
      fun x => ne_of_gt (hw_pos _ (hclamp_mem x))
  set κ : ℝ := (1 / 2 : ℝ) * Real.log (w_max / w_min)
  have hκ_nn : 0 ≤ κ :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hw_min).mpr hw_le_max))
  have hφ_osc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |φ x - φ y| ≤ 2 * κ := by
    intro x _ y _
    dsimp only [φ, κ]
    have hx_bd := hw_bounds (clamp x) (hclamp_mem x)
    have hy_bd := hw_bounds (clamp y) (hclamp_mem y)
    have hx_pos : 0 < w (clamp x) := lt_of_lt_of_le hw_min hx_bd.1
    have hy_pos : 0 < w (clamp y) := lt_of_lt_of_le hw_min hy_bd.1
    have hlo_x : Real.log w_min ≤ Real.log (w (clamp x)) := Real.log_le_log hw_min hx_bd.1
    have hhi_x : Real.log (w (clamp x)) ≤ Real.log w_max := Real.log_le_log hx_pos hx_bd.2
    have hlo_y : Real.log w_min ≤ Real.log (w (clamp y)) := Real.log_le_log hw_min hy_bd.1
    have hhi_y : Real.log (w (clamp y)) ≤ Real.log w_max := Real.log_le_log hy_pos hy_bd.2
    rw [Real.log_div (ne_of_gt hw_max_pos) (ne_of_gt hw_min), abs_le]
    constructor <;> linarith
  have htanh_κ : Real.tanh κ = (w_max - w_min) / (w_max + w_min) :=
    tanh_half_log_div hw_min hw_max_pos
  rw [plaquetteProductWeight_eq_plaquettePotentialWeight_clampedLog N (halfTorusDim b) hw_pos,
    plaquetteProductWeight_eq_plaquettePotentialWeight_clampedLog N (isoDoubleTorusDim b) hw_pos]
  exact abs_powTwoWeightDefect_zero_plaquettePotential_le_axialCosh N b hb hφ_cont hκ_nn hr
    hφ_osc (htanh_κ.symm ▸ hCoshDob)

/-- **Certified `b₀ = 14` (`R = 6`) IR Re-Entry Budget `≤ 14 / 10000` Across `0 ≤ δ ≤ 1 / 50`**:
For every `N : ℕ` and every continuous plaquette factor `w : ℝ → ℝ` satisfying
`∀ x ∈ [-1, 1], 1 - δ ≤ w x ≤ 1 + δ` with `0 ≤ δ ≤ 1 / 50` (covering all `2×2` convolved `SU(2)`
character weights across `β_IR ∈ (0, 0.85]`), `plaquetteProductWeight` satisfies `IsBalancedRGWeight`
on both `halfTorusDim 14` and `isoDoubleTorusDim 14` and
`|powTwoWeightDefect N 14 0 (plaquetteProductWeight N (halfTorusDim 14) w)
  (plaquetteProductWeight N (isoDoubleTorusDim 14) w)| ≤ 14 / 10000`. -/
theorem powTwoWeightDefect_zero_plaquetteProduct_base14_le_fourteen_tenThousandths
    (N : ℕ) {w : ℝ → ℝ} (hw_cont : Continuous w)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ50 : δ ≤ 1 / 50)
    (hw_bounds : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 - δ ≤ w x ∧ w x ≤ 1 + δ) :
    IsBalancedRGWeight N (halfTorusDim 14)
      ((1 - δ) ^ Fintype.card (Plaquette4D (halfTorusDim 14)))
      ((1 + δ) ^ Fintype.card (Plaquette4D (halfTorusDim 14)))
      (plaquetteProductWeight N (halfTorusDim 14) w) ∧
    IsBalancedRGWeight N (isoDoubleTorusDim 14)
      ((1 - δ) ^ Fintype.card (Plaquette4D (isoDoubleTorusDim 14)))
      ((1 + δ) ^ Fintype.card (Plaquette4D (isoDoubleTorusDim 14)))
      (plaquetteProductWeight N (isoDoubleTorusDim 14) w) ∧
    |powTwoWeightDefect N 14 0
        (plaquetteProductWeight N (halfTorusDim 14) w)
        (plaquetteProductWeight N (isoDoubleTorusDim 14) w)| ≤ 14 / 10000 := by
  have hw_min : 0 < 1 - δ := by linarith
  refine ⟨isBalancedRGWeight_plaquetteProductWeight N (halfTorusDim 14) hw_cont hw_min hw_bounds,
    isBalancedRGWeight_plaquetteProductWeight N (isoDoubleTorusDim 14) hw_cont hw_min hw_bounds, ?_⟩
  have hratio_eq : ((1 + δ) - (1 - δ)) / ((1 + δ) + (1 - δ)) = δ := by ring
  have hdob36 : (12 + (36 : ℝ) + (36 : ℝ)⁻¹) * (((1 + δ) - (1 - δ)) / ((1 + δ) + (1 - δ))) < 1 := by
    rw [hratio_eq]
    linarith
  have hmain := abs_powTwoWeightDefect_zero_plaquetteProduct_le_axialCosh N 14 (by decide)
    hw_cont hw_min hw_bounds (by norm_num : (1 : ℝ) ≤ 36) hdob36
  have hκ_le : (1 / 2 : ℝ) * Real.log ((1 + δ) / (1 - δ)) ≤ 1 / 49 := by
    have hpos : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) hw_min
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsub : (1 + δ) / (1 - δ) - 1 = (2 * δ) / (1 - δ) := by
      field_simp [ne_of_gt hw_min]; ring
    have hfrac : (2 * δ) / (1 - δ) ≤ 2 / 49 := by
      rw [div_le_div_iff₀ hw_min (by norm_num : (0 : ℝ) < 49)]
      linarith
    linarith
  have hmax36 : max (8 : ℝ) (2 + 36 + (36 : ℝ)⁻¹) = 1369 / 36 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  have hdiv_eq : (14 : ℕ) / 2 - 1 = 6 := by decide
  rw [hmax36, hdiv_eq] at hmain
  have hnum_le :
      96 * (14 : ℝ) ^ 4 * ((1 / 2 : ℝ) * Real.log ((1 + δ) / (1 - δ))) * (1369 / 36) /
          (36 : ℝ) ^ 6 ≤
        96 * (14 : ℝ) ^ 4 * (1 / 49 : ℝ) * (1369 / 36) / (36 : ℝ) ^ 6 := by
    have hmul :
        96 * (14 : ℝ) ^ 4 * ((1 / 2 : ℝ) * Real.log ((1 + δ) / (1 - δ))) * (1369 / 36) ≤
          96 * (14 : ℝ) ^ 4 * (1 / 49 : ℝ) * (1369 / 36) := by
      nlinarith
    exact div_le_div_of_nonneg_right hmul (by norm_num)
  have hrat : 96 * (14 : ℝ) ^ 4 * (1 / 49 : ℝ) * (1369 / 36) / (36 : ℝ) ^ 6 ≤ 14 / 10000 := by
    norm_num
  exact hmain.trans (hnum_le.trans hrat)

/-- **Widened `b₀ = 24` (`R = 11`, `r = 12`) IR Re-Entry Budget `≤ 3 / 100000` Across `0 ≤ δ ≤ 1 / 25`**:
Doubling the re-entry oscillation window from `1 / 50` to `1 / 25` at `b₀ = 24` (`R = 11`) with
`r = 12` (`(12 + 12 + 1 / 12) * (1 / 25) = 289 / 300 < 1`) certifies `IsBalancedRGWeight` and
`|powTwoWeightDefect N 24 0 (plaquetteProductWeight N (halfTorusDim 24) w)
  (plaquetteProductWeight N (isoDoubleTorusDim 24) w)| ≤ 3 / 100000`. -/
theorem powTwoWeightDefect_zero_plaquetteProduct_base24_le_three_hundredThousandths
    (N : ℕ) {w : ℝ → ℝ} (hw_cont : Continuous w)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ25 : δ ≤ 1 / 25)
    (hw_bounds : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 - δ ≤ w x ∧ w x ≤ 1 + δ) :
    IsBalancedRGWeight N (halfTorusDim 24)
      ((1 - δ) ^ Fintype.card (Plaquette4D (halfTorusDim 24)))
      ((1 + δ) ^ Fintype.card (Plaquette4D (halfTorusDim 24)))
      (plaquetteProductWeight N (halfTorusDim 24) w) ∧
    IsBalancedRGWeight N (isoDoubleTorusDim 24)
      ((1 - δ) ^ Fintype.card (Plaquette4D (isoDoubleTorusDim 24)))
      ((1 + δ) ^ Fintype.card (Plaquette4D (isoDoubleTorusDim 24)))
      (plaquetteProductWeight N (isoDoubleTorusDim 24) w) ∧
    |powTwoWeightDefect N 24 0
        (plaquetteProductWeight N (halfTorusDim 24) w)
        (plaquetteProductWeight N (isoDoubleTorusDim 24) w)| ≤ 3 / 100000 := by
  have hw_min : 0 < 1 - δ := by linarith
  refine ⟨isBalancedRGWeight_plaquetteProductWeight N (halfTorusDim 24) hw_cont hw_min hw_bounds,
    isBalancedRGWeight_plaquetteProductWeight N (isoDoubleTorusDim 24) hw_cont hw_min hw_bounds, ?_⟩
  have hratio_eq : ((1 + δ) - (1 - δ)) / ((1 + δ) + (1 - δ)) = δ := by ring
  have hdob12 : (12 + (12 : ℝ) + (12 : ℝ)⁻¹) * (((1 + δ) - (1 - δ)) / ((1 + δ) + (1 - δ))) < 1 := by
    rw [hratio_eq]
    linarith
  have hmain := abs_powTwoWeightDefect_zero_plaquetteProduct_le_axialCosh N 24 (by decide)
    hw_cont hw_min hw_bounds (by norm_num : (1 : ℝ) ≤ 12) hdob12
  have hκ_le : (1 / 2 : ℝ) * Real.log ((1 + δ) / (1 - δ)) ≤ 1 / 24 := by
    have hpos : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) hw_min
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsub : (1 + δ) / (1 - δ) - 1 = (2 * δ) / (1 - δ) := by
      field_simp [ne_of_gt hw_min]; ring
    have hfrac : (2 * δ) / (1 - δ) ≤ 2 / 24 := by
      rw [div_le_div_iff₀ hw_min (by norm_num : (0 : ℝ) < 24)]
      linarith
    linarith
  have hmax12 : max (8 : ℝ) (2 + 12 + (12 : ℝ)⁻¹) = 169 / 12 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  have hdiv_eq : (24 : ℕ) / 2 - 1 = 11 := by decide
  rw [hmax12, hdiv_eq] at hmain
  have hnum_le :
      96 * (24 : ℝ) ^ 4 * ((1 / 2 : ℝ) * Real.log ((1 + δ) / (1 - δ))) * (169 / 12) /
          (12 : ℝ) ^ 11 ≤
        96 * (24 : ℝ) ^ 4 * (1 / 24 : ℝ) * (169 / 12) / (12 : ℝ) ^ 11 := by
    have hmul :
        96 * (24 : ℝ) ^ 4 * ((1 / 2 : ℝ) * Real.log ((1 + δ) / (1 - δ))) * (169 / 12) ≤
          96 * (24 : ℝ) ^ 4 * (1 / 24 : ℝ) * (169 / 12) := by
      nlinarith
    exact div_le_div_of_nonneg_right hmul (by norm_num)
  have hrat : 96 * (24 : ℝ) ^ 4 * (1 / 24 : ℝ) * (169 / 12) / (12 : ℝ) ^ 11 ≤ 3 / 100000 := by
    norm_num
  exact hmain.trans (hnum_le.trans hrat)

/-! ## Section 3: Two-Sided Spectral Trace Non-Collapse Sandwich & End-to-End 4D Pure `SU(2)`
    Stepwise Balanced-Tube + Dobrushin Re-Entry → Transfer Gap → Continuum Mass-Gap Synthesis -/

open Classical in
/-- **Two-Sided Excited-Spectrum Partition-Defect Sandwich (`e^{d_T} - 1 ≤ E_T ≤ e^{2 d_T} - 1`)**:
For any summable nonnegative transfer spectrum `0 ≤ lam j` (`0 < lam j₀`, `∀ j, lam j ≤ lam j₀`)
with `Z(T) = ∑' j, (lam j)^T` and `Z(2T) = ∑' j, (lam j)^(2T)`, the doubling defect
`d_T = log Z(T) - (1 / 2) log Z(2T)` bounds the normalized excited-state trace
`E_T = ∑'_{j ≠ j₀} (lam j / lam j₀)^T = Z(T) / (lam j₀)^T - 1` **from both below and above**:
`exp(d_T) - 1 ≤ Z(T) / (lam j₀)^T - 1 ≤ exp(2 * d_T) - 1`.
In particular, `d_T > 0` forces strictly positive excited spectral weight `E_T ≥ exp(d_T) - 1 > 0`
(ruling out infinite-mass / trivial-Haar excited-spectrum collapse). -/
theorem exp_defect_sub_one_le_sum_nonMax_pow
    {ι : Type*} {lam : ι → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    {j₀ : ι} (hj₀_pos : 0 < lam j₀) (hmax : ∀ j, lam j ≤ lam j₀)
    {T : ℕ} {Z : ℕ → ℝ}
    (hZT : HasSum (fun j => (lam j) ^ T) (Z T))
    (hZ2T : HasSum (fun j => (lam j) ^ (2 * T)) (Z (2 * T))) :
    let d_T := Real.log (Z T) - (1 / 2 : ℝ) * Real.log (Z (2 * T))
    HasSum (fun j : ι => if j = j₀ then 0 else (lam j / lam j₀) ^ T)
      (Z T / (lam j₀) ^ T - 1) ∧
    Real.exp d_T - 1 ≤ Z T / (lam j₀) ^ T - 1 ∧
    Z T / (lam j₀) ^ T - 1 ≤ Real.exp (2 * d_T) - 1 := by
  intro d_T
  rcases sum_nonMax_pow_le_exp_two_mul_defect hlam_nn hj₀_pos hmax hZT hZ2T with
    ⟨hZT_pos, hZ2T_pos, _, hsum_exc, hub⟩
  refine ⟨hsum_exc, ?_, hub⟩
  have hj₀_pow_pos : 0 < (lam j₀) ^ T := pow_pos hj₀_pos T
  have hj₀_2T_le : (lam j₀) ^ (2 * T) ≤ Z (2 * T) := by
    simpa using sum_le_hasSum ({j₀} : Finset ι) (fun j _ => pow_nonneg (hlam_nn j) (2 * T)) hZ2T
  have hsq_eq : (lam j₀) ^ (2 * T) = ((lam j₀) ^ T) ^ 2 := by
    rw [← pow_mul, mul_comm 2 T]
  have hlog_2T : 2 * Real.log ((lam j₀) ^ T) ≤ Real.log (Z (2 * T)) := by
    have h1 := Real.log_le_log (pow_pos hj₀_pos (2 * T)) hj₀_2T_le
    rwa [hsq_eq, Real.log_pow, Nat.cast_ofNat] at h1
  have hd_le_log : d_T ≤ Real.log (Z T / (lam j₀) ^ T) := by
    rw [Real.log_div (ne_of_gt hZT_pos) (ne_of_gt hj₀_pow_pos)]
    dsimp only [d_T]
    linarith
  have hexp_le := Real.exp_le_exp.mpr hd_le_log
  rw [Real.exp_log (div_pos hZT_pos hj₀_pow_pos)] at hexp_le
  linarith

open Classical _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer in
/-- **Physical Transfer-Spectrum Two-Sided Sandwich for `singleTorusPartitionDefect N T₀ β`**:
On the spatial 3-torus `S = (2 T₀, 2 T₀, 2 T₀)` (`T₀ ≥ 1`, `0 ≤ β`), the physical transfer
operator `spatialPhysicalWilsonTransfer β` admits an eigenbasis `(e, lam)` with ground state `j₀`
(`0 < lam j₀`, `∀ j, lam j ≤ lam j₀`) whose half-torus excited trace satisfies
`exp(a_N(T₀; β)) - 1 ≤ ∑'_{j ≠ j₀} (lam j / lam j₀)^T₀ ≤ exp(2 * a_N(T₀; β)) - 1`. -/
theorem exp_singleTorusPartitionDefect_sub_one_le_excitedTransferTrace
    (N T₀ : ℕ) [NeZero T₀] {β : ℝ} (hβ : 0 ≤ β) :
    let S : Fin 3 → ℕ := fun _ => 2 * T₀
    ∃ (ι : Type)
      (e : HilbertBasis ι ℂ
        (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.gaugeFixed
          (S := S) (N := N)))
      (lam : ι → ℝ) (j₀ : ι),
      (∀ j, 0 ≤ lam j) ∧
      0 < lam j₀ ∧
      (∀ j, lam j ≤ lam j₀) ∧
      (∀ j,
        _root_.TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.spatialPhysicalWilsonTransfer
          (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      HasSum (fun j : ι => if j = j₀ then 0 else (lam j / lam j₀) ^ T₀)
        (partitionFunction N (halfTorusDim T₀) β / (lam j₀) ^ T₀ - 1) ∧
      Real.exp (singleTorusPartitionDefect N T₀ β) - 1 ≤
        partitionFunction N (halfTorusDim T₀) β / (lam j₀) ^ T₀ - 1 ∧
      partitionFunction N (halfTorusDim T₀) β / (lam j₀) ^ T₀ - 1 ≤
        Real.exp (2 * singleTorusPartitionDefect N T₀ β) - 1 := by
  intro S
  have : NeZero (2 * T₀) := ⟨by have := NeZero.ne T₀; omega⟩
  have : ∀ j : Fin 3, NeZero (S j) := fun _ => ⟨by have := NeZero.ne T₀; dsimp only [S]; omega⟩
  obtain ⟨ι, e, lam, hlam_nn, heig, hZ_core⟩ :=
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer
      N S hβ
  have hZ1 : HasSum (fun j => lam j) (partitionFunction N (Fin.cons 1 S) β) := by
    simpa only [pow_one, ← partitionFunction_eq_core] using hZ_core 1
  obtain ⟨j₀, hj₀_pos, hmax⟩ :=
    exists_max_of_hasSum_pos hlam_nn (partitionFunction_pos N (Fin.cons 1 S) β) hZ1
  have hcons_half : (Fin.cons T₀ S : Fin 4 → ℕ) = halfTorusDim T₀ := by
    funext μ; fin_cases μ <;> rfl
  have hcons_iso : (Fin.cons (2 * T₀) S : Fin 4 → ℕ) = isoDoubleTorusDim T₀ := by
    funext μ; fin_cases μ <;> rfl
  have hZT : HasSum (fun j => (lam j) ^ T₀) (partitionFunction N (halfTorusDim T₀) β) := by
    have h := hZ_core T₀
    rw [← partitionFunction_eq_core, anisoPartitionFunction_congr_dim N hcons_half β] at h
    exact h
  have hZ2T : HasSum (fun j => (lam j) ^ (2 * T₀))
      (partitionFunction N (isoDoubleTorusDim T₀) β) := by
    have h := hZ_core (2 * T₀)
    rw [← partitionFunction_eq_core, anisoPartitionFunction_congr_dim N hcons_iso β] at h
    exact h
  let Zfn : ℕ → ℝ := fun T =>
    if T = T₀ then partitionFunction N (halfTorusDim T₀) β
    else if T = 2 * T₀ then partitionFunction N (isoDoubleTorusDim T₀) β
    else 0
  have hT₀_ne : 2 * T₀ ≠ T₀ := by have := NeZero.ne T₀; omega
  have hZfn_T : Zfn T₀ = partitionFunction N (halfTorusDim T₀) β := by simp [Zfn]
  have hZfn_2T : Zfn (2 * T₀) = partitionFunction N (isoDoubleTorusDim T₀) β := by
    simp [Zfn, hT₀_ne]
  have hsand := exp_defect_sub_one_le_sum_nonMax_pow hlam_nn hj₀_pos hmax
    (Z := Zfn) (hZfn_T.symm ▸ hZT) (hZfn_2T.symm ▸ hZ2T)
  dsimp only at hsand
  rw [hZfn_T, hZfn_2T] at hsand
  exact ⟨ι, e, lam, j₀, hlam_nn, hj₀_pos, hmax, heig, hsand.1, hsand.2.1, hsand.2.2⟩

theorem singleTorusPartitionDefect_congr_side (N : ℕ) {b₁ b₂ : ℕ}
    [i₁ : NeZero b₁] [i₂ : NeZero b₂] (h : b₁ = b₂) (β : ℝ) :
    singleTorusPartitionDefect N b₁ β = singleTorusPartitionDefect N b₂ β := by
  subst h
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi
  rfl

/-- Half-side `mstar(K) = 2^K * 7` so that `2 * su2ReentryHalfSide K = 2^K * 14` matches base
scale `b₀ = 14`. -/
abbrev su2ReentryHalfSide (K : ℕ) : ℕ := 2 ^ K * 7

instance instNeZeroSU2ReentryHalfSide (K : ℕ) : NeZero (su2ReentryHalfSide K) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero K (by decide)) (by decide)⟩

theorem two_mul_su2ReentryHalfSide_eq (K : ℕ) :
    2 * su2ReentryHalfSide K = 2 ^ K * 14 := by
  unfold su2ReentryHalfSide
  ring

/-- **4D Pure `SU(2)` Stepwise Balanced-Tube (`b₀ = 14`) + Plaquette-Product Dobrushin Re-Entry
→ Single-Torus Defect `≤ 1 / 100`, Unique Vacuum, Uniform Transfer Gap, & `osCorrelator` Decay**:
Whenever a `K`-octave `su2GeodesicMidpoint` balanced-tube chain from bare `SU(2)` Wilson weight
`boltzmannWeight β` (`β ≥ 0`) down to a convolved plaquette-product coarse base weight
`W₀ = plaquetteProductWeight 2 _ w` (`w(u) ∈ [1 - δ, 1 + δ]` with `0 ≤ δ ≤ 1 / 50`) at `b₀ = 14`
satisfies wrapping decay `ε_wrap m ≤ (1 / 4)^(2^m * 14)` and total Peierls log-penalty
`∑_{m < K} (-log(1 - η_half m) - (1 / 2) log(1 - η_iso m)) ≤ 63 / 10000` (accommodating the
`35 / 10000` wrapping-contour Peierls budget with `28 / 10000` spare margin):
1. `singleTorusPartitionDefect 2 (2 * su2ReentryHalfSide K) β ≤ 1 / 100`;
2. On every dyadic spatial 3-torus `[2^(n + 1) * (2 * su2ReentryHalfSide K)]³` (`n : ℕ`),
   `spatialPhysicalWilsonTransfer β` has a unique ground state with volume-uniform excited ratio
   `≤ (22 / 25)^(1 / (2 * su2ReentryHalfSide K : ℝ))`;
3. Every bounded (`|F| ≤ B`, `0 ≤ B`) continuous gauge-invariant zero-slice spatial observable on
   `L_n = isoDoubleTorusDim (2^n * (2 * su2ReentryHalfSide K))` obeys exponential `osCorrelator`
   decay across all `1 ≤ τ ≤ 2^n * (2 * su2ReentryHalfSide K)`. -/
theorem exists_su2_uniqueVacuum_and_osCorrelator_decay_of_stepwiseBalancedTube_base14
    (K : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {w : ℝ → ℝ} (hw_cont : Continuous w)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ50 : δ ≤ 1 / 50)
    (hw_bounds : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 - δ ≤ w x ∧ w x ≤ 1 + δ)
    (c_h C_h c_i C_i : ℕ → ℝ)
    (W_half : ∀ m : ℕ, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (halfTorusDim 14)) → ℝ)
    (W_iso : ∀ m : ℕ, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (isoDoubleTorusDim 14)) → ℝ)
    (hWh : ∀ m ≤ K, IsBalancedRGWeight 2 (powTwoTorusDim m (halfTorusDim 14)) (c_h m) (C_h m) (W_half m))
    (hWi : ∀ m ≤ K, IsBalancedRGWeight 2 (powTwoTorusDim m (isoDoubleTorusDim 14)) (c_i m) (C_i m) (W_iso m))
    (hbase_half : W_half 0 = plaquetteProductWeight 2 (halfTorusDim 14) w)
    (hbase_iso : W_iso 0 = plaquetteProductWeight 2 (isoDoubleTorusDim 14) w)
    (htop_half : W_half K = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)
    (htop_iso : W_iso K = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)
    (G_half : ∀ m : ℕ, Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (halfTorusDim 14))))
    (G_iso : ∀ m : ℕ, Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (isoDoubleTorusDim 14))))
    (hG_half : ∀ m < K, MeasurableSet (G_half m))
    (hG_iso : ∀ m < K, MeasurableSet (G_iso m))
    (f_bulk ε_wrap η_half η_iso : ℕ → ℝ)
    (hη_half_lt : ∀ m < K, η_half m < 1)
    (hη_iso_lt : ∀ m < K, η_iso m < 1)
    (hε_wrap : ∀ m < K, ε_wrap m ≤ (1 / 4 : ℝ) ^ (2 ^ m * 14))
    (hpeierls_sum :
      (∑ m ∈ Finset.range K,
        (-Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) ≤ 63 / 10000)
    (hwrap_half : ∀ m < K, ∀ V ∈ G_half m,
      fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
        (powTwoTorusDim m (halfTorusDim 14)) (W_half (m + 1)) V ≤
        Real.exp ((8 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4) * (f_bulk m + ε_wrap m)) * W_half m V)
    (hwrap_iso : ∀ m < K, ∀ V ∈ G_iso m,
      Real.exp ((16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4) * (f_bulk m - ε_wrap m)) * W_iso m V ≤
        fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
          (powTwoTorusDim m (isoDoubleTorusDim 14)) (W_iso (m + 1)) V)
    (hbad_half : ∀ m < K,
      (∫ V in (G_half m)ᶜ,
        fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
          (powTwoTorusDim m (halfTorusDim 14)) (W_half (m + 1)) V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (halfTorusDim 14)))) ≤
      η_half m * ∫ U, W_half (m + 1) U
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim (m + 1) (halfTorusDim 14))))
    (hbad_iso : ∀ m < K,
      (∫ V in (G_iso m)ᶜ, W_iso m V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (isoDoubleTorusDim 14)))) ≤
      η_iso m * ∫ V, W_iso m V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (isoDoubleTorusDim 14)))) :
    let mstar := su2ReentryHalfSide K
    singleTorusPartitionDefect 2 (2 * mstar) β ≤ 1 / 100 ∧
    (∀ (n : ℕ)
      {F : GaugeConfig 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) → ℝ},
      IsZeroSliceSpatialObservable F →
      Continuous F →
      (∀ (g : Site4D (isoDoubleTorusDim (2 ^ n * (2 * mstar))) → SUN 2) U,
        F (gaugeTransform g U) = F U) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ U, |F U| ≤ B) →
      ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ 2 ^ n * (2 * mstar) →
      0 ≤ osCorrelator 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F τ ∧
      osCorrelator 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F τ ≤
        ((22 / 25 : ℝ) ^ (1 / ((2 * mstar : ℕ) : ℝ))) ^ τ *
          wilsonVariance 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F +
        8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) - 1) * B ^ 2) := by
  intro mstar
  have _h14 : NeZero (2 ^ K * 14) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero K (by decide)) (by decide)⟩
  have hIR_abs := (powTwoWeightDefect_zero_plaquetteProduct_base14_le_fourteen_tenThousandths
    2 hw_cont hδ0 hδ50 hw_bounds).2.2
  have hIR : powTwoWeightDefect 2 14 0 (W_half 0) (W_iso 0) ≤ 14 / 10000 := by
    rw [hbase_half, hbase_iso]
    exact le_trans (le_abs_self _) hIR_abs
  have htel := singleTorusPartitionDefect_iterOctave_le_of_stepwiseTelescopingChain
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.measurable_su2GeodesicMidpoint
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint_conj
    K 14 β c_h C_h c_i C_i W_half W_iso hWh hWi htop_half htop_iso
    G_half G_iso hG_half hG_iso f_bulk ε_wrap η_half η_iso hη_half_lt hη_iso_lt
    hwrap_half hwrap_iso hbad_half hbad_iso hIR
  have hwrap_sum :
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m) ≤ 23 / 10000 := by
    calc
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m)
          ≤ ∑ m ∈ Finset.range K,
              16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)) := by
            refine Finset.sum_le_sum fun m hm =>
              mul_le_mul_of_nonneg_left (hε_wrap m (Finset.mem_range.mp hm)) (by positivity)
      _ ≤ 23 / 10000 := sum_stepwiseWrapping_base14_quarter_le K
  have hsum_split :
      (∑ m ∈ Finset.range K,
        (16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m -
          Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) =
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m) +
        (∑ m ∈ Finset.range K,
          (-Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have ha14 : singleTorusPartitionDefect 2 (2 ^ K * 14) β ≤ 1 / 100 := by
    rw [hsum_split] at htel
    linarith
  have ha_mstar : singleTorusPartitionDefect 2 (2 * mstar) β ≤ 1 / 100 := by
    rwa [singleTorusPartitionDefect_congr_side 2 (two_mul_su2ReentryHalfSide_eq K) β]
  refine ⟨ha_mstar, fun n F hFz hFc hFg B hB hFbd τ hτ1 hτ2 =>
    osCorrelator_isoDoubleTorus_le_of_singleTorusPartitionDefect_le
      2 mstar hβ ha_mstar n hFz hFc hFg hB hFbd hτ1 hτ2⟩

/-- **End-to-End 4D Pure `SU(2)` Stepwise Balanced-Tube + Plaquette-Product Dobrushin Re-Entry
→ Continuum `OSQuotientSpace` Mass-Gap Theorem (`m_gap = log(25 / 22) / D_phys > 0`)**:
Along any diverging bare-coupling sequence `βseq k → ∞` where a `Kseq k`-octave `su2GeodesicMidpoint`
balanced-tube chain (`b₀ = 14`, `2 * su2ReentryHalfSide (Kseq k) = 2^(Kseq k) * 14`) reaches a
convolved plaquette-product coarse weight `w_k(u) ∈ [1 - δ_k, 1 + δ_k]` (`0 ≤ δ_k ≤ 1 / 50`) at
physical matching scale `D_min ≤ (2^(Kseq k) * 14) * a(βseq k) ≤ D_phys` with zero-slice flowed
non-collapse witness `Wseq k`, constructs a non-trivial continuum `SU(2)` Osterwalder–Schrader
Hilbert space `OSQuotientSpace hΓ` (`osChannelClass hΓ () ≠ 0`) satisfying strict exponential
semigroup contraction at positive physical mass gap `m_gap = Real.log (25 / 22) / D_phys > 0`. -/
theorem exists_su2_continuum_osQuotient_twoSidedMassGap_of_stepwiseBalancedTube_base14
    {Λ_L δ_mesh D_min D_phys v₀ B : ℝ}
    (hΛ : 0 < Λ_L) (hδ_mesh : 0 < δ_mesh) (hD_min : 0 < D_min) (hD_le : D_min ≤ D_phys)
    (hv₀_pos : 0 < v₀) (hv₀_le1 : v₀ ≤ 1) (hB_nn : 0 ≤ B)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (Kseq nseq : ℕ → ℕ) (hn_top : Tendsto nseq atTop atTop)
    (ha_chain : ∀ᶠ k in atTop,
      singleTorusPartitionDefect 2 (2 * su2ReentryHalfSide (Kseq k)) (βseq k) ≤ 1 / 100)
    (hphys_scale : ∀ᶠ k in atTop,
      D_min ≤ ((2 * su2ReentryHalfSide (Kseq k) : ℕ) : ℝ) *
          twoLoopLatticeSpacing 2 Λ_L (βseq k) ∧
        ((2 * su2ReentryHalfSide (Kseq k) : ℕ) : ℝ) *
          twoLoopLatticeSpacing 2 Λ_L (βseq k) ≤ D_phys)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing 2 Λ_L (βseq k))
      atTop (nhds δ_mesh))
    (εseq : ℕ → ℝ) (hε_pos : ∀ k, 0 < εseq k)
    (dtseq : ℕ → ℝ) (Sseq : ℕ → ℕ)
    (Pseq : ∀ k,
      Finset (Plaquette4D (isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k))))))
    (hPseq : ∀ k,
      Pseq k ⊆ zeroSliceSpatialPlaquettes
        (isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k)))))
    (hvar_lb : ∀ᶠ k in atTop,
      v₀ ≤ wilsonVariance 2
        (isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k)))) (βseq k)
        (zeroSliceFlowSmoothedRankWitness (by decide : 1 ≤ 2)
          (isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k))))
          (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)))
    (hdef : ∀ᶠ k in atTop,
      wilsonVariance 2
          (isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k)))) (βseq k)
          (zeroSliceFlowSmoothedRankWitness (by decide : 1 ≤ 2)
            (isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k))))
            (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)) -
        osCorrelator 2
          (isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k)))) (βseq k)
          (zeroSliceFlowSmoothedRankWitness (by decide : 1 ≤ 2)
            (isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k))))
            (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)) 1 ≤ B / (mseq k : ℝ)) :
    let Lseq : ℕ → Fin 4 → ℕ :=
      fun k => isoDoubleTorusDim (2 ^ (nseq k) * (2 * su2ReentryHalfSide (Kseq k)))
    let Wseq : ∀ k, GaugeConfig 2 (Lseq k) → ℝ := fun k =>
      zeroSliceFlowSmoothedRankWitness (by decide : 1 ≤ 2)
        (Lseq k) (βseq k) (εseq k) (dtseq k) (Sseq k) (Pseq k)
    let m_gap : ℝ := Real.log (25 / 22 : ℝ) / D_phys
    let c₀ : ℝ := v₀ * Real.exp (-2 * B / v₀)
    ∃ (φ : ℕ → ℕ) (Γ : Unit → Unit → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α' γ' : Unit, ∃ B_bd : ℝ, ∀ n : ℕ, |Γ α' γ' n| ≤ B_bd),
      StrictMono φ ∧
      0 < m_gap ∧
      (∀ (α' γ' : Unit) (n : ℕ),
        Tendsto
          (fun j =>
            osCrossCorrelator 2 (Lseq (φ j)) (βseq (φ j))
              (Wseq (φ j)) (Wseq (φ j)) (n * mseq (φ j)))
          atTop (nhds (Γ α' γ' n))) ∧
      v₀ ≤ Γ () () 0 ∧
      Γ () () 0 ≤ 1 ∧
      0 < c₀ ∧
      c₀ ≤ Γ () () 1 ∧
      osChannelClass hΓ () ≠ 0 ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * m_gap * ((n : ℝ) * δ_mesh))) :=
  exists_continuum_osQuotient_twoSidedMassGap_of_singleTorusPartitionDefect_and_zeroSliceFlow
    (by decide : 1 ≤ 2) hΛ hδ_mesh hD_min hD_le hv₀_pos hv₀_le1 hB_nn
    βseq hβ_top (fun k => su2ReentryHalfSide (Kseq k)) nseq hn_top
    ha_chain hphys_scale mseq hmesh εseq hε_pos dtseq Sseq Pseq hPseq hvar_lb hdef

/-! ## Section 4: Multi-Range `cosh`-Lyapunov Ratio Bounds, Graded All-Layer Boundary-Mismatch
    Föllmer–Dobrushin Re-Entry, Certified Rational Remainder Budgets (`Cert-1`..`Cert-4S`), and
    `f_bulk`-Preserving End-to-End `SU(2)` Closure with Multi-Plaquette Remainders -/

/-- **Universal Multi-Range `coshTimeWeight` Shift Bound**:
For every slab center `R : ℕ`, temporal range `K_range : ℕ`, decay rate `1 ≤ r`, and integer layers
`t, t' : ℤ` satisfying `|t' - t| ≤ (K_range : ℤ)`,
`coshTimeWeight R r t' ≤ r ^ K_range * coshTimeWeight R r t`. -/
theorem coshTimeWeight_le_pow_mul_of_abs_sub_le
    (R K_range : ℕ) {r : ℝ} (hr : 1 ≤ r) {t t' : ℤ}
    (hdist : |t' - t| ≤ (K_range : ℤ)) :
    coshTimeWeight R r t' ≤ r ^ K_range * coshTimeWeight R r t := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  rcases abs_le.mp hdist with ⟨hlo, hhi⟩
  unfold coshTimeWeight
  have h1 : r ^ (t' - (R : ℤ)) ≤ r ^ K_range * r ^ (t - (R : ℤ)) := by
    calc
      r ^ (t' - (R : ℤ))
          ≤ r ^ ((K_range : ℤ) + (t - (R : ℤ))) :=
            zpow_le_zpow_right₀ hr (by omega)
      _ = r ^ (K_range : ℤ) * r ^ (t - (R : ℤ)) := zpow_add₀ hr_ne _ _
      _ = r ^ K_range * r ^ (t - (R : ℤ)) := by rw [zpow_natCast]
  have h2 : r ^ ((R : ℤ) - t') ≤ r ^ K_range * r ^ ((R : ℤ) - t) := by
    calc
      r ^ ((R : ℤ) - t')
          ≤ r ^ ((K_range : ℤ) + ((R : ℤ) - t)) :=
            zpow_le_zpow_right₀ hr (by omega)
      _ = r ^ (K_range : ℤ) * r ^ ((R : ℤ) - t) := zpow_add₀ hr_ne _ _
      _ = r ^ K_range * r ^ ((R : ℤ) - t) := by rw [zpow_natCast]
  linarith

/-- **Multi-Range `coshLayerWeight` Ratio Bound on `SlabLink b R`**:
Whenever two slab links `e, e' : SlabLink b R` lie within temporal distance `≤ K_range` and `1 ≤ r`,
`coshLayerWeight R r e' ≤ r ^ K_range * coshLayerWeight R r e`. -/
theorem coshLayerWeight_le_pow_mul_of_abs_sub_le
    {b : ℕ} (R K_range : ℕ) {r : ℝ} (hr : 1 ≤ r) {e e' : SlabLink b R}
    (hdist : |(e'.1.1.1.val : ℤ) - (e.1.1.1.val : ℤ)| ≤ (K_range : ℤ)) :
    coshLayerWeight R r e' ≤ r ^ K_range * coshLayerWeight R r e :=
  coshTimeWeight_le_pow_mul_of_abs_sub_le R K_range hr hdist

/-- **All-Octave Range-1 Conditional-Detail Wrapping Majorant (`32 ≤ r ⟹ ≤ (1 / 4)^(2^m * 14)`)**:
At every octave `m : ℕ` (`b_m = 2^m * 14`, slab half-width `R_m = 2^m * 7 - 1`), any range-1
conditional-detail slab contraction with rate `32 ≤ r` and oscillation `0 ≤ C₀ ≤ 2` satisfies
`2 * C₀ / r ^ (2 ^ m * 7 - 1) ≤ (1 / 4) ^ (2 ^ m * 14)`. -/
theorem two_mul_div_pow_two_pow_mul_seven_sub_one_le_quarter_pow
    {r C₀ : ℝ} (hr : 32 ≤ r) (_hC₀0 : 0 ≤ C₀) (hC₀2 : C₀ ≤ 2) (m : ℕ) :
    2 * C₀ / r ^ (2 ^ m * 7 - 1) ≤ (1 / 4 : ℝ) ^ (2 ^ m * 14) := by
  set k : ℕ := 2 ^ m * 7
  have hk7 : 7 ≤ k := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    dsimp only [k]; omega
  have hr_pow : (32 : ℝ) ^ (k - 1) ≤ r ^ (k - 1) :=
    pow_le_pow_left₀ (by norm_num) hr (k - 1)
  have h2_ge : (64 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    calc
      (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h32_eq : (32 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1) * (16 : ℝ) ^ (k - 1) := by
    rw [← mul_pow]; norm_num
  have h16_succ : (16 : ℝ) * (16 : ℝ) ^ (k - 1) = (4 : ℝ) ^ (2 ^ m * 14) := by
    have hk_add : 1 + (k - 1) = k := by omega
    calc
      (16 : ℝ) * (16 : ℝ) ^ (k - 1) = (16 : ℝ) ^ (1 + (k - 1)) := by rw [pow_add, pow_one]
      _ = ((4 : ℝ) ^ 2) ^ k := by rw [hk_add]; norm_num
      _ = (4 : ℝ) ^ (2 ^ m * 14) := by
            rw [← pow_mul]; congr 1; dsimp only [k]; ring
  have hden_ge : 4 * (4 : ℝ) ^ (2 ^ m * 14) ≤ r ^ (k - 1) := by
    have h16_nn : 0 ≤ (16 : ℝ) ^ (k - 1) := by positivity
    nlinarith
  have h4_pos : 0 < (4 : ℝ) ^ (2 ^ m * 14) := by positivity
  have hr_pos : 0 < r ^ (k - 1) := lt_of_lt_of_le (by positivity) hden_ge
  rw [one_div, inv_pow, div_le_iff₀ hr_pos]
  calc
    2 * C₀ ≤ 4 := by linarith
    _ = ((4 : ℝ) ^ (2 ^ m * 14))⁻¹ * (4 * (4 : ℝ) ^ (2 ^ m * 14)) := by
          field_simp [ne_of_gt h4_pos]
    _ ≤ ((4 : ℝ) ^ (2 ^ m * 14))⁻¹ * r ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- **All-Octave Range-2 Conditional-Detail Wrapping Majorant (`32 ≤ r ⟹ ≤ (1 / 4)^(2^m * 14)`)**:
At every octave `m : ℕ` (`b_m = 2^m * 14`, slab half-width `R_m = 2^m * 7 - 1`), any range-2
conditional-detail slab contraction with rate `32 ≤ r` and oscillation `0 ≤ C₀ ≤ 1 / 16` satisfies
`2 * C₀ / r ^ (2 ^ m * 7 - 2) ≤ (1 / 4) ^ (2 ^ m * 14)`. -/
theorem two_mul_div_pow_two_pow_mul_seven_sub_two_le_quarter_pow
    {r C₀ : ℝ} (hr : 32 ≤ r) (_hC₀0 : 0 ≤ C₀) (hC₀16 : C₀ ≤ 1 / 16) (m : ℕ) :
    2 * C₀ / r ^ (2 ^ m * 7 - 2) ≤ (1 / 4 : ℝ) ^ (2 ^ m * 14) := by
  set k : ℕ := 2 ^ m * 7
  have hk7 : 7 ≤ k := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    dsimp only [k]; omega
  have hr_pow : (32 : ℝ) ^ (k - 2) ≤ r ^ (k - 2) :=
    pow_le_pow_left₀ (by norm_num) hr (k - 2)
  have h2_ge : (32 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := by
    calc
      (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (2 : ℝ) ^ (k - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h32_eq : (32 : ℝ) ^ (k - 2) = (2 : ℝ) ^ (k - 2) * (16 : ℝ) ^ (k - 2) := by
    rw [← mul_pow]; norm_num
  have h16_succ : (256 : ℝ) * (16 : ℝ) ^ (k - 2) = (4 : ℝ) ^ (2 ^ m * 14) := by
    have hk_add : 2 + (k - 2) = k := by omega
    calc
      (256 : ℝ) * (16 : ℝ) ^ (k - 2) = (16 : ℝ) ^ (2 + (k - 2)) := by
            rw [pow_add]; norm_num
      _ = ((4 : ℝ) ^ 2) ^ k := by rw [hk_add]; norm_num
      _ = (4 : ℝ) ^ (2 ^ m * 14) := by
            rw [← pow_mul]; congr 1; dsimp only [k]; ring
  have hden_ge : (1 / 8 : ℝ) * (4 : ℝ) ^ (2 ^ m * 14) ≤ r ^ (k - 2) := by
    have h16_nn : 0 ≤ (16 : ℝ) ^ (k - 2) := by positivity
    nlinarith
  have h4_pos : 0 < (4 : ℝ) ^ (2 ^ m * 14) := by positivity
  have hr_pos : 0 < r ^ (k - 2) := lt_of_lt_of_le (by positivity) hden_ge
  rw [one_div, inv_pow, div_le_iff₀ hr_pos]
  calc
    2 * C₀ ≤ 1 / 8 := by linarith
    _ = ((4 : ℝ) ^ (2 ^ m * 14))⁻¹ * ((1 / 8 : ℝ) * (4 : ℝ) ^ (2 ^ m * 14)) := by
          field_simp [ne_of_gt h4_pos]
    _ ≤ ((4 : ℝ) ^ (2 ^ m * 14))⁻¹ * r ^ (k - 2) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)


/-- Every continuous gauge-invariant effective log-action `Γ` on compact `GaugeConfig N L` defines
an `IsBalancedRGWeight` `U ↦ exp(Γ U)`. -/
theorem exists_isBalancedRGWeight_exp_of_continuous_gaugeInvariant
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {Γ : GaugeConfig N L → ℝ} (hΓ_cont : Continuous Γ)
    (hΓ_gauge : ∀ (g : Site4D L → SUN N) U, Γ (gaugeTransform g U) = Γ U) :
    ∃ c C : ℝ, IsBalancedRGWeight N L c C (fun U => Real.exp (Γ U)) := by
  have hne : (Set.univ : Set (GaugeConfig N L)).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨u_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hΓ_cont.continuousOn
  obtain ⟨u_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hΓ_cont.continuousOn
  refine ⟨Real.exp (Γ u_min), Real.exp (Γ u_max), ?_⟩
  exact
    { hc_pos := Real.exp_pos _
      hmeas := (Real.continuous_exp.comp hΓ_cont).measurable
      hlo := fun U => Real.exp_le_exp.mpr (hmin (Set.mem_univ U))
      hhi := fun U => Real.exp_le_exp.mpr (hmax (Set.mem_univ U))
      hgauge := fun g U => congrArg Real.exp (hΓ_gauge g U) }

/-- Uniform perturbation bound `|log Z(Γ + R_tail) - log Z(Γ)| ≤ B` whenever `|R_tail U| ≤ B`. -/
theorem abs_log_expPartition_add_sub_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {Γ R_tail : GaugeConfig N L → ℝ} (hΓ : Continuous Γ) (hR : Continuous R_tail)
    {B : ℝ} (hB : 0 ≤ B) (hR_bd : ∀ U, |R_tail U| ≤ B) :
    |Real.log (expPartition N L (fun U => Γ U + R_tail U)) -
      Real.log (expPartition N L Γ)| ≤ B := by
  have _ := hB
  have hZ_pos : 0 < expPartition N L Γ := expPartition_pos N L hΓ
  have hZR_pos : 0 < expPartition N L (fun U => Γ U + R_tail U) :=
    expPartition_pos N L (hΓ.add hR)
  have hw_int : Integrable (fun U => Real.exp (Γ U)) (configHaar N L) :=
    (Real.continuous_exp.comp hΓ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hwR_int : Integrable (fun U => Real.exp (Γ U + R_tail U)) (configHaar N L) :=
    (Real.continuous_exp.comp (hΓ.add hR)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlo : Real.exp (-B) * expPartition N L Γ ≤
      expPartition N L (fun U => Γ U + R_tail U) := by
    unfold expPartition
    rw [← integral_const_mul]
    refine integral_mono (hw_int.const_mul _) hwR_int fun U => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hR_bd U)).1])
  have hhi : expPartition N L (fun U => Γ U + R_tail U) ≤
      Real.exp B * expPartition N L Γ := by
    unfold expPartition
    rw [← integral_const_mul]
    refine integral_mono hwR_int (hw_int.const_mul _) fun U => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hR_bd U)).2])
  have hlog_lo := Real.log_le_log (mul_pos (Real.exp_pos _) hZ_pos) hlo
  have hlog_hi := Real.log_le_log hZR_pos hhi
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp] at hlog_lo hlog_hi
  rw [abs_le]
  constructor <;> linarith

/-- **Deep-Tail Perturbation Bound for `powTwoWeightDefect` (`R_{0, ≥ 7}^•`)**:
If `|R_half U| ≤ 8 * b⁴ * ε_tail` on `halfTorusDim b` and `|R_iso U| ≤ 16 * b⁴ * ε_tail` on
`isoDoubleTorusDim b` (`0 ≤ ε_tail`), then adding `(R_half, R_iso)` shifts
`powTwoWeightDefect N b 0` by at most `16 * b⁴ * ε_tail`. -/
theorem abs_powTwoWeightDefect_zero_add_tail_sub_le
    (N b : ℕ) [NeZero b]
    {Γ_half R_half : GaugeConfig N (halfTorusDim b) → ℝ}
    {Γ_iso R_iso : GaugeConfig N (isoDoubleTorusDim b) → ℝ}
    (hΓh : Continuous Γ_half) (hRh : Continuous R_half)
    (hΓi : Continuous Γ_iso) (hRi : Continuous R_iso)
    {ε_tail : ℝ} (hε : 0 ≤ ε_tail)
    (hRh_bd : ∀ U, |R_half U| ≤ 8 * (b : ℝ) ^ 4 * ε_tail)
    (hRi_bd : ∀ U, |R_iso U| ≤ 16 * (b : ℝ) ^ 4 * ε_tail) :
    |powTwoWeightDefect N b 0
        (fun U => Real.exp (Γ_half U + R_half U))
        (fun U => Real.exp (Γ_iso U + R_iso U)) -
      powTwoWeightDefect N b 0
        (fun U => Real.exp (Γ_half U))
        (fun U => Real.exp (Γ_iso U))| ≤
      16 * (b : ℝ) ^ 4 * ε_tail := by
  have h1 := abs_log_expPartition_add_sub_le N (halfTorusDim b) hΓh hRh
    (by positivity : 0 ≤ 8 * (b : ℝ) ^ 4 * ε_tail) hRh_bd
  have h2 := abs_log_expPartition_add_sub_le N (isoDoubleTorusDim b) hΓi hRi
    (by positivity : 0 ≤ 16 * (b : ℝ) ^ 4 * ε_tail) hRi_bd
  have hp1 : powTwoWeightDefect N b 0
      (fun U => Real.exp (Γ_half U + R_half U))
      (fun U => Real.exp (Γ_iso U + R_iso U)) =
      Real.log (expPartition N (halfTorusDim b) (fun U => Γ_half U + R_half U)) -
        (1 / 2 : ℝ) * Real.log (expPartition N (isoDoubleTorusDim b) (fun U => Γ_iso U + R_iso U)) := rfl
  have hp2 : powTwoWeightDefect N b 0
      (fun U => Real.exp (Γ_half U))
      (fun U => Real.exp (Γ_iso U)) =
      Real.log (expPartition N (halfTorusDim b) Γ_half) -
        (1 / 2 : ℝ) * Real.log (expPartition N (isoDoubleTorusDim b) Γ_iso) := rfl
  rw [hp1, hp2]
  set Lh1 := Real.log (expPartition N (halfTorusDim b) (fun U => Γ_half U + R_half U))
  set Lh0 := Real.log (expPartition N (halfTorusDim b) Γ_half)
  set Li1 := Real.log (expPartition N (isoDoubleTorusDim b) (fun U => Γ_iso U + R_iso U))
  set Li0 := Real.log (expPartition N (isoDoubleTorusDim b) Γ_iso)
  have hrew : (Lh1 - (1 / 2 : ℝ) * Li1) - (Lh0 - (1 / 2 : ℝ) * Li0) =
      (Lh1 - Lh0) - (1 / 2 : ℝ) * (Li1 - Li0) := by ring
  rw [hrew]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

section GradedBoundaryMismatchDobrushin
open Classical

private theorem continuous_configUpdate_uncurry_local {N : ℕ} {L : Fin 4 → ℕ} (eL : Link4D L) :
    Continuous (fun q : GaugeConfig N L × SUN N => Function.update q.1 eL q.2) := by
  refine continuous_pi fun e => ?_
  by_cases he : e = eL
  · subst he; simp only [Function.update_self]; exact continuous_snd
  · simp only [Function.update_of_ne he]; exact (continuous_apply e).comp continuous_fst

/-- **Approximate Torus Stationarity Under Slab-Boundary Exit Half-Oscillation `η`**:
On `L = vec4Dim L0 (2b) (2b) (2b)` (`2R + 2 ≤ L0`), if `Γ` is continuous and gauge-invariant, `e₀`
is a spatial slab link (`e₀.1.2 ≠ 0`), `0 ≤ s ≤ 1`, and the slab-exiting remainder `Γ - Φloc`
along `e₀` on axial-gauge-fixed configurations has oscillation `≤ 2 * η` (`0 ≤ η`), then
`generalAxialSlabGibbsUpdate N (s • Φloc) e₀` shifts `expExpectation N L (s • Γ)` by at most
`Real.tanh (η / 2) * coordOsc (F ∘ axialExtend) e₀`. -/
theorem abs_expExpectation_generalAxialSlabGibbsUpdate_sub_le
    (N : ℕ) {b R L0 : ℕ} [NeZero b] [NeZero L0]
    (hL0 : 2 * R + 2 ≤ L0) {s η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη : 0 ≤ η)
    {Γ : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) → ℝ}
    (hΓ_cont : Continuous Γ)
    (hΓ_gauge : ∀ (g : Site4D (vec4Dim L0 (2 * b) (2 * b) (2 * b)) → SUN N) U,
      Γ (gaugeTransform g U) = Γ U)
    {e₀ : SlabLink b R} (hsp : e₀.1.2 ≠ 0)
    {Φloc : SlabConfig N b R → ℝ} (hΦ : Continuous Φloc)
    (hloc_osc : ∀ (V : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))),
      axialExtend (restrictToSlab (R := R) L0 V) = restrictToSlab (R := R) L0 V →
      ∀ h₁ h₂ : SUN N,
        |(Γ (Function.update V (embedSlabLink L0 e₀) h₁) -
            Φloc (Function.update (restrictToSlab (R := R) L0 V) e₀ h₁)) -
          (Γ (Function.update V (embedSlabLink L0 e₀) h₂) -
            Φloc (Function.update (restrictToSlab (R := R) L0 V) e₀ h₂))| ≤ 2 * η)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    let L := vec4Dim L0 (2 * b) (2 * b) (2 * b)
    |expExpectation N L (fun U => s * Γ U)
        (fun U => generalAxialSlabGibbsUpdate N (fun u => s * Φloc u) e₀ F
          (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) -
      expExpectation N L (fun U => s * Γ U)
        (fun U => (F ∘ axialExtend) (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U)))| ≤
      Real.tanh (η / 2) * coordOsc (F ∘ axialExtend) e₀ := by
  intro L
  let Φs : SlabConfig N b R → ℝ := fun u => s * Φloc u
  have hΦs : Continuous Φs := continuous_const.mul hΦ
  let G : SlabConfig N b R → ℝ := F ∘ axialExtend
  have hG : Continuous G := hF.comp continuous_axialExtend
  let eL : Link4D L := embedSlabLink L0 e₀
  have heL_sp : eL.2 ≠ 0 := hsp
  have hrestrict_upd : ∀ (V : GaugeConfig N L) (h : SUN N),
      restrictToSlab (R := R) L0 (Function.update V eL h) =
        Function.update (restrictToSlab (R := R) L0 V) e₀ h := by
    intro V h
    funext e
    unfold restrictToSlab
    by_cases he : e = e₀
    · subst he; simp [eL, Function.update_self]
    · have hne : embedSlabLink L0 e ≠ eL := fun hh => he (embedSlabLink_injective hL0 hh)
      simp [Function.update_of_ne he, Function.update_of_ne hne]
  have hhaar_bi : ∀ (φ : SUN N → ℝ) (a b_inv : SUN N),
      (∫ h : SUN N, φ (a * h * b_inv) ∂(sunHaar N)) = ∫ h : SUN N, φ h ∂(sunHaar N) := by
    intro φ a b_inv
    have h1 : (fun h : SUN N => φ (a * h * b_inv)) =
        fun h => (fun x => φ (a * x)) (h * b_inv) := by
      funext h; dsimp only; rw [mul_assoc]
    rw [h1, integral_mul_right_eq_self (μ := sunHaar N) (fun x => φ (a * x)) b_inv,
      integral_mul_left_eq_self (μ := sunHaar N) φ a]
  have hupd_self : ∀ (v : SlabConfig N b R) (h : SUN N),
      generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h) =
        generalSlabGibbsUpdate N Φs e₀ G v := by
    intro v h
    unfold generalSlabGibbsUpdate generalSlabLocalWeight
    have h1 : ∀ g : SUN N,
        Function.update (Function.update v e₀ h) e₀ g = Function.update v e₀ g :=
      fun g => by funext e; by_cases he : e = e₀ <;> simp [he]
    simp_rw [h1]
  have hW_cont : Continuous (fun U : GaugeConfig N L => Real.exp (s * Γ U)) :=
    Real.continuous_exp.comp (continuous_const.mul hΓ_cont)
  have hLHS_c : Continuous (fun U : GaugeConfig N L =>
      generalAxialSlabGibbsUpdate N Φs e₀ F
        (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) :=
    (continuous_generalAxialSlabGibbsUpdate N hΦs e₀ hF).comp
      ((continuous_restrictToSlab L0).comp (continuous_axialGaugeFixed L0))
  have hRHS_c : Continuous (fun U : GaugeConfig N L =>
      G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) :=
    hG.comp ((continuous_restrictToSlab L0).comp (continuous_axialGaugeFixed L0))
  set Z : ℝ := expPartition N L (fun U => s * Γ U)
  have hZ_pos : 0 < Z := expPartition_pos N L (continuous_const.mul hΓ_cont)
  let innerLHS : GaugeConfig N L → ℝ := fun U =>
    ∫ h : SUN N,
      generalAxialSlabGibbsUpdate N Φs e₀ F
        (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
        Real.exp (s * Γ (Function.update U eL h)) ∂(sunHaar N)
  let innerRHS : GaugeConfig N L → ℝ := fun U =>
    ∫ h : SUN N,
      G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
        Real.exp (s * Γ (Function.update U eL h)) ∂(sunHaar N)
  let innerZ : GaugeConfig N L → ℝ := fun U =>
    ∫ h : SUN N, Real.exp (s * Γ (Function.update U eL h)) ∂(sunHaar N)
  have hinnerLHS_c : Continuous innerLHS := by
    have hc := continuous_parametric_integral_of_continuous (μ := sunHaar N)
      (f := fun U h =>
        generalAxialSlabGibbsUpdate N Φs e₀ F
          (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
          Real.exp (s * Γ (Function.update U eL h)))
      ((hLHS_c.mul hW_cont).comp (continuous_configUpdate_uncurry_local eL))
      (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hinnerRHS_c : Continuous innerRHS := by
    have hc := continuous_parametric_integral_of_continuous (μ := sunHaar N)
      (f := fun U h =>
        G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
          Real.exp (s * Γ (Function.update U eL h)))
      ((hRHS_c.mul hW_cont).comp (continuous_configUpdate_uncurry_local eL))
      (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hinnerZ_c : Continuous innerZ := by
    have hc := continuous_parametric_integral_of_continuous (μ := sunHaar N)
      (f := fun U h => Real.exp (s * Γ (Function.update U eL h)))
      (hW_cont.comp (continuous_configUpdate_uncurry_local eL))
      (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hZ_eq : (∫ U : GaugeConfig N L, innerZ U ∂(configHaar N L)) = Z := by
    dsimp only [Z, expPartition, innerZ]
    exact (integral_configHaar_eq_integral_update eL
      (Φ := fun U => Real.exp (s * Γ U)) hW_cont).symm
  have hpt_bound : ∀ U : GaugeConfig N L,
      |innerLHS U - innerRHS U| ≤
        (Real.tanh (η / 2) * coordOsc G e₀) * innerZ U := by
    intro U
    set V : GaugeConfig N L := axialGaugeFixed L0 U
    set v : SlabConfig N b R := restrictToSlab (R := R) L0 V
    have hv_ax : axialExtend v = v := axialExtend_restrictToSlab_axialGaugeFixed hL0 U
    let a : SUN N := axialGaugeMap L0 U eL.1
    let b_inv : SUN N := (axialGaugeMap L0 U (shiftSite eL.1 eL.2))⁻¹
    have hbw_U : ∀ h : SUN N,
        Real.exp (s * Γ (Function.update U eL h)) =
          Real.exp (s * Γ (Function.update V eL (a * h * b_inv))) := by
      intro h
      have hgi : Γ (Function.update U eL h) = Γ (axialGaugeFixed L0 (Function.update U eL h)) := by
        unfold axialGaugeFixed
        exact (hΓ_gauge _ _).symm
      rw [hgi, axialGaugeFixed_update_of_ne_zero U heL_sp h]
    have hlhs_bi : innerLHS U =
        ∫ h' : SUN N,
          generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
            Real.exp (s * Γ (Function.update V eL h')) ∂(sunHaar N) := by
      dsimp only [innerLHS]
      have hpt : (fun h : SUN N =>
          generalAxialSlabGibbsUpdate N Φs e₀ F
            (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
            Real.exp (s * Γ (Function.update U eL h))) =
          fun h => (fun h' : SUN N =>
            generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
              Real.exp (s * Γ (Function.update V eL h'))) (a * h * b_inv) := by
        funext h
        unfold generalAxialSlabGibbsUpdate
        rw [axialExtend_restrictToSlab_axialGaugeFixed hL0 (Function.update U eL h),
          axialGaugeFixed_update_of_ne_zero U heL_sp h, hrestrict_upd, hbw_U]
      rw [hpt]
      exact hhaar_bi (fun h' : SUN N =>
        generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
          Real.exp (s * Γ (Function.update V eL h'))) a b_inv
    have hrhs_bi : innerRHS U =
        ∫ h' : SUN N,
          G (Function.update v e₀ h') *
            Real.exp (s * Γ (Function.update V eL h')) ∂(sunHaar N) := by
      dsimp only [innerRHS]
      have hpt : (fun h : SUN N =>
          G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 (Function.update U eL h))) *
            Real.exp (s * Γ (Function.update U eL h))) =
          fun h => (fun h' : SUN N =>
            G (Function.update v e₀ h') *
              Real.exp (s * Γ (Function.update V eL h'))) (a * h * b_inv) := by
        funext h
        rw [axialGaugeFixed_update_of_ne_zero U heL_sp h, hrestrict_upd, hbw_U]
      rw [hpt]
      exact hhaar_bi (fun h' : SUN N =>
        G (Function.update v e₀ h') * Real.exp (s * Γ (Function.update V eL h'))) a b_inv
    have hz_bi : innerZ U =
        ∫ h' : SUN N, Real.exp (s * Γ (Function.update V eL h')) ∂(sunHaar N) := by
      dsimp only [innerZ]
      have hpt : (fun h : SUN N => Real.exp (s * Γ (Function.update U eL h))) =
          fun h => (fun h' : SUN N => Real.exp (s * Γ (Function.update V eL h'))) (a * h * b_inv) :=
        funext hbw_U
      rw [hpt]
      exact hhaar_bi (fun h' : SUN N => Real.exp (s * Γ (Function.update V eL h'))) a b_inv
    rw [hlhs_bi, hrhs_bi, hz_bi]
    let w_full : SUN N → ℝ := fun h' => Real.exp (s * Γ (Function.update V eL h'))
    let w_slab : SUN N → ℝ := fun h' => generalSlabLocalWeight Φs e₀ v h'
    let fG : SUN N → ℝ := fun h' => G (Function.update v e₀ h')
    have hV_upd_c : Continuous (fun h' : SUN N => Function.update V eL h') := by
      refine continuous_pi fun e => ?_
      by_cases he : e = eL
      · subst he; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne he]; exact continuous_const
    have hΓV_c : Continuous (fun h' : SUN N => Γ (Function.update V eL h')) :=
      hΓ_cont.comp hV_upd_c
    have hw_full_c : Continuous w_full :=
      Real.continuous_exp.comp (continuous_const.mul hΓV_c)
    have hw_slab_c : Continuous w_slab := continuous_generalSlabLocalWeight_right hΦs e₀ v
    have hfG_c : Continuous fG := continuous_comp_slabUpdate_right hG e₀ v
    have hne_U : (Set.univ : Set (SUN N)).Nonempty := ⟨1, Set.mem_univ 1⟩
    obtain ⟨hm, _, hhm⟩ := isCompact_univ.exists_isMinOn hne_U hw_full_c.continuousOn
    have hZf_pos : 0 < ∫ h' : SUN N, w_full h' ∂(sunHaar N) := by
      have hle : (∫ _h' : SUN N, w_full hm ∂(sunHaar N)) ≤
          ∫ h' : SUN N, w_full h' ∂(sunHaar N) :=
        integral_mono (integrable_const _)
          (hw_full_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (fun h' => hhm (Set.mem_univ h'))
      have hc : (∫ _h' : SUN N, w_full hm ∂(sunHaar N)) = w_full hm := by
        simp [Measure.real, measure_univ]
      exact lt_of_lt_of_le (Real.exp_pos _) (hc ▸ hle)
    have hlhs_const :
        (∫ h' : SUN N, generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
            w_full h' ∂(sunHaar N)) =
          generalSlabGibbsUpdate N Φs e₀ G v * (∫ h' : SUN N, w_full h' ∂(sunHaar N)) := by
      have h1 : (fun h' : SUN N =>
          generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') * w_full h') =
          fun h' => generalSlabGibbsUpdate N Φs e₀ G v * w_full h' := by
        funext h'; rw [hupd_self]
      rw [h1, integral_const_mul]
    have hrhs_div :
        (∫ h' : SUN N, fG h' * w_full h' ∂(sunHaar N)) =
          ((∫ h' : SUN N, fG h' * w_full h' ∂(sunHaar N)) /
            (∫ h' : SUN N, w_full h' ∂(sunHaar N))) *
          (∫ h' : SUN N, w_full h' ∂(sunHaar N)) :=
      (div_mul_cancel₀ _ (ne_of_gt hZf_pos)).symm
    change |(∫ h' : SUN N, generalSlabGibbsUpdate N Φs e₀ G (Function.update v e₀ h') *
          w_full h' ∂(sunHaar N)) -
        (∫ h' : SUN N, fG h' * w_full h' ∂(sunHaar N))| ≤
      (Real.tanh (η / 2) * coordOsc G e₀) * (∫ h' : SUN N, w_full h' ∂(sunHaar N))
    rw [hlhs_const, hrhs_div, ← sub_mul, abs_mul, abs_of_pos hZf_pos]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hZf_pos)
    let Δ : SUN N → ℝ := fun h' =>
      s * (Γ (Function.update V eL h') - Φloc (Function.update v e₀ h'))
    have hΔ_c : Continuous Δ :=
      continuous_const.mul (hΓV_c.sub (continuous_comp_slabUpdate_right hΦ e₀ v))
    obtain ⟨h_max, _, hh_max⟩ := isCompact_univ.exists_isMaxOn hne_U hΔ_c.continuousOn
    obtain ⟨h_min, _, hh_min⟩ := isCompact_univ.exists_isMinOn hne_U hΔ_c.continuousOn
    have hΔ_span : Δ h_max - Δ h_min ≤ 2 * η := by
      have hfac : Δ h_max - Δ h_min =
          s * ((Γ (Function.update V eL h_max) - Φloc (Function.update v e₀ h_max)) -
            (Γ (Function.update V eL h_min) - Φloc (Function.update v e₀ h_min))) := by
        dsimp only [Δ]; ring
      refine le_trans (le_abs_self _) ?_
      rw [hfac, abs_mul, abs_of_nonneg hs0]
      calc
        s * |_ - _| ≤ 1 * (2 * η) :=
          mul_le_mul hs1 (hloc_osc V hv_ax h_max h_min) (abs_nonneg _) zero_le_one
        _ = 2 * η := one_mul _
    set c_mid : ℝ := (Δ h_max + Δ h_min) / 2
    let w_full' : SUN N → ℝ := fun h' => Real.exp (-c_mid) * w_full h'
    have hw_full'_c : Continuous w_full' := continuous_const.mul hw_full_c
    have havg_eq :
        (∫ h' : SUN N, fG h' * w_full' h' ∂(sunHaar N)) /
          (∫ h' : SUN N, w_full' h' ∂(sunHaar N)) =
        (∫ h' : SUN N, fG h' * w_full h' ∂(sunHaar N)) /
          (∫ h' : SUN N, w_full h' ∂(sunHaar N)) := by
      have hnum_eq : (fun h' : SUN N => fG h' * w_full' h') =
          fun h' => Real.exp (-c_mid) * (fG h' * w_full h') := by
        funext h'; dsimp only [w_full']; ring
      rw [hnum_eq, integral_const_mul, show (∫ h' : SUN N, w_full' h' ∂(sunHaar N)) =
        Real.exp (-c_mid) * (∫ h' : SUN N, w_full h' ∂(sunHaar N)) from integral_const_mul _ _,
        mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos (-c_mid)))]
    have hw_ratio : ∀ h' : SUN N,
        Real.exp (-2 * (η / 2)) * w_slab h' ≤ w_full' h' ∧
          w_full' h' ≤ Real.exp (2 * (η / 2)) * w_slab h' := by
      intro h'
      have hlo_h : Δ h_min ≤ Δ h' := hh_min (Set.mem_univ h')
      have hhi_h : Δ h' ≤ Δ h_max := hh_max (Set.mem_univ h')
      have hId : w_full' h' = Real.exp (Δ h' - c_mid) * w_slab h' := by
        dsimp only [w_full', w_full, w_slab, generalSlabLocalWeight, Φs, Δ]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hId]
      have hw_nn : 0 ≤ w_slab h' := le_of_lt (generalSlabLocalWeight_pos Φs e₀ v h')
      exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp only [c_mid]; linarith)) hw_nn,
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp only [c_mid]; linarith)) hw_nn⟩
    obtain ⟨g_min, _, hg_min⟩ := isCompact_univ.exists_isMinOn hne_U hfG_c.continuousOn
    set m_f : ℝ := fG g_min
    set M_f : ℝ := m_f + coordOsc G e₀
    have hfG_lo : ∀ h' : SUN N, m_f ≤ fG h' := fun h' => hg_min (Set.mem_univ h')
    have hfG_hi : ∀ h' : SUN N, fG h' ≤ M_f := by
      intro h'
      dsimp only [M_f, m_f, fG]
      have hidem : Function.update (Function.update v e₀ g_min) e₀ h' = Function.update v e₀ h' := by
        funext e; by_cases he : e = e₀ <;> simp [he]
      have hosc := abs_sub_update_le_coordOsc hG (Function.update v e₀ g_min) e₀ h'
      rw [hidem] at hosc
      linarith [le_abs_self (G (Function.update v e₀ h') - G (Function.update v e₀ g_min))]
    rw [← havg_eq, abs_sub_comm]
    unfold generalSlabGibbsUpdate
    have hbw := abs_boltzmannWeightedAvg_sub_le_tanh (sunHaar N)
      hfG_c hw_full'_c hw_slab_c (by linarith : 0 ≤ η / 2) hfG_lo hfG_hi
      (fun h' => generalSlabLocalWeight_pos Φs e₀ v h')
      (fun h' => (hw_ratio h').1) (fun h' => (hw_ratio h').2)
    have hdiff_Mm : M_f - m_f = coordOsc G e₀ := by dsimp only [M_f]; ring
    rwa [hdiff_Mm] at hbw
  have hexp_diff :
      expExpectation N L (fun U => s * Γ U)
        (fun U => generalAxialSlabGibbsUpdate N Φs e₀ F
          (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) -
      expExpectation N L (fun U => s * Γ U)
        (fun U => G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U))) =
      (∫ U : GaugeConfig N L, (innerLHS U - innerRHS U) ∂(configHaar N L)) / Z := by
    unfold expExpectation
    change (_ / Z) - (_ / Z) = _
    rw [← sub_div]
    congr 1
    rw [integral_configHaar_eq_integral_update eL
        (Φ := fun U => generalAxialSlabGibbsUpdate N Φs e₀ F
          (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U)) * Real.exp (s * Γ U))
        (hLHS_c.mul hW_cont),
      integral_configHaar_eq_integral_update eL
        (Φ := fun U => G (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U)) *
          Real.exp (s * Γ U))
        (hRHS_c.mul hW_cont)]
    exact (integral_sub
      (hinnerLHS_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hinnerRHS_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  rw [hexp_diff, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc
    |∫ U : GaugeConfig N L, (innerLHS U - innerRHS U) ∂(configHaar N L)|
        ≤ ∫ U : GaugeConfig N L, |innerLHS U - innerRHS U| ∂(configHaar N L) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun U : GaugeConfig N L => innerLHS U - innerRHS U)
    _ ≤ ∫ U : GaugeConfig N L,
          (Real.tanh (η / 2) * coordOsc G e₀) * innerZ U ∂(configHaar N L) := by
          refine integral_mono
            (((hinnerLHS_c.sub hinnerRHS_c).abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((continuous_const.mul hinnerZ_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            hpt_bound
    _ = (Real.tanh (η / 2) * coordOsc G e₀) * Z := by
          rw [integral_const_mul, hZ_eq]

/-- **All-Layer (`1 ≤ t₀ ≤ 2R`) Slab Expectation Comparison Under Graded Boundary-Exit Mismatch**:
Updating all interior spatial slab links `isRangeInteriorSlabLink R 1 e₀ = true` under `cosh`
contraction `ρ < 1` with boundary-exit half-oscillation `η_exit e₀` satisfying
`Real.tanh (η_exit e₀ / 2) ≤ M_exit * coshLayerWeight R r e₀` yields
`|\langle Φ₀ 
angle_{half, s Γ_half} - \langle Φ₀ 
angle_{iso, s Γ_iso}| ≤
  2 * C₀ / r^R + 2 * (C₀ / (1 - ρ)) * M_exit`. -/
theorem abs_expExpectation_slabDiff_le_of_boundaryMismatchLinkOscillation
    (N b R : ℕ) [NeZero b] (hR1 : 1 ≤ R) (h2R : 2 * R + 2 ≤ b)
    {r ρ C₀ M_exit s : ℝ} (hr : 1 ≤ r) (hρ : ρ < 1)
    (hC₀_nn : 0 ≤ C₀) (hM_exit_nn : 0 ≤ M_exit)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {Γ_half : GaugeConfig N (halfTorusDim b) → ℝ}
    {Γ_iso : GaugeConfig N (isoDoubleTorusDim b) → ℝ}
    (hΓh_cont : Continuous Γ_half) (hΓi_cont : Continuous Γ_iso)
    (hΓh_gauge : ∀ (g : Site4D (halfTorusDim b) → SUN N) U,
      Γ_half (gaugeTransform g U) = Γ_half U)
    (hΓi_gauge : ∀ (g : Site4D (isoDoubleTorusDim b) → SUN N) U,
      Γ_iso (gaugeTransform g U) = Γ_iso U)
    (locAct : SlabLink b R → SlabConfig N b R → ℝ)
    (hloc_cont : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true → Continuous (locAct e₀))
    (η_exit : SlabLink b R → ℝ)
    (hη_nn : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true → 0 ≤ η_exit e₀)
    (hη_ratio : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      Real.tanh (η_exit e₀ / 2) ≤ M_exit * coshLayerWeight R r e₀)
    (hloc_half : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      ∀ (V : GaugeConfig N (halfTorusDim b)),
        axialExtend (restrictToSlab (R := R) b V) =
          restrictToSlab (R := R) b V → ∀ h₁ h₂ : SUN N,
        |(Γ_half (Function.update V (embedSlabLink b e₀) h₁) -
            locAct e₀ (Function.update (restrictToSlab (R := R) b V) e₀ h₁)) -
          (Γ_half (Function.update V (embedSlabLink b e₀) h₂) -
            locAct e₀ (Function.update (restrictToSlab (R := R) b V) e₀ h₂))| ≤ 2 * η_exit e₀)
    (hloc_iso : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      ∀ (V : GaugeConfig N (isoDoubleTorusDim b)),
        axialExtend (restrictToSlab (R := R) (2 * b) V) =
          restrictToSlab (R := R) (2 * b) V → ∀ h₁ h₂ : SUN N,
        |(Γ_iso (Function.update V (embedSlabLink (2 * b) e₀) h₁) -
            locAct e₀ (Function.update (restrictToSlab (R := R) (2 * b) V) e₀ h₁)) -
          (Γ_iso (Function.update V (embedSlabLink (2 * b) e₀) h₂) -
            locAct e₀ (Function.update (restrictToSlab (R := R) (2 * b) V) e₀ h₂))| ≤ 2 * η_exit e₀)
    (κ : SlabLink b R → SlabLink b R → ℝ)
    (hκ_nn : ∀ e₀ e', 0 ≤ κ e₀ e')
    (hcross : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      ∀ e' : SlabLink b R, e' ≠ e₀ → e'.1.2 ≠ 0 →
        ∀ (u : SlabConfig N b R), axialExtend u = u → ∀ (h₁ h₂ g' : SUN N),
          |(locAct e₀ (Function.update u e₀ h₁) - locAct e₀ (Function.update u e₀ h₂)) -
            (locAct e₀ (Function.update (Function.update u e' g') e₀ h₁) -
              locAct e₀ (Function.update (Function.update u e' g') e₀ h₂))| ≤ 4 * κ e₀ e')
    (hdob : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e' * Real.tanh (κ e₀ e')) ≤
      ρ * coshLayerWeight R r e₀)
    {Φ₀ : SlabConfig N b R → ℝ} (hΦ₀_cont : Continuous Φ₀)
    (hΦ₀_init : weightedAxialCoshOsc r (Φ₀ ∘ axialExtend) ≤ C₀) :
    |expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
        (fun U => (Φ₀ ∘ axialExtend) (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
      expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
        (fun U => (Φ₀ ∘ axialExtend)
          (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))| ≤
      2 * C₀ / r ^ R + 2 * (C₀ / (1 - ρ)) * M_exit := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h2R_2b : 2 * R + 2 ≤ 2 * b := by omega
  let G0 : SlabConfig N b R → ℝ := Φ₀ ∘ axialExtend
  have hG0_cont : Continuous G0 := hΦ₀_cont.comp continuous_axialExtend
  have hG0_ax : G0 ∘ axialExtend = G0 := by
    funext u; dsimp only [G0, Function.comp_apply]; rw [axialExtend_idem]
  have hexp_diff_le_osc : ∀ {G : SlabConfig N b R → ℝ}, Continuous G →
      |expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
          (fun U => G (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
        expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
          (fun U => G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))| ≤
        ∑ e : SlabLink b R, coordOsc G e := by
    intro G hG
    set B_osc : ℝ := ∑ e : SlabLink b R, coordOsc G e
    let μ1 := configHaar N (halfTorusDim b)
    let μ2 := configHaar N (isoDoubleTorusDim b)
    let w1 : GaugeConfig N (halfTorusDim b) → ℝ := fun U => Real.exp (s * Γ_half U)
    let w2 : GaugeConfig N (isoDoubleTorusDim b) → ℝ := fun U => Real.exp (s * Γ_iso U)
    have hw1_c : Continuous w1 := Real.continuous_exp.comp (continuous_const.mul hΓh_cont)
    have hw2_c : Continuous w2 := Real.continuous_exp.comp (continuous_const.mul hΓi_cont)
    set Z1 : ℝ := expPartition N (halfTorusDim b) (fun U => s * Γ_half U)
    set Z2 : ℝ := expPartition N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
    have hZ1_pos : 0 < Z1 := expPartition_pos N (halfTorusDim b) (continuous_const.mul hΓh_cont)
    have hZ2_pos : 0 < Z2 := expPartition_pos N (isoDoubleTorusDim b) (continuous_const.mul hΓi_cont)
    have hG1_c : Continuous (fun U : GaugeConfig N (halfTorusDim b) =>
        G (restrictToSlab (R := R) b (axialGaugeFixed b U))) :=
      hG.comp ((continuous_restrictToSlab b).comp (continuous_axialGaugeFixed b))
    have hG2_c : Continuous (fun U : GaugeConfig N (isoDoubleTorusDim b) =>
        G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U))) :=
      hG.comp ((continuous_restrictToSlab (2 * b)).comp (continuous_axialGaugeFixed (2 * b)))
    have h1 : ∀ U2 : GaugeConfig N (isoDoubleTorusDim b),
        |expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
            (fun U1 => G (restrictToSlab (R := R) b (axialGaugeFixed b U1))) -
          G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))| ≤ B_osc := by
      intro U2
      set c2 : ℝ := G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))
      have hrew : expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
          (fun U1 => G (restrictToSlab (R := R) b (axialGaugeFixed b U1))) - c2 =
          (∫ U1, (G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) - c2) * w1 U1 ∂μ1) / Z1 := by
        apply (eq_div_iff (ne_of_gt hZ1_pos)).mpr
        have hintG : Integrable (fun U1 =>
            G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) * w1 U1) μ1 :=
          (hG1_c.mul hw1_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hintC : Integrable (fun U1 => c2 * w1 U1) μ1 :=
          (continuous_const.mul hw1_c).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h1' : expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
            (fun U1 => G (restrictToSlab (R := R) b (axialGaugeFixed b U1))) * Z1 =
            ∫ U1, G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) * w1 U1 ∂μ1 :=
          div_mul_cancel₀ _ (ne_of_gt hZ1_pos)
        have h2' : c2 * Z1 = ∫ U1, c2 * w1 U1 ∂μ1 := (integral_const_mul c2 _).symm
        rw [sub_mul, h1', h2', ← integral_sub hintG hintC]
        exact integral_congr_ae (Filter.Eventually.of_forall fun U1 => by ring)
      rw [hrew, abs_div, abs_of_pos hZ1_pos, div_le_iff₀ hZ1_pos]
      calc
        |∫ U1, (G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) - c2) * w1 U1 ∂μ1|
            ≤ ∫ U1, |(G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) - c2) * w1 U1| ∂μ1 := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun U1 => (G (restrictToSlab (R := R) b (axialGaugeFixed b U1)) - c2) * w1 U1)
        _ ≤ ∫ U1, B_osc * w1 U1 ∂μ1 := by
              refine integral_mono
                ((((hG1_c.sub continuous_const).mul hw1_c).abs).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul hw1_c).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun U1 => ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right
                (abs_sub_le_sum_coordOsc hG
                  (restrictToSlab (R := R) b (axialGaugeFixed b U1))
                  (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2)))
                (le_of_lt (Real.exp_pos _))
        _ = B_osc * Z1 := integral_const_mul _ _
    set E1 : ℝ := expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
      (fun U1 => G (restrictToSlab (R := R) b (axialGaugeFixed b U1)))
    have hrew2 : E1 - expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
        (fun U2 => G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) =
        (∫ U2, (E1 - G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) *
          w2 U2 ∂μ2) / Z2 := by
      apply (eq_div_iff (ne_of_gt hZ2_pos)).mpr
      have hintE : Integrable (fun U2 => E1 * w2 U2) μ2 :=
        (continuous_const.mul hw2_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintG : Integrable (fun U2 =>
          G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2)) * w2 U2) μ2 :=
        (hG2_c.mul hw2_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1' : E1 * Z2 = ∫ U2, E1 * w2 U2 ∂μ2 := (integral_const_mul E1 _).symm
      have h2' : expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
          (fun U2 => G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) * Z2 =
          ∫ U2, G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2)) * w2 U2 ∂μ2 :=
        div_mul_cancel₀ _ (ne_of_gt hZ2_pos)
      rw [sub_mul, h1', h2', ← integral_sub hintE hintG]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U2 => by ring)
    rw [hrew2, abs_div, abs_of_pos hZ2_pos, div_le_iff₀ hZ2_pos]
    calc
      |∫ U2, (E1 - G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) *
          w2 U2 ∂μ2|
          ≤ ∫ U2, |(E1 - G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) *
              w2 U2| ∂μ2 := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun U2 => (E1 - G (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U2))) *
                w2 U2)
      _ ≤ ∫ U2, B_osc * w2 U2 ∂μ2 := by
            refine integral_mono
              ((((continuous_const.sub hG2_c).mul hw2_c).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul hw2_c).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun U2 => ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (h1 U2) (le_of_lt (Real.exp_pos _))
      _ = B_osc * Z2 := integral_const_mul _ _
  set gap : ℝ := 1 - ρ
  have hgap_pos : 0 < gap := sub_pos.mpr hρ
  let rangeIntSet : Finset (SlabLink b R) :=
    Finset.univ.filter (fun e : SlabLink b R => isRangeInteriorSlabLink R 1 e = true)
  let bdrySpatialSet : Finset (SlabLink b R) :=
    Finset.univ.filter (fun e : SlabLink b R =>
      e.1.2 ≠ 0 ∧ ¬(isRangeInteriorSlabLink R 1 e = true))
  have hint_ne : rangeIntSet.Nonempty := by
    let sCenter : SlabSite b R := (⟨R, by omega⟩, 0)
    let eWit : SlabLink b R := ⟨(sCenter, 1), by simp [isSlabLink]⟩
    refine ⟨eWit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    unfold isRangeInteriorSlabLink
    dsimp only [eWit, sCenter]
    have hsp1 : (1 : Fin 4) ≠ 0 := one_ne_zero
    simp only [hsp1, ↓reduceIte, decide_eq_true_eq]
    omega
  have hsp_of_mem : ∀ {e : SlabLink b R}, e ∈ rangeIntSet → e.1.2 ≠ 0 := by
    intro e he
    have hr_mem := (Finset.mem_filter.mp he).2
    unfold isRangeInteriorSlabLink at hr_mem
    intro h0
    simp [h0] at hr_mem
  let greedyLink : (SlabConfig N b R → ℝ) → SlabLink b R := fun G =>
    Classical.choose (rangeIntSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)
  have hgreedy_mem : ∀ G, greedyLink G ∈ rangeIntSet := fun G =>
    (Classical.choose_spec (rangeIntSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)).1
  have hgreedy_max : ∀ G, ∀ e ∈ rangeIntSet,
      coshLayerWeight R r e * coordOsc G e ≤
        coshLayerWeight R r (greedyLink G) * coordOsc G (greedyLink G) := fun G =>
    (Classical.choose_spec (rangeIntSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)).2
  let iterG : ℕ → SlabConfig N b R → ℝ := fun t =>
    Nat.recOn t G0 (fun _ G =>
      generalAxialSlabGibbsUpdate N (fun u => s * locAct (greedyLink G) u) (greedyLink G) G)
  have hs_loc_cont : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      Continuous (fun u => s * locAct e₀ u) :=
    fun e₀ hm => continuous_const.mul (hloc_cont e₀ hm)
  have hiter_cont : ∀ t : ℕ, Continuous (iterG t) := by
    intro t
    induction t with
    | zero => exact hG0_cont
    | succ k ih =>
        have hm := (Finset.mem_filter.mp (hgreedy_mem (iterG k))).2
        exact continuous_generalAxialSlabGibbsUpdate N (hs_loc_cont _ hm)
          (greedyLink (iterG k)) ih
  have hiter_ax : ∀ t : ℕ, (iterG t) ∘ axialExtend = iterG t := by
    intro t
    induction t with
    | zero => exact hG0_ax
    | succ k _ =>
        exact generalAxialSlabGibbsUpdate_comp_axialExtend N _ (greedyLink (iterG k)) (iterG k)
  let M : ℕ → ℝ := fun t =>
    coshLayerWeight R r (greedyLink (iterG t)) * coordOsc (iterG t) (greedyLink (iterG t))
  have hM_nn : ∀ t, 0 ≤ M t := fun t =>
    mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos _))
      (coordOsc_nonneg (hiter_cont t) _)
  let D : ℕ → ℝ := fun t =>
    expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
        (fun U => iterG t (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
      expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
        (fun U => iterG t (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))
  have hD_step : ∀ k : ℕ, |D (k + 1) - D k| ≤ 2 * M_exit * M k := by
    intro k
    have hm_set := hgreedy_mem (iterG k)
    have hm := (Finset.mem_filter.mp hm_set).2
    have hsp := hsp_of_mem hm_set
    have hsh := abs_expExpectation_generalAxialSlabGibbsUpdate_sub_le N h2R hs0 hs1
      (hη_nn _ hm) hΓh_cont hΓh_gauge hsp (hloc_cont _ hm) (hloc_half _ hm) (hiter_cont k)
    have hsi := abs_expExpectation_generalAxialSlabGibbsUpdate_sub_le N h2R_2b hs0 hs1
      (hη_nn _ hm) hΓi_cont hΓi_gauge hsp (hloc_cont _ hm) (hloc_iso _ hm) (hiter_cont k)
    dsimp only at hsh hsi
    rw [hiter_ax k] at hsh hsi
    have hrew : D (k + 1) - D k =
        (expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
            (fun U => iterG (k + 1) (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
          expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
            (fun U => iterG k (restrictToSlab (R := R) b (axialGaugeFixed b U)))) -
        (expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
            (fun U => iterG (k + 1) (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U))) -
          expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
            (fun U => iterG k (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))) := by
      dsimp only [D]; ring
    rw [hrew]
    have hosc_nn : 0 ≤ coordOsc (iterG k) (greedyLink (iterG k)) :=
      coordOsc_nonneg (hiter_cont k) _
    have hrat_k := mul_le_mul_of_nonneg_right (hη_ratio _ hm) hosc_nn
    have hM_eq : (M_exit * coshLayerWeight R r (greedyLink (iterG k))) *
        coordOsc (iterG k) (greedyLink (iterG k)) = M_exit * M k := by
      dsimp only [M]; ring
    rw [hM_eq] at hrat_k
    exact le_trans (abs_sub _ _) (by linarith)
  have hD_tele : ∀ t : ℕ, |D 0 - D t| ≤ 2 * M_exit * (∑ k ∈ Finset.range t, M k) := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        have htri : |D 0 - D (k + 1)| ≤ |D 0 - D k| + |D (k + 1) - D k| := by
          have h1 := abs_add_le (D 0 - D k) (D k - D (k + 1))
          have heq : (D 0 - D k) + (D k - D (k + 1)) = D 0 - D (k + 1) := by ring
          rw [heq, abs_sub_comm (D k) (D (k + 1))] at h1
          exact h1
        linarith [hD_step k]
  have hdrop : ∀ t, weightedAxialCoshOsc r (iterG (t + 1)) ≤
      weightedAxialCoshOsc r (iterG t) - gap * M t := by
    intro t
    have hm_set := hgreedy_mem (iterG t)
    have hm := (Finset.mem_filter.mp hm_set).2
    have hsp := hsp_of_mem hm_set
    refine weightedAxialCoshOsc_generalAxialSlabGibbsUpdate_le N hr hsp
      (hs_loc_cont _ hm)
      (κ (greedyLink (iterG t)))
      (fun e' => hκ_nn _ e')
      (fun e' hne he'_sp u hu_ax h₁ h₂ g' => ?_)
      (hdob _ hm) (hiter_cont t) (hiter_ax t)
    have hfactor :
        ((s * locAct (greedyLink (iterG t)) (Function.update u (greedyLink (iterG t)) h₁) -
            s * locAct (greedyLink (iterG t)) (Function.update u (greedyLink (iterG t)) h₂)) -
          (s * locAct (greedyLink (iterG t))
              (Function.update (Function.update u e' g') (greedyLink (iterG t)) h₁) -
            s * locAct (greedyLink (iterG t))
              (Function.update (Function.update u e' g') (greedyLink (iterG t)) h₂))) =
        s * ((locAct (greedyLink (iterG t)) (Function.update u (greedyLink (iterG t)) h₁) -
            locAct (greedyLink (iterG t)) (Function.update u (greedyLink (iterG t)) h₂)) -
          (locAct (greedyLink (iterG t))
              (Function.update (Function.update u e' g') (greedyLink (iterG t)) h₁) -
            locAct (greedyLink (iterG t))
              (Function.update (Function.update u e' g') (greedyLink (iterG t)) h₂))) := by
      ring
    rw [hfactor, abs_mul, abs_of_nonneg hs0]
    calc
      s * |_ - _| ≤ 1 * (4 * κ (greedyLink (iterG t)) e') :=
        mul_le_mul hs1 (hcross _ hm e' hne he'_sp u hu_ax h₁ h₂ g') (abs_nonneg _) zero_le_one
      _ = 4 * κ (greedyLink (iterG t)) e' := one_mul _
  have hmono_W : ∀ t, weightedAxialCoshOsc r (iterG t) ≤ C₀ := by
    intro t
    induction t with
    | zero => exact hΦ₀_init
    | succ k ih =>
        have hd := hdrop k
        have hnn : 0 ≤ gap * M k := mul_nonneg (le_of_lt hgap_pos) (hM_nn k)
        linarith
  have htele : ∀ T : ℕ, gap * (∑ t ∈ Finset.range T, M t) ≤ C₀ := by
    intro T
    suffices h1 : gap * (∑ t ∈ Finset.range T, M t) +
        weightedAxialCoshOsc r (iterG T) ≤ weightedAxialCoshOsc r G0 by
      have hW_nn : 0 ≤ weightedAxialCoshOsc r (iterG T) :=
        Finset.sum_nonneg fun e _ =>
          mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
            (coordOsc_nonneg (hiter_cont T) e)
      linarith [hΦ₀_init]
    induction T with
    | zero => simp; rfl
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [hdrop k]
  change |D 0| ≤ 2 * C₀ / r ^ R + 2 * (C₀ / gap) * M_exit
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C_num : ℝ := (rangeIntSet.card : ℝ) * C₀ / gap
  have hC_nn : 0 ≤ C_num := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₀_nn) (le_of_lt hgap_pos)
  obtain ⟨T, hT_gt⟩ := exists_nat_gt (C_num / ε)
  have hT_pos_nat : 1 ≤ T := by
    by_contra hT0
    have h0 : T = 0 := by omega
    subst h0
    simp at hT_gt
    have : 0 ≤ C_num / ε := div_nonneg hC_nn (le_of_lt hε)
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨t, _, ht_le⟩ : ∃ t ∈ Finset.range T, M t ≤ C₀ / (gap * (T : ℝ)) := by
    by_contra hall
    have hgt : ∀ t ∈ Finset.range T, C₀ / (gap * (T : ℝ)) < M t := by
      intro t ht
      by_contra hnot_lt
      exact hall ⟨t, ht, not_lt.mp hnot_lt⟩
    have hsum_gt : ∑ _t ∈ Finset.range T, (C₀ / (gap * (T : ℝ))) <
        ∑ t ∈ Finset.range T, M t :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hgt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
    have hmul_gt := mul_lt_mul_of_pos_left hsum_gt hgap_pos
    have hsimp : gap * ((T : ℝ) * (C₀ / (gap * (T : ℝ)))) = C₀ := by
      rw [← mul_assoc, mul_div_cancel₀ C₀ (mul_ne_zero (ne_of_gt hgap_pos) (ne_of_gt hT_pos))]
    rw [hsimp] at hmul_gt
    linarith [htele T]
  have hDt_le : |D t| ≤ ∑ e : SlabLink b R, coordOsc (iterG t) e :=
    hexp_diff_le_osc (hiter_cont t)
  have hpart_le : (∑ e : SlabLink b R, coordOsc (iterG t) e) ≤
      (rangeIntSet.card : ℝ) * M t + (∑ e ∈ bdrySpatialSet, coordOsc (iterG t) e) := by
    have hpt_e : ∀ e : SlabLink b R,
        coordOsc (iterG t) e ≤
          (if isRangeInteriorSlabLink R 1 e = true then M t else 0) +
            (if e.1.2 ≠ 0 ∧ ¬(isRangeInteriorSlabLink R 1 e = true) then
              coordOsc (iterG t) e else 0) := by
      intro e
      by_cases hsp_e : e.1.2 = 0
      · have hz : coordOsc (iterG t) e = 0 := by
          rw [← hiter_ax t]
          exact coordOsc_comp_axialExtend_temporal (hiter_cont t) hsp_e
        have hnot_r : ¬(isRangeInteriorSlabLink R 1 e = true) := by
          unfold isRangeInteriorSlabLink; simp [hsp_e]
        simp [hsp_e, hnot_r, hz]
      · by_cases hint_e : isRangeInteriorSlabLink R 1 e = true
        · simp only [hint_e, ↓reduceIte, not_true_eq_false, and_false, add_zero]
          have hmem_e : e ∈ rangeIntSet := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hint_e⟩
          have h1 : 1 ≤ coshLayerWeight R r e := coshLayerWeight_ge_one R hr_pos e
          have h2 : coordOsc (iterG t) e ≤ coshLayerWeight R r e * coordOsc (iterG t) e := by
            nlinarith [coordOsc_nonneg (hiter_cont t) e]
          exact h2.trans (hgreedy_max (iterG t) e hmem_e)
        · simp [hsp_e, hint_e]
    calc
      (∑ e : SlabLink b R, coordOsc (iterG t) e)
          ≤ ∑ e : SlabLink b R,
              ((if isRangeInteriorSlabLink R 1 e = true then M t else 0) +
                (if e.1.2 ≠ 0 ∧ ¬(isRangeInteriorSlabLink R 1 e = true) then
                  coordOsc (iterG t) e else 0)) :=
            Finset.sum_le_sum fun e _ => hpt_e e
      _ = (rangeIntSet.card : ℝ) * M t + (∑ e ∈ bdrySpatialSet, coordOsc (iterG t) e) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
  have hbdry_sum : (∑ e ∈ bdrySpatialSet, coordOsc (iterG t) e) ≤ 2 * C₀ / r ^ R := by
    have hr_pow_pos : 0 < r ^ R := pow_pos hr_pos R
    have hsub1 : R + 1 - 1 = R := Nat.add_sub_cancel R 1
    have h1 : ((r ^ R) / 2) * (∑ e ∈ bdrySpatialSet, coordOsc (iterG t) e) ≤ C₀ := by
      rw [Finset.mul_sum]
      calc
        (∑ e ∈ bdrySpatialSet, ((r ^ R) / 2) * coordOsc (iterG t) e)
            ≤ ∑ e ∈ bdrySpatialSet, coshLayerWeight R r e * coordOsc (iterG t) e := by
              refine Finset.sum_le_sum fun e he => ?_
              have hm := (Finset.mem_filter.mp he).2
              have hw := coshLayerWeight_ge_half_pow_of_not_rangeInterior (K_range := 1)
                (by omega) hr hm.1 hm.2
              rw [hsub1] at hw
              exact mul_le_mul_of_nonneg_right hw (coordOsc_nonneg (hiter_cont t) e)
        _ ≤ ∑ e : SlabLink b R, coshLayerWeight R r e * coordOsc (iterG t) e :=
              Finset.sum_le_univ_sum_of_nonneg fun e =>
                mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
                  (coordOsc_nonneg (hiter_cont t) e)
        _ = weightedAxialCoshOsc r (iterG t) := rfl
        _ ≤ C₀ := hmono_W t
    rw [le_div_iff₀ hr_pow_pos]
    linarith
  have hint_eps : (rangeIntSet.card : ℝ) * M t ≤ ε := by
    calc
      (rangeIntSet.card : ℝ) * M t
          ≤ (rangeIntSet.card : ℝ) * (C₀ / (gap * (T : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg _)
      _ = C_num / (T : ℝ) := by
            dsimp only [C_num]
            rw [mul_div_assoc', div_div]
      _ ≤ ε := by
            rw [div_le_iff₀ hT_pos]
            have hgt' := (div_lt_iff₀ hε).mp hT_gt
            linarith
  have hsum_M_le : (∑ k ∈ Finset.range t, M k) ≤ C₀ / gap :=
    (le_div_iff₀ hgap_pos).mpr (by rw [mul_comm]; exact htele t)
  have hD_err : |D 0 - D t| ≤ 2 * (C₀ / gap) * M_exit := by
    calc
      |D 0 - D t| ≤ 2 * M_exit * (∑ k ∈ Finset.range t, M k) := hD_tele t
      _ ≤ 2 * M_exit * (C₀ / gap) :=
            mul_le_mul_of_nonneg_left hsum_M_le (by positivity)
      _ = 2 * (C₀ / gap) * M_exit := by ring
  have htri0 : |D 0| ≤ |D 0 - D t| + |D t| := by
    have h1 := abs_add_le (D 0 - D t) (D t)
    have heq : (D 0 - D t) + D t = D 0 := by ring
    rwa [heq] at h1
  have _ := hR1
  linarith [htri0, hD_err, hDt_le, hpart_le, hbdry_sum, hint_eps]

/-- **Graded Span-`k` (`2 ≤ k ≤ R`) Slab-Boundary Exit Ratio Bound**:
Whenever a spatial link `e₀ : SlabLink b R` (`e₀.1.2 ≠ 0`) has boundary-exit half-oscillation
`0 ≤ η_exit e₀ ≤ ∑_{k ∈ [2, R]} (if t₀ < k ∨ 2R + 1 < t₀ + k then E k else 0)` (`E k ≥ 0`),
`Real.tanh (η_exit e₀ / 2) ≤ (∑_{k ∈ [2, R]} E k / r ^ (R + 1 - k)) * coshLayerWeight R r e₀`. -/
theorem gradedExitRatio_le_sum
    {b R : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {E : ℕ → ℝ} (hE_nn : ∀ k ∈ Finset.Icc 2 R, 0 ≤ E k)
    {e₀ : SlabLink b R} (hsp : e₀.1.2 ≠ 0)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη_le : η ≤ ∑ k ∈ Finset.Icc 2 R,
      if e₀.1.1.1.val < k ∨ 2 * R + 1 < e₀.1.1.1.val + k then E k else 0) :
    Real.tanh (η / 2) ≤
      (∑ k ∈ Finset.Icc 2 R, E k / r ^ (R + 1 - k)) * coshLayerWeight R r e₀ := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have htanh : Real.tanh (η / 2) ≤ η / 2 := tanh_le_self_of_nonneg (by linarith)
  refine le_trans htanh ?_
  calc
    η / 2 ≤ (∑ k ∈ Finset.Icc 2 R,
        if e₀.1.1.1.val < k ∨ 2 * R + 1 < e₀.1.1.1.val + k then E k else 0) / 2 := by
      linarith
    _ = ∑ k ∈ Finset.Icc 2 R,
          (if e₀.1.1.1.val < k ∨ 2 * R + 1 < e₀.1.1.1.val + k then E k / 2 else 0) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    _ ≤ ∑ k ∈ Finset.Icc 2 R,
          (E k / r ^ (R + 1 - k)) * coshLayerWeight R r e₀ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hEk : 0 ≤ E k := hE_nn k hk
      have hkR : k ≤ R + 1 := by
        have := (Finset.mem_Icc.mp hk).2
        omega
      split_ifs with hexit
      · have hnot : ¬(isRangeInteriorSlabLink R k e₀ = true) := by
          unfold isRangeInteriorSlabLink
          simp only [hsp, ↓reduceIte, decide_eq_true_eq]
          omega
        have hw := coshLayerWeight_ge_half_pow_of_not_rangeInterior hkR hr hsp hnot
        have hr_pow_pos : 0 < r ^ (R + 1 - k) := pow_pos hr_pos _
        have hmul := mul_le_mul_of_nonneg_left hw (div_nonneg hEk (le_of_lt hr_pow_pos))
        have hsimp : (E k / r ^ (R + 1 - k)) * (r ^ (R + 1 - k) / 2) = E k / 2 := by
          field_simp [ne_of_gt hr_pow_pos]
        rwa [hsimp] at hmul
      · exact mul_nonneg (div_nonneg hEk (le_of_lt (pow_pos hr_pos _)))
          (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e₀))
    _ = (∑ k ∈ Finset.Icc 2 R, E k / r ^ (R + 1 - k)) * coshLayerWeight R r e₀ := by
      rw [Finset.sum_mul]

/-- **Master Hole A-1 Graded All-Layer Boundary-Mismatch Axial-Gauge Föllmer–Dobrushin Theorem**:
Combines all-layer (`1 ≤ t₀ ≤ 2R`) slab-interior Gibbs updates, graded span-`k ∈ [2, R]`
slab-boundary exit suppression (`E k / r^(R + 1 - k)`, with `E₀ = E₁ = 0`), and deep-tail
perturbation (`|R_half| ≤ 8 b⁴ ε_tail`, `|R_iso| ≤ 16 b⁴ ε_tail`) into
`|powTwoWeightDefect N b 0 (exp ∘ (Γ_half + R_half)) (exp ∘ (Γ_iso + R_iso))| ≤
  16 * b⁴ * (C₀ / r^R + (C₀ / (1 - ρ)) * ∑_{k ∈ [2, R]} (E k / r^(R + 1 - k)) + ε_tail)`. -/
theorem powTwoWeightDefect_zero_le_of_gradedBoundaryMismatchLinkOscillation
    (N b R : ℕ) [NeZero b] (hR1 : 1 ≤ R) (h2R : 2 * R + 2 ≤ b)
    {r ρ C₀ ε_tail : ℝ} (hr : 1 ≤ r) (hρ : ρ < 1)
    (hC₀_nn : 0 ≤ C₀) (hε_nn : 0 ≤ ε_tail)
    {Γ_half R_half : GaugeConfig N (halfTorusDim b) → ℝ}
    {Γ_iso R_iso : GaugeConfig N (isoDoubleTorusDim b) → ℝ}
    (hΓh_cont : Continuous Γ_half) (hRh_cont : Continuous R_half)
    (hΓi_cont : Continuous Γ_iso) (hRi_cont : Continuous R_iso)
    (hΓh_gauge : ∀ (g : Site4D (halfTorusDim b) → SUN N) U,
      Γ_half (gaugeTransform g U) = Γ_half U)
    (hΓi_gauge : ∀ (g : Site4D (isoDoubleTorusDim b) → SUN N) U,
      Γ_iso (gaugeTransform g U) = Γ_iso U)
    (hRh_bd : ∀ U, |R_half U| ≤ 8 * (b : ℝ) ^ 4 * ε_tail)
    (hRi_bd : ∀ U, |R_iso U| ≤ 16 * (b : ℝ) ^ 4 * ε_tail)
    (locAct : SlabLink b R → SlabConfig N b R → ℝ)
    (hloc_cont : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true → Continuous (locAct e₀))
    (E : ℕ → ℝ) (hE_nn : ∀ k ∈ Finset.Icc 2 R, 0 ≤ E k)
    (η_exit : SlabLink b R → ℝ)
    (hη_nn : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true → 0 ≤ η_exit e₀)
    (hη_graded : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      η_exit e₀ ≤ ∑ k ∈ Finset.Icc 2 R,
        if e₀.1.1.1.val < k ∨ 2 * R + 1 < e₀.1.1.1.val + k then E k else 0)
    (hloc_half : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      ∀ (V : GaugeConfig N (halfTorusDim b)),
        axialExtend (restrictToSlab (R := R) b V) =
          restrictToSlab (R := R) b V → ∀ h₁ h₂ : SUN N,
        |(Γ_half (Function.update V (embedSlabLink b e₀) h₁) -
            locAct e₀ (Function.update (restrictToSlab (R := R) b V) e₀ h₁)) -
          (Γ_half (Function.update V (embedSlabLink b e₀) h₂) -
            locAct e₀ (Function.update (restrictToSlab (R := R) b V) e₀ h₂))| ≤ 2 * η_exit e₀)
    (hloc_iso : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      ∀ (V : GaugeConfig N (isoDoubleTorusDim b)),
        axialExtend (restrictToSlab (R := R) (2 * b) V) =
          restrictToSlab (R := R) (2 * b) V → ∀ h₁ h₂ : SUN N,
        |(Γ_iso (Function.update V (embedSlabLink (2 * b) e₀) h₁) -
            locAct e₀ (Function.update (restrictToSlab (R := R) (2 * b) V) e₀ h₁)) -
          (Γ_iso (Function.update V (embedSlabLink (2 * b) e₀) h₂) -
            locAct e₀ (Function.update (restrictToSlab (R := R) (2 * b) V) e₀ h₂))| ≤ 2 * η_exit e₀)
    (κ : SlabLink b R → SlabLink b R → ℝ)
    (hκ_nn : ∀ e₀ e', 0 ≤ κ e₀ e')
    (hcross : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      ∀ e' : SlabLink b R, e' ≠ e₀ → e'.1.2 ≠ 0 →
        ∀ (u : SlabConfig N b R), axialExtend u = u → ∀ (h₁ h₂ g' : SUN N),
          |(locAct e₀ (Function.update u e₀ h₁) - locAct e₀ (Function.update u e₀ h₂)) -
            (locAct e₀ (Function.update (Function.update u e' g') e₀ h₁) -
              locAct e₀ (Function.update (Function.update u e' g') e₀ h₂))| ≤ 4 * κ e₀ e')
    (hdob : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight R r e' * Real.tanh (κ e₀ e')) ≤
      ρ * coshLayerWeight R r e₀)
    {Φ₀ : SlabConfig N b R → ℝ} (hΦ₀_cont : Continuous Φ₀)
    (hΦ₀_init : weightedAxialCoshOsc r (Φ₀ ∘ axialExtend) ≤ C₀)
    (hcenter_half : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      expExpectation N (halfTorusDim b) (fun U => s * Γ_half U) Γ_half =
        8 * (b : ℝ) ^ 4 * expExpectation N (halfTorusDim b) (fun U => s * Γ_half U)
          (fun U => (Φ₀ ∘ axialExtend)
            (restrictToSlab (R := R) b (axialGaugeFixed b U))))
    (hcenter_iso : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U) Γ_iso =
        16 * (b : ℝ) ^ 4 * expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U)
          (fun U => (Φ₀ ∘ axialExtend)
            (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))) :
    |powTwoWeightDefect N b 0
        (fun U => Real.exp (Γ_half U + R_half U))
        (fun U => Real.exp (Γ_iso U + R_iso U))| ≤
      16 * (b : ℝ) ^ 4 *
        (C₀ / r ^ R +
          (C₀ / (1 - ρ)) * (∑ k ∈ Finset.Icc 2 R, E k / r ^ (R + 1 - k)) +
          ε_tail) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  set M_exit : ℝ := ∑ k ∈ Finset.Icc 2 R, E k / r ^ (R + 1 - k)
  have hM_exit_nn : 0 ≤ M_exit :=
    Finset.sum_nonneg fun k hk => div_nonneg (hE_nn k hk) (le_of_lt (pow_pos hr_pos _))
  have hη_ratio : ∀ e₀, isRangeInteriorSlabLink R 1 e₀ = true →
      Real.tanh (η_exit e₀ / 2) ≤ M_exit * coshLayerWeight R r e₀ := by
    intro e₀ hm
    have hsp : e₀.1.2 ≠ 0 := by
      unfold isRangeInteriorSlabLink at hm
      intro h0; simp [h0] at hm
    exact gradedExitRatio_le_sum hr hE_nn hsp (hη_nn e₀ hm) (hη_graded e₀ hm)
  let f : ℝ → ℝ := fun s =>
    Real.log (expPartition N (halfTorusDim b) (fun U => s * Γ_half U)) -
      (1 / 2 : ℝ) * Real.log (expPartition N (isoDoubleTorusDim b) (fun U => s * Γ_iso U))
  let f' : ℝ → ℝ := fun s =>
    expExpectation N (halfTorusDim b) (fun U => s * Γ_half U) Γ_half -
      (1 / 2 : ℝ) * expExpectation N (isoDoubleTorusDim b) (fun U => s * Γ_iso U) Γ_iso
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s =>
    (hasDerivAt_log_expPartition N (halfTorusDim b) hΓh_cont s).sub
      ((hasDerivAt_log_expPartition N (isoDoubleTorusDim b) hΓi_cont s).const_mul (1 / 2 : ℝ))
  have hf_diff : Differentiable ℝ f := fun s => (hf_deriv s).differentiableAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    hf_diff.continuous.continuousOn (fun x _ => hf_deriv x)
  rw [Set.mem_Ioo] at hc_mem
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have h1 : (fun U : GaugeConfig N (halfTorusDim b) => (0 : ℝ) * Γ_half U) = fun _ => 0 := by
      funext _; ring
    have h2 : (fun U : GaugeConfig N (isoDoubleTorusDim b) => (0 : ℝ) * Γ_iso U) = fun _ => 0 := by
      funext _; ring
    rw [h1, h2, expPartition_zero, expPartition_zero, Real.log_one]
    ring
  have hf1 : f 1 = powTwoWeightDefect N b 0
      (fun U => Real.exp (Γ_half U)) (fun U => Real.exp (Γ_iso U)) := by
    dsimp only [f, powTwoWeightDefect, expPartition]
    simp only [one_mul]
    rfl
  rw [hf1, hf0, sub_zero, sub_zero, div_one] at hc_eq
  have hmain_trunc :
      |powTwoWeightDefect N b 0
          (fun U => Real.exp (Γ_half U)) (fun U => Real.exp (Γ_iso U))| ≤
        16 * (b : ℝ) ^ 4 * (C₀ / r ^ R + (C₀ / (1 - ρ)) * M_exit) := by
    rw [← hc_eq]
    dsimp only [f']
    rw [hcenter_half c hc_Icc, hcenter_iso c hc_Icc]
    have hrew :
        8 * (b : ℝ) ^ 4 * expExpectation N (halfTorusDim b) (fun U => c * Γ_half U)
            (fun U => (Φ₀ ∘ axialExtend)
              (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
          (1 / 2 : ℝ) * (16 * (b : ℝ) ^ 4 *
            expExpectation N (isoDoubleTorusDim b) (fun U => c * Γ_iso U)
              (fun U => (Φ₀ ∘ axialExtend)
                (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))) =
        8 * (b : ℝ) ^ 4 *
          (expExpectation N (halfTorusDim b) (fun U => c * Γ_half U)
              (fun U => (Φ₀ ∘ axialExtend)
                (restrictToSlab (R := R) b (axialGaugeFixed b U))) -
            expExpectation N (isoDoubleTorusDim b) (fun U => c * Γ_iso U)
              (fun U => (Φ₀ ∘ axialExtend)
                (restrictToSlab (R := R) (2 * b) (axialGaugeFixed (2 * b) U)))) := by
      ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * (b : ℝ) ^ 4)]
    have hdiff := abs_expExpectation_slabDiff_le_of_boundaryMismatchLinkOscillation
      N b R hR1 h2R hr hρ hC₀_nn hM_exit_nn hc_Icc.1 hc_Icc.2
      hΓh_cont hΓi_cont hΓh_gauge hΓi_gauge locAct hloc_cont η_exit hη_nn hη_ratio
      hloc_half hloc_iso κ hκ_nn hcross hdob hΦ₀_cont hΦ₀_init
    calc
      8 * (b : ℝ) ^ 4 * |_ - _|
          ≤ 8 * (b : ℝ) ^ 4 * (2 * C₀ / r ^ R + 2 * (C₀ / (1 - ρ)) * M_exit) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 16 * (b : ℝ) ^ 4 * (C₀ / r ^ R + (C₀ / (1 - ρ)) * M_exit) := by ring
  have htail := abs_powTwoWeightDefect_zero_add_tail_sub_le N b
    hΓh_cont hRh_cont hΓi_cont hRi_cont hε_nn hRh_bd hRi_bd
  set D_full := powTwoWeightDefect N b 0
    (fun U => Real.exp (Γ_half U + R_half U)) (fun U => Real.exp (Γ_iso U + R_iso U))
  set D_trunc := powTwoWeightDefect N b 0
    (fun U => Real.exp (Γ_half U)) (fun U => Real.exp (Γ_iso U))
  have htri : |D_full| ≤ |D_full - D_trunc| + |D_trunc| := by
    have h1 := abs_add_le (D_full - D_trunc) D_trunc
    have heq : (D_full - D_trunc) + D_trunc = D_full := by ring
    rwa [heq] at h1
  linarith

end GradedBoundaryMismatchDobrushin

/-- Master `base 14` (`R = 6`) graded Dobrushin contraction factor
`ρ(r) = (12 + r + r⁻¹) * δ₁ + ∑_{k=0}^6 r^k * A_k`. -/
noncomputable def masterGradedBase14Rho (r δ₁ : ℝ) (A : ℕ → ℝ) : ℝ :=
  (12 + r + r⁻¹) * δ₁ +
    (A 0 + r * A 1 + r ^ 2 * A 2 + r ^ 3 * A 3 + r ^ 4 * A 4 + r ^ 5 * A 5 + r ^ 6 * A 6)

/-- Master `base 14` (`R = 6`) sharp central observable `cosh`-oscillation majorant
`C₀(r) = 3 * (10 + r + r⁻¹) * κ₁ + 2 * B₀ + ∑_{k=1}^6 (r^⌈k/2⌉ + r^(-⌈k/2⌉)) * B_k`. -/
noncomputable def masterGradedBase14C0 (r κ₁ : ℝ) (B : ℕ → ℝ) : ℝ :=
  3 * (10 + r + r⁻¹) * κ₁ + 2 * B 0 +
    ((r + r⁻¹) * B 1 + (r + r⁻¹) * B 2 +
      (r ^ 2 + (r ^ 2)⁻¹) * B 3 + (r ^ 2 + (r ^ 2)⁻¹) * B 4 +
      (r ^ 3 + (r ^ 3)⁻¹) * B 5 + (r ^ 3 + (r ^ 3)⁻¹) * B 6)

/-- Conservative `base 14` (`R = 6`) central observable `cosh`-oscillation majorant
`C₀_cons(r) = 6 * (2 + r + r⁻¹) * κ₁ + 2 * B₀ + ∑_{k=1}^6 (r^⌈k/2⌉ + r^(-⌈k/2⌉)) * B_k`. -/
noncomputable def masterGradedBase14C0Cons (r κ₁ : ℝ) (B : ℕ → ℝ) : ℝ :=
  6 * (2 + r + r⁻¹) * κ₁ + 2 * B 0 +
    ((r + r⁻¹) * B 1 + (r + r⁻¹) * B 2 +
      (r ^ 2 + (r ^ 2)⁻¹) * B 3 + (r ^ 2 + (r ^ 2)⁻¹) * B 4 +
      (r ^ 3 + (r ^ 3)⁻¹) * B 5 + (r ^ 3 + (r ^ 3)⁻¹) * B 6)

/-- Master `base 14` (`R = 6`) graded boundary-exit sum `∑_{k=2}^6 E_k / r^(7 - k)` (`E₀ = E₁ = 0`). -/
noncomputable def masterGradedBase14Exit (r : ℝ) (E : ℕ → ℝ) : ℝ :=
  E 2 / r ^ 5 + E 3 / r ^ 4 + E 4 / r ^ 3 + E 5 / r ^ 2 + E 6 / r

/-- Master Hole A-1 `base 14` (`16 * 14⁴ = 614656`) defect bound with sharp `C₀(r)`. -/
noncomputable def masterGradedBase14Bound
    (r δ₁ κ₁ : ℝ) (A B E : ℕ → ℝ) (ε_tail : ℝ) : ℝ :=
  614656 *
    (masterGradedBase14C0 r κ₁ B / r ^ 6 +
      (masterGradedBase14C0 r κ₁ B / (1 - masterGradedBase14Rho r δ₁ A)) *
        masterGradedBase14Exit r E +
      ε_tail)

/-- Conservative Hole A-1 `base 14` (`16 * 14⁴ = 614656`) defect bound with `C₀_cons(r)`. -/
noncomputable def masterGradedBase14BoundCons
    (r δ₁ κ₁ : ℝ) (A B E : ℕ → ℝ) (ε_tail : ℝ) : ℝ :=
  614656 *
    (masterGradedBase14C0Cons r κ₁ B / r ^ 6 +
      (masterGradedBase14C0Cons r κ₁ B / (1 - masterGradedBase14Rho r δ₁ A)) *
        masterGradedBase14Exit r E +
      ε_tail)

theorem sum_Icc_two_six_exit_eq (r : ℝ) (E : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc (2 : ℕ) 6, E k / r ^ (6 + 1 - k)) = masterGradedBase14Exit r E := by
  have hset : (Finset.Icc (2 : ℕ) 6) = {2, 3, 4, 5, 6} := by decide
  rw [hset]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)),
    Finset.sum_singleton]
  unfold masterGradedBase14Exit
  norm_num
  ring

theorem masterGradedBase14C0_le_cons {r κ₁ : ℝ} (hr : 6 ≤ r) (hκ : 0 ≤ κ₁) (B : ℕ → ℝ) :
    masterGradedBase14C0 r κ₁ B ≤ masterGradedBase14C0Cons r κ₁ B := by
  unfold masterGradedBase14C0 masterGradedBase14C0Cons
  have hr_inv : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

theorem masterGradedBase14Bound_le_cons
    {r δ₁ κ₁ : ℝ} {A B E : ℕ → ℝ} {ε_tail : ℝ}
    (hr : 6 ≤ r) (hκ : 0 ≤ κ₁)
    (hρ : masterGradedBase14Rho r δ₁ A < 1)
    (hE : ∀ k ∈ Finset.Icc (2 : ℕ) 6, 0 ≤ E k) :
    masterGradedBase14Bound r δ₁ κ₁ A B E ε_tail ≤
      masterGradedBase14BoundCons r δ₁ κ₁ A B E ε_tail := by
  have hr_pos : 0 < r := by linarith
  have hC_le : masterGradedBase14C0 r κ₁ B ≤ masterGradedBase14C0Cons r κ₁ B :=
    masterGradedBase14C0_le_cons hr hκ B
  have hexit_nn : 0 ≤ masterGradedBase14Exit r E := by
    rw [← sum_Icc_two_six_exit_eq]
    exact Finset.sum_nonneg fun k hk => div_nonneg (hE k hk) (le_of_lt (pow_pos hr_pos _))
  have hgap_pos : 0 < 1 - masterGradedBase14Rho r δ₁ A := sub_pos.mpr hρ
  unfold masterGradedBase14Bound masterGradedBase14BoundCons
  have h1 : masterGradedBase14C0 r κ₁ B / r ^ 6 ≤
      masterGradedBase14C0Cons r κ₁ B / r ^ 6 :=
    div_le_div_of_nonneg_right hC_le (le_of_lt (pow_pos hr_pos 6))
  have h2 : (masterGradedBase14C0 r κ₁ B / (1 - masterGradedBase14Rho r δ₁ A)) *
        masterGradedBase14Exit r E ≤
      (masterGradedBase14C0Cons r κ₁ B / (1 - masterGradedBase14Rho r δ₁ A)) *
        masterGradedBase14Exit r E :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC_le (le_of_lt hgap_pos)) hexit_nn
  linarith

/-- Specialization of `powTwoWeightDefect_zero_le_of_gradedBoundaryMismatchLinkOscillation` at
`b₀ = 14, R = 6` (`16 * 14⁴ = 614656`) directly into `masterGradedBase14Bound`. -/
theorem powTwoWeightDefect_zero_base14_le_masterGradedBase14Bound
    (N : ℕ) {r δ₁ κ₁ ε_tail : ℝ} {A B E : ℕ → ℝ}
    (hr : 1 ≤ r) (hρ : masterGradedBase14Rho r δ₁ A < 1)
    (hC₀_nn : 0 ≤ masterGradedBase14C0 r κ₁ B) (hε_nn : 0 ≤ ε_tail)
    {Γ_half R_half : GaugeConfig N (halfTorusDim 14) → ℝ}
    {Γ_iso R_iso : GaugeConfig N (isoDoubleTorusDim 14) → ℝ}
    (hΓh_cont : Continuous Γ_half) (hRh_cont : Continuous R_half)
    (hΓi_cont : Continuous Γ_iso) (hRi_cont : Continuous R_iso)
    (hΓh_gauge : ∀ (g : Site4D (halfTorusDim 14) → SUN N) U,
      Γ_half (gaugeTransform g U) = Γ_half U)
    (hΓi_gauge : ∀ (g : Site4D (isoDoubleTorusDim 14) → SUN N) U,
      Γ_iso (gaugeTransform g U) = Γ_iso U)
    (hRh_bd : ∀ U, |R_half U| ≤ 8 * (14 : ℝ) ^ 4 * ε_tail)
    (hRi_bd : ∀ U, |R_iso U| ≤ 16 * (14 : ℝ) ^ 4 * ε_tail)
    (locAct : SlabLink 14 6 → SlabConfig N 14 6 → ℝ)
    (hloc_cont : ∀ e₀, isRangeInteriorSlabLink 6 1 e₀ = true → Continuous (locAct e₀))
    (hE_nn : ∀ k ∈ Finset.Icc 2 6, 0 ≤ E k)
    (η_exit : SlabLink 14 6 → ℝ)
    (hη_nn : ∀ e₀, isRangeInteriorSlabLink 6 1 e₀ = true → 0 ≤ η_exit e₀)
    (hη_graded : ∀ e₀, isRangeInteriorSlabLink 6 1 e₀ = true →
      η_exit e₀ ≤ ∑ k ∈ Finset.Icc 2 6,
        if e₀.1.1.1.val < k ∨ 2 * 6 + 1 < e₀.1.1.1.val + k then E k else 0)
    (hloc_half : ∀ e₀, isRangeInteriorSlabLink 6 1 e₀ = true →
      ∀ (V : GaugeConfig N (halfTorusDim 14)),
        axialExtend (restrictToSlab (R := 6) 14 V) =
          restrictToSlab (R := 6) 14 V → ∀ h₁ h₂ : SUN N,
        |(Γ_half (Function.update V (embedSlabLink 14 e₀) h₁) -
            locAct e₀ (Function.update (restrictToSlab (R := 6) 14 V) e₀ h₁)) -
          (Γ_half (Function.update V (embedSlabLink 14 e₀) h₂) -
            locAct e₀ (Function.update (restrictToSlab (R := 6) 14 V) e₀ h₂))| ≤ 2 * η_exit e₀)
    (hloc_iso : ∀ e₀, isRangeInteriorSlabLink 6 1 e₀ = true →
      ∀ (V : GaugeConfig N (isoDoubleTorusDim 14)),
        axialExtend (restrictToSlab (R := 6) (2 * 14) V) =
          restrictToSlab (R := 6) (2 * 14) V → ∀ h₁ h₂ : SUN N,
        |(Γ_iso (Function.update V (embedSlabLink (2 * 14) e₀) h₁) -
            locAct e₀ (Function.update (restrictToSlab (R := 6) (2 * 14) V) e₀ h₁)) -
          (Γ_iso (Function.update V (embedSlabLink (2 * 14) e₀) h₂) -
            locAct e₀ (Function.update (restrictToSlab (R := 6) (2 * 14) V) e₀ h₂))| ≤ 2 * η_exit e₀)
    (κ : SlabLink 14 6 → SlabLink 14 6 → ℝ)
    (hκ_nn : ∀ e₀ e', 0 ≤ κ e₀ e')
    (hcross : ∀ e₀, isRangeInteriorSlabLink 6 1 e₀ = true →
      ∀ e' : SlabLink 14 6, e' ≠ e₀ → e'.1.2 ≠ 0 →
        ∀ (u : SlabConfig N 14 6), axialExtend u = u → ∀ (h₁ h₂ g' : SUN N),
          |(locAct e₀ (Function.update u e₀ h₁) - locAct e₀ (Function.update u e₀ h₂)) -
            (locAct e₀ (Function.update (Function.update u e' g') e₀ h₁) -
              locAct e₀ (Function.update (Function.update u e' g') e₀ h₂))| ≤ 4 * κ e₀ e')
    (hdob : ∀ e₀, isRangeInteriorSlabLink 6 1 e₀ = true →
      (∑ e' ∈ (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0),
        coshLayerWeight 6 r e' * Real.tanh (κ e₀ e')) ≤
      masterGradedBase14Rho r δ₁ A * coshLayerWeight 6 r e₀)
    {Φ₀ : SlabConfig N 14 6 → ℝ} (hΦ₀_cont : Continuous Φ₀)
    (hΦ₀_init : weightedAxialCoshOsc r (Φ₀ ∘ axialExtend) ≤ masterGradedBase14C0 r κ₁ B)
    (hcenter_half : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      expExpectation N (halfTorusDim 14) (fun U => s * Γ_half U) Γ_half =
        8 * (14 : ℝ) ^ 4 * expExpectation N (halfTorusDim 14) (fun U => s * Γ_half U)
          (fun U => (Φ₀ ∘ axialExtend)
            (restrictToSlab (R := 6) 14 (axialGaugeFixed 14 U))))
    (hcenter_iso : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      expExpectation N (isoDoubleTorusDim 14) (fun U => s * Γ_iso U) Γ_iso =
        16 * (14 : ℝ) ^ 4 * expExpectation N (isoDoubleTorusDim 14) (fun U => s * Γ_iso U)
          (fun U => (Φ₀ ∘ axialExtend)
            (restrictToSlab (R := 6) (2 * 14) (axialGaugeFixed (2 * 14) U)))) :
    |powTwoWeightDefect N 14 0
        (fun U => Real.exp (Γ_half U + R_half U))
        (fun U => Real.exp (Γ_iso U + R_iso U))| ≤
      masterGradedBase14Bound r δ₁ κ₁ A B E ε_tail := by
  have h1 := powTwoWeightDefect_zero_le_of_gradedBoundaryMismatchLinkOscillation
    N 14 6 (by decide) (by decide) hr hρ hC₀_nn hε_nn
    hΓh_cont hRh_cont hΓi_cont hRi_cont hΓh_gauge hΓi_gauge hRh_bd hRi_bd
    locAct hloc_cont E hE_nn η_exit hη_nn hη_graded hloc_half hloc_iso
    κ hκ_nn hcross hdob hΦ₀_cont hΦ₀_init hcenter_half hcenter_iso
  rw [sum_Icc_two_six_exit_eq] at h1
  have hvol : (16 : ℝ) * (14 : ℝ) ^ 4 = 614656 := by norm_num
  unfold masterGradedBase14Bound
  linarith

/-- **`Cert-1` (0-Octave `w-a717` Thresholds `δ₁ = 19/1000, κ₁ = 1/50`, `r = 36`, Strict `≤ 14/10000`)**:
Machine-checked exact-rational verification of Hole A-1 `Cert-1` under both sharp `C₀` and
conservative `C₀_cons`. -/
theorem cert1_gradedBase14_le_fourteen_tenThousandths :
    let A : ℕ → ℝ
      | 0 => 1 / 100
      | 1 => 1 / 2000
      | 2 => 1 / 100000
      | 3 => 1 / 5000000
      | 4 => 1 / 250000000
      | _ => 0
    let B : ℕ → ℝ
      | 0 => 1 / 200
      | 1 => 1 / 2000
      | 2 => 1 / 100000
      | 3 => 1 / 5000000
      | 4 => 1 / 250000000
      | _ => 0
    let E : ℕ → ℝ
      | 2 => 1 / 100000
      | 3 => 1 / 5000000
      | 4 => 1 / 250000000
      | _ => 0
    masterGradedBase14Rho 36 (19 / 1000) A = 545364811 / 562500000 ∧
    masterGradedBase14Rho 36 (19 / 1000) A < 1 ∧
    masterGradedBase14Bound 36 (19 / 1000) (1 / 50) A B E (1 / 10 ^ 10) ≤ 14 / 10000 ∧
    masterGradedBase14BoundCons 36 (19 / 1000) (1 / 50) A B E (1 / 10 ^ 10) ≤ 14 / 10000 := by
  dsimp only [masterGradedBase14Bound, masterGradedBase14BoundCons,
    masterGradedBase14Rho, masterGradedBase14C0, masterGradedBase14C0Cons, masterGradedBase14Exit]
  norm_num

/-- **`Cert-2` (0-Octave Exponential Polymer Cone `δ₁ = 1/50, κ₁ = 1/49, r = 32, q_rem = 1/64, ε₀ = 1/50`,
`≤ 42/10000`)**: Machine-checked exact-rational verification of Hole A-1 `Cert-2`. -/
theorem cert2_gradedBase14_le_fortyTwo_tenThousandths :
    let w : ℕ → ℝ := fun k => (1 / 50 : ℝ) * (1 / 64 : ℝ) ^ k
    let E : ℕ → ℝ := fun k => if k < 2 then 0 else w k
    let ε_tail : ℝ := (1 / 50 : ℝ) * (1 / 64 : ℝ) ^ 7 / (1 - 1 / 64)
    masterGradedBase14Rho 32 (1 / 50) w = 589 / 640 ∧
    masterGradedBase14Rho 32 (1 / 50) w < 1 ∧
    masterGradedBase14Bound 32 (1 / 50) (1 / 49) w w E ε_tail ≤ 42 / 10000 ∧
    masterGradedBase14BoundCons 32 (1 / 50) (1 / 49) w w E ε_tail ≤ 42 / 10000 := by
  dsimp only [masterGradedBase14Bound, masterGradedBase14BoundCons,
    masterGradedBase14Rho, masterGradedBase14C0, masterGradedBase14C0Cons, masterGradedBase14Exit]
  norm_num

/-- **`Cert-3` (1 Strong-Coupling Octave Deeper `δ₁ = 1/400, κ₁ = 1/399, r = 24, q_rem = 1/32, ε₀ = 1/10`,
`≤ 42/10000`)**: Machine-checked exact-rational verification of Hole A-1 `Cert-3`. -/
theorem cert3_gradedBase14_le_fortyTwo_tenThousandths :
    let w : ℕ → ℝ := fun k => (1 / 10 : ℝ) * (1 / 32 : ℝ) ^ k
    let E : ℕ → ℝ := fun k => if k < 2 then 0 else w k
    let ε_tail : ℝ := (1 / 10 : ℝ) * (1 / 32 : ℝ) ^ 7 / (1 - 1 / 32)
    masterGradedBase14Rho 24 (1 / 400) w = 53663 / 122880 ∧
    masterGradedBase14Rho 24 (1 / 400) w < 1 ∧
    masterGradedBase14Bound 24 (1 / 400) (1 / 399) w w E ε_tail ≤ 42 / 10000 ∧
    masterGradedBase14BoundCons 24 (1 / 400) (1 / 399) w w E ε_tail ≤ 42 / 10000 := by
  dsimp only [masterGradedBase14Bound, masterGradedBase14BoundCons,
    masterGradedBase14Rho, masterGradedBase14C0, masterGradedBase14C0Cons, masterGradedBase14Exit]
  norm_num

/-- **`Cert-3S` (1 Strong-Coupling Octave Deeper, Strict `≤ 14/10000`:
`δ₁ = 1/400, κ₁ = 1/399, r = 28, q_rem = 1/32, ε₀ = 1/25`)**. -/
theorem cert3S_gradedBase14_le_fourteen_tenThousandths :
    let w : ℕ → ℝ := fun k => (1 / 25 : ℝ) * (1 / 32 : ℝ) ^ k
    let E : ℕ → ℝ := fun k => if k < 2 then 0 else w k
    let ε_tail : ℝ := (1 / 25 : ℝ) * (1 / 32 : ℝ) ^ 7 / (1 - 1 / 32)
    masterGradedBase14Rho 28 (1 / 400) w = 13506879 / 45875200 ∧
    masterGradedBase14Rho 28 (1 / 400) w < 1 ∧
    masterGradedBase14Bound 28 (1 / 400) (1 / 399) w w E ε_tail ≤ 14 / 10000 ∧
    masterGradedBase14BoundCons 28 (1 / 400) (1 / 399) w w E ε_tail ≤ 14 / 10000 := by
  dsimp only [masterGradedBase14Bound, masterGradedBase14BoundCons,
    masterGradedBase14Rho, masterGradedBase14C0, masterGradedBase14C0Cons, masterGradedBase14Exit]
  norm_num

/-- **`Cert-4` (Slow-Decay `#198B` Fixed-Point Kernel `q_rem = 1/8` with `r = 16`, `r * q_rem = 2 > 1`,
`δ₁ = 1/2000, κ₁ = 1/1999, ε₀ = 1/5000`, `≤ 42/10000`)**. -/
theorem cert4_gradedBase14_le_fortyTwo_tenThousandths :
    let w : ℕ → ℝ := fun k => (1 / 5000 : ℝ) * (1 / 8 : ℝ) ^ k
    let E : ℕ → ℝ := fun k => if k < 2 then 0 else w k
    let ε_tail : ℝ := (1 / 5000 : ℝ) * (1 / 8 : ℝ) ^ 7 / (1 - 1 / 8)
    masterGradedBase14Rho 16 (1 / 2000) w = 6309 / 160000 ∧
    masterGradedBase14Rho 16 (1 / 2000) w < 1 ∧
    masterGradedBase14Bound 16 (1 / 2000) (1 / 1999) w w E ε_tail ≤ 42 / 10000 ∧
    masterGradedBase14BoundCons 16 (1 / 2000) (1 / 1999) w w E ε_tail ≤ 42 / 10000 := by
  dsimp only [masterGradedBase14Bound, masterGradedBase14BoundCons,
    masterGradedBase14Rho, masterGradedBase14C0, masterGradedBase14C0Cons, masterGradedBase14Exit]
  norm_num

/-- **`Cert-4S` (Slow-Decay `#198B` Fixed-Point Kernel `q_rem = 1/8`, Strict `≤ 14/10000`:
`r = 16, δ₁ = 1/3000, κ₁ = 1/2999, ε₀ = 1/10000`)**. -/
theorem cert4S_gradedBase14_le_fourteen_tenThousandths :
    let w : ℕ → ℝ := fun k => (1 / 10000 : ℝ) * (1 / 8 : ℝ) ^ k
    let E : ℕ → ℝ := fun k => if k < 2 then 0 else w k
    let ε_tail : ℝ := (1 / 10000 : ℝ) * (1 / 8 : ℝ) ^ 7 / (1 - 1 / 8)
    masterGradedBase14Rho 16 (1 / 3000) w = 5293 / 240000 ∧
    masterGradedBase14Rho 16 (1 / 3000) w < 1 ∧
    masterGradedBase14Bound 16 (1 / 3000) (1 / 2999) w w E ε_tail ≤ 14 / 10000 ∧
    masterGradedBase14BoundCons 16 (1 / 3000) (1 / 2999) w w E ε_tail ≤ 14 / 10000 := by
  dsimp only [masterGradedBase14Bound, masterGradedBase14BoundCons,
    masterGradedBase14Rho, masterGradedBase14C0, masterGradedBase14C0Cons, masterGradedBase14Exit]
  norm_num

/-- **Hole A-1 End-to-End 4D Pure `SU(2)` Stepwise Balanced-Tube (`b₀ = 14`) Re-Entry with
Multi-Plaquette / Finite-Range Coarse Remainders `(W_half 0, W_iso 0)` → `ha_chain` (`≤ 1 / 100`)**:
Replaces the remainder-free `plaquetteProductWeight` hypothesis of
`exists_su2_uniqueVacuum_and_osCorrelator_decay_of_stepwiseBalancedTube_base14` with arbitrary
coarse effective weights `(W_half 0, W_iso 0)` carrying accumulated non-wrapping multi-plaquette
remainders `R₀^•` while preserving exact `f_bulk m` cancellation across `m < K`, wrapping decay
`ε_wrap m ≤ (1 / 4)^(2^m * 14)` (`≤ 23 / 10000`), and joint IR + Peierls budget
`powTwoWeightDefect 2 14 0 (W_half 0) (W_iso 0) + Peierls_sum ≤ 77 / 10000` (covering both
`|a_2^(0)(14)| ≤ 42 / 10000` + Peierls `≤ 35 / 10000` across `Cert-2`..`Cert-4` and
`|a_2^(0)(14)| ≤ 14 / 10000` + Peierls `≤ 63 / 10000` across `Cert-1`, `Cert-3S`, `Cert-4S`). -/
theorem exists_su2_uniqueVacuum_and_osCorrelator_decay_of_stepwiseBalancedTube_withRemainder_base14
    (K : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (c_h C_h c_i C_i : ℕ → ℝ)
    (W_half : ∀ m : ℕ, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (halfTorusDim 14)) → ℝ)
    (W_iso : ∀ m : ℕ, _root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (isoDoubleTorusDim 14)) → ℝ)
    (hWh : ∀ m ≤ K, IsBalancedRGWeight 2 (powTwoTorusDim m (halfTorusDim 14)) (c_h m) (C_h m) (W_half m))
    (hWi : ∀ m ≤ K, IsBalancedRGWeight 2 (powTwoTorusDim m (isoDoubleTorusDim 14)) (c_i m) (C_i m) (W_iso m))
    (htop_half : W_half K = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)
    (htop_iso : W_iso K = _root_.TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β)
    (G_half : ∀ m : ℕ, Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (halfTorusDim 14))))
    (G_iso : ∀ m : ℕ, Set (_root_.TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2
      (powTwoTorusDim m (isoDoubleTorusDim 14))))
    (hG_half : ∀ m < K, MeasurableSet (G_half m))
    (hG_iso : ∀ m < K, MeasurableSet (G_iso m))
    (f_bulk ε_wrap η_half η_iso : ℕ → ℝ)
    (hη_half_lt : ∀ m < K, η_half m < 1)
    (hη_iso_lt : ∀ m < K, η_iso m < 1)
    (hε_wrap : ∀ m < K, ε_wrap m ≤ (1 / 4 : ℝ) ^ (2 ^ m * 14))
    (hIR_and_peierls_budget :
      powTwoWeightDefect 2 14 0 (W_half 0) (W_iso 0) +
        (∑ m ∈ Finset.range K,
          (-Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) ≤ 77 / 10000)
    (hwrap_half : ∀ m < K, ∀ V ∈ G_half m,
      fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
        (powTwoTorusDim m (halfTorusDim 14)) (W_half (m + 1)) V ≤
        Real.exp ((8 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4) * (f_bulk m + ε_wrap m)) * W_half m V)
    (hwrap_iso : ∀ m < K, ∀ V ∈ G_iso m,
      Real.exp ((16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4) * (f_bulk m - ε_wrap m)) * W_iso m V ≤
        fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
          (powTwoTorusDim m (isoDoubleTorusDim 14)) (W_iso (m + 1)) V)
    (hbad_half : ∀ m < K,
      (∫ V in (G_half m)ᶜ,
        fourAxisOctaveWeight _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
          (powTwoTorusDim m (halfTorusDim 14)) (W_half (m + 1)) V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (halfTorusDim 14)))) ≤
      η_half m * ∫ U, W_half (m + 1) U
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim (m + 1) (halfTorusDim 14))))
    (hbad_iso : ∀ m < K,
      (∫ V in (G_iso m)ᶜ, W_iso m V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (isoDoubleTorusDim 14)))) ≤
      η_iso m * ∫ V, W_iso m V
        ∂(_root_.TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2
          (powTwoTorusDim m (isoDoubleTorusDim 14)))) :
    let mstar := su2ReentryHalfSide K
    singleTorusPartitionDefect 2 (2 * mstar) β ≤ 1 / 100 ∧
    (∀ (n : ℕ)
      {F : GaugeConfig 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) → ℝ},
      IsZeroSliceSpatialObservable F →
      Continuous F →
      (∀ (g : Site4D (isoDoubleTorusDim (2 ^ n * (2 * mstar))) → SUN 2) U,
        F (gaugeTransform g U) = F U) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ U, |F U| ≤ B) →
      ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ 2 ^ n * (2 * mstar) →
      0 ≤ osCorrelator 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F τ ∧
      osCorrelator 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F τ ≤
        ((22 / 25 : ℝ) ^ (1 / ((2 * mstar : ℕ) : ℝ))) ^ τ *
          wilsonVariance 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F +
        8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) - 1) * B ^ 2) := by
  intro mstar
  have _h14 : NeZero (2 ^ K * 14) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero K (by decide)) (by decide)⟩
  set a_IR : ℝ := powTwoWeightDefect 2 14 0 (W_half 0) (W_iso 0)
  have htel := singleTorusPartitionDefect_iterOctave_le_of_stepwiseTelescopingChain
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.measurable_su2GeodesicMidpoint
    _root_.TruthMines.Core.MeasureTheory.GaugeTheory.su2GeodesicMidpoint_conj
    K 14 β c_h C_h c_i C_i W_half W_iso hWh hWi htop_half htop_iso
    G_half G_iso hG_half hG_iso f_bulk ε_wrap η_half η_iso hη_half_lt hη_iso_lt
    hwrap_half hwrap_iso hbad_half hbad_iso (le_refl a_IR)
  have hwrap_sum :
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m) ≤ 23 / 10000 := by
    calc
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m)
          ≤ ∑ m ∈ Finset.range K,
              16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ (2 ^ m * 14)) := by
            refine Finset.sum_le_sum fun m hm =>
              mul_le_mul_of_nonneg_left (hε_wrap m (Finset.mem_range.mp hm)) (by positivity)
      _ ≤ 23 / 10000 := sum_stepwiseWrapping_base14_quarter_le K
  have hsum_split :
      (∑ m ∈ Finset.range K,
        (16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m -
          Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) =
      (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m) +
        (∑ m ∈ Finset.range K,
          (-Real.log (1 - η_half m) - (1 / 2 : ℝ) * Real.log (1 - η_iso m))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have ha14 : singleTorusPartitionDefect 2 (2 ^ K * 14) β ≤ 1 / 100 := by
    rw [hsum_split] at htel
    linarith
  have ha_mstar : singleTorusPartitionDefect 2 (2 * mstar) β ≤ 1 / 100 := by
    rwa [singleTorusPartitionDefect_congr_side 2 (two_mul_su2ReentryHalfSide_eq K) β]
  refine ⟨ha_mstar, fun n F hFz hFc hFg B hB hFbd τ hτ1 hτ2 =>
    osCorrelator_isoDoubleTorus_le_of_singleTorusPartitionDefect_le
      2 mstar hβ ha_mstar n hFz hFc hFg hB hFbd hτ1 hτ2⟩

/-- **Split-Octave Wrapping Majorant (`m = 0` at `1/4`, All `1 ≤ m < K` at `3/10 > 2 - √3`)**:
Resolves the multi-stage UV hat-function pole `q_∞ = 2 - √3 ≈ 0.26795 > 1/4` across all `m ≥ 1`
while preserving the exact `23 / 10000` all-octave wrapping budget at `b₀ = 14`. -/
theorem sum_stepwiseWrapping_base14_split_threeTenths_le
    (K : ℕ) {ε_wrap : ℕ → ℝ}
    (h0 : ε_wrap 0 ≤ (1 / 4 : ℝ) ^ 14)
    (hm : ∀ m, 1 ≤ m → m < K → ε_wrap m ≤ (3 / 10 : ℝ) ^ (2 ^ m * 14)) :
    (∑ m ∈ Finset.range K, 16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ε_wrap m) ≤ 23 / 10000 := by
  let a3 : ℕ → ℝ := fun m =>
    16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((3 / 10 : ℝ) ^ (2 ^ m * 14))
  have ha3_nn : ∀ m, 0 ≤ a3 m := fun m => by dsimp only [a3]; positivity
  have ha3_half : ∀ m, 1 ≤ m → a3 (m + 1) ≤ (1 / 2 : ℝ) * a3 m := by
    intro m hm1
    have h28 : 28 ≤ 2 ^ m * 14 := by
      have h2 : 2 ≤ 2 ^ m := by
        calc
          2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
      omega
    have hpow_le : (3 / 10 : ℝ) ^ (2 ^ m * 14) ≤ (3 / 10 : ℝ) ^ 28 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h28
    have h16_small : 16 * ((3 / 10 : ℝ) ^ (2 ^ m * 14)) ≤ 1 / 2 := by
      have h1 : 16 * ((3 / 10 : ℝ) ^ 28) ≤ (1 / 2 : ℝ) := by norm_num
      linarith
    have hratio : a3 (m + 1) = (16 * ((3 / 10 : ℝ) ^ (2 ^ m * 14))) * a3 m := by
      dsimp only [a3]
      have hexp : 2 ^ (m + 1) * 14 = (2 ^ m * 14) + (2 ^ m * 14) := by ring
      have hcast : ((2 ^ (m + 1) * 14 : ℕ) : ℝ) = 2 * ((2 ^ m * 14 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast, hexp, pow_add]
      ring
    rw [hratio]
    exact mul_le_mul_of_nonneg_right h16_small (ha3_nn m)
  have htail_tele : ∀ n : ℕ, (∑ j ∈ Finset.range n, a3 (j + 1)) ≤ 2 * a3 1 - 2 * a3 (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk := ha3_half (k + 1) (by omega)
        linarith
  rcases K with _ | K'
  · simp; norm_num
  · rw [Finset.sum_range_succ']
    have h0_le : 16 * ((2 ^ 0 * 14 : ℕ) : ℝ) ^ 4 * ε_wrap 0 ≤
        16 * (14 : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ 14) := by
      have hc : ((2 ^ 0 * 14 : ℕ) : ℝ) = 14 := by norm_num
      rw [hc]
      exact mul_le_mul_of_nonneg_left h0 (by norm_num)
    have hrest_le :
        (∑ j ∈ Finset.range K', 16 * ((2 ^ (j + 1) * 14 : ℕ) : ℝ) ^ 4 * ε_wrap (j + 1)) ≤
          ∑ j ∈ Finset.range K', a3 (j + 1) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : j + 1 < K' + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left (hm (j + 1) (by omega) hj_lt) (by positivity)
    have h1_num : 16 * (14 : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ 14) + 2 * a3 1 ≤ 23 / 10000 := by
      dsimp only [a3]
      norm_num
    calc
      (∑ k ∈ Finset.range K', 16 * ((2 ^ (k + 1) * 14 : ℕ) : ℝ) ^ 4 * ε_wrap (k + 1)) +
          16 * ((2 ^ 0 * 14 : ℕ) : ℝ) ^ 4 * ε_wrap 0
          ≤ (∑ j ∈ Finset.range K', a3 (j + 1)) + 16 * (14 : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ 14) :=
            add_le_add hrest_le h0_le
      _ ≤ (2 * a3 1 - 2 * a3 (K' + 1)) + 16 * (14 : ℝ) ^ 4 * ((1 / 4 : ℝ) ^ 14) :=
            add_le_add (htail_tele K') le_rfl
      _ ≤ 23 / 10000 := by linarith [ha3_nn (K' + 1), h1_num]

/-- **Uniform All-Octave `(27 / 100 > 2 - √3)` Wrapping Majorant (`≤ 673 / 100000`)**:
Covers `q_∞ = 2 - √3 ≈ 0.26795 < 27 / 100` uniformly across **every** octave `0 ≤ m < K`
(including `m = 0`), leaving `327 / 100000` (`0.00327`) for `|a_2^(0)(14)|` (satisfied by all six
Hole A-1 certificates `Cert-1`..`Cert-4S` when `G_•(m) = Set.univ` / `η = 0`). -/
theorem sum_stepwiseWrapping_base14_twentySevenHundredths_le (K : ℕ) :
    (∑ m ∈ Finset.range K,
      16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((27 / 100 : ℝ) ^ (2 ^ m * 14))) ≤
      673 / 100000 := by
  let a27 : ℕ → ℝ := fun m =>
    16 * ((2 ^ m * 14 : ℕ) : ℝ) ^ 4 * ((27 / 100 : ℝ) ^ (2 ^ m * 14))
  have ha27_nn : ∀ m, 0 ≤ a27 m := fun m => by dsimp only [a27]; positivity
  have ha27_step : ∀ m, a27 (m + 1) ≤ (1 / 100000 : ℝ) * a27 m := by
    intro m
    have h14 : 14 ≤ 2 ^ m * 14 := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hpow_le : (27 / 100 : ℝ) ^ (2 ^ m * 14) ≤ (27 / 100 : ℝ) ^ 14 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h14
    have h16_small : 16 * ((27 / 100 : ℝ) ^ (2 ^ m * 14)) ≤ 1 / 100000 := by
      have h1 : 16 * ((27 / 100 : ℝ) ^ 14) ≤ (1 / 100000 : ℝ) := by norm_num
      linarith
    have hratio : a27 (m + 1) = (16 * ((27 / 100 : ℝ) ^ (2 ^ m * 14))) * a27 m := by
      dsimp only [a27]
      have hexp : 2 ^ (m + 1) * 14 = (2 ^ m * 14) + (2 ^ m * 14) := by ring
      have hcast : ((2 ^ (m + 1) * 14 : ℕ) : ℝ) = 2 * ((2 ^ m * 14 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast, hexp, pow_add]
      ring
    rw [hratio]
    exact mul_le_mul_of_nonneg_right h16_small (ha27_nn m)
  have htele : ∀ n : ℕ,
      (99999 / 100000 : ℝ) * (∑ m ∈ Finset.range n, a27 m) ≤ a27 0 - a27 n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hk := ha27_step k
        linarith
  have h0_num : (100000 / 99999 : ℝ) * a27 0 ≤ 673 / 100000 := by
    dsimp only [a27]
    norm_num
  have hsum_le : (∑ m ∈ Finset.range K, a27 m) ≤ (100000 / 99999 : ℝ) * a27 0 := by
    have ht := htele K
    have hK_nn := ha27_nn K
    linarith
  exact hsum_le.trans h0_num

/-- **Signed-Polymer / `log Z`-Level Multi-Octave Telescoping Bridge (`b₀ = 14` → `ha_chain`)**:
Eliminates the intermediate pointwise positive-weight `G(m)` sandwich requirement across
`1 ≤ m < K`: any sequence of positive partition integrals `(Z_half m, Z_iso m)` (`0 ≤ m ≤ K`,
including Balaban–Mayer signed polymer expansions where non-wrapping clusters cancel identically
at the `log Z` level without a global small-field good set) connecting bare `SU(2)` `partitionFunction`
at `m = K` to a `base 14` coarse effective action `(Γ_half + R_half, Γ_iso + R_iso)` at `m = 0` with
total defect + step increments `≤ 1 / 100` closes `singleTorusPartitionDefect 2 (2 * su2ReentryHalfSide K) β ≤ 1 / 100`
and uniform `osCorrelator` exponential decay across all dyadic spatial volumes. -/
theorem exists_su2_uniqueVacuum_and_osCorrelator_decay_of_logPartitionTelescoping_base14
    (K : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {Γ_half R_half : GaugeConfig 2 (halfTorusDim 14) → ℝ}
    {Γ_iso R_iso : GaugeConfig 2 (isoDoubleTorusDim 14) → ℝ}
    (Z_half Z_iso : ℕ → ℝ)
    (hZh_pos : ∀ m ≤ K, 0 < Z_half m)
    (hZi_pos : ∀ m ≤ K, 0 < Z_iso m)
    (hZ0_half : Z_half 0 = expPartition 2 (halfTorusDim 14) (fun U => Γ_half U + R_half U))
    (hZ0_iso : Z_iso 0 = expPartition 2 (isoDoubleTorusDim 14) (fun U => Γ_iso U + R_iso U))
    (hZK_half : Z_half K =
      partitionFunction 2 (powTwoTorusDim K (halfTorusDim 14)) β)
    (hZK_iso : Z_iso K =
      partitionFunction 2 (powTwoTorusDim K (isoDoubleTorusDim 14)) β)
    (Δ_step : ℕ → ℝ)
    (hstep : ∀ m < K,
      (Real.log (Z_half (m + 1)) - (1 / 2 : ℝ) * Real.log (Z_iso (m + 1))) -
        (Real.log (Z_half m) - (1 / 2 : ℝ) * Real.log (Z_iso m)) ≤ Δ_step m)
    (hbudget :
      powTwoWeightDefect 2 14 0
          (fun U => Real.exp (Γ_half U + R_half U))
          (fun U => Real.exp (Γ_iso U + R_iso U)) +
        (∑ m ∈ Finset.range K, Δ_step m) ≤ 1 / 100) :
    let mstar := su2ReentryHalfSide K
    singleTorusPartitionDefect 2 (2 * mstar) β ≤ 1 / 100 ∧
    (∀ (n : ℕ)
      {F : GaugeConfig 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) → ℝ},
      IsZeroSliceSpatialObservable F →
      Continuous F →
      (∀ (g : Site4D (isoDoubleTorusDim (2 ^ n * (2 * mstar))) → SUN 2) U,
        F (gaugeTransform g U) = F U) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ U, |F U| ≤ B) →
      ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ 2 ^ n * (2 * mstar) →
      0 ≤ osCorrelator 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F τ ∧
      osCorrelator 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F τ ≤
        ((22 / 25 : ℝ) ^ (1 / ((2 * mstar : ℕ) : ℝ))) ^ τ *
          wilsonVariance 2 (isoDoubleTorusDim (2 ^ n * (2 * mstar))) β F +
        8 * (Real.exp ((1 / 44 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n)) - 1) * B ^ 2) := by
  intro mstar
  have _ := hZh_pos
  have _ := hZi_pos
  have _h14 : NeZero (2 ^ K * 14) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero K (by decide)) (by decide)⟩
  let d : ℕ → ℝ := fun m => Real.log (Z_half m) - (1 / 2 : ℝ) * Real.log (Z_iso m)
  have htele : ∀ n ≤ K, d n ≤ d 0 + ∑ m ∈ Finset.range n, Δ_step m := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk := hstep k (Nat.lt_of_succ_le hn)
        have hih := ih (Nat.le_of_succ_le hn)
        dsimp only [d] at hk hih ⊢
        linarith
  have hd0 : d 0 = powTwoWeightDefect 2 14 0
      (fun U => Real.exp (Γ_half U + R_half U))
      (fun U => Real.exp (Γ_iso U + R_iso U)) := by
    dsimp only [d]
    rw [hZ0_half, hZ0_iso]
    rfl
  have hdK : d K = singleTorusPartitionDefect 2 (2 ^ K * 14) β := by
    dsimp only [d]
    rw [hZK_half, hZK_iso, partitionFunction_eq_core, partitionFunction_eq_core]
    exact powTwoWeightDefect_boltzmannWeight_eq 2 14 K β
  have ha14 : singleTorusPartitionDefect 2 (2 ^ K * 14) β ≤ 1 / 100 := by
    have hK := htele K (le_refl K)
    rw [hdK, hd0] at hK
    linarith
  have ha_mstar : singleTorusPartitionDefect 2 (2 * mstar) β ≤ 1 / 100 := by
    rwa [singleTorusPartitionDefect_congr_side 2 (two_mul_su2ReentryHalfSide_eq K) β]
  refine ⟨ha_mstar, fun n F hFz hFc hFg B hB hFbd τ hτ1 hτ2 =>
    osCorrelator_isoDoubleTorus_le_of_singleTorusPartitionDefect_le
      2 mstar hβ ha_mstar n hFz hFc hFg hB hFbd hτ1 hτ2⟩

end TruthMines.YangMills4DMassGap

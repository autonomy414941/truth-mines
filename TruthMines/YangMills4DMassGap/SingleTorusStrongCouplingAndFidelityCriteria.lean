module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.YangMills4DMassGap.PlaquetteIncidence
public import TruthMines.YangMills4DMassGap.SingleTorusPartitionDefectAndHolonomyContraction

/-!
# Single-Torus Strong-Coupling Exponential Decay & Two-Cut Fidelity / Quarter-Cut `χ²` Criteria

Unconditional positive-coupling strong-coupling exponential decay of the 4D `SU(N)` single-torus
partition-function defect `a_N(b; β) = singleTorusPartitionDefect N b β` and machine-checked
operator/information-theoretic single-torus criteria:

1. **Sharp `tanh β` Single-Staple Boltzmann-Ratio Perturbation & Subadditivity**:
   - `abs_boltzmannWeightedAvg_sub_le_tanh`: for any finite measure `μ` and strictly positive
     continuous densities `w₁, w₂` on a compact space satisfying `e^{-2β} w₂ ≤ w₁ ≤ e^{2β} w₂`,
     `|(∫ g w₁ / ∫ w₁) - (∫ g w₂ / ∫ w₂)| ≤ tanh(β) * (M - m)` whenever `m ≤ g ≤ M`;
   - `tanh_natMul_le`: `tanh(m * β) ≤ m * tanh(β)` for all `m : ℕ` and `0 ≤ β`.
2. **Exact 4D Lattice Site-Translation Invariance & `6`-Orientation `avgPlaquetteTrace` Formula**:
   - `wilsonExpectation_pullSiteTranslate`: exact invariance of `wilsonExpectation N L β` under
     4D torus site translations `x ↦ x + a`;
   - `avgPlaquetteTrace_eq_avg_six_orientations`: reduces `avgPlaquetteTrace N L β` identically to
     the arithmetic mean of the `6` oriented plaquettes rooted at any chosen site `x₀ : Site4D L`.
3. **Unconditional Positive-Coupling Exponential Decay of `a_N(b; β)` (`0 ≤ β < artanh(1/18)`)**:
   - Via temporal-slab local isomorphism between `halfTorusDim b = (b, 2b, 2b, 2b)` and
     `isoDoubleTorusDim b = (2b, 2b, 2b, 2b)` combined with Föllmer–Dobrushin weighted oscillation
     contraction on `configHaar`:
     `|avgPlaquetteTrace N (halfTorusDim b) β - avgPlaquetteTrace N (isoDoubleTorusDim b) β| ≤
       8 * (18 * tanh β) ^ (b / 2 - 2)` and
     `|singleTorusPartitionDefect N b β| ≤ 384 * b⁴ * β * (18 * tanh β) ^ (b / 2 - 2) → 0`.
4. **Quarter-Cut Isotropic `χ² ≥ tanh a` Criterion, Opposite-Cut Bhattacharyya / TV Bounds, &
   Circular `χ²` Trace Convexity**:
   - `quarterCut_chiSq_ge_tanh_partitionDefect` & `partitionDefect_lt_one_hundredth_of_quarterCut_chiSq_le`;
   - `oppositeCut_partitionDefect_le_neg_two_log_bhattacharyya` &
     `oppositeCut_partitionDefect_lt_one_hundredth_of_tv_le`;
   - `circularChiSq_symm`, `convexOn_circularChiSq`, & `circularChiSq_antitoneOn_Iic`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Sharp `tanh β` Single-Staple Boltzmann-Ratio Perturbation Inequality -/

/-- Exact algebraic ratio inequality underlying the sharp `tanh β` Dobrushin oscillation bound:
if `0 ≤ p, q, r, s`, `0 < p + q`, `0 < r + s`, `e^{-2β} r ≤ p ≤ e^{2β} r`, and
`e^{-2β} s ≤ q ≤ e^{2β} s` (`0 ≤ β`), then `|p / (p + q) - r / (r + s)| ≤ tanh β`. -/
theorem abs_ratio_sub_le_tanh_of_exp_bounds {β p q r s : ℝ} (hβ : 0 ≤ β)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hpq : 0 < p + q) (hrs : 0 < r + s)
    (hpr_lo : Real.exp (-2 * β) * r ≤ p) (hpr_hi : p ≤ Real.exp (2 * β) * r)
    (hqs_lo : Real.exp (-2 * β) * s ≤ q) (hqs_hi : q ≤ Real.exp (2 * β) * s) :
    |p / (p + q) - r / (r + s)| ≤ Real.tanh β := by
  have he_pos : 0 < Real.exp β := Real.exp_pos β
  have hem_pos : 0 < Real.exp (-β) := Real.exp_pos (-β)
  have he2_pos : 0 < Real.exp (2 * β) := Real.exp_pos (2 * β)
  have hem2_pos : 0 < Real.exp (-2 * β) := Real.exp_pos (-2 * β)
  have he2_ge_one : 1 ≤ Real.exp (2 * β) := Real.one_le_exp (by linarith)
  have he_inv : Real.exp β * Real.exp (-β) = 1 := by
    rw [← Real.exp_add]; simp
  have he2_sq : Real.exp (2 * β) = Real.exp β * Real.exp β := by
    rw [← Real.exp_add]; ring_nf
  have hem2_sq : Real.exp (-2 * β) = Real.exp (-β) * Real.exp (-β) := by
    rw [← Real.exp_add]; ring_nf
  have htanh_eq : Real.tanh β =
      (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [ne_of_gt (add_pos he_pos hem_pos)]
  -- Helper proving the one-sided bound `(p s - q r) / ((p + q)(r + s)) ≤ tanh β`
  have hone : ∀ {p' q' r' s' : ℝ}, 0 ≤ p' → 0 ≤ s' →
      0 < p' + q' → 0 < r' + s' →
      p' ≤ Real.exp (2 * β) * r' → s' ≤ Real.exp (2 * β) * q' →
      (p' * s' - q' * r') / ((p' + q') * (r' + s')) ≤ Real.tanh β := by
    intro p' q' r' s' hp' hs' hpq' hrs' h1 h2
    rw [htanh_eq, div_le_div_iff₀ (mul_pos hpq' hrs') (add_pos he_pos hem_pos)]
    set e : ℝ := Real.exp β
    have he_ne : e ≠ 0 := ne_of_gt he_pos
    have hneg1 : Real.exp (-β) = e⁻¹ := Real.exp_neg β
    have hpos2 : Real.exp (2 * β) = e ^ 2 := by
      dsimp only [e]; rw [he2_sq]; ring
    have hneg2 : Real.exp (-2 * β) = (e ^ 2)⁻¹ := by
      rw [show -2 * β = -(2 * β) by ring, Real.exp_neg, hpos2]
    obtain ⟨d1, hd1, hr_eq⟩ : ∃ d1 : ℝ, 0 ≤ d1 ∧ r' = (e ^ 2)⁻¹ * (p' + d1) := by
      refine ⟨e ^ 2 * r' - p', sub_nonneg.mpr (hpos2 ▸ h1), ?_⟩
      field_simp [he_ne]; ring
    obtain ⟨d2, hd2, hq_eq⟩ : ∃ d2 : ℝ, 0 ≤ d2 ∧ q' = (e ^ 2)⁻¹ * (s' + d2) := by
      refine ⟨e ^ 2 * q' - s', sub_nonneg.mpr (hpos2 ▸ h2), ?_⟩
      field_simp [he_ne]; ring
    suffices hdiff : 0 ≤ e ^ 3 *
        ((p' + q') * (r' + s') * (e - e⁻¹) - (p' * s' - q' * r') * (e + e⁻¹)) by
      rw [hneg1]
      have hpos3 : 0 < e ^ 3 := pow_pos he_pos 3
      nlinarith [(mul_nonneg_iff_of_pos_left hpos3).mp hdiff]
    have hid : e ^ 3 *
        ((p' + q') * (r' + s') * (e - e⁻¹) - (p' * s' - q' * r') * (e + e⁻¹)) =
        (e ^ 2 - 1) * (p' - s') ^ 2 +
          (e ^ 2 - 1) * (p' * d1 + s' * d2) +
          2 * (p' * d2 + s' * d1 + d1 * d2) := by
      rw [hr_eq, hq_eq]
      field_simp [he_ne]
      ring
    rw [hid]
    have hsub2 : 0 ≤ e ^ 2 - 1 := sub_nonneg.mpr (hpos2 ▸ he2_ge_one)
    positivity
  have hquot_eq : p / (p + q) - r / (r + s) =
      (p * s - q * r) / ((p + q) * (r + s)) := by
    field_simp [ne_of_gt hpq, ne_of_gt hrs]; ring
  have hs_hi : s ≤ Real.exp (2 * β) * q := by
    calc
      s = (Real.exp (2 * β) * Real.exp (-2 * β)) * s := by
        rw [← Real.exp_add]; simp
      _ = Real.exp (2 * β) * (Real.exp (-2 * β) * s) := by ring
      _ ≤ Real.exp (2 * β) * q := mul_le_mul_of_nonneg_left hqs_lo (le_of_lt he2_pos)
  have hr_hi : r ≤ Real.exp (2 * β) * p := by
    calc
      r = (Real.exp (2 * β) * Real.exp (-2 * β)) * r := by
        rw [← Real.exp_add]; simp
      _ = Real.exp (2 * β) * (Real.exp (-2 * β) * r) := by ring
      _ ≤ Real.exp (2 * β) * p := mul_le_mul_of_nonneg_left hpr_lo (le_of_lt he2_pos)
  rw [hquot_eq, abs_le]
  refine ⟨?_, hone hp hs hpq hrs hpr_hi hs_hi⟩
  have hneg : -((p * s - q * r) / ((p + q) * (r + s))) =
      (r * q - s * p) / ((r + s) * (p + q)) := by ring
  have h2 := hone hr hq hrs hpq hr_hi hqs_hi
  linarith

/-- Subadditivity of `Real.tanh` under natural-number scaling on `[0, ∞)`:
`tanh (m * β) ≤ m * tanh β` for all `m : ℕ` and `0 ≤ β`. -/
theorem tanh_natMul_le (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Real.tanh ((m : ℝ) * β) ≤ (m : ℝ) * Real.tanh β := by
  have hsinh_nn : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ Real.sinh x := by
    intro x hx
    rw [Real.sinh_eq]
    have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  have htanh_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Real.tanh (a + b) ≤ Real.tanh a + Real.tanh b := by
    intro a b ha hb
    have hca : 0 < Real.cosh a := Real.cosh_pos a
    have hcb : 0 < Real.cosh b := Real.cosh_pos b
    have hcab : 0 < Real.cosh (a + b) := Real.cosh_pos (a + b)
    have hsa : 0 ≤ Real.sinh a := hsinh_nn ha
    have hsb : 0 ≤ Real.sinh b := hsinh_nn hb
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_add_div _ _ (ne_of_gt hca) (ne_of_gt hcb),
      div_le_div_iff₀ hcab (mul_pos hca hcb)]
    rw [Real.sinh_add, Real.cosh_add]
    have hnum_nn : 0 ≤ Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b := by positivity
    have hden_le : Real.cosh a * Real.cosh b ≤
        Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b := by
      linarith [mul_nonneg hsa hsb]
    exact mul_le_mul_of_nonneg_left hden_le hnum_nn
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_one_mul]
    have hkβ : 0 ≤ (k : ℝ) * β := mul_nonneg (Nat.cast_nonneg k) hβ
    exact (htanh_add hkβ hβ).trans (by linarith)

/-- **Sharp `tanh β` Boltzmann-Weighted Expectation Perturbation Inequality**:
On a compact probability space `(α, μ)` (`[IsProbabilityMeasure μ]`), if continuous functions
`g, w₁, w₂ : α → ℝ` satisfy `m ≤ g x ≤ M`, `0 < w₂ x`, and
`exp(-2β) * w₂ x ≤ w₁ x ≤ exp(2β) * w₂ x` for all `x : α` (`0 ≤ β`), then
`|(∫ g w₁ ∂μ / ∫ w₁ ∂μ) - (∫ g w₂ ∂μ / ∫ w₂ ∂μ)| ≤ tanh β * (M - m)`. -/
theorem abs_boltzmannWeightedAvg_sub_le_tanh
    {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {g w₁ w₂ : α → ℝ} (hg_cont : Continuous g) (hw₁_cont : Continuous w₁)
    (hw₂_cont : Continuous w₂) {β m M : ℝ} (hβ : 0 ≤ β)
    (hg_lo : ∀ x, m ≤ g x) (hg_hi : ∀ x, g x ≤ M)
    (hw₂_pos : ∀ x, 0 < w₂ x)
    (hw_lo : ∀ x, Real.exp (-2 * β) * w₂ x ≤ w₁ x)
    (hw_hi : ∀ x, w₁ x ≤ Real.exp (2 * β) * w₂ x) :
    |(∫ x, g x * w₁ x ∂μ) / (∫ x, w₁ x ∂μ) -
      (∫ x, g x * w₂ x ∂μ) / (∫ x, w₂ x ∂μ)| ≤ Real.tanh β * (M - m) := by
  by_cases hne : IsEmpty α
  · have hμ0 : (1 : ENNReal) = 0 := by
      rw [← measure_univ (μ := μ), Set.univ_eq_empty_iff.mpr hne, measure_empty]
    exact absurd hμ0 one_ne_zero
  have : Nonempty α := not_isEmpty_iff.mp hne
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hMm : 0 ≤ M - m := by linarith [hg_lo x₀, hg_hi x₀]
  have hw₁_pos : ∀ x, 0 < w₁ x := fun x =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hw₂_pos x)) (hw_lo x)
  have hint_c : ∀ {f : α → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ₂_pos : 0 < ∫ x, w₂ x ∂μ := by
    obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw₂_cont.continuousOn
    have hmin_pos : 0 < w₂ xm := hw₂_pos xm
    have hle : (∫ _x : α, w₂ xm ∂μ) ≤ ∫ x, w₂ x ∂μ :=
      integral_mono (integrable_const _) (hint_c hw₂_cont) (fun x => hxm (Set.mem_univ x))
    have hc : (∫ _x : α, w₂ xm ∂μ) = w₂ xm := by simp [Measure.real, measure_univ]
    linarith
  have hZ₁_pos : 0 < ∫ x, w₁ x ∂μ := by
    have hle : Real.exp (-2 * β) * (∫ x, w₂ x ∂μ) ≤ ∫ x, w₁ x ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (hint_c (continuous_const.mul hw₂_cont)) (hint_c hw₁_cont) hw_lo
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ₂_pos) hle
  set Z₁ : ℝ := ∫ x, w₁ x ∂μ
  set Z₂ : ℝ := ∫ x, w₂ x ∂μ
  set c : ℝ := (M + m) / 2
  have hgc_bound : ∀ x, |g x - c| ≤ (M - m) / 2 := by
    intro x
    rw [abs_le]
    dsimp only [c]
    constructor <;> linarith [hg_lo x, hg_hi x]
  -- Shift `g` by constant `c = (M + m) / 2`
  have hshift : (∫ x, g x * w₁ x ∂μ) / Z₁ - (∫ x, g x * w₂ x ∂μ) / Z₂ =
      ∫ x, (g x - c) * (w₁ x / Z₁ - w₂ x / Z₂) ∂μ := by
    have hint1 : Integrable (fun x => (g x * w₁ x) / Z₁) μ :=
      hint_c ((hg_cont.mul hw₁_cont).div_const Z₁)
    have hint2 : Integrable (fun x => c * (w₁ x / Z₁)) μ :=
      hint_c (continuous_const.mul (hw₁_cont.div_const Z₁))
    have hint3 : Integrable (fun x => (g x * w₂ x) / Z₂) μ :=
      hint_c ((hg_cont.mul hw₂_cont).div_const Z₂)
    have hint4 : Integrable (fun x => c * (w₂ x / Z₂)) μ :=
      hint_c (continuous_const.mul (hw₂_cont.div_const Z₂))
    have hsub1 : (∫ x, (g x * w₁ x / Z₁ - c * (w₁ x / Z₁)) ∂μ) =
        (∫ x, g x * w₁ x / Z₁ ∂μ) - ∫ x, c * (w₁ x / Z₁) ∂μ :=
      integral_sub hint1 hint2
    have hsub2 : (∫ x, (g x * w₂ x / Z₂ - c * (w₂ x / Z₂)) ∂μ) =
        (∫ x, g x * w₂ x / Z₂ ∂μ) - ∫ x, c * (w₂ x / Z₂) ∂μ :=
      integral_sub hint3 hint4
    have hsub12 : (∫ x, (g x - c) * (w₁ x / Z₁ - w₂ x / Z₂) ∂μ) =
        (∫ x, (g x * w₁ x / Z₁ - c * (w₁ x / Z₁)) ∂μ) -
          ∫ x, (g x * w₂ x / Z₂ - c * (w₂ x / Z₂)) ∂μ := by
      have heq_fn : (fun x => (g x - c) * (w₁ x / Z₁ - w₂ x / Z₂)) =
          fun x => (g x * w₁ x / Z₁ - c * (w₁ x / Z₁)) -
            (g x * w₂ x / Z₂ - c * (w₂ x / Z₂)) := by
        funext x; ring
      rw [heq_fn]
      exact integral_sub (hint1.sub hint2) (hint3.sub hint4)
    rw [hsub12, hsub1, hsub2,
      integral_div, integral_div, integral_const_mul, integral_const_mul,
      integral_div, integral_div, div_self (ne_of_gt hZ₁_pos), div_self (ne_of_gt hZ₂_pos)]
    ring
  rw [hshift]
  -- Bound by `((M - m) / 2) * ∫ |w₁/Z₁ - w₂/Z₂| = (M - m) * ∫_{A} (w₁/Z₁ - w₂/Z₂)`
  set ρ₁ : α → ℝ := fun x => w₁ x / Z₁
  set ρ₂ : α → ℝ := fun x => w₂ x / Z₂
  have hρ_cont : Continuous (fun x => ρ₁ x - ρ₂ x) :=
    (hw₁_cont.div_const Z₁).sub (hw₂_cont.div_const Z₂)
  have hstep1 : |∫ x, (g x - c) * (ρ₁ x - ρ₂ x) ∂μ| ≤
      ((M - m) / 2) * ∫ x, |ρ₁ x - ρ₂ x| ∂μ := by
    calc
      |∫ x, (g x - c) * (ρ₁ x - ρ₂ x) ∂μ|
          ≤ ∫ x, |(g x - c) * (ρ₁ x - ρ₂ x)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x => (g x - c) * (ρ₁ x - ρ₂ x))
      _ ≤ ∫ x, ((M - m) / 2) * |ρ₁ x - ρ₂ x| ∂μ := by
            refine integral_mono
              (hint_c (((hg_cont.sub continuous_const).mul hρ_cont).abs))
              (hint_c (continuous_const.mul hρ_cont.abs)) fun x => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hgc_bound x) (abs_nonneg _)
      _ = ((M - m) / 2) * ∫ x, |ρ₁ x - ρ₂ x| ∂μ := integral_const_mul _ _
  -- Split `α` into `A = {x | 0 ≤ ρ₁ x - ρ₂ x}` and `Aᶜ`
  let A : Set α := {x | 0 ≤ ρ₁ x - ρ₂ x}
  have hA_meas : MeasurableSet A := isClosed_le continuous_const hρ_cont |>.measurableSet
  set p : ℝ := ∫ x in A, w₁ x ∂μ
  set q : ℝ := ∫ x in Aᶜ, w₁ x ∂μ
  set r : ℝ := ∫ x in A, w₂ x ∂μ
  set s : ℝ := ∫ x in Aᶜ, w₂ x ∂μ
  have hp_nn : 0 ≤ p := setIntegral_nonneg hA_meas (fun x _ => le_of_lt (hw₁_pos x))
  have hq_nn : 0 ≤ q := setIntegral_nonneg hA_meas.compl (fun x _ => le_of_lt (hw₁_pos x))
  have hr_nn : 0 ≤ r := setIntegral_nonneg hA_meas (fun x _ => le_of_lt (hw₂_pos x))
  have hs_nn : 0 ≤ s := setIntegral_nonneg hA_meas.compl (fun x _ => le_of_lt (hw₂_pos x))
  have hpq : p + q = Z₁ := integral_add_compl hA_meas (hint_c hw₁_cont)
  have hrs : r + s = Z₂ := integral_add_compl hA_meas (hint_c hw₂_cont)
  have hpr_lo : Real.exp (-2 * β) * r ≤ p := by
    dsimp only [r, p]
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint_c (continuous_const.mul hw₂_cont)).integrableOn
      (hint_c hw₁_cont).integrableOn hA_meas (fun x _ => hw_lo x)
  have hpr_hi : p ≤ Real.exp (2 * β) * r := by
    dsimp only [r, p]
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint_c hw₁_cont).integrableOn
      (hint_c (continuous_const.mul hw₂_cont)).integrableOn hA_meas (fun x _ => hw_hi x)
  have hqs_lo : Real.exp (-2 * β) * s ≤ q := by
    dsimp only [s, q]
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint_c (continuous_const.mul hw₂_cont)).integrableOn
      (hint_c hw₁_cont).integrableOn hA_meas.compl (fun x _ => hw_lo x)
  have hqs_hi : q ≤ Real.exp (2 * β) * s := by
    dsimp only [s, q]
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint_c hw₁_cont).integrableOn
      (hint_c (continuous_const.mul hw₂_cont)).integrableOn hA_meas.compl (fun x _ => hw_hi x)
  have hL1_eq : (∫ x, |ρ₁ x - ρ₂ x| ∂μ) = 2 * (p / (p + q) - r / (r + s)) := by
    have hsplit_abs := (integral_add_compl hA_meas (hint_c hρ_cont.abs)).symm
    have hsplit_signed := (integral_add_compl hA_meas (hint_c hρ_cont)).symm
    have hzero : ∫ x, (ρ₁ x - ρ₂ x) ∂μ = 0 := by
      rw [integral_sub (hint_c (hw₁_cont.div_const Z₁)) (hint_c (hw₂_cont.div_const Z₂)),
        integral_div, integral_div, div_self (ne_of_gt hZ₁_pos), div_self (ne_of_gt hZ₂_pos),
        sub_self]
    have hA_eq : (∫ x in A, |ρ₁ x - ρ₂ x| ∂μ) = ∫ x in A, (ρ₁ x - ρ₂ x) ∂μ :=
      setIntegral_congr_fun hA_meas (fun x hx => abs_of_nonneg hx)
    have hAc_eq : (∫ x in Aᶜ, |ρ₁ x - ρ₂ x| ∂μ) = -(∫ x in Aᶜ, (ρ₁ x - ρ₂ x) ∂μ) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hA_meas.compl fun x hx => ?_
      have hlt : ρ₁ x - ρ₂ x < 0 := not_le.mp hx
      exact abs_of_neg hlt
    have hA_val : (∫ x in A, (ρ₁ x - ρ₂ x) ∂μ) = p / (p + q) - r / (r + s) := by
      dsimp only [ρ₁, ρ₂]
      rw [integral_sub (hint_c (hw₁_cont.div_const Z₁)).integrableOn
        (hint_c (hw₂_cont.div_const Z₂)).integrableOn,
        integral_div, integral_div, ← hpq, ← hrs]
    linarith
  have hA_nonneg : 0 ≤ p / (p + q) - r / (r + s) := by
    have : 0 ≤ ∫ x, |ρ₁ x - ρ₂ x| ∂μ := integral_nonneg fun x => abs_nonneg _
    linarith
  have htv_le : p / (p + q) - r / (r + s) ≤ Real.tanh β := by
    rw [← abs_of_nonneg hA_nonneg]
    exact abs_ratio_sub_le_tanh_of_exp_bounds hβ hp_nn hq_nn hr_nn hs_nn
      (hpq.symm ▸ hZ₁_pos) (hrs.symm ▸ hZ₂_pos) hpr_lo hpr_hi hqs_lo hqs_hi
  calc
    |∫ x, (g x - c) * (ρ₁ x - ρ₂ x) ∂μ|
        ≤ ((M - m) / 2) * (2 * (p / (p + q) - r / (r + s))) := by
          rw [← hL1_eq]; exact hstep1
    _ = (p / (p + q) - r / (r + s)) * (M - m) := by ring
    _ ≤ Real.tanh β * (M - m) := mul_le_mul_of_nonneg_right htv_le hMm

/-! ## Section 2: 4D Lattice Site-Translation Invariance & `6`-Orientation Plaquette Formula -/

/-- Link permutation `(x, μ) ↦ (x + a, μ)` induced by 4D torus translation `a : Site4D L`. -/
def siteTranslateLinkEquiv {L : Fin 4 → ℕ} (a : Site4D L) : Link4D L ≃ Link4D L :=
  Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 4))

/-- Pullback measurable equivalence `U ↦ (e ↦ U (e.1 + a, e.2))` on `GaugeConfig N L`. -/
noncomputable def pullSiteTranslate (N : ℕ) {L : Fin 4 → ℕ} (a : Site4D L) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (siteTranslateLinkEquiv a).symm

private theorem pullSiteTranslate_apply {N : ℕ} {L : Fin 4 → ℕ} (a : Site4D L)
    (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) :
    pullSiteTranslate N a U (x, μ) = U (x + a, μ) := by
  simp only [pullSiteTranslate, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, siteTranslateLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_addRight, Equiv.refl_apply, eqRec_eq_cast, cast_eq]

private theorem shiftSite_add {L : Fin 4 → ℕ} (x a : Site4D L) (μ : Fin 4) :
    shiftSite x μ + a = shiftSite (x + a) μ := by
  ext ν
  unfold shiftSite
  by_cases h : ν = μ
  · subst h
    simp [add_right_comm]
  · simp [Function.update_of_ne h]

/-- Plaquette bijection `(x, μ, ν) ↦ (x + a, μ, ν)` under 4D site translation `a : Site4D L`. -/
def siteTranslatePlaquetteEquiv {L : Fin 4 → ℕ} (a : Site4D L) :
    Plaquette4D L ≃ Plaquette4D L where
  toFun p := ⟨(p.1.1 + a, p.1.2), p.2⟩
  invFun p := ⟨(p.1.1 - a, p.1.2), p.2⟩
  left_inv p := by ext1; simp
  right_inv p := by ext1; simp

theorem plaquetteHolonomy_pullSiteTranslate {N : ℕ} {L : Fin 4 → ℕ} (a : Site4D L)
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (pullSiteTranslate N a U) p =
      plaquetteHolonomy U (siteTranslatePlaquetteEquiv a p) := by
  unfold plaquetteHolonomy siteTranslatePlaquetteEquiv
  rw [pullSiteTranslate_apply, pullSiteTranslate_apply,
    pullSiteTranslate_apply, pullSiteTranslate_apply,
    shiftSite_add, shiftSite_add]
  rfl

theorem wilsonAction_pullSiteTranslate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (a : Site4D L) (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β (pullSiteTranslate N a U) = wilsonAction β U := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [plaquetteHolonomy_pullSiteTranslate]
  exact Fintype.sum_equiv (siteTranslatePlaquetteEquiv a) _ _ (fun _ => rfl)

/-- **Exact 4D Torus Translation Invariance of `wilsonExpectation`**:
shifting every link by any 4D torus translation `a : Site4D L` leaves `wilsonExpectation N L β`
invariant. -/
theorem wilsonExpectation_pullSiteTranslate (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (a : Site4D L) (β : ℝ) (F : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (pullSiteTranslate N a U)) =
      wilsonExpectation N L β F := by
  have hmp : MeasurePreserving (pullSiteTranslate N a) (configHaar N L) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (siteTranslateLinkEquiv a).symm
  unfold wilsonExpectation
  congr 1
  have h1 : (fun U : GaugeConfig N L =>
      F (pullSiteTranslate N a U) * boltzmannWeight β U) =
      fun U => (fun V => F V * boltzmannWeight β V) (pullSiteTranslate N a U) := by
    funext U
    simp [boltzmannWeight, wilsonAction_pullSiteTranslate]
  rw [h1]
  exact hmp.integral_comp (pullSiteTranslate N a).measurableEmbedding
    (fun V => F V * boltzmannWeight β V)

/-- The `6` oriented coordinate-plane pairs `(μ, ν)` (`0 ≤ μ < ν < 4`) of 4D spacetime. -/
abbrev OrientedPlane4D := { q : Fin 4 × Fin 4 // q.1 < q.2 }

theorem card_orientedPlane4D : Fintype.card OrientedPlane4D = 6 := by decide

/-- Normalized single-plaquette real trace `(1 / N) Re Tr(U_p) ∈ [-1, 1]`. -/
noncomputable def normalizedPlaquetteTrace {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) (U : GaugeConfig N L) : ℝ :=
  ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)

theorem abs_normalizedPlaquetteTrace_le_one {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) (U : GaugeConfig N L) :
    |normalizedPlaquetteTrace p U| ≤ 1 := by
  unfold normalizedPlaquetteTrace
  by_cases hN0 : N = 0
  · subst hN0; norm_num
  · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
    exact abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)

/-- **Reduction of `avgPlaquetteTrace` to the `6` Oriented Plaquettes at Any Site `x₀`**:
By 4D site-translation invariance, `avgPlaquetteTrace N L β` equals the exact average of
`⟨normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩⟩_{N,L,β}` over the `6` planes `q : OrientedPlane4D`. -/
theorem avgPlaquetteTrace_eq_avg_six_orientations (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) :
    avgPlaquetteTrace N L β =
      (∑ q : OrientedPlane4D,
        wilsonExpectation N L β (normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩)) / 6 := by
  let hpequiv : Plaquette4D L ≃ Site4D L × OrientedPlane4D :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
      left_inv := fun p => by rcases p with ⟨⟨x, pair⟩, h⟩; rfl
      right_inv := fun y => by rcases y with ⟨x, ⟨pair, h⟩⟩; rfl }
  have hcard_p : (Fintype.card (Plaquette4D L) : ℝ) = (Fintype.card (Site4D L) : ℝ) * 6 := by
    have hc : Fintype.card (Plaquette4D L) = Fintype.card (Site4D L) * 6 := by
      rw [Fintype.card_congr hpequiv, Fintype.card_prod, card_orientedPlane4D]
    exact_mod_cast hc
  have hcard_s_pos : (0 : ℝ) < (Fintype.card (Site4D L) : ℝ) := by
    rw [card_site4D]
    have h0 : 0 < L 0 := Nat.pos_of_ne_zero (NeZero.ne (L 0))
    have h1 : 0 < L 1 := Nat.pos_of_ne_zero (NeZero.ne (L 1))
    have h2 : 0 < L 2 := Nat.pos_of_ne_zero (NeZero.ne (L 2))
    have h3 : 0 < L 3 := Nat.pos_of_ne_zero (NeZero.ne (L 3))
    positivity
  have htrans : ∀ (x : Site4D L) (q : OrientedPlane4D),
      wilsonExpectation N L β (normalizedPlaquetteTrace ⟨(x, q.1), q.2⟩) =
        wilsonExpectation N L β (normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩) := by
    intro x q
    have hpull := wilsonExpectation_pullSiteTranslate N (x - x₀) β
      (normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩)
    rw [← hpull]
    congr 1
    funext U
    unfold normalizedPlaquetteTrace
    rw [plaquetteHolonomy_pullSiteTranslate]
    have hsite : siteTranslatePlaquetteEquiv (x - x₀) ⟨(x₀, q.1), q.2⟩ = ⟨(x, q.1), q.2⟩ := by
      ext1; simp [siteTranslatePlaquetteEquiv]
    rw [hsite]
  unfold avgPlaquetteTrace
  have hsum : (∑ p : Plaquette4D L,
      wilsonExpectation N L β (normalizedPlaquetteTrace p)) =
      (Fintype.card (Site4D L) : ℝ) *
        ∑ q : OrientedPlane4D,
          wilsonExpectation N L β (normalizedPlaquetteTrace ⟨(x₀, q.1), q.2⟩) := by
    have heq1 : (∑ p : Plaquette4D L,
        wilsonExpectation N L β (normalizedPlaquetteTrace p)) =
        ∑ y : Site4D L × OrientedPlane4D,
          wilsonExpectation N L β (normalizedPlaquetteTrace ⟨(y.1, y.2.1), y.2.2⟩) := by
      refine Fintype.sum_equiv hpequiv _ _ fun p => ?_
      rcases p with ⟨⟨x, pair⟩, h⟩
      rfl
    rw [heq1, Fintype.sum_prod_type]
    simp_rw [htrans]
    simp [Finset.sum_const, nsmul_eq_mul]
  change (∑ p : Plaquette4D L, wilsonExpectation N L β (normalizedPlaquetteTrace p)) /
    (Fintype.card (Plaquette4D L) : ℝ) = _
  rw [hsum, hcard_p]
  have hne : (Fintype.card (Site4D L) : ℝ) ≠ 0 := ne_of_gt hcard_s_pos
  field_simp [hne]

/-! ## Section 3: Temporal-Slab Local Isomorphism, Föllmer–Dobrushin Contraction, and
    Unconditional Positive-Coupling Exponential Decay of `a_N(b; β)` -/

/-- Single-link Haar Fubini identity on `configHaar N L`: for every continuous observable
`Φ : GaugeConfig N L → ℝ` and every link `e₀ : Link4D L`,
`∫ U, Φ U ∂(configHaar N L) = ∫ U, (∫ g, Φ (Function.update U e₀ g) ∂(sunHaar N)) ∂(configHaar N L)`. -/
theorem integral_configHaar_eq_integral_update {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {Φ : GaugeConfig N L → ℝ} (hΦ : Continuous Φ) :
    ∫ U : GaugeConfig N L, Φ U ∂(configHaar N L) =
      ∫ U : GaugeConfig N L,
        (∫ g : SUN N, Φ (Function.update U e₀ g) ∂(sunHaar N)) ∂(configHaar N L) := by
  let H : SUN N → GaugeConfig N L → ℝ := fun h U => Φ (singleLinkMultiplier e₀ h * U)
  have hH_cont : Continuous (Function.uncurry H) := by
    refine hΦ.comp ?_
    have hmul_cont : Continuous (fun p : SUN N × GaugeConfig N L =>
        singleLinkMultiplier e₀ p.1 * p.2) := by
      refine continuous_pi fun e => ?_
      dsimp only [Pi.mul_apply, singleLinkMultiplier]
      by_cases he : e = e₀
      · simp only [he, ↓reduceIte]
        exact continuous_fst.mul ((continuous_apply e₀).comp continuous_snd)
      · simp only [he, ↓reduceIte, one_mul]
        exact (continuous_apply e).comp continuous_snd
    exact hmul_cont
  have hH_int : Integrable (Function.uncurry H) ((sunHaar N).prod (configHaar N L)) :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap := MeasureTheory.integral_integral_swap hH_int
  have hlhs : (∫ h : SUN N, (∫ U : GaugeConfig N L, H h U ∂(configHaar N L)) ∂(sunHaar N)) =
      ∫ U : GaugeConfig N L, Φ U ∂(configHaar N L) := by
    have hconst : ∀ h : SUN N,
        (∫ U : GaugeConfig N L, H h U ∂(configHaar N L)) =
          ∫ U : GaugeConfig N L, Φ U ∂(configHaar N L) := fun h =>
      integral_mul_left_eq_self (μ := configHaar N L) Φ (singleLinkMultiplier e₀ h)
    simp_rw [hconst]
    simp [Measure.real, measure_univ]
  have hrhs : ∀ U : GaugeConfig N L,
      (∫ h : SUN N, H h U ∂(sunHaar N)) =
        ∫ g : SUN N, Φ (Function.update U e₀ g) ∂(sunHaar N) := by
    intro U
    have hright := integral_mul_right_eq_self (μ := sunHaar N)
      (fun h : SUN N => Φ (singleLinkMultiplier e₀ h * U)) (U e₀)⁻¹
    rw [← hright]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only [H]
    congr 1
    funext e
    by_cases he : e = e₀
    · subst he
      simp [singleLinkMultiplier, Function.update]
    · simp [singleLinkMultiplier, Function.update, he]
  rw [← hlhs, hswap]
  exact integral_congr_ae (Filter.Eventually.of_forall hrhs)

/-- Updating a link `e₀ ∉ boundaryFinset p` leaves `plaquetteHolonomy U p` unchanged. -/
theorem plaquetteHolonomy_update_of_not_mem {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) (e₀ : Link4D L) (g : SUN N) {p : Plaquette4D L}
    (hnot : e₀ ∉ boundaryFinset p) :
    plaquetteHolonomy (Function.update U e₀ g) p = plaquetteHolonomy U p := by
  have hn : ∀ k : Fin 4, plaquetteBoundaryLinks p k ≠ e₀ := fun k hk =>
    hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2; have h3 := hn 3
  dsimp only [plaquetteBoundaryLinks] at h0 h1 h2 h3
  unfold plaquetteHolonomy
  rw [Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3]

private instance instNeZeroTwoMulSlab (b : ℕ) [NeZero b] : NeZero (2 * b) :=
  ⟨by have := NeZero.ne b; omega⟩

/-- Spatial 3-torus `(ℤ / 2bℤ)³` shared by `halfTorusDim b` and `isoDoubleTorusDim b`. -/
abbrev Spatial3D (b : ℕ) := Fin 3 → ZMod (2 * b)

/-- Sites `{0, ..., 2R + 1} × (ℤ / 2bℤ)³` of the open temporal slab of half-width `R`. -/
abbrev SlabSite (b R : ℕ) := Fin (2 * R + 2) × Spatial3D b

/-- Link validity predicate on the temporal slab: spatial links (`μ ≠ 0`) live on all `2R + 2`
slices `0 ≤ t ≤ 2R + 1`, while temporal links (`μ = 0`) start at `0 ≤ t ≤ 2R`. -/
def isSlabLink {b : ℕ} (R : ℕ) (e : SlabSite b R × Fin 4) : Bool :=
  if e.2 = 0 then decide (e.1.1.val ≤ 2 * R) else true

/-- Directed links of the temporal slab `{0, ..., 2R + 1} × (ℤ / 2bℤ)³`. -/
abbrev SlabLink (b R : ℕ) := { e : SlabSite b R × Fin 4 // isSlabLink R e = true }

/-- Interior links of the temporal slab: all temporal links (`0 ≤ t ≤ 2R`) and all spatial links on
interior slices `1 ≤ t ≤ 2R` (excluding only the two boundary spatial slices `t = 0` and `2R + 1`). -/
def isInteriorSlabLink {b : ℕ} (R : ℕ) (e : SlabLink b R) : Bool :=
  if e.1.2 = 0 then true else decide (1 ≤ e.1.1.1.val ∧ e.1.1.1.val ≤ 2 * R)

/-- Plaquette validity predicate on the temporal slab: magnetic plaquettes (`μ > 0`) live on all
slices `0 ≤ t ≤ 2R + 1`, while electric plaquettes (`μ = 0 < ν`) start at `0 ≤ t ≤ 2R`. -/
def isSlabPlaq {b : ℕ} (R : ℕ) (p : SlabSite b R × OrientedPlane4D) : Bool :=
  if p.2.1.1 = 0 then decide (p.1.1.val ≤ 2 * R) else true

/-- Oriented elementary plaquettes contained inside the temporal slab. -/
abbrev SlabPlaquette (b R : ℕ) :=
  { p : SlabSite b R × OrientedPlane4D // isSlabPlaq R p = true }

/-- Gauge configurations on the temporal slab. -/
abbrev SlabConfig (N b R : ℕ) := SlabLink b R → SUN N

/-- Unit spatial shift on `Spatial3D b` along spatial direction `i : Fin 3`. -/
def shiftSpatial3D {b : ℕ} (x : Spatial3D b) (i : Fin 3) : Spatial3D b :=
  Function.update x i (x i + 1)

/-- The 4 boundary links of a slab plaquette `p : SlabPlaquette b R`. -/
def slabPlaqBoundaryLinks {b R : ℕ} (p : SlabPlaquette b R) : Fin 4 → SlabLink b R
  | ⟨0, _⟩ =>
      ⟨(p.1.1, p.1.2.1.1), by
        have hp := p.2
        unfold isSlabLink isSlabPlaq at *
        exact hp⟩
  | ⟨1, _⟩ =>
      let μ := p.1.2.1.1
      let ν := p.1.2.1.2
      have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) p.1.2.2)
      if hμ : μ = 0 then
        have ht : p.1.1.1.val ≤ 2 * R := by
          have hp := p.2; unfold isSlabPlaq at hp; simp [μ, hμ] at hp; exact hp
        ⟨((⟨p.1.1.1.val + 1, by omega⟩, p.1.1.2), ν), by simp [isSlabLink, hν]⟩
      else
        ⟨((p.1.1.1, shiftSpatial3D p.1.1.2 (μ.pred hμ)), ν), by simp [isSlabLink, hν]⟩
  | ⟨2, _⟩ =>
      let μ := p.1.2.1.1
      let ν := p.1.2.1.2
      have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) p.1.2.2)
      ⟨((p.1.1.1, shiftSpatial3D p.1.1.2 (ν.pred hν)), μ), by
        have hp := p.2
        unfold isSlabLink isSlabPlaq at *
        simpa [μ] using hp⟩
  | ⟨3, _⟩ =>
      let μ := p.1.2.1.1
      let ν := p.1.2.1.2
      have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) p.1.2.2)
      ⟨(p.1.1, ν), by simp [isSlabLink, hν]⟩

section SlabClassicalDecidable
open Classical

/-- Boundary link `Finset` of a slab plaquette. -/
noncomputable def slabBoundaryFinset {b R : ℕ} (p : SlabPlaquette b R) : Finset (SlabLink b R) :=
  Finset.univ.image (slabPlaqBoundaryLinks p)

/-- Slab plaquettes incident to a slab link `e`. -/
noncomputable def slabIncidentPlaquettes {b R : ℕ} [NeZero b] (e : SlabLink b R) :
    Finset (SlabPlaquette b R) :=
  Finset.univ.filter (fun p => e ∈ slabBoundaryFinset p)

/-- Oriented plaquette holonomy on the temporal slab. -/
def slabPlaqHolonomy {N b R : ℕ} (u : SlabConfig N b R) (p : SlabPlaquette b R) : SUN N :=
  u (slabPlaqBoundaryLinks p 0) * u (slabPlaqBoundaryLinks p 1) *
    (u (slabPlaqBoundaryLinks p 2))⁻¹ * (u (slabPlaqBoundaryLinks p 3))⁻¹

/-- Embedding of `SlabSite b R` into any 4-torus `vec4Dim L0 (2b) (2b) (2b)`. -/
def embedSlabSite {b R : ℕ} (L0 : ℕ) (s : SlabSite b R) :
    Site4D (vec4Dim L0 (2 * b) (2 * b) (2 * b))
  | 0 => (s.1.val : ZMod L0)
  | 1 => s.2 0
  | 2 => s.2 1
  | 3 => s.2 2

/-- Embedding of `SlabLink b R` into `Link4D (vec4Dim L0 (2b) (2b) (2b))`. -/
def embedSlabLink {b R : ℕ} (L0 : ℕ) (e : SlabLink b R) :
    Link4D (vec4Dim L0 (2 * b) (2 * b) (2 * b)) :=
  (embedSlabSite L0 e.1.1, e.1.2)

/-- Embedding of `SlabPlaquette b R` into `Plaquette4D (vec4Dim L0 (2b) (2b) (2b))`. -/
def embedSlabPlaq {b R : ℕ} (L0 : ℕ) (p : SlabPlaquette b R) :
    Plaquette4D (vec4Dim L0 (2 * b) (2 * b) (2 * b)) :=
  ⟨(embedSlabSite L0 p.1.1, p.1.2.1), p.1.2.2⟩

/-- Restriction `U ↦ U ∘ embedSlabLink L0` from a 4-torus configuration to `SlabConfig N b R`. -/
def restrictToSlab {N b R : ℕ} (L0 : ℕ)
    (U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))) : SlabConfig N b R :=
  fun e => U (embedSlabLink L0 e)

theorem continuous_restrictToSlab {N b R : ℕ} (L0 : ℕ) :
    Continuous (restrictToSlab (N := N) (b := b) (R := R) L0) :=
  continuous_pi fun e => continuous_apply (embedSlabLink L0 e)

theorem embedSlabSite_injective {b R L0 : ℕ} (hL0 : 2 * R + 2 ≤ L0) :
    Function.Injective (embedSlabSite (b := b) (R := R) L0) := by
  have : NeZero L0 := ⟨by omega⟩
  intro s1 s2 heq
  rcases s1 with ⟨t1, x1⟩
  rcases s2 with ⟨t2, x2⟩
  have h0 : (t1.val : ZMod L0) = (t2.val : ZMod L0) := congrFun heq 0
  have ht_val : t1.val = t2.val := by
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le t1.isLt hL0),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le t2.isLt hL0)] at hv
    exact hv
  have ht : t1 = t2 := Fin.ext ht_val
  have hx : x1 = x2 := by
    funext i
    fin_cases i
    · exact congrFun heq 1
    · exact congrFun heq 2
    · exact congrFun heq 3
  exact Prod.ext ht hx

theorem embedSlabLink_injective {b R L0 : ℕ} (hL0 : 2 * R + 2 ≤ L0) :
    Function.Injective (embedSlabLink (b := b) (R := R) L0) := by
  intro e1 e2 heq
  unfold embedSlabLink at heq
  rcases Prod.mk.inj heq with ⟨h1, h2⟩
  exact Subtype.ext (Prod.ext (embedSlabSite_injective hL0 h1) h2)

theorem embedSlabPlaq_injective {b R L0 : ℕ} (hL0 : 2 * R + 2 ≤ L0) :
    Function.Injective (embedSlabPlaq (b := b) (R := R) L0) := by
  intro p1 p2 heq
  apply Subtype.ext
  have hval := congrArg Subtype.val heq
  refine Prod.ext (embedSlabSite_injective hL0 (congrArg Prod.fst hval)) ?_
  exact Subtype.ext (congrArg Prod.snd hval)

theorem embedSlabLink_slabPlaqBoundaryLinks {b R L0 : ℕ}
    (p : SlabPlaquette b R) (k : Fin 4) :
    embedSlabLink L0 (slabPlaqBoundaryLinks p k) =
      plaquetteBoundaryLinks (embedSlabPlaq L0 p) k := by
  rcases p with ⟨⟨⟨t, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp⟩
  have hshift_sp : ∀ (ρ : Fin 4) (hρ : ρ ≠ 0),
      embedSlabSite L0 (t, shiftSpatial3D x (ρ.pred hρ)) =
        shiftSite (embedSlabSite L0 (t, x)) ρ := by
    intro ρ hρ
    ext σ
    fin_cases ρ
    · exact absurd rfl hρ
    · fin_cases σ <;> rfl
    · fin_cases σ <;> rfl
    · fin_cases σ <;> rfl
  fin_cases k
  · rfl
  · dsimp only [slabPlaqBoundaryLinks, plaquetteBoundaryLinks, embedSlabPlaq, embedSlabLink]
    by_cases hμ : μ = 0
    · subst hμ
      simp only [↓reduceDIte]
      refine Prod.ext ?_ rfl
      ext σ
      by_cases hσ0 : σ = 0
      · subst hσ0
        unfold shiftSite
        dsimp only
        rw [Function.update_self]
        dsimp only [embedSlabSite]
        push_cast
        rfl
      · fin_cases σ
        · exact absurd rfl hσ0
        · rfl
        · rfl
        · rfl
    · simp only [hμ, ↓reduceDIte]
      exact Prod.ext (hshift_sp μ hμ) rfl
  · dsimp only [slabPlaqBoundaryLinks, plaquetteBoundaryLinks, embedSlabPlaq, embedSlabLink]
    have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    exact Prod.ext (hshift_sp ν hν) rfl
  · rfl

theorem mem_slabBoundaryFinset_iff {b R L0 : ℕ} (hL0 : 2 * R + 2 ≤ L0)
    [NeZero b] [NeZero L0]
    (e : SlabLink b R) (p : SlabPlaquette b R) :
    e ∈ slabBoundaryFinset p ↔
      embedSlabLink L0 e ∈ boundaryFinset (embedSlabPlaq L0 p) := by
  unfold slabBoundaryFinset boundaryFinset
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (embedSlabLink_slabPlaqBoundaryLinks p k).symm⟩
  · rintro ⟨k, hk⟩
    rw [← embedSlabLink_slabPlaqBoundaryLinks p k] at hk
    exact ⟨k, embedSlabLink_injective hL0 hk⟩

theorem plaquetteHolonomy_embedSlabPlaq {N b R L0 : ℕ}
    (U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))) (p : SlabPlaquette b R) :
    plaquetteHolonomy U (embedSlabPlaq L0 p) =
      slabPlaqHolonomy (restrictToSlab L0 U) p := by
  unfold slabPlaqHolonomy restrictToSlab
  have h0 := embedSlabLink_slabPlaqBoundaryLinks (L0 := L0) p 0
  have h1 := embedSlabLink_slabPlaqBoundaryLinks (L0 := L0) p 1
  have h2 := embedSlabLink_slabPlaqBoundaryLinks (L0 := L0) p 2
  have h3 := embedSlabLink_slabPlaqBoundaryLinks (L0 := L0) p 3
  dsimp only [plaquetteBoundaryLinks] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  rfl

/-- Every torus plaquette incident to an **interior** slab link `embedSlabLink L0 e₀` lies inside
the slab (`(slabIncidentPlaquettes e₀).image (embedSlabPlaq L0) = incidentPlaquettes (embedSlabLink L0 e₀)`). -/
theorem image_embedSlabPlaq_slabIncident_eq {b R L0 : ℕ} [NeZero b] [NeZero L0]
    (hL0 : 2 * R + 2 ≤ L0) {e₀ : SlabLink b R} (hint : isInteriorSlabLink R e₀ = true) :
    (slabIncidentPlaquettes e₀).image (embedSlabPlaq L0) =
      incidentPlaquettes (embedSlabLink L0 e₀) := by
  ext P
  simp only [Finset.mem_image, slabIncidentPlaquettes, incidentPlaquettes, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (mem_slabBoundaryFinset_iff hL0 e₀ p).mp hp
  · intro hP
    rcases P with ⟨⟨X, ⟨μ, ν⟩⟩, hlt⟩
    rcases Finset.mem_image.mp hP with ⟨k, _, hk⟩
    have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    let x3 : Spatial3D b := ![X 1, X 2, X 3]
    have hx_match : ∀ (t : Fin (2 * R + 2)),
        (t.val : ZMod L0) = X 0 →
        embedSlabSite L0 (t, x3) = X := by
      intro t ht0
      ext σ
      fin_cases σ
      · exact ht0
      · rfl
      · rfl
      · rfl
    -- Extract temporal coordinate `tX : Fin (2 * R + 2)` of `X`
    suffices hex : ∃ (tX : Fin (2 * R + 2)),
        (tX.val : ZMod L0) = X 0 ∧ (μ = 0 → tX.val ≤ 2 * R) by
      rcases hex with ⟨tX, ht0, ht_pl⟩
      let p : SlabPlaquette b R := ⟨((tX, x3), ⟨(μ, ν), hlt⟩), by
        unfold isSlabPlaq
        by_cases hμ0 : μ = 0
        · simp [hμ0, ht_pl hμ0]
        · simp [hμ0]⟩
      have hp_eq : embedSlabPlaq L0 p = ⟨(X, (μ, ν)), hlt⟩ := by
        ext1
        exact Prod.ext (hx_match tX ht0) rfl
      refine ⟨p, ?_, hp_eq⟩
      rw [mem_slabBoundaryFinset_iff hL0 e₀ p, hp_eq]
      exact hP
    fin_cases k
    · dsimp only [plaquetteBoundaryLinks, embedSlabLink] at hk
      have hX : embedSlabSite L0 e₀.1.1 = X := (congrArg Prod.fst hk).symm
      have hμ : e₀.1.2 = μ := (congrArg Prod.snd hk).symm
      refine ⟨e₀.1.1.1, (congrFun hX 0), fun hμ0 => ?_⟩
      have he := e₀.2; unfold isSlabLink at he; simp [hμ, hμ0] at he; exact he
    · dsimp only [plaquetteBoundaryLinks, embedSlabLink] at hk
      have hX : shiftSite X μ = embedSlabSite L0 e₀.1.1 := congrArg Prod.fst hk
      have hν_eq : ν = e₀.1.2 := congrArg Prod.snd hk
      by_cases hμ0 : μ = 0
      · subst hμ0
        have he_ne0 : e₀.1.2 ≠ 0 := hν_eq ▸ hν
        unfold isInteriorSlabLink at hint
        simp [he_ne0] at hint
        let tX : Fin (2 * R + 2) := ⟨e₀.1.1.1.val - 1, by omega⟩
        refine ⟨tX, ?_, fun _ => by dsimp only [tX]; omega⟩
        have h0 : X 0 + 1 = (e₀.1.1.1.val : ZMod L0) := by
          have h := congrFun hX 0
          unfold shiftSite at h
          rw [Function.update_self] at h
          exact h
        have hnat : tX.val + 1 = e₀.1.1.1.val := by dsimp only [tX]; omega
        have hcast : (tX.val : ZMod L0) + 1 = (e₀.1.1.1.val : ZMod L0) := by
          rw [← Nat.cast_one, ← Nat.cast_add, hnat]
        exact add_right_cancel (hcast.trans h0.symm)
      · refine ⟨e₀.1.1.1, ?_, fun h0 => absurd h0 hμ0⟩
        have h0 := congrFun hX 0
        unfold shiftSite at h0
        rw [Function.update_of_ne (Ne.symm hμ0)] at h0
        exact h0.symm
    · dsimp only [plaquetteBoundaryLinks, embedSlabLink] at hk
      have hX : shiftSite X ν = embedSlabSite L0 e₀.1.1 := congrArg Prod.fst hk
      have hμ : μ = e₀.1.2 := congrArg Prod.snd hk
      refine ⟨e₀.1.1.1, ?_, fun hμ0 => ?_⟩
      · have h0 := congrFun hX 0
        unfold shiftSite at h0
        rw [Function.update_of_ne (Ne.symm hν)] at h0
        exact h0.symm
      · have he := e₀.2; unfold isSlabLink at he; simp [← hμ, hμ0] at he; exact he
    · dsimp only [plaquetteBoundaryLinks, embedSlabLink] at hk
      have hX : X = embedSlabSite L0 e₀.1.1 := congrArg Prod.fst hk
      have hν_eq : ν = e₀.1.2 := congrArg Prod.snd hk
      refine ⟨e₀.1.1.1, (congrFun hX 0).symm, fun _ => ?_⟩
      have he_ne0 : e₀.1.2 ≠ 0 := hν_eq ▸ hν
      unfold isInteriorSlabLink at hint
      simp [he_ne0] at hint
      exact hint.2

/-- At most `6` slab plaquettes are incident to any slab link `e₀`. -/
theorem card_slabIncidentPlaquettes_le_six {b R : ℕ} [NeZero b] (e₀ : SlabLink b R) :
    (slabIncidentPlaquettes e₀).card ≤ 6 := by
  let L0 : ℕ := 2 * R + 2
  have : NeZero L0 := ⟨by dsimp only [L0]; omega⟩
  have hL0 : 2 * R + 2 ≤ L0 := le_refl _
  have hsub : (slabIncidentPlaquettes e₀).image (embedSlabPlaq L0) ⊆
      incidentPlaquettes (embedSlabLink L0 e₀) := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨p, hp, rfl⟩
    rw [slabIncidentPlaquettes, Finset.mem_filter] at hp
    rw [incidentPlaquettes, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (mem_slabBoundaryFinset_iff hL0 e₀ p).mp hp.2⟩
  have hcard_img : ((slabIncidentPlaquettes e₀).image (embedSlabPlaq L0)).card =
      (slabIncidentPlaquettes e₀).card :=
    Finset.card_image_of_injective _ (embedSlabPlaq_injective hL0)
  rw [← hcard_img]
  exact (Finset.card_le_card hsub).trans (card_incidentPlaquettes_le_six _)

/-- Removing any member `e₀ ∈ slabBoundaryFinset p` leaves at most `3` neighbor links. -/
theorem card_erase_slabBoundaryFinset_le_three {b R : ℕ}
    {p : SlabPlaquette b R} {e₀ : SlabLink b R} (hmem : e₀ ∈ slabBoundaryFinset p) :
    ((slabBoundaryFinset p).erase e₀).card ≤ 3 := by
  have h4 : (slabBoundaryFinset p).card ≤ 4 := by
    unfold slabBoundaryFinset
    exact Finset.card_image_le.trans (by simp)
  have her : ((slabBoundaryFinset p).erase e₀).card = (slabBoundaryFinset p).card - 1 :=
    Finset.card_erase_of_mem hmem
  omega

/-- Local Boltzmann factor on the temporal slab for link `e₀` assigned `g ∈ SU(N)`. -/
noncomputable def slabLocalWeight (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) (u : SlabConfig N b R) (g : SUN N) : ℝ :=
  Real.exp (-β * ∑ p ∈ slabIncidentPlaquettes e₀,
    (1 - ((slabPlaqHolonomy (Function.update u e₀ g) p).1.trace.re) / (N : ℝ)))

theorem slabLocalWeight_pos (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) (u : SlabConfig N b R) (g : SUN N) :
    0 < slabLocalWeight N β e₀ u g :=
  Real.exp_pos _

theorem continuous_slabPlaqHolonomy {N b R : ℕ} (p : SlabPlaquette b R) :
    Continuous (fun u : SlabConfig N b R => slabPlaqHolonomy u p) := by
  unfold slabPlaqHolonomy
  have c0 : Continuous (fun u : SlabConfig N b R => u (slabPlaqBoundaryLinks p 0)) :=
    continuous_apply (slabPlaqBoundaryLinks p 0)
  have c1 : Continuous (fun u : SlabConfig N b R => u (slabPlaqBoundaryLinks p 1)) :=
    continuous_apply (slabPlaqBoundaryLinks p 1)
  have c2 : Continuous (fun u : SlabConfig N b R => (u (slabPlaqBoundaryLinks p 2))⁻¹) :=
    (continuous_apply (slabPlaqBoundaryLinks p 2)).inv
  have c3 : Continuous (fun u : SlabConfig N b R => (u (slabPlaqBoundaryLinks p 3))⁻¹) :=
    (continuous_apply (slabPlaqBoundaryLinks p 3)).inv
  exact ((c0.mul c1).mul c2).mul c3

theorem continuous_slabPlaqTrace {N b R : ℕ} (p : SlabPlaquette b R) :
    Continuous (fun u : SlabConfig N b R => ((slabPlaqHolonomy u p).1.trace.re) / (N : ℝ)) := by
  have hsum : (fun u : SlabConfig N b R => ((slabPlaqHolonomy u p).1.trace.re)) =
      fun u => ∑ i : Fin N, (((slabPlaqHolonomy u p).1 i i).re) := by
    funext u
    change Complex.reAddGroupHom (∑ i : Fin N, (slabPlaqHolonomy u p).1 i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  refine Continuous.div_const ?_ _
  rw [hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp
    (hentry.comp (continuous_subtype_val.comp (continuous_slabPlaqHolonomy p)))

theorem continuous_slabUpdate_uncurry {N b R : ℕ} (e₀ : SlabLink b R) :
    Continuous (fun q : SlabConfig N b R × SUN N => Function.update q.1 e₀ q.2) := by
  refine continuous_pi fun e => ?_
  by_cases he : e = e₀
  · subst he; simp only [Function.update_self]; exact continuous_snd
  · simp only [Function.update_of_ne he]; exact (continuous_apply e).comp continuous_fst

theorem continuous_slabLocalWeight_uncurry (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) :
    Continuous (fun q : SlabConfig N b R × SUN N => slabLocalWeight N β e₀ q.1 q.2) := by
  unfold slabLocalWeight
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
  exact continuous_const.sub ((continuous_slabPlaqTrace p).comp (continuous_slabUpdate_uncurry e₀))

theorem continuous_prodMk_slabConfig {N b R : ℕ} (u : SlabConfig N b R) :
    Continuous (fun g : SUN N => (u, g)) :=
  Continuous.prodMk (continuous_const (y := u)) continuous_id

theorem continuous_slabLocalWeight_right (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) (u : SlabConfig N b R) :
    Continuous (fun g : SUN N => slabLocalWeight N β e₀ u g) :=
  Continuous.comp (g := fun q : SlabConfig N b R × SUN N => slabLocalWeight N β e₀ q.1 q.2)
    (f := fun g : SUN N => (u, g))
    (continuous_slabLocalWeight_uncurry N β e₀) (continuous_prodMk_slabConfig u)

theorem continuous_comp_slabUpdate_right {N b R : ℕ}
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (e₀ : SlabLink b R) (u : SlabConfig N b R) :
    Continuous (fun g : SUN N => F (Function.update u e₀ g)) :=
  Continuous.comp (g := fun q : SlabConfig N b R × SUN N => F (Function.update q.1 e₀ q.2))
    (f := fun g : SUN N => (u, g))
    (hF.comp (continuous_slabUpdate_uncurry e₀)) (continuous_prodMk_slabConfig u)

/-- Single-link conditional Wilson Gibbs expectation operator `Π_{e₀}` on `SlabConfig N b R`. -/
noncomputable def slabGibbsUpdate (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) (F : SlabConfig N b R → ℝ) (u : SlabConfig N b R) : ℝ :=
  (∫ g : SUN N, F (Function.update u e₀ g) * slabLocalWeight N β e₀ u g ∂(sunHaar N)) /
    (∫ g : SUN N, slabLocalWeight N β e₀ u g ∂(sunHaar N))

theorem continuous_slabGibbsUpdate (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    Continuous (slabGibbsUpdate N β e₀ F) := by
  have hnum_unc : Continuous (fun q : SlabConfig N b R × SUN N =>
      F (Function.update q.1 e₀ q.2) * slabLocalWeight N β e₀ q.1 q.2) :=
    (hF.comp (continuous_slabUpdate_uncurry e₀)).mul (continuous_slabLocalWeight_uncurry N β e₀)
  have hnum_c : Continuous (fun u : SlabConfig N b R =>
      ∫ g : SUN N, F (Function.update u e₀ g) * slabLocalWeight N β e₀ u g ∂(sunHaar N)) := by
    have hc := continuous_parametric_integral_of_continuous
      (μ := sunHaar N)
      (f := fun u g => F (Function.update u e₀ g) * slabLocalWeight N β e₀ u g)
      hnum_unc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hden_c : Continuous (fun u : SlabConfig N b R =>
      ∫ g : SUN N, slabLocalWeight N β e₀ u g ∂(sunHaar N)) := by
    have hc := continuous_parametric_integral_of_continuous
      (μ := sunHaar N)
      (f := fun u g => slabLocalWeight N β e₀ u g)
      (continuous_slabLocalWeight_uncurry N β e₀) (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hden_ne : ∀ u : SlabConfig N b R,
      (∫ g : SUN N, slabLocalWeight N β e₀ u g ∂(sunHaar N)) ≠ 0 := by
    intro u
    have hw_cont : Continuous (fun g : SUN N => slabLocalWeight N β e₀ u g) :=
      continuous_slabLocalWeight_right N β e₀ u
    obtain ⟨gm, _, hgm⟩ := isCompact_univ.exists_isMinOn
      (⟨(1 : SUN N), Set.mem_univ _⟩ : (Set.univ : Set (SUN N)).Nonempty) hw_cont.continuousOn
    have hle : (∫ _g : SUN N, slabLocalWeight N β e₀ u gm ∂(sunHaar N)) ≤
        ∫ g : SUN N, slabLocalWeight N β e₀ u g ∂(sunHaar N) :=
      integral_mono (integrable_const _)
        (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun g => hgm (Set.mem_univ g))
    have hc : (∫ _g : SUN N, slabLocalWeight N β e₀ u gm ∂(sunHaar N)) =
        slabLocalWeight N β e₀ u gm := by simp [Measure.real, measure_univ]
    exact ne_of_gt (lt_of_lt_of_le (slabLocalWeight_pos N β e₀ u gm) (hc ▸ hle))
  exact hnum_c.div hden_c hden_ne

/-- **Exact Torus Stationarity of Interior Slab Single-Link Conditional Updates**:
On every 4-torus `vec4Dim L0 (2b) (2b) (2b)` with `2R + 2 ≤ L0` (simultaneously covering
`halfTorusDim b` with `L0 = b` and `isoDoubleTorusDim b` with `L0 = 2b`), applying
`slabGibbsUpdate N β e₀` at any interior slab link `e₀` preserves `wilsonExpectation` identically. -/
theorem wilsonExpectation_slabGibbsUpdate (N : ℕ) {b R L0 : ℕ} [NeZero b] [NeZero L0]
    (hL0 : 2 * R + 2 ≤ L0) (β : ℝ) {e₀ : SlabLink b R} (hint : isInteriorSlabLink R e₀ = true)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    let L := vec4Dim L0 (2 * b) (2 * b) (2 * b)
    wilsonExpectation N L β (fun U => slabGibbsUpdate N β e₀ F (restrictToSlab L0 U)) =
      wilsonExpectation N L β (fun U => F (restrictToSlab L0 U)) := by
  intro L
  let eL : Link4D L := embedSlabLink L0 e₀
  have hrestrict_upd : ∀ (U : GaugeConfig N L) (g : SUN N),
      restrictToSlab L0 (Function.update U eL g) =
        Function.update (restrictToSlab L0 U) e₀ g := by
    intro U g
    funext e
    unfold restrictToSlab
    by_cases he : e = e₀
    · subst he; simp [eL, Function.update_self]
    · have hne : embedSlabLink L0 e ≠ eL := fun h => he (embedSlabLink_injective hL0 h)
      simp [Function.update_of_ne he, Function.update_of_ne hne]
  -- Factor `boltzmannWeight β (Function.update U eL g)` into `slabLocalWeight * restWeight U`
  let restSet : Finset (Plaquette4D L) :=
    Finset.univ.filter (fun P : Plaquette4D L => P ∉ incidentPlaquettes eL)
  let restWeight : GaugeConfig N L → ℝ := fun U =>
    Real.exp (-β * ∑ P ∈ restSet, (1 - ((plaquetteHolonomy U P).1.trace.re) / (N : ℝ)))
  have hbw_factor : ∀ (U : GaugeConfig N L) (g : SUN N),
      boltzmannWeight β (Function.update U eL g) =
        slabLocalWeight N β e₀ (restrictToSlab L0 U) g * restWeight U := by
    intro U g
    unfold boltzmannWeight wilsonAction slabLocalWeight
    dsimp only [restWeight]
    rw [← Real.exp_add]
    congr 1
    have hsplit : (∑ P : Plaquette4D L,
        (1 - ((plaquetteHolonomy (Function.update U eL g) P).1.trace.re) / (N : ℝ))) =
        (∑ P ∈ incidentPlaquettes eL,
          (1 - ((plaquetteHolonomy (Function.update U eL g) P).1.trace.re) / (N : ℝ))) +
        (∑ P ∈ restSet,
          (1 - ((plaquetteHolonomy (Function.update U eL g) P).1.trace.re) / (N : ℝ))) := by
      have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Plaquette4D L)))
        (p := fun P => P ∈ incidentPlaquettes eL)
        (f := fun P => (1 - ((plaquetteHolonomy (Function.update U eL g) P).1.trace.re) / (N : ℝ)))).symm
      have hfilt : Finset.univ.filter (fun P : Plaquette4D L => P ∈ incidentPlaquettes eL) =
          incidentPlaquettes eL := by ext P; simp
      rw [hfilt] at h
      exact h
    have hrest_eq : (∑ P ∈ restSet,
        (1 - ((plaquetteHolonomy (Function.update U eL g) P).1.trace.re) / (N : ℝ))) =
        ∑ P ∈ restSet, (1 - ((plaquetteHolonomy U P).1.trace.re) / (N : ℝ)) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [Finset.mem_filter] at hP
      have hnot : eL ∉ boundaryFinset P := fun hm =>
        hP.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hm⟩)
      rw [plaquetteHolonomy_update_of_not_mem U eL g hnot]
    have hinc_eq : (∑ P ∈ incidentPlaquettes eL,
        (1 - ((plaquetteHolonomy (Function.update U eL g) P).1.trace.re) / (N : ℝ))) =
        ∑ p ∈ slabIncidentPlaquettes e₀,
          (1 - ((slabPlaqHolonomy (Function.update (restrictToSlab L0 U) e₀ g) p).1.trace.re) /
            (N : ℝ)) := by
      rw [← image_embedSlabPlaq_slabIncident_eq hL0 hint,
        Finset.sum_image (fun p _ q _ h => embedSlabPlaq_injective hL0 h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [plaquetteHolonomy_embedSlabPlaq, hrestrict_upd]
    rw [hsplit, hrest_eq, hinc_eq]
    ring
  have hupd_self : ∀ (u : SlabConfig N b R) (g : SUN N),
      slabGibbsUpdate N β e₀ F (Function.update u e₀ g) = slabGibbsUpdate N β e₀ F u := by
    intro u g
    unfold slabGibbsUpdate slabLocalWeight
    have h1 : ∀ h : SUN N, Function.update (Function.update u e₀ g) e₀ h = Function.update u e₀ h :=
      fun h => by funext e; by_cases he : e = e₀ <;> simp [he]
    simp_rw [h1]
  unfold wilsonExpectation
  congr 1
  have hG_cont : Continuous (fun U : GaugeConfig N L =>
      slabGibbsUpdate N β e₀ F (restrictToSlab L0 U)) :=
    (continuous_slabGibbsUpdate N β e₀ hF).comp (continuous_restrictToSlab L0)
  rw [integral_configHaar_eq_integral_update eL
      (Φ := fun U => slabGibbsUpdate N β e₀ F (restrictToSlab L0 U) * boltzmannWeight β U)
      (hG_cont.mul (continuous_boltzmannWeight β)),
    integral_configHaar_eq_integral_update eL
      (Φ := fun U => F (restrictToSlab L0 U) * boltzmannWeight β U)
      ((hF.comp (continuous_restrictToSlab L0)).mul (continuous_boltzmannWeight β))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  set u := restrictToSlab L0 U
  have hden_pos : 0 < ∫ g : SUN N, slabLocalWeight N β e₀ u g ∂(sunHaar N) := by
    have hw_cont : Continuous (fun g : SUN N => slabLocalWeight N β e₀ u g) :=
      continuous_slabLocalWeight_right N β e₀ u
    obtain ⟨gm, _, hgm⟩ := isCompact_univ.exists_isMinOn
      (⟨(1 : SUN N), Set.mem_univ _⟩ : (Set.univ : Set (SUN N)).Nonempty) hw_cont.continuousOn
    have hle : (∫ _g : SUN N, slabLocalWeight N β e₀ u gm ∂(sunHaar N)) ≤
        ∫ g : SUN N, slabLocalWeight N β e₀ u g ∂(sunHaar N) :=
      integral_mono (integrable_const _)
        (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun g => hgm (Set.mem_univ g))
    have hc : (∫ _g : SUN N, slabLocalWeight N β e₀ u gm ∂(sunHaar N)) =
        slabLocalWeight N β e₀ u gm := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (slabLocalWeight_pos N β e₀ u gm) (hc ▸ hle)
  have hlhs_pt : (fun g : SUN N =>
      slabGibbsUpdate N β e₀ F (restrictToSlab L0 (Function.update U eL g)) *
        boltzmannWeight β (Function.update U eL g)) =
      fun g => (slabGibbsUpdate N β e₀ F u * restWeight U) * slabLocalWeight N β e₀ u g := by
    funext g
    rw [hrestrict_upd, hupd_self, hbw_factor]
    dsimp only [u]; ring
  have hrhs_pt : (fun g : SUN N =>
      F (restrictToSlab L0 (Function.update U eL g)) *
        boltzmannWeight β (Function.update U eL g)) =
      fun g => restWeight U * (F (Function.update u e₀ g) * slabLocalWeight N β e₀ u g) := by
    funext g
    rw [hrestrict_upd, hbw_factor]
    dsimp only [u]; ring
  dsimp only
  rw [hlhs_pt, hrhs_pt, integral_const_mul, integral_const_mul]
  unfold slabGibbsUpdate
  have hden_ne : (∫ g : SUN N, slabLocalWeight N β e₀ u g ∂(sunHaar N)) ≠ 0 := ne_of_gt hden_pos
  field_simp [hden_ne]

/-- Coordinate oscillation `δ_e(F) = sup_{u, g} |F(u[e ↦ g]) - F(u)|` on `SlabConfig N b R`. -/
noncomputable def coordOsc {N b R : ℕ} (F : SlabConfig N b R → ℝ) (e : SlabLink b R) : ℝ :=
  sSup (Set.range (fun q : SlabConfig N b R × SUN N => |F (Function.update q.1 e q.2) - F q.1|))

private theorem bddAbove_coordOsc_range {N b R : ℕ}
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (e : SlabLink b R) :
    BddAbove (Set.range (fun q : SlabConfig N b R × SUN N =>
      |F (Function.update q.1 e q.2) - F q.1|)) := by
  have hc : Continuous (fun q : SlabConfig N b R × SUN N =>
      |F (Function.update q.1 e q.2) - F q.1|) :=
    ((hF.comp (continuous_slabUpdate_uncurry e)).sub (hF.comp continuous_fst)).abs
  exact (isCompact_range hc).bddAbove

theorem abs_sub_update_le_coordOsc {N b R : ℕ}
    {F : SlabConfig N b R → ℝ} (hF : Continuous F)
    (u : SlabConfig N b R) (e : SlabLink b R) (g : SUN N) :
    |F (Function.update u e g) - F u| ≤ coordOsc F e :=
  le_csSup (bddAbove_coordOsc_range hF e) ⟨(u, g), rfl⟩

theorem coordOsc_nonneg {N b R : ℕ}
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (e : SlabLink b R) :
    0 ≤ coordOsc F e := by
  let u0 : SlabConfig N b R := fun _ => 1
  have h0 := abs_sub_update_le_coordOsc hF u0 e 1
  exact le_trans (abs_nonneg _) h0

theorem coordOsc_le_of_forall {N b R : ℕ}
    (F : SlabConfig N b R → ℝ) (e : SlabLink b R) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ (u : SlabConfig N b R) (g : SUN N), |F (Function.update u e g) - F u| ≤ B) :
    coordOsc F e ≤ B := by
  have hne : (Set.range (fun q : SlabConfig N b R × SUN N =>
      |F (Function.update q.1 e q.2) - F q.1|)).Nonempty :=
    ⟨_, ⟨(fun _ => 1, 1), rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨u, g⟩, rfl⟩
  exact h u g

/-- Global variation bound `|F u - F v| ≤ ∑ e, coordOsc F e` by coordinatewise telescoping. -/
theorem abs_sub_le_sum_coordOsc {N b R : ℕ} [NeZero b]
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (u v : SlabConfig N b R) :
    |F u - F v| ≤ ∑ e : SlabLink b R, coordOsc F e := by
  have hgen : ∀ (s : Finset (SlabLink b R)) (u' : SlabConfig N b R),
      (∀ e ∉ s, u' e = v e) → |F u' - F v| ≤ ∑ e ∈ s, coordOsc F e := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u' hu'
      have heq : u' = v := funext fun e => hu' e (Finset.notMem_empty e)
      rw [heq]; simp
    | @insert a s ha ih =>
      intro u' hu'
      let u'' : SlabConfig N b R := Function.update u' a (v a)
      have hu''_out : ∀ e ∉ s, u'' e = v e := by
        intro e he
        by_cases hea : e = a
        · subst hea; simp [u'']
        · have hnot : e ∉ insert a s := by simp [hea, he]
          simp [u'', Function.update_of_ne hea, hu' e hnot]
      have hstep1 : |F u'' - F u'| ≤ coordOsc F a :=
        abs_sub_update_le_coordOsc hF u' a (v a)
      have hstep2 : |F u'' - F v| ≤ ∑ e ∈ s, coordOsc F e := ih u'' hu''_out
      rw [Finset.sum_insert ha]
      have htri : |F u' - F v| ≤ |F u'' - F u'| + |F u'' - F v| := by
        calc
          |F u' - F v| = |(F u' - F u'') + (F u'' - F v)| := by ring_nf
          _ ≤ |F u' - F u''| + |F u'' - F v| := abs_add_le _ _
          _ = |F u'' - F u'| + |F u'' - F v| := by rw [abs_sub_comm (F u') (F u'')]
      linarith
  exact hgen Finset.univ u (fun e he => absurd (Finset.mem_univ e) he)

/-- Self-oscillation vanishes after updating link `e₀`: `coordOsc (Π_{e₀} F) e₀ = 0`. -/
theorem coordOsc_slabGibbsUpdate_self (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) (F : SlabConfig N b R → ℝ) :
    coordOsc (slabGibbsUpdate N β e₀ F) e₀ = 0 := by
  have hle : coordOsc (slabGibbsUpdate N β e₀ F) e₀ ≤ 0 := by
    refine coordOsc_le_of_forall _ e₀ le_rfl fun u g => ?_
    have heq : slabGibbsUpdate N β e₀ F (Function.update u e₀ g) =
        slabGibbsUpdate N β e₀ F u := by
      unfold slabGibbsUpdate slabLocalWeight
      have h1 : ∀ h : SUN N,
          Function.update (Function.update u e₀ g) e₀ h = Function.update u e₀ h :=
        fun h => by funext e; by_cases he : e = e₀ <;> simp [he]
      simp_rw [h1]
    rw [heq, sub_self, abs_zero]
  have hnn : 0 ≤ coordOsc (slabGibbsUpdate N β e₀ F) e₀ := by
    have h0 : |(slabGibbsUpdate N β e₀ F) (Function.update (fun _ => 1) e₀ 1) -
        (slabGibbsUpdate N β e₀ F) (fun _ => 1)| ∈
        Set.range (fun q : SlabConfig N b R × SUN N =>
          |(slabGibbsUpdate N β e₀ F) (Function.update q.1 e₀ q.2) -
            (slabGibbsUpdate N β e₀ F) q.1|) := ⟨(fun _ => 1, 1), rfl⟩
    have hbdd : BddAbove (Set.range (fun q : SlabConfig N b R × SUN N =>
        |(slabGibbsUpdate N β e₀ F) (Function.update q.1 e₀ q.2) -
          (slabGibbsUpdate N β e₀ F) q.1|)) :=
      ⟨0, by
        rintro _ ⟨⟨u, g⟩, rfl⟩
        have heq : slabGibbsUpdate N β e₀ F (Function.update u e₀ g) =
            slabGibbsUpdate N β e₀ F u := by
          unfold slabGibbsUpdate slabLocalWeight
          have h1 : ∀ h : SUN N,
              Function.update (Function.update u e₀ g) e₀ h = Function.update u e₀ h :=
            fun h => by funext e; by_cases he : e = e₀ <;> simp [he]
          simp_rw [h1]
        dsimp only
        rw [heq, sub_self, abs_zero]⟩
    exact le_trans (abs_nonneg _) (le_csSup hbdd h0)
  linarith

/-- **Föllmer–Dobrushin Single-Link Neighbor Oscillation Contraction on `SlabConfig`**:
For `0 ≤ β`, continuous `F`, and `e' ≠ e₀`, let `k(e₀, e')` be the number of slab plaquettes
incident to `e₀` that also contain `e'`. Then
`coordOsc (Π_{e₀} F) e' ≤ coordOsc F e' + k(e₀, e') * tanh β * coordOsc F e₀`. -/
theorem coordOsc_slabGibbsUpdate_ne (N : ℕ) {b R : ℕ} [NeZero b]
    {β : ℝ} (hβ : 0 ≤ β) (e₀ e' : SlabLink b R) (hne : e' ≠ e₀)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    let k := ((slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p)).card
    coordOsc (slabGibbsUpdate N β e₀ F) e' ≤
      coordOsc F e' + (k : ℝ) * Real.tanh β * coordOsc F e₀ := by
  intro k
  have hB_nn : 0 ≤ coordOsc F e' + (k : ℝ) * Real.tanh β * coordOsc F e₀ := by
    have ht_nn : 0 ≤ Real.tanh β := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_nonneg (by have := Real.exp_le_exp.mpr (show -β ≤ β by linarith); linarith)
        (le_of_lt (Real.cosh_pos β))
    exact add_nonneg (coordOsc_nonneg hF e')
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) ht_nn) (coordOsc_nonneg hF e₀))
  refine coordOsc_le_of_forall _ e' hB_nn fun u g => ?_
  let v : SlabConfig N b R := Function.update u e' g
  let wu : SUN N → ℝ := fun h => slabLocalWeight N β e₀ u h
  let wv : SUN N → ℝ := fun h => slabLocalWeight N β e₀ v h
  let Zu : ℝ := ∫ h : SUN N, wu h ∂(sunHaar N)
  let Zv : ℝ := ∫ h : SUN N, wv h ∂(sunHaar N)
  have hwu_cont : Continuous wu := continuous_slabLocalWeight_right N β e₀ u
  have hwv_cont : Continuous wv := continuous_slabLocalWeight_right N β e₀ v
  have hZu_pos : 0 < Zu := by
    obtain ⟨gm, _, hgm⟩ := isCompact_univ.exists_isMinOn
      (⟨(1 : SUN N), Set.mem_univ _⟩ : (Set.univ : Set (SUN N)).Nonempty) hwu_cont.continuousOn
    have hle : (∫ _h : SUN N, wu gm ∂(sunHaar N)) ≤ Zu :=
      integral_mono (integrable_const _)
        (hwu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun h => hgm (Set.mem_univ h))
    have hc : (∫ _h : SUN N, wu gm ∂(sunHaar N)) = wu gm := by simp [Measure.real, measure_univ]
    rw [hc] at hle
    exact lt_of_lt_of_le (slabLocalWeight_pos N β e₀ u gm) hle
  -- Split `(Π_{e₀} F) v - (Π_{e₀} F) u` into Term 1 (changing `v` vs `u` inside `F` at fixed `wu`)
  -- and Term 2 (changing `wv` vs `wu` at fixed `h ↦ F (v[e₀ ↦ h])`)
  let mid : ℝ := (∫ h : SUN N, F (Function.update v e₀ h) * wu h ∂(sunHaar N)) / Zu
  have htri : |slabGibbsUpdate N β e₀ F v - slabGibbsUpdate N β e₀ F u| ≤
      |mid - slabGibbsUpdate N β e₀ F u| + |slabGibbsUpdate N β e₀ F v - mid| := by
    calc
      |slabGibbsUpdate N β e₀ F v - slabGibbsUpdate N β e₀ F u| =
          |(mid - slabGibbsUpdate N β e₀ F u) + (slabGibbsUpdate N β e₀ F v - mid)| := by ring_nf
      _ ≤ |mid - slabGibbsUpdate N β e₀ F u| + |slabGibbsUpdate N β e₀ F v - mid| :=
          abs_add_le _ _
  -- Bound Term 1 by `coordOsc F e'`
  have hFv_cont : Continuous (fun h : SUN N => F (Function.update v e₀ h)) :=
    continuous_comp_slabUpdate_right hF e₀ v
  have hFu_cont : Continuous (fun h : SUN N => F (Function.update u e₀ h)) :=
    continuous_comp_slabUpdate_right hF e₀ u
  have hterm1 : |mid - slabGibbsUpdate N β e₀ F u| ≤ coordOsc F e' := by
    dsimp only [mid, slabGibbsUpdate, Zu, wu]
    rw [← sub_div, abs_div, abs_of_pos hZu_pos, div_le_iff₀ hZu_pos]
    have hdiff_eq : (∫ h : SUN N, F (Function.update v e₀ h) * slabLocalWeight N β e₀ u h ∂(sunHaar N)) -
        (∫ h : SUN N, F (Function.update u e₀ h) * slabLocalWeight N β e₀ u h ∂(sunHaar N)) =
        ∫ h : SUN N, (F (Function.update v e₀ h) - F (Function.update u e₀ h)) *
          slabLocalWeight N β e₀ u h ∂(sunHaar N) := by
      rw [← integral_sub
        (f := fun h => F (Function.update v e₀ h) * slabLocalWeight N β e₀ u h)
        (g := fun h => F (Function.update u e₀ h) * slabLocalWeight N β e₀ u h)
        ((hFv_cont.mul hwu_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hFu_cont.mul hwu_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => by ring)
    rw [hdiff_eq]
    calc
      |∫ h : SUN N, (F (Function.update v e₀ h) - F (Function.update u e₀ h)) *
          slabLocalWeight N β e₀ u h ∂(sunHaar N)|
          ≤ ∫ h : SUN N, |(F (Function.update v e₀ h) - F (Function.update u e₀ h)) *
              slabLocalWeight N β e₀ u h| ∂(sunHaar N) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun h : SUN N => (F (Function.update v e₀ h) - F (Function.update u e₀ h)) *
                slabLocalWeight N β e₀ u h)
      _ ≤ ∫ h : SUN N, coordOsc F e' * slabLocalWeight N β e₀ u h ∂(sunHaar N) := by
            refine integral_mono
              ((((hFv_cont.sub hFu_cont).mul hwu_cont).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul hwu_cont).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun h => ?_
            rw [abs_mul, abs_of_pos (slabLocalWeight_pos N β e₀ u h)]
            have hcomm : Function.update v e₀ h =
                Function.update (Function.update u e₀ h) e' g :=
              Function.update_comm hne g h u
            rw [hcomm]
            exact mul_le_mul_of_nonneg_right
              (abs_sub_update_le_coordOsc hF (Function.update u e₀ h) e' g)
              (le_of_lt (slabLocalWeight_pos N β e₀ u h))
      _ = coordOsc F e' * ∫ h : SUN N, slabLocalWeight N β e₀ u h ∂(sunHaar N) :=
            integral_const_mul _ _
  -- Bound Term 2 via `abs_boltzmannWeightedAvg_sub_le_tanh` with `β_eff = k * β`
  have hterm2 : |slabGibbsUpdate N β e₀ F v - mid| ≤
      (k : ℝ) * Real.tanh β * coordOsc F e₀ := by
    have hne_sun : (Set.univ : Set (SUN N)).Nonempty := ⟨1, Set.mem_univ _⟩
    obtain ⟨hmin, _, hhmin⟩ := isCompact_univ.exists_isMinOn hne_sun hFv_cont.continuousOn
    obtain ⟨hmax, _, hhmax⟩ := isCompact_univ.exists_isMaxOn hne_sun hFv_cont.continuousOn
    set mVal : ℝ := F (Function.update v e₀ hmin)
    set MVal : ℝ := F (Function.update v e₀ hmax)
    have hMm_le : MVal - mVal ≤ coordOsc F e₀ := by
      have hle_abs : MVal - mVal ≤ |MVal - mVal| := le_abs_self _
      have hupd : Function.update v e₀ hmax =
          Function.update (Function.update v e₀ hmin) e₀ hmax := by
        funext e; by_cases he : e = e₀ <;> simp [he]
      have hosc : |MVal - mVal| ≤ coordOsc F e₀ := by
        dsimp only [MVal, mVal]
        rw [hupd]
        exact abs_sub_update_le_coordOsc hF (Function.update v e₀ hmin) e₀ hmax
      linarith
    -- Pointwise exponential ratio bound between `wv h` and `wu h`
    have hw_ratio : ∀ h : SUN N,
        Real.exp (-2 * ((k : ℝ) * β)) * wu h ≤ wv h ∧
          wv h ≤ Real.exp (2 * ((k : ℝ) * β)) * wu h := by
      intro h
      dsimp only [wu, wv, slabLocalWeight]
      set Sv := ∑ p ∈ slabIncidentPlaquettes e₀,
        (1 - ((slabPlaqHolonomy (Function.update v e₀ h) p).1.trace.re) / (N : ℝ))
      set Su := ∑ p ∈ slabIncidentPlaquettes e₀,
        (1 - ((slabPlaqHolonomy (Function.update u e₀ h) p).1.trace.re) / (N : ℝ))
      suffices hS_diff : |Sv - Su| ≤ 2 * (k : ℝ) by
        rw [abs_le] at hS_diff
        rw [← Real.exp_add, ← Real.exp_add]
        constructor
        · exact Real.exp_le_exp.mpr (by nlinarith [hS_diff.1, hS_diff.2])
        · exact Real.exp_le_exp.mpr (by nlinarith [hS_diff.1, hS_diff.2])
      have hsub_sum : Sv - Su = ∑ p ∈ slabIncidentPlaquettes e₀,
          (((slabPlaqHolonomy (Function.update u e₀ h) p).1.trace.re) / (N : ℝ) -
            ((slabPlaqHolonomy (Function.update v e₀ h) p).1.trace.re) / (N : ℝ)) := by
        dsimp only [Sv, Su]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsub_sum]
      calc
        |∑ p ∈ slabIncidentPlaquettes e₀,
            (((slabPlaqHolonomy (Function.update u e₀ h) p).1.trace.re) / (N : ℝ) -
              ((slabPlaqHolonomy (Function.update v e₀ h) p).1.trace.re) / (N : ℝ))|
            ≤ ∑ p ∈ slabIncidentPlaquettes e₀,
                |((slabPlaqHolonomy (Function.update u e₀ h) p).1.trace.re) / (N : ℝ) -
                  ((slabPlaqHolonomy (Function.update v e₀ h) p).1.trace.re) / (N : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ slabIncidentPlaquettes e₀,
              if e' ∈ slabBoundaryFinset p then (2 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun p _ => ?_
              by_cases hmem : e' ∈ slabBoundaryFinset p
              · simp only [hmem, ↓reduceIte]
                have htr_le : ∀ w_cfg : SlabConfig N b R,
                    |((slabPlaqHolonomy w_cfg p).1.trace.re) / (N : ℝ)| ≤ 1 := by
                  intro w_cfg
                  by_cases hN0 : N = 0
                  · subst hN0; norm_num
                  · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
                    exact abs_re_trace_le_dim_of_mem_unitaryGroup
                      ((Matrix.mem_specialUnitaryGroup_iff.mp (slabPlaqHolonomy w_cfg p).2).1)
                have h1 := htr_le (Function.update u e₀ h)
                have h2 := htr_le (Function.update v e₀ h)
                have htri_p := abs_sub
                  (((slabPlaqHolonomy (Function.update u e₀ h) p).1.trace.re) / (N : ℝ))
                  (((slabPlaqHolonomy (Function.update v e₀ h) p).1.trace.re) / (N : ℝ))
                linarith
              · simp only [hmem, ↓reduceIte]
                have hsame : slabPlaqHolonomy (Function.update v e₀ h) p =
                    slabPlaqHolonomy (Function.update u e₀ h) p := by
                  have hcomm : Function.update v e₀ h =
                      Function.update (Function.update u e₀ h) e' g :=
                    Function.update_comm hne g h u
                  rw [hcomm]
                  have hn : ∀ idx : Fin 4, slabPlaqBoundaryLinks p idx ≠ e' := fun idx hidx =>
                    hmem (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hidx⟩)
                  unfold slabPlaqHolonomy
                  rw [Function.update_of_ne (hn 0), Function.update_of_ne (hn 1),
                    Function.update_of_ne (hn 2), Function.update_of_ne (hn 3)]
                rw [hsame, sub_self, abs_zero]
        _ = 2 * (k : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              dsimp only [k]; ring
    have hboltz := abs_boltzmannWeightedAvg_sub_le_tanh (sunHaar N)
      hFv_cont hwv_cont hwu_cont (mul_nonneg (Nat.cast_nonneg k) hβ)
      (fun h => hhmin (Set.mem_univ h)) (fun h => hhmax (Set.mem_univ h))
      (fun h => slabLocalWeight_pos N β e₀ u h)
      (fun h => (hw_ratio h).1) (fun h => (hw_ratio h).2)
    have htanh_k : Real.tanh ((k : ℝ) * β) ≤ (k : ℝ) * Real.tanh β := tanh_natMul_le k hβ
    have htanh_nn : 0 ≤ Real.tanh ((k : ℝ) * β) := by
      have hkβ : 0 ≤ (k : ℝ) * β := mul_nonneg (Nat.cast_nonneg k) hβ
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_nonneg (by have := Real.exp_le_exp.mpr (show -((k : ℝ) * β) ≤ (k : ℝ) * β by linarith); linarith)
        (le_of_lt (Real.cosh_pos _))
    calc
      |slabGibbsUpdate N β e₀ F v - mid|
          ≤ Real.tanh ((k : ℝ) * β) * (MVal - mVal) := hboltz
      _ ≤ Real.tanh ((k : ℝ) * β) * coordOsc F e₀ :=
            mul_le_mul_of_nonneg_left hMm_le htanh_nn
      _ ≤ ((k : ℝ) * Real.tanh β) * coordOsc F e₀ :=
            mul_le_mul_of_nonneg_right htanh_k (coordOsc_nonneg hF e₀)
      _ = (k : ℝ) * Real.tanh β * coordOsc F e₀ := by ring
  linarith

/-- Temporal slice distance `|t - R|` from the central layer `t = R` of the temporal slab. -/
def slabLayerDist {b : ℕ} (R : ℕ) (e : SlabLink b R) : ℕ :=
  Int.natAbs ((e.1.1.1.val : ℤ) - (R : ℤ))

/-- Every boundary link of the same slab plaquette differs in `slabLayerDist` by at most `1`. -/
theorem slabLayerDist_le_succ_of_same_plaq {b R : ℕ}
    {p : SlabPlaquette b R} {e₀ e' : SlabLink b R}
    (h0 : e₀ ∈ slabBoundaryFinset p) (h1 : e' ∈ slabBoundaryFinset p) :
    slabLayerDist R e' ≤ slabLayerDist R e₀ + 1 := by
  have hrange : ∀ e ∈ slabBoundaryFinset p,
      p.1.1.1.val ≤ e.1.1.1.val ∧ e.1.1.1.val ≤ p.1.1.1.val + 1 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨idx, _, rfl⟩
    fin_cases idx
    · dsimp only [slabPlaqBoundaryLinks]; omega
    · dsimp only [slabPlaqBoundaryLinks]
      by_cases hμ : p.1.2.1.1 = 0
      · simp [hμ]
      · simp [hμ]
    · dsimp only [slabPlaqBoundaryLinks]; omega
    · dsimp only [slabPlaqBoundaryLinks]; omega
  have r0 := hrange e₀ h0
  have r1 := hrange e' h1
  unfold slabLayerDist
  omega

/-- Every non-interior (boundary) slab link lies at temporal slice `t = 0` or `t = 2R + 1`, hence
has `R ≤ slabLayerDist R e`. -/
theorem le_slabLayerDist_of_not_interior {b R : ℕ} {e : SlabLink b R}
    (hnot : ¬(isInteriorSlabLink R e = true)) :
    R ≤ slabLayerDist R e := by
  unfold isInteriorSlabLink at hnot
  by_cases hμ : e.1.2 = 0
  · simp [hμ] at hnot
  · simp only [hμ, ↓reduceIte, decide_eq_true_eq] at hnot
    have hlt : e.1.1.1.val < 2 * R + 2 := e.1.1.1.isLt
    unfold slabLayerDist
    omega

/-- Exponentially weighted total oscillation `Φ_r(F) = ∑_e r^{|t(e) - R|} δ_e(F)`. -/
noncomputable def weightedSlabOsc {N b R : ℕ} [NeZero b]
    (r : ℝ) (F : SlabConfig N b R → ℝ) : ℝ :=
  ∑ e : SlabLink b R, r ^ (slabLayerDist R e) * coordOsc F e

/-- **Weighted Oscillation Lyapunov Drop Under Interior Single-Link Gibbs Updates**:
For `0 ≤ β` and `1 ≤ r`, updating any interior slab link `e₀` decreases `weightedSlabOsc r F` by at
least `(1 - r * (18 * tanh β)) * (r ^ slabLayerDist R e₀ * coordOsc F e₀)`. -/
theorem weightedSlabOsc_slabGibbsUpdate_le (N : ℕ) {b R : ℕ} [NeZero b]
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 1 ≤ r) (e₀ : SlabLink b R)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    weightedSlabOsc r (slabGibbsUpdate N β e₀ F) ≤
      weightedSlabOsc r F -
        (1 - r * (18 * Real.tanh β)) * (r ^ (slabLayerDist R e₀) * coordOsc F e₀) := by
  unfold weightedSlabOsc
  have hsplit_new := Finset.add_sum_erase Finset.univ
    (fun e => r ^ (slabLayerDist R e) * coordOsc (slabGibbsUpdate N β e₀ F) e)
    (Finset.mem_univ e₀)
  have hsplit_old := Finset.add_sum_erase Finset.univ
    (fun e => r ^ (slabLayerDist R e) * coordOsc F e)
    (Finset.mem_univ e₀)
  rw [← hsplit_new, ← hsplit_old, coordOsc_slabGibbsUpdate_self, mul_zero, zero_add]
  let kFn : SlabLink b R → ℕ := fun e' =>
    ((slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p)).card
  have hstep : (∑ e' ∈ Finset.univ.erase e₀,
      r ^ (slabLayerDist R e') * coordOsc (slabGibbsUpdate N β e₀ F) e') ≤
      (∑ e' ∈ Finset.univ.erase e₀, r ^ (slabLayerDist R e') * coordOsc F e') +
        (∑ e' ∈ Finset.univ.erase e₀,
          r ^ (slabLayerDist R e') * (kFn e' : ℝ)) * (Real.tanh β * coordOsc F e₀) := by
    calc
      (∑ e' ∈ Finset.univ.erase e₀,
          r ^ (slabLayerDist R e') * coordOsc (slabGibbsUpdate N β e₀ F) e')
          ≤ ∑ e' ∈ Finset.univ.erase e₀,
              (r ^ (slabLayerDist R e') * coordOsc F e' +
                (r ^ (slabLayerDist R e') * (kFn e' : ℝ)) * (Real.tanh β * coordOsc F e₀)) := by
            refine Finset.sum_le_sum fun e' he' => ?_
            have hne : e' ≠ e₀ := Finset.ne_of_mem_erase he'
            have h1 := coordOsc_slabGibbsUpdate_ne N hβ e₀ e' hne hF
            have hr_nn : 0 ≤ r ^ (slabLayerDist R e') := pow_nonneg (by linarith) _
            have hm := mul_le_mul_of_nonneg_left h1 hr_nn
            dsimp only [kFn]
            linarith [show r ^ (slabLayerDist R e') *
                (coordOsc F e' + (kFn e' : ℝ) * Real.tanh β * coordOsc F e₀) =
              r ^ (slabLayerDist R e') * coordOsc F e' +
                (r ^ (slabLayerDist R e') * (kFn e' : ℝ)) * (Real.tanh β * coordOsc F e₀) by ring]
      _ = (∑ e' ∈ Finset.univ.erase e₀, r ^ (slabLayerDist R e') * coordOsc F e') +
            (∑ e' ∈ Finset.univ.erase e₀,
              r ^ (slabLayerDist R e') * (kFn e' : ℝ)) * (Real.tanh β * coordOsc F e₀) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  -- Double-count `∑_{e' ≠ e₀} r^{d(e')} k(e₀, e') ≤ 18 * r * r^{d(e₀)}`
  have h18 : (∑ e' ∈ Finset.univ.erase e₀, r ^ (slabLayerDist R e') * (kFn e' : ℝ)) ≤
      18 * r * r ^ (slabLayerDist R e₀) := by
    have hbip : (∑ e' ∈ Finset.univ.erase e₀, r ^ (slabLayerDist R e') * (kFn e' : ℝ)) =
        ∑ p ∈ slabIncidentPlaquettes e₀,
          ∑ e' ∈ (slabBoundaryFinset p).erase e₀, r ^ (slabLayerDist R e') := by
      have hk_eq : ∀ e' : SlabLink b R,
          r ^ (slabLayerDist R e') * (kFn e' : ℝ) =
            ∑ p ∈ slabIncidentPlaquettes e₀,
              if e' ∈ slabBoundaryFinset p then r ^ (slabLayerDist R e') else 0 := by
        intro e'
        dsimp only [kFn]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      simp_rw [hk_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.erase e₀).filter (fun e' => e' ∈ slabBoundaryFinset p) =
          (slabBoundaryFinset p).erase e₀ := by
        ext e'; simp [and_comm]
      rw [hfilt]
    rw [hbip]
    calc
      (∑ p ∈ slabIncidentPlaquettes e₀,
          ∑ e' ∈ (slabBoundaryFinset p).erase e₀, r ^ (slabLayerDist R e'))
          ≤ ∑ _p ∈ slabIncidentPlaquettes e₀, (3 * (r * r ^ (slabLayerDist R e₀))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_mem : e₀ ∈ slabBoundaryFinset p := (Finset.mem_filter.mp hp).2
            calc
              (∑ e' ∈ (slabBoundaryFinset p).erase e₀, r ^ (slabLayerDist R e'))
                  ≤ ∑ _e' ∈ (slabBoundaryFinset p).erase e₀, (r * r ^ (slabLayerDist R e₀)) := by
                    refine Finset.sum_le_sum fun e' he' => ?_
                    have hdist := slabLayerDist_le_succ_of_same_plaq hp_mem
                      (Finset.mem_of_mem_erase he')
                    have hpow := pow_le_pow_right₀ hr hdist
                    rw [pow_succ'] at hpow
                    exact hpow
              _ = (((slabBoundaryFinset p).erase e₀).card : ℝ) *
                    (r * r ^ (slabLayerDist R e₀)) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 3 * (r * r ^ (slabLayerDist R e₀)) := by
                    have hc3 : (((slabBoundaryFinset p).erase e₀).card : ℝ) ≤ 3 := by
                      exact_mod_cast card_erase_slabBoundaryFinset_le_three hp_mem
                    exact mul_le_mul_of_nonneg_right hc3 (by positivity)
      _ = ((slabIncidentPlaquettes e₀).card : ℝ) * (3 * (r * r ^ (slabLayerDist R e₀))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * (3 * (r * r ^ (slabLayerDist R e₀))) := by
            have hc6 : ((slabIncidentPlaquettes e₀).card : ℝ) ≤ 6 := by
              exact_mod_cast card_slabIncidentPlaquettes_le_six e₀
            exact mul_le_mul_of_nonneg_right hc6 (by positivity)
      _ = 18 * r * r ^ (slabLayerDist R e₀) := by ring
  have ht_nn : 0 ≤ Real.tanh β * coordOsc F e₀ := by
    have ht : 0 ≤ Real.tanh β := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_nonneg (by have := Real.exp_le_exp.mpr (show -β ≤ β by linarith); linarith)
        (le_of_lt (Real.cosh_pos β))
    exact mul_nonneg ht (coordOsc_nonneg hF e₀)
  have hmul18 := mul_le_mul_of_nonneg_right h18 ht_nn
  linarith

/-- **Unconditional Positive-Coupling Exponential Decay of the Finite-Size Plaquette Difference**:
For every `N : ℕ`, every torus size `b ≥ 4`, and every strong-coupling `0 ≤ β` satisfying the
Dobrushin uniqueness condition `18 * tanh β < 1`,
`|avgPlaquetteTrace N (halfTorusDim b) β - avgPlaquetteTrace N (isoDoubleTorusDim b) β| ≤
  8 * (18 * tanh β) ^ (b / 2 - 2)`. -/
theorem abs_avgPlaquetteTrace_halfTorus_sub_isoDoubleTorus_le
    (N b : ℕ) (hb : 4 ≤ b) {β : ℝ} (hβ : 0 ≤ β) (hDob : 18 * Real.tanh β < 1) :
    haveI : NeZero b := ⟨by omega⟩
    |avgPlaquetteTrace N (halfTorusDim b) β -
      avgPlaquetteTrace N (isoDoubleTorusDim b) β| ≤
      8 * (18 * Real.tanh β) ^ (b / 2 - 2) := by
  have : NeZero b := ⟨by omega⟩
  set R : ℕ := b / 2 - 1
  have hR1 : 1 ≤ R := by dsimp only [R]; omega
  have h2R_b : 2 * R + 2 ≤ b := by dsimp only [R]; omega
  have h2R_2b : 2 * R + 2 ≤ 2 * b := by omega
  let sCenter : SlabSite b R := (⟨R, by omega⟩, 0)
  let xHalf : Site4D (halfTorusDim b) := embedSlabSite b sCenter
  let xIso : Site4D (isoDoubleTorusDim b) := embedSlabSite (2 * b) sCenter
  rw [avgPlaquetteTrace_eq_avg_six_orientations N (halfTorusDim b) β xHalf,
    avgPlaquetteTrace_eq_avg_six_orientations N (isoDoubleTorusDim b) β xIso,
    ← sub_div, abs_div, show |(6 : ℝ)| = 6 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 6),
    ← Finset.sum_sub_distrib]
  -- Bound each of the `6` oriented planes rooted at `sCenter` by `8 * (18 * tanh β) ^ (R - 1)`
  suffices hplane : ∀ q : OrientedPlane4D,
      |wilsonExpectation N (halfTorusDim b) β (normalizedPlaquetteTrace ⟨(xHalf, q.1), q.2⟩) -
        wilsonExpectation N (isoDoubleTorusDim b) β (normalizedPlaquetteTrace ⟨(xIso, q.1), q.2⟩)| ≤
        8 * (18 * Real.tanh β) ^ (R - 1) by
    have hR_sub : R - 1 = b / 2 - 2 := by dsimp only [R]; omega
    rw [← hR_sub]
    calc
      |∑ q : OrientedPlane4D,
          (wilsonExpectation N (halfTorusDim b) β (normalizedPlaquetteTrace ⟨(xHalf, q.1), q.2⟩) -
            wilsonExpectation N (isoDoubleTorusDim b) β
              (normalizedPlaquetteTrace ⟨(xIso, q.1), q.2⟩))|
          ≤ ∑ q : OrientedPlane4D,
              |wilsonExpectation N (halfTorusDim b) β
                  (normalizedPlaquetteTrace ⟨(xHalf, q.1), q.2⟩) -
                wilsonExpectation N (isoDoubleTorusDim b) β
                  (normalizedPlaquetteTrace ⟨(xIso, q.1), q.2⟩)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : OrientedPlane4D, (8 * (18 * Real.tanh β) ^ (R - 1)) :=
            Finset.sum_le_sum fun q _ => hplane q
      _ = 8 * (18 * Real.tanh β) ^ (R - 1) * 6 := by
            simp [Finset.sum_const, card_orientedPlane4D, nsmul_eq_mul]; ring
  intro q
  -- Trivial `R = 1` case (`b = 4` or `5`, `R - 1 = 0`): `|⟨u₁⟩ - ⟨u₂⟩| ≤ 2 ≤ 8`
  by_cases hR_eq1 : R = 1
  · rw [hR_eq1]; norm_num
    have hbound_exp : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (p : Plaquette4D L),
        |wilsonExpectation N L β (normalizedPlaquetteTrace p)| ≤ 1 := by
      intro L _ p
      unfold wilsonExpectation
      rw [abs_div, abs_of_pos (partitionFunction_pos N L β),
        div_le_one (partitionFunction_pos N L β)]
      calc
        |∫ U : GaugeConfig N L, normalizedPlaquetteTrace p U * boltzmannWeight β U ∂(configHaar N L)|
            ≤ ∫ U : GaugeConfig N L,
                |normalizedPlaquetteTrace p U * boltzmannWeight β U| ∂(configHaar N L) := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun U : GaugeConfig N L => normalizedPlaquetteTrace p U * boltzmannWeight β U)
        _ ≤ ∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L) := by
              have htr_c : Continuous (normalizedPlaquetteTrace (N := N) p) := by
                unfold normalizedPlaquetteTrace
                have hsum : (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) =
                    fun U => ∑ i : Fin N, (((plaquetteHolonomy U p).1 i i).re) := by
                  funext U
                  change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomy U p).1 i i) = _
                  exact map_sum Complex.reAddGroupHom _ _
                refine Continuous.div_const ?_ _
                rw [hsum]
                refine continuous_finsetSum _ fun i _ => ?_
                have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
                  change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
                  exact (continuous_apply i).comp (continuous_apply i)
                exact Complex.continuous_re.comp
                  (hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)))
              refine integral_mono
                (((htr_c.mul (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun U => ?_
              rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
              exact mul_le_of_le_one_left (le_of_lt (boltzmannWeight_pos β U))
                (abs_normalizedPlaquetteTrace_le_one p U)
        _ = partitionFunction N L β := rfl
    have h1 := hbound_exp (halfTorusDim b) ⟨(xHalf, q.1), q.2⟩
    have h2 := hbound_exp (isoDoubleTorusDim b) ⟨(xIso, q.1), q.2⟩
    have htri := abs_sub
      (wilsonExpectation N (halfTorusDim b) β (normalizedPlaquetteTrace ⟨(xHalf, q.1), q.2⟩))
      (wilsonExpectation N (isoDoubleTorusDim b) β (normalizedPlaquetteTrace ⟨(xIso, q.1), q.2⟩))
    linarith
  · -- Main case `R ≥ 2` (`b ≥ 6`): greedy interior oscillation contraction on `SlabConfig N b R`
    have hR2 : 2 ≤ R := by omega
    let p0 : SlabPlaquette b R := ⟨(sCenter, q), by
      unfold isSlabPlaq
      by_cases hq0 : q.1.1 = 0
      · simp [hq0, sCenter]; omega
      · simp [hq0]⟩
    have hp0_half : embedSlabPlaq b p0 = ⟨(xHalf, q.1), q.2⟩ := rfl
    have hp0_iso : embedSlabPlaq (2 * b) p0 = ⟨(xIso, q.1), q.2⟩ := rfl
    let F0 : SlabConfig N b R → ℝ := fun u =>
      ((slabPlaqHolonomy u p0).1.trace.re) / (N : ℝ)
    have hF0_cont : Continuous F0 := continuous_slabPlaqTrace p0
    have hF0_half : (normalizedPlaquetteTrace (N := N) ⟨(xHalf, q.1), q.2⟩) =
        fun U => F0 (restrictToSlab b U) := by
      funext U
      unfold normalizedPlaquetteTrace F0
      rw [← hp0_half, plaquetteHolonomy_embedSlabPlaq]
    have hF0_iso : (normalizedPlaquetteTrace (N := N) ⟨(xIso, q.1), q.2⟩) =
        fun U => F0 (restrictToSlab (2 * b) U) := by
      funext U
      unfold normalizedPlaquetteTrace F0
      rw [← hp0_iso, plaquetteHolonomy_embedSlabPlaq]
    rw [hF0_half, hF0_iso]
    set Δq : ℝ := |wilsonExpectation N (halfTorusDim b) β (fun U => F0 (restrictToSlab b U)) -
      wilsonExpectation N (isoDoubleTorusDim b) β (fun U => F0 (restrictToSlab (2 * b) U))|
    set α : ℝ := 18 * Real.tanh β
    have hα_nn : 0 ≤ α := by
      dsimp only [α]
      have ht : 0 ≤ Real.tanh β := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
        exact div_nonneg (by have := Real.exp_le_exp.mpr (show -β ≤ β by linarith); linarith)
          (le_of_lt (Real.cosh_pos β))
      positivity
    -- Helper: for any continuous `G : SlabConfig N b R → ℝ`, difference of Gibbs expectations is
    -- bounded by `∑ e, coordOsc G e`
    have hexp_diff_le_osc : ∀ {G : SlabConfig N b R → ℝ}, Continuous G →
        |wilsonExpectation N (halfTorusDim b) β (fun U => G (restrictToSlab b U)) -
          wilsonExpectation N (isoDoubleTorusDim b) β (fun U => G (restrictToSlab (2 * b) U))| ≤
          ∑ e : SlabLink b R, coordOsc G e := by
      intro G hG
      set B_osc : ℝ := ∑ e : SlabLink b R, coordOsc G e
      let μ1 := configHaar N (halfTorusDim b)
      let μ2 := configHaar N (isoDoubleTorusDim b)
      set Z1 : ℝ := partitionFunction N (halfTorusDim b) β
      set Z2 : ℝ := partitionFunction N (isoDoubleTorusDim b) β
      have hZ1_pos : 0 < Z1 := partitionFunction_pos N (halfTorusDim b) β
      have hZ2_pos : 0 < Z2 := partitionFunction_pos N (isoDoubleTorusDim b) β
      -- Compare any two Gibbs expectations against a fixed point `G (restrictToSlab (2*b) U2)`
      have h1 : ∀ U2 : GaugeConfig N (isoDoubleTorusDim b),
          |wilsonExpectation N (halfTorusDim b) β (fun U1 => G (restrictToSlab b U1)) -
            G (restrictToSlab (2 * b) U2)| ≤ B_osc := by
        intro U2
        set c2 : ℝ := G (restrictToSlab (2 * b) U2)
        have hrew : wilsonExpectation N (halfTorusDim b) β (fun U1 => G (restrictToSlab b U1)) - c2 =
            (∫ U1, (G (restrictToSlab b U1) - c2) *
              boltzmannWeight β U1 ∂μ1) / Z1 := by
          apply (eq_div_iff (ne_of_gt hZ1_pos)).mpr
          have hintG : Integrable (fun U1 => G (restrictToSlab b U1) * boltzmannWeight β U1) μ1 :=
            ((hG.comp (continuous_restrictToSlab b)).mul
              (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hintC : Integrable (fun U1 => c2 * boltzmannWeight β U1) μ1 :=
            (continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have h1' : wilsonExpectation N (halfTorusDim b) β
              (fun U1 => G (restrictToSlab b U1)) * Z1 =
              ∫ U1, G (restrictToSlab b U1) * boltzmannWeight β U1 ∂μ1 :=
            div_mul_cancel₀ _ (ne_of_gt hZ1_pos)
          have h2' : c2 * Z1 = ∫ U1, c2 * boltzmannWeight β U1 ∂μ1 :=
            (integral_const_mul c2 _).symm
          rw [sub_mul, h1', h2', ← integral_sub hintG hintC]
          exact integral_congr_ae (Filter.Eventually.of_forall fun U1 => by ring)
        rw [hrew, abs_div, abs_of_pos hZ1_pos, div_le_iff₀ hZ1_pos]
        calc
          |∫ U1, (G (restrictToSlab b U1) - c2) * boltzmannWeight β U1 ∂μ1|
              ≤ ∫ U1, |(G (restrictToSlab b U1) - c2) * boltzmannWeight β U1| ∂μ1 := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (fun U1 => (G (restrictToSlab b U1) - c2) * boltzmannWeight β U1)
          _ ≤ ∫ U1, B_osc * boltzmannWeight β U1 ∂μ1 := by
                refine integral_mono
                  (((((hG.comp (continuous_restrictToSlab b)).sub continuous_const).mul
                    (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  fun U1 => ?_
                rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U1)]
                exact mul_le_mul_of_nonneg_right
                  (abs_sub_le_sum_coordOsc hG (restrictToSlab b U1) (restrictToSlab (2 * b) U2))
                  (le_of_lt (boltzmannWeight_pos β U1))
          _ = B_osc * Z1 := integral_const_mul _ _
      -- Integrate `U2` over the second Gibbs law
      set E1 : ℝ := wilsonExpectation N (halfTorusDim b) β (fun U1 => G (restrictToSlab b U1))
      have hrew2 : E1 - wilsonExpectation N (isoDoubleTorusDim b) β
          (fun U2 => G (restrictToSlab (2 * b) U2)) =
          (∫ U2, (E1 - G (restrictToSlab (2 * b) U2)) * boltzmannWeight β U2 ∂μ2) / Z2 := by
        apply (eq_div_iff (ne_of_gt hZ2_pos)).mpr
        have hintE : Integrable (fun U2 => E1 * boltzmannWeight β U2) μ2 :=
          (continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hintG : Integrable (fun U2 => G (restrictToSlab (2 * b) U2) * boltzmannWeight β U2) μ2 :=
          ((hG.comp (continuous_restrictToSlab (2 * b))).mul
            (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h1' : E1 * Z2 = ∫ U2, E1 * boltzmannWeight β U2 ∂μ2 :=
          (integral_const_mul E1 _).symm
        have h2' : wilsonExpectation N (isoDoubleTorusDim b) β
            (fun U2 => G (restrictToSlab (2 * b) U2)) * Z2 =
            ∫ U2, G (restrictToSlab (2 * b) U2) * boltzmannWeight β U2 ∂μ2 :=
          div_mul_cancel₀ _ (ne_of_gt hZ2_pos)
        rw [sub_mul, h1', h2', ← integral_sub hintE hintG]
        exact integral_congr_ae (Filter.Eventually.of_forall fun U2 => by ring)
      rw [hrew2, abs_div, abs_of_pos hZ2_pos, div_le_iff₀ hZ2_pos]
      calc
        |∫ U2, (E1 - G (restrictToSlab (2 * b) U2)) * boltzmannWeight β U2 ∂μ2|
            ≤ ∫ U2, |(E1 - G (restrictToSlab (2 * b) U2)) * boltzmannWeight β U2| ∂μ2 := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun U2 => (E1 - G (restrictToSlab (2 * b) U2)) * boltzmannWeight β U2)
        _ ≤ ∫ U2, B_osc * boltzmannWeight β U2 ∂μ2 := by
              refine integral_mono
                ((((continuous_const.sub (hG.comp (continuous_restrictToSlab (2 * b)))).mul
                  (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun U2 => ?_
              rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U2)]
              exact mul_le_mul_of_nonneg_right (h1 U2) (le_of_lt (boltzmannWeight_pos β U2))
        _ = B_osc * Z2 := integral_const_mul _ _
    -- Initial weighted oscillation bound `weightedSlabOsc r F0 ≤ 8 * r` for every `1 ≤ r`
    have hF0_init : ∀ {r : ℝ}, 1 ≤ r → weightedSlabOsc r F0 ≤ 8 * r := by
      intro r hr
      unfold weightedSlabOsc
      have hout_zero : ∀ e : SlabLink b R, e ∉ slabBoundaryFinset p0 → coordOsc F0 e = 0 := by
        intro e he
        have hle : coordOsc F0 e ≤ 0 := by
          refine coordOsc_le_of_forall F0 e le_rfl fun u g => ?_
          have hn : ∀ idx : Fin 4, slabPlaqBoundaryLinks p0 idx ≠ e := fun idx hidx =>
            he (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hidx⟩)
          have hsame : slabPlaqHolonomy (Function.update u e g) p0 = slabPlaqHolonomy u p0 := by
            unfold slabPlaqHolonomy
            rw [Function.update_of_ne (hn 0), Function.update_of_ne (hn 1),
              Function.update_of_ne (hn 2), Function.update_of_ne (hn 3)]
          dsimp only [F0]
          rw [hsame, sub_self, abs_zero]
        linarith [coordOsc_nonneg hF0_cont e]
      have hin_le : ∀ e ∈ slabBoundaryFinset p0,
          r ^ (slabLayerDist R e) * coordOsc F0 e ≤ 2 * r := by
        intro e he
        have hosc2 : coordOsc F0 e ≤ 2 := by
          refine coordOsc_le_of_forall F0 e (by norm_num) fun u g => ?_
          have htr1 : ∀ w : SlabConfig N b R, |F0 w| ≤ 1 := by
            intro w
            dsimp only [F0]
            by_cases hN0 : N = 0
            · subst hN0; norm_num
            · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
              rw [abs_div, abs_of_pos hNr, div_le_one hNr]
              exact abs_re_trace_le_dim_of_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp (slabPlaqHolonomy w p0).2).1)
          have h1 := htr1 (Function.update u e g)
          have h2 := htr1 u
          have htri := abs_sub (F0 (Function.update u e g)) (F0 u)
          linarith
        have hdist1 : slabLayerDist R e ≤ 1 := by
          rcases Finset.mem_image.mp he with ⟨idx, _, rfl⟩
          fin_cases idx
          · simp [slabLayerDist, slabPlaqBoundaryLinks, p0, sCenter]
          · dsimp only [slabPlaqBoundaryLinks, p0, sCenter]
            by_cases hμ : q.1.1 = 0
            · simp [hμ, slabLayerDist]
            · simp [hμ, slabLayerDist]
          · simp [slabLayerDist, slabPlaqBoundaryLinks, p0, sCenter]
          · simp [slabLayerDist, slabPlaqBoundaryLinks, p0, sCenter]
        have hr_pow : r ^ (slabLayerDist R e) ≤ r := by
          calc
            r ^ (slabLayerDist R e) ≤ r ^ 1 := pow_le_pow_right₀ hr hdist1
            _ = r := pow_one r
        calc
          r ^ (slabLayerDist R e) * coordOsc F0 e
              ≤ r * 2 := mul_le_mul hr_pow hosc2 (coordOsc_nonneg hF0_cont e) (by linarith)
          _ = 2 * r := by ring
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (SlabLink b R)))
        (p := fun e => e ∈ slabBoundaryFinset p0)
        (f := fun e => r ^ (slabLayerDist R e) * coordOsc F0 e)).symm
      rw [hsplit]
      have hfilt_in : Finset.univ.filter (fun e : SlabLink b R => e ∈ slabBoundaryFinset p0) =
          slabBoundaryFinset p0 := by ext e; simp
      rw [hfilt_in]
      have hout_sum : (∑ e ∈ Finset.univ.filter (fun e : SlabLink b R => e ∉ slabBoundaryFinset p0),
          r ^ (slabLayerDist R e) * coordOsc F0 e) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        rw [hout_zero e (Finset.mem_filter.mp he).2, mul_zero]
      rw [hout_sum, add_zero]
      calc
        (∑ e ∈ slabBoundaryFinset p0, r ^ (slabLayerDist R e) * coordOsc F0 e)
            ≤ ∑ _e ∈ slabBoundaryFinset p0, (2 * r) := Finset.sum_le_sum hin_le
        _ = ((slabBoundaryFinset p0).card : ℝ) * (2 * r) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (2 * r) := by
              have hc4 : ((slabBoundaryFinset p0).card : ℝ) ≤ 4 := by
                have : (slabBoundaryFinset p0).card ≤ 4 :=
                  Finset.card_image_le.trans (by simp)
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hc4 (by linarith)
        _ = 8 * r := by ring
    -- Key parametrized contraction bound: for every `s ∈ (α, 1)`, `Δq ≤ 8 * s ^ (R - 1)`
    have hparam : ∀ s : ℝ, α < s → s < 1 → Δq ≤ 8 * s ^ (R - 1) := by
      intro s hαs hs1
      have hs_pos : 0 < s := lt_of_le_of_lt hα_nn hαs
      let r : ℝ := s⁻¹
      have hr_gt1 : 1 < r := by
        dsimp only [r]
        rw [lt_inv_comm₀ zero_lt_one hs_pos]
        simpa using hs1
      have hr_ge1 : 1 ≤ r := le_of_lt hr_gt1
      have hrα_lt1 : r * α < 1 := by
        dsimp only [r]
        rw [inv_mul_lt_iff₀ hs_pos, mul_one]
        exact hαs
      have hgap_pos : 0 < 1 - r * α := sub_pos.mpr hrα_lt1
      let intSet : Finset (SlabLink b R) :=
        Finset.univ.filter (fun e => isInteriorSlabLink R e = true)
      let bdrySet : Finset (SlabLink b R) :=
        Finset.univ.filter (fun e => ¬(isInteriorSlabLink R e = true))
      have hint_ne : intSet.Nonempty := by
        let eWit : SlabLink b R := ⟨(sCenter, 0), by simp [isSlabLink, sCenter]; omega⟩
        refine ⟨eWit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rfl
      let greedyLink : (SlabConfig N b R → ℝ) → SlabLink b R := fun G =>
        Classical.choose (intSet.exists_max_image
          (fun e => r ^ (slabLayerDist R e) * coordOsc G e) hint_ne)
      have hgreedy_mem : ∀ G, greedyLink G ∈ intSet := fun G =>
        (Classical.choose_spec (intSet.exists_max_image
          (fun e => r ^ (slabLayerDist R e) * coordOsc G e) hint_ne)).1
      have hgreedy_max : ∀ G, ∀ e ∈ intSet,
          r ^ (slabLayerDist R e) * coordOsc G e ≤
            r ^ (slabLayerDist R (greedyLink G)) * coordOsc G (greedyLink G) := fun G =>
        (Classical.choose_spec (intSet.exists_max_image
          (fun e => r ^ (slabLayerDist R e) * coordOsc G e) hint_ne)).2
      let iterF : ℕ → SlabConfig N b R → ℝ := fun t =>
        Nat.recOn t F0 (fun _ G => slabGibbsUpdate N β (greedyLink G) G)
      have hiter_cont : ∀ t : ℕ, Continuous (iterF t) := by
        intro t
        induction t with
        | zero => exact hF0_cont
        | succ k ih => exact continuous_slabGibbsUpdate N β (greedyLink (iterF k)) ih
      have hiter_exp : ∀ (L0 : ℕ) [NeZero L0], 2 * R + 2 ≤ L0 → ∀ t : ℕ,
          wilsonExpectation N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) β
            (fun U => iterF t (restrictToSlab L0 U)) =
          wilsonExpectation N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) β
            (fun U => F0 (restrictToSlab L0 U)) := by
        intro L0 _ hL0 t
        induction t with
        | zero => rfl
        | succ k ih =>
          have hint_k : isInteriorSlabLink R (greedyLink (iterF k)) = true :=
            (Finset.mem_filter.mp (hgreedy_mem (iterF k))).2
          change wilsonExpectation N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) β
            (fun U => slabGibbsUpdate N β (greedyLink (iterF k)) (iterF k) (restrictToSlab L0 U)) = _
          rw [wilsonExpectation_slabGibbsUpdate N hL0 β hint_k (hiter_cont k), ih]
      let M : ℕ → ℝ := fun t =>
        r ^ (slabLayerDist R (greedyLink (iterF t))) * coordOsc (iterF t) (greedyLink (iterF t))
      have hM_nn : ∀ t, 0 ≤ M t := fun t =>
        mul_nonneg (pow_nonneg (by linarith) _) (coordOsc_nonneg (hiter_cont t) _)
      have hdrop : ∀ t, weightedSlabOsc r (iterF (t + 1)) ≤
          weightedSlabOsc r (iterF t) - (1 - r * α) * M t := fun t =>
        weightedSlabOsc_slabGibbsUpdate_le N hβ hr_ge1 (greedyLink (iterF t)) (hiter_cont t)
      have hmono_W : ∀ t, weightedSlabOsc r (iterF t) ≤ 8 * r := by
        intro t
        induction t with
        | zero => exact hF0_init hr_ge1
        | succ k ih =>
          have hd := hdrop k
          have hnn : 0 ≤ (1 - r * α) * M k := mul_nonneg (le_of_lt hgap_pos) (hM_nn k)
          linarith
      have htele : ∀ T : ℕ, (1 - r * α) * (∑ t ∈ Finset.range T, M t) ≤ 8 * r := by
        intro T
        suffices h1 : (1 - r * α) * (∑ t ∈ Finset.range T, M t) +
            weightedSlabOsc r (iterF T) ≤ weightedSlabOsc r F0 by
          have hW_nn : 0 ≤ weightedSlabOsc r (iterF T) :=
            Finset.sum_nonneg fun e _ =>
              mul_nonneg (pow_nonneg (by linarith) _) (coordOsc_nonneg (hiter_cont T) e)
          linarith [hF0_init hr_ge1]
        induction T with
        | zero => simp; rfl
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add]
          linarith [hdrop k]
      -- Bound `Δq ≤ 8 * s^(R - 1) + ε` for every `ε > 0` by picking `T` large
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set C_num : ℝ := (intSet.card : ℝ) * (8 * r) / (1 - r * α)
      have hC_nn : 0 ≤ C_num := by positivity
      obtain ⟨T, hT_gt⟩ := exists_nat_gt (C_num / ε)
      have hT_pos_nat : 1 ≤ T := by
        by_contra hT0
        have h0 : T = 0 := by omega
        subst h0
        simp at hT_gt
        have : 0 ≤ C_num / ε := div_nonneg hC_nn (le_of_lt hε)
        linarith
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Pigeonhole: some `t ∈ Finset.range T` has `M t ≤ (8 * r) / ((1 - r * α) * T)`
      obtain ⟨t, ht_mem, ht_le⟩ : ∃ t ∈ Finset.range T,
          M t ≤ (8 * r) / ((1 - r * α) * (T : ℝ)) := by
        by_contra hall
        have hgt : ∀ t ∈ Finset.range T, (8 * r) / ((1 - r * α) * (T : ℝ)) < M t := by
          intro t ht
          by_contra hnot_lt
          exact hall ⟨t, ht, not_lt.mp hnot_lt⟩
        have hsum_gt : ∑ _t ∈ Finset.range T, ((8 * r) / ((1 - r * α) * (T : ℝ))) <
            ∑ t ∈ Finset.range T, M t :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hgt
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
        have hmul_gt := mul_lt_mul_of_pos_left hsum_gt hgap_pos
        have hsimp : (1 - r * α) * ((T : ℝ) * ((8 * r) / ((1 - r * α) * (T : ℝ)))) = 8 * r := by
          field_simp [ne_of_gt hgap_pos, ne_of_gt hT_pos]
        rw [hsimp] at hmul_gt
        linarith [htele T]
      -- Bound `Δq` at step `t`
      have hΔ_t : Δq ≤ ∑ e : SlabLink b R, coordOsc (iterF t) e := by
        dsimp only [Δq]
        rw [← hiter_exp b h2R_b t, ← hiter_exp (2 * b) h2R_2b t]
        exact hexp_diff_le_osc (hiter_cont t)
      have hpart : (∑ e : SlabLink b R, coordOsc (iterF t) e) =
          (∑ e ∈ intSet, coordOsc (iterF t) e) + (∑ e ∈ bdrySet, coordOsc (iterF t) e) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun e => isInteriorSlabLink R e = true) _).symm
      have hint_sum : (∑ e ∈ intSet, coordOsc (iterF t) e) ≤ (intSet.card : ℝ) * M t := by
        calc
          (∑ e ∈ intSet, coordOsc (iterF t) e)
              ≤ ∑ _e ∈ intSet, M t := by
                refine Finset.sum_le_sum fun e he => ?_
                have h1 : 1 ≤ r ^ (slabLayerDist R e) := one_le_pow₀ hr_ge1
                have h2 : coordOsc (iterF t) e ≤
                    r ^ (slabLayerDist R e) * coordOsc (iterF t) e := by
                  nlinarith [coordOsc_nonneg (hiter_cont t) e]
                exact h2.trans (hgreedy_max (iterF t) e he)
          _ = (intSet.card : ℝ) * M t := by simp [Finset.sum_const, nsmul_eq_mul]
      have hbdry_sum : (∑ e ∈ bdrySet, coordOsc (iterF t) e) ≤ 8 * s ^ (R - 1) := by
        have hrR_pos : 0 < r ^ R := pow_pos (by linarith) R
        have h1 : r ^ R * (∑ e ∈ bdrySet, coordOsc (iterF t) e) ≤ 8 * r := by
          rw [Finset.mul_sum]
          calc
            (∑ e ∈ bdrySet, r ^ R * coordOsc (iterF t) e)
                ≤ ∑ e ∈ bdrySet, r ^ (slabLayerDist R e) * coordOsc (iterF t) e := by
                  refine Finset.sum_le_sum fun e he => ?_
                  have hdist := le_slabLayerDist_of_not_interior (Finset.mem_filter.mp he).2
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_ge1 hdist)
                    (coordOsc_nonneg (hiter_cont t) e)
            _ ≤ ∑ e : SlabLink b R, r ^ (slabLayerDist R e) * coordOsc (iterF t) e :=
                  Finset.sum_le_univ_sum_of_nonneg fun e =>
                    mul_nonneg (pow_nonneg (by linarith) _) (coordOsc_nonneg (hiter_cont t) e)
            _ = weightedSlabOsc r (iterF t) := rfl
            _ ≤ 8 * r := hmono_W t
        have hdiv : (∑ e ∈ bdrySet, coordOsc (iterF t) e) ≤ (8 * r) / (r ^ R) := by
          rw [le_div_iff₀ hrR_pos, mul_comm]
          exact h1
        have hpow_eq : (8 * r) / (r ^ R) = 8 * s ^ (R - 1) := by
          dsimp only [r]
          have hR_split : R = (R - 1) + 1 := by omega
          conv_lhs => rw [hR_split, pow_succ]
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hinv_ne : s⁻¹ ≠ 0 := inv_ne_zero hs_ne
          rw [inv_pow]
          have hpow_ne : (s ^ (R - 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hs_ne)
          field_simp [hs_ne, hinv_ne, hpow_ne]
        linarith
      have hint_eps : (intSet.card : ℝ) * M t ≤ ε := by
        calc
          (intSet.card : ℝ) * M t
              ≤ (intSet.card : ℝ) * ((8 * r) / ((1 - r * α) * (T : ℝ))) :=
                mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg _)
          _ = C_num / (T : ℝ) := by
                dsimp only [C_num]
                field_simp [ne_of_gt hgap_pos, ne_of_gt hT_pos]
          _ ≤ ε := by
                rw [div_le_iff₀ hT_pos]
                have hgt' := (div_lt_iff₀ hε).mp hT_gt
                linarith
      linarith [hΔ_t, hpart, hint_sum, hbdry_sum, hint_eps]
    -- Let `s_n = α + (1 - α) / (n + 2) → α` in `Δq ≤ 8 * s_n ^ (R - 1)`
    let sSeq : ℕ → ℝ := fun n => α + (1 - α) / ((n : ℝ) + 2)
    have hs_tend : Filter.Tendsto sSeq Filter.atTop (𝓝 α) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 - α) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have hden : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hden
      simpa only [sSeq, add_zero] using tendsto_const_nhds.add h0
    have hpow_tend : Filter.Tendsto (fun n : ℕ => 8 * (sSeq n) ^ (R - 1))
        Filter.atTop (𝓝 (8 * α ^ (R - 1))) :=
      tendsto_const_nhds.mul (hs_tend.pow (R - 1))
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hpow_tend fun n => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : α < sSeq n := by
      dsimp only [sSeq]
      have : 0 < (1 - α) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hDob) hn_pos
      linarith
    have h2 : sSeq n < 1 := by
      dsimp only [sSeq]
      have hdiv_lt : (1 - α) / ((n : ℝ) + 2) < 1 - α :=
        div_lt_self (sub_pos.mpr hDob)
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
      linarith
    exact hparam (sSeq n) h1 h2

/-- **Unconditional Positive-Coupling Strong-Coupling Exponential Decay of `a_N(b; β)`**:
For every `N : ℕ`, every torus size `b ≥ 4`, and every positive coupling `0 ≤ β` with
`18 * tanh β < 1` (`β < artanh(1/18) ≈ 0.055613`), the single-torus partition-function defect
satisfies
`|singleTorusPartitionDefect N b β| ≤ 384 * b⁴ * β * (18 * tanh β) ^ (b / 2 - 2)`. -/
theorem abs_singleTorusPartitionDefect_le_strongCoupling
    (N b : ℕ) (hb : 4 ≤ b) {β : ℝ} (hβ : 0 ≤ β) (hDob : 18 * Real.tanh β < 1) :
    haveI : NeZero b := ⟨by omega⟩
    |singleTorusPartitionDefect N b β| ≤
      384 * (b : ℝ) ^ 4 * β * (18 * Real.tanh β) ^ (b / 2 - 2) := by
  have : NeZero b := ⟨by omega⟩
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [singleTorusPartitionDefect_zero]
    simp
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hdiff_all : Differentiable ℝ (singleTorusPartitionDefect N b) :=
      fun x => (hasDerivAt_singleTorusPartitionDefect N b x).differentiableAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (singleTorusPartitionDefect N b)
      (fun x => 48 * (b : ℝ) ^ 4 *
        (avgPlaquetteTrace N (halfTorusDim b) x - avgPlaquetteTrace N (isoDoubleTorusDim b) x))
      hβ_pos hdiff_all.continuous.continuousOn
      (fun x _ => hasDerivAt_singleTorusPartitionDefect N b x)
    rw [Set.mem_Ioo] at hc_mem
    -- Monotonicity `0 ≤ tanh c ≤ tanh β` on `0 < c < β`
    have htanh_mono : ∀ {x y : ℝ}, x ≤ y → Real.tanh x ≤ Real.tanh y := by
      intro x y hxy
      have halt : ∀ z : ℝ, Real.tanh z = 1 - 2 / (Real.exp (2 * z) + 1) := by
        intro z
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have hexp2 : Real.exp (2 * z) = Real.exp z * Real.exp z := by
          rw [← Real.exp_add]; ring_nf
        rw [Real.exp_neg, hexp2]
        have hz_pos : 0 < Real.exp z := Real.exp_pos z
        have hz_ne : Real.exp z ≠ 0 := ne_of_gt hz_pos
        have hd1 : Real.exp z + (Real.exp z)⁻¹ ≠ 0 := ne_of_gt (add_pos hz_pos (inv_pos.mpr hz_pos))
        have hd2 : Real.exp z * Real.exp z + 1 ≠ 0 := by positivity
        field_simp [hz_ne, hd1, hd2]
        ring
      rw [halt x, halt y]
      have hexp_le : Real.exp (2 * x) ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
      have hdiv_le : 2 / (Real.exp (2 * y) + 1) ≤ 2 / (Real.exp (2 * x) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hc_nn : 0 ≤ c := le_of_lt hc_mem.1
    have htc_nn : 0 ≤ 18 * Real.tanh c := by
      have h0 : (0 : ℝ) = Real.tanh 0 := by simp
      have := htanh_mono hc_nn
      rw [← h0] at this
      linarith
    have htc_le : 18 * Real.tanh c ≤ 18 * Real.tanh β := by
      linarith [htanh_mono (le_of_lt hc_mem.2)]
    have hc_Dob : 18 * Real.tanh c < 1 := lt_of_le_of_lt htc_le hDob
    have hplaq_c := abs_avgPlaquetteTrace_halfTorus_sub_isoDoubleTorus_le N b hb hc_nn hc_Dob
    have hpow_le : (18 * Real.tanh c) ^ (b / 2 - 2) ≤ (18 * Real.tanh β) ^ (b / 2 - 2) :=
      pow_le_pow_left₀ htc_nn htc_le _
    rw [singleTorusPartitionDefect_zero, sub_zero, sub_zero, eq_div_iff (ne_of_gt hβ_pos)] at hc_eq
    rw [← hc_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 48 * (b : ℝ) ^ 4),
      abs_of_pos hβ_pos]
    calc
      48 * (b : ℝ) ^ 4 *
          |avgPlaquetteTrace N (halfTorusDim b) c - avgPlaquetteTrace N (isoDoubleTorusDim b) c| * β
          ≤ 48 * (b : ℝ) ^ 4 * (8 * (18 * Real.tanh c) ^ (b / 2 - 2)) * β := by
            refine mul_le_mul_of_nonneg_right ?_ hβ
            exact mul_le_mul_of_nonneg_left hplaq_c (by positivity)
      _ ≤ 48 * (b : ℝ) ^ 4 * (8 * (18 * Real.tanh β) ^ (b / 2 - 2)) * β := by
            refine mul_le_mul_of_nonneg_right ?_ hβ
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity)
      _ = 384 * (b : ℝ) ^ 4 * β * (18 * Real.tanh β) ^ (b / 2 - 2) := by ring

/-- **Unconditional Large-Volume Collapse `lim_{b → ∞} a_N(b; β) = 0` at Positive Strong Coupling**:
For every `N : ℕ` and every `0 ≤ β` with `18 * tanh β < 1`, the single-torus partition-function
defect `a_N(b; β)` converges to `0` as `b → ∞` (in particular falling strictly below `0.01 < a_crit`
for all sufficiently large `b`). -/
theorem tendsto_singleTorusPartitionDefect_atTop_zero
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hDob : 18 * Real.tanh β < 1) :
    Filter.Tendsto
      (fun b : ℕ => if h : b = 0 then 0 else
        @singleTorusPartitionDefect N b ⟨h⟩ β)
      Filter.atTop (𝓝 0) := by
  set q : ℝ := 18 * Real.tanh β
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have ht : 0 ≤ Real.tanh β := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_nonneg (by have := Real.exp_le_exp.mpr (show -β ≤ β by linarith); linarith)
        (le_of_lt (Real.cosh_pos β))
    positivity
  -- Dominating sequence `g b = 384 * b^4 * β * q^(b/2 - 2) → 0`
  let g : ℕ → ℝ := fun b => 384 * (b : ℝ) ^ 4 * β * q ^ (b / 2 - 2)
  have hg_tend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    by_cases hq0 : q = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 6] with b hb
      have hk : b / 2 - 2 ≠ 0 := by omega
      dsimp only [g]
      rw [hq0, zero_pow hk, mul_zero]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hinv_gt1 : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hDob
      -- Use `(k : ℝ)^4 / (q⁻¹)^k → 0` composed with `k(b) = b / 2 - 2 → ∞`
      have hbase : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ 4 / (q⁻¹) ^ k)
          Filter.atTop (𝓝 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt 4 hinv_gt1
      have hk_atTop : Filter.Tendsto (fun b : ℕ => b / 2 - 2) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro m
        refine ⟨2 * (m + 2), fun b hb => by omega⟩
      have hcomp := hbase.comp hk_atTop
      -- For `b ≥ 12`, `b ≤ 4 * (b / 2 - 2)`, so `g b ≤ (384 * 256 * β) * ((k b)^4 / (q⁻¹)^(k b))`
      let upper : ℕ → ℝ := fun b =>
        (384 * 256 * β) * (((b / 2 - 2 : ℕ) : ℝ) ^ 4 / (q⁻¹) ^ (b / 2 - 2))
      have hupper_tend : Filter.Tendsto upper Filter.atTop (𝓝 0) := by
        have hm : Filter.Tendsto (fun b : ℕ => (384 * 256 * β) *
            (((fun k : ℕ => (k : ℝ) ^ 4 / (q⁻¹) ^ k) ∘ (fun b : ℕ => b / 2 - 2)) b))
            Filter.atTop (𝓝 ((384 * 256 * β) * 0)) :=
          tendsto_const_nhds.mul hcomp
        rw [mul_zero] at hm
        exact hm.congr (fun _ => rfl)
      refine squeeze_zero_norm' ?_ hupper_tend
      filter_upwards [Filter.eventually_ge_atTop 12] with b hb
      have hgnn : 0 ≤ g b := by dsimp only [g]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hgnn]
      dsimp only [g, upper]
      have hb_le : (b : ℝ) ≤ 4 * ((b / 2 - 2 : ℕ) : ℝ) := by
        have hnat : b ≤ 4 * (b / 2 - 2) := by omega
        exact_mod_cast hnat
      have hb4_le : (b : ℝ) ^ 4 ≤ 256 * ((b / 2 - 2 : ℕ) : ℝ) ^ 4 := by
        calc
          (b : ℝ) ^ 4 ≤ (4 * ((b / 2 - 2 : ℕ) : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 4
          _ = 256 * ((b / 2 - 2 : ℕ) : ℝ) ^ 4 := by ring
      have hq_pow : q ^ (b / 2 - 2) = 1 / (q⁻¹) ^ (b / 2 - 2) := by
        rw [inv_pow, one_div, inv_inv]
      rw [hq_pow]
      calc
        384 * (b : ℝ) ^ 4 * β * (1 / (q⁻¹) ^ (b / 2 - 2))
            ≤ 384 * (256 * ((b / 2 - 2 : ℕ) : ℝ) ^ 4) * β * (1 / (q⁻¹) ^ (b / 2 - 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ hβ
              exact mul_le_mul_of_nonneg_left hb4_le (by norm_num)
        _ = 384 * 256 * β * (((b / 2 - 2 : ℕ) : ℝ) ^ 4 / (q⁻¹) ^ (b / 2 - 2)) := by ring
  refine squeeze_zero_norm' ?_ hg_tend
  filter_upwards [Filter.eventually_ge_atTop 4] with b hb
  have hb_ne : b ≠ 0 := by omega
  simp only [hb_ne, ↓reduceDIte, Real.norm_eq_abs]
  exact abs_singleTorusPartitionDefect_le_strongCoupling N b hb hβ hDob

end SlabClassicalDecidable

/-- **Unconditional `a_N(b; β) ≤ 0.01` Threshold Theorem at Positive Strong Coupling**:
For every `N : ℕ` and every positive coupling `0 ≤ β` satisfying `18 * tanh β < 1`, there exists an
explicit cutoff `B ≥ 1` such that `|singleTorusPartitionDefect N b β| ≤ 1 / 100` (in particular
`singleTorusPartitionDefect N b β ≤ 0.01 < a_crit`) for all torus sizes `b ≥ B`. -/
theorem exists_abs_singleTorusPartitionDefect_le_one_hundredth
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hDob : 18 * Real.tanh β < 1) :
    ∃ B : ℕ, ∃ (hB : 1 ≤ B), ∀ (b : ℕ) (hb : B ≤ b),
      haveI : NeZero b := ⟨by omega⟩
      |singleTorusPartitionDefect N b β| ≤ (1 : ℝ) / 100 := by
  have htend := tendsto_singleTorusPartitionDefect_atTop_zero N hβ hDob
  rcases (Metric.tendsto_atTop.mp htend) ((1 : ℝ) / 100) (by norm_num) with ⟨B0, hB0⟩
  refine ⟨max 1 B0, le_max_left 1 B0, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_left 1 B0) hb
  have hb_ne : b ≠ 0 := by omega
  have hlt := hB0 b (le_trans (le_max_right 1 B0) hb)
  rw [Real.dist_eq, sub_zero] at hlt
  simp only [hb_ne, ↓reduceDIte] at hlt
  exact le_of_lt hlt

/-- **Three-Piece Vertical-Ray Scale-Bridging Master Bound for `a_N(b; β)`**:
For every `N : ℕ`, every torus size `b ≥ 4`, and every decomposition `0 ≤ β₀ ≤ β₁ ≤ β` of the
vertical coupling ray into:
1. a positive strong-coupling anchor `[0, β₀]` with `18 * tanh β₀ < 1` (unconditionally bounded by
   `384 * b⁴ * β₀ * (18 * tanh β₀) ^ (b / 2 - 2)`),
2. a fixed bare-coupling intermediate crossover valley `[β₀, β₁]` with finite-size plaquette excess
   `avgPlaquetteTrace(b, 2b³; β') - avgPlaquetteTrace([2b]⁴; β') ≤ ε_valley`, and
3. a physical scaling window `[β₁, β]` (of `O(1)` width `β - β₁` along `L(β) ≍ D / a(β)`) with
   plaquette excess `≤ ε_scale`,
the single-torus partition-function defect satisfies
`singleTorusPartitionDefect N b β ≤
  384 * b⁴ * β₀ * (18 * tanh β₀) ^ (b / 2 - 2) +
  48 * b⁴ * (β₁ - β₀) * ε_valley + 48 * b⁴ * (β - β₁) * ε_scale`. -/
theorem singleTorusPartitionDefect_le_threePiece_verticalRay
    (N b : ℕ) (hb : 4 ≤ b) {β₀ β₁ β ε_valley ε_scale : ℝ}
    (hβ₀ : 0 ≤ β₀) (hDob₀ : 18 * Real.tanh β₀ < 1)
    (h₀₁ : β₀ ≤ β₁) (h₁₂ : β₁ ≤ β)
    (hvalley : ∀ β' ∈ Set.Icc β₀ β₁,
      haveI : NeZero b := ⟨by omega⟩
      avgPlaquetteTrace N (halfTorusDim b) β' -
        avgPlaquetteTrace N (isoDoubleTorusDim b) β' ≤ ε_valley)
    (hscale : ∀ β' ∈ Set.Icc β₁ β,
      haveI : NeZero b := ⟨by omega⟩
      avgPlaquetteTrace N (halfTorusDim b) β' -
        avgPlaquetteTrace N (isoDoubleTorusDim b) β' ≤ ε_scale) :
    haveI : NeZero b := ⟨by omega⟩
    singleTorusPartitionDefect N b β ≤
      384 * (b : ℝ) ^ 4 * β₀ * (18 * Real.tanh β₀) ^ (b / 2 - 2) +
        48 * (b : ℝ) ^ 4 * (β₁ - β₀) * ε_valley +
        48 * (b : ℝ) ^ 4 * (β - β₁) * ε_scale := by
  have : NeZero b := ⟨by omega⟩
  have hpiece1 : singleTorusPartitionDefect N b β₀ ≤
      384 * (b : ℝ) ^ 4 * β₀ * (18 * Real.tanh β₀) ^ (b / 2 - 2) :=
    (le_abs_self _).trans (abs_singleTorusPartitionDefect_le_strongCoupling N b hb hβ₀ hDob₀)
  have hpiece2 : singleTorusPartitionDefect N b β₁ ≤
      singleTorusPartitionDefect N b β₀ + 48 * (b : ℝ) ^ 4 * (β₁ - β₀) * ε_valley :=
    singleTorusPartitionDefect_le_of_anchor_and_plaquetteExcess N b h₀₁ hvalley
  have hpiece3 : singleTorusPartitionDefect N b β ≤
      singleTorusPartitionDefect N b β₁ + 48 * (b : ℝ) ^ 4 * (β - β₁) * ε_scale :=
    singleTorusPartitionDefect_le_of_anchor_and_plaquetteExcess N b h₁₂ hscale
  linarith

/-! ## Section 4: Quarter-Cut Isotropic `χ² ≥ tanh a`, Opposite-Cut Bhattacharyya / TV Bounds,
    and Circular `χ²` Trace Convexity -/

/-- **Quarter-Cut Isotropic `χ²` Lower Bound `Δ ≥ tanh a` (Finite-Spectrum Transfer Form)**:
Let `s : ι → ℝ` (`s i ≥ 0`, representing normalized half-period transfer squares `λ_i² / √z_{2b}`)
satisfy `∑ i, (s i) ^ 2 = 1`, so the partition-function defect is `a = log (∑ i, s i)`.
Let `(α, μ)` carry `L²(μ)`-unit-norm eigenfunctions `ψ : ι → α → ℝ` (`∫ (ψ i x)² ∂μ = 1`) with
strictly positive marginal density `ν(x) = ∑ i, (s i)² (ψ i x)² > 0`, and let
`B(x, y) = (∑ i, √(s i) ψ i x ψ i y) * (∑ j, (s j)^{3/2} ψ j x ψ j y) / √(ν x * ν y)`
be the quarter-cut (`b / 2` vs `3b / 2`) normalized conditional kernel, whose Hilbert–Schmidt
excess is `Δ = (∫ x, ∫ y, B(x, y)² ∂μ ∂μ) - 1`. Then `Real.tanh (Real.log (∑ i, s i)) ≤ Δ`. -/
theorem quarterCut_chiSq_ge_tanh_partitionDefect
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (s : ι → ℝ) (ψ : ι → α → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i)
    (hs_norm : ∑ i : ι, (s i) ^ 2 = 1)
    (hψ_cont : ∀ i, Continuous (ψ i))
    (hψ_unit : ∀ i, ∫ x, (ψ i x) ^ 2 ∂μ = 1)
    (hν_pos : ∀ x, 0 < ∑ i : ι, (s i) ^ 2 * (ψ i x) ^ 2) :
    let ν : α → ℝ := fun x => ∑ i : ι, (s i) ^ 2 * (ψ i x) ^ 2
    let K1 : α → α → ℝ := fun x y => ∑ i : ι, Real.sqrt (s i) * ψ i x * ψ i y
    let K3 : α → α → ℝ := fun x y => ∑ j : ι, (Real.sqrt (s j) * s j) * ψ j x * ψ j y
    let B : α → α → ℝ := fun x y => (K1 x y * K3 x y) / Real.sqrt (ν x * ν y)
    let Δ : ℝ := (∫ x, ∫ y, (B x y) ^ 2 ∂μ ∂μ) - 1
    Real.tanh (Real.log (∑ i : ι, s i)) ≤ Δ := by
  intro ν K1 K3 B Δ
  have hint_c : ∀ {f : α → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hν_cont : Continuous ν :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hψ_cont i).pow 2)
  let f : ι → ι → α → ℝ := fun i j x => (ψ i x * ψ j x) / Real.sqrt (ν x)
  have hf_cont : ∀ i j, Continuous (f i j) := fun i j =>
    ((hψ_cont i).mul (hψ_cont j)).div (Real.continuous_sqrt.comp hν_cont)
      (fun x => ne_of_gt (Real.sqrt_pos.mpr (hν_pos x)))
  have hf_symm : ∀ i j x, f i j x = f j i x := fun i j x => by
    dsimp only [f]; ring
  let w : ι → ι → ℝ := fun i j => (1 / 2 : ℝ) * Real.sqrt (s i * s j) * (s i + s j)
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j => by
    dsimp only [w]
    have h1 : 0 ≤ Real.sqrt (s i * s j) := Real.sqrt_nonneg _
    have h2 : 0 ≤ s i + s j := add_nonneg (hs_nn i) (hs_nn j)
    positivity
  have hw_symm : ∀ i j, w i j = w j i := fun i j => by
    dsimp only [w]
    rw [mul_comm (s i) (s j), add_comm (s i) (s j)]
  -- Symmetrized rank-one expansion of `B x y`
  have hB_eq : ∀ x y, B x y = ∑ i : ι, ∑ j : ι, w i j * f i j x * f i j y := by
    intro x y
    have hraw : B x y =
        ∑ i : ι, ∑ j : ι, (Real.sqrt (s i * s j) * s j) * f i j x * f i j y := by
      dsimp only [B, K1, K3, f]
      rw [Real.sqrt_mul (le_of_lt (hν_pos x)), Finset.sum_mul]
      have hdiv : (∑ i : ι, (Real.sqrt (s i) * ψ i x * ψ i y) *
          ∑ j : ι, (Real.sqrt (s j) * s j) * ψ j x * ψ j y) /
          (Real.sqrt (ν x) * Real.sqrt (ν y)) =
          ∑ i : ι, ∑ j : ι,
            ((Real.sqrt (s i) * ψ i x * ψ i y) * ((Real.sqrt (s j) * s j) * ψ j x * ψ j y)) /
            (Real.sqrt (ν x) * Real.sqrt (ν y)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
      rw [hdiv]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Real.sqrt_mul (hs_nn i)]
      have hnx : Real.sqrt (ν x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hν_pos x))
      have hny : Real.sqrt (ν y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hν_pos y))
      field_simp [hnx, hny]
    have hswap : (∑ i : ι, ∑ j : ι, (Real.sqrt (s i * s j) * s j) * f i j x * f i j y) =
        ∑ i : ι, ∑ j : ι, (Real.sqrt (s i * s j) * s i) * f i j x * f i j y := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (s j) (s i), hf_symm j i x, hf_symm j i y]
    have htwice : 2 * B x y =
        ∑ i : ι, ∑ j : ι, (2 * w i j) * f i j x * f i j y := by
      have h1 : 2 * B x y =
          (∑ i : ι, ∑ j : ι, (Real.sqrt (s i * s j) * s j) * f i j x * f i j y) +
          (∑ i : ι, ∑ j : ι, (Real.sqrt (s i * s j) * s i) * f i j x * f i j y) := by
        linarith [hraw, hswap]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]
      ring
    have hsum2 : (∑ i : ι, ∑ j : ι, (2 * w i j) * f i j x * f i j y) =
        2 * ∑ i : ι, ∑ j : ι, w i j * f i j x * f i j y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  -- Pairwise overlap matrix `O (i, j) (k, l) = ∫ x, f i j x * f k l x ∂μ`
  let P := ι × ι
  let O : P → P → ℝ := fun p q => ∫ x, f p.1 p.2 x * f q.1 q.2 x ∂μ
  let W : P → ℝ := fun p => w p.1 p.2
  have hB2_int : (∫ x, ∫ y, (B x y) ^ 2 ∂μ ∂μ) =
      ∑ p : P, ∑ q : P, W p * W q * (O p q) ^ 2 := by
    have hBp : ∀ x y, (B x y) ^ 2 =
        ∑ p : P, ∑ q : P, (W p * W q * (f p.1 p.2 x * f q.1 q.2 x)) *
          (f p.1 p.2 y * f q.1 q.2 y) := by
      intro x y
      have hsumP : B x y = ∑ p : P, W p * f p.1 p.2 x * f p.1 p.2 y := by
        rw [hB_eq, ← Fintype.sum_prod_type']
      rw [hsumP, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    have hinner : ∀ x, (∫ y, (B x y) ^ 2 ∂μ) =
        ∑ p : P, ∑ q : P, (W p * W q * (f p.1 p.2 x * f q.1 q.2 x)) * O p q := by
      intro x
      simp_rw [hBp x]
      rw [integral_finsetSum (Finset.univ : Finset P)
        (f := fun p y => ∑ q : P, (W p * W q * (f p.1 p.2 x * f q.1 q.2 x)) *
          (f p.1 p.2 y * f q.1 q.2 y))
        (fun p _ => hint_c (continuous_finsetSum _ fun q _ =>
          continuous_const.mul ((hf_cont p.1 p.2).mul (hf_cont q.1 q.2))))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum (Finset.univ : Finset P)
        (f := fun q y => (W p * W q * (f p.1 p.2 x * f q.1 q.2 x)) *
          (f p.1 p.2 y * f q.1 q.2 y))
        (fun q _ => hint_c (continuous_const.mul ((hf_cont p.1 p.2).mul (hf_cont q.1 q.2))))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul]
    simp_rw [hinner]
    rw [integral_finsetSum (Finset.univ : Finset P)
      (f := fun p x => ∑ q : P, (W p * W q * (f p.1 p.2 x * f q.1 q.2 x)) * O p q)
      (fun p _ => hint_c (continuous_finsetSum _ fun q _ =>
        (continuous_const.mul ((hf_cont p.1 p.2).mul (hf_cont q.1 q.2))).mul continuous_const))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum (Finset.univ : Finset P)
      (f := fun q x => (W p * W q * (f p.1 p.2 x * f q.1 q.2 x)) * O p q)
      (fun q _ => hint_c ((continuous_const.mul
        ((hf_cont p.1 p.2).mul (hf_cont q.1 q.2))).mul continuous_const))]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpull : (fun x => W p * W q * (f p.1 p.2 x * f q.1 q.2 x) * O p q) =
        fun x => (W p * W q * O p q) * (f p.1 p.2 x * f q.1 q.2 x) := by
      funext x; ring
    rw [hpull, integral_const_mul]
    dsimp only [O]
    ring
  -- Keep `q = p` and (when `p.1 ≠ p.2`) `q = p.swap`, dropping all other nonnegative terms
  let swapP : P → P := fun p => (p.2, p.1)
  have hterm_nn : ∀ p q : P, 0 ≤ W p * W q * (O p q) ^ 2 := fun p q =>
    mul_nonneg (mul_nonneg (hw_nn p.1 p.2) (hw_nn q.1 q.2)) (sq_nonneg _)
  have hrow_lb : ∀ p : P,
      (if p.1 = p.2 then (W p) ^ 2 * (O p p) ^ 2
       else 2 * (W p) ^ 2 * (O p p) ^ 2) ≤
      ∑ q : P, W p * W q * (O p q) ^ 2 := by
    intro p
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte]
      have h1 : W p * W p * (O p p) ^ 2 ≤ ∑ q : P, W p * W q * (O p q) ^ 2 :=
        Finset.single_le_sum (fun q _ => hterm_nn p q) (Finset.mem_univ p)
      linarith [show (W p) ^ 2 * (O p p) ^ 2 = W p * W p * (O p p) ^ 2 by ring]
    · simp only [hp, ↓reduceIte]
      have hne_sw : p ≠ swapP p := by
        intro heq
        exact hp (congrArg Prod.fst heq)
      have hsub : ({p, swapP p} : Finset P) ⊆ Finset.univ := Finset.subset_univ _
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => hterm_nn p q)
      rw [Finset.sum_pair hne_sw] at hpair
      have hW_sw : W (swapP p) = W p := hw_symm p.2 p.1
      have hO_sw : O p (swapP p) = O p p := by
        dsimp only [O, swapP]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hf_symm p.2 p.1 x]
      rw [hW_sw, hO_sw] at hpair
      linarith [show 2 * (W p) ^ 2 * (O p p) ^ 2 =
        W p * W p * (O p p) ^ 2 + W p * W p * (O p p) ^ 2 by ring]
  -- Define `I_p = O p p = ∫ (ψ_{p.1}² ψ_{p.2}² / ν)` and `c_p = 1` (if `p.1=p.2`), `2` (if `p.1≠p.2`)
  let cFactor : P → ℝ := fun p => if p.1 = p.2 then 1 else 2
  have h1_plus_Δ : ∑ p : P, cFactor p * (W p * O p p) ^ 2 ≤ 1 + Δ := by
    have hΔ : 1 + Δ = ∫ x, ∫ y, (B x y) ^ 2 ∂μ ∂μ := by dsimp only [Δ]; ring
    rw [hΔ, hB2_int]
    refine Finset.sum_le_sum fun p _ => ?_
    have h := hrow_lb p
    dsimp only [cFactor]
    split_ifs at h ⊢ <;> linarith [show (W p * O p p) ^ 2 = (W p) ^ 2 * (O p p) ^ 2 by ring]
  -- Stationary identity `∑ j, (s j)^2 * O (i, j) (i, j) = 1` giving `S_*` representation
  have hO_row : ∀ i : ι, ∑ j : ι, (s j) ^ 2 * O (i, j) (i, j) = 1 := by
    intro i
    have h1 : (∑ j : ι, (s j) ^ 2 * O (i, j) (i, j)) =
        ∫ x, (∑ j : ι, (s j) ^ 2 * (f i j x) ^ 2) ∂μ := by
      dsimp only [O]
      simp_rw [← sq, ← integral_const_mul]
      exact (integral_finsetSum Finset.univ
        (f := fun j x => (s j) ^ 2 * (f i j x) ^ 2)
        (fun j _ => hint_c (continuous_const.mul ((hf_cont i j).pow 2)))).symm
    rw [h1]
    have hpt : ∀ x, (∑ j : ι, (s j) ^ 2 * (f i j x) ^ 2) = (ψ i x) ^ 2 := by
      intro x
      dsimp only [f]
      have hν_ne : ν x ≠ 0 := ne_of_gt (hν_pos x)
      have hsq_sqrt : (Real.sqrt (ν x)) ^ 2 = ν x := Real.sq_sqrt (le_of_lt (hν_pos x))
      have hterm : ∀ j : ι, (s j) ^ 2 * ((ψ i x * ψ j x) / Real.sqrt (ν x)) ^ 2 =
          ((ψ i x) ^ 2 / ν x) * ((s j) ^ 2 * (ψ j x) ^ 2) := by
        intro j
        rw [div_pow, hsq_sqrt]
        field_simp [hν_ne]
      simp_rw [hterm, ← Finset.mul_sum]
      change ((ψ i x) ^ 2 / ν x) * ν x = (ψ i x) ^ 2
      exact div_mul_cancel₀ _ hν_ne
    simp_rw [hpt]
    exact hψ_unit i
  set S_star : ℝ := ∑ i : ι, s i
  have hS_pos : 0 < S_star := by
    have h1 : (1 : ℝ) ≤ ∑ i : ι, s i * S_star := by
      have : (∑ i : ι, (s i) ^ 2) ≤ ∑ i : ι, s i * S_star := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : s i ≤ S_star :=
          Finset.single_le_sum (fun j _ => hs_nn j) (Finset.mem_univ i)
        nlinarith [hs_nn i]
      linarith [hs_norm]
    have hsum_sq : (∑ i : ι, s i * S_star) = S_star ^ 2 := by
      rw [← Finset.sum_mul]; ring
    have hS_nn : 0 ≤ S_star := Finset.sum_nonneg fun i _ => hs_nn i
    nlinarith
  have hS_decomp : S_star =
      ∑ p : P, ((1 / 2 : ℝ) * s p.1 * s p.2 * (s p.1 + s p.2)) * O p p := by
    have hleft : S_star = ∑ i : ι, ∑ j : ι, (s i * (s j) ^ 2) * O (i, j) (i, j) := by
      dsimp only [S_star]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : s i = s i * ∑ j : ι, (s j) ^ 2 * O (i, j) (i, j) := by
        rw [hO_row i, mul_one]
      conv_lhs => rw [hmul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hright : S_star = ∑ i : ι, ∑ j : ι, ((s i) ^ 2 * s j) * O (i, j) (i, j) := by
      conv_lhs => rw [hleft, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hO_symm : O (j, i) (j, i) = O (i, j) (i, j) := by
        dsimp only [O]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hf_symm j i x]
      rw [hO_symm]
      ring
    have havg : S_star =
        ∑ i : ι, ∑ j : ι, ((1 / 2 : ℝ) * s i * s j * (s i + s j)) * O (i, j) (i, j) := by
      have h2 : 2 * S_star =
          (∑ i : ι, ∑ j : ι, (s i * (s j) ^ 2) * O (i, j) (i, j)) +
          (∑ i : ι, ∑ j : ι, ((s i) ^ 2 * s j) * O (i, j) (i, j)) := by
        linarith [hleft, hright]
      have hcomb : (∑ i : ι, ∑ j : ι, (s i * (s j) ^ 2) * O (i, j) (i, j)) +
          (∑ i : ι, ∑ j : ι, ((s i) ^ 2 * s j) * O (i, j) (i, j)) =
          2 * ∑ i : ι, ∑ j : ι, ((1 / 2 : ℝ) * s i * s j * (s i + s j)) * O (i, j) (i, j) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      linarith
    rw [havg, ← Fintype.sum_prod_type']
  -- Cauchy–Schwarz on `P`: `(∑ p, a_p b_p)^2 ≤ (∑ p, a_p^2) * (∑ p, b_p^2)`
  let aVec : P → ℝ := fun p => Real.sqrt (cFactor p) * (W p * O p p)
  let bVec : P → ℝ := fun p =>
    if p.1 = p.2 then s p.1 else Real.sqrt (1 / 2 : ℝ) * Real.sqrt (s p.1 * s p.2)
  have hab_eq : ∀ p : P,
      aVec p * bVec p = ((1 / 2 : ℝ) * s p.1 * s p.2 * (s p.1 + s p.2)) * O p p := by
    intro p
    dsimp only [aVec, bVec, cFactor, W, w]
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte, Real.sqrt_one, one_mul]
      have hsq : Real.sqrt (s p.2 * s p.2) = s p.2 := by
        rw [← sq, Real.sqrt_sq (hs_nn p.2)]
      rw [hsq]; ring
    · simp only [hp, ↓reduceIte]
      have h12 : Real.sqrt 2 * Real.sqrt (1 / 2 : ℝ) = 1 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hsq : Real.sqrt (s p.1 * s p.2) * Real.sqrt (s p.1 * s p.2) = s p.1 * s p.2 :=
        Real.mul_self_sqrt (mul_nonneg (hs_nn p.1) (hs_nn p.2))
      calc
        Real.sqrt 2 * (1 / 2 * Real.sqrt (s p.1 * s p.2) * (s p.1 + s p.2) * O p p) *
            (Real.sqrt (1 / 2) * Real.sqrt (s p.1 * s p.2))
            = (Real.sqrt 2 * Real.sqrt (1 / 2 : ℝ)) *
                (Real.sqrt (s p.1 * s p.2) * Real.sqrt (s p.1 * s p.2)) *
                ((1 / 2 : ℝ) * (s p.1 + s p.2) * O p p) := by ring
        _ = 1 * (s p.1 * s p.2) * ((1 / 2 : ℝ) * (s p.1 + s p.2) * O p p) := by
              rw [h12, hsq]
        _ = 1 / 2 * s p.1 * s p.2 * (s p.1 + s p.2) * O p p := by ring
  have ha_sq : (∑ p : P, (aVec p) ^ 2) ≤ 1 + Δ := by
    have heq : (∑ p : P, (aVec p) ^ 2) = ∑ p : P, cFactor p * (W p * O p p) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [aVec]
      have hc_nn : 0 ≤ cFactor p := by dsimp only [cFactor]; split_ifs <;> norm_num
      rw [mul_pow, Real.sq_sqrt hc_nn]
    rw [heq]
    exact h1_plus_Δ
  have hb_sq : (∑ p : P, (bVec p) ^ 2) = (1 + S_star ^ 2) / 2 := by
    have hpt : ∀ p : P, (bVec p) ^ 2 =
        if p.1 = p.2 then (s p.1) ^ 2 else (1 / 2 : ℝ) * (s p.1 * s p.2) := by
      intro p
      dsimp only [bVec]
      by_cases hp : p.1 = p.2
      · simp [hp]
      · simp only [hp, ↓reduceIte, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.sq_sqrt (mul_nonneg (hs_nn p.1) (hs_nn p.2))]
    simp_rw [hpt]
    have hsplit : (∑ p : P, (if p.1 = p.2 then (s p.1) ^ 2 else (1 / 2 : ℝ) * (s p.1 * s p.2))) =
        (1 / 2 : ℝ) * (∑ i : ι, (s i) ^ 2) + (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, s i * s j) := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i : ι,
          (∑ j : ι, if i = j then (s i) ^ 2 else (1 / 2 : ℝ) * (s i * s j)) =
          (1 / 2 : ℝ) * (s i) ^ 2 + (1 / 2 : ℝ) * ∑ j : ι, s i * s j := by
        intro i
        have hterm : ∀ j : ι,
            (if i = j then (s i) ^ 2 else (1 / 2 : ℝ) * (s i * s j)) =
            (if i = j then (1 / 2 : ℝ) * (s i) ^ 2 else 0) + (1 / 2 : ℝ) * (s i * s j) := by
          intro j
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hprod : (∑ i : ι, ∑ j : ι, s i * s j) = S_star ^ 2 := by
      dsimp only [S_star]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hsplit, hs_norm, hprod]
    ring
  have hcs : S_star ^ 2 ≤ (1 + Δ) * ((1 + S_star ^ 2) / 2) := by
    have h1 : S_star = ∑ p : P, aVec p * bVec p := by
      rw [hS_decomp]
      exact Finset.sum_congr rfl fun p _ => (hab_eq p).symm
    calc
      S_star ^ 2 = (∑ p : P, aVec p * bVec p) ^ 2 := by rw [← h1]
      _ ≤ (∑ p : P, (aVec p) ^ 2) * (∑ p : P, (bVec p) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ aVec bVec
      _ ≤ (1 + Δ) * ((1 + S_star ^ 2) / 2) := by
            rw [hb_sq]
            exact mul_le_mul_of_nonneg_right ha_sq (by positivity)
  -- Convert `S_star^2 ≤ (1 + Δ)(1 + S_star^2)/2` to `tanh (log S_star) ≤ Δ`
  have htanh_log : Real.tanh (Real.log S_star) = (S_star ^ 2 - 1) / (S_star ^ 2 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      Real.exp_log hS_pos, Real.exp_neg, Real.exp_log hS_pos]
    have hS_ne : S_star ≠ 0 := ne_of_gt hS_pos
    have hden_ne : S_star + S_star⁻¹ ≠ 0 := ne_of_gt (add_pos hS_pos (inv_pos.mpr hS_pos))
    field_simp [hS_ne, hden_ne]
  rw [htanh_log, div_le_iff₀ (by positivity : (0 : ℝ) < S_star ^ 2 + 1)]
  linarith

/-- Numerical threshold corollary for `141458Z` §1: if `tanh a ≤ 999 / 100000`,
then `a < 1 / 100 = 0.01 < a_crit`. -/
theorem lt_one_hundredth_of_tanh_le {a : ℝ} (h : Real.tanh a ≤ 999 / 100000) :
    a < 1 / 100 := by
  by_contra hnot
  have hge : (1 / 100 : ℝ) ≤ a := not_lt.mp hnot
  have htanh_alt : ∀ x : ℝ, Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
    intro x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add]; ring_nf
    rw [Real.exp_neg, hexp2]
    have hx_pos : 0 < Real.exp x := Real.exp_pos x
    have hx_ne : Real.exp x ≠ 0 := ne_of_gt hx_pos
    have hd1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := ne_of_gt (add_pos hx_pos (inv_pos.mpr hx_pos))
    have hd2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
    field_simp [hx_ne, hd1, hd2]
    ring
  have hle_100 : Real.tanh (1 / 100 : ℝ) ≤ Real.tanh a := by
    rw [htanh_alt (1 / 100), htanh_alt a]
    have hexp_le : Real.exp (2 * (1 / 100 : ℝ)) ≤ Real.exp (2 * a) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdiv_le : 2 / (Real.exp (2 * a) + 1) ≤ 2 / (Real.exp (2 * (1 / 100 : ℝ)) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hgt : (999 / 100000 : ℝ) < Real.tanh (1 / 100 : ℝ) := by
    rw [htanh_alt (1 / 100)]
    have hpow : ((801 / 800 : ℝ) ^ 16) ≤ Real.exp (2 * (1 / 100 : ℝ)) := by
      have h1 : (801 / 800 : ℝ) ≤ Real.exp (1 / 800 : ℝ) := by
        have := Real.add_one_le_exp (1 / 800 : ℝ)
        linarith
      have h16 : (801 / 800 : ℝ) ^ 16 ≤ (Real.exp (1 / 800 : ℝ)) ^ 16 :=
        pow_le_pow_left₀ (by norm_num) h1 16
      have hexp16 : (Real.exp (1 / 800 : ℝ)) ^ 16 = Real.exp (2 * (1 / 100 : ℝ)) := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hdiv_le : 2 / (Real.exp (2 * (1 / 100 : ℝ)) + 1) ≤ 2 / ((801 / 800 : ℝ) ^ 16 + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hnum : (999 / 100000 : ℝ) < 1 - 2 / ((801 / 800 : ℝ) ^ 16 + 1) := by norm_num
    linarith
  linarith

/-- **Opposite-Cut Bhattacharyya Fidelity Upper Bound `a ≤ -2 log F` (`141458Z` §2)**:
On the period-`b` torus with pointwise nonnegative half-period symmetric kernel
`K(x, y) = ∑ i, μ_i ψ_i(x) ψ_i(y) ≥ 0` (`μ_i ≥ 0`, orthonormal `ψ_i` in `L²(μ₀)`), partition traces
`z_b = ∑ i, μ_i² > 0` and `z_{2b} = ∑ i, μ_i⁴ > 0`, opposite-cut density `p(x, y) = K(x, y)² / z_b`,
and probability marginal `ν(x)` (`0 ≤ ν x`, `∫ ν ∂μ₀ = 1`), the Bhattacharyya fidelity
`F = ∫ x, ∫ y, √(p(x, y) ν(x) ν(y)) ∂μ₀ ∂μ₀` satisfies `0 < F → log z_b - (1/2) log z_{2b} ≤ -2 log F`
(and unconditionally `F ^ 4 * z_b ^ 2 ≤ z_{2b}`). -/
theorem oppositeCut_bhattacharyya_pow_four_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ₀ : Measure α) [IsFiniteMeasure μ₀]
    (lam : ι → ℝ) (ψ : ι → α → ℝ) (ν : α → ℝ)
    (_hlam_nn : ∀ i, 0 ≤ lam i)
    (hψ_cont : ∀ i, Continuous (ψ i))
    (hψ_orthonorm : ∀ i j, ∫ x, ψ i x * ψ j x ∂μ₀ = if i = j then 1 else 0)
    (hν_cont : Continuous ν) (hν_nn : ∀ x, 0 ≤ ν x) (hν_int : ∫ x, ν x ∂μ₀ = 1)
    (hK_nn : ∀ x y, 0 ≤ ∑ i : ι, lam i * ψ i x * ψ i y)
    (hzb_pos : 0 < ∑ i : ι, (lam i) ^ 2) :
    let zb : ℝ := ∑ i : ι, (lam i) ^ 2
    let z2b : ℝ := ∑ i : ι, (lam i) ^ 4
    let p : α → α → ℝ := fun x y => (∑ i : ι, lam i * ψ i x * ψ i y) ^ 2 / zb
    let F : ℝ := ∫ x, ∫ y, Real.sqrt (p x y * ν x * ν y) ∂μ₀ ∂μ₀
    F ^ 4 * zb ^ 2 ≤ z2b := by
  intro zb z2b p F
  have hint_c : ∀ {f : α → ℝ}, Continuous f → Integrable f μ₀ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let sν : α → ℝ := fun x => Real.sqrt (ν x)
  have hsν_cont : Continuous sν := Real.continuous_sqrt.comp hν_cont
  let c : ι → ℝ := fun i => ∫ x, ψ i x * sν x ∂μ₀
  -- Bessel's inequality `∑ i, (c i)^2 ≤ ∫ ν = 1`
  have hbessel : ∑ i : ι, (c i) ^ 2 ≤ 1 := by
    let rem : α → ℝ := fun x => sν x - ∑ i : ι, c i * ψ i x
    have hrem_nn : 0 ≤ ∫ x, (rem x) ^ 2 ∂μ₀ := integral_nonneg fun x => sq_nonneg _
    have hexp : (∫ x, (rem x) ^ 2 ∂μ₀) = 1 - ∑ i : ι, (c i) ^ 2 := by
      let m1 : α → ℝ := fun x => ∑ i : ι, (2 * c i) * (ψ i x * sν x)
      let m2 : α → ℝ := fun x => ∑ i : ι, ∑ j : ι, (c i * c j) * (ψ i x * ψ j x)
      have hpt : (fun x => (rem x) ^ 2) = fun x => (ν x - m1 x) + m2 x := by
        funext x
        dsimp only [rem, sν, m1, m2]
        have hsq : (Real.sqrt (ν x)) ^ 2 = ν x := Real.sq_sqrt (hν_nn x)
        have h1 : (Real.sqrt (ν x) - ∑ i : ι, c i * ψ i x) ^ 2 =
            (Real.sqrt (ν x)) ^ 2 - 2 * Real.sqrt (ν x) * (∑ i : ι, c i * ψ i x) +
              (∑ i : ι, c i * ψ i x) * (∑ j : ι, c j * ψ j x) := by ring
        rw [h1, hsq]
        have hm1 : 2 * Real.sqrt (ν x) * (∑ i : ι, c i * ψ i x) =
            ∑ i : ι, (2 * c i) * (ψ i x * Real.sqrt (ν x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hm2 : (∑ i : ι, c i * ψ i x) * (∑ j : ι, c j * ψ j x) =
            ∑ i : ι, ∑ j : ι, (c i * c j) * (ψ i x * ψ j x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hm1, hm2]
      have hint_m1 : Integrable m1 μ₀ :=
        hint_c (continuous_finsetSum _ fun i _ => continuous_const.mul ((hψ_cont i).mul hsν_cont))
      have hint_m2 : Integrable m2 μ₀ :=
        hint_c (continuous_finsetSum _ fun i _ =>
          continuous_finsetSum _ fun j _ => continuous_const.mul ((hψ_cont i).mul (hψ_cont j)))
      have hadd_int : (∫ x, ((ν x - m1 x) + m2 x) ∂μ₀) =
          (∫ x, (ν x - m1 x) ∂μ₀) + ∫ x, m2 x ∂μ₀ :=
        integral_add ((hint_c hν_cont).sub hint_m1) hint_m2
      have hsub_int : (∫ x, (ν x - m1 x) ∂μ₀) = (∫ x, ν x ∂μ₀) - ∫ x, m1 x ∂μ₀ :=
        integral_sub (hint_c hν_cont) hint_m1
      rw [hpt, hadd_int, hsub_int, hν_int]
      have hs1 : (∫ x, m1 x ∂μ₀) = 2 * ∑ i : ι, (c i) ^ 2 := by
        dsimp only [m1]
        rw [integral_finsetSum Finset.univ
          (f := fun i x => (2 * c i) * (ψ i x * sν x))
          (fun i _ => hint_c (continuous_const.mul ((hψ_cont i).mul hsν_cont))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]
        dsimp only [c]
        ring
      have hs2 : (∫ x, m2 x ∂μ₀) = ∑ i : ι, (c i) ^ 2 := by
        dsimp only [m2]
        rw [integral_finsetSum Finset.univ
          (f := fun i x => ∑ j : ι, (c i * c j) * (ψ i x * ψ j x))
          (fun i _ => hint_c (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((hψ_cont i).mul (hψ_cont j))))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ
          (f := fun j x => (c i * c j) * (ψ i x * ψ j x))
          (fun j _ => hint_c (continuous_const.mul ((hψ_cont i).mul (hψ_cont j))))]
        have hij : ∀ j : ι, (∫ x, (c i * c j) * (ψ i x * ψ j x) ∂μ₀) =
            if i = j then (c i) ^ 2 else 0 := by
          intro j
          rw [integral_const_mul, hψ_orthonorm i j]
          by_cases h : i = j
          · subst h; simp [sq]
          · simp [h]
        simp_rw [hij]
        simp
      rw [hs1, hs2]
      ring
    linarith
  -- Compute `F = (∑ i, lam i * (c i)^2) / √zb` using `K(x, y) ≥ 0`
  have hF_eq : F = (∑ i : ι, lam i * (c i) ^ 2) / Real.sqrt zb := by
    have hpt : ∀ x y, Real.sqrt (p x y * ν x * ν y) =
        (∑ i : ι, (lam i * ψ i x * sν x) * (ψ i y * sν y)) / Real.sqrt zb := by
      intro x y
      dsimp only [p, sν]
      have hK := hK_nn x y
      have hprod : ((∑ i : ι, lam i * ψ i x * ψ i y) ^ 2 / zb) * ν x * ν y =
          ((∑ i : ι, lam i * ψ i x * ψ i y) / Real.sqrt zb) ^ 2 * (ν x * ν y) := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hzb_pos)]
        ring
      rw [hprod, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (div_nonneg hK (Real.sqrt_nonneg _)),
        Real.sqrt_mul (hν_nn x)]
      have hsum_mul : (∑ i : ι, lam i * ψ i x * ψ i y) / Real.sqrt zb *
          (Real.sqrt (ν x) * Real.sqrt (ν y)) =
          (∑ i : ι, (lam i * ψ i x * Real.sqrt (ν x)) * (ψ i y * Real.sqrt (ν y))) /
            Real.sqrt zb := by
        rw [div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      exact hsum_mul
    dsimp only [F]
    have hinner : ∀ x, (∫ y, Real.sqrt (p x y * ν x * ν y) ∂μ₀) =
        (∑ i : ι, (lam i * c i) * (ψ i x * sν x)) / Real.sqrt zb := by
      intro x
      simp_rw [hpt x, integral_div]
      congr 1
      rw [integral_finsetSum Finset.univ
        (f := fun i y => (lam i * ψ i x * sν x) * (ψ i y * sν y))
        (fun i _ => hint_c (continuous_const.mul ((hψ_cont i).mul hsν_cont)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      dsimp only [c]
      ring
    simp_rw [hinner, integral_div]
    congr 1
    rw [integral_finsetSum Finset.univ
      (f := fun i x => (lam i * c i) * (ψ i x * sν x))
      (fun i _ => hint_c (continuous_const.mul ((hψ_cont i).mul hsν_cont)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    dsimp only [c]
    ring
  -- Cauchy–Schwarz chain: `(∑ lam_i c_i^2)^4 ≤ (∑ lam_i^2 c_i^2)^2 ≤ ∑ lam_i^4 c_i^2 ≤ z2b`
  have hcs1 : (∑ i : ι, lam i * (c i) ^ 2) ^ 2 ≤ ∑ i : ι, (lam i) ^ 2 * (c i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => lam i * c i) (fun i => c i)
    have hrew : (∑ i : ι, (lam i * c i) * c i) = ∑ i : ι, lam i * (c i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hrew2 : (∑ i : ι, (lam i * c i) ^ 2) = ∑ i : ι, (lam i) ^ 2 * (c i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, hrew2] at h
    calc
      (∑ i : ι, lam i * (c i) ^ 2) ^ 2
          ≤ (∑ i : ι, (lam i) ^ 2 * (c i) ^ 2) * (∑ i : ι, (c i) ^ 2) := h
      _ ≤ (∑ i : ι, (lam i) ^ 2 * (c i) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hbessel
              (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ∑ i : ι, (lam i) ^ 2 * (c i) ^ 2 := mul_one _
  have hcs2 : (∑ i : ι, (lam i) ^ 2 * (c i) ^ 2) ^ 2 ≤ z2b := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => (lam i) ^ 2 * c i) (fun i => c i)
    have hrew : (∑ i : ι, ((lam i) ^ 2 * c i) * c i) = ∑ i : ι, (lam i) ^ 2 * (c i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hrew2 : (∑ i : ι, ((lam i) ^ 2 * c i) ^ 2) = ∑ i : ι, (lam i) ^ 4 * (c i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, hrew2] at h
    have hci_le_one : ∀ i : ι, (c i) ^ 2 ≤ 1 := fun i =>
      (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)).trans hbessel
    calc
      (∑ i : ι, (lam i) ^ 2 * (c i) ^ 2) ^ 2
          ≤ (∑ i : ι, (lam i) ^ 4 * (c i) ^ 2) * (∑ i : ι, (c i) ^ 2) := h
      _ ≤ (∑ i : ι, (lam i) ^ 4 * (c i) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hbessel
              (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (sq_nonneg _))
      _ = ∑ i : ι, (lam i) ^ 4 * (c i) ^ 2 := mul_one _
      _ ≤ ∑ i : ι, (lam i) ^ 4 * 1 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hci_le_one i) (by positivity)
      _ = z2b := by simp [z2b]
  have hpow4 : (∑ i : ι, lam i * (c i) ^ 2) ^ 4 ≤ z2b := by
    have hsq_mono : ((∑ i : ι, lam i * (c i) ^ 2) ^ 2) ^ 2 ≤
        (∑ i : ι, (lam i) ^ 2 * (c i) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have hp4 : ((∑ i : ι, lam i * (c i) ^ 2) ^ 2) ^ 2 =
        (∑ i : ι, lam i * (c i) ^ 2) ^ 4 := by ring
    linarith
  rw [hF_eq, div_pow]
  have hsqrt4 : (Real.sqrt zb) ^ 4 = zb ^ 2 := by
    have h2 : (Real.sqrt zb) ^ 2 = zb := Real.sq_sqrt (le_of_lt hzb_pos)
    calc
      (Real.sqrt zb) ^ 4 = ((Real.sqrt zb) ^ 2) ^ 2 := by ring
      _ = zb ^ 2 := by rw [h2]
  rw [hsqrt4, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hzb_pos))]
  exact hpow4

/-- Logarithmic form of `141458Z` §2 (`a ≤ -2 log F`) and total-variation fidelity lower bound
`1 - d_TV ≤ F` (implying `a < 1 / 100` whenever `d_TV ≤ 498 / 100000`). -/
theorem partitionDefect_le_neg_two_log_of_pow_four_le
    {zb z2b F : ℝ} (hzb : 0 < zb) (_hz2b : 0 < z2b) (hF : 0 < F)
    (h4 : F ^ 4 * zb ^ 2 ≤ z2b) :
    Real.log zb - (1 / 2 : ℝ) * Real.log z2b ≤ -2 * Real.log F := by
  have hlog := Real.log_le_log (mul_pos (pow_pos hF 4) (pow_pos hzb 2)) h4
  rw [Real.log_mul (ne_of_gt (pow_pos hF 4)) (ne_of_gt (pow_pos hzb 2)),
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Pointwise algebraic identity `((a + b) - |a - b|) / 2 ≤ √(a * b)` (`min(a, b) ≤ √(a b)`)
for `0 ≤ a, b`, which immediately integrates to `1 - d_TV(p, q) ≤ ∫ √(p q)`. -/
theorem half_add_sub_abs_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b - |a - b|) / 2 ≤ Real.sqrt (a * b) := by
  by_cases h : a ≤ b
  · have habs : |a - b| = b - a := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    have h1 : (a + b - (b - a)) / 2 = a := by ring
    rw [h1]
    calc
      a = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)
  · have hlt : b < a := not_le.mp h
    have habs : |a - b| = a - b := abs_of_pos (by linarith)
    rw [habs]
    have h1 : (a + b - (a - b)) / 2 = b := by ring
    rw [h1]
    calc
      b = Real.sqrt (b * b) := (Real.sqrt_mul_self hb).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_of_lt hlt) hb)

/-- Numerical TV threshold (`141458Z` §2): if `1 - d_TV ≤ F` with `d_TV ≤ 498 / 100000`, then
`-2 * log F < 1 / 100 = 0.01`. -/
theorem neg_two_log_lt_one_hundredth_of_tv_le {F dtv : ℝ}
    (hdtv : dtv ≤ 498 / 100000) (hF : 1 - dtv ≤ F) :
    -2 * Real.log F < 1 / 100 := by
  have hF_lb : (99502 / 100000 : ℝ) ≤ F := by linarith
  have hexp_gt : (100000 / 99502 : ℝ) < Real.exp (1 / 200 : ℝ) := by
    have h1 : (801 / 800 : ℝ) ≤ Real.exp (1 / 800 : ℝ) := by
      have := Real.add_one_le_exp (1 / 800 : ℝ)
      linarith
    have h4 : (801 / 800 : ℝ) ^ 4 ≤ (Real.exp (1 / 800 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h1 4
    have hexp4 : (Real.exp (1 / 800 : ℝ)) ^ 4 = Real.exp (1 / 200 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hnum : (100000 / 99502 : ℝ) < (801 / 800 : ℝ) ^ 4 := by norm_num
    linarith
  have hexp_lt : Real.exp (-(1 / 200 : ℝ)) < F := by
    rw [Real.exp_neg]
    have hinv : (Real.exp (1 / 200 : ℝ))⁻¹ < (99502 / 100000 : ℝ) := by
      have hpos : (0 : ℝ) < 99502 / 100000 := by norm_num
      rw [inv_lt_comm₀ (Real.exp_pos _) hpos]
      simpa using hexp_gt
    linarith
  have hlog_gt : -(1 / 200 : ℝ) < Real.log F := by
    rw [← Real.log_exp (-(1 / 200 : ℝ))]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  linarith

/-- **Circular `χ²` Doubled-Transfer Spectral Functional (`155850Z` `#164A`)**:
`Δ(τ) = (∑_{α,β} w_{α,β} cosh((τ - b) * log(μ_α / μ_β))) - 1` for period `2b`. -/
noncomputable def circularChiSq {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (mu : ι → ℝ) (b τ : ℝ) : ℝ :=
  (∑ i : ι, ∑ j : ι, w i j * Real.cosh ((τ - b) * Real.log (mu i / mu j))) - 1

/-- Reflection symmetry `Δ(2b - τ) = Δ(τ)` around the midpoint `τ = b`. -/
theorem circularChiSq_symm {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (mu : ι → ℝ) (b τ : ℝ) :
    circularChiSq w mu b (2 * b - τ) = circularChiSq w mu b τ := by
  unfold circularChiSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hneg : (2 * b - τ - b) * Real.log (mu i / mu j) =
      -((τ - b) * Real.log (mu i / mu j)) := by ring
  rw [hneg, Real.cosh_neg]

/-- Global convexity of `τ ↦ circularChiSq w mu b τ` on `ℝ` for nonnegative spectral couplings
`w i j ≥ 0` (`155850Z` `#164A`). -/
theorem convexOn_circularChiSq {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (mu : ι → ℝ) (b : ℝ) :
    ConvexOn ℝ Set.univ (circularChiSq w mu b) := by
  let P := ι × ι
  let c : P → ℝ := fun p => Real.log (mu p.1 / mu p.2)
  let W : P → ℝ := fun p => w p.1 p.2
  have hch_deriv : ∀ (a : ℝ) (τ : ℝ),
      HasDerivAt (fun t : ℝ => Real.cosh ((t - b) * a))
        (a * Real.sinh ((τ - b) * a)) τ := by
    intro a τ
    have h1 : HasDerivAt (fun t : ℝ => (t - b) * a) (1 * a) τ :=
      ((hasDerivAt_id τ).sub_const b).mul_const a
    have h2 : HasDerivAt (fun t : ℝ => -((t - b) * a)) (-(1 * a)) τ := h1.neg
    have he1 := (Real.hasDerivAt_exp ((τ - b) * a)).comp τ h1
    have he2 := (Real.hasDerivAt_exp (-((τ - b) * a))).comp τ h2
    have hhalf := (he1.add he2).div_const 2
    convert hhalf using 1
    · funext t; simp [Function.comp_def, Real.cosh_eq]
    · rw [Real.sinh_eq]; ring
  have hsh_deriv : ∀ (a : ℝ) (τ : ℝ),
      HasDerivAt (fun t : ℝ => Real.sinh ((t - b) * a))
        (a * Real.cosh ((τ - b) * a)) τ := by
    intro a τ
    have h1 : HasDerivAt (fun t : ℝ => (t - b) * a) (1 * a) τ :=
      ((hasDerivAt_id τ).sub_const b).mul_const a
    have h2 : HasDerivAt (fun t : ℝ => -((t - b) * a)) (-(1 * a)) τ := h1.neg
    have he1 := (Real.hasDerivAt_exp ((τ - b) * a)).comp τ h1
    have he2 := (Real.hasDerivAt_exp (-((τ - b) * a))).comp τ h2
    have hhalf := (he1.sub he2).div_const 2
    convert hhalf using 1
    · funext t; simp [Function.comp_def, Real.sinh_eq]
    · rw [Real.cosh_eq]; ring
  have hrew : circularChiSq w mu b =
      fun τ : ℝ => (∑ p : P, W p * Real.cosh ((τ - b) * c p)) - 1 := by
    funext τ
    unfold circularChiSq
    rw [← Fintype.sum_prod_type']
  rw [hrew]
  have hd1 : ∀ τ : ℝ, HasDerivAt
      (fun t : ℝ => (∑ p : P, W p * Real.cosh ((t - b) * c p)) - 1)
      (∑ p : P, (W p * c p) * Real.sinh ((τ - b) * c p)) τ := by
    intro τ
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset P))
      (A := fun p t => W p * Real.cosh ((t - b) * c p))
      (fun p _ => (hch_deriv (c p) τ).const_mul (W p))
    have hsub := hsum.sub_const 1
    convert hsub using 1
    · funext t; simp [Finset.sum_apply]
    · refine Finset.sum_congr rfl fun p _ => by ring
  have hd1_eq : deriv (fun t : ℝ => (∑ p : P, W p * Real.cosh ((t - b) * c p)) - 1) =
      fun τ : ℝ => ∑ p : P, (W p * c p) * Real.sinh ((τ - b) * c p) := by
    funext τ; exact (hd1 τ).deriv
  have hd2 : ∀ τ : ℝ, HasDerivAt
      (fun t : ℝ => ∑ p : P, (W p * c p) * Real.sinh ((t - b) * c p))
      (∑ p : P, (W p * (c p) ^ 2) * Real.cosh ((τ - b) * c p)) τ := by
    intro τ
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset P))
      (A := fun p t => (W p * c p) * Real.sinh ((t - b) * c p))
      (fun p _ => (hsh_deriv (c p) τ).const_mul (W p * c p))
    convert hsum using 1
    · funext t; simp [Finset.sum_apply]
    · refine Finset.sum_congr rfl fun p _ => by ring
  refine convexOn_univ_of_deriv2_nonneg
    (fun τ => (hd1 τ).differentiableAt)
    (by rw [hd1_eq]; exact fun τ => (hd2 τ).differentiableAt)
    fun τ => ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1_eq, (hd2 τ).deriv]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (hw p.1 p.2) (sq_nonneg (c p))) (le_of_lt (Real.cosh_pos _))

/-- Antitonicity of `τ ↦ circularChiSq w mu b τ` on `(-∞, b]`: in particular
`circularChiSq w mu b b ≤ circularChiSq w mu b (b / 2)` for `0 ≤ b` (`155850Z` `#164A`). -/
theorem circularChiSq_antitoneOn_Iic {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (mu : ι → ℝ) (b : ℝ) :
    AntitoneOn (circularChiSq w mu b) (Set.Iic b) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  rw [Set.mem_Iic] at hτ₁ hτ₂
  unfold circularChiSq
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) 1
  refine mul_le_mul_of_nonneg_left ?_ (hw i j)
  set c : ℝ := Real.log (mu i / mu j)
  have hcosh_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.cosh x ≤ Real.cosh y := by
    intro x y hx hxy
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
    set u : ℝ := Real.exp x
    set v : ℝ := Real.exp y
    have hu_ge : 1 ≤ u := Real.one_le_exp hx
    have huv : u ≤ v := Real.exp_le_exp.mpr hxy
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hdiff : (v + v⁻¹) / 2 - (u + u⁻¹) / 2 =
        ((v - u) * (u * v - 1)) / (2 * u * v) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]; ring
    have hnn : 0 ≤ ((v - u) * (u * v - 1)) / (2 * u * v) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    linarith
  rw [← Real.cosh_abs ((τ₂ - b) * c), ← Real.cosh_abs ((τ₁ - b) * c)]
  refine hcosh_mono (abs_nonneg _) ?_
  rw [abs_mul, abs_mul]
  have habs_t : |τ₂ - b| ≤ |τ₁ - b| := by
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  exact mul_le_mul_of_nonneg_right habs_t (abs_nonneg c)

end TruthMines.YangMills4DMassGap

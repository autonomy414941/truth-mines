import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite-time bounds for a gapped cosine transform

This file works with ordinary measures, with the sign in a real integrable
density. In particular the measure in the first theorem need not be positive
after weighting. The time interval is continuous and frequencies are unbounded.
-/

set_option autoImplicit false
noncomputable section
namespace WardFilter

open Real Polynomial Polynomial.Chebyshev MeasureTheory Filter Set Topology

private lemma cosh_cos_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    cosh x * cos x ≤ 1 := by
  let f := fun y : ℝ => cosh y * cos y
  let g := fun y : ℝ => sinh y * cos y - cosh y * sin y
  have df (y : ℝ) : HasDerivAt f (g y) y := by
    simpa [f, g, sub_eq_add_neg, Pi.mul_def] using (hasDerivAt_cosh y).mul (hasDerivAt_cos y)
  have dg (y : ℝ) : HasDerivAt g (-2 * sinh y * sin y) y := by
    unfold g
    convert ((hasDerivAt_sinh y).mul (hasDerivAt_cos y)).sub
      ((hasDerivAt_cosh y).mul (hasDerivAt_sin y)) using 1
    ring
  have h0 : (0 : ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by positivity⟩
  have hg : AntitoneOn g (Icc 0 (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y _ => (dg y).continuousAt.continuousWithinAt)
      (fun y _ => (dg y).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨h1, h2⟩ := interior_subset hy
    have h3 := sin_nonneg_of_nonneg_of_le_pi h1 (h2.trans (by linarith [pi_pos]))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sinh_nonneg_iff.mpr h1)) h3
  have hf : AntitoneOn f (Icc 0 (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y _ => (df y).continuousAt.continuousWithinAt)
      (fun y _ => (df y).hasDerivWithinAt) ?_
    intro y hy
    have hy' : y ∈ Icc 0 (π / 2) := interior_subset hy
    simpa [g] using hg h0 hy' hy'.1
  simpa [f] using hf h0 ⟨hx, hx'⟩ hx

private lemma abs_T_abs (n : ℕ) (x : ℝ) :
    |(T ℝ n).eval (|x|)| = |(T ℝ n).eval x| := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx, T_eval_neg, abs_mul, ← Int.cast_abs, Int.abs_negOnePow]
  simp

private lemma T_dom (n : ℕ) {u x : ℝ} (h : |x| ≤ cosh u) :
    |(T ℝ n).eval x| ≤ cosh (n * u) := by
  rcases le_total |x| 1 with hh|hh
  · exact (abs_eval_T_real_le_one n hh).trans (one_le_cosh _)
  have hl := cosh_le_cosh.mp ((cosh_arcosh hh).le.trans h)
  rw [← abs_T_abs, ← cosh_arcosh hh, T_real_cosh, abs_of_pos (cosh_pos _), cosh_le_cosh]
  push_cast
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)

private def kernel (n : ℕ) (u δ ω : ℝ) : ℝ :=
  (T ℝ (n : ℤ)).eval (cosh u * cos (δ * ω))

private lemma kernel_bound (n : ℕ) (u δ ω : ℝ) :
    |kernel n u δ ω| ≤ cosh (n * u) := by
  refine T_dom n ?_
  rw [abs_mul, abs_of_pos (cosh_pos _)]
  exact mul_le_of_le_one_right (cosh_pos _).le (abs_cos_le_one _)

private lemma kernel_gap (n : ℕ) {M δ ω : ℝ} (hm : 0 ≤ M) (hδ : 0 ≤ δ)
    (hω : M ≤ ω) (hsmall : δ * ω ≤ π / 2) :
    |kernel n (δ * M) δ ω| ≤ 1 := by
  have h0 := mul_nonneg hδ (hm.trans hω)
  have hc := cos_nonneg_of_mem_Icc (x := δ * ω) ⟨by linarith [pi_pos], hsmall⟩
  refine abs_eval_T_real_le_one _ ?_
  rw [abs_of_nonneg (mul_nonneg (cosh_pos _).le hc)]
  exact (mul_le_mul_of_nonneg_right (cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (mul_nonneg hδ hm), abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hω hδ)) hc).trans (cosh_cos_bound h0 hsmall)

private lemma continuous_kernel (n : ℕ) (u δ : ℝ) : Continuous (kernel n u δ) :=
  (T ℝ (n : ℤ)).continuous.comp
    (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))

private def term (n : ℕ) (u δ t : ℝ) (f : ℝ → ℝ) (ω : ℝ) : ℝ :=
  (kernel n u δ ω * cos (t * ω)) * f ω

private lemma term_int {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    (n : ℕ) (u δ t : ℝ) : Integrable (term n u δ t f) μ := by
  unfold term
  apply hf.bdd_mul (c := cosh (n * u))
    ((continuous_kernel n u δ).mul (continuous_cos.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  filter_upwards with ω
  change ‖kernel n u δ ω * cos (t * ω)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (kernel_bound _ _ _ _)

private lemma term_step (n : ℕ) (u δ t : ℝ) (f : ℝ → ℝ) :
    term (n + 2) u δ t f = fun ω => cosh u *
      (term (n + 1) u δ (t + δ) f ω + term (n + 1) u δ (t - δ) f ω) - term n u δ t f ω := by
  funext ω
  unfold term kernel
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub, eval_mul, eval_X,
    eval_ofNat, add_mul, sub_mul, cos_add, cos_sub]
  ring

private lemma shift_ok {n : ℕ} {δ t L : ℝ} (hd : 0 ≤ δ)
    (ht : |t| + ((n : ℝ) + 1) * δ ≤ L) :
    |t + δ| + (n : ℝ) * δ ≤ L ∧ |t - δ| + (n : ℝ) * δ ≤ L := by
  have h₁ := abs_add_le t δ
  have h₂ := abs_sub t δ
  rw [abs_of_nonneg hd] at h₁ h₂
  constructor <;> linarith

private lemma flat_eval {μ : Measure ℝ} {f : ℝ → ℝ} {L c : ℝ}
    (hf : Integrable f μ)
    (hc : ∀ t : ℝ, |t| ≤ L → (∫ ω, cos (t * ω) * f ω ∂μ) = c)
    (u : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (n : ℕ) (t : ℝ) (ht : |t| + (n : ℝ) * δ ≤ L) :
    (∫ ω, term n u δ t f ω ∂μ) = (T ℝ (n : ℤ)).eval (cosh u) * c := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero =>
    simpa [term, kernel] using hc t (by simpa using ht)
  | one =>
    have he : term 1 u δ t f = fun ω => (cosh u / 2) *
        (term 0 u δ (t + δ) f ω + term 0 u δ (t - δ) f ω) := by
      funext ω
      simp [term, kernel, add_mul, sub_mul, cos_add, cos_sub]
      ring
    have hs := shift_ok (n := 0) (t := t) (L := L) hd (by simpa using ht)
    rw [he, integral_const_mul, integral_add (term_int hf ..) (term_int hf ..)]
    simp only [term, kernel, Nat.cast_zero, Nat.cast_one, T_zero, T_one, eval_one, eval_X,
      one_mul, hc (t + δ) (by simpa using hs.1), hc (t - δ) (by simpa using hs.2)]
    ring
  | more n ih ih' =>
    have hs := shift_ok (n := n + 1) hd
      (by push_cast at ht ⊢; linarith : |t| + ((↑(n + 1) : ℝ) + 1) * δ ≤ L)
    have ht' : |t| + n * δ ≤ L := by push_cast at ht; linarith
    have hint : Integrable (fun ω => cosh u * (term (n+1) u δ (t+δ) f ω +
        term (n+1) u δ (t-δ) f ω)) μ :=
      ((term_int hf (n+1) u δ (t+δ)).add (term_int hf (n+1) u δ (t-δ))).const_mul _
    rw [term_step, integral_sub hint (term_int hf ..),
      integral_const_mul, integral_add (term_int hf ..) (term_int hf ..),
      ih' _ hs.1, ih' _ hs.2, ih _ ht']
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub, eval_mul,
      eval_X, eval_ofNat]
    ring

/-- A cosine transform flat on the *whole* interval cannot come from small
total variation above a frequency gap. The right side accounts separately
for any low-frequency contamination. -/
theorem plateau_le {μ : Measure ℝ} {f : ℝ → ℝ} {M L c : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hf : Integrable f μ)
    (hc : ∀ t : ℝ, |t| ≤ L → (∫ ω, cos (t * ω) * f ω ∂μ) = c) :
    cosh (L * M) * |c| ≤ ∫ ω, (if M ≤ ω then 1 else cosh (L * M)) * |f ω| ∂μ := by
  let δ := fun n : ℕ => L / (↑n + 1)
  have hd (n : ℕ) : 0 ≤ δ n := div_nonneg hl (by positivity)
  have hn (n : ℕ) : (↑(n + 1) : ℝ) * δ n = L := by
    unfold δ
    push_cast
    field_simp
  let C := cosh (L * M)
  have hC : 1 ≤ C := one_le_cosh _
  let G := fun (n : ℕ) (ω : ℝ) => (if M ≤ ω ∧ δ n * ω ≤ π / 2 then 1 else C) * |f ω|
  have hmeas (n : ℕ) : AEStronglyMeasurable (G n) μ := by
    have hs : MeasurableSet {ω : ℝ | M ≤ ω ∧ δ n * ω ≤ π / 2} :=
      (measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
    exact (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable.mul
      hf.abs.aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ ω ∂μ, ‖G n ω‖ ≤ C * |f ω| := by
    filter_upwards with ω
    simp only [G, Real.norm_eq_abs, abs_mul, abs_abs]
    split_ifs
    · rw [abs_one]
      exact mul_le_mul_of_nonneg_right hC (abs_nonneg _)
    · rw [abs_of_pos (cosh_pos _)]
  have hconv : Tendsto (fun n => ∫ ω, G n ω ∂μ) atTop
      (𝓝 (∫ ω, (if M ≤ ω then 1 else C) * |f ω| ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      hmeas (hf.abs.const_mul C) hdom ?_
    filter_upwards with ω
    have ht : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun (n : ℕ) => le_add_of_nonneg_right
        (show (0:ℝ) ≤ 1 by norm_num)) tendsto_natCast_atTop_atTop)
    have hw : Tendsto (fun n => δ n * ω) atTop (𝓝 0) := by
      simpa using ht.mul_const ω
    apply Filter.EventuallyEq.tendsto
    filter_upwards [hw.eventually_le_const (show 0 < π / 2 by positivity)] with n h
    simp [G, h]
  apply ge_of_tendsto hconv
  filter_upwards with n
  let v := term (n + 1) (δ n * M) (δ n) 0 f
  have hv : (∫ ω, v ω ∂μ) = cosh (L * M) * c := by
    have he := flat_eval hf hc (δ n * M) (hd n) (n+1) 0
      (by rw [hn, abs_zero, zero_add])
    rw [T_real_cosh, Int.cast_natCast, ← mul_assoc, hn] at he
    exact he
  rw [← abs_of_pos (cosh_pos (L * M)), ← abs_mul, ← hv, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (term_int hf (n + 1) (δ n * M) (δ n) 0).norm
    ((hf.abs.const_mul C).mono' (hmeas n) (hdom n)) ?_)
  filter_upwards with ω
  simp only [G, v, term, zero_mul, cos_zero, mul_one, Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  split_ifs with h
  · exact kernel_gap _ hm (hd n) h.1 h.2
  · have hk := kernel_bound (n + 1) (δ n * M) (δ n) ω
    rwa [← mul_assoc, hn] at hk

/-- Sharp exponential factor in the absence of subthreshold frequencies.
Zero density is allowed below the threshold, including a possible vacuum atom. -/
theorem plateau_gap {μ : Measure ℝ} {f : ℝ → ℝ} {M L c : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hf : Integrable f μ) (hs : ∀ᵐ ω ∂μ, f ω = 0 ∨ M ≤ ω)
    (hc : ∀ t : ℝ, |t| ≤ L → (∫ ω, cos (t * ω) * f ω ∂μ) = c) :
    cosh (L * M) * |c| ≤ ∫ ω, |f ω| ∂μ := by
  refine (plateau_le hm hl hf hc).trans_eq (integral_congr_ae ?_)
  filter_upwards [hs] with ω h
  rcases h with h|h <;> simp [h]

/-- Positive Laplace data at distances `2 n` with a fixed weight.
For a spatial derivative the intended weight is `E * exp (-r * E)`. -/
def laplace (ν : Measure ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ E, exp (-(2 * (n : ℝ)) * E) * w E ∂ν

private lemma below_le {ν : Measure ℝ} {w : ℝ → ℝ} (hw : Integrable w ν)
    (hp : ∀ᵐ E ∂ν, 0 ≤ E ∧ 0 ≤ w E) (b : ℝ) (n : ℕ) :
    exp (-(2 * (n : ℝ)) * b) * (∫ E in Iic b, w E ∂ν) ≤ laplace ν w n := by
  have hi : Integrable (fun E => exp (-(2 * (n : ℝ)) * E) * w E) ν := by
    apply hw.bdd_mul (c := 1) (by fun_prop : Continuous
      (fun E : ℝ => exp (-(2 * (n : ℝ)) * E))).aestronglyMeasurable
    filter_upwards [hp] with E hE
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp) hE.1
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Iic b) hi ?_)
  · apply integral_mono_ae ((hw.const_mul _).integrableOn) hi.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hp] with E he hp'
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (by simp))) hp'.2
  · filter_upwards [hp] with E he
    exact mul_nonneg (exp_pos _).le he.2

/-- A cofinal subsequence suffices. A separate prefactor and degree may be
used for every spectral measure. No density or cyclicity assumption enters here. -/
theorem exclude_low {ν : Measure ℝ} {w : ℝ → ℝ} {M C : ℝ} {d : ℕ}
    (hw : Integrable w ν) (hp : ∀ᵐ E ∂ν, 0 ≤ E ∧ 0 ≤ w E)
    (h : ∃ᶠ n : ℕ in atTop, cosh (n * M) * |laplace ν w n| ≤ C * (n : ℝ) ^ d) :
    ∀ᵐ E ∂ν, w E = 0 ∨ M / 2 ≤ E := by
  have zero (b : ℝ) (hb : b < M / 2) : (∫ E in Iic b, w E ∂ν) = 0 := by
    have ht : Tendsto (fun n : ℕ => 2 * C * ((n : ℝ) ^ d * exp (2*b-M) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one d (exp_pos (2*b-M)).le
        (exp_lt_one_iff.mpr (by linarith))).const_mul (2*C)
    apply le_antisymm
    · apply ge_of_tendsto_of_frequently ht
      refine h.mono ?_
      intro n hn
      have h₁ := (below_le hw hp b n).trans (le_abs_self _)
      have h₂ : exp (n*M) * (exp (-(2 * (n : ℝ)) * b) * (∫ E in Iic b, w E ∂ν)) ≤
          2 * (C * (n : ℝ) ^ d) := by
        apply le_trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
        rw [cosh_eq] at hn
        nlinarith [mul_nonneg (exp_pos (-(n*M))).le (abs_nonneg (laplace ν w n))]
      calc
        _ = exp ((n : ℝ) * (2*b-M)) * (exp (n*M) * (exp (-(2 * (n : ℝ)) * b) *
            (∫ E in Iic b, w E ∂ν))) := by
          rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
          ring_nf
          simp
        _ ≤ exp ((n : ℝ) * (2*b-M)) * (2 * (C * (n : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left h₂ (exp_pos _).le
        _ = _ := by rw [exp_nat_mul]; ring
    · apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_of_ae hp] with E he using he.2
  have hq (q : ℚ) : ∀ᵐ E ∂ν, (q : ℝ) < M / 2 → E ≤ (q : ℝ) → w E = 0 := by
    by_cases hb : (q : ℝ) < M / 2
    · have hz := zero q hb
      rw [← integral_indicator measurableSet_Iic] at hz
      have hnn : 0 ≤ᵐ[ν] (Iic (q:ℝ)).indicator w := by
        filter_upwards [hp] with E he
        simp only [Pi.zero_apply, indicator]
        split <;> simp [he.2]
      have he := (integral_eq_zero_iff_of_nonneg_ae hnn
        (hw.indicator measurableSet_Iic)).mp hz
      filter_upwards [he] with E hE
      intro _ hEq
      simpa [indicator_of_mem (show E ∈ Iic (q:ℝ) from hEq)] using hE
    · filter_upwards with E using fun h' => (hb h').elim
  filter_upwards [ae_all_iff.mpr hq] with E he
  by_cases lo : E < M / 2
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn lo
    exact .inl (he q hq₂ hq₁.le)
  exact .inr (le_of_not_gt lo)

/-- The mathematical transfer step. The signed measure and the prefactor
are allowed to vary with separation. The source of the time interval in a
relativistic application is the local translation commutator. -/
theorem half_threshold {ν : Measure ℝ} {w : ℝ → ℝ} {M C : ℝ} {d : ℕ}
    (hm : 0 ≤ M) (hw : Integrable w ν) (hp : ∀ᵐ E ∂ν, 0 ≤ E ∧ 0 ≤ w E)
    (hwpos : ∀ E, 0 < E → 0 < w E)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (μ : Measure ℝ) (f : ℝ → ℝ), Integrable f μ ∧
      (∀ᵐ ω ∂μ, f ω = 0 ∨ M ≤ ω) ∧
      (∫ ω, |f ω| ∂μ) ≤ C * (n : ℝ) ^ d ∧
      ∀ t : ℝ, |t| ≤ n → (∫ ω, cos (t * ω) * f ω ∂μ) = laplace ν w n) :
    ν (Ioo 0 (M / 2)) = 0 := by
  have ha : ∀ᵐ E ∂ν, w E = 0 ∨ M / 2 ≤ E := by
    apply exclude_low (C := C) (d := d) hw hp
    apply h.mono
    rintro n ⟨μ, f, hf, hs, hb, hc⟩
    exact (plateau_gap hm (by positivity) hf hs hc).trans hb
  suffices ∀ᵐ E ∂ν, E ∉ Ioo 0 (M / 2) by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using this
  filter_upwards [ha] with E he
  exact fun hE => he.elim (hwpos E hE.1).ne' (not_le.mpr hE.2)

end WardFilter

#print axioms WardFilter.plateau_le
#print axioms WardFilter.plateau_gap
#print axioms WardFilter.exclude_low
#print axioms WardFilter.half_threshold

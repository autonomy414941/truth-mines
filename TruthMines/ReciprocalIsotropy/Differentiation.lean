module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Differentiating a quadratic denominator under the integral

A bounded perturbation of a normalized squared norm stays uniformly
positive near zero. This supplies a common integrable derivative bound.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

noncomputable section

namespace TruthMines.ReciprocalIsotropy

def denom (c b t : ℝ) := 1 + 2 * t * c + t ^ 2 * b ^ 2

private def rate (n : ℕ) (c b t : ℝ) :=
  -((n : ℝ) + 1) * (2 * c + 2 * t * b ^ 2) / denom c b t ^ (n + 2)

private lemma denom_bound {K c : ℝ} (hc : |c| ≤ K) (b : ℝ)
    {t : ℝ} (ht : |t| * K ≤ 1 / 4) : 1 / 2 ≤ denom c b t := by
  have H : -(t * c) ≤ 1 / 4 := (neg_le_abs (t * c)).trans (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans ht)
  unfold denom
  linarith [mul_nonneg (sq_nonneg t) (sq_nonneg b)]

private lemma rate_bound (n : ℕ) {K c b t : ℝ} (hc : |c| ≤ K) (hb : |b| ≤ K)
    (ht : |t| * K ≤ 1 / 4) (ht' : |t| ≤ 1) :
    |rate n c b t| ≤ ((n : ℝ) + 1) * (2 * K + 2 * K ^ 2) / (1 / 2) ^ (n + 2) := by
  have hK := (abs_nonneg _).trans hc
  rw [rate, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (n : ℝ) + 1), abs_pow]
  refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    (pow_le_pow_left₀ (by norm_num) ((denom_bound hc b ht).trans (le_abs_self _)) _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  exact add_le_add (by linarith) (mul_le_mul (by linarith) (pow_le_pow_left₀
    (abs_nonneg _) hb 2) (sq_nonneg _) (by norm_num))

private lemma rate_derivative (n : ℕ) (c b t : ℝ) (h : 0 < denom c b t) :
    HasDerivAt (fun a => (denom c b a ^ (n + 1))⁻¹) (rate n c b t) t := by
  have hd : HasDerivAt (denom c b) (2 * c + 2 * t * b ^ 2) t := by
    unfold denom
    convert (((hasDerivAt_id' t).const_mul 2).mul_const c |>.const_add 1).add
      (((hasDerivAt_id' t).pow 2).mul_const (b ^ 2)) using 1
    norm_num
  convert (hd.pow (n+1)).inv (pow_ne_zero _ h.ne') using 1
  simp only [rate, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  rw [pow_succ _ (n + 1), pow_succ _ n]
  field_simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma integral_variation (n : ℕ) {f c b : X → ℝ}
    (hf : Measurable f) (hi : Integrable f μ) (hc : Measurable c) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, |c x| ≤ K ∧ |b x| ≤ K) :
    HasDerivAt (fun t => ∫ x, f x / denom (c x) (b x) t ^ (n + 1) ∂μ)
      (-(2 * ((n : ℝ) + 1)) * ∫ x, f x * c x ∂μ) 0 := by
  let s := {t : ℝ | |t| * K ≤ 1 / 4 ∧ |t| ≤ 1}
  have hs : s ∈ 𝓝 (0 : ℝ) := by
    have h₁ := (show Continuous (fun t : ℝ => |t| * K) by fun_prop).continuousAt (x := 0)
    have h₂ := (continuous_abs (G := ℝ)).continuousAt (x := 0)
    exact inter_mem (h₁.eventually (ge_mem_nhds (by norm_num : |(0 : ℝ)| * K < 1 / 4)))
      (h₂.eventually (ge_mem_nhds (by norm_num : |(0 : ℝ)| < 1)))
  let F := fun t x => f x / denom (c x) (b x) t ^ (n + 1)
  let G := fun t x => f x * rate n (c x) (b x) t
  let C := ((n : ℝ) + 1) * (2 * K + 2 * K ^ 2) / (1 / 2) ^ (n + 2)
  have hF (t : ℝ) : Measurable (F t) := by unfold F denom; fun_prop
  have hG : Measurable (G 0) := by unfold G rate denom; fun_prop
  have hz : Integrable (F 0) μ := by simpa [F, denom] using hi
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ s, ‖G t x‖ ≤ |f x| * C := by
    filter_upwards [hK] with x hx
    intro t ht
    unfold G
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (rate_bound n hx.1 hx.2 ht.1 ht.2) (abs_nonneg _)
  have hd : ∀ᵐ x ∂μ, ∀ t ∈ s, HasDerivAt (F · x) (G t x) t := by
    filter_upwards [hK] with x hx
    intro t ht
    simp only [F, G, div_eq_mul_inv]
    exact (rate_derivative n _ _ t (lt_of_lt_of_le (by norm_num)
      (denom_bound hx.1 (b x) ht.1))).const_mul (f x)
  have hv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hz hG.aestronglyMeasurable
    hbound (hi.abs.mul_const C) hd).2
  have he (x : X) : G 0 x = -(2 * ((n : ℝ) + 1)) * (f x * c x) := by
    simp [G, rate, denom]
    ring
  simp_rw [he, integral_const_mul] at hv
  exact hv

end TruthMines.ReciprocalIsotropy

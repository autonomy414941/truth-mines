module

public import TruthMines.Results.PositiveTwists.Drive

/-! # Separated contours and a uniform estimate relative to the archimedean factor -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

/-- Reserve a fixed horizontal separation from the integration line. -/
def reserve := ∫ t : ℝ, (40/(1/160:ℝ))/(1+|t|)^2

theorem Window.uniform {v : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (h : Window f) (hv : v ∈ Icc (1/9 : ℝ) (1/8)) (hs : 1/160 ≤ |z.re-v|) :
    ‖cauchy v f z‖ ≤ reserve := by
  have hn : z.re ≠ v := sub_ne_zero.mp (abs_pos.mp (by linarith))
  rw [cauchy, verticalIntegral, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) Rows.normalization_le).trans ?_
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (h.integrable hv hn).norm (decay_int _) (h.quot_bound hv (by norm_num) hs))

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}

variable {a : ℝ} {z : ℂ}

theorem polar_bound (D : Rows ι) {v : ℝ} {u : ι → ℂ → ℂ} (hu : ∀ i, Window (u i))
    (i : ι) (hv : v ∈ Icc (1/9 : ℝ) (1/8)) (hp : 0 ≤ z.re) (hs : 1/160 ≤ |z.re-v|) :
    ‖D.polar v u i z‖ ≤ 2 * reserve := by
  rw [polar, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hu i).uniform hv hs) ((hu _).uniform hv ?_))
  rw [neg_re]
  linarith [hv.1, neg_le_abs (-z.re-v)]

theorem Driven.raw_size (h : D.Driven L A B)
    (i : ι) (hp : 0 ≤ z.re) (hu : z.re ≤ 1/8) :
    ‖D.original B i z‖ ≤ 2 * ‖exp (B i z)‖ := by
  have he := h.stretch i hp hu
  have hd : (D.difference B i z).re ≤ 0 := by
    apply he.trans
    rw [neg_mul, neg_mul, neg_nonpos]
    have := h.hA
    have := D.exponent
    have := D.hpos h.hL i z.im
    positivity
  rw [original_factor, norm_mul, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_one, ratio, norm_mul, sign_unit, one_mul, norm_exp]
  linarith [Real.exp_le_one_iff.mpr hd]

theorem Driven.rational_size (h : D.Driven L A B)
    (ha : 0 < a) (hu : a ≤ 1/10) (ht : 1 ≤ |z.im|) :
    ‖quadratic a z‖ ≤ 2 * ‖quadratic (D.pole B) z‖ := by
  have hm := h.ordinate_le
  have hp := h.ordinate_pos
  have hx := ht.trans (abs_im_le_norm z)
  have h1 := norm_sub_le (z^2) ((a:ℂ)^2)
  have h2 := norm_sub_norm_le (z^2) (D.pole B ^ 2)
  rw [norm_pow, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos ha] at h1
  rw [norm_pow, norm_pow (D.pole _), show ‖D.pole B‖ = D.ordinate B by
    rw [pole, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hp]] at h2
  unfold quadratic
  nlinarith

theorem Driven.adjusted_size (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) (hp : 0 ≤ z.re) (hx : z.re ≤ 1/8) (ht : 1 ≤ |z.im|) :
    ‖D.adjusted move a B i z‖ ≤ 4 * ‖exp (B i z)‖ := by
  have ho := h.raw_size i hp hx
  unfold adjusted
  split
  · next hei =>
      rw [hei.2] at ho ⊢
      have he := congrFun (cutPair_eq h.pole_ne h.at_pole h.at_neg_pole) z
      rw [← he, Pi.mul_apply, norm_mul] at ho
      rw [Pi.mul_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (h.rational_size ha hu ht) (norm_nonneg _)).trans ?_
      linarith only [ho]
  · linarith [norm_nonneg (exp (B i z))]

theorem Driven.glued_size (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) (hp : 0 ≤ z.re) (ht : 1 ≤ |z.im|) :
    ‖D.glued move a B i z‖ ≤ 4 * ‖exp (B i z)‖ * Real.exp (2 * reserve) := by
  have hh := h.window move ha hu
  rcases le_or_gt (17/144) z.re with hx|hx
  · rw [h.glue_right move ha hu i (by linarith), outside, norm_mul, norm_exp (D.polar _ _ _ _)]
    exact mul_le_mul (by linarith [norm_nonneg (exp (B i z))])
      (Real.exp_le_exp.mpr ((re_le_norm _).trans (D.polar_bound hh i (by norm_num) hp
        (by linarith [le_abs_self (z.re-1/9)])))) (by positivity) (by positivity)
  · have he : |z.re| < 1/8 := by rw [abs_of_nonneg hp]; linarith
    rw [glued, ite_eq_left he, center, norm_mul, norm_exp (D.polar _ _ _ _)]
    exact mul_le_mul (h.adjusted_size move ha hu i hp (by linarith) ht)
      (Real.exp_le_exp.mpr ((re_le_norm _).trans (D.polar_bound hh i (by norm_num) hp
        (by linarith [neg_le_abs (z.re-1/8)])))) (by positivity) (by positivity)

end Rows

end TruthMines.Results.PositiveTwists

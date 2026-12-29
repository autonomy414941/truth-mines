module

public import TruthMines.Results.PositiveTwists.Small
public import TruthMines.Results.PositiveTwists.Phase

/-! # Zeros of the unmodified reflection, including non-real rows -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}


/-- The sum of the two exponentials at opposite points. -/
def original (D : Rows ι) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) :=
  exp (B i z) + D.sign i * exp (B (D.dual i) (-z))

theorem original_fe (D : Rows ι) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) :
    D.original B i z = D.sign i * D.original B (D.dual i) (-z) := by
  rw [original, original, dual_dual, neg_neg, mul_add, ← mul_assoc, sign_mul, one_mul, add_comm]

theorem original_factor (D : Rows ι) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) :
    D.original B i z = exp (B i z) * (1 + D.ratio B i z) := by
  rw [original, ratio, difference, exp_sub]
  have hn := exp_ne_zero (B i z)
  field_simp

theorem Driven.right (h : D.Driven L A B) (i : ι) {z : ℂ}
    (hz : z.re ≤ 1/8) (hr : 0 < z.re) : D.original B i z ≠ 0 := by
  rw [original_factor]
  apply mul_ne_zero (exp_ne_zero _)
  intro he
  have hh := h.ratio_lt i hr hz
  rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hh
  exact lt_irrefl _ hh

theorem Driven.off (h : D.Driven L A B) (i : ι) {z : ℂ}
    (hz : |z.re| ≤ 1/8) (hr : z.re ≠ 0) : D.original B i z ≠ 0 := by
  rcases hr.lt_or_gt with hn|hp
  · rw [original_fe]
    apply mul_ne_zero _ (h.right (D.dual i) (by rw [neg_re]; linarith [(abs_le.mp hz).1])
      (by rw [neg_re]; linarith))
    exact norm_pos_iff.mp (by rw [sign_unit]; norm_num)
  · exact h.right i (abs_le.mp hz).2 hp

theorem Driven.original_deriv (h : D.Driven L A B) (i : ι) {z : ℂ}
    (hz : |z.re| ≤ 1/8) :
    HasDerivAt (D.original B i) (exp (B i z) * deriv (B i) z -
      D.sign i * exp (B (D.dual i) (-z)) * deriv (B (D.dual i)) (-z)) z := by
  have h1 := h.diff i z (in_half hz)
  have h2 := h.diff (D.dual i) (-z) (in_half (by simpa using hz))
  have h3 := h2.hasDerivAt.comp z (hasDerivAt_id' z).neg
  convert h1.hasDerivAt.cexp.add (h3.cexp.const_mul (D.sign i)) using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

theorem Driven.original_simple (h : D.Driven L A B) (i : ι) {z : ℂ}
    (hz : |z.re| ≤ 1/8) (he : D.original B i z = 0) : deriv (D.original B i) z ≠ 0 := by
  rw [(h.original_deriv i hz).deriv]
  rw [original] at he
  rw [eq_neg_of_add_eq_zero_right he, neg_mul, sub_neg_eq_add, ← mul_add]
  apply mul_ne_zero (exp_ne_zero _)
  intro heq
  have hp := h.pos (D.dual i) (z := -z) (by simpa using hz)
  have ha := congrArg Complex.re heq
  rw [add_re, zero_re] at ha
  linarith [h.pos i hz]

theorem sign_alternatives (D : Rows ι) : D.sign D.key = 1 ∨ D.sign D.key = -1 := by
  have he := D.sign_mul D.key
  rw [D.fixed] at he
  exact sq_eq_one_iff.mp (by rwa [sq])

theorem angle_cancel (D : Rows ι) {x : ℂ} (he : x.im = D.angle) :
    exp x + D.sign D.key * exp (conj x) = 0 := by
  have hy : x = x.re + D.angle * I := by rw [← he, re_add_im]
  have hz : conj x = x.re + (-D.angle : ℝ) * I := by
    rw [← he, ofReal_neg]
    apply Complex.ext <;> simp
  conv_lhs => lhs; rw [hy, exp_add]
  rw [hz, exp_add, ofReal_neg]
  rcases D.sign_alternatives with hp | hn
  · rw [angle, ite_eq_left hp, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I,
      ← neg_div, exp_neg_pi_div_two_mul_I, hp]
    ring
  · rw [angle, ite_eq_right (by rw [hn]; norm_num), exp_pi_mul_I, neg_mul, exp_neg,
      exp_pi_mul_I, hn]
    ring

def pole (D : Rows ι) (B : ι → ℂ → ℂ) := (D.ordinate B : ℂ) * I

@[simp] theorem re_pole (D : Rows ι) (B : ι → ℂ → ℂ) : (D.pole B).re = 0 := by simp [pole]

theorem Driven.pole_ne (h : D.Driven L A B) : D.pole B ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr h.ordinate_pos.ne') I_ne_zero

theorem Driven.at_pole (h : D.Driven L A B) : D.original B D.key (D.pole B) = 0 := by
  have hc := h.sym D.key (D.pole B) (by rw [re_pole]; norm_num)
  have he : conj (D.pole B) = -(D.pole B) := by simp [pole]
  rw [he] at hc
  rw [original, hc]
  exact D.angle_cancel h.ordinate_spec.2

theorem Driven.at_neg_pole (h : D.Driven L A B) : D.original B D.key (-(D.pole B)) = 0 := by
  rw [original_fe, fixed, neg_neg, h.at_pole, mul_zero]

end Rows

end TruthMines.Results.PositiveTwists

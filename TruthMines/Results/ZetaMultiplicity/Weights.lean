module

public import TruthMines.Results.ZetaMultiplicity.ZeroProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Comparison of the three-point weights with logarithmic potentials -/

@[expose] public noncomputable section

open Complex

namespace TruthMines.ZetaMultiplicity

private def part (y : ℝ) (s : ℂ) : ℝ :=
  Real.log ‖(y : ℂ) - 1 - s‖ - Real.log ‖-1 - s‖

private lemma parts (x : ℝ) (s : ℂ) : weight x s = part x s + x * part (-1) s := by
  simp [weight, test, contrast, part]

lemma dist_base {s : ℂ} (hl : 0 ≤ s.re) : 1 ≤ ‖-1 - s‖ := by
  refine le_trans ?_ (abs_re_le_norm _)
  simp only [sub_re, neg_re, one_re]
  exact (by linarith : 1 ≤ -(-1 - s.re)).trans (neg_le_abs _)

theorem base_sq (s : ℂ) : ‖-1 - s‖ ^ 2 = (1 + s.re) ^ 2 + s.im ^ 2 := by
  have h := sq_norm_sub_sq_re (-1 - s)
  simp only [sub_re, neg_re, one_re, sub_im, neg_im, one_im] at h
  linarith

private lemma shift_sq (s : ℂ) (y : ℝ) :
    ‖(y : ℂ) - 1 - s‖ ^ 2 = ‖-1 - s‖ ^ 2 + y * (y - 2 - 2 * s.re) := by
  rw [base_sq]
  have h := sq_norm_sub_sq_re ((y : ℂ) - 1 - s)
  simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im] at h
  linarith

private lemma farther {s : ℂ} (hl : 0 ≤ s.re) (hh : s.re ≤ 1) {y : ℝ}
    (hy : y = -1 ∨ 4 ≤ y) : 0 ≤ y * (y - 2 - 2 * s.re) := by
  rcases hy with rfl | hy
  · linarith
  · exact mul_nonneg (by linarith) (by linarith)

private lemma part_nonneg {s : ℂ} (hl : 0 ≤ s.re) (hh : s.re ≤ 1) {y : ℝ}
    (hy : y = -1 ∨ 4 ≤ y) : 0 ≤ part y s := by
  have hb : 0 < ‖-1 - s‖ := zero_lt_one.trans_le (dist_base hl)
  apply sub_nonneg.mpr (Real.log_le_log hb ?_)
  rw [← abs_of_nonneg hb.le, ← abs_of_nonneg (norm_nonneg ((y : ℂ) - 1 - s)), ← sq_le_sq,
    shift_sq]
  exact le_add_of_nonneg_right (farther hl hh hy)

private lemma part_sq {s : ℂ} (hl : 0 ≤ s.re) (hh : s.re ≤ 1) {y : ℝ}
    (hy : y = -1 ∨ 4 ≤ y) :
    2 * part y s = Real.log (1 + y * (y - 2 - 2 * s.re) / ‖-1 - s‖ ^ 2) := by
  have hb := sq_pos_of_pos (zero_lt_one.trans_le (dist_base hl))
  have ha : 0 < ‖(y : ℂ) - 1 - s‖ ^ 2 := by
    rw [shift_sq]
    exact add_pos_of_pos_of_nonneg hb (farther hl hh hy)
  rw [← div_self hb.ne', ← add_div, ← shift_sq, Real.log_div ha.ne' hb.ne',
    Real.log_pow, Real.log_pow, part, mul_sub]
  norm_num

/-- For a zero in the closed strip, the logarithmic potential at scale
`x` lies between twice the three-point weight (up to a linear error)
and twice that weight at scale `x + 4`. -/
theorem potential_bounds {s : ℂ} (hl : 0 ≤ s.re) (hh : s.re ≤ 1)
    {x : ℝ} (hx : 4 ≤ x) :
    2 * weight x s - x * weight 4 s ≤ Real.log (1 + x ^ 2 / ‖-1 - s‖ ^ 2) ∧
    Real.log (1 + x ^ 2 / ‖-1 - s‖ ^ 2) ≤ 2 * weight (x + 4) s := by
  have h₀ : 0 ≤ x := by linarith
  have hn := part_nonneg hl hh (.inl rfl)
  have hc := part_nonneg hl hh (.inr (le_refl 4))
  rw [parts, parts, parts]
  constructor
  · refine le_trans (b := 2 * part x s) ?_ ?_
    · nlinarith
    rw [part_sq hl hh (.inr hx)]
    apply Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (farther hl hh (.inr hx)) (sq_nonneg _)))
    exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)) _
  · refine le_trans (b := 2 * part (x + 4) s) ?_ (by nlinarith)
    rw [part_sq hl hh (.inr (by linarith))]
    apply Real.log_le_log (by positivity)
    exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)) _

end TruthMines.ZetaMultiplicity

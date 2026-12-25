module

public import TruthMines.Results.Autoconvolution.Strip

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

variable {r s : ℝ}

private def cap (r : ℝ) : ℝ → ℝ := (Icc (-r) r).indicator (fun _ => 1)

private lemma cap_int (r : ℝ) : Integrable (cap r) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))

private lemma cap_mass (hr : 0 ≤ r) : (∫ x, cap r x) = 2*r := by
  rw [cap, integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

private lemma shell_point (hrs : r ≤ s) (a : ℝ) (x : ℝ) :
    2*a*(tail f r x - tail f s x) ≤ a^2*(cap s x - cap r x) +
      (tail f r x ^ 2 - tail f s x ^ 2) := by
  simp only [tail_eq, cap, indicator, mem_Icc, ← abs_le]
  by_cases hs : s < |x|
  · simp [hs, hs.not_ge, hrs.trans_lt hs, (hrs.trans_lt hs).not_ge]
  by_cases hr : r < |x|
  · simp only [ite_eq_left hr, ite_eq_right hs, ite_eq_right hr.not_ge,
      ite_eq_left (not_lt.mp hs)]
    linarith [sq_nonneg (a - f x)]
  simp [hr, hs, not_lt.mp hr, not_lt.mp hs]

/-- Cauchy–Schwarz on the union of the two reflected strips. -/
lemma shell_sq (hf : Good f) (hr : 0 ≤ r) (hrs : r < s) :
    ((∫ x, tail f r x) - ∫ x, tail f s x)^2 ≤
      2*(s-r)*((∫ x, tail f r x ^ 2) - ∫ x, tail f s x ^ 2) := by
  have i₁ := hf.tail r
  have i₂ := hf.tail s
  let m := (∫ x, tail f r x) - ∫ x, tail f s x
  let a := m / (2*(s-r))
  have he := integral_mono ((i₁.int.sub' i₂.int).const_mul (2*a))
    (addInt (((cap_int s).sub' (cap_int r)).const_mul (a^2)) (i₁.sq.int.sub' i₂.sq.int))
    (shell_point (f := f) hrs.le a)
  rw [integral_const_mul, integral_sub i₁.int i₂.int, integral_add
    (((cap_int s).sub' (cap_int r)).const_mul (a^2)) (i₁.sq.int.sub' i₂.sq.int),
    integral_const_mul, integral_sub (cap_int s) (cap_int r),
    integral_sub i₁.sq.int i₂.sq.int, cap_mass hr, cap_mass (hr.trans hrs.le)] at he
  have ha : a * (2*(s-r)) = m := div_mul_cancel₀ _ (by have := sub_pos.mpr hrs; positivity)
  have he' : ((∫ x, tail f r x ^ 2) - ∫ x, tail f s x ^ 2) ≥ a^2 * (2*(s-r)) := by
    change 2*a*m ≤ _ at he
    rw [← ha] at he
    linarith only [he]
  change m^2 ≤ _
  rw [← ha]
  linarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ 2*(s-r) by linarith)]

lemma no_tail (hf : Within f R) : tail f R = fun _ => 0 := by
  funext t
  rw [tail_eq]
  split
  · exact hf _ ‹_›
  · rfl

lemma outer_sq (hf : Prob f R) (hr : 0 ≤ r) (hrs : r < R) :
    (∫ x, tail f r x)^2 ≤ 2*(R-r)*(∫ x, f x ^ 2) := by
  have hh := shell_sq hf.toGood hr hrs
  simp only [no_tail hf.supp, integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  refine integral_mono (hf.toGood.tail r).sq.int hf.sq.int ?_
  intro t
  dsimp
  rw [tail_eq]
  split <;> simp [sq_nonneg]

end TruthMines.Results.Autoconvolution

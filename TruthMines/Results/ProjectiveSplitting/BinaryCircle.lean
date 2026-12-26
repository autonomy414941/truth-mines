module

public import TruthMines.Results.ProjectiveSplitting.Fiber

/-!
# The exceptional archimedean root for p = 2

Only a real root can be outside the unit disk for 2X³+X²−X+2.
There is at most one such root, with modulus less than 7/5.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

private lemma strict {s t : ℝ} (hs : 1 ≤ s) (h : s < t) :
    (s-1)*(2*s+1)*s < (t-1)*(2*t+1)*t := by
  have hp : 0 < 2*s+1 := by linarith
  have ht : 1 < t := hs.trans_lt h
  have h1 := mul_lt_mul_of_pos_right (sub_lt_sub_right h 1) hp
  have h2 := mul_le_mul_of_nonneg_left (show 2*s+1 ≤ 2*t+1 by linarith) (by linarith : 0 ≤ t-1)
  exact (mul_lt_mul_of_pos_right (h1.trans_le h2) (by linarith : 0 < s)).trans
    (mul_lt_mul_of_pos_left h (mul_pos (by linarith) (by linarith)))

variable {x y : ℂ}

private lemma real_root (hx : equation 2 1 (-1) 1 x) (hb : 1 ≤ ‖x‖) :
    x.im = 0 ∧ 1 < -x.re ∧ -x.re < 7/5 ∧
    (-x.re-1)*(2*(-x.re)+1)*(-x.re) = 2 ∧ ‖x‖ = -x.re := by
  have hr : 2*x.re^3 - 6*x.re*x.im^2 + x.re^2 - x.im^2 - x.re + 2 = 0 := by
    have H := congrArg Complex.re (show 2*(x^3+1)+(x^2-x) = 0 by
      simpa [equation] using hx)
    rw [two_mul] at H
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.add_re,Complex.sub_re,
      Complex.one_re,Complex.zero_re,Complex.mul_im] at H
    linear_combination H
  have hi : x.im * (6*x.re^2 - 2*x.im^2 + 2*x.re - 1) = 0 := by
    have H := congrArg Complex.im (show 2*(x^3+1)+(x^2-x) = 0 by
      simpa [equation] using hx)
    rw [two_mul] at H
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.add_im,Complex.sub_im,
      Complex.one_im,Complex.zero_im,Complex.mul_im] at H
    linear_combination H
  have hs : 1 ≤ x.re^2 + x.im^2 := by
    have H := one_le_pow₀ (n := 2) hb
    rw [Complex.sq_norm,Complex.normSq_apply] at H
    nlinarith
  have he : x.im = 0 := by
    rcases mul_eq_zero.mp hi with h|h
    · exact h
    have H : (4*x.re+1)*(x.re^2+x.im^2) = 2 := by linear_combination x.re*h - hr
    have hl : -1/4 < x.re := by
      by_contra! hle
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 4*x.re+1 ≤ 0)
        (by linarith : 0 ≤ x.re^2+x.im^2)]
    have hu : x.re ≤ 1/4 := by
      nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 4*x.re+1)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ x.re+1/4) (by linarith : 0 ≤ 1/4-x.re)]
  rw [he] at hr hs
  have hlt : 1 < -x.re := by
    rcases le_or_gt 0 x.re with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hs h, sq_nonneg (x.re-1)]
    · by_contra! hh
      have hh' : x.re = -1 := by nlinarith
      rw [hh'] at hr
      norm_num at hr
  have h2 : (-x.re-1)*(2*(-x.re)+1)*(-x.re) = 2 := by linear_combination -hr
  refine ⟨he,hlt,?_,h2,?_⟩
  · rcases lt_trichotomy (-x.re) (7/5) with h|h|h
    · exact h
    · rw [h] at h2
      norm_num at h2
    · linarith [strict (by norm_num : (1:ℝ) ≤ 7/5) h]
  · have hh := Complex.sq_norm x
    rw [Complex.normSq_apply,he] at hh
    nlinarith [norm_nonneg x]

lemma outer_size (hx : equation 2 1 (-1) 1 x) (hb : 1 ≤ ‖x‖) :
    1 < ‖x‖ ∧ ‖x‖ < 7/5 := by
  obtain ⟨_,hl,hu,_,hs⟩ := real_root hx hb
  rwa [hs,and_iff_right hl]

lemma outer_unique (hx : equation 2 1 (-1) 1 x) (hb : 1 ≤ ‖x‖)
    (hy : equation 2 1 (-1) 1 y) (ha : 1 ≤ ‖y‖) : x = y := by
  obtain ⟨hi,hl,_,h,_⟩ := real_root hx hb
  obtain ⟨hi',hl',_,h',_⟩ := real_root hy ha
  apply Complex.ext _ (hi.trans hi'.symm)
  rcases lt_trichotomy (-x.re) (-y.re) with ht|ht|ht
  · linarith [strict hl.le ht]
  · exact neg_injective ht
  · linarith [strict hl'.le ht]

end TruthMines.Results.ProjectiveSplitting

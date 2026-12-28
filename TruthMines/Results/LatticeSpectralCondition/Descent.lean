module

public import TruthMines.Results.LatticeSpectralCondition.Landen

/-!
# Excluding every violation by descent
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

variable {t : ℝ} {z s : ℂ}

private theorem Violation.bounded_away (h : Violation t z s) (ht : t ≤ 1/100) :
    1/5 ≤ ‖s‖ := by
  have ht0 := h.pos
  have he := congrArg norm h.balance
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, norm_mul, norm_mul,
    norm_mul, Complex.norm_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1+t^2),
    Complex.ofReal_one] at he
  have hlo : 4/5 ≤ ‖1+z‖^2 := by
    have ha := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at ha
    nlinarith [h.norm_le]
  have hu : 2 * (1+t^2) * ‖z‖ ≤ 4*t :=
    (mul_le_mul_of_nonneg_left h.norm_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) ht0.le)
  have ha := mul_le_mul_of_nonneg_left hu (norm_nonneg s)
  apply le_of_mul_le_mul_left _ ht0
  nlinarith [mul_le_mul_of_nonneg_left hlo ht0.le]

private theorem Violation.growth (h : Violation t z s) (ht : t ≤ 1/100) :
    11/10 * (1 - ‖s‖) ≤ 1 - ‖(flipDisk t s)^2‖ := by
  have ht0 := h.pos
  have ht1 := h.lt
  have hs := h.bad
  have hm := h.bounded_away ht
  have hu : ‖1 - (t : ℂ)*s‖^2 ≤ (101/100 : ℝ)^2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    linarith [mul_le_of_le_one_right ht0.le hs.le]
  have hb : 11/10 * ‖1 - (t : ℂ)*s‖^2 ≤ (1-t^2)*(1+‖s‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1-t^2 by nlinarith)]
  have hd := flip_den ht0.le ((mul_le_of_le_one_right ht0.le hs.le).trans_lt ht1)
  rw [norm_pow]
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hd) 2)
  rw [flip_defect ht0.le ht1 hs.le]
  linarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hs.le)]

private theorem Violation.absurd_small (h : Violation t z s) (ht : t ≤ 1/100) : False := by
  have hstep (n : ℕ) : ∃ u w y, Violation u w y ∧ u ≤ 1/100 ∧
      (1 + n/10 : ℝ) * (1-‖s‖) ≤ 1-‖y‖ := by
    induction n with
    | zero => exact ⟨t, z, s, h, ht, by simp⟩
    | succ n ih =>
      obtain ⟨u, w, y, hw, hu, hy⟩ := ih
      obtain ⟨r, hr, hc⟩ := hw.descend
      refine ⟨r, _, _, hc, by nlinarith [hw.pos], ?_⟩
      push_cast
      nlinarith [hw.growth hu, h.bad, show 0 ≤ (n : ℝ) * (1-‖s‖) from mul_nonneg (by positivity) (sub_nonneg.mpr h.bad.le)]
  obtain ⟨n, hn⟩ := exists_nat_gt (10 / (1-‖s‖))
  obtain ⟨u, w, y, _, _, hy⟩ := hstep n
  rw [div_lt_iff₀ (sub_pos.mpr h.bad)] at hn
  linarith [norm_nonneg y, h.bad]

theorem Violation.impossible (h : Violation t z s) : False := by
  have hstep (n : ℕ) : ∃ u w y, Violation u w y ∧ u ≤ t ∧ u ≤ t^n := by
    induction n with
    | zero => exact ⟨t, z, s, h, le_rfl, by simpa using h.lt.le⟩
    | succ n ih =>
      obtain ⟨u, w, y, hw, hut, hu⟩ := ih
      obtain ⟨r, hr, hc⟩ := hw.descend
      rw [pow_succ]
      exact ⟨r, _, _, hc, by nlinarith [hw.pos, hw.lt], hr.trans (by rw [sq]; exact mul_le_mul hu hut hw.pos.le (pow_nonneg h.pos.le _))⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1/100) h.lt
  obtain ⟨u, w, y, hw, _, hu⟩ := hstep n
  exact hw.absurd_small (hu.trans hn.le)

end TruthMines.LatticeSpectralCondition

module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Alias


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma phase_dist (x y : ℝ) : ‖phase x - phase y‖ ≤ |x-y| := by
  have h : phase y - phase x = phase y * (1-phase (x-y)) := by
    rw [mul_sub, mul_one, ← phase_add, add_sub_cancel]
  rw [norm_sub_rev, h, norm_mul, phase_norm, one_mul]
  exact phase_move _

lemma step_small {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) (j : L3) :
    ‖k‖/n ≤ 2*span₃ n j := by
  have h := div_le_div_of_nonneg_right (norm_zone hk) (cast_pos hn).le
  rw [mul_div_assoc] at h
  exact h.trans (by gcongr; exact span_floor n j)

lemma dispersion_delta {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    (i : Axis) (j : L3) (a : ℤ) :
    |dispersion (fine n k (combine i j a)) - disp₃ (foot n j)| ≤
      ‖1 - phase (sample n (k i) a)‖^2 + 12 * (‖k‖/n) * span₃ n j := by
  have hn' := cast_pos hn
  rw [dispersion, Fin.sum_univ_succAbove _ i, alias_coord, combine_self, disp₃,
    add_sub_assoc, ← Finset.sum_sub_distrib, phase_norm_sq]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (sq_nonneg _)]
  apply add_le_add_right
  have hbound (t : Fin 3) :
      |(2*Real.sin (fine n k (combine i j a) (i.succAbove t)/2))^2 -
        (2*Real.sin (foot n j t/2))^2| ≤ 4 * (‖k‖/n) * span₃ n j := by
    let x := fine n k (combine i j a) (i.succAbove t)
    let y := foot n j t
    have he : |x-y| ≤ ‖k‖/n := by
      dsimp only [x,y,foot]
      rw [alias_coord, combine_other, sample_shift, abs_div, abs_of_pos hn']
      exact div_le_div_of_nonneg_right (coord_abs k _) hn'.le
    have hy := span_coord n j t
    have hx : |x| ≤ 3*span₃ n j := by
      change |y| ≤ _ at hy
      linarith [abs_sub_abs_le_abs_sub x y, step_small hn hk j]
    rw [← phase_norm_sq x, ← phase_norm_sq y, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hh := abs_norm_sub_norm_le (1-phase x) (1-phase y)
    rw [sub_sub_sub_cancel_left, norm_sub_rev (phase y) (phase x)] at hh
    have ha := hh.trans ((phase_dist x y).trans he)
    have hb := span_pos hn j
    rw [show 4 * (‖k‖/n) * span₃ n j = 4 * span₃ n j * (‖k‖/n) by ring]
    exact mul_le_mul (by change |y| ≤ _ at hy; linarith [phase_move x, phase_move y])
      ha (abs_nonneg _) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun t _ => hbound t)).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

lemma inv_gap {A B s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (ha : c*s^2 ≤ A) (hb : c*s^2 ≤ B) :
    |A⁻¹-B⁻¹| ≤ |A-B| / (c^2*s^4) := by
  have hA : 0 < A := lt_of_lt_of_le (by positivity) ha
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb
  rw [abs_sub_comm, show B⁻¹-A⁻¹ = (A-B)/(A*B) by field_simp, abs_div,
    abs_of_pos (mul_pos hA hB)]
  have h : c^2*s^4 ≤ A*B := by
    rw [show c^2*s^4 = (c*s^2)*(c*s^2) by ring]
    gcongr
  gcongr

lemma row_floor {c : ℝ} (hc : 0 < c)
    (hs : ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x)
    {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    {i : Axis} {j : L3} (hj : j ∈ slab n) {a : ℤ} (ha : a ∈ band n)
    (hh : combine i j a ≠ 0) :
    (c/2)^2 * (span₃ n j)^2 ≤ dispersion (fine n k (combine i j a)) := by
  have he := fine_mem hn hk ((combine_mem i).mpr ⟨ha,hj⟩)
  refine le_trans ?_ (dispersion_lower hc hs he (high_ne hn hk hh))
  rw [← mul_pow, ← mul_pow]
  have := span_pos hn j
  apply pow_le_pow_left₀ (by positivity)
  have hf := mul_le_mul_of_nonneg_left (span_fine hn hk hh) hc.le
  linarith

lemma transverse_floor {c : ℝ} (hc : 0 < c)
    (hs : ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x)
    {n : ℕ} (hn : 2 ≤ n) {j : L3} (hj : j ∈ slab n) (h0 : j ≠ 0) :
    (c/2)^2 * (span₃ n j)^2 ≤ disp₃ (foot n j) := by
  rw [← mul_pow, span_eq hn h0]
  exact le_trans (by gcongr; linarith) (disp₃_lower hc hs (foot_le hn hj))

end

end TruthMines.Results.WilsonThinSlope

module

public import TruthMines.Results.RadoBoundedness.TwoScale11

/-!
# Coordinates for the two logarithmic scales

Normalize the negative coefficient to magnitude one. Each positive coefficient
below one has an eighth root, and the reciprocal of each coefficient above one
has a cube root. Choosing the smaller coarse root leaves enough room for the
second logarithmic scale.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

namespace SingletonFifth

/-- The coefficient ratios and the strict inequality supplied by an eleven-colour obstruction. -/
inductive RatioChart (x w : ℝ) : Prop where
  | below (q z : ℝ) (hq : 0 < q ∧ q < 1) (hz : 0 < z ∧ z < 1)
      (hx : x = q^8) (hw : w = z^2) (cap : 1 < q^5+z) : RatioChart x w
  | mixedSmall (q z : ℝ) (hq : 0 < q ∧ q < 1) (hz : 0 < z ∧ z < 1)
      (hx : x = q^8) (hw : w*z^3 = 1) (ord : q ≤ z) (cap : 1 < q^5+z^3) : RatioChart x w
  | mixedLarge (q z : ℝ) (hq : 0 < q ∧ q < 1) (hz : 0 < z ∧ z < 1)
      (hx : x = q^8) (hw : w*z^3 = 1) (ord : z ≤ q) (cap : 1 < z^5+q^4) : RatioChart x w
  | above (q z : ℝ) (hq : 0 < q ∧ q < 1) (hz : 0 < z ∧ z < 1)
      (hx : x*q^3 = 1) (hw : w*z^3 = 1) (ord : z ≤ q) (cap : 1 < z^5+q^3) : RatioChart x w

private theorem root {u : ℝ} (hu : 0 < u) (h1 : u < 1) {n : ℕ} (hn : 0 < n) :
    ∃ q : ℝ, (0 < q ∧ q < 1) ∧ q^n = u := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨u ^ (1/(n:ℝ)),⟨Real.rpow_pos_of_pos hu _,Real.rpow_lt_one hu.le h1 (by positivity)⟩,?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, one_div, inv_mul_cancel₀ hn'.ne',Real.rpow_one]

private theorem cap {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hno : ¬ AvoidsThree a b (-c) 11) {x w q y : ℝ}
    (haN : (a:ℝ) = c*x) (hbN : (b:ℝ) = c*w)
    (hq : 0 < q ∧ q < 1) (hy : 0 < y ∧ y < 1) (compat : q^8 ≤ y^2)
    (hx : x = q^8 ∨ x*q^3 = 1) (hw : w = y^2 ∨ w*y = 1) : 1 < q^5+y := by
  have hcomp : (1/y)^2 ≤ (1/q)^8 := by
    rw [div_pow,div_pow,one_pow,one_pow]
    exact one_div_le_one_div_of_le (pow_pos hq.1 _) compat
  have hA : (a:ℝ)*(1/q)^8=c ∨ a=(c:ℝ)*(1/q)^3 := by
    rcases hx with h | h
    · left; rw [haN,h]; field_simp [hq.1.ne']
    · right; rw [haN]; field_simp [hq.1.ne']; linear_combination h
  have hB : (b:ℝ)*(1/y)^2=c ∨ b=(c:ℝ)*(1/y) := by
    rcases hw with h | h
    · left; rw [hbN,h]; field_simp [hy.1.ne']
    · right; rw [hbN]; field_simp [hy.1.ne']; linear_combination h
  have HH := two_scale_cap_sum ha hb hc hno ((one_lt_div hq.1).mpr hq.2)
    ((one_lt_div hy.1).mpr hy.2) hcomp hA hB
  simpa [div_pow] using HH

theorem ratio_chart {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (hno : ¬ AvoidsThree a b (-c) 11) {x w : ℝ}
    (haN : (a:ℝ) = c*x) (hbN : (b:ℝ) = c*w) : RatioChart x w := by
  have hp : (0:ℝ) < c := by exact_mod_cast hc
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast ha.trans_le hab
  have hw' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hx : 0 < x := by rw [haN] at ha'; exact pos_of_mul_pos_right ha' hp.le
  have hw : 0 < w := by rw [hbN] at hb'; exact pos_of_mul_pos_right hb' hp.le
  have ho : x ≤ w := (mul_le_mul_iff_right₀ hp).mp (by simpa only [← haN,← hbN] using hw')
  have hx1 : x ≠ 1 := by
    rintro rfl
    have he : a=c := by exact_mod_cast (show (a:ℝ)=c by simpa using haN)
    exact hn.h₁₃ (by omega)
  have hw1 : w ≠ 1 := by
    rintro rfl
    have he : b=c := by exact_mod_cast (show (b:ℝ)=c by simpa using hbN)
    exact hn.h₂₃ (by omega)
  have hpows {k : ℕ} (hk : 0 < k) {q : ℝ} (hq : 0 < q ∧ q < 1) :
      0 < q^k ∧ q^k < 1 := ⟨pow_pos hq.1 _,pow_lt_one₀ hq.1.le hq.2 hk.ne'⟩
  have hi {u : ℝ} (h : 1 < u) :
      ∃ q : ℝ, (0 < q ∧ q < 1) ∧ u*q^3 = 1 := by
    have hu : 0 < u := zero_lt_one.trans h
    obtain ⟨q,hq,hqu⟩ := root (one_div_pos.mpr hu) ((div_lt_one hu).mpr h) (by decide : 0 < 3)
    exact ⟨q,hq,by rw [hqu]; field_simp⟩
  rcases lt_or_gt_of_ne hx1 with h | h
  · obtain ⟨q,hq,hxq⟩ := root hx h (by decide : 0 < 8)
    rcases lt_or_gt_of_ne hw1 with hh | hh
    · obtain ⟨z,hz,hwz⟩ := root hw hh (by decide : 0 < 2)
      exact .below q z hq hz hxq.symm hwz.symm (cap ha (ha.trans_le hab) hc hno haN hbN hq hz
        (by simpa only [hxq,hwz] using ho) (.inl hxq.symm) (.inl hwz.symm))
    · obtain ⟨z,hz,hwz⟩ := hi hh
      rcases le_total q z with hqz | hzq
      · apply RatioChart.mixedSmall q z hq hz hxq.symm hwz hqz
        apply cap ha (ha.trans_le hab) hc hno haN hbN hq (hpows (by decide) hz) _ (.inl hxq.symm) (.inr hwz)
        rw [← pow_mul]
        exact (pow_le_pow_left₀ hq.1.le hqz _).trans (pow_le_pow_of_le_one hz.1.le hz.2.le (by decide))
      · apply RatioChart.mixedLarge q z hq hz hxq.symm hwz hzq
        apply cap (ha.trans_le hab) ha hc (fun h => hno (avoidsThree_swap₁₂ h))
          hbN haN hz (hpows (by decide) hq) _ (.inr hwz) (.inl (by rw [← pow_mul,hxq]))
        rw [← pow_mul]
        exact pow_le_pow_left₀ hz.1.le hzq 8
  · obtain ⟨q,hq,hxq⟩ := hi h
    obtain ⟨z,hz,hwz⟩ := hi (h.trans_le ho)
    have hzq : z ≤ q := by
      by_contra! he
      have hz3 := pow_lt_pow_left₀ he hq.1.le (by decide : 3 ≠ 0)
      have : x*q^3 < w*z^3 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right ho (pow_nonneg hq.1.le _))
        (mul_lt_mul_of_pos_left hz3 hw)
      linarith
    apply RatioChart.above q z hq hz hxq hwz hzq
    apply cap (ha.trans_le hab) ha hc (fun h => hno (avoidsThree_swap₁₂ h)) hbN haN hz
      (hpows (by decide) hq) _ (.inr hwz) (.inr hxq)
    rw [← pow_mul]
    exact (pow_le_pow_left₀ hz.1.le hzq _).trans (pow_le_pow_of_le_one hq.1.le hq.2.le (by decide))

end SingletonFifth

end TruthMines.RadoBoundedness

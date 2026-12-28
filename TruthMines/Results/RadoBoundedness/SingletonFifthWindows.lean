module

public import TruthMines.Results.RadoBoundedness.SingletonFifthCharts
public import TruthMines.Results.RadoBoundedness.SingletonFifthCompact

/-!
# The compact range and the two limiting ranges of the coefficient ratios
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonFifth

open SingletonFifthCompact

theorem bound_scale {a b c k : ℝ} (hk : 0 ≤ k) (h : Bound a b c) :
    Bound (k*a) (k*b) (k*c) := by
  unfold Bound at h ⊢
  simp only [← mul_add,← mul_sub,abs_mul,abs_of_nonneg hk]
  convert mul_le_mul_of_nonneg_left h (pow_nonneg hk 12) using 1 <;> ring

private theorem eighth_lower {q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ 8*q^8) : 3/4 ≤ q := by
  by_contra! he
  have hp := pow_le_pow_left₀ hq he.le 8
  norm_num at hp
  linarith

private theorem cube_lower {q u : ℝ} (hq : 0 ≤ q) (h : u*q^3=1)
    (upper : u ≤ 4) : 3/5 ≤ q := by
  by_contra! he
  have hp := mul_le_mul upper (pow_le_pow_left₀ hq he.le 3) (pow_nonneg hq 3) (by norm_num)
  norm_num at hp
  linarith

theorem compact {x w : ℝ} (x0 : 0 < x) (w0 : 0 < w) (ord : x ≤ w)
    (hs : 1/8 ≤ x) (hl : w ≤ 4) (H : RatioChart x w) : Bound x w 1 := by
  cases H with
  | below q z hq hz hx hw cap =>
    subst x w
    apply below ⟨eighth_lower hq.1.le (by linarith),hq.2.le⟩ ⟨?_,hz.2.le⟩
      (by linarith) ord (by linarith) cap.le
    by_contra! he
    have := pow_le_pow_left₀ hz.1.le he.le 2
    nlinarith
  | mixedSmall q z hq hz hx hw hqz cap =>
    have hz3 : 0 ≤ z^3 := pow_nonneg hz.1.le _
    have hh := mixedSmall ⟨eighth_lower hq.1.le (by linarith),hq.2.le⟩
      ⟨cube_lower hz.1.le hw hl,hz.2.le⟩
      (by nlinarith [mul_nonneg (show 0 ≤ 8*x-1 by linarith) hz3])
      (by nlinarith [mul_le_mul_of_nonneg_right ord hz3])
      (by nlinarith [mul_le_mul_of_nonneg_right hl hz3]) hqz cap.le
    convert bound_scale w0.le hh using 1 <;> first | linarith | (ring_nf; nlinarith [congrArg (fun t => x*t) hw])
  | mixedLarge q z hq hz hx hw hzq cap =>
    have hz3 : 0 ≤ z^3 := pow_nonneg hz.1.le _
    have hh := mixedLarge ⟨eighth_lower hq.1.le (by linarith),hq.2.le⟩
      ⟨cube_lower hz.1.le hw hl,hz.2.le⟩
      (by nlinarith [mul_nonneg (show 0 ≤ 8*x-1 by linarith) hz3])
      (by nlinarith [mul_le_mul_of_nonneg_right ord hz3])
      (by nlinarith [mul_le_mul_of_nonneg_right hl hz3]) hzq cap.le
    convert bound_scale w0.le hh using 1 <;> first | linarith | (ring_nf; nlinarith [congrArg (fun t => x*t) hw])
  | above q z hq hz hx hw hzq cap =>
    have hz3 := pow_nonneg hz.1.le 3
    have hq3 : q^3 ≤ 1 := pow_le_one₀ hq.1.le hq.2.le
    have hh := above ⟨cube_lower hq.1.le hx (ord.trans hl),hq.2.le⟩
      ⟨cube_lower hz.1.le hw hl,hz.2.le⟩
      (by nlinarith [mul_le_mul_of_nonneg_right hq3 hz3])
      (pow_le_pow_left₀ hz.1.le hzq 3)
      (by nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hz3) (pow_nonneg hq.1.le 3)])
      cap.le
    have h1 : x*w*z^3=x := by rw [mul_assoc,hw,mul_one]
    have h2 : x*w*q^3=w := by rw [mul_right_comm,hx,one_mul]
    have h3 : x*w*(q^3*z^3)=1 := by calc
      _ = (x*q^3)*(w*z^3) := by ring
      _ = 1 := by rw [hx,hw,mul_one]
    simpa only [h1,h2,h3] using bound_scale (mul_nonneg x0.le w0.le) hh

private theorem fifth_of_eighth {q : ℝ} (hq : 0 ≤ q) (h : q^8 ≤ 1/8) :
    q^5 ≤ 11/40 ∧ q^3 ≤ 1/2 := by
  constructor
  · by_contra! he
    have h1 := pow_lt_pow_left₀ he (by norm_num) (by decide : 8 ≠ 0)
    have h2 := pow_le_pow_left₀ (pow_nonneg hq 8) h 5
    norm_num at h1 h2
    nlinarith only [h1,h2]
  · by_contra! he
    have h1 := pow_lt_pow_left₀ he (by norm_num) (by decide : 8 ≠ 0)
    have h2 := pow_le_pow_left₀ (pow_nonneg hq 8) h 3
    norm_num at h1 h2
    nlinarith only [h1,h2]

private theorem gap_from_window {e w : ℝ} (he0 : 0 ≤ e) (he : e ≤ 11/40)
    (hlo : (1-e)^2 ≤ w) (hhi : w*(1-e) ≤ 1) :
    13/25 ≤ w ∧ |w-1| ≤ 2*e ∧ w-1 ≤ 3*e/2 := by
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤29/40) (show (29/40:ℝ) ≤ 1-e by linarith) 2
  have hU : w ≤ 1+3*e/2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < 1-e by linarith)).mp
    nlinarith only [hhi,mul_nonneg he0 (show 0 ≤ 1/2-3*e/2 by linarith)]
  exact ⟨by nlinarith,abs_le.mpr ⟨by nlinarith [sq_nonneg e],by linarith⟩,by linarith⟩

private theorem small_data {x w q : ℝ} (x0 : 0 < x) (hq : 0 ≤ q) (hx : x=q^8)
    (hs : x ≤ 1/8) (wl : (1-q^5)^2 ≤ w) (wu : w*(1-q^5) ≤ 1) :
    ∃ e : ℝ, 0 ≤ e ∧ e^8=x^5 ∧ 13/25 ≤ w ∧ |w-1| ≤ 2*e ∧ |x+w-1| ≤ 2*e := by
  have ⟨h5,h3⟩ := fifth_of_eighth hq (hx ▸ hs)
  have ⟨h1,h2,h3'⟩ := gap_from_window (pow_nonneg hq 5) h5 wl wu
  have hxge : x ≤ q^5/2 := by nlinarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg hq 5)]
  refine ⟨q^5,pow_nonneg hq _,by rw [hx]; ring,h1,h2,abs_le.mpr ⟨?_,?_⟩⟩
  · have := (abs_le.mp h2).1; linarith
  · linarith

theorem small {x w : ℝ} (x0 : 0 < x) (w0 : 0 < w) (hs : x ≤ 1/8) (H : RatioChart x w) :
    ∃ e : ℝ, 0 ≤ e ∧ e^8=x^5 ∧ 13/25 ≤ w ∧ |w-1| ≤ 2*e ∧ |x+w-1| ≤ 2*e := by
  cases H with
  | below q z hq hz hx hw cap =>
    have h5 := (fifth_of_eighth hq.1.le (hx ▸ hs)).1
    apply small_data x0 hq.1.le hx hs
    · rw [hw]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · have hz2 := pow_le_one₀ hz.1.le hz.2.le (n:=2)
      nlinarith [mul_nonneg w0.le (pow_nonneg hq.1.le 5)]
  | mixedSmall q z hq hz hx hw hqz cap =>
    apply small_data x0 hq.1.le hx hs
    · have h5 := (fifth_of_eighth hq.1.le (hx ▸ hs)).1
      have hz3 := pow_le_one₀ hz.1.le hz.2.le (n:=3)
      have h5p := pow_nonneg hq.1.le 5
      have := mul_le_mul_of_nonneg_left hz3 w0.le
      nlinarith [pow_le_one₀ (by linarith : 0 ≤ 1-q^5) (by linarith : 1-q^5 ≤ 1) (n:=2)]
    · nlinarith [mul_lt_mul_of_pos_left cap w0]
  | mixedLarge q z hq hz hx hw hzq cap =>
    have hq5 := (fifth_of_eighth hq.1.le (hx ▸ hs)).1
    have hz5 := pow_le_pow_left₀ hz.1.le hzq 5
    have h4 : q^4 ≤ 1/2 := by
      by_contra! he
      have := pow_lt_pow_left₀ he (by norm_num) (by decide : 2≠0)
      nlinarith
    linarith
  | above q z hq hz hx hw hzq cap =>
    have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.1.le hq.2.le (n:=3)) x0.le
    linarith

private lemma large_data {x w z : ℝ} (x0 : 0 < x) (w0 : 0 < w) (hz : 0 < z)
    (h : 4 ≤ w) (hw : w*z^3=1) (xl : (1-z^5)^2 ≤ x) (xu : x*(1-z^5) ≤ 1) : Bound x w 1 := by
  have h3 : z^3 ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hz.le 3)]
  have h5 : z^5 ≤ 1/10 := by
    by_contra! he
    have h1 := pow_lt_pow_left₀ he (by norm_num) (by decide : 3 ≠ 0)
    have h2 := pow_le_pow_left₀ (pow_nonneg hz.le 3) h3 5
    norm_num at h1 h2
    nlinarith only [h1,h2]
  have hxlo : 4/5 ≤ x := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) (show 9/10≤1-z^5 by linarith) 2]
  have hxhi : x ≤ 10/9 := by nlinarith [mul_le_mul_of_nonneg_left h5 x0.le]
  have hxg := (gap_from_window (pow_nonneg hz.le 5) (show z^5 ≤ 11/40 by linarith) xl xu).2.1
  have hh : (w^3*z^5)^3=w^4 := by
    calc
      _ = w^4*(w*z^3)^5 := by ring
      _ = _ := by rw [hw]; ring
  unfold Bound
  rw [abs_of_nonneg (show 0 ≤ w-1 by linarith),abs_of_nonneg (show 0 ≤ x+w-1 by linarith)]
  calc
    _ ≤ ((13/10*w)*(2*z^5)*w*(21/20*w))^3 := by
      have hpos : 0 ≤ w-1 := by linarith
      have htpos : 0 ≤ x+w-1 := by linarith
      gcongr <;> linarith
    _ = (273/100)^3 * (w^3*z^5)^3 := by ring
    _ = (273/100)^3 * w^4 := by rw [hh]
    _ ≤ 59*(x*w*1)^4 := by
      rw [mul_one,mul_pow,←mul_assoc]
      gcongr
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/5) hxlo 4]

theorem large {x w : ℝ} (x0 : 0 < x) (w0 : 0 < w) (h : 4 ≤ w)
    (H : RatioChart x w) : Bound x w 1 := by
  cases H with
  | below q z hq hz hx hw cap =>
    have := pow_le_one₀ hz.1.le hz.2.le (n:=2)
    linarith
  | mixedSmall q z hq hz hx hw hqz cap =>
    have h3 : z^3 ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hz.1.le 3)]
    have h5 := (pow_le_pow_left₀ hq.1.le hqz 5).trans
      (pow_le_pow_of_le_one hz.1.le hz.2.le (by decide : 3≤5))
    linarith
  | mixedLarge q z hq hz hx hw hzq cap =>
    have h5 := pow_le_one₀ hz.1.le hz.2.le (n:=5)
    apply large_data x0 w0 hz.1 h hw
    · have hh := pow_le_pow_left₀ (show 0 ≤ 1-z^5 by linarith) (show 1-z^5 ≤ q^4 by linarith) 2
      nlinarith
    · nlinarith [pow_le_one₀ hq.1.le hq.2.le (n:=8),mul_nonneg x0.le (pow_nonneg hz.1.le 5)]
  | above q z hq hz hx hw hzq cap =>
    apply large_data x0 w0 hz.1 h hw
    · have h5 := pow_le_one₀ hz.1.le hz.2.le (n:=5)
      have h5p := pow_nonneg hz.1.le 5
      have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.1.le hq.2.le (n:=3)) x0.le
      nlinarith [pow_le_one₀ (by linarith : 0 ≤ 1-z^5) (by linarith : 1-z^5≤1) (n:=2)]
    · nlinarith [mul_lt_mul_of_pos_left cap x0]

end TruthMines.RadoBoundedness.SingletonFifth

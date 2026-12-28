module

public import TruthMines.Results.RadoBoundedness.SingletonFifthWindows
public import TruthMines.Results.RadoBoundedness.CoefficientHeight

/-!
# Three-quarters singleton slope and the Archimedean bounds

Let `x = a/c`, `w = b/c`, `Z = abc`, `D = |(a+b)(a-c)(b-c)|`, and
`T = |a+b-c|`. The middle region and the large-`b` region satisfy
`(DT)^3 ≤ 59Z^4`. In the remaining region `x ≤ 1/8`, the two-scale
colouring gives `|w-1|,|x+w-1| ≤ 2x^(5/8)`. These two gaps absorb
all eight or sixteen factors in the three relevant product inequalities.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

open SingletonFifthCompact

namespace SingletonFifth

private def SmallBound (a b c : ℝ) : Prop :=
  a^2*((a+b)*|a-c| * |b-c|)^9*|a+b-c|^7 ≤ 1245351*(a*b*c)^12 ∧
  a^2*((a+b)*|b-c|)^3*|a+b-c|^5 ≤ 90*b^3*(a*c)^5 ∧
  a^2*(|a-c| * |b-c|)^3*|a+b-c|^5 ≤ 90*c^3*(a*b)^5 ∧
  |a+b-c|^8 ≤ 2^8*a^5*c^3 ∧
  a*((a+b)*|a-c| * |b-c| * |a+b-c|)^12 ≤ 172^4*c*(a*b*c)^16

private theorem small_scale {a b c k : ℝ} (hk : 0 ≤ k) (h : SmallBound a b c) :
    SmallBound (k*a) (k*b) (k*c) := by
  unfold SmallBound at h ⊢
  simp only [← mul_add,← mul_sub,abs_mul,abs_of_nonneg hk]
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert mul_le_mul_of_nonneg_left h1 (pow_nonneg hk 36) using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left h2 (pow_nonneg hk 13) using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left h3 (pow_nonneg hk 13) using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left h4 (pow_nonneg hk 8) using 1 <;> ring

  · convert mul_le_mul_of_nonneg_left h5 (pow_nonneg hk 49) using 1 <;> ring

private theorem small_products {x w e : ℝ} (x0 : 0 < x) (w0 : 0 < w)
    (hs : x ≤ 1/8) (he : 0 ≤ e) (he8 : e^8=x^5) (wl : 13/25 ≤ w)
    (hd : |w-1| ≤ 2*e) (ht : |x+w-1| ≤ 2*e) : SmallBound x w 1 := by
  have xm : 0 ≤ 1-x := by linarith
  have he16 : e^16 = x^10 := by calc
    _ = (e^8)^2 := by ring
    _ = _ := by rw [he8]; ring
  have cross : (x+w)*(1-x) ≤ (29/26)*w := by
    have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ (25/13)*w by linarith) x0.le
    have h2 := mul_le_mul_of_nonneg_right hs w0.le
    nlinarith [sq_nonneg x]
  have mc : (29/26:ℝ)^9*2^16 ≤ 1245351*w^3 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤13/25) wl 3]
  have bc : x+w ≤ (5/4)*w := by linarith
  have cb : x^2*(1-x)^3 ≤ (7/64)^2 := by
    have hp : x*(1-x) ≤ 7/64 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 7/8-x by linarith)]
    calc
      _ = (x*(1-x))^2*(1-x) := by ring
      _ ≤ (7/64)^2*1 := mul_le_mul (pow_le_pow_left₀ (mul_nonneg x0.le xm) hp 2)
        (by linarith) xm (by positivity)
      _ = _ := mul_one _
  have cc : 2^8*(7/64:ℝ)^2 ≤ 90*w^5 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤13/25) wl 5]
  unfold SmallBound
  rw [abs_of_nonpos (show x-1 ≤ 0 by linarith)]
  simp only [neg_sub,mul_one,one_pow]
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ x^2*((29/26*w)*(2*e))^9*(2*e)^7 := by gcongr
      _ = ((29/26)^9*2^16)*w^9*x^2*e^16 := by ring
      _ = ((29/26)^9*2^16)*(w^9*x^12) := by rw [he16]; ring
      _ ≤ (1245351*w^3)*(w^9*x^12) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ x^2*((5/4*w)*(2*e))^3*(2*e)^5 := by gcongr
      _ = x^2*((5/4)^3*2^8)*w^3*e^8 := by ring
      _ = x^2*((5/4)^3*2^8)*(w^3*x^5) := by rw [he8]; ring
      _ ≤ (1/8)^2*((5/4)^3*2^8)*(w^3*x^5) := by gcongr
      _ ≤ 90*(w^3*x^5) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ x^2*((1-x)*(2*e))^3*(2*e)^5 := by gcongr
      _ = (2^8*(x^2*(1-x)^3))*e^8 := by ring
      _ = (2^8*(x^2*(1-x)^3))*x^5 := by rw [he8]
      _ ≤ (2^8*(7/64)^2)*x^5 := by gcongr
      _ ≤ (90*w^5)*x^5 := by gcongr
      _ = _ := by ring

  · calc
      |x+w-1|^8 ≤ (2*e)^8 := pow_le_pow_left₀ (abs_nonneg _) ht 8
      _ = 2^8*x^5 := by rw [mul_pow, he8]

  · have k : (29/26:ℝ)^3*64 ≤ 172*w := by linarith
    calc
      _ ≤ x*((29/26*w)*(2*e)*(2*e))^12 := by gcongr
      _ = ((29/26)^3*64)^4*w^12*x*(e^8)^3 := by ring
      _ = ((29/26)^3*64)^4*(w^12*x^16) := by rw [he8]; ring
      _ ≤ (172*w)^4*(w^12*x^16) := by gcongr
      _ = _ := by ring

private theorem real_alternative {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (hno : ¬AvoidsThree a b (-c) 11) :
    Bound a b c ∨ SmallBound a b c := by
  have hp : (0:ℝ) < c := by exact_mod_cast hc
  let x := (a:ℝ)/c
  let w := (b:ℝ)/c
  have hx : (a:ℝ)=c*x := (mul_div_cancel₀ (a:ℝ) hp.ne').symm
  have hw : (b:ℝ)=c*w := (mul_div_cancel₀ (b:ℝ) hp.ne').symm
  have x0 : 0 < x := div_pos (by exact_mod_cast ha) hp
  have w0 : 0 < w := div_pos (by exact_mod_cast ha.trans_le hab) hp
  have ord : x ≤ w := div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  have chart := ratio_chart ha hab hc hn hno hx hw
  rw [hx,hw]
  by_cases hl : 4 ≤ w
  · left; simpa only [mul_one] using bound_scale hp.le (large x0 w0 hl chart)
  by_cases hs : 1/8 ≤ x
  · left; simpa only [mul_one] using bound_scale hp.le (compact x0 w0 ord hs (le_of_not_ge hl) chart)
  right
  obtain ⟨e,he,h8,hwl,hd,ht⟩ := small x0 w0 (le_of_not_ge hs) chart
  simpa only [mul_one] using small_scale hp.le (small_products x0 w0 (le_of_not_ge hs) he h8 hwl hd ht)

end SingletonFifth

/-- The degree-twelve test and the three small-source tests hold in alternative
regions for every primitive or imprimitive ordered eleven-colour obstruction. -/
theorem singleton_fifth_arch {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (hno : ¬ AvoidsThree a b (-c) 11) :
    let Z := a.natAbs*b.natAbs*c.natAbs
    let D := (a+b).natAbs*(a-c).natAbs*(b-c).natAbs
    let T := (a+b-c).natAbs
    (D*T)^3 ≤ 59*Z^4 ∨ (a.natAbs^2*D^9*T^7 ≤ 1245351*Z^12 ∧
      a.natAbs^2*((a+b).natAbs*(b-c).natAbs)^3*T^5 ≤ 90*b.natAbs^3*(a.natAbs*c.natAbs)^5 ∧
      a.natAbs^2*((a-c).natAbs*(b-c).natAbs)^3*T^5 ≤ 90*c.natAbs^3*(a.natAbs*b.natAbs)^5) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans_le hab
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  dsimp only
  rcases SingletonFifth.real_alternative ha hab hc hn hno with h | ⟨h1,h2,h3,_⟩
  · left
    unfold Bound at h
    apply (Nat.cast_le (α:=ℝ)).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Nat.cast_ofNat,Int.cast_abs,Int.cast_add,
      Int.cast_sub,abs_of_pos ha',abs_of_pos hb',abs_of_pos hc',abs_of_pos (add_pos ha' hb')] using h
  · right
    refine ⟨?_,?_,?_⟩ <;> apply (Nat.cast_le (α:=ℝ)).mp <;>
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Nat.cast_ofNat,Int.cast_abs,Int.cast_add,
        Int.cast_sub,abs_of_pos ha',abs_of_pos hb',abs_of_pos hc',abs_of_pos (add_pos ha' hb')] <;> assumption

/-- In the cusp the fifth-power gap and coefficient height control the total signed sum. -/
theorem compact_or_signed_sum_bound {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c))
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b (-c) 11) :
    (((a+b).natAbs*(a-c).natAbs*(b-c).natAbs)*(a+b-c).natAbs)^3 ≤
        59*(a.natAbs*b.natAbs*c.natAbs)^4 ∨
    (a+b-c).natAbs^4 ≤ 8^4*a.natAbs^7 := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans_le hab
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  rcases SingletonFifth.real_alternative ha hab hc hn hno with H | ⟨_,_,_,gap,_⟩
  · left
    unfold Bound at H
    apply (Nat.cast_le (α:=ℝ)).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Nat.cast_ofNat,Int.cast_abs,Int.cast_add,
      Int.cast_sub,abs_of_pos ha',abs_of_pos hb',abs_of_pos hc',abs_of_pos (add_pos ha' hb')] using H
  right
  have hh := coefficient_height_of_not_avoids_11 ha hab hc hn hg hno
  have cm : c^11 ≤ (40*a^3)^11 := calc
    c^11 ≤ (max b c)^11 := pow_le_pow_left₀ hc.le (le_max_right ..) _
    _ ≤ 40^11*(min a c)^29 := hh
    _ ≤ 40^11*(a^29) := by gcongr; exact min_le_left ..
    _ ≤ 40^11*a^33 := by gcongr; omega
    _ = (40*a^3)^11 := by ring
  have cc : c ≤ 40*a^3 := le_of_not_gt fun h =>
    (not_lt_of_ge cm) (pow_lt_pow_left₀ h (by positivity) (by decide))
  have cc' : (c:ℝ) ≤ 40*(a:ℝ)^3 := by exact_mod_cast cc
  have final : (|((a:ℝ)+b-c)|^4)^2 ≤ (8^4*(a:ℝ)^7)^2 := calc
    _ = |((a:ℝ)+b-c)|^8 := by ring
    _ ≤ _ := gap
    _ ≤ 2^8*(a:ℝ)^5*(40*(a:ℝ)^3)^3 := by gcongr
    _ ≤ (8^4*(a:ℝ)^7)^2 := by ring_nf; gcongr; norm_num
  have res := (sq_le_sq₀ (by positivity) (by positivity)).mp final
  apply (Nat.cast_le (α:=ℝ)).mp
  simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_natAbs,Nat.cast_ofNat,Int.cast_abs,
    Int.cast_sub,Int.cast_add,abs_of_pos ha'] using res

/-- The coefficient ratio controls the fourth power of the subset-sum product in the cusp. -/
theorem compact_or_cusp_products {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (hno : ¬ AvoidsThree a b (-c) 11) :
    let Z := a.natAbs*b.natAbs*c.natAbs
    let S := (a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs
    S^3 ≤ 59*Z^4 ∨ (a.natAbs*S^12 ≤ 172^4*c.natAbs*Z^16 ∧
      (a+b-c).natAbs^8 ≤ 2^8*a.natAbs^5*c.natAbs^3) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans_le hab
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  dsimp only
  rcases SingletonFifth.real_alternative ha hab hc hn hno with h | ⟨_,_,_,gap,h⟩
  · left
    unfold Bound at h
    apply (Nat.cast_le (α:=ℝ)).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Nat.cast_ofNat,Int.cast_abs,Int.cast_add,
      Int.cast_sub,abs_of_pos ha',abs_of_pos hb',abs_of_pos hc',abs_of_pos (add_pos ha' hb')] using h
  · right
    constructor <;> apply (Nat.cast_le (α:=ℝ)).mp <;>
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Nat.cast_ofNat,Int.cast_abs,Int.cast_add,
        Int.cast_sub,abs_of_pos ha',abs_of_pos hb',abs_of_pos hc',abs_of_pos (add_pos ha' hb')] <;> assumption

/-- The coefficient ratio controls the fourth power of the subset-sum product in the cusp. -/
theorem compact_or_fourth_power_ratio {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (hno : ¬ AvoidsThree a b (-c) 11) :
    let Z := a.natAbs*b.natAbs*c.natAbs
    let S := (a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs
    S^3 ≤ 59*Z^4 ∨ a.natAbs*S^12 ≤ 172^4*c.natAbs*Z^16 := by
  exact (compact_or_cusp_products ha hab hc hn hno).imp_right And.left

end TruthMines.RadoBoundedness

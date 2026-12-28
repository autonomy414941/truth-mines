module

public import TruthMines.Results.RadoBoundedness.AbcQuality
public import TruthMines.Results.RadoBoundedness.TerminalCusp
public import TruthMines.Results.RadoBoundedness.CoefficientHeight

/-!
# Height and abc quality in the remaining cusp

The fourth-power radical estimate and the coefficient height inequality
give a height exponent of 18/116 for the radical. The forced primorial
makes the constants effective.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
open UniqueFactorizationMonoid
namespace QuadraticAbc

private theorem power_bounds {A H m : ℕ} (hH : 0<H)
    (aspect : 10^79*A ≤ H) (coef : H^11 ≤ 40^11*A^29)
    (rad : (2*m)^4*A ≤ (172*3^11*5^5)^4*H) :
    10^126<H ∧ m^116 ≤ 10^1260*H^18 := by
  constructor
  · have U : (10^79)^29 ≤ 40^11*H^18 := by
      apply (Nat.mul_le_mul_right_iff (pow_pos hH 11)).mp
      calc
        _ ≤ (10^79)^29*(40^11*A^29) := Nat.mul_le_mul_left _ coef
        _ = 40^11*(10^79*A)^29 := by ring
        _ ≤ 40^11*H^29 := by gcongr
        _ = _ := by ring
    by_contra! low
    exact (by decide : ¬(10^79:ℕ)^29 ≤ 40^11*(10^126)^18)
      (U.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 18)))
  · have U : 2^116*m^116 ≤ 40^11*(172*3^11*5^5)^116*H^18 := by
      apply (Nat.mul_le_mul_right_iff (pow_pos hH 11)).mp
      calc
        _ ≤ (2^116*m^116)*(40^11*A^29) := Nat.mul_le_mul_left _ coef
        _ = 40^11*((2*m)^4*A)^29 := by ring
        _ ≤ 40^11*((172*3^11*5^5)^4*H)^29 := by gcongr
        _ = _ := by ring
    apply (Nat.mul_le_mul_left_iff (show 0<2^116 by decide)).mp
    calc
      _ ≤ _ := U
      _ ≤ (2^116*10^1260)*H^18 := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := Nat.mul_assoc ..

private theorem quality_aux {b r K H : ℕ} (hb : 1 < b) (h4 : 4 ^ 15 ≤ b ^ 10)
    (height : b ^ 126 < H) (rad : r ^ 116 ≤ b ^ 1260 * H ^ 18) (sum : H ^ 10 ≤ 4 ^ 15 * K ^ 12) :
    r ^ 17 < K ^ 5 := by
  by_contra! low
  have hH : 0 < H := Nat.zero_lt_of_lt height
  have cmp : H ^ 532 ≤ (4 ^ 15) ^ 145 * (b ^ 1260) ^ 51 := by
    apply (Nat.mul_le_mul_right_iff (pow_pos hH 918)).mp
    calc
      _ = (H ^ 10) ^ 145 := by rw [← pow_add H 532 918, ← pow_mul H 10 145]
      _ ≤ (4 ^ 15 * K ^ 12) ^ 145 := Nat.pow_le_pow_left sum 145
      _ = (4 ^ 15) ^ 145 * (K ^ 5) ^ 348 := by rw [mul_pow, ← pow_mul K 12 145, ← pow_mul K 5 348]
      _ ≤ (4 ^ 15) ^ 145 * (r ^ 17) ^ 348 := by gcongr
      _ = (4 ^ 15) ^ 145 * (r ^ 116) ^ 51 := by rw [← pow_mul r 17 348, ← pow_mul r 116 51]
      _ ≤ (4 ^ 15) ^ 145 * (b ^ 1260 * H ^ 18) ^ 51 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul H 18 51, ← mul_assoc]
  have upper : (4 ^ 15) ^ 145 * (b ^ 1260) ^ 51 ≤ b ^ 65710 := by
    calc
      (4 ^ 15) ^ 145 * (b ^ 1260) ^ 51 ≤ (b ^ 10) ^ 145 * (b ^ 1260) ^ 51 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4 _)
      _ = b ^ (10 * 145 + 1260 * 51) := by rw [← pow_mul b 10 145, ← pow_mul b 1260 51, ← pow_add]
      _ = b ^ 65710 := by congr 1
  have lower : (b ^ 126) ^ 532 = b ^ 67032 := by rw [← pow_mul b 126 532]
  have bad := ((Nat.pow_le_pow_left height.le 532).trans cmp).trans upper
  rw [lower] at bad
  exact (not_le_of_gt (Nat.pow_lt_pow_right hb (by decide : 65710 < 67032))) bad

private theorem quality {r K H : ℕ} (height : 10^126<H)
    (rad : r^116 ≤ 10^1260*H^18) (sum : H^10 ≤ 4^15*K^12) : r^17<K^5 :=
  quality_aux (by decide) (by decide) height rad sum

/-- The coefficient on the right-hand side exceeds the smaller same-sign
coefficient by a factor greater than ten to the seventy-ninth power. -/
theorem aspect_ratio_of_not_avoids_11 {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) : 10^79*a.natAbs < c.natAbs := by
  have P := primorial_79_dvd hno
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at P
  have pres := SubsetSumRadical.squarefree_cusp ha hab hc hn hg hno (squarefree_primorial 79) P
  rw [show primorial 79=3217644767340672907899084554130 by decide] at pres
  have := Int.natAbs_pos.mpr ha.ne'
  omega

/-- The height and the radical of all seven subset sums in a primitive ordered obstruction. -/
theorem cusp_bounds {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    let H := max b.natAbs c.natAbs
    let R := radical ((a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs))
    10^126<H ∧ R^116 ≤ 10^1260*H^18 := by
  have aspect := (aspect_ratio_of_not_avoids_11 ha hab hc hn hg hno).le
  have coef := coefficient_height_of_not_avoids_11 ha hab hc hn hg hno
  have posB := ha.trans_le hab
  have H : (max b.natAbs c.natAbs)^11 ≤ 40^11*a.natAbs^29 := by
    zify
    rw [abs_of_pos posB,abs_of_pos hc,abs_of_pos ha]
    exact coef.trans (by gcongr; exact min_le_left ..)
  have R := SubsetSumRadical.squarefree_cusp ha hab hc hn hg hno squarefree_radical radical_dvd_self
  exact power_bounds
    ((Int.natAbs_pos.mpr hc.ne').trans_le (le_max_right ..))
    (aspect.trans (le_max_right ..)) H (R.trans (Nat.mul_le_mul_left _ (le_max_right ..)))

/-- Every failure of eleven colours yields a coprime abc sum of quality
strictly greater than seventeen fifths. -/
theorem exists_abc_quality_gt_17_div_5 (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (hcol : 11 < minColours a) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧ radical (x*y*(x+y))^17 < (x+y)^5 := by
  by_contra h
  apply (not_lt_of_ge ?_) hcol
  let M := max (a 0).natAbs (max (a 1).natAbs (a 2).natAbs)
  refine minColours_le_11_of_ordered_height (M := M) ?_ a hn ?_
  · intro u v w hu huv hw hN hg _ _ _
    by_contra hno
    obtain ⟨x,y,hx,hy,hcop,hH,hr⟩ := exists_abc_with_radical hu huv hw hN hg hno
    obtain ⟨height,bound⟩ := cusp_bounds hu huv hw hN hg hno
    exact h ⟨x,y,hx,hy,hcop,quality height ((Nat.pow_le_pow_left hr 116).trans bound) hH⟩
  · intro i
    fin_cases i <;> simp [M]

end QuadraticAbc

/-- A uniform explicit abc bound of exponent seventeen fifths suffices for
a uniform eleven-colour bound on all non-Rado triples. -/
theorem minColours_le_11_of_abc_17_div_5
    (habc : ∀ x y : ℕ, 0<x → 0<y → x.Coprime y → (x+y)^5 ≤ radical (x*y*(x+y))^17)
    (a : Fin 3 → ℤ) (hn : ¬RadoCondition a) : minColours a ≤ 11 := by
  by_contra! h
  obtain ⟨x,y,hx,hy,hcop,hr⟩ := QuadraticAbc.exists_abc_quality_gt_17_div_5 a hn h
  exact (not_lt_of_ge (habc x y hx hy hcop)) hr

/-- Eleven colours suffice for every non-Rado triple up to height ten to
the one hundred twenty-sixth power. -/
theorem minColours_le_11_of_height_le_10_pow_126 (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : ∀ i, (a i).natAbs ≤ 10^126) : minColours a ≤ 11 := by
  apply minColours_le_11_of_ordered_height _ a hn h
  intro x y z hx hxy hz hN hg _ Y Z
  by_contra hno
  have height := (QuadraticAbc.cusp_bounds hx hxy hz hN hg hno).1
  exact (not_lt_of_ge (max_le Y Z)) height

end TruthMines.RadoBoundedness

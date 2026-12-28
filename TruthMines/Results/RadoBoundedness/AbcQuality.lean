module

public import TruthMines.Results.RadoBoundedness.QuadraticAbc
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime43
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime47
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime53
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime59
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime61
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime67
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime71
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime73
public import TruthMines.Results.RadoBoundedness.AuxiliaryPrime79

/-!
# An abc consequence of failure of eleven colours

The auxiliary primes through 79 force the coefficient height above ten to
the seventieth power. At this height the three opposite pair products yield
a primitive abc sum of quality strictly greater than seventeen ninths.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
open UniqueFactorizationMonoid

namespace QuadraticAbc
open AuxiliaryDigitCertificate

private theorem prime_dvd {p : ℕ} (hp : p.Prime) (hle : p ≤ 79)
    {a b c : ℤ} (hno : ¬AvoidsThree a b c 11) :
    (p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c) := by
  by_cases hsmall : p ≤ 41
  · exact dvd_subset_sum_product_of_prime_le_41 hp hsmall hno
  by_contra bad
  apply hno
  have classify : ∀ q : Fin 80, 41 < q.val → q.val.Prime →
      q.val=43 ∨ q.val=47 ∨ q.val=53 ∨ q.val=59 ∨ q.val=61 ∨ q.val=67 ∨ q.val=71 ∨ q.val=73 ∨ q.val=79 := by decide
  have primes : p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 :=
    classify ⟨p,by omega⟩ (by exact Nat.lt_of_not_ge hsmall) hp
  rcases primes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_11_of_auxiliary_43 bad
  · exact avoids_11_of_auxiliary_47 bad
  · exact avoids_11_of_auxiliary_53 bad
  · exact avoids_11_of_auxiliary_59 bad
  · exact avoids_11_of_auxiliary_61 bad
  · exact avoids_11_of_auxiliary_67 bad
  · exact avoids_11_of_auxiliary_71 bad
  · exact avoids_11_of_auxiliary_73 bad
  · exact avoids_11_of_auxiliary_79 bad

/-- Every prime up to 79 divides the product of the seven subset sums
of an eleven-colour obstruction. -/
theorem primorial_79_dvd {a b c : ℤ} (hno : ¬AvoidsThree a b c 11) :
    primorial 79 ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs) := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨h,pp⟩ := Finset.mem_filter.mp hp
    have d := prime_dvd pp (Nat.le_of_lt_succ (Finset.mem_range.mp h)) hno
    simpa only [Int.natAbs_mul,Nat.mul_assoc] using Int.natCast_dvd.mp d

private theorem primorial_value : primorial 79 = 3217644767340672907899084554130 := by decide

private theorem quality_17_div_9 {r K H : ℕ} (hH : 10^70<H)
    (hk : H^10 ≤ 4^15*K^12) (hr : (32*r^5)^4 ≤ 15^4*172^20*2^8*H^8) :
    r^17 < K^9 := by
  have hpos : 0<H := by omega
  by_contra! bad
  have bridge : H^150 ≤ 4^225*r^340 := calc
    _ = (H^10)^15 := by ring
    _ ≤ (4^15*K^12)^15 := Nat.pow_le_pow_left hk 15
    _ = 4^225*(K^9)^20 := by ring
    _ ≤ 4^225*(r^17)^20 := by gcongr
    _ = _ := by ring
  have result : 32^68*H^14 ≤ 4^225*(15^4*172^20*2^8)^17 := by
    apply (Nat.mul_le_mul_right_iff (show 0<H^136 by positivity)).mp
    calc
      _ = 32^68*H^150 := by ring
      _ ≤ 32^68*(4^225*r^340) := Nat.mul_le_mul_left _ bridge
      _ = 4^225*((32*r^5)^4)^17 := by ring
      _ ≤ 4^225*(15^4*172^20*2^8*H^8)^17 := by gcongr
      _ = _ := by ring
  exact (by decide : ¬(32:ℕ)^68*(10^70)^14 ≤ 4^225*(15^4*172^20*2^8)^17)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH.le 14)).trans result)

private theorem height_gt {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) : 10^70 < max b.natAbs c.natAbs := by
  have P := primorial_79_dvd hno
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at P
  have L := SubsetSumRadical.squarefree_height ha hab hc hn hg hno (squarefree_primorial 79) P
  rw [primorial_value] at L
  by_contra! low
  exact (by decide : ¬ (32*(3217644767340672907899084554130:ℕ)^5)^4 ≤ 15^4*172^20*2^8*(10^70)^8)
    (L.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 8)))

/-- An eleven-colour obstruction of any signs, gcd or height gives a positive
coprime abc sum of quality strictly greater than seventeen ninths. -/
theorem exists_abc_quality_gt_17_div_9 (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (hcol : 11 < minColours a) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧ radical (x*y*(x+y))^17 < (x+y)^9 := by
  by_contra h
  apply (not_lt_of_ge ?_) hcol
  let M := max (a 0).natAbs (max (a 1).natAbs (a 2).natAbs)
  refine minColours_le_11_of_ordered_height (M := M) ?_ a hn ?_
  · intro u v w hu huv hw hN hg _ _ _
    by_contra hno
    obtain ⟨x,y,hx,hy,hcop,hH,hr⟩ := exists_abc_of_ordered hu huv hw hN hg hno
    exact h ⟨x,y,hx,hy,hcop,quality_17_div_9 (height_gt hu huv hw hN hg hno) hH hr⟩
  · intro i
    fin_cases i <;> simp [M]

end QuadraticAbc

/-- The explicit seventeen-ninths abc inequality for all positive coprime
sums implies the uniform eleven-colour bound. -/
theorem minColours_le_11_of_abc_17_div_9
    (habc : ∀ x y : ℕ, 0<x → 0<y → x.Coprime y → (x+y)^9 ≤ radical (x*y*(x+y))^17)
    (a : Fin 3 → ℤ) (hn : ¬RadoCondition a) : minColours a ≤ 11 := by
  by_contra! h
  obtain ⟨x,y,hx,hy,hcop,hr⟩ := QuadraticAbc.exists_abc_quality_gt_17_div_9 a hn h
  exact (not_lt_of_ge (habc x y hx hy hcop)) hr

/-- Eleven colours suffice up to coefficient height ten to the seventieth power. -/
theorem minColours_le_11_of_height_le_10_pow_70 (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : ∀ i, (a i).natAbs ≤ 10^70) : minColours a ≤ 11 := by
  apply minColours_le_11_of_ordered_height _ a hn h
  intro x y z hx hxy hz hN hg _ Y Z
  by_contra hno
  exact (not_lt_of_ge (max_le Y Z)) (QuadraticAbc.height_gt hx hxy hz hN hg hno)

end TruthMines.RadoBoundedness

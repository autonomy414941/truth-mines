module

public import Mathlib.NumberTheory.Primorial
public import TruthMines.Results.RadoBoundedness.AbcDivisibility
public import TruthMines.Results.RadoBoundedness.SubsetSumDivisibility

/-!
# Radical of all seven subset sums

For a hypothetical primitive obstruction put `Z=|abc|`, let `S` be the
product of the four remaining subset-sum magnitudes, and write `T=|a+b+c|`.
For every squarefree divisor `m` of `ZS`, one has
`32 m⁵ Z²⁰ ∣ 15 S¹⁵ T²`. The Archimedean gap bounds then cancel the
least positive coefficient, giving `m²⁰ ≪ H⁸` in terms of height alone.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
open UniqueFactorizationMonoid
namespace SubsetSumRadical

private theorem prime_val {q : ℕ} (hq : q.Prime) (p : ℕ) :
    q.factorization p = if p=q then 1 else 0 := by
  by_cases h : p=q
  · subst p; simp [hq.factorization]
  · simp [hq.factorization,Finsupp.single_eq_of_ne h,h]

private theorem constants (p : ℕ) :
    (32:ℕ).factorization p=(if p=2 then 5 else 0) ∧
    (15:ℕ).factorization p=(if p=3 ∨ p=5 then 1 else 0) := by
  rw [show (32:ℕ)=2^5 by decide,show (15:ℕ)=3*5 by decide]
  simp (disch := decide) only [Nat.factorization_mul,Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul,prime_val (by decide : Nat.Prime 2),prime_val (by decide : Nat.Prime 3),
    prime_val (by decide : Nat.Prime 5)]
  split_ifs <;> omega

/-- A squarefree divisor of the product of the seven nonempty subset sums
contributes five powers at the cost of two additional powers of the total sum. -/
theorem squarefree_divisor_budget {a b c : ℤ} {m : ℕ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (hm : Squarefree m)
    (hd : m ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)) :
    32*m^5*(a.natAbs*b.natAbs*c.natAbs)^20 ∣
      15*((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^15*(a+b+c).natAbs^2 := by
  have h₁ := Int.natAbs_pos.mpr hn.h₁; have h₂ := Int.natAbs_pos.mpr hn.h₂
  have h₃ := Int.natAbs_pos.mpr hn.h₃; have h₁₂ := Int.natAbs_pos.mpr hn.h₁₂
  have h₁₃ := Int.natAbs_pos.mpr hn.h₁₃; have h₂₃ := Int.natAbs_pos.mpr hn.h₂₃
  have h₁₂₃ := Int.natAbs_pos.mpr hn.h₁₂₃; have hpos := Nat.pos_of_ne_zero hm.ne_zero
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have hs := (Nat.factorization_le_iff_dvd hm.ne_zero (by positivity)).mpr hd p
    simp (disch := positivity) only [Nat.factorization_mul,Finsupp.add_apply] at hs
    have H := SubsetSumDivisibility.radical_exponent_budget hp hn hg hno
      ((Nat.squarefree_iff_factorization_le_one hm.ne_zero).mp hm p) hs
    unfold vp at H
    simp (disch := positivity) only [Nat.factorization_mul,Nat.factorization_pow,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul,(constants p).1,(constants p).2]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- At three and five the terminal digits absorb all losses in a fixed
integer, leaving a divisibility independent of the total signed sum. -/
theorem terminal_divisor_budget {a b c : ℤ} {m : ℕ} (hn : NonRadoThree a b c)
    (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1) (hno : ¬AvoidsThree a b c 11)
    (hm : Squarefree m)
    (hd : m ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)) :
    2*m*(a.natAbs*b.natAbs*c.natAbs)^4 ∣
      (3^11*5^5)*((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs)^3 := by
  have h₁ := Int.natAbs_pos.mpr hn.h₁; have h₂ := Int.natAbs_pos.mpr hn.h₂
  have h₃ := Int.natAbs_pos.mpr hn.h₃; have h₁₂ := Int.natAbs_pos.mpr hn.h₁₂
  have h₁₃ := Int.natAbs_pos.mpr hn.h₁₃; have h₂₃ := Int.natAbs_pos.mpr hn.h₂₃
  have h₁₂₃ := Int.natAbs_pos.mpr hn.h₁₂₃; have hpos := Nat.pos_of_ne_zero hm.ne_zero
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · have hs := (Nat.factorization_le_iff_dvd hm.ne_zero (by positivity)).mpr hd p
    simp (disch := positivity) only [Nat.factorization_mul,Finsupp.add_apply] at hs
    have H := SubsetSumDivisibility.terminal_exponent_budget hp hn hg hno
      ((Nat.squarefree_iff_factorization_le_one hm.ne_zero).mp hm p) hs
    unfold vp at H
    simp (disch := positivity) only [Nat.factorization_mul,Nat.factorization_pow,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul,prime_val (by decide : Nat.Prime 2),prime_val (by decide : Nat.Prime 3),
      prime_val (by decide : Nat.Prime 5)]
    split_ifs at * <;> omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem arch_cancel {Z S T A C H m : ℕ} (hz : 0<Z) (ha : 0<A)
    (hc : C≤H) (ht : T≤2*H) (hd : 32*m^5*Z^20 ≤ 15*S^15*T^2)
    (hw : S^3≤59*Z^4 ∨ (A*S^12 ≤ 172^4*C*Z^16 ∧ T^8 ≤ 2^8*A^5*C^3)) :
    (32*m^5)^4 ≤ 15^4*172^20*2^8*H^8 := by
  rcases hw with h | ⟨h,gap⟩
  · have bound : 32*m^5 ≤ (15*59^5*4)*H^2 := by
      apply (Nat.mul_le_mul_right_iff (pow_pos hz 20)).mp
      calc
        _ ≤ _ := hd
        _ = 15*(S^3)^5*T^2 := by ring
        _ ≤ 15*(59*Z^4)^5*(2*H)^2 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ ((15*59^5*4)*H^2)^4 := Nat.pow_le_pow_left bound 4
      _ = (15*59^5*4)^4*H^8 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · apply (Nat.mul_le_mul_right_iff (show 0<A^5*Z^80 by positivity)).mp
    calc
      _ = A^5*(32*m^5*Z^20)^4 := by ring
      _ ≤ A^5*(15*S^15*T^2)^4 := by gcongr
      _ = 15^4*(A*S^12)^5*T^8 := by ring
      _ ≤ 15^4*(172^4*C*Z^16)^5*(2^8*A^5*C^3) := by gcongr
      _ = (15^4*172^20*2^8*C^8)*(A^5*Z^80) := by ring
      _ ≤ _ := by gcongr

/-- For positive ordered coefficients, every squarefree divisor of the product of the
seven signed subset sums is bounded in terms of the two-fifths power of the height. -/
theorem squarefree_height {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) {m : ℕ} (hm : Squarefree m)
    (hd : m ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs)) :
    (32*m^5)^4 ≤ 15^4*172^20*2^8*(max b.natAbs c.natAbs)^8 := by
  have h₁ := Int.natAbs_pos.mpr hn.h₁; have h₂ := Int.natAbs_pos.mpr hn.h₂
  have h₃ := Int.natAbs_pos.mpr hc.ne'; have h₁₂ := Int.natAbs_pos.mpr hn.h₁₂
  have h₁₃ := Int.natAbs_pos.mpr hn.h₁₃; have h₂₃ := Int.natAbs_pos.mpr hn.h₂₃
  have h₁₂₃ := Int.natAbs_pos.mpr hn.h₁₂₃
  simp only [← sub_eq_add_neg] at h₁₃ h₂₃ h₁₂₃
  have d := squarefree_divisor_budget hn (by simpa using hg) hno hm
    (by simpa only [Int.natAbs_neg,←sub_eq_add_neg] using hd)
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at d
  apply arch_cancel (by positivity) h₁ (le_max_right ..) _ (Nat.le_of_dvd (by positivity) d)
    (compact_or_cusp_products ha hab hc hn hno)
  omega

/-- The radical of the full subset-sum product obeys the same height bound without
any restriction on the coefficient height or the multiplicities of its prime factors. -/
theorem radical_height {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    let R := radical ((a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a-c).natAbs*(b-c).natAbs*(a+b-c).natAbs))
    (32*R^5)^4 ≤ 15^4*172^20*2^8*(max b.natAbs c.natAbs)^8 :=
  squarefree_height ha hab hc hn hg hno squarefree_radical radical_dvd_self

/-- All primes at most forty-one divide the product of the seven subset sums. -/
theorem primorial_dvd {a b c : ℤ} (hno : ¬AvoidsThree a b c 11) :
    primorial 41 ∣ (a.natAbs*b.natAbs*c.natAbs)*
      ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs*(a+b+c).natAbs) := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨h,pp⟩ := Finset.mem_filter.mp hp
    have d := dvd_subset_sum_product_of_prime_le_41 pp (Nat.le_of_lt_succ (Finset.mem_range.mp h)) hno
    have D := Int.natCast_dvd.mp d
    simpa only [Int.natAbs_mul,Nat.mul_assoc] using D

end SubsetSumRadical

/-- Eleven colours suffice for every non-Rado integer triple of height at most
ten to the thirtieth power, including triples with shared coefficient primes. -/
theorem minColours_le_11_of_height_le_10_pow_30 (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : ∀ i, (a i).natAbs ≤ 10^30) : minColours a ≤ 11 := by
  apply minColours_le_11_of_ordered_height _ a hn h
  intro x y z hx hxy hz hN hg _ Y Z
  by_contra hno
  have P := SubsetSumRadical.primorial_dvd hno
  simp only [Int.natAbs_neg,←sub_eq_add_neg] at P
  have L := SubsetSumRadical.squarefree_height hx hxy hz hN hg hno (squarefree_primorial 41) P
  have E : primorial 41 = 304250263527210 := by decide
  rw [E] at L
  exact (by decide : ¬ (32*(304250263527210:ℕ)^5)^4 ≤ 15^4*172^20*2^8*(10^30)^8)
    (L.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le Y Z) 8)))

end TruthMines.RadoBoundedness

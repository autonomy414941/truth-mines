module

public import TruthMines.Results.RadoBoundedness.Colours11
public import TruthMines.Results.RadoBoundedness.SignedUnitSection
public import TruthMines.Results.RadoBoundedness.SingletonTransversalTables
public import TruthMines.Results.RadoBoundedness.TernarySignatureTables

/-!
# Prime cubes and eleven colours

For a prime dividing just one coefficient to exponent at most three, failure
of an eleven-colouring forces that prime power to divide the opposite pair
sum. At exponent three the only new case is a pair sum of valuation two.
A section of the units modulo the prime cube gives a colouring in that case.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

open SingletonTransversals

/-- An eleven-colouring at a singleton prime cube and an opposite pair sum of valuation two. -/
theorem avoidsThree_of_singleton_cube {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (hn : NonRadoThree a b c) (ha : vp p a = 0) (hb : vp p b = 0)
    (hc : vp p c = 3) (hs : vp p (a+b) = 2) : AvoidsThree a b c 11 := by
  by_cases h3 : p = 3
  · subst p
    exact TernarySignatures.avoidsThree_of_three_adic_gap hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
      (by omega) (by omega) (by omega)
  apply avoids_of_cube_sections hp _ hn.h₁ hn.h₂ hn.h₃ hn.h₁₂ ha hb hc hs
  by_cases h2 : p = 2
  · subst p; exact cube_sections_two
  by_cases h5 : p = 5
  · subst p; exact cube_sections_five
  have hgood : p = 7 ∨ p = 11 ∨ 13 ≤ p := by
    by_contra! hj
    have small : ∀ i : Fin 13, i.val.Prime →
        i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 := by decide +kernel
    have h := small ⟨p, by omega⟩ hp
    change p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 at h
    omega
  exact cubeSections_of_signedLift hp hgood

/-- Every singleton prime power of exponent at least four divides the sum of
the other two coefficients. The condition is vacuous when all singleton
prime exponents are at most three. -/
def LargeSingletonsDivideOpposite (a b c : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime →
    (vp p b = 0 → vp p c = 0 → 4 ≤ vp p a → vp p a ≤ vp p (b+c)) ∧
    (vp p a = 0 → vp p c = 0 → 4 ≤ vp p b → vp p b ≤ vp p (a+c)) ∧
    (vp p a = 0 → vp p b = 0 → 4 ≤ vp p c → vp p c ≤ vp p (a+b))

private theorem singleton_covered {p : ℕ} {x y z : ℤ} (hp : p.Prime)
    (hn : NonRadoThree x y z) (hno : ¬ AvoidsThree x y z 11) (hx : vp p x = 0)
    (hy : vp p y = 0) (h : 4 ≤ vp p z → vp p z ≤ vp p (x+y)) : vp p z ≤ vp p (x+y) := by
  by_contra! hlt
  have hs : 5 * vp p z < 8 * vp p (x+y) := by
    by_contra! hle
    exact hno (avoidsThree_of_one_pos_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂
      hx hy (by omega) hle)
  exact hno (avoidsThree_of_singleton_cube hp hn hx hy (by omega) (by omega))

private theorem covered_valuation {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (hn : NonRadoThree a b c) (hg : Nat.gcd (a.natAbs.gcd b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) (hd : LargeSingletonsDivideOpposite a b c) :
    vp p a + vp p b + vp p c ≤ vp p (a+b) + vp p (a+c) + vp p (b+c) := by
  obtain ⟨sa,sb,sc⟩ := hd p hp
  have hnacb := nonRadoThree_swap₂₃ hn
  have hnbca := nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ hn)
  have hacb : ¬ AvoidsThree a c b 11 := fun h => hno (avoidsThree_swap₂₃ h)
  have hbca : ¬ AvoidsThree b c a 11 := fun h => hno (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ h))
  by_cases ha : vp p a = 0
  · by_cases hb : vp p b = 0
    · have := singleton_covered hp hn hno ha hb (sc ha hb)
      omega
    by_cases hc : vp p c = 0
    · have := singleton_covered hp hnacb hacb ha hc (sb ha hc)
      omega
    obtain ⟨h1,h2⟩ := shared_valuation_bounds_of_not_avoids_11 hp hnbca hbca hb hc ha
    omega
  by_cases hb : vp p b = 0
  · by_cases hc : vp p c = 0
    · have := singleton_covered hp hnbca hbca hb hc (sa hb hc)
      omega
    obtain ⟨h1,h2⟩ := shared_valuation_bounds_of_not_avoids_11 hp hnacb hacb ha hc hb
    omega
  have dvd {x : ℤ} (hx : x ≠ 0) (hv : vp p x ≠ 0) : p ∣ x.natAbs := by
    simpa using (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)).mpr
      (show 1 ≤ vp p x by omega)
  have hc : vp p c = 0 := by
    by_contra hh
    exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd (dvd hn.h₁ ha) (dvd hn.h₂ hb)) (dvd hn.h₃ hh))
  obtain ⟨h1,h2⟩ := shared_valuation_bounds_of_not_avoids_11 hp hn hno ha hb hc
  omega

/-- Eleven colours suffice if every singleton prime of exponent at least four
divides the opposite pair sum to at least the same exponent. -/
theorem minColours_le_11_of_large_singletons_divide_opposite
    (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd ((a 0).natAbs.gcd (a 1).natAbs) (a 2).natAbs = 1)
    (hd : LargeSingletonsDivideOpposite (a 0) (a 1) (a 2)) : minColours a ≤ 11 := by
  by_contra h
  have hno : ¬ AvoidsThree (a 0) (a 1) (a 2) 11 :=
    fun h₁ => h (minColours_le_of_avoids (avoidsColoring_of_avoidsThree h₁))
  have hNR := nonRadoThree_of_not_radoCondition hn
  apply h (minColours_le_11_of_product_dvd_pair_sums a hn hg ?_)
  have h0 := Int.natAbs_pos.mpr hNR.h₁
  have h1 := Int.natAbs_pos.mpr hNR.h₂
  have h2 := Int.natAbs_pos.mpr hNR.h₃
  have h01 := Int.natAbs_pos.mpr hNR.h₁₂
  have h02 := Int.natAbs_pos.mpr hNR.h₁₃
  have h12 := Int.natAbs_pos.mpr hNR.h₂₃
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · simpa (disch := positivity) [vp, Nat.factorization_mul] using covered_valuation hp hNR hg hno hd
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The singleton exponents are at most three. Shared prime powers are arbitrary. -/
theorem minColours_le_11_of_fourth_power_free_singletons
    (a : Fin 3 → ℤ) (hn : ¬ RadoCondition a)
    (hg : Nat.gcd ((a 0).natAbs.gcd (a 1).natAbs) (a 2).natAbs = 1)
    (hs : ∀ p : ℕ, p.Prime →
      (vp p (a 1) = 0 → vp p (a 2) = 0 → vp p (a 0) ≤ 3) ∧
      (vp p (a 0) = 0 → vp p (a 2) = 0 → vp p (a 1) ≤ 3) ∧
      (vp p (a 0) = 0 → vp p (a 1) = 0 → vp p (a 2) ≤ 3)) : minColours a ≤ 11 := by
  apply minColours_le_11_of_large_singletons_divide_opposite a hn hg
  intro p hp
  obtain ⟨ha,hb,hc⟩ := hs p hp
  exact ⟨fun x y => by have := ha x y; omega, fun x y => by have := hb x y; omega,
    fun x y => by have := hc x y; omega⟩

end TruthMines.RadoBoundedness

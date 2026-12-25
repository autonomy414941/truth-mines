module

public import Mathlib.FieldTheory.Finite.GaloisField
public import TruthMines.Results.PermutationArrays.Reciprocal
public import TruthMines.Results.PermutationArrays.MultiplierSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Superquadratic permutation arrays at distance q − 2

For every prime power q ≡ 5 (mod 6) with q ≥ 2^(6k + 15), we construct
(k + 2) q² permutations on q symbols with at most two agreements per pair.
-/

@[expose] public section

namespace TruthMines.Results.PermutationArrays.Reciprocal

/-- A square root of −3 would give a nontrivial cube root of unity. -/
private lemma diagonal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ho : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) (hq : Fintype.card F % 3 = 2) :
    quadraticChar F (-3) = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  rintro ⟨z, hz⟩
  let x := (z - 1) / 2
  have he : x ^ 2 + x + 1 = 0 := by
    dsimp [x]
    field_simp [Ring.two_ne_zero ho]
    linear_combination -hz
  have hcube : x ^ 3 = 1 := by linear_combination (x - 1) * he
  have hcard := FiniteField.pow_card x
  have hde : Fintype.card F = 3 * (Fintype.card F / 3) + 2 := by omega
  rw [hde, pow_add, pow_mul, hcube, one_pow, one_mul] at hcard
  rw [pow_succ x 2, hcard, ← sq, hcard] at hcube
  rw [hcube] at he
  apply h3
  linear_combination he

/-- Each increment of k adds q² rows and multiplies the field-size threshold by 64. -/
theorem logarithmic_bound {q : ℕ} (hp : IsPrimePow q) (hmod : q % 6 = 5)
    (k : ℕ) (hlarge : 2 ^ (6 * k + 15) ≤ q) :
    HasTwoAgreementArray q ((k + 2) * q ^ 2) := by
  classical
  obtain ⟨p, n, hp, hn, hpn⟩ := (isPrimePow_nat_iff q).mp hp
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hf : Fintype.card (GaloisField p n) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne', hpn]
  have hpd : p ∣ q := by rw [← hpn]; exact dvd_pow_self p hn.ne'
  have hp2 : p ≠ 2 := by intro e; rw [e] at hpd; omega
  have hp3 : p ≠ 3 := by intro e; rw [e] at hpd; omega
  have ho : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq _ p]; exact hp2
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    have hh : ¬ p ∣ 3 := by
      rw [Nat.dvd_prime (by decide : Nat.Prime 3)]
      have := hp.two_le
      omega
    simpa using mt (CharP.cast_eq_zero_iff (GaloisField p n) p 3).mp hh
  obtain ⟨s, hc, hs⟩ := multipliers ho h3 (diagonal ho h3 (by omega)) k (by rw [hf]; exact hlarge)
  rw [← hc]
  exact of_multipliers s hf (by omega) hs

/-- A version with the number of blocks chosen directly from q. -/
theorem floor_bound {q : ℕ} (hp : IsPrimePow q) (hmod : q % 6 = 5)
    (hlarge : 2 ^ 15 ≤ q) :
    HasTwoAgreementArray q (((Nat.log 2 q - 15) / 6 + 2) * q ^ 2) := by
  apply logarithmic_bound hp hmod
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hlarge
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.pow_log_le_self _ (by omega))

/-- The two tests agree in characteristic five, giving a leading coefficient
of 1/2 in front of log₂ q instead of 1/6. -/
theorem power_of_5_bound {q : ℕ} (n : ℕ) (hq : q = 5 ^ (2 * n + 1))
    (k : ℕ) (hlarge : (4 * 2 ^ k + 2) ^ 2 ≤ q) :
    HasTwoAgreementArray q ((k + 2) * q ^ 2) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fintype (GaloisField 5 (2 * n + 1)) := Fintype.ofFinite _
  have hf : Fintype.card (GaloisField 5 (2 * n + 1)) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 _ (by omega), hq]
  have ho : ringChar (GaloisField 5 (2 * n + 1)) ≠ 2 := by rw [ringChar.eq _ 5]; decide
  have h3 : (3 : GaloisField 5 (2 * n + 1)) ≠ 0 := by
    simpa using mt (CharP.cast_eq_zero_iff (GaloisField 5 (2 * n + 1)) 5 3).mp
      (by decide : ¬ 5 ∣ 3)
  have h5 : (5 : GaloisField 5 (2 * n + 1)) = 0 := by
    simpa using CharP.cast_eq_zero (GaloisField 5 (2 * n + 1)) 5
  have hm : q % 3 = 2 := by
    rw [hq, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show 5 ^ 2 % 3 = 1 by decide, one_pow]
    decide
  obtain ⟨s, hc, hs⟩ := char5_multipliers ho h5 (diagonal ho h3 (by omega)) k
    (by rw [hf]; exact hlarge)
  rw [← hc]
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  exact of_multipliers s hf (by nlinarith) hs

/-- A finite certificate only needs Euler’s criterion on the ordered pairs of multipliers. -/
private theorem prime_array {p m : ℕ} (hp : Nat.Prime p) (h : 2 < p)
    (s : Finset (ZMod p)) (hc : s.card * p ^ 2 = m)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a * (a - 4 * b) ≠ 0 ∧ (a * (a - 4 * b)) ^ (p / 2) ≠ 1) :
    HasTwoAgreementArray p m := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq _ p]; omega
  rw [← hc]
  apply of_multipliers s (ZMod.card p) h
  intro a ha b hb
  obtain ⟨hn, he⟩ := hs a ha b hb
  rw [FiniteField.isSquare_iff ho hn, ZMod.card]
  exact he

set_option maxRecDepth 4096 in
/-- Four explicit sets below the uniform threshold. -/
theorem prime_examples :
    HasTwoAgreementArray 53 11236 ∧ HasTwoAgreementArray 89 39605 ∧
    HasTwoAgreementArray 167 167334 ∧ HasTwoAgreementArray 491 1687567 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact prime_array (by decide) (by decide) {1, 21, 32, 52} (by decide) (by decide +kernel)
  · exact prime_array (by decide) (by decide) {1, 11, 48, 54, 79} (by decide) (by decide +kernel)
  · exact prime_array (by decide) (by decide) {1, 49, 63, 104, 118, 166}
      (by decide) (by decide +kernel)
  · exact prime_array (by decide) (by decide) {1, 89, 204, 257, 331, 367, 444}
      (by decide) (by decide +kernel)

end TruthMines.Results.PermutationArrays.Reciprocal

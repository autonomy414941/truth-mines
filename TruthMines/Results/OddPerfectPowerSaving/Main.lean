module

public import TruthMines.Results.OddPerfectPowerSaving.SmallLength
public import TruthMines.Results.OddPerfectPowerSaving.LargeLengthAbc

/-!
# A Polynomial Power-Saving Bound for Prime Divisors of Odd Perfect Numbers

Let `N` be an odd perfect number (`Odd N` and `σ(N) = 2 N`). Acquaah and Konyagin (2012) proved
that the largest prime factor `P₁(N)` satisfies `P₁(N)³ < 3 N` (exponent `1/3`), and Brown (2016)
proved `q³ < N` for a multiplicity-one Euler prime `q`. While subsequent works established
power-saving bounds below `N^{1/(2j)}` for `P_j(N)` with `j ≥ 2` (Taylor 2026) and `p⁵ < 64 N`
when `p² ∥ N` (Xin 2026), and `TruthMines.Results.OddPerfectCubicGap` established the stretched-exponential
saving `q³ ≪ N exp(-c (log N)^{1/31})`, no fixed polynomial power saving below `N^{1/3}` was known
for the largest prime factor `P₁(N)`.

By combining the contracting Sylvester–recurrence determinant bound for short geometric-sum lengths
`D ∈ {3, 5}` (`SmallLength.lean`) with the unconditional `abc` bound on the reduced accounting
triple `r^{D - v - w} + A / g₀ = 2 (r - 1) U / (W r^w)` for long lengths `D ≥ 7`
(`LargeLengthAbc.lean`), we establish an unconditional polynomial power saving of `1 / 489` below
`1 / 3` (`54 / 163 = 1 / 3 - 1 / 489`): there exists an absolute positive constant `C` such that
every prime divisor `q` of every odd perfect number `N`—and in particular its largest prime factor
`P₁(N)`—satisfies

`q ^ 163 ≤ C * N ^ 54`.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectPowerSaving

open Finset TruthMines.Results.OddPerfectCubicGap TruthMines.Results.OddPerfectPrimeMultiplicity

/-- Unconditional polynomial power-saving upper bound below `N^{1/3}` for every prime divisor `q`
of an odd perfect number `N` (`54 / 163 = 1 / 3 - 1 / 489`). Stated directly in pure Mathlib
primitives (`Odd N`, `ArithmeticFunction.sigma 1 N = 2 * N`, `q.Prime`, `q ∣ N`). -/
theorem prime_divisor_power_saving_proof :
    ∃ C : ℕ, 0 < C ∧ ∀ N q : ℕ,
      Odd N → ArithmeticFunction.sigma 1 N = 2 * N → q.Prime → q ∣ N →
        q ^ 163 ≤ C * N ^ 54 := by
  obtain ⟨C_abc, hC_abc_pos, hC_abc⟩ := exists_large_length_bound
  let C_split : ℕ := max (2 ^ 174) C_abc
  let C : ℕ := max (2 ^ 41) (8 ^ 54 * C_split)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro N q hodd hsigma hq hd
  have hN : IsOddPerfect N := ⟨hodd, hsigma⟩
  have hN_pos : 1 ≤ N := (by decide : 1 ≤ 3).trans (oddPerfect_three_le hN)
  have hq_mem : q ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hd, oddPerfect_ne_zero hN⟩
  have hq_exp_pos : 1 ≤ N.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  by_cases hf2 : 2 ≤ N.factorization q
  · have h4 : q ^ 4 ≤ 2 * N := higher_power hN hq_mem hf2
    calc
      q ^ 163 ≤ q ^ 164 := Nat.pow_le_pow_right hq.pos (by decide)
      _ = (q ^ 4) ^ 41 := by ring
      _ ≤ (2 * N) ^ 41 := Nat.pow_le_pow_left h4 41
      _ = 2 ^ 41 * N ^ 41 := mul_pow 2 N 41
      _ ≤ C * N ^ 54 :=
          Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hN_pos (by decide))
  · have hf1 : N.factorization q = 1 := by omega
    obtain ⟨X⟩ := exists_split hN hq_mem hf1
    have hq_split : q ≤ C_split * (X.S * X.W) ^ 54 := by
      have hm_even : Even X.m := (X.other_even X.rmem X.rne).1
      rcases hm_even with ⟨t, ht⟩
      by_cases hm4 : X.m ≤ 4
      · exact (small_length_bound X hm4).trans
          (Nat.mul_le_mul_right _ (le_max_left (2 ^ 174) C_abc))
      · have hm6 : 6 ≤ X.m := by omega
        exact (hC_abc N q X hm6).trans
          (Nat.mul_le_mul_right _ (le_max_right (2 ^ 174) C_abc))
    calc
      q ^ 163 = q * (q ^ 3) ^ 54 := by ring
      _ ≤ (C_split * (X.S * X.W) ^ 54) * (q ^ 3) ^ 54 :=
          Nat.mul_le_mul_right _ hq_split
      _ = C_split * (X.S * X.W * q ^ 3) ^ 54 := by
          rw [mul_assoc, ← mul_pow]
      _ ≤ C_split * (8 * N) ^ 54 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left X.cubic_cost 54)
      _ = (8 ^ 54 * C_split) * N ^ 54 := by
          rw [mul_pow]
          ring
      _ ≤ C * N ^ 54 :=
          Nat.mul_le_mul (le_max_right _ _) le_rfl

/-- Unconditional polynomial power-saving upper bound `P₁(N)^163 ≤ C * N^54` for the largest prime
factor `P₁(N) = N.primeFactors.sup id` of every odd perfect number `N`, breaking the `1 / 3`
Acquaah–Konyagin exponent barrier (`P₁(N)³ < 3 N`) by `1 / 489`. -/
theorem largest_prime_factor_power_saving_proof :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ,
      Odd N → ArithmeticFunction.sigma 1 N = 2 * N →
        (N.primeFactors.sup id) ^ 163 ≤ C * N ^ 54 := by
  obtain ⟨C, hC_pos, hbound⟩ := prime_divisor_power_saving_proof
  refine ⟨C, hC_pos, ?_⟩
  intro N hodd hsigma
  have hN3 : 3 ≤ N := oddPerfect_three_le ⟨hodd, hsigma⟩
  have hne : N.primeFactors.Nonempty := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  have hmem : N.primeFactors.max' hne ∈ N.primeFactors := max'_mem N.primeFactors hne
  have hsup_eq : N.primeFactors.sup id = N.primeFactors.max' hne :=
    le_antisymm (Finset.sup_le fun p hp => le_max' N.primeFactors p hp)
      (Finset.le_sup (f := id) hmem)
  rw [hsup_eq]
  exact hbound N _ hodd hsigma
    (Nat.prime_of_mem_primeFactors hmem) (Nat.dvd_of_mem_primeFactors hmem)

end TruthMines.Results.OddPerfectPowerSaving

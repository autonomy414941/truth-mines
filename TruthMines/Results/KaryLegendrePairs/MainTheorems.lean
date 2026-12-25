module

public import Mathlib.Tactic.IntervalCases
public import TruthMines.Results.KaryLegendrePairs.ButsonConstruction
public import TruthMines.Results.KaryLegendrePairs.Norm2Obstruction

/-!
# Main Structure Theorems for Composite `k`-ary Legendre Pairs

This module combines the bordered circulant Butson Hadamard construction (`ButsonConstruction`),
the cyclotomic balance and Kronecker theorems (`CyclotomicBalance`), and the elementary Frobenius
norm-two obstruction and prime-power reductions (`Norm2Obstruction`) to answer the composite-`k`
question raised on page 8 of Kotsireas, Liu, and Winterhof, *"$k$-ary Legendre pairs"*
(`arXiv:2611.31067v1`, November 2026) for two main infinite families of alphabets:

- **All prime powers (`k = p ^ e` and `k = 2 ^ a`)**:
  - `odd_prime_pow_theorem5_and_butsonHadamard` generalizes Theorem 1, Theorem 4 (sum
    determination), and Corollary 6 from odd primes `p` to every odd prime power `p ^ e`
    (`e ≥ 1`), proving `p ∣ ℓ + 1`, automatic satisfaction of Theorem 5 (Part I) after `k`-ary
    scaling, and existence of `H(2 p^e, 2ℓ + 2)`.
  - `butsonHadamard_of_pow_2` generalizes the binary and quaternary balance theorems to all
    `2 ^ a`-ary Legendre pairs (`a ≥ 1`), yielding `H(2^a, 2ℓ + 2)` and forcing `a ≥ 2` when `ℓ`
    is even.
- **All `k = 2 ^ a * m` with `m` odd and `-1 ∈ ⟨2⟩ (mod m)`**:
  `negOneIn2Subgroup_odd_theorem5_and_butsonHadamard` and
  `negOneIn2Subgroup_even_theorem5_and_butsonHadamard` prove that Theorem 5 holds
  automatically after `k`-ary scaling (and swapping components when `4 ∣ k`), yielding
  `H(2k, 2ℓ + 2)` for odd `k` and `H(k, 2ℓ + 2)` for even `k`.
- **Complete coverage for `2 ≤ k < 14` and algebraic barrier witnesses**:
  `butsonHadamard_of_lt_14` covers every `k ∈ {2, ..., 13}`, including all composite values
  `4, 6, 8, 9, 10, 12`, while `norm_2_barrier_witnesses` exhibits norm-`2` elements in
  `ℤ[ζ_14]` and `ℤ[ζ_15]` (where the odd / twice-odd Frobenius obstruction fails) and nonstandard
  norm-`2` elements in `ℤ[ζ_28]` and `ℤ[ζ_60]` (where `4 ∣ k` and `I ∈ ℚ(ζ_k)` yet elements of
  squared modulus `2` lie outside `(1 + I) * ⟨w⟩` for every root of unity `w`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.KaryLegendrePairs

open scoped Matrix

/-- Generalization of Theorem 1, Theorem 4 (sequence sums), and Corollary 6 of
`arXiv:2611.31067v1` to every odd prime power `k = p ^ e` (`e ≥ 1`):
every `(p ^ e)`-ary Legendre pair of length `ℓ ≥ 2` satisfies `p ∣ ℓ + 1`, admits a
`(p ^ e)`-ary scaling satisfying Theorem 5 (Part I), and yields a Butson Hadamard matrix
`H(2 p^e, 2ℓ + 2)`. -/
theorem odd_prime_pow_theorem5_and_butsonHadamard_aux {p e ℓ : ℕ} [NeZero ℓ]
    (hp : Nat.Prime p) (hpOdd : Odd p) (he : 1 ≤ e) {A B : ZMod ℓ → ℂ}
    (hLP : IsKaryLegendrePair (p ^ e) A B) (hℓ : 2 ≤ ℓ) :
    p ∣ (ℓ + 1) ∧
    (∃ u v : ℂ, u ^ (p ^ e) = 1 ∧ v ^ (p ^ e) = 1 ∧
      borderOddZ (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * p ^ e) = 1 ∧
      borderOddW (primRoot (2 * p ^ e))
        (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * p ^ e) = 1) ∧
    (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 * p ^ e) (2 * ℓ + 2) H) := by
  have hkPos : 0 < p ^ e := pow_pos hp.pos e
  have hkOdd : Odd (p ^ e) := hpOdd.pow
  have hlen : p ∣ (ℓ + 1) := odd_prime_pow_length_congr hp hpOdd he hLP hℓ
  obtain ⟨⟨u₀, hu₀, hAeq⟩, ⟨v₀, hv₀, hBeq⟩⟩ := odd_prime_pow_seqSum_neg_root hp hpOdd he hLP hℓ
  have hα2k : seqSum A ^ (2 * p ^ e) = 1 := by
    rw [hAeq, (even_two_mul (p ^ e)).neg_pow, mul_comm, pow_mul, hu₀, one_pow]
  have hβ2k : seqSum B ^ (2 * p ^ e) = 1 := by
    rw [hBeq, (even_two_mul (p ^ e)).neg_pow, mul_comm, pow_mul, hv₀, one_pow]
  obtain ⟨u, v, hu, hv, hz, hw⟩ := exists_scale_borderOdd_of_roots hkPos hkOdd hα2k hβ2k
  have hLP' := hLP.scale hkPos hu hv
  have hBH := exists_butsonHadamard_odd_of_border hkPos hLP' hz hw
  exact ⟨hlen, ⟨u, v, hu, hv, hz, hw⟩, hBH⟩

/-- Every `(2 ^ a)`-ary Legendre pair (`a ≥ 1`) of length `ℓ` yields a Butson Hadamard matrix
`H(2^a, 2ℓ + 2)` via Theorem 5 (Part II), and even length forces `a ≥ 2`. -/
theorem butsonHadamard_of_pow_2_aux {a ℓ : ℕ} [NeZero ℓ] (ha : 1 ≤ a) {A B : ZMod ℓ → ℂ}
    (hLP : IsKaryLegendrePair (2 ^ a) A B) :
    (Even ℓ → 2 ≤ a) ∧
    (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 ^ a) (2 * ℓ + 2) H) := by
  have hkPos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hkEven : Even (2 ^ a) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    rw [← two_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel ha]
  obtain ⟨hoddCase, hevenCase⟩ := seqSum_cases_of_pow_2 ha hLP
  refine ⟨fun h => (hevenCase h).1, ?_⟩
  rcases Nat.even_or_odd ℓ with hℓEven | hℓOdd
  · obtain ⟨ha2, hAB | hBA⟩ := hevenCase hℓEven
    · obtain ⟨hA0, w, hw, hBw⟩ := hAB
      have h4 : 4 ∣ 2 ^ a := by
        refine ⟨2 ^ (a - 2), ?_⟩
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le ha2]
      obtain ⟨u, v, hu, hv, hx, hy⟩ :=
        exists_scale_borderEven_of_zero_one_add_I hkPos h4 hA0 hw hBw
      exact exists_butsonHadamard_even_of_border hkPos hkEven (hLP.scale hkPos hu hv) hx hy
    · obtain ⟨hB0, w, hw, hAw⟩ := hBA
      have h4 : 4 ∣ 2 ^ a := by
        refine ⟨2 ^ (a - 2), ?_⟩
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le ha2]
      obtain ⟨u, v, hu, hv, hx, hy⟩ :=
        exists_scale_borderEven_of_zero_one_add_I hkPos h4 hB0 hw hAw
      exact exists_butsonHadamard_even_of_border hkPos hkEven (hLP.swap.scale hkPos hu hv) hx hy
  · obtain ⟨hα, hβ⟩ := hoddCase hℓOdd
    obtain ⟨u, v, hu, hv, hx, hy⟩ := exists_scale_borderEven_of_roots hkPos hkEven hα hβ
    exact exists_butsonHadamard_even_of_border hkPos hkEven (hLP.scale hkPos hu hv) hx hy

/-- For any odd `k > 0` with `-1 ∈ ⟨2⟩ (mod k)`, every `k`-ary Legendre pair automatically
satisfies `|α|² = |β|² = 1`, admits a `k`-ary scaling satisfying Theorem 5 (Part I), and yields a
Butson Hadamard matrix `H(2k, 2ℓ + 2)`. -/
theorem negOneIn2Subgroup_odd_theorem5_and_butsonHadamard_aux {k ℓ : ℕ} [NeZero ℓ]
    (hkPos : 0 < k) (hkOdd : Odd k) (hneg : NegOneIn2Subgroup k) {A B : ZMod ℓ → ℂ}
    (hLP : IsKaryLegendrePair k A B) :
    (seqSum A * star (seqSum A) = 1 ∧ seqSum B * star (seqSum B) = 1) ∧
    (∃ u v : ℂ, u ^ k = 1 ∧ v ^ k = 1 ∧
      borderOddZ (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * k) = 1 ∧
      borderOddW (primRoot (2 * k))
        (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * k) = 1) ∧
    (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 * k) (2 * ℓ + 2) H) := by
  have h11 : seqSum A * star (seqSum A) = 1 ∧ seqSum B * star (seqSum B) = 1 := by
    rcases normSq_seqSum_cases hkPos hLP with ⟨_, hB2⟩ | h | ⟨hA2, _⟩
    · exact absurd hB2
        (no_norm_2_of_odd_negOneIn2Subgroup hkPos hkOdd hneg (seqSum_mem_cycloRing hkPos hLP.2.1))
    · exact h
    · exact absurd hA2
        (no_norm_2_of_odd_negOneIn2Subgroup hkPos hkOdd hneg (seqSum_mem_cycloRing hkPos hLP.1))
  have hα2k : seqSum A ^ (2 * k) = 1 :=
    (kronecker_cycloRing hkPos (seqSum_mem_cycloRing hkPos hLP.1) h11.1).2 hkOdd
  have hβ2k : seqSum B ^ (2 * k) = 1 :=
    (kronecker_cycloRing hkPos (seqSum_mem_cycloRing hkPos hLP.2.1) h11.2).2 hkOdd
  obtain ⟨u, v, hu, hv, hz, hw⟩ := exists_scale_borderOdd_of_roots hkPos hkOdd hα2k hβ2k
  have hBH := exists_butsonHadamard_odd_of_border hkPos (hLP.scale hkPos hu hv) hz hw
  exact ⟨h11, ⟨u, v, hu, hv, hz, hw⟩, hBH⟩

/-- For any even `k = 2 ^ a * m` (`a ≥ 1`, `m > 0` odd) with `-1 ∈ ⟨2⟩ (mod m)`, every `k`-ary
Legendre pair admits a `k`-ary scaling (after swapping `(A, B)` if `seqSum B = 0`) satisfying
Theorem 5 (Part II), and therefore yields a Butson Hadamard matrix `H(k, 2ℓ + 2)`. -/
theorem negOneIn2Subgroup_even_theorem5_and_butsonHadamard_aux {a m ℓ : ℕ} [NeZero ℓ]
    (ha : 1 ≤ a) (hm : 0 < m) (hmOdd : Odd m) (hneg : NegOneIn2Subgroup m)
    {A B : ZMod ℓ → ℂ} (hLP : IsKaryLegendrePair (2 ^ a * m) A B) :
    ((∃ u v : ℂ, u ^ (2 ^ a * m) = 1 ∧ v ^ (2 ^ a * m) = 1 ∧
        borderEvenX (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 ^ a * m) = 1 ∧
        borderEvenY (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 ^ a * m) = 1) ∨
     (∃ u v : ℂ, u ^ (2 ^ a * m) = 1 ∧ v ^ (2 ^ a * m) = 1 ∧
        borderEvenX (seqSum (fun j => u * B j)) (seqSum (fun j => v * A j)) ^ (2 ^ a * m) = 1 ∧
        borderEvenY (seqSum (fun j => u * B j)) (seqSum (fun j => v * A j)) ^ (2 ^ a * m) = 1)) ∧
    (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 ^ a * m) (2 * ℓ + 2) H) := by
  let k := 2 ^ a * m
  have hkPos : 0 < k := Nat.mul_pos (pow_pos (by norm_num) a) hm
  have hkEven : Even k := by
    refine ⟨2 ^ (a - 1) * m, ?_⟩
    dsimp [k]
    rw [← two_mul, ← mul_assoc, mul_comm 2 (2 ^ (a - 1)), ← pow_succ, Nat.sub_add_cancel ha]
  rcases normSq_seqSum_cases hkPos hLP with ⟨hA0, hB2⟩ | ⟨hA1, hB1⟩ | ⟨hA2, hB0⟩
  · have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      have hB_mem : seqSum B ∈ cycloRing (2 * m) := by
        simpa [k, ha1] using seqSum_mem_cycloRing hkPos hLP.2.1
      exact no_norm_2_of_2_mul_odd_negOneIn2Subgroup hm hmOdd hneg hB_mem hB2
    have h4 : 4 ∣ k := by
      refine ⟨2 ^ (a - 2) * m, ?_⟩
      dsimp [k]
      rw [← mul_assoc, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le ha2]
    obtain ⟨w, hw, hBw⟩ :=
      norm_2_eq_one_add_I_mul_root_of_dvd_4 ha2 hm hmOdd hneg
        (seqSum_mem_cycloRing hkPos hLP.2.1) hB2
    obtain ⟨u, v, hu, hv, hx, hy⟩ :=
      exists_scale_borderEven_of_zero_one_add_I hkPos h4 hA0 hw hBw
    exact ⟨Or.inl ⟨u, v, hu, hv, hx, hy⟩,
      exists_butsonHadamard_even_of_border hkPos hkEven (hLP.scale hkPos hu hv) hx hy⟩
  · have hαk : seqSum A ^ k = 1 :=
      (kronecker_cycloRing hkPos (seqSum_mem_cycloRing hkPos hLP.1) hA1).1 hkEven
    have hβk : seqSum B ^ k = 1 :=
      (kronecker_cycloRing hkPos (seqSum_mem_cycloRing hkPos hLP.2.1) hB1).1 hkEven
    obtain ⟨u, v, hu, hv, hx, hy⟩ := exists_scale_borderEven_of_roots hkPos hkEven hαk hβk
    exact ⟨Or.inl ⟨u, v, hu, hv, hx, hy⟩,
      exists_butsonHadamard_even_of_border hkPos hkEven (hLP.scale hkPos hu hv) hx hy⟩
  · have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      have hA_mem : seqSum A ∈ cycloRing (2 * m) := by
        simpa [k, ha1] using seqSum_mem_cycloRing hkPos hLP.1
      exact no_norm_2_of_2_mul_odd_negOneIn2Subgroup hm hmOdd hneg hA_mem hA2
    have h4 : 4 ∣ k := by
      refine ⟨2 ^ (a - 2) * m, ?_⟩
      dsimp [k]
      rw [← mul_assoc, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le ha2]
    obtain ⟨w, hw, hAw⟩ :=
      norm_2_eq_one_add_I_mul_root_of_dvd_4 ha2 hm hmOdd hneg
        (seqSum_mem_cycloRing hkPos hLP.1) hA2
    obtain ⟨u, v, hu, hv, hx, hy⟩ :=
      exists_scale_borderEven_of_zero_one_add_I hkPos h4 hB0 hw hAw
    exact ⟨Or.inr ⟨u, v, hu, hv, hx, hy⟩,
      exists_butsonHadamard_even_of_border hkPos hkEven (hLP.swap.scale hkPos hu hv) hx hy⟩

/-- Concrete threshold theorem: for every `2 ≤ k < 14` (including all composite alphabets
`k ∈ {4, 6, 8, 9, 10, 12}`), every `k`-ary Legendre pair of length `ℓ ≥ 2` yields a Butson
Hadamard matrix via Theorem 5 (`H(2k, 2ℓ + 2)` when `k` is odd, `H(k, 2ℓ + 2)` when `k` is even). -/
theorem butsonHadamard_of_lt_14_aux {k ℓ : ℕ} [NeZero ℓ] (hk2 : 2 ≤ k) (hk14 : k < 14)
    (hℓ : 2 ≤ ℓ) {A B : ZMod ℓ → ℂ} (hLP : IsKaryLegendrePair k A B) :
    (Odd k → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 * k) (2 * ℓ + 2) H) ∧
    (Even k → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard k (2 * ℓ + 2) H) := by
  have hodd_imp : ∀ {m : ℕ}, Odd m → (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 * m) (2 * ℓ + 2) H) →
      (Odd m → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard (2 * m) (2 * ℓ + 2) H) ∧
      (Even m → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard m (2 * ℓ + 2) H) := by
    intro m hmOdd hH
    exact ⟨fun _ => hH, fun hmEven => absurd hmEven (Nat.not_even_iff_odd.mpr hmOdd)⟩
  have heven_imp : ∀ {m : ℕ}, Even m → (∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard m (2 * ℓ + 2) H) →
      (Odd m → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard (2 * m) (2 * ℓ + 2) H) ∧
      (Even m → ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
        IsButsonHadamard m (2 * ℓ + 2) H) := by
    intro m hmEven hH
    exact ⟨fun hmOdd => absurd hmEven (Nat.not_even_iff_odd.mpr hmOdd), fun _ => hH⟩
  interval_cases k
  · -- k = 2 = 2^1 * 1
    exact heven_imp (by decide) (butsonHadamard_of_pow_2_aux (a := 1) (by decide) (by simpa using hLP)).2
  · -- k = 3: -1 ∈ ⟨2⟩ mod 3 (2^1 = -1)
    exact hodd_imp (by decide)
      (negOneIn2Subgroup_odd_theorem5_and_butsonHadamard_aux (by decide) (by decide)
        ⟨1, by decide⟩ hLP).2.2
  · -- k = 4 = 2^2
    exact heven_imp (by decide) (butsonHadamard_of_pow_2_aux (a := 2) (by decide) (by simpa using hLP)).2
  · -- k = 5: 2^2 = -1 mod 5
    exact hodd_imp (by decide)
      (negOneIn2Subgroup_odd_theorem5_and_butsonHadamard_aux (by decide) (by decide)
        ⟨2, by decide⟩ hLP).2.2
  · -- k = 6 = 2^1 * 3
    exact heven_imp (by decide)
      (negOneIn2Subgroup_even_theorem5_and_butsonHadamard_aux (a := 1) (m := 3)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ (by simpa using hLP)).2
  · -- k = 7 = 7^1 (odd prime power)
    exact hodd_imp (by decide)
      (odd_prime_pow_theorem5_and_butsonHadamard_aux (p := 7) (e := 1)
        (by decide) (by decide) (by decide) (by simpa using hLP) hℓ).2.2
  · -- k = 8 = 2^3
    exact heven_imp (by decide) (butsonHadamard_of_pow_2_aux (a := 3) (by decide) (by simpa using hLP)).2
  · -- k = 9 = 3^2 (also 2^3 = -1 mod 9)
    exact hodd_imp (by decide)
      (negOneIn2Subgroup_odd_theorem5_and_butsonHadamard_aux (by decide) (by decide)
        ⟨3, by decide⟩ hLP).2.2
  · -- k = 10 = 2^1 * 5
    exact heven_imp (by decide)
      (negOneIn2Subgroup_even_theorem5_and_butsonHadamard_aux (a := 1) (m := 5)
        (by decide) (by decide) (by decide) ⟨2, by decide⟩ (by simpa using hLP)).2
  · -- k = 11: 2^5 = -1 mod 11
    exact hodd_imp (by decide)
      (negOneIn2Subgroup_odd_theorem5_and_butsonHadamard_aux (by decide) (by decide)
        ⟨5, by decide⟩ hLP).2.2
  · -- k = 12 = 2^2 * 3
    exact heven_imp (by decide)
      (negOneIn2Subgroup_even_theorem5_and_butsonHadamard_aux (a := 2) (m := 3)
        (by decide) (by decide) (by decide) ⟨1, by decide⟩ (by simpa using hLP)).2
  · -- k = 13: 2^6 = -1 mod 13
    exact hodd_imp (by decide)
      (negOneIn2Subgroup_odd_theorem5_and_butsonHadamard_aux (by decide) (by decide)
        ⟨6, by decide⟩ hLP).2.2

/-- Concrete algebraic boundary witnesses for the Frobenius mod-`2` obstruction and the
`(1 - ζ_{2^a})`-descent classification:
- `ℤ[ζ_14]` and `ℤ[ζ_15]` contain elements of squared modulus `2`, so the odd / twice-odd
  Frobenius nonexistence theorem does not apply at `k = 14` or `k = 15` (note `ℤ[ζ_14] = ℤ[ζ_7]`
  already contains `β_7`, while `k = 7` is settled by the odd prime-power reduction).
- `ℤ[ζ_28]` and `ℤ[ζ_60]` satisfy `4 ∣ k` (so `I ∈ ℚ(ζ_k)`), yet contain elements of squared
  modulus `2` not of the form `(1 + I) * w` for any root of unity `w` of any positive order. -/
theorem norm_2_barrier_witnesses_aux :
    (∃ β ∈ cycloRing 14, β * star β = 2) ∧
    (∃ β ∈ cycloRing 15, β * star β = 2) ∧
    (∃ β ∈ cycloRing 28, β * star β = 2 ∧
      ∀ (n : ℕ) (w : ℂ), 0 < n → w ^ n = 1 → β ≠ (1 + Complex.I) * w) ∧
    (∃ β ∈ cycloRing 60, β * star β = 2 ∧
      ∀ (n : ℕ) (w : ℂ), 0 < n → w ^ n = 1 → β ≠ (1 + Complex.I) * w) := by
  obtain ⟨β14, h14m, h14n, _⟩ :=
    exists_nonstandard_norm_2_of_7_dvd (k := 14) (by decide) (by decide)
  obtain ⟨β15, h15m, h15n, _⟩ :=
    exists_nonstandard_norm_2_of_15_dvd (k := 15) (by decide) (by decide)
  exact ⟨⟨β14, h14m, h14n⟩, ⟨β15, h15m, h15n⟩,
    exists_nonstandard_norm_2_of_7_dvd (k := 28) (by decide) (by decide),
    exists_nonstandard_norm_2_of_15_dvd (k := 60) (by decide) (by decide)⟩


theorem oddPrimePowLegendreButson_proved_aux : OddPrimePowLegendreButson := by
  intro p e ℓ _ hp hpOdd he hℓ A B hLP
  have h := odd_prime_pow_theorem5_and_butsonHadamard_aux hp hpOdd he hLP hℓ
  exact ⟨h.1, h.2.2⟩

theorem negOneIn2SubgroupLegendreButson_proved_aux : NegOneIn2SubgroupLegendreButson := by
  intro a m ℓ _ hm hmOdd hneg A B hLP
  constructor
  · intro ha0
    subst ha0
    have hLP' : IsKaryLegendrePair m A B := by simpa using hLP
    have hH := (negOneIn2Subgroup_odd_theorem5_and_butsonHadamard_aux hm hmOdd hneg hLP').2.2
    simpa using hH
  · intro ha1
    exact (negOneIn2Subgroup_even_theorem5_and_butsonHadamard_aux ha1 hm hmOdd hneg hLP).2

end TruthMines.Results.KaryLegendrePairs

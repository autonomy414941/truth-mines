-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.Positivity
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antipodal Root-Extraction Trace-Square Dominance for Non-Normal Automorphic Induction

At an unramified base place `v` of `F` that is inert of prime residue degree `ℓ ∈ {2, 3}` in the
cyclic intermediate field `K = L^{C_p}` of a non-normal prime-degree extension `E / F`
(`Gal(L / F) ≅ C_p ⋊ C_d`), unramified base change fixes the `ℓ`-th powers `B.pow ℓ = A.pow ℓ` of
the candidate `GL_p(𝔸_F)` Satake parameter `B` against the target induced parameter
`A = (Ind_{W_E}^{W_F} χ)_v`, while central-character pinning (`p ≡ 1 [MOD d]`) fixes
`satakeDet B = satakeDet A`.

Unlike `Lemma 16.1` of B. Liu (`arXiv:2612.28560v1`, p. 58), which requires `|tr(A^j)| = 1` for all
`m_tot ∤ j` and therefore fails at `j = ℓ` on every non-normal monomial induction (`m_rel ≥ 2`),
equality of `ℓ`-th powers already forces `satakePowerTrace B j = satakePowerTrace A j` whenever
`ℓ ∣ j`, so dominance is only needed for `ℓ ∤ j`. This module establishes the local
`SatakeParameter` power-trace identities and the Gaussian/Eisenstein norm-dominance and spectrum
rigidity theorems across all odd primes `p ≥ 5`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open Complex
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

/-- Determinant of a rank-`n` `SatakeParameter`, defined as the product of its unit eigenvalues. -/
def satakeDet {n : ℕ} (a : SatakeParameter n) : ℂˣ :=
  a.eigenvalues.prod

/-- `j`-th power trace of a `SatakeParameter`, matching `RankinSelberg.powerTrace`. -/
def satakePowerTrace {n : ℕ} (a : SatakeParameter n) (j : ℕ) : ℂ :=
  powerTrace a.complexEigenvalues j

/-- Whenever `B.pow ℓ = A.pow ℓ`, every `j` divisible by `ℓ` automatically has identical power
traces `satakePowerTrace B j = satakePowerTrace A j` (requiring no unit-trace assumption at `ℓ ∣ j`). -/
theorem satakePowerTrace_eq_of_pow_eq_of_dvd {n ℓ j : ℕ}
    {A B : SatakeParameter n} (hpow : B.pow ℓ = A.pow ℓ) (hdvd : ℓ ∣ j) :
    satakePowerTrace B j = satakePowerTrace A j := by
  rcases hdvd with ⟨k, rfl⟩
  have heig : B.1.map (fun α : ℂˣ => α ^ ℓ) =
      A.1.map (fun α : ℂˣ => α ^ ℓ) :=
    congrArg Subtype.val hpow
  unfold satakePowerTrace powerTrace SatakeParameter.complexEigenvalues SatakeParameter.eigenvalues
  have hmap : ∀ M : Multiset ℂˣ,
      (M.map Units.val).map (fun z : ℂ => z ^ (ℓ * k)) =
        ((M.map fun α : ℂˣ => α ^ ℓ).map Units.val).map (fun z : ℂ => z ^ k) := by
    intro M
    simp only [Multiset.map_map, Function.comp_def, Units.val_pow_eq_pow_val, pow_mul]
  rw [hmap B.1, hmap A.1, heig]

/-- Twisting a `SatakeParameter` by a unit-norm scalar `u : ℂˣ` (`‖(u : ℂ)‖ = 1`) preserves
`‖satakePowerTrace a j‖` for every `j`. -/
theorem norm_satakePowerTrace_twist {n : ℕ} (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1)
    (a : SatakeParameter n) (j : ℕ) :
    ‖satakePowerTrace (a.twist u) j‖ = ‖satakePowerTrace a j‖ := by
  have hfactor : ∀ M : Multiset ℂˣ,
      (((M.map fun α => u * α).map Units.val).map (fun z : ℂ => z ^ j)).sum =
        (u : ℂ) ^ j * ((M.map Units.val).map (fun z : ℂ => z ^ j)).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Units.val_mul, mul_pow]
      rw [ih, mul_add]
  unfold satakePowerTrace powerTrace SatakeParameter.complexEigenvalues
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  rw [hfactor a.1, norm_mul, norm_pow, hu, one_pow, one_mul]

private lemma int_sq_ge_one_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ z ^ 2 := by
  have hpos : (1 : ℕ) ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)
  have hsq : (1 : ℤ) ≤ (z.natAbs : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ (z.natAbs : ℤ) := by exact_mod_cast hpos
    nlinarith
  simpa [Int.natAbs_sq] using hsq

/-- Gaussian integer norm dominance for dihedral quadratic (`d = 2, m = 2`, `G ≅ D_{2p}`) root
extraction across all odd ranks `n = (2 * aPos + 1) + 2 * aNeg`: an odd number `2 * aPos + 1` of
signs in `{±1}` (with `kPos` minus signs) and an even number `2 * aNeg` of purely imaginary fourth
roots in `{±I}` (with `kNeg` minus signs) have odd-power trace `S₀ ± I * S₁` of squared norm at
least `1`, with equality and determinant parity uniquely forcing `(kPos, kNeg) = (aPos, aNeg)`. -/
theorem dihedral_quadratic_normSq_ge_one_and_eq_iff
    (aPos aNeg kPos kNeg : ℕ)
    (_hkPos : kPos ≤ 2 * aPos + 1) (_hkNeg : kNeg ≤ 2 * aNeg) :
    let S0 : ℤ := (2 * (aPos : ℤ) + 1) - 2 * (kPos : ℤ)
    let S1 : ℤ := 2 * (aNeg : ℤ) - 2 * (kNeg : ℤ)
    (1 : ℤ) ≤ S0 ^ 2 + S1 ^ 2 ∧
      (S0 ^ 2 + S1 ^ 2 = 1 ∧ (kPos + kNeg) % 2 = (aPos + aNeg) % 2 ↔
        kPos = aPos ∧ kNeg = aNeg) := by
  dsimp only
  set S0 : ℤ := (2 * (aPos : ℤ) + 1) - 2 * (kPos : ℤ)
  set S1 : ℤ := 2 * (aNeg : ℤ) - 2 * (kNeg : ℤ)
  have hS0_sq : (1 : ℤ) ≤ S0 ^ 2 := int_sq_ge_one_of_ne_zero (by omega)
  have hS1_sq : (0 : ℤ) ≤ S1 ^ 2 := sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · rintro ⟨heq, hpar⟩
    have h1 : S1 ^ 2 = 0 := by linarith
    have hS1_zero : S1 = 0 := sq_eq_zero_iff.mp h1
    have hkNeg_eq : kNeg = aNeg := by omega
    have h0 : S0 ^ 2 = 1 := by linarith
    have hcases : S0 = 1 ∨ S0 = -1 := by
      have : (S0 - 1) * (S0 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    have hkPos_eq : kPos = aPos := by rcases hcases with h | h <;> omega
    exact ⟨hkPos_eq, hkNeg_eq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    simp [S0, S1]

/-- Eisenstein integer norm dominance for dihedral cubic (`d = 2, m = 3`, `G ≅ D_{2p}`) root
extraction across all odd ranks `n = (2 * n₀ + 1) + 2 * n₁ + 2 * n₂`: with `S₀` odd and `S₁, S₂`
even, both `2 * ‖S₀ + S₂ ω + S₁ ω²‖² = (S₀ - S₂)² + (S₂ - S₁)² + (S₁ - S₀)² ≥ 2` (at `j` coprime
to `6`) and `(S₀ + S₁ + S₂)² ≥ 1` (at `j ≡ 3 [MOD 6]`), and equality in both together with
determinant parity uniquely forces `(k₀, k₁, k₂) = (n₀, n₁, n₂)`. -/
theorem dihedral_cubic_eisenstein_dominance_and_rigidity
    (n0 n1 n2 k0 k1 k2 : ℕ)
    (_hk0 : k0 ≤ 2 * n0 + 1) (_hk1 : k1 ≤ 2 * n1) (_hk2 : k2 ≤ 2 * n2) :
    let S0 : ℤ := (2 * (n0 : ℤ) + 1) - 2 * (k0 : ℤ)
    let S1 : ℤ := 2 * (n1 : ℤ) - 2 * (k1 : ℤ)
    let S2 : ℤ := 2 * (n2 : ℤ) - 2 * (k2 : ℤ)
    (2 : ℤ) ≤ (S0 - S2) ^ 2 + (S2 - S1) ^ 2 + (S1 - S0) ^ 2 ∧
      (1 : ℤ) ≤ (S0 + S1 + S2) ^ 2 ∧
      ((S0 - S2) ^ 2 + (S2 - S1) ^ 2 + (S1 - S0) ^ 2 = 2 ∧
        (S0 + S1 + S2) ^ 2 = 1 ∧
        (k0 + k1 + k2) % 2 = (n0 + n1 + n2) % 2 ↔
          k0 = n0 ∧ k1 = n1 ∧ k2 = n2) := by
  dsimp only
  set S0 : ℤ := (2 * (n0 : ℤ) + 1) - 2 * (k0 : ℤ)
  set S1 : ℤ := 2 * (n1 : ℤ) - 2 * (k1 : ℤ)
  set S2 : ℤ := 2 * (n2 : ℤ) - 2 * (k2 : ℤ)
  have h02 : (1 : ℤ) ≤ (S0 - S2) ^ 2 := int_sq_ge_one_of_ne_zero (by omega)
  have h10 : (1 : ℤ) ≤ (S1 - S0) ^ 2 := int_sq_ge_one_of_ne_zero (by omega)
  have h21 : (0 : ℤ) ≤ (S2 - S1) ^ 2 := sq_nonneg _
  have hsum : (1 : ℤ) ≤ (S0 + S1 + S2) ^ 2 := int_sq_ge_one_of_ne_zero (by omega)
  refine ⟨by linarith, hsum, ?_⟩
  constructor
  · rintro ⟨heis, htr3, hpar⟩
    have h21_zero : (S2 - S1) ^ 2 = 0 := by linarith
    have hS2_eq : S2 = S1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h21_zero)
    have h10_one : (S1 - S0) ^ 2 = 1 := by linarith
    have h10_cases : S1 - S0 = 1 ∨ S1 - S0 = -1 := by
      have : ((S1 - S0) - 1) * ((S1 - S0) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    have htr3_cases : S0 + S1 + S2 = 1 ∨ S0 + S1 + S2 = -1 := by
      have : ((S0 + S1 + S2) - 1) * ((S0 + S1 + S2) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    have hS12_zero : S1 = 0 ∧ S2 = 0 ∧ (S0 = 1 ∨ S0 = -1) := by
      rcases h10_cases with h1 | h1 <;> rcases htr3_cases with h3 | h3 <;> omega
    rcases hS12_zero with ⟨hS1_0, hS2_0, hS0_pm⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, rfl⟩ <;> simp [S0, S1, S2]

private lemma eisenstein_mod3_one_bound (x0 x1 x2 q : ℤ) (hsum : x0 + x1 + x2 = 3 * q + 1) :
    (2 : ℤ) ≤ (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2 ∧
      ((x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2 = 2 ↔
        (x0 = q + 1 ∧ x1 = q ∧ x2 = q) ∨
        (x0 = q ∧ x1 = q + 1 ∧ x2 = q) ∨
        (x0 = q ∧ x1 = q ∧ x2 = q + 1)) := by
  set y0 : ℤ := 3 * x0 - (3 * q + 1)
  set y1 : ℤ := 3 * x1 - (3 * q + 1)
  set y2 : ℤ := 3 * x2 - (3 * q + 1)
  have hident : 3 * ((x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2) =
      y0 ^ 2 + y1 ^ 2 + y2 ^ 2 := by
    dsimp only [y0, y1, y2]
    have hx2 : x2 = 3 * q + 1 - x0 - x1 := by linarith
    rw [hx2]; ring
  have hy_sum : y0 + y1 + y2 = 0 := by
    dsimp only [y0, y1, y2]; linarith
  have hy_ge1 : ∀ x : ℤ, (1 : ℤ) ≤ (3 * x - (3 * q + 1)) ^ 2 := fun x =>
    int_sq_ge_one_of_ne_zero (by omega)
  have hy0_ge1 : (1 : ℤ) ≤ y0 ^ 2 := hy_ge1 x0
  have hy1_ge1 : (1 : ℤ) ≤ y1 ^ 2 := hy_ge1 x1
  have hy2_ge1 : (1 : ℤ) ≤ y2 ^ 2 := hy_ge1 x2
  have hnot_all_neg1 : ¬ (y0 = -1 ∧ y1 = -1 ∧ y2 = -1) := by omega
  have hy_ge4 : ∀ x : ℤ, 3 * x - (3 * q + 1) ≠ -1 → (4 : ℤ) ≤ (3 * x - (3 * q + 1)) ^ 2 := by
    intro x hne
    have hgt1 : (2 : ℕ) ≤ (3 * x - (3 * q + 1)).natAbs := by
      have : 3 * x - (3 * q + 1) ≤ -4 ∨ 2 ≤ 3 * x - (3 * q + 1) := by omega
      omega
    have hsq : (4 : ℤ) ≤ ((3 * x - (3 * q + 1)).natAbs : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ ((3 * x - (3 * q + 1)).natAbs : ℤ) := by exact_mod_cast hgt1
      nlinarith
    simpa [Int.natAbs_sq] using hsq
  have hsum_ge6 : (6 : ℤ) ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 := by
    by_cases h0 : y0 = -1
    · by_cases h1 : y1 = -1
      · have h2 : y2 ≠ -1 := fun h2 => hnot_all_neg1 ⟨h0, h1, h2⟩
        have := hy_ge4 x2 h2
        linarith
      · have := hy_ge4 x1 h1
        linarith
    · have := hy_ge4 x0 h0
      linarith
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq2
    have hsum6 : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 6 := by linarith
    have hsmall : ∀ x : ℤ, (3 * x - (3 * q + 1)) ^ 2 ≤ 4 →
        3 * x - (3 * q + 1) = -1 ∨ 3 * x - (3 * q + 1) = 2 := by
      intro x hle
      have hlt3 : (3 * x - (3 * q + 1)).natAbs ≤ 2 := by
        by_contra hgt
        have h3 : (3 : ℕ) ≤ (3 * x - (3 * q + 1)).natAbs := by omega
        have : (9 : ℤ) ≤ ((3 * x - (3 * q + 1)).natAbs : ℤ) ^ 2 := by
          have : (3 : ℤ) ≤ ((3 * x - (3 * q + 1)).natAbs : ℤ) := by exact_mod_cast h3
          nlinarith
        rw [Int.natAbs_sq] at this
        linarith
      omega
    have hy0_c := hsmall x0 (by linarith)
    have hy1_c := hsmall x1 (by linarith)
    have hy2_c := hsmall x2 (by linarith)
    rcases hy0_c with h0 | h0 <;> rcases hy1_c with h1 | h1 <;> rcases hy2_c with h2 | h2 <;>
      dsimp only [y0, y1, y2] at h0 h1 h2 hy_sum <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> ring

/-- Eisenstein integer norm dominance and rigidity for metacyclic cubic-complement (`d = 3, m = 2`,
`G ≅ C_p ⋊ C_3`, `p ≡ 1 [MOD 3]`) root extraction across all ranks `n = (3 * aPos + 1) + 3 * aNeg`:
both `u⁺ = (c₀ + d₀, c₁ + d₁, c₂ + d₂)` (at even `j` with `3 ∤ j`) and
`u⁻ = (c₀ - d₀, c₁ - d₁, c₂ - d₂)` (at odd `j` with `3 ∤ j`) have coordinate sum `≡ 1 [MOD 3]`,
forcing `(u₀ - u₁)² + (u₁ - u₂)² + (u₂ - u₀)² ≥ 2`, while equality in both together with the cubic
determinant constraint `(c₁ + d₁ + 2 * (c₂ + d₂)) % 3 = 0` uniquely forces
`(c₀, c₁, c₂) = (aPos + 1, aPos, aPos)` and `(d₀, d₁, d₂) = (aNeg, aNeg, aNeg)`. -/
theorem metacyclic_cubic_quadratic_dominance_and_rigidity
    (aPos aNeg c0 c1 c2 d0 d1 d2 : ℕ)
    (hc : c0 + c1 + c2 = 3 * aPos + 1)
    (hd : d0 + d1 + d2 = 3 * aNeg) :
    let u0 : ℤ := (c0 : ℤ) + d0
    let u1 : ℤ := (c1 : ℤ) + d1
    let u2 : ℤ := (c2 : ℤ) + d2
    let v0 : ℤ := (c0 : ℤ) - d0
    let v1 : ℤ := (c1 : ℤ) - d1
    let v2 : ℤ := (c2 : ℤ) - d2
    (2 : ℤ) ≤ (u0 - u1) ^ 2 + (u1 - u2) ^ 2 + (u2 - u0) ^ 2 ∧
      (2 : ℤ) ≤ (v0 - v1) ^ 2 + (v1 - v2) ^ 2 + (v2 - v0) ^ 2 ∧
      ((u0 - u1) ^ 2 + (u1 - u2) ^ 2 + (u2 - u0) ^ 2 = 2 ∧
        (v0 - v1) ^ 2 + (v1 - v2) ^ 2 + (v2 - v0) ^ 2 = 2 ∧
        (c1 + d1 + 2 * (c2 + d2)) % 3 = 0 ↔
          c0 = aPos + 1 ∧ c1 = aPos ∧ c2 = aPos ∧ d0 = aNeg ∧ d1 = aNeg ∧ d2 = aNeg) := by
  dsimp only
  have hu_sum : ((c0 : ℤ) + d0) + ((c1 : ℤ) + d1) + ((c2 : ℤ) + d2) =
      3 * ((aPos : ℤ) + aNeg) + 1 := by omega
  have hv_sum : ((c0 : ℤ) - d0) + ((c1 : ℤ) - d1) + ((c2 : ℤ) - d2) =
      3 * ((aPos : ℤ) - aNeg) + 1 := by omega
  obtain ⟨hu_ge, hu_eq⟩ := eisenstein_mod3_one_bound _ _ _ _ hu_sum
  obtain ⟨hv_ge, hv_eq⟩ := eisenstein_mod3_one_bound _ _ _ _ hv_sum
  refine ⟨hu_ge, hv_ge, ?_⟩
  constructor
  · rintro ⟨hu2, hv2, hdet⟩
    have hu_cases := hu_eq.mp hu2
    have hv_cases := hv_eq.mp hv2
    rcases hu_cases with ⟨hu0, hu1, hu2'⟩ | ⟨hu0, hu1, hu2'⟩ | ⟨hu0, hu1, hu2'⟩ <;>
      rcases hv_cases with ⟨hv0, hv1, hv2'⟩ | ⟨hv0, hv1, hv2'⟩ | ⟨hv0, hv1, hv2'⟩ <;>
      omega
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by push_cast; ring, by push_cast; ring, by omega⟩

end TruthMines.NonNormalPrimeAutomorphicInduction

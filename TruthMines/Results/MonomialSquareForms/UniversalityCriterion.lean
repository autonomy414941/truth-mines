module

public import TruthMines.Results.MonomialSquareForms.PrefixChainBounds
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Negative Resolution of Maubach's Open Problem 9 and Finite-Criterion Dichotomy

Resolves **Open Problem 9** of Stefan Maubach, *Universality of monomial square forms*
(`arXiv:2611.03057v1`, November 2, 2026, Section 6, p. 19), in the negative and characterizes
exactly when a finite universality criterion set exists for restricted monomial counts:

1. **Logarithmic Counterexample Construction
   (`exists_nonuniversal_monomialSquareForm_representing_finset_proof`)**:
   For every finite set `S : Finset ℕ`, setting `k = 2 * Nat.log 2 (S.sup id + 2) + 1` produces
   an explicit `k`-variable, `k`-monomial square form `F = prefixSquareForm k` that represents
   every element of `S`, has natural density `0` on `ℕ`, and fails to be universal (missing at
   least one positive integer `m ≤ 4 ^ ((k + 1) * (k + 4))`).
2. **Negative Resolution of Open Problem 9 (`no_finite_universality_criterion_set_proof`)**:
   Unlike Conway and Bhargava's 15-theorem and 290-theorem for positive-definite quadratic forms,
   there does **not** exist a finite set `S` of positive integers (or even of nonnegative
   integers) such that a monomial square form, with any number of monomials, is universal if and
   only if it represents every element of `S`.
3. **Exact Finite-vs-Infinite Monomial-Count Dichotomy
   (`universality_criterion_set_exists_iff_finite_proof`)**:
   For any set `K ⊆ {k : ℕ | 1 ≤ k}` of allowed monomial counts, a finite set `S` of positive
   integers testing universality across all variable counts `n` and all `k`-monomial square forms
   with `k ∈ K` exists if and only if `K` is finite.
4. **Unconditional Fixed-`k` Existence and Exponential Growth Lower Bound
   (`isUniversalityCriterionSet_fixedKCriterionSet_proof`, `fixed_k_criterion_max_lower_bound_proof`)**:
   For every fixed `k ≥ 1`, a finite universality criterion set exists unconditionally across
   all variable counts `n`, and every such criterion set `S` must satisfy
   `max (k + 1) (2 ^ (k / 2 + 1) - 1) ≤ S.sup id`.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.MonomialSquareForms

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## Section 1: Universality Criterion Sets and Logarithmic Counterexamples -/

/-- **Logarithmic Counterexample Theorem**:
For every finite set `S : Finset ℕ`, there exist `k : ℕ` with
`1 ≤ k ≤ 2 * Nat.log 2 (S.sup id + 2) + 1` and a `k`-variable, `k`-monomial square form
`F ∈ MvPolynomial (Fin k) ℤ` that represents every element of `S`, represents at least `⌊√X⌋`
positive integers up to every `X`, has natural density `0`, and misses a positive integer
`m ≤ 4 ^ ((k + 1) * (k + 4))` (so `¬ IsUniversal F`). -/
theorem exists_nonuniversal_monomialSquareForm_representing_finset_proof (S : Finset ℕ) :
    ∃ (k : ℕ) (F : MvPolynomial (Fin k) ℤ),
      1 ≤ k ∧
      k ≤ 2 * Nat.log 2 (S.sup id + 2) + 1 ∧
      IsKMonomialSquareForm k F ∧
      IsMonomialSquareForm F ∧
      (∀ m ∈ S, Represents F m) ∧
      (∀ X : ℕ, Nat.sqrt X ≤ ((Finset.Icc 1 X).filter (Represents F)).card) ∧
      Tendsto
        (fun X : ℕ =>
          ((((Finset.Icc 1 X).filter (Represents F)).card : ℕ) : ℝ) / (X : ℝ))
        atTop (𝓝 0) ∧
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ^ ((k + 1) * (k + 4)) ∧ ¬ Represents F m) ∧
      ¬ IsUniversal F := by
  let M : ℕ := S.sup id
  let k : ℕ := 2 * Nat.log 2 (M + 2) + 1
  have hk1 : 1 ≤ k := by omega
  have hk_div : k / 2 + 1 = (Nat.log 2 (M + 2)).succ := by omega
  have hM_lt_pow : M + 2 < 2 ^ (k / 2 + 1) := by
    rw [hk_div]
    exact Nat.lt_pow_succ_log_self (by norm_num) (M + 2)
  have hpow_le : 2 ^ (k / 2 + 1) ≤ prefixCoverBound k + 2 :=
    pow2_le_prefixCoverBound_add_2 k
  have hM_le_cover : M ≤ prefixCoverBound k := by omega
  refine ⟨k, prefixSquareForm k, hk1, le_rfl,
    isKMonomialSquareForm_prefixSquareForm k,
    isMonomialSquareForm_prefixSquareForm hk1, ?_,
    sqrt_le_card_represented_prefixSquareForm_Icc hk1,
    tendsto_represented_density_prefixSquareForm_proof k,
    exists_unrepresented_pos_prefixSquareForm k,
    not_isUniversal_prefixSquareForm k⟩
  intro m hm
  have hm_le_M : m ≤ M := Finset.le_sup (f := id) hm
  exact represents_prefixSquareForm_of_le_coverBound_proof k m (hm_le_M.trans hM_le_cover)

/-- **Negative Resolution of Maubach's Open Problem 9** (`arXiv:2611.03057v1`, Section 6, p. 19):
There is no finite set `S : Finset ℕ` such that every monomial square form (with an unbounded
number of monomials) is universal if and only if it represents every element of `S`. -/
theorem no_finite_universality_criterion_set_proof :
    ¬ ∃ S : Finset ℕ,
        ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ),
          IsMonomialSquareForm F → (IsUniversal F ↔ ∀ m ∈ S, Represents F m) := by
  rintro ⟨S, hS⟩
  rcases exists_nonuniversal_monomialSquareForm_representing_finset_proof S with
    ⟨k, F, _, _, _, hMSF, hrep, _, _, _, hnotU⟩
  exact hnotU ((hS k F hMSF).mpr hrep)

/-- **Intrinsic `MvPolynomial` Formulation of the Negative Resolution of Open Problem 9**:
Stated directly in terms of Mathlib's `MvPolynomial.coeff`, `MvPolynomial.support`, and
`MvPolynomial.eval` with zero custom definitions, there is no finite set `S : Finset ℕ` testing
universality across all nonzero polynomials `F ∈ ℤ[X_0, ..., X_{n-1}]` with `F.coeff 0 = 0`,
`{0, 1}` coefficients, and `{0, 2}` variable exponents. -/
theorem no_finite_universality_criterion_set_mvPolynomial_proof :
    ¬ ∃ S : Finset ℕ,
        ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ),
          F ≠ 0 →
          F.coeff 0 = 0 →
          (∀ d : Fin n →₀ ℕ, F.coeff d = 0 ∨ F.coeff d = 1) →
          (∀ d ∈ F.support, ∀ j : Fin n, d j = 0 ∨ d j = 2) →
          ((∀ m : ℕ, 1 ≤ m → ∃ x : Fin n → ℤ, MvPolynomial.eval x F = (m : ℤ)) ↔
            ∀ m ∈ S, ∃ x : Fin n → ℤ, MvPolynomial.eval x F = (m : ℤ)) := by
  rintro ⟨S, hS⟩
  apply no_finite_universality_criterion_set_proof
  refine ⟨S, fun n F hMSF => ?_⟩
  rcases hMSF with ⟨k, hk1, hKF⟩
  have hcard : F.support.card = k := hKF.support_card_eq
  have hne0 : F ≠ 0 := by
    intro h0
    subst h0
    simp at hcard
    omega
  rcases hKF with ⟨𝒮, hne, _, hF_eq⟩
  rcases (exists_monomialSquareForm_iff_coeff_shape_proof F).mp ⟨𝒮, hne, hF_eq⟩ with
    ⟨hc0, hc01, hexp⟩
  exact hS n F hne0 hc0 hc01 hexp

/-- In particular, no universality criterion set of positive integers exists when `K` is the set
`{k : ℕ | 1 ≤ k}` of all positive monomial counts. -/
theorem not_exists_universalityCriterionSet_all_proof :
    ¬ ∃ S : Finset ℕ, IsUniversalityCriterionSet {k : ℕ | 1 ≤ k} S := by
  rintro ⟨S, _, hS⟩
  apply no_finite_universality_criterion_set_proof
  refine ⟨S, fun n F hF => ?_⟩
  rcases hF with ⟨k, hk1, hkF⟩
  exact hS n k hk1 F hkF

/-! ## Section 2: Unconditional Fixed-`k` Criterion Sets and Finite-vs-Infinite Dichotomy -/

private theorem one_le_nonUniversalWitness {N : ℕ} (F : MvPolynomial (Fin N) ℤ) :
    1 ≤ nonUniversalWitness F := by
  unfold nonUniversalWitness
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

private theorem not_represents_nonUniversalWitness {N : ℕ} {F : MvPolynomial (Fin N) ℤ}
    (hnotU : ¬ IsUniversal F) :
    ¬ Represents F (nonUniversalWitness F) := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ¬ Represents F m := by
    unfold IsUniversal at hnotU
    push Not at hnotU
    exact hnotU
  unfold nonUniversalWitness
  split_ifs
  exact (Classical.choose_spec hex).2

/-- **Unconditional Fixed-`k` Universality Criterion Theorem**:
For every fixed `k : ℕ`, `fixedKCriterionSet k` is a finite set of positive integers that tests
universality across *all* variable counts `n : ℕ` and *all* `k`-monomial square forms
`F ∈ MvPolynomial (Fin n) ℤ`. -/
theorem isUniversalityCriterionSet_fixedKCriterionSet_proof (k : ℕ) :
    IsUniversalityCriterionSet {k} (fixedKCriterionSet k) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨𝒯, _, rfl⟩
    exact one_le_nonUniversalWitness (monomialSquareForm 𝒯)
  · intro n k' hk' F hF
    rw [Set.mem_singleton_iff] at hk'
    subst k'
    constructor
    · intro hU m hm
      rcases Finset.mem_image.mp hm with ⟨𝒯, _, rfl⟩
      exact hU _ (one_le_nonUniversalWitness (monomialSquareForm 𝒯))
    · intro hall
      by_contra hnotU
      rcases exists_compressed_form_fin_2_pow_proof hF with ⟨F', ⟨𝒯, _, _, rfl⟩, hrep⟩
      have hnotU' : ¬ IsUniversal (monomialSquareForm 𝒯) := by
        intro hU'
        apply hnotU
        intro m hm1
        exact (hrep m).mpr (hU' m hm1)
      have hw_mem : nonUniversalWitness (monomialSquareForm 𝒯) ∈ fixedKCriterionSet k :=
        Finset.mem_image_of_mem _ (Finset.mem_univ 𝒯)
      have hw_rep : Represents (monomialSquareForm 𝒯)
          (nonUniversalWitness (monomialSquareForm 𝒯)) :=
        (hrep _).mp (hall _ hw_mem)
      exact not_represents_nonUniversalWitness hnotU' hw_rep

/-- **Exact Finite-vs-Infinite Monomial-Count Dichotomy**:
For any set `K : Set ℕ` of allowed monomial counts, a finite universality criterion set `S` of
positive integers exists for `K` if and only if `K` is finite. -/
theorem universality_criterion_set_exists_iff_finite_proof (K : Set ℕ) :
    (∃ S : Finset ℕ, IsUniversalityCriterionSet K S) ↔ K.Finite := by
  constructor
  · rintro ⟨S, _, hS⟩
    let B : ℕ := 2 * Nat.log 2 (S.sup id + 2) + 1
    have h_sub : K ⊆ ↑(Finset.Iic B) := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_Iic]
      by_contra hk_gt
      push Not at hk_gt
      have hB_le : B ≤ k := Nat.le_of_lt hk_gt
      have hB_div : B / 2 + 1 = (Nat.log 2 (S.sup id + 2)).succ := by
        dsimp only [B]
        omega
      have h_sup_lt : S.sup id + 2 < 2 ^ (B / 2 + 1) := by
        rw [hB_div]
        exact Nat.lt_pow_succ_log_self (by norm_num) (S.sup id + 2)
      have h_pow_le : 2 ^ (B / 2 + 1) ≤ prefixCoverBound B + 2 :=
        pow2_le_prefixCoverBound_add_2 B
      have h_sup_le : S.sup id ≤ prefixCoverBound B := by omega
      have h_rep_k : ∀ m ∈ S, Represents (prefixSquareForm k) m := by
        intro m hm
        have hm_le : m ≤ prefixCoverBound B :=
          (Finset.le_sup (f := id) hm).trans h_sup_le
        exact represents_prefixSquareForm_mono hB_le
          (represents_prefixSquareForm_of_le_coverBound_proof B m hm_le)
      have hU_k : IsUniversal (prefixSquareForm k) :=
        (hS k k hk (prefixSquareForm k) (isKMonomialSquareForm_prefixSquareForm k)).mpr h_rep_k
      exact not_isUniversal_prefixSquareForm k hU_k
    exact (Finset.Iic B).finite_toSet.subset h_sub
  · intro hFin
    refine ⟨hFin.toFinset.biUnion fixedKCriterionSet, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_biUnion.mp hm with ⟨k, _, hmk⟩
      exact (isUniversalityCriterionSet_fixedKCriterionSet_proof k).1 m hmk
    · intro n k hk F hF
      have hk_fin : k ∈ hFin.toFinset := hFin.mem_toFinset.mpr hk
      constructor
      · intro hU m hm
        rcases Finset.mem_biUnion.mp hm with ⟨k', _, hmk'⟩
        exact hU m ((isUniversalityCriterionSet_fixedKCriterionSet_proof k').1 m hmk')
      · intro hall
        apply ((isUniversalityCriterionSet_fixedKCriterionSet_proof k).2 n k rfl F hF).mpr
        intro m hm
        exact hall m (Finset.mem_biUnion.mpr ⟨k, hk_fin, hm⟩)

/-- **Exponential Growth Lower Bound on Fixed-`k` Universality Criterion Sets**:
Every finite universality criterion set `S` for `k`-monomial square forms contains an element
`m ≥ prefixCoverBound k + 1`, and therefore satisfies
`max (k + 1) (2 ^ (k / 2 + 1) - 1) ≤ S.sup id`. -/
theorem fixed_k_criterion_max_lower_bound_proof (k : ℕ) {S : Finset ℕ}
    (hS : IsUniversalityCriterionSet {k} S) :
    (∃ m ∈ S, prefixCoverBound k + 1 ≤ m) ∧
      max (k + 1) (2 ^ (k / 2 + 1) - 1) ≤ S.sup id := by
  have h_ex : ∃ m ∈ S, prefixCoverBound k + 1 ≤ m := by
    by_contra h_all
    push Not at h_all
    have h_rep : ∀ m ∈ S, Represents (prefixSquareForm k) m := by
      intro m hm
      have hm_le : m ≤ prefixCoverBound k := Nat.lt_succ_iff.mp (h_all m hm)
      exact represents_prefixSquareForm_of_le_coverBound_proof k m hm_le
    have hU : IsUniversal (prefixSquareForm k) :=
      (hS.2 k k rfl (prefixSquareForm k) (isKMonomialSquareForm_prefixSquareForm k)).mpr h_rep
    exact not_isUniversal_prefixSquareForm k hU
  refine ⟨h_ex, ?_⟩
  rcases h_ex with ⟨m, hmS, hm_ge⟩
  have h_sup_ge : prefixCoverBound k + 1 ≤ S.sup id :=
    hm_ge.trans (Finset.le_sup (f := id) hmS)
  have h_lin : k ≤ prefixCoverBound k := le_prefixCoverBound k
  have h_exp : 2 ^ (k / 2 + 1) ≤ prefixCoverBound k + 2 := pow2_le_prefixCoverBound_add_2 k
  rw [max_le_iff]
  constructor <;> omega

end TruthMines.Results.MonomialSquareForms

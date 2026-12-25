module

public import TruthMines.Results.MonomialSquareForms.Statement
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Monomial Square Forms, Polynomial Characterization, and Fingerprint Compression

Formalizes **monomial square forms** over `ℤ` in `MvPolynomial (Fin n) ℤ`, following
Stefan Maubach, *Universality of monomial square forms* (`arXiv:2611.03057v1`, November 2, 2026):

- A **monomial square form** with `k` monomials in `n` variables is a polynomial
  `F = ∑_{s ∈ 𝒮} (∏_{j ∈ s} X_j)^2 ∈ ℤ[X_0, ..., X_{n-1}]` where `𝒮` is a `k`-element family of
  pairwise distinct nonempty variable subsets `s ⊆ Fin n`.
- We prove Maubach's §1.1 intrinsic polynomial characterization
  (`exists_monomialSquareForm_iff_coeff_shape_proof`): a multivariate polynomial `F ∈ ℤ[X_0, ..., X_{n-1}]`
  is a sum of squares of pairwise distinct nonconstant squarefree monomials if and only if its
  constant term vanishes, every coefficient lies in `{0, 1}`, and every variable exponent in its
  support lies in `{0, 2}`; moreover, `#F.support = k` recovers the exact monomial count `k`.
- We prove one-shot fiberwise **fingerprint compression** (`exists_compressed_form_fin_2_pow_proof`,
  formalizing Lemma 2.2 of `arXiv:2611.03057v1`): every `k`-monomial square form in *any* number
  `n` of variables has the exact same set of represented integers as a `k`-monomial square form in
  `2^k` variables. This directly powers the unconditional fixed-`k` half of the universality
  criterion characterization in `UniversalityCriterion.lean`.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.MonomialSquareForms

open scoped BigOperators
open Finset

/-! ## Section 1: Monomial Square Forms in `MvPolynomial (Fin n) ℤ` -/

/-- The multi-index `∑_{j ∈ s} 2 · e_j` of the squared squarefree monomial `(∏_{j ∈ s} X_j)^2`. -/
noncomputable def monomialExponent {n : ℕ} (s : Finset (Fin n)) : Fin n →₀ ℕ :=
  s.sum (fun j => Finsupp.single j 2)

/-- Evaluation of `monomialExponent s` at variable `j` equals `2` if `j ∈ s` and `0` otherwise. -/
theorem monomialExponent_apply {n : ℕ} (s : Finset (Fin n)) (j : Fin n) :
    monomialExponent s j = if j ∈ s then 2 else 0 := by
  classical
  unfold monomialExponent
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hja : j = a
    · subst hja
      simp [ha]
    · simp [hja]

/-- Distinct variable subsets yield distinct exponent multi-indices. -/
theorem monomialExponent_injective {n : ℕ} :
    Function.Injective (@monomialExponent n) := by
  intro s₁ s₂ h
  ext j
  have hj := congrArg (fun f : Fin n →₀ ℕ => f j) h
  simp only [monomialExponent_apply] at hj
  by_cases h1 : j ∈ s₁ <;> by_cases h2 : j ∈ s₂ <;> simp_all

/-- `monomialExponent s = 0` if and only if `s = ∅`. -/
theorem monomialExponent_eq_zero_iff {n : ℕ} (s : Finset (Fin n)) :
    monomialExponent s = 0 ↔ s = ∅ := by
  constructor
  · intro h
    apply monomialExponent_injective
    simpa [monomialExponent] using h
  · rintro rfl
    simp [monomialExponent]

/-- Explicit monomial representation `(∏_{j ∈ s} X_j)^2 = monomial (monomialExponent s) 1`. -/
theorem monomialSq_eq_monomial {n : ℕ} (s : Finset (Fin n)) :
    monomialSq s = MvPolynomial.monomial (monomialExponent s) (1 : ℤ) := by
  classical
  unfold monomialSq monomialExponent
  induction s using Finset.induction_on with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, mul_pow, ih, Finset.sum_insert ha]
    have hXa : (MvPolynomial.X a : MvPolynomial (Fin n) ℤ) ^ 2 =
        MvPolynomial.monomial (Finsupp.single a 2) (1 : ℤ) := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      have h11 : Finsupp.single a (1 : ℕ) + Finsupp.single a 1 = Finsupp.single a 2 := by
        rw [← Finsupp.single_add]
      rw [h11, one_mul]
    rw [hXa, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Coefficient formula for `monomialSquareForm 𝒮`. -/
theorem coeff_monomialSquareForm {n : ℕ} (𝒮 : Finset (Finset (Fin n))) (d : Fin n →₀ ℕ) :
    (monomialSquareForm 𝒮).coeff d =
      if ∃ s ∈ 𝒮, monomialExponent s = d then 1 else 0 := by
  classical
  unfold monomialSquareForm
  rw [MvPolynomial.coeff_sum]
  simp only [monomialSq_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h : ∃ s ∈ 𝒮, monomialExponent s = d
  · rcases h with ⟨s₀, hs₀, rfl⟩
    have hex : ∃ s ∈ 𝒮, monomialExponent s = monomialExponent s₀ := ⟨s₀, hs₀, rfl⟩
    split_ifs
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hs_ne
      have hne : ¬ (monomialExponent s = monomialExponent s₀) :=
        fun heq => hs_ne (monomialExponent_injective heq)
      simp [hne]
    · intro hnot
      exact absurd hs₀ hnot
  · split_ifs
    apply Finset.sum_eq_zero
    intro s hs
    have hne : ¬ (monomialExponent s = d) := fun heq => h ⟨s, hs, heq⟩
    simp [hne]

/-- The polynomial support of `monomialSquareForm 𝒮` is `𝒮.image monomialExponent`. -/
theorem support_monomialSquareForm {n : ℕ} (𝒮 : Finset (Finset (Fin n))) :
    (monomialSquareForm 𝒮).support = 𝒮.image monomialExponent := by
  classical
  ext d
  rw [MvPolynomial.mem_support_iff, Finset.mem_image, coeff_monomialSquareForm]
  split_ifs with h <;> simp [h]

/-- The number of nonzero terms in `monomialSquareForm 𝒮` equals `𝒮.card`. -/
theorem support_card_monomialSquareForm {n : ℕ} (𝒮 : Finset (Finset (Fin n))) :
    (monomialSquareForm 𝒮).support.card = 𝒮.card := by
  classical
  rw [support_monomialSquareForm, Finset.card_image_of_injective _ monomialExponent_injective]

/-- Maubach's §1.1 algebraic characterization: a polynomial `F ∈ MvPolynomial (Fin n) ℤ` is of
the form `monomialSquareForm 𝒮` for a family `𝒮` of nonempty variable subsets if and only if
`F.coeff 0 = 0`, every coefficient of `F` is `0` or `1`, and every exponent in `F.support`
takes values in `{0, 2}`. -/
theorem exists_monomialSquareForm_iff_coeff_shape_proof {n : ℕ} (F : MvPolynomial (Fin n) ℤ) :
    (∃ 𝒮 : Finset (Finset (Fin n)), (∀ s ∈ 𝒮, s.Nonempty) ∧ F = monomialSquareForm 𝒮) ↔
      (F.coeff 0 = 0 ∧
        (∀ d : Fin n →₀ ℕ, F.coeff d = 0 ∨ F.coeff d = 1) ∧
        (∀ d ∈ F.support, ∀ j : Fin n, d j = 0 ∨ d j = 2)) := by
  classical
  constructor
  · rintro ⟨𝒮, hne, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_monomialSquareForm]
      split_ifs with hex
      · rcases hex with ⟨s, hs, hs0⟩
        rw [monomialExponent_eq_zero_iff] at hs0
        subst hs0
        exact absurd rfl (hne ∅ hs).ne_empty
      · rfl
    · intro d
      rw [coeff_monomialSquareForm]
      split_ifs <;> simp
    · intro d hd j
      rw [support_monomialSquareForm, Finset.mem_image] at hd
      rcases hd with ⟨s, _, rfl⟩
      rw [monomialExponent_apply]
      split_ifs <;> simp
  · rintro ⟨h0, h01, hexp⟩
    let toSet : (Fin n →₀ ℕ) → Finset (Fin n) :=
      fun d => Finset.univ.filter (fun j : Fin n => d j = 2)
    let 𝒮 : Finset (Finset (Fin n)) := F.support.image toSet
    have h_exp_toSet : ∀ d ∈ F.support, monomialExponent (toSet d) = d := by
      intro d hd
      ext j
      rw [monomialExponent_apply]
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hexp d hd j with hj0 | hj2
      · simp [hj0]
      · simp [hj2]
    refine ⟨𝒮, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨d, hd, rfl⟩
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have hd0 : d = 0 := by
        rw [← h_exp_toSet d hd, h_empty]
        simp [monomialExponent]
      subst hd0
      exact (MvPolynomial.mem_support_iff.mp hd) h0
    · apply MvPolynomial.ext
      intro d
      rw [coeff_monomialSquareForm]
      by_cases hd : d ∈ F.support
      · have hc1 : F.coeff d = 1 := by
          rcases h01 d with hc0 | hc1
          · exact absurd hc0 (MvPolynomial.mem_support_iff.mp hd)
          · exact hc1
        have hex : ∃ s ∈ 𝒮, monomialExponent s = d :=
          ⟨toSet d, Finset.mem_image_of_mem toSet hd, h_exp_toSet d hd⟩
        split_ifs
        exact hc1
      · have hc0 : F.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
        split_ifs with h
        · exfalso
          rcases h with ⟨s, hs, rfl⟩
          rcases Finset.mem_image.mp hs with ⟨d', hd', rfl⟩
          rw [h_exp_toSet d' hd'] at hd
          exact hd hd'
        · exact hc0

/-- The monomial count `k` of a `k`-monomial square form `F` equals `#F.support` and is therefore
intrinsically determined by the polynomial `F`. -/
theorem IsKMonomialSquareForm.support_card_eq {n k : ℕ} {F : MvPolynomial (Fin n) ℤ}
    (hF : IsKMonomialSquareForm k F) :
    F.support.card = k := by
  rcases hF with ⟨𝒮, _, hcard, rfl⟩
  rw [support_card_monomialSquareForm, hcard]

/-! ## Section 2: Integer Representation and Universal Forms -/

/-- Pointwise evaluation of `monomialSquareForm 𝒮` at `x : Fin n → ℤ`. -/
theorem eval_monomialSquareForm {n : ℕ} (𝒮 : Finset (Finset (Fin n))) (x : Fin n → ℤ) :
    MvPolynomial.eval x (monomialSquareForm 𝒮) = ∑ s ∈ 𝒮, (∏ j ∈ s, x j) ^ 2 := by
  unfold monomialSquareForm monomialSq
  simp [map_sum, map_pow, map_prod]

/-- Because every variable occurs only through squares, integer representation by
`monomialSquareForm 𝒮` is equivalent to nonnegative-integer (`ℕ^n`) representation
(`arXiv:2611.03057v1`, §1.4). -/
theorem represents_monomialSquareForm_iff_nat {n : ℕ} (𝒮 : Finset (Finset (Fin n))) (m : ℕ) :
    Represents (monomialSquareForm 𝒮) m ↔
      ∃ u : Fin n → ℕ, ∑ s ∈ 𝒮, (∏ j ∈ s, u j) ^ 2 = m := by
  constructor
  · rintro ⟨x, hx⟩
    rw [eval_monomialSquareForm] at hx
    refine ⟨fun j => (x j).natAbs, ?_⟩
    have hcast : ((∑ s ∈ 𝒮, (∏ j ∈ s, (x j).natAbs) ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
      rw [← hx]
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_prod]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact Int.natAbs_sq (x j)
    exact Nat.cast_injective hcast
  · rintro ⟨u, hu⟩
    refine ⟨fun j => (u j : ℤ), ?_⟩
    rw [eval_monomialSquareForm]
    exact_mod_cast hu

/-! ## Section 3: One-Shot Fingerprint Compression to `2^k` Variables -/

/-- **One-Shot Fingerprint Compression** (formalizing Lemma 2.2 of `arXiv:2611.03057v1`):
Every `k`-monomial square form `F ∈ MvPolynomial (Fin n) ℤ` in *any* number `n` of variables
admits a `k`-monomial square form `F' ∈ MvPolynomial (Fin (2 ^ k)) ℤ` with the exact same
represented-integer predicate (`∀ m, Represents F m ↔ Represents F' m`). -/
theorem exists_compressed_form_fin_2_pow_proof {n k : ℕ} {F : MvPolynomial (Fin n) ℤ}
    (hF : IsKMonomialSquareForm k F) :
    ∃ F' : MvPolynomial (Fin (2 ^ k)) ℤ,
      IsKMonomialSquareForm k F' ∧ (∀ m : ℕ, Represents F m ↔ Represents F' m) := by
  classical
  rcases hF with ⟨𝒮, hne, hcard, rfl⟩
  let eS : Fin k ≃ {s // s ∈ 𝒮} :=
    Fintype.equivOfCardEq (by simp [hcard])
  let S_fn : Fin k → Finset (Fin n) := fun i => (eS i).1
  have hS_inj : Function.Injective S_fn := by
    intro i₁ i₂ h
    apply eS.injective
    exact Subtype.ext h
  have hS_ne : ∀ i : Fin k, (S_fn i).Nonempty := fun i => hne (eS i).1 (eS i).2
  have h𝒮_eq : 𝒮 = Finset.univ.image S_fn := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hs
      exact ⟨eS.symm ⟨s, hs⟩, by simp [S_fn]⟩
    · rintro ⟨i, rfl⟩
      exact (eS i).2
  let φ : Finset (Fin k) ≃ Fin (2 ^ k) :=
    Fintype.equivOfCardEq (by simp)
  let fp : Fin n → Finset (Fin k) :=
    fun j => Finset.univ.filter (fun i : Fin k => j ∈ S_fn i)
  let code : Fin n → Fin (2 ^ k) := fun j => φ (fp j)
  let T_fn : Fin k → Finset (Fin (2 ^ k)) := fun i => (S_fn i).image code
  have h_mem_fp : ∀ (j : Fin n) (i : Fin k), i ∈ fp j ↔ j ∈ S_fn i := by
    intro j i
    simp [fp]
  have h_mem_T : ∀ (i : Fin k) (q : Fin (2 ^ k)),
      q ∈ T_fn i ↔ (i ∈ φ.symm q ∧ ∃ j : Fin n, code j = q) := by
    intro i q
    simp only [T_fn, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, j, rfl⟩
      simp only [code, Equiv.symm_apply_apply]
      exact (h_mem_fp j i).mpr hj
    · rintro ⟨hi, j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      simp only [code, Equiv.symm_apply_apply] at hi
      exact (h_mem_fp j i).mp hi
  have hT_inj : Function.Injective T_fn := by
    intro i₁ i₂ hT
    apply hS_inj
    ext j
    have h1 : code j ∈ T_fn i₁ ↔ j ∈ S_fn i₁ := by
      rw [h_mem_T]
      simp [code, h_mem_fp]
    have h2 : code j ∈ T_fn i₂ ↔ j ∈ S_fn i₂ := by
      rw [h_mem_T]
      simp [code, h_mem_fp]
    rw [← h1, hT, h2]
  let 𝒯 : Finset (Finset (Fin (2 ^ k))) := Finset.univ.image T_fn
  have h𝒯_card : 𝒯.card = k := by
    rw [Finset.card_image_of_injective _ hT_inj, Finset.card_fin]
  have h𝒯_ne : ∀ t ∈ 𝒯, t.Nonempty := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
    exact (hS_ne i).image code
  refine ⟨monomialSquareForm 𝒯, ⟨𝒯, h𝒯_ne, h𝒯_card, rfl⟩, ?_⟩
  intro m
  rw [represents_monomialSquareForm_iff_nat, represents_monomialSquareForm_iff_nat]
  have h_sum_S : ∀ u : Fin n → ℕ,
      ∑ s ∈ 𝒮, (∏ j ∈ s, u j) ^ 2 = ∑ i : Fin k, (∏ j ∈ S_fn i, u j) ^ 2 := by
    intro u
    rw [h𝒮_eq, Finset.sum_image (fun i₁ _ i₂ _ h => hS_inj h)]
  have h_sum_T : ∀ v : Fin (2 ^ k) → ℕ,
      ∑ t ∈ 𝒯, (∏ q ∈ t, v q) ^ 2 = ∑ i : Fin k, (∏ q ∈ T_fn i, v q) ^ 2 := by
    intro v
    rw [Finset.sum_image (fun i₁ _ i₂ _ h => hT_inj h)]
  constructor
  · rintro ⟨u, hu⟩
    rw [h_sum_S] at hu
    let v : Fin (2 ^ k) → ℕ :=
      fun q => ∏ j ∈ Finset.univ.filter (fun j : Fin n => code j = q), u j
    refine ⟨v, ?_⟩
    rw [h_sum_T, ← hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    -- Partition `S_fn i` into fibers of `code` over `T_fn i = (S_fn i).image code`
    have h_fib : ∀ q ∈ T_fn i,
        Finset.univ.filter (fun j : Fin n => code j = q) =
          (S_fn i).filter (fun j : Fin n => code j = q) := by
      intro q hq
      have hi : i ∈ φ.symm q := ((h_mem_T i q).mp hq).1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hjq
        refine ⟨?_, hjq⟩
        rw [← hjq] at hi
        simp only [code, Equiv.symm_apply_apply] at hi
        exact (h_mem_fp j i).mp hi
      · exact fun h => h.2
    calc
      ∏ q ∈ T_fn i, v q
          = ∏ q ∈ (S_fn i).image code, ∏ j ∈ (S_fn i).filter (fun j => code j = q), u j := by
              refine Finset.prod_congr rfl fun q hq => ?_
              simp only [v]
              rw [h_fib q hq]
      _ = ∏ j ∈ S_fn i, u j := by
              exact Finset.prod_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem code hj) u
  · rintro ⟨v, hv⟩
    rw [h_sum_T] at hv
    let u : Fin n → ℕ := fun j =>
      if ∀ j' : Fin n, code j' = code j → j ≤ j' then v (code j) else 1
    refine ⟨u, ?_⟩
    rw [h_sum_S, ← hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    calc
      ∏ j ∈ S_fn i, u j
          = ∏ q ∈ (S_fn i).image code, ∏ j ∈ (S_fn i).filter (fun j => code j = q), u j := by
              exact (Finset.prod_fiberwise_of_maps_to
                (fun j hj => Finset.mem_image_of_mem code hj) u).symm
      _ = ∏ q ∈ T_fn i, v q := by
              refine Finset.prod_congr rfl fun q hq => ?_
              rcases ((h_mem_T i q).mp hq).2 with ⟨j₁, hj₁⟩
              let fib : Finset (Fin n) := Finset.univ.filter (fun j => code j = q)
              have hfib_ne : fib.Nonempty := ⟨j₁, by simp [fib, hj₁]⟩
              let j₀ : Fin n := fib.min' hfib_ne
              have hj₀_fib : j₀ ∈ fib := Finset.min'_mem fib hfib_ne
              have hj₀_code : code j₀ = q := (Finset.mem_filter.mp hj₀_fib).2
              have hj₀_mem : j₀ ∈ (S_fn i).filter (fun j => code j = q) := by
                rw [Finset.mem_filter]
                refine ⟨?_, hj₀_code⟩
                have hi : i ∈ φ.symm q := ((h_mem_T i q).mp hq).1
                rw [← hj₀_code] at hi
                simp only [code, Equiv.symm_apply_apply] at hi
                exact (h_mem_fp j₀ i).mp hi
              rw [Finset.prod_eq_single j₀]
              · have hj₀_min : ∀ j' : Fin n, code j' = code j₀ → j₀ ≤ j' := by
                  intro j' hj'
                  apply Finset.min'_le fib j'
                  simp [fib, hj', hj₀_code]
                dsimp only [u]
                split_ifs
                exact congrArg v hj₀_code
              · intro j hj hj_ne
                have hj_code : code j = q := (Finset.mem_filter.mp hj).2
                have h_not_min : ¬ (∀ j' : Fin n, code j' = code j → j ≤ j') := by
                  intro hmin
                  have h1 : j ≤ j₀ := hmin j₀ (hj₀_code.trans hj_code.symm)
                  have h2 : j₀ ≤ j := Finset.min'_le fib j (by simp [fib, hj_code])
                  exact hj_ne (le_antisymm h1 h2)
                dsimp only [u]
                split_ifs
                rfl
              · intro h_not
                exact absurd hj₀_mem h_not

end TruthMines.Results.MonomialSquareForms

/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.GoodTypes
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Find

/-!
# Pareto Envy-Cycle Elimination and Minimal-Type Extension on Multiplicity Matrices

This module develops envy-cycle elimination directly on type-count allocations `x : ι → Fin t → ℕ`
and proves the universally-minimal-type extension theorem used when one good type is dominated by
all active types:

- `IsTypeCountAlloc.comp_perm` and `IsTypeCountEFX0.comp_perm_of_le`: reassigning rows along any
  Pareto-improving `σ : Equiv.Perm ι` preserves inventory column sums and `IsTypeCountEFX0`.
- `exists_typeCount_pareto_unenvied`: maximizing social welfare `∑ i, typeVal (w i) (x (σ i))` over
  Pareto-dominating permutations produces an unenvied agent `s : ι` without requiring tie-freeness.
- `isTypeCountEFX0_add_unenvied` and `exists_typeCount_efx0_add_min_type`: iteratively rotating to
  an unenvied agent and adding copies of a type `c` that is universally at most every active type
  preserves `IsTypeCountAlloc` and `IsTypeCountEFX0` for arbitrary multiplicity `q : ℕ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section TypeEnvyCycle

theorem IsTypeCountAlloc.comp_perm {ι : Type*} [Fintype ι] {t : ℕ}
    {m : Fin t → ℕ} {x : ι → Fin t → ℕ}
    (hx : IsTypeCountAlloc m x) (σ : Equiv.Perm ι) :
    IsTypeCountAlloc m (fun i => x (σ i)) := by
  intro k
  rw [Equiv.sum_comp σ (fun i => x i k)]
  exact hx k

theorem IsTypeCountEFX0.comp_perm_of_le {ι : Type*} {t : ℕ}
    {w : ι → Fin t → ℤ} {x : ι → Fin t → ℕ}
    (hefx : IsTypeCountEFX0 w x) (σ : Equiv.Perm ι)
    (hle : ∀ i : ι, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i))) :
    IsTypeCountEFX0 w (fun i => x (σ i)) := by
  intro i j k hxk
  exact le_trans (hefx i (σ j) k hxk) (hle i)

/-- **Pareto-Dominating Envy-Cycle Elimination on Type-Count Matrices**:
For any finite nonempty agent set `ι`, valuation matrix `w : ι → Fin t → ℤ`, and count matrix
`x : ι → Fin t → ℕ`, there exists a permutation `σ : Equiv.Perm ι` and an unenvied agent `s : ι`
such that every agent `i` weakly prefers `x (σ i)` to `x i` and no agent envies `x (σ s)`. -/
theorem exists_typeCount_pareto_unenvied {ι : Type*} [Fintype ι] [Nonempty ι] {t : ℕ}
    (w : ι → Fin t → ℤ) (x : ι → Fin t → ℕ) :
    ∃ (σ : Equiv.Perm ι) (s : ι),
      (∀ i : ι, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i))) ∧
        (∀ i : ι, typeVal (w i) (x (σ s)) ≤ typeVal (w i) (x (σ i))) := by
  let P : Finset (Equiv.Perm ι) :=
    Finset.univ.filter (fun σ => ∀ i : ι, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i)))
  have hP_ne : P.Nonempty :=
    ⟨Equiv.refl ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => le_refl _⟩⟩
  let W : Equiv.Perm ι → ℤ := fun σ => ∑ i : ι, typeVal (w i) (x (σ i))
  rcases Finset.exists_max_image P W hP_ne with ⟨σ, hσP, hσmax⟩
  have hσ_le : ∀ i : ι, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i)) :=
    (Finset.mem_filter.mp hσP).2
  by_cases hex_s : ∃ s : ι, ∀ i : ι, typeVal (w i) (x (σ s)) ≤ typeVal (w i) (x (σ i))
  · rcases hex_s with ⟨s, hs⟩
    exact ⟨σ, s, hσ_le, hs⟩
  · exfalso
    push Not at hex_s
    choose f hf using hex_s
    let i₀ : ι := Classical.arbitrary ι
    have hex_per : ∃ L : ℕ, 1 ≤ L ∧ ∃ u : ι, f^[L] u = u := by
      have hnot_inj : ¬ Function.Injective (fun k : Fin (Fintype.card ι + 1) => f^[k.val] i₀) := by
        intro hinj
        have hle := Fintype.card_le_of_injective _ hinj
        simp at hle
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨a, b, hEq, hab⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · refine ⟨b.val - a.val, by omega, f^[a.val] i₀, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hEq]
      · refine ⟨a.val - b.val, by omega, f^[b.val] i₀, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hEq]
    let L : ℕ := Nat.find hex_per
    have hL_spec := Nat.find_spec hex_per
    have hL_pos : 1 ≤ L := hL_spec.1
    rcases hL_spec.2 with ⟨u, hu⟩
    have hiter_inj : ∀ {p q : ℕ}, p < L → q < L → f^[p] u = f^[q] u → p = q := by
      intro p q hp hq hpq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hper' : f^[L - q + p] u = u := by
          calc
            f^[L - q + p] u = f^[L - q] (f^[p] u) := Function.iterate_add_apply f (L - q) p u
            _ = f^[L - q] (f^[q] u) := by rw [hpq]
            _ = f^[L - q + q] u := (Function.iterate_add_apply f (L - q) q u).symm
            _ = f^[L] u := by rw [Nat.sub_add_cancel (le_of_lt hq)]
            _ = u := hu
        have hltL : L - q + p < L := by omega
        exact Nat.find_min hex_per hltL ⟨by omega, u, hper'⟩
      · have hper' : f^[L - p + q] u = u := by
          calc
            f^[L - p + q] u = f^[L - p] (f^[q] u) := Function.iterate_add_apply f (L - p) q u
            _ = f^[L - p] (f^[p] u) := by rw [hpq]
            _ = f^[L - p + p] u := (Function.iterate_add_apply f (L - p) p u).symm
            _ = f^[L] u := by rw [Nat.sub_add_cancel (le_of_lt hp)]
            _ = u := hu
        have hltL : L - p + q < L := by omega
        exact Nat.find_min hex_per hltL ⟨by omega, u, hper'⟩
    let C : Finset ι := (Finset.range L).image (fun k => f^[k] u)
    have hf_maps : ∀ z ∈ C, f z ∈ C := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk_r, rfl⟩
      have hk : k < L := Finset.mem_range.mp hk_r
      by_cases hk1 : k + 1 < L
      · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk1, ?_⟩
        exact Function.iterate_succ_apply' f k u
      · have hkeq : k + 1 = L := by omega
        refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        calc
          f^[0] u = u := rfl
          _ = f^[L] u := hu.symm
          _ = f^[k + 1] u := by rw [hkeq]
          _ = f (f^[k] u) := Function.iterate_succ_apply' f k u
    have hf_inj_C : ∀ {z₁ z₂ : ι}, z₁ ∈ C → z₂ ∈ C → f z₁ = f z₂ → z₁ = z₂ := by
      intro z₁ z₂ hz₁ hz₂ hfz
      rcases Finset.mem_image.mp hz₁ with ⟨p, hp_r, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨q, hq_r, rfl⟩
      have hp : p < L := Finset.mem_range.mp hp_r
      have hq : q < L := Finset.mem_range.mp hq_r
      have hp1 : f^[p + 1] u = f (f^[p] u) := Function.iterate_succ_apply' f p u
      have hq1 : f^[q + 1] u = f (f^[q] u) := Function.iterate_succ_apply' f q u
      by_cases hpL : p + 1 < L <;> by_cases hqL : q + 1 < L
      · have heq := hiter_inj hpL hqL (by rw [hp1, hq1, hfz])
        have hpq : p = q := by omega
        rw [hpq]
      · have hqe : q + 1 = L := by omega
        have h0 : f^[p + 1] u = f^[0] u := by
          rw [hp1, hfz, ← hq1, hqe, hu]
          rfl
        have heq := hiter_inj hpL (by omega) h0
        omega
      · have hpe : p + 1 = L := by omega
        have h0 : f^[0] u = f^[q + 1] u := by
          calc
            f^[0] u = u := rfl
            _ = f^[L] u := hu.symm
            _ = f^[p + 1] u := by rw [hpe]
            _ = f (f^[p] u) := hp1
            _ = f (f^[q] u) := hfz
            _ = f^[q + 1] u := hq1.symm
        have heq := hiter_inj (by omega) hqL h0
        omega
      · have hpq_eq : p = q := by omega
        rw [hpq_eq]
    let φ : ι → ι := fun y => if y ∈ C then f y else y
    have hφ_inj : Function.Injective φ := by
      intro y₁ y₂ hy
      by_cases h₁ : y₁ ∈ C <;> by_cases h₂ : y₂ ∈ C
      · simp only [φ, h₁, h₂, ↓reduceIte] at hy
        exact hf_inj_C h₁ h₂ hy
      · simp only [φ, h₁, h₂, ↓reduceIte] at hy
        exact False.elim (h₂ (hy ▸ hf_maps y₁ h₁))
      · simp only [φ, h₁, h₂, ↓reduceIte] at hy
        exact False.elim (h₁ (hy.symm ▸ hf_maps y₂ h₂))
      · simp only [φ, h₁, h₂, ↓reduceIte] at hy
        exact hy
    let eφ : Equiv.Perm ι := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
    let τ : Equiv.Perm ι := eφ.symm
    have hτ_le : ∀ a : ι, typeVal (w a) (x (σ a)) ≤ typeVal (w a) (x (σ (τ a))) := by
      intro a
      have heφ : φ (τ a) = a := eφ.apply_symm_apply a
      by_cases haC : τ a ∈ C
      · simp only [φ, haC, ↓reduceIte] at heφ
        have hlt := hf (τ a)
        rw [heφ] at hlt
        exact le_of_lt hlt
      · simp only [φ, haC, ↓reduceIte] at heφ
        rw [heφ]
    have huC : u ∈ C :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hτ_fu : τ (f u) = u := by
      apply eφ.injective
      have h1 : eφ (τ (f u)) = f u := eφ.apply_symm_apply (f u)
      have h2 : eφ u = f u := by simp [eφ, φ, huC]
      exact h1.trans h2.symm
    have hτ_strict : typeVal (w (f u)) (x (σ (f u))) < typeVal (w (f u)) (x (σ (τ (f u)))) := by
      rw [hτ_fu]
      exact hf u
    let σ' : Equiv.Perm ι := τ.trans σ
    have hσ'P : σ' ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => le_trans (hσ_le i) (hτ_le i)⟩
    have hW_lt : W σ < W σ' :=
      Finset.sum_lt_sum (fun i _ => hτ_le i) ⟨f u, Finset.mem_univ _, hτ_strict⟩
    exact not_lt_of_ge (hσmax σ' hσ'P) hW_lt

/-- Adding one copy of type `c` to an unenvied agent `s` preserves `IsTypeCountEFX0` whenever
`w` is nonnegative and `w i c ≤ w i k` for every agent `i` and every type `k` present in `x s`. -/
theorem isTypeCountEFX0_add_unenvied {ι : Type*} [DecidableEq ι] {t : ℕ}
    {w : ι → Fin t → ℤ} (hw : IsNonnegTypeProfile w)
    {x : ι → Fin t → ℕ} (hefx : IsTypeCountEFX0 w x)
    {s : ι} (hunenv : ∀ i : ι, typeVal (w i) (x s) ≤ typeVal (w i) (x i))
    (c : Fin t) (hsmall : ∀ i : ι, ∀ k : Fin t, 1 ≤ x s k → w i c ≤ w i k) :
    IsTypeCountEFX0 w (fun i k => x i k + if i = s ∧ k = c then 1 else 0) := by
  let x' : ι → Fin t → ℕ := fun i k => x i k + if i = s ∧ k = c then 1 else 0
  have hx'_other : ∀ {j : ι}, j ≠ s → x' j = x j := by
    intro j hjs
    funext k
    simp [x', hjs]
  have hx'_s_val : ∀ i : ι, typeVal (w i) (x' s) = typeVal (w i) (x s) + w i c := by
    intro i
    change typeVal (w i) (fun k => x s k + if s = s ∧ k = c then 1 else 0) = _
    rw [typeVal_add]
    congr 1
    unfold typeVal
    simp
  have hx'_ge : ∀ (i l : ι), typeVal (w i) (x l) ≤ typeVal (w i) (x' l) := by
    intro i l
    by_cases hls : l = s
    · subst hls
      rw [hx'_s_val i]
      linarith [hw i c]
    · rw [hx'_other hls]
  intro i j k hxk
  change typeVal (w i) (x' j) - w i k ≤ typeVal (w i) (x' i)
  by_cases hjs : j = s
  · subst hjs
    rw [hx'_s_val i]
    have hi_ge : typeVal (w i) (x j) ≤ typeVal (w i) (x i) := hunenv i
    have hi_own : typeVal (w i) (x i) ≤ typeVal (w i) (x' i) := hx'_ge i i
    by_cases hkc : k = c
    · subst hkc
      linarith
    · have h1 : 1 ≤ x j k := by
        change 1 ≤ x j k + (if j = j ∧ k = c then 1 else 0) at hxk
        simp [hkc] at hxk
        exact hxk
      have h2 := hsmall i k h1
      linarith
  · change 1 ≤ x' j k at hxk
    rw [hx'_other hjs] at hxk ⊢
    exact le_trans (hefx i j k hxk) (hx'_ge i i)

/-- **Universally-Minimal-Type Extension Theorem**:
Given an `IsTypeCountEFX0` allocation `x₀` of `m₀` under a nonnegative profile `w`, if type `c` is
universally at most every type that can appear (`∀ i k, m₀ k ≠ 0 → w i c ≤ w i k`), then adding any
number `q : ℕ` of copies of type `c` to the inventory still admits a complete `IsTypeCountEFX0`
allocation. -/
theorem exists_typeCount_efx0_add_min_type {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {t : ℕ} {w : ι → Fin t → ℤ} (hw : IsNonnegTypeProfile w)
    {m₀ : Fin t → ℕ} {x₀ : ι → Fin t → ℕ}
    (halloc₀ : IsTypeCountAlloc m₀ x₀) (hefx₀ : IsTypeCountEFX0 w x₀)
    (c : Fin t) (hmin : ∀ i : ι, ∀ k : Fin t, m₀ k ≠ 0 → w i c ≤ w i k) (q : ℕ) :
    ∃ x : ι → Fin t → ℕ,
      IsTypeCountAlloc (fun k => m₀ k + if k = c then q else 0) x ∧ IsTypeCountEFX0 w x := by
  induction q with
  | zero =>
    refine ⟨x₀, ?_, hefx₀⟩
    intro k
    simp [halloc₀ k]
  | succ q ih =>
    rcases ih with ⟨x, hxalloc, hxefx⟩
    rcases exists_typeCount_pareto_unenvied w x with ⟨σ, s, hσ_le, hs_unenv⟩
    let y : ι → Fin t → ℕ := fun i => x (σ i)
    have hyalloc : IsTypeCountAlloc (fun k => m₀ k + if k = c then q else 0) y :=
      hxalloc.comp_perm σ
    have hyefx : IsTypeCountEFX0 w y := hxefx.comp_perm_of_le σ hσ_le
    let y' : ι → Fin t → ℕ := fun i k => y i k + if i = s ∧ k = c then 1 else 0
    refine ⟨y', ?_, ?_⟩
    · intro k
      dsimp [y']
      rw [Finset.sum_add_distrib, hyalloc k]
      by_cases hkc : k = c
      · subst hkc
        simp
        omega
      · simp [hkc]
    · refine isTypeCountEFX0_add_unenvied hw hyefx hs_unenv c ?_
      intro i k hyk
      by_cases hkc : k = c
      · subst hkc; exact le_refl _
      · have hmk : m₀ k ≠ 0 := by
          have hsum := hyalloc k
          simp only [hkc, ↓reduceIte, add_zero] at hsum
          have hle : y s k ≤ ∑ l : ι, y l k :=
            Finset.single_le_sum (f := fun l : ι => y l k)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
          omega
        exact hmin i k hmk

end TypeEnvyCycle

end TruthMines.AdditiveEFX

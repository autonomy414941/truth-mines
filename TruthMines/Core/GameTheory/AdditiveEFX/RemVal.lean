module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import TruthMines.Core.GameTheory.AdditiveEFX.Basic

/-!
# Max-After-One-Removal Valuation (`remVal`) for Additive `EFX₀`

This module develops the bundle-level removal operator `remVal u S = max_{g ∈ S} v_u(S \ {g})`
used in the three-agent complete `EFX₀` existence proof:

- `remVal u S`: maximum additive bundle value remaining after deleting one good from `S` (`0` when
  `S = ∅`).
- `exists_mem_remVal_eq`: attainment of `remVal u S` at a minimum-value good `g ∈ S` for nonempty
  `S`.
- `isEFX0_iff_remVal_le`: characterizes `IsEFX0 v X` for nonnegative additive profiles as
  `∀ i j, remVal (v i) (X j) ≤ bundleVal (v i) (X i)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.Core.GameTheory.AdditiveEFX

section RemVal

variable {G : Type*} [DecidableEq G]

/-- Maximum bundle valuation remaining after removing one item from `S` (`0` when `S = ∅`). -/
noncomputable def remVal (u : G → ℝ) (S : Finset G) : ℝ :=
  if h : S.Nonempty then (S.image (fun g => bundleVal u (S.erase g))).max' (h.image _) else 0

@[simp]
theorem remVal_empty (u : G → ℝ) : remVal u (∅ : Finset G) = 0 := by
  simp [remVal]

theorem bundleVal_erase_add (u : G → ℝ) {S : Finset G} {g : G} (hg : g ∈ S) :
    bundleVal u (S.erase g) + u g = bundleVal u S := by
  have h := bundleVal_insert u (Finset.notMem_erase g S)
  rw [Finset.insert_erase hg] at h
  linarith

theorem bundleVal_union_of_disjoint (u : G → ℝ) {A B : Finset G} (h : Disjoint A B) :
    bundleVal u (A ∪ B) = bundleVal u A + bundleVal u B :=
  Finset.sum_union h

@[simp]
theorem remVal_singleton (u : G → ℝ) (g : G) : remVal u ({g} : Finset G) = 0 := by
  have hne : ({g} : Finset G).Nonempty := Finset.singleton_nonempty g
  simp [remVal, hne, bundleVal]

theorem bundleVal_erase_le_remVal (u : G → ℝ) {S : Finset G} {g : G} (hg : g ∈ S) :
    bundleVal u (S.erase g) ≤ remVal u S := by
  have hne : S.Nonempty := ⟨g, hg⟩
  simp only [remVal, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun x => bundleVal u (S.erase x)) hg)

theorem exists_mem_remVal_eq (u : G → ℝ) {S : Finset G} (h : S.Nonempty) :
    ∃ g ∈ S, bundleVal u (S.erase g) = remVal u S ∧
      remVal u S + u g = bundleVal u S ∧ ∀ x ∈ S, u g ≤ u x := by
  have himg : (S.image (fun g => bundleVal u (S.erase g))).Nonempty := h.image _
  have hmem := Finset.max'_mem (S.image (fun g => bundleVal u (S.erase g))) himg
  rcases Finset.mem_image.mp hmem with ⟨g, hgS, hgEq⟩
  have hrem : bundleVal u (S.erase g) = remVal u S := by
    simpa only [remVal, h, ↓reduceDIte] using hgEq
  refine ⟨g, hgS, hrem, ?_, ?_⟩
  · rw [← hrem]
    exact bundleVal_erase_add u hgS
  · intro x hxS
    have hle : bundleVal u (S.erase x) ≤ remVal u S := bundleVal_erase_le_remVal u hxS
    have h1 := bundleVal_erase_add u hgS
    have h2 := bundleVal_erase_add u hxS
    linarith

theorem remVal_nonneg {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) (S : Finset G) :
    0 ≤ remVal u S := by
  by_cases h : S.Nonempty
  · rcases h with ⟨g, hg⟩
    exact le_trans (Finset.sum_nonneg fun x _ => hu x) (bundleVal_erase_le_remVal u hg)
  · simp [remVal, h]

theorem remVal_le_bundleVal {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) (S : Finset G) :
    remVal u S ≤ bundleVal u S := by
  by_cases h : S.Nonempty
  · rcases exists_mem_remVal_eq u h with ⟨g, hgS, _, hsum, _⟩
    have hg0 : 0 ≤ u g := hu g
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [bundleVal]

theorem remVal_le_iff {u : G → ℝ} {S : Finset G} {b : ℝ} (hb : 0 ≤ b) :
    remVal u S ≤ b ↔ ∀ g ∈ S, bundleVal u (S.erase g) ≤ b := by
  constructor
  · intro hle g hg
    exact le_trans (bundleVal_erase_le_remVal u hg) hle
  · intro hall
    by_cases h : S.Nonempty
    · rcases exists_mem_remVal_eq u h with ⟨g, hgS, hEq, _, _⟩
      rw [← hEq]
      exact hall g hgS
    · simp [remVal, h, hb]

theorem isEFX0_iff_remVal_le {ι : Type*} {v : ι → G → ℝ} (hv : IsNonnegProfile v)
    (X : ι → Finset G) :
    IsEFX0 v X ↔ ∀ i j : ι, remVal (v i) (X j) ≤ bundleVal (v i) (X i) := by
  constructor
  · intro h i j
    have hb : 0 ≤ bundleVal (v i) (X i) := Finset.sum_nonneg fun x _ => hv i x
    exact (remVal_le_iff hb).mpr (h i j)
  · intro h i j g hg
    have hb : 0 ≤ bundleVal (v i) (X i) := Finset.sum_nonneg fun x _ => hv i x
    exact (remVal_le_iff hb).mp (h i j) g hg

end RemVal

end TruthMines.Core.GameTheory.AdditiveEFX

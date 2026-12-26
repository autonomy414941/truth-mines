module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import TruthMines.Core.GameTheory.AdditiveEFX.NonDegenerate
public import TruthMines.Core.GameTheory.AdditiveEFX.SeededPR2

/-!
# Complete Strong `EFX₀` Allocations for Three Additive Agents

This module formalizes complete `IsEFX0` existence for three agents (`Fin 3`) on any finite good
subset `H : Finset G` (Chaudhury–Garg–Mehlhorn, *JACM* 2024; Akrami–Alon–Chaudhury–Garg–Mehlhorn–Mehta,
*Operations Research* 2024/2025, `arXiv:2205.07638v2` Section 4.1):

- `exists_min_subset_gt`: minimal-cardinality trimming lemma producing `Z ⊆ U` with
  `t < bundleVal u Z` and `remVal u Z ≤ t` (and `(U \ Z).Nonempty` whenever `t < remVal u U`).
- `exists_pr3_efx_partition`: 3-bundle Plaut–Roughgarden potential maximization for a single
  strictly positive, subset-sum tie-free valuation `u`.
- `exists_bundle_efx0_three_agents_pos_nondeg`: complete 3-agent `IsEFX0` partition of any
  `H : Finset G` under strictly positive, subset-sum tie-free valuations.
- `exists_complete_efx0_three_agents_real` and `exists_complete_efx0_three_agents_int`:
  unconditional complete 3-agent `IsEFX0` existence over `ℝ` and `ℤ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.Core.GameTheory.AdditiveEFX

section MinTrimAndPR3

variable {G : Type*} [DecidableEq G]

/-- Minimal-cardinality trimming lemma: whenever `0 ≤ t < bundleVal u U`, choosing a minimum-size
subset `Z ⊆ U` with `t < bundleVal u Z` guarantees `Z.Nonempty` and `remVal u Z ≤ t`; moreover,
if `t < remVal u U`, then `Z` is a strict subset of `U` (`(U \ Z).Nonempty`). -/
theorem exists_min_subset_gt (u : G → ℝ) {U : Finset G} {t : ℝ}
    (ht : 0 ≤ t) (hgt : t < bundleVal u U) :
    ∃ Z : Finset G,
      Z ⊆ U ∧ Z.Nonempty ∧ t < bundleVal u Z ∧ remVal u Z ≤ t ∧
      (t < remVal u U → (U \ Z).Nonempty) := by
  let cands : Finset (Finset G) := U.powerset.filter (fun P => t < bundleVal u P)
  have hU_mem : U ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hgt⟩
  rcases Finset.exists_min_image cands Finset.card ⟨U, hU_mem⟩ with ⟨Z, hZ_mem, hZ_min⟩
  have hZ_sub : Z ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ_mem).1
  have hZ_gt : t < bundleVal u Z := (Finset.mem_filter.mp hZ_mem).2
  have hZ_ne : Z.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hZ_gt
    have h0 : bundleVal u (∅ : Finset G) = 0 := by simp [bundleVal]
    rw [h0] at hZ_gt
    linarith
  have hZ_rem : remVal u Z ≤ t := by
    rw [remVal_le_iff ht]
    intro g hg
    by_contra hnot
    push Not at hnot
    have her_mem : Z.erase g ∈ cands :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (subset_trans (Finset.erase_subset g Z) hZ_sub), hnot⟩
    have hcard_le : Z.card ≤ (Z.erase g).card := hZ_min (Z.erase g) her_mem
    have hcard_lt : (Z.erase g).card < Z.card := Finset.card_erase_lt_of_mem hg
    omega
  refine ⟨Z, hZ_sub, hZ_ne, hZ_gt, hZ_rem, ?_⟩
  intro hremU
  rcases exists_mem_remVal_eq u (hZ_ne.mono hZ_sub) with ⟨g₀, hg₀U, hrem₀, _, _⟩
  have her_mem : U.erase g₀ ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset g₀ U), ?_⟩
    rw [hrem₀]
    exact hremU
  have hZ_le : Z.card ≤ (U.erase g₀).card := hZ_min (U.erase g₀) her_mem
  have her_lt : (U.erase g₀).card < U.card := Finset.card_erase_lt_of_mem hg₀U
  have hZ_lt : Z.card < U.card := lt_of_le_of_lt hZ_le her_lt
  by_contra hno
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hno
  have hEq : Z = U := Finset.Subset.antisymm hZ_sub hno
  rw [hEq] at hZ_lt
  exact lt_irrefl _ hZ_lt

/-- Finite family of all 3-bundle partitions of `H`. -/
noncomputable def allPartitions3 (H : Finset G) : Finset (Fin 3 → Finset G) :=
  (Fintype.piFinset (fun _ : Fin 3 => H.powerset)).filter (IsBundleAllocation H)

theorem mem_allPartitions3 {H : Finset G} {X : Fin 3 → Finset G} :
    X ∈ allPartitions3 H ↔ IsBundleAllocation H X := by
  simp only [allPartitions3, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  rw [← h.2]
  exact Finset.subset_biUnion_of_mem X (Finset.mem_univ i)

/-- Minimum bundle value across a 3-partition for valuation `u`. -/
def minVal3 (u : G → ℝ) (X : Fin 3 → Finset G) : ℝ :=
  min (bundleVal u (X 0)) (min (bundleVal u (X 1)) (bundleVal u (X 2)))

omit [DecidableEq G] in
theorem minVal3_le (u : G → ℝ) (X : Fin 3 → Finset G) (i : Fin 3) :
    minVal3 u X ≤ bundleVal u (X i) := by
  match i with
  | ⟨0, _⟩ => exact min_le_left _ _
  | ⟨1, _⟩ => exact le_trans (min_le_right _ _) (min_le_left _ _)
  | ⟨2, _⟩ => exact le_trans (min_le_right _ _) (min_le_right _ _)

omit [DecidableEq G] in
theorem lt_minVal3_iff {u : G → ℝ} {X : Fin 3 → Finset G} {c : ℝ} :
    c < minVal3 u X ↔ ∀ i : Fin 3, c < bundleVal u (X i) := by
  simp only [minVal3, lt_min_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

omit [DecidableEq G] in
theorem exists_eq_minVal3 (u : G → ℝ) (X : Fin 3 → Finset G) :
    ∃ ℓ : Fin 3, bundleVal u (X ℓ) = minVal3 u X := by
  by_cases h01 : bundleVal u (X 0) ≤ min (bundleVal u (X 1)) (bundleVal u (X 2))
  · exact ⟨0, (min_eq_left h01).symm⟩
  · push Not at h01
    have hr : minVal3 u X = min (bundleVal u (X 1)) (bundleVal u (X 2)) :=
      min_eq_right (le_of_lt h01)
    by_cases h12 : bundleVal u (X 1) ≤ bundleVal u (X 2)
    · exact ⟨1, by rw [hr, min_eq_left h12]⟩
    · push Not at h12
      exact ⟨2, by rw [hr, min_eq_right (le_of_lt h12)]⟩

end MinTrimAndPR3

section PR3Lemma

variable {G : Type*} [DecidableEq G]

/-- Moving one item `g ∈ X b` to `X ℓ` (`ℓ ≠ b`) preserves `IsBundleAllocation H`. -/
theorem isBundleAllocation_transfer {H : Finset G} {X : Fin 3 → Finset G}
    (hX : IsBundleAllocation H X) {b ℓ : Fin 3} (hbℓ : b ≠ ℓ) {g : G} (hg : g ∈ X b) :
    IsBundleAllocation H (fun k => if k = b then (X b).erase g else if k = ℓ then insert g (X ℓ) else X k) := by
  let X' : Fin 3 → Finset G :=
    fun k => if k = b then (X b).erase g else if k = ℓ then insert g (X ℓ) else X k
  have hg_not : ∀ k : Fin 3, k ≠ b → g ∉ X k :=
    fun k hkb => Finset.disjoint_left.mp (hX.1 b k hkb.symm) hg
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    dsimp [X'] at hxi hxj
    by_cases hib : i = b
    · subst hib
      simp only [↓reduceIte, Finset.mem_erase] at hxi
      have hjb : j ≠ i := hij.symm
      by_cases hjℓ : j = ℓ
      · subst hjℓ
        simp only [hjb, ↓reduceIte, Finset.mem_insert] at hxj
        rcases hxj with rfl | hxj'
        · exact hxi.1 rfl
        · exact Finset.disjoint_left.mp (hX.1 i j hij) hxi.2 hxj'
      · simp only [hjb, hjℓ, ↓reduceIte] at hxj
        exact Finset.disjoint_left.mp (hX.1 i j hij) hxi.2 hxj
    · by_cases hiℓ : i = ℓ
      · subst hiℓ
        simp only [hib, ↓reduceIte, Finset.mem_insert] at hxi
        have hji : j ≠ i := hij.symm
        by_cases hjb : j = b
        · subst hjb
          simp only [↓reduceIte, Finset.mem_erase] at hxj
          rcases hxi with rfl | hxi'
          · exact hxj.1 rfl
          · exact Finset.disjoint_left.mp (hX.1 i j hij) hxi' hxj.2
        · simp only [hjb, hji, ↓reduceIte] at hxj
          rcases hxi with rfl | hxi'
          · exact hg_not j hjb hxj
          · exact Finset.disjoint_left.mp (hX.1 i j hij) hxi' hxj
      · simp only [hib, hiℓ, ↓reduceIte] at hxi
        by_cases hjb : j = b
        · subst hjb
          simp only [↓reduceIte, Finset.mem_erase] at hxj
          exact Finset.disjoint_left.mp (hX.1 i j hij) hxi hxj.2
        · by_cases hjℓ : j = ℓ
          · subst hjℓ
            simp only [hjb, ↓reduceIte, Finset.mem_insert] at hxj
            rcases hxj with rfl | hxj'
            · exact hg_not i hib hxi
            · exact Finset.disjoint_left.mp (hX.1 i j hij) hxi hxj'
          · simp only [hjb, hjℓ, ↓reduceIte] at hxj
            exact Finset.disjoint_left.mp (hX.1 i j hij) hxi hxj
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hxk⟩
      rw [← hX.2, Finset.mem_biUnion]
      by_cases hkb : k = b
      · subst hkb
        simp only [↓reduceIte, Finset.mem_erase] at hxk
        exact ⟨k, Finset.mem_univ k, hxk.2⟩
      · by_cases hkℓ : k = ℓ
        · subst hkℓ
          simp only [hkb, ↓reduceIte, Finset.mem_insert] at hxk
          rcases hxk with rfl | hxk'
          · exact ⟨b, Finset.mem_univ b, hg⟩
          · exact ⟨k, Finset.mem_univ k, hxk'⟩
        · simp only [hkb, hkℓ, ↓reduceIte] at hxk
          exact ⟨k, Finset.mem_univ k, hxk⟩
    · intro hxH
      rw [← hX.2, Finset.mem_biUnion] at hxH
      rcases hxH with ⟨k, _, hxk⟩
      by_cases hxb : x = g
      · subst hxb
        refine ⟨ℓ, ?_⟩
        simp [hbℓ.symm]
      · refine ⟨k, ?_⟩
        by_cases hkb : k = b
        · subst hkb
          simp [hxb, hxk]
        · by_cases hkℓ : k = ℓ
          · subst hkℓ
            simp [hkb, hxk]
          · simp [hkb, hkℓ, hxk]

/-- One Plaut–Roughgarden transfer step strictly increases `minVal3 u X` whenever `0 < minVal3 u X`
and `X` is not EFX for `u`. -/
theorem exists_pr3_step_gt {u : G → ℝ} (hu : ∀ g, 0 < u g)
    (hu_nd : ∀ A B : Finset G, A ≠ B → bundleVal u A ≠ bundleVal u B)
    {H : Finset G} {X : Fin 3 → Finset G} (hX : IsBundleAllocation H X)
    (hpos : 0 < minVal3 u X) (hnot : ∃ a b : Fin 3, bundleVal u (X a) < remVal u (X b)) :
    ∃ X' : Fin 3 → Finset G, IsBundleAllocation H X' ∧ minVal3 u X < minVal3 u X' := by
  rcases hnot with ⟨a, b, hab_lt⟩
  rcases exists_eq_minVal3 u X with ⟨ℓ, hℓ_eq⟩
  have hℓ_le_a : bundleVal u (X ℓ) ≤ bundleVal u (X a) := by
    rw [hℓ_eq]
    exact minVal3_le u X a
  have hℓ_lt_rem : bundleVal u (X ℓ) < remVal u (X b) := lt_of_le_of_lt hℓ_le_a hab_lt
  have hXb_ne : (X b).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, remVal_empty] at hℓ_lt_rem
    linarith
  have hbℓ : b ≠ ℓ := by
    intro hEq
    subst hEq
    have hle := remVal_le_bundleVal (fun g => le_of_lt (hu g)) (X b)
    linarith
  rcases exists_mem_remVal_eq u hXb_ne with ⟨g, hgb, hg_rem, _, _⟩
  let X' : Fin 3 → Finset G :=
    fun k => if k = b then (X b).erase g else if k = ℓ then insert g (X ℓ) else X k
  refine ⟨X', isBundleAllocation_transfer hX hbℓ hgb, ?_⟩
  rw [lt_minVal3_iff, ← hℓ_eq]
  intro k
  dsimp [X']
  by_cases hkb : k = b
  · subst hkb
    simp only [↓reduceIte]
    linarith
  · by_cases hkℓ : k = ℓ
    · subst hkℓ
      simp only [hkb, ↓reduceIte]
      have hg_not_ℓ : g ∉ X k := Finset.disjoint_left.mp (hX.1 b k hbℓ) hgb
      rw [bundleVal_insert u hg_not_ℓ]
      have hg_pos := hu g
      linarith
    · simp only [hkb, hkℓ, ↓reduceIte]
      have hk_ne_ℓ : k ≠ ℓ := hkℓ
      have hXk_pos : 0 < bundleVal u (X k) := lt_of_lt_of_le hpos (minVal3_le u X k)
      have hXk_ne : (X k).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hXk_pos
        simp [bundleVal] at hXk_pos
      have hset_ne : X ℓ ≠ X k := by
        intro hEq
        rcases hXk_ne with ⟨x, hxk⟩
        have hxℓ : x ∈ X ℓ := hEq ▸ hxk
        exact Finset.disjoint_left.mp (hX.1 ℓ k hk_ne_ℓ.symm) hxℓ hxk
      have hval_ne : bundleVal u (X ℓ) ≠ bundleVal u (X k) := hu_nd (X ℓ) (X k) hset_ne
      have hval_le : bundleVal u (X ℓ) ≤ bundleVal u (X k) := by
        rw [hℓ_eq]; exact minVal3_le u X k
      exact lt_of_le_of_ne hval_le hval_ne

/-- **3-Bundle Plaut–Roughgarden Theorem (`[AAC+24]` Lemma 4)**:
From any 3-partition `P` of `H` with `0 < minVal3 u P`, maximizing `minVal3 u` yields an EFX
3-partition `Y` of `H` for `u` with `minVal3 u P ≤ minVal3 u Y` (strict whenever `P` is not EFX). -/
theorem exists_pr3_efx_partition {u : G → ℝ} (hu : ∀ g, 0 < u g)
    (hu_nd : ∀ A B : Finset G, A ≠ B → bundleVal u A ≠ bundleVal u B)
    {H : Finset G} {P : Fin 3 → Finset G} (hP : IsBundleAllocation H P)
    (hP_pos : 0 < minVal3 u P) :
    ∃ Y : Fin 3 → Finset G,
      IsBundleAllocation H Y ∧
      minVal3 u P ≤ minVal3 u Y ∧
      (∀ a b : Fin 3, remVal u (Y b) ≤ bundleVal u (Y a)) ∧
      ((∃ a b : Fin 3, bundleVal u (P a) < remVal u (P b)) → minVal3 u P < minVal3 u Y) := by
  have hP_mem : P ∈ allPartitions3 H := mem_allPartitions3.mpr hP
  rcases Finset.exists_max_image (allPartitions3 H) (minVal3 u) ⟨P, hP_mem⟩ with ⟨Y, hY_mem, hY_max⟩
  have hY : IsBundleAllocation H Y := mem_allPartitions3.mp hY_mem
  have hPY_le : minVal3 u P ≤ minVal3 u Y := hY_max P hP_mem
  have hY_pos : 0 < minVal3 u Y := lt_of_lt_of_le hP_pos hPY_le
  have hY_efx : ∀ a b : Fin 3, remVal u (Y b) ≤ bundleVal u (Y a) := by
    intro a b
    by_contra hnot
    push Not at hnot
    rcases exists_pr3_step_gt hu hu_nd hY hY_pos ⟨a, b, hnot⟩ with ⟨Y', hY', hlt⟩
    have hle := hY_max Y' (mem_allPartitions3.mpr hY')
    linarith
  refine ⟨Y, hY, hPY_le, hY_efx, ?_⟩
  intro hP_not
  rcases exists_pr3_step_gt hu hu_nd hP hP_pos hP_not with ⟨P', hP', hPP'⟩
  exact lt_of_lt_of_le hPP' (hY_max P' (mem_allPartitions3.mpr hP'))

end PR3Lemma

section AACSection4

variable {G : Type*} [DecidableEq G]

/-- Explicit 3-agent bundle constructor `(A, B, C)` on `Fin 3`. -/
def mkAlloc3 (A B C : Finset G) : Fin 3 → Finset G
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B
  | ⟨2, _⟩ => C

omit [DecidableEq G] in
@[simp] theorem mkAlloc3_zero (A B C : Finset G) : mkAlloc3 A B C 0 = A := rfl
omit [DecidableEq G] in
@[simp] theorem mkAlloc3_one (A B C : Finset G) : mkAlloc3 A B C 1 = B := rfl
omit [DecidableEq G] in
@[simp] theorem mkAlloc3_two (A B C : Finset G) : mkAlloc3 A B C 2 = C := rfl

omit [DecidableEq G] in
theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  match j with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; rfl

theorem univ_fin3_biUnion (X : Fin 3 → Finset G) :
    Finset.univ.biUnion X = X 0 ∪ X 1 ∪ X 2 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hx⟩
    match i with
    | ⟨0, _⟩ => exact Or.inl (Or.inl hx)
    | ⟨1, _⟩ => exact Or.inl (Or.inr hx)
    | ⟨2, _⟩ => exact Or.inr hx
  · rintro ((h0 | h1) | h2)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

theorem isBundleAllocation_mkAlloc3 {H A B C : Finset G}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hU : A ∪ B ∪ C = H) :
    IsBundleAllocation H (mkAlloc3 A B C) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (hij rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ => exact hAB
    | ⟨0, _⟩, ⟨2, _⟩ => exact hAC
    | ⟨1, _⟩, ⟨0, _⟩ => exact hAB.symm
    | ⟨1, _⟩, ⟨1, _⟩ => exact (hij rfl).elim
    | ⟨1, _⟩, ⟨2, _⟩ => exact hBC
    | ⟨2, _⟩, ⟨0, _⟩ => exact hAC.symm
    | ⟨2, _⟩, ⟨1, _⟩ => exact hBC.symm
    | ⟨2, _⟩, ⟨2, _⟩ => exact (hij rfl).elim
  · rw [univ_fin3_biUnion]
    exact hU

theorem isEFX0_mkAlloc3 {w : Fin 3 → G → ℝ} (hw : IsNonnegProfile w) {A B C : Finset G}
    (h0B : remVal (w 0) B ≤ bundleVal (w 0) A) (h0C : remVal (w 0) C ≤ bundleVal (w 0) A)
    (h1A : remVal (w 1) A ≤ bundleVal (w 1) B) (h1C : remVal (w 1) C ≤ bundleVal (w 1) B)
    (h2A : remVal (w 2) A ≤ bundleVal (w 2) C) (h2B : remVal (w 2) B ≤ bundleVal (w 2) C) :
    IsEFX0 w (mkAlloc3 A B C) := by
  rw [isEFX0_iff_remVal_le hw]
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact remVal_le_bundleVal (hw 0) A
  | ⟨0, _⟩, ⟨1, _⟩ => exact h0B
  | ⟨0, _⟩, ⟨2, _⟩ => exact h0C
  | ⟨1, _⟩, ⟨0, _⟩ => exact h1A
  | ⟨1, _⟩, ⟨1, _⟩ => exact remVal_le_bundleVal (hw 1) B
  | ⟨1, _⟩, ⟨2, _⟩ => exact h1C
  | ⟨2, _⟩, ⟨0, _⟩ => exact h2A
  | ⟨2, _⟩, ⟨1, _⟩ => exact h2B
  | ⟨2, _⟩, ⟨2, _⟩ => exact remVal_le_bundleVal (hw 2) C

theorem exists_bundle_efx0_three_of_card_lt_three {w : Fin 3 → G → ℝ} (hw : IsNonnegProfile w)
    {H : Finset G} (hcard : H.card < 3) :
    ∃ X : Fin 3 → Finset G, IsBundleAllocation H X ∧ IsEFX0 w X := by
  have hcases : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    refine ⟨mkAlloc3 ∅ ∅ ∅, isBundleAllocation_mkAlloc3
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (by simp), ?_⟩
    have hnn : ∀ i : Fin 3, 0 ≤ bundleVal (w i) ∅ := fun i => by simp [bundleVal]
    exact isEFX0_mkAlloc3 hw (by simp [hnn 0]) (by simp [hnn 0])
      (by simp [hnn 1]) (by simp [hnn 1]) (by simp [hnn 2]) (by simp [hnn 2])
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    refine ⟨mkAlloc3 {a} ∅ ∅, isBundleAllocation_mkAlloc3
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_left _) (by simp), ?_⟩
    exact isEFX0_mkAlloc3 hw
      (by simp [bundleVal, hw 0 a]) (by simp [bundleVal, hw 0 a])
      (by simp [bundleVal]) (by simp [bundleVal]) (by simp [bundleVal]) (by simp [bundleVal])
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hdisj_ab : Disjoint ({a} : Finset G) {b} := Finset.disjoint_singleton.mpr hab
    refine ⟨mkAlloc3 {a} {b} ∅, isBundleAllocation_mkAlloc3 hdisj_ab
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
      (by ext x; simp), ?_⟩
    exact isEFX0_mkAlloc3 hw
      (by simp [bundleVal, hw 0 a]) (by simp [bundleVal, hw 0 a])
      (by simp [bundleVal, hw 1 b]) (by simp [bundleVal, hw 1 b])
      (by simp [bundleVal]) (by simp [bundleVal])

theorem remVal_mono {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) {A B : Finset G} (hAB : A ⊆ B) :
    remVal u A ≤ remVal u B := by
  rw [remVal_le_iff (remVal_nonneg hu B)]
  intro g hgA
  have hgB : g ∈ B := hAB hgA
  have hsub : A.erase g ⊆ B.erase g := Finset.erase_subset_erase g hAB
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hu x)
    (bundleVal_erase_le_remVal u hgB)

theorem exists_pr2_above_bound {u : G → ℝ} (hu : ∀ g, 0 < u g)
    {P₁ P₂ : Finset G} {t : ℝ} (ht : 0 ≤ t) (hdisj : Disjoint P₁ P₂)
    (h1 : t < bundleVal u P₁) (h2 : t < bundleVal u P₂) :
    ∃ Y₁ Y₂ : Finset G,
      Disjoint Y₁ Y₂ ∧ Y₁ ∪ Y₂ = P₁ ∪ P₂ ∧
      t < bundleVal u Y₁ ∧ t < bundleVal u Y₂ ∧
      remVal u Y₁ ≤ bundleVal u Y₂ ∧ remVal u Y₂ ≤ bundleVal u Y₁ := by
  let M : Finset G := P₁ ∪ P₂
  have hP₁_mem : P₁ ∈ M.powerset := Finset.mem_powerset.mpr Finset.subset_union_left
  have hsdiff₀ : M \ P₁ = P₂ := by
    ext x
    simp only [M, Finset.mem_sdiff, Finset.mem_union]
    have hnot : x ∈ P₂ → x ∉ P₁ := fun hx2 hx1 => Finset.disjoint_left.mp hdisj hx1 hx2
    tauto
  let Φ : Finset G → ℝ := fun S => min (bundleVal u S) (bundleVal u (M \ S))
  have hΦ₀ : t < Φ P₁ := by
    dsimp [Φ]; rw [hsdiff₀]; exact lt_min h1 h2
  rcases Finset.exists_max_image M.powerset Φ ⟨P₁, hP₁_mem⟩ with ⟨Y₁, hY₁_mem, hY₁_max⟩
  have hY₁_sub : Y₁ ⊆ M := Finset.mem_powerset.mp hY₁_mem
  let Y₂ : Finset G := M \ Y₁
  have hdisj_Y : Disjoint Y₁ Y₂ := Finset.disjoint_sdiff
  have hunion_Y : Y₁ ∪ Y₂ = M := Finset.union_sdiff_of_subset hY₁_sub
  have hΦ_Y : t < Φ Y₁ := lt_of_lt_of_le hΦ₀ (hY₁_max P₁ hP₁_mem)
  have hY₁_gt : t < bundleVal u Y₁ := (lt_min_iff.mp hΦ_Y).1
  have hY₂_gt : t < bundleVal u Y₂ := (lt_min_iff.mp hΦ_Y).2
  have h0_empty : bundleVal u (∅ : Finset G) = 0 := by simp [bundleVal]
  have hY₁_ne : Y₁.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem, h0_empty] at hY₁_gt; linarith
  have hY₂_ne : Y₂.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem, h0_empty] at hY₂_gt; linarith
  have hefx12 : remVal u Y₁ ≤ bundleVal u Y₂ := by
    by_contra hnot; push Not at hnot
    rcases exists_mem_remVal_eq u hY₁_ne with ⟨g, hg1, hEq1, _, _⟩
    let S' : Finset G := Y₁.erase g
    have hS'_mem : S' ∈ M.powerset :=
      Finset.mem_powerset.mpr (subset_trans (Finset.erase_subset g Y₁) hY₁_sub)
    have hg_not_Y₂ : g ∉ Y₂ := Finset.disjoint_left.mp hdisj_Y hg1
    have hgM : g ∈ M := hY₁_sub hg1
    have hsdiff' : M \ S' = insert g Y₂ := by
      ext x; simp only [S', Y₂, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hxg : x = g
      · subst hxg; simp [hgM]
      · tauto
    have hgt1 : bundleVal u Y₂ < bundleVal u S' := by dsimp [S']; linarith
    have hgt2 : bundleVal u Y₂ < bundleVal u (M \ S') := by
      rw [hsdiff', bundleVal_insert u hg_not_Y₂]; have hp := hu g; linarith
    have hle := hY₁_max S' hS'_mem
    have hΦ_le : Φ Y₁ ≤ bundleVal u Y₂ := min_le_right _ _
    have hΦ_gt : bundleVal u Y₂ < Φ S' := lt_min hgt1 hgt2
    linarith
  have hefx21 : remVal u Y₂ ≤ bundleVal u Y₁ := by
    by_contra hnot; push Not at hnot
    rcases exists_mem_remVal_eq u hY₂_ne with ⟨g, hg2, hEq2, _, _⟩
    let S' : Finset G := insert g Y₁
    have hgM : g ∈ M := (Finset.mem_sdiff.mp hg2).1
    have hg_not_Y₁ : g ∉ Y₁ := (Finset.mem_sdiff.mp hg2).2
    have hS'_mem : S' ∈ M.powerset :=
      Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hgM, hY₁_sub⟩)
    have hsdiff' : M \ S' = Y₂.erase g := by
      ext x; simp only [S', Y₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hgt1 : bundleVal u Y₁ < bundleVal u S' := by
      dsimp [S']; rw [bundleVal_insert u hg_not_Y₁]; have hp := hu g; linarith
    have hgt2 : bundleVal u Y₁ < bundleVal u (M \ S') := by rw [hsdiff']; linarith
    have hle := hY₁_max S' hS'_mem
    have hΦ_le : Φ Y₁ ≤ bundleVal u Y₁ := min_le_left _ _
    have hΦ_gt : bundleVal u Y₁ < Φ S' := lt_min hgt1 hgt2
    linarith
  exact ⟨Y₁, Y₂, hdisj_Y, hunion_Y, hY₁_gt, hY₂_gt, hefx12, hefx21⟩

/-- Bundle `X k` is EFX-feasible for valuation `u` inside 3-partition `X`. -/
def IsEFXFeasible3 (u : G → ℝ) (X : Fin 3 → Finset G) (k : Fin 3) : Prop :=
  ∀ j : Fin 3, remVal u (X j) ≤ bundleVal u (X k)

theorem isEFXFeasible3_of_max {u : G → ℝ} (hu : ∀ g, 0 ≤ u g)
    {X : Fin 3 → Finset G} {k : Fin 3}
    (hmax : ∀ j : Fin 3, bundleVal u (X j) ≤ bundleVal u (X k)) :
    IsEFXFeasible3 u X k :=
  fun j => le_trans (remVal_le_bundleVal hu (X j)) (hmax j)

omit [DecidableEq G] in
theorem exists_max_bundle3 (u : G → ℝ) (X : Fin 3 → Finset G) :
    ∃ k : Fin 3, ∀ j : Fin 3, bundleVal u (X j) ≤ bundleVal u (X k) := by
  by_cases h01 : bundleVal u (X 1) ≤ bundleVal u (X 0)
  · by_cases h02 : bundleVal u (X 2) ≤ bundleVal u (X 0)
    · refine ⟨0, fun j => ?_⟩
      match j with | ⟨0, _⟩ => exact le_rfl | ⟨1, _⟩ => exact h01 | ⟨2, _⟩ => exact h02
    · push Not at h02
      refine ⟨2, fun j => ?_⟩
      match j with
      | ⟨0, _⟩ => exact le_of_lt h02
      | ⟨1, _⟩ => exact le_trans h01 (le_of_lt h02)
      | ⟨2, _⟩ => exact le_rfl
  · push Not at h01
    by_cases h12 : bundleVal u (X 2) ≤ bundleVal u (X 1)
    · refine ⟨1, fun j => ?_⟩
      match j with
      | ⟨0, _⟩ => exact le_of_lt h01
      | ⟨1, _⟩ => exact le_rfl
      | ⟨2, _⟩ => exact h12
    · push Not at h12
      refine ⟨2, fun j => ?_⟩
      match j with
      | ⟨0, _⟩ => exact le_trans (le_of_lt h01) (le_of_lt h12)
      | ⟨1, _⟩ => exact le_of_lt h12
      | ⟨2, _⟩ => exact le_rfl

/-- Akrami et al. (`[AAC+24]` Section 4) potential `φ(X) = min(V₀(X₀), V₀(X₁))`. -/
def phi3 (u₀ : G → ℝ) (X : Fin 3 → Finset G) : ℝ :=
  min (bundleVal u₀ (X 0)) (bundleVal u₀ (X 1))

/-- Akrami et al. (`[AAC+24]` Section 4) 3-partition invariant:
`X₀, X₁` are nonempty and EFX-feasible for agent `0`, and `X₂` is EFX-feasible for agent `1` or `2`. -/
def IsAAC3Inv (w : Fin 3 → G → ℝ) (H : Finset G) (X : Fin 3 → Finset G) : Prop :=
  IsBundleAllocation H X ∧
  0 < phi3 (w 0) X ∧
  IsEFXFeasible3 (w 0) X 0 ∧
  IsEFXFeasible3 (w 0) X 1 ∧
  (IsEFXFeasible3 (w 1) X 2 ∨ IsEFXFeasible3 (w 2) X 2)

theorem isBundleAllocation_perm_of (H : Finset G) {Y : Fin 3 → Finset G}
    (hY : IsBundleAllocation H Y) (p0 p1 p2 : Fin 3)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (hcov : ∀ k : Fin 3, k = p0 ∨ k = p1 ∨ k = p2) :
    IsBundleAllocation H (mkAlloc3 (Y p0) (Y p1) (Y p2)) := by
  refine isBundleAllocation_mkAlloc3 (hY.1 p0 p1 h01) (hY.1 p0 p2 h02) (hY.1 p1 p2 h12) ?_
  rw [← hY.2, univ_fin3_biUnion]
  ext x
  simp only [Finset.mem_union]
  constructor
  · rintro ((hx | hx) | hx)
    · match p0 with | ⟨0, _⟩ => exact Or.inl (Or.inl hx) | ⟨1, _⟩ => exact Or.inl (Or.inr hx) | ⟨2, _⟩ => exact Or.inr hx
    · match p1 with | ⟨0, _⟩ => exact Or.inl (Or.inl hx) | ⟨1, _⟩ => exact Or.inl (Or.inr hx) | ⟨2, _⟩ => exact Or.inr hx
    · match p2 with | ⟨0, _⟩ => exact Or.inl (Or.inl hx) | ⟨1, _⟩ => exact Or.inl (Or.inr hx) | ⟨2, _⟩ => exact Or.inr hx
  · have hmem : ∀ k : Fin 3, x ∈ Y k → x ∈ Y p0 ∨ x ∈ Y p1 ∨ x ∈ Y p2 := by
      intro k hxk
      rcases hcov k with rfl | rfl | rfl
      · exact Or.inl hxk
      · exact Or.inr (Or.inl hxk)
      · exact Or.inr (Or.inr hxk)
    rintro ((hx | hx) | hx)
    · rcases hmem 0 hx with h | h | h <;> tauto
    · rcases hmem 1 hx with h | h | h <;> tauto
    · rcases hmem 2 hx with h | h | h <;> tauto

theorem exists_aac3_of_pr3 {w : Fin 3 → G → ℝ} (hw_pos : ∀ i g, 0 < w i g)
    (hw0_nd : ∀ A B : Finset G, A ≠ B → bundleVal (w 0) A ≠ bundleVal (w 0) B)
    {H : Finset G} {P : Fin 3 → Finset G} (hP : IsBundleAllocation H P)
    (hP_pos : 0 < minVal3 (w 0) P) :
    ∃ Z : Fin 3 → Finset G,
      IsAAC3Inv w H Z ∧
      minVal3 (w 0) P ≤ phi3 (w 0) Z ∧
      ((∃ a b : Fin 3, bundleVal (w 0) (P a) < remVal (w 0) (P b)) →
        minVal3 (w 0) P < phi3 (w 0) Z) := by
  have hw1_nn : ∀ g, 0 ≤ w 1 g := fun g => le_of_lt (hw_pos 1 g)
  rcases exists_pr3_efx_partition (hw_pos 0) hw0_nd hP hP_pos with ⟨Y, hY, hPY_le, hY_efx, hPY_lt⟩
  rcases exists_max_bundle3 (w 1) Y with ⟨k_max, hk_max⟩
  have hbuild : ∀ (p0 p1 : Fin 3), p0 ≠ p1 → p0 ≠ k_max → p1 ≠ k_max →
      (∀ k : Fin 3, k = p0 ∨ k = p1 ∨ k = k_max) →
      IsAAC3Inv w H (mkAlloc3 (Y p0) (Y p1) (Y k_max)) ∧
      minVal3 (w 0) Y ≤ phi3 (w 0) (mkAlloc3 (Y p0) (Y p1) (Y k_max)) := by
    intro p0 p1 h01 h0k h1k hcov
    let Z := mkAlloc3 (Y p0) (Y p1) (Y k_max)
    have hZ_alloc : IsBundleAllocation H Z := isBundleAllocation_perm_of H hY p0 p1 k_max h01 h0k h1k hcov
    have hZ_phi : minVal3 (w 0) Y ≤ phi3 (w 0) Z :=
      le_min (minVal3_le (w 0) Y p0) (minVal3_le (w 0) Y p1)
    have hmap : ∀ j : Fin 3, ∃ q : Fin 3, Z j = Y q := by
      intro j
      match j with
      | ⟨0, _⟩ => exact ⟨p0, rfl⟩
      | ⟨1, _⟩ => exact ⟨p1, rfl⟩
      | ⟨2, _⟩ => exact ⟨k_max, rfl⟩
    refine ⟨⟨hZ_alloc, lt_of_lt_of_le (lt_of_lt_of_le hP_pos hPY_le) hZ_phi, ?_, ?_, Or.inl ?_⟩, hZ_phi⟩
    · intro j; rcases hmap j with ⟨q, hq⟩; change remVal (w 0) (Z j) ≤ bundleVal (w 0) (Y p0); rw [hq]; exact hY_efx p0 q
    · intro j; rcases hmap j with ⟨q, hq⟩; change remVal (w 0) (Z j) ≤ bundleVal (w 0) (Y p1); rw [hq]; exact hY_efx p1 q
    · apply isEFXFeasible3_of_max hw1_nn
      intro j; rcases hmap j with ⟨q, hq⟩; change bundleVal (w 1) (Z j) ≤ bundleVal (w 1) (Y k_max); rw [hq]; exact hk_max q
  rcases fin3_cases k_max with rfl | rfl | rfl
  · rcases hbuild 1 2 (by decide) (by decide) (by decide)
      (fun k => by rcases fin3_cases k with rfl | rfl | rfl <;> decide)
      with ⟨hInv, hphi⟩
    exact ⟨_, hInv, le_trans hPY_le hphi, fun hn => lt_of_lt_of_le (hPY_lt hn) hphi⟩
  · rcases hbuild 0 2 (by decide) (by decide) (by decide)
      (fun k => by rcases fin3_cases k with rfl | rfl | rfl <;> decide)
      with ⟨hInv, hphi⟩
    exact ⟨_, hInv, le_trans hPY_le hphi, fun hn => lt_of_lt_of_le (hPY_lt hn) hphi⟩
  · rcases hbuild 0 1 (by decide) (by decide) (by decide)
      (fun k => by rcases fin3_cases k with rfl | rfl | rfl <;> decide)
      with ⟨hInv, hphi⟩
    exact ⟨_, hInv, le_trans hPY_le hphi, fun hn => lt_of_lt_of_le (hPY_lt hn) hphi⟩

theorem exists_aac3_gt_of_trim {w : Fin 3 → G → ℝ} (hw_pos : ∀ i g, 0 < w i g)
    (hw0_nd : ∀ A B : Finset G, A ≠ B → bundleVal (w 0) A ≠ bundleVal (w 0) B)
    {H A B C : Finset G} {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hAlloc : IsBundleAllocation H (mkAlloc3 A B C))
    (hA : φ₀ < bundleVal (w 0) A) (hB : φ₀ < bundleVal (w 0) B)
    (hAB : remVal (w 0) B ≤ bundleVal (w 0) A) (hBA : remVal (w 0) A ≤ bundleVal (w 0) B)
    (hC_feas : IsEFXFeasible3 (w 1) (mkAlloc3 A B C) 2 ∨ IsEFXFeasible3 (w 2) (mkAlloc3 A B C) 2) :
    ∃ W : Fin 3 → Finset G, IsAAC3Inv w H W ∧ φ₀ < phi3 (w 0) W := by
  have hw0_nn : ∀ g, 0 ≤ w 0 g := fun g => le_of_lt (hw_pos 0 g)
  let P := mkAlloc3 A B C
  have hphiP : φ₀ < phi3 (w 0) P := lt_min hA hB
  by_cases hC : remVal (w 0) C ≤ phi3 (w 0) P
  · refine ⟨P, ⟨hAlloc, lt_trans hφ₀ hphiP, ?_, ?_, hC_feas⟩, hphiP⟩
    · intro j
      match j with
      | ⟨0, _⟩ => exact remVal_le_bundleVal hw0_nn A
      | ⟨1, _⟩ => exact hAB
      | ⟨2, _⟩ => exact le_trans hC (min_le_left _ _)
    · intro j
      match j with
      | ⟨0, _⟩ => exact hBA
      | ⟨1, _⟩ => exact remVal_le_bundleVal hw0_nn B
      | ⟨2, _⟩ => exact le_trans hC (min_le_right _ _)
  · push Not at hC
    have hC_val : phi3 (w 0) P < bundleVal (w 0) C :=
      lt_of_lt_of_le hC (remVal_le_bundleVal hw0_nn C)
    have hP_pos : 0 < minVal3 (w 0) P := by
      rw [lt_minVal3_iff]
      intro i
      match i with
      | ⟨0, _⟩ => exact lt_trans hφ₀ hA
      | ⟨1, _⟩ => exact lt_trans hφ₀ hB
      | ⟨2, _⟩ => exact lt_trans (lt_trans hφ₀ hphiP) hC_val
    have hminP : phi3 (w 0) P ≤ minVal3 (w 0) P := by
      dsimp [minVal3, phi3, P]
      by_cases hAB_le : bundleVal (w 0) A ≤ bundleVal (w 0) B
      · rw [min_eq_left hAB_le]
        exact le_min le_rfl (le_min hAB_le (le_of_lt (by simpa [phi3, P, min_eq_left hAB_le] using hC_val)))
      · push Not at hAB_le
        have hBA_le := le_of_lt hAB_le
        rw [min_eq_right hBA_le]
        exact le_min hBA_le (le_min le_rfl (le_of_lt (by simpa [phi3, P, min_eq_right hBA_le] using hC_val)))
    rcases exists_aac3_of_pr3 hw_pos hw0_nd hAlloc hP_pos with ⟨W, hW_inv, hPW_le, _⟩
    exact ⟨W, hW_inv, lt_of_lt_of_le hphiP (le_trans hminP hPW_le)⟩

theorem assign_efx_of_feasible {w : Fin 3 → G → ℝ} (hw : IsNonnegProfile w)
    {H : Finset G} {P : Fin 3 → Finset G} (hP : IsBundleAllocation H P)
    {a b : Fin 3} (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))
    (k0 ka kb : Fin 3) (h0a : k0 ≠ ka) (h0b : k0 ≠ kb) (hab_k : ka ≠ kb)
    (hcov : ∀ k : Fin 3, k = k0 ∨ k = ka ∨ k = kb)
    (hF0 : IsEFXFeasible3 (w 0) P k0)
    (hFa : IsEFXFeasible3 (w a) P ka)
    (hFb : IsEFXFeasible3 (w b) P kb) :
    ∃ Z : Fin 3 → Finset G, IsBundleAllocation H Z ∧ IsEFX0 w Z := by
  have hmk : ∀ (p1 p2 : Fin 3), p1 ≠ p2 → k0 ≠ p1 → k0 ≠ p2 →
      (∀ k : Fin 3, k = k0 ∨ k = p1 ∨ k = p2) →
      IsEFXFeasible3 (w 1) P p1 → IsEFXFeasible3 (w 2) P p2 →
      ∃ Z : Fin 3 → Finset G, IsBundleAllocation H Z ∧ IsEFX0 w Z := by
    intro p1 p2 h12 h01 h02 hc hF1 hF2
    refine ⟨mkAlloc3 (P k0) (P p1) (P p2), isBundleAllocation_perm_of H hP k0 p1 p2 h01 h02 h12 hc, ?_⟩
    exact isEFX0_mkAlloc3 hw (hF0 p1) (hF0 p2) (hF1 k0) (hF1 p2) (hF2 k0) (hF2 p1)
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hmk ka kb hab_k h0a h0b hcov hFa hFb
  · refine hmk kb ka hab_k.symm h0b h0a (fun k => ?_) hFb hFa
    rcases hcov k with h | h | h <;> tauto

theorem obs7_remVal_gt {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) {X : Fin 3 → Finset G}
    (hnot0 : ¬ IsEFXFeasible3 u X 0) (hnot1 : ¬ IsEFXFeasible3 u X 1) :
    bundleVal u (X 0) < remVal u (X 2) ∧ bundleVal u (X 1) < remVal u (X 2) := by
  have hmax_lt : max (bundleVal u (X 0)) (bundleVal u (X 1)) < remVal u (X 2) := by
    by_contra hle
    push Not at hle
    by_cases h01 : bundleVal u (X 1) ≤ bundleVal u (X 0)
    · apply hnot0
      intro j
      rcases fin3_cases j with rfl | rfl | rfl
      · exact remVal_le_bundleVal hu (X 0)
      · exact le_trans (remVal_le_bundleVal hu (X 1)) h01
      · have hmx : max (bundleVal u (X 0)) (bundleVal u (X 1)) = bundleVal u (X 0) := max_eq_left h01
        linarith
    · push Not at h01
      apply hnot1
      intro j
      rcases fin3_cases j with rfl | rfl | rfl
      · exact le_trans (remVal_le_bundleVal hu (X 0)) (le_of_lt h01)
      · exact remVal_le_bundleVal hu (X 1)
      · have hmx : max (bundleVal u (X 0)) (bundleVal u (X 1)) = bundleVal u (X 1) :=
          max_eq_right (le_of_lt h01)
        linarith
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hmax_lt, lt_of_le_of_lt (le_max_right _ _) hmax_lt⟩

theorem partition_trim_merge {H A U W Z : Finset G}
    (hAU : Disjoint A U) (hAW : Disjoint A W) (hUW : Disjoint U W)
    (hH : A ∪ U ∪ W = H) (hZ : Z ⊆ U) :
    IsBundleAllocation H (mkAlloc3 A Z (W ∪ (U \ Z))) := by
  refine isBundleAllocation_mkAlloc3 (Finset.disjoint_of_subset_right hZ hAU)
    (Finset.disjoint_union_right.mpr ⟨hAW, Finset.disjoint_of_subset_right Finset.sdiff_subset hAU⟩)
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left hZ hUW, Finset.disjoint_sdiff⟩) ?_
  rw [← hH]
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ((hxA | hxZ) | (hxW | ⟨hxU, _⟩))
    · exact Or.inl (Or.inl hxA)
    · exact Or.inl (Or.inr (hZ hxZ))
    · exact Or.inr hxW
    · exact Or.inl (Or.inr hxU)
  · rintro ((hxA | hxU) | hxW)
    · exact Or.inl (Or.inl hxA)
    · by_cases hxZ : x ∈ Z
      · exact Or.inl (Or.inr hxZ)
      · exact Or.inr (Or.inr ⟨hxU, hxZ⟩)
    · exact Or.inr (Or.inl hxW)

theorem partition_subcase1 {H : Finset G} {X : Fin 3 → Finset G} (hX : IsBundleAllocation H X)
    {g : G} (hg : g ∈ X 2) {Z : Finset G} (hZ_sub : Z ⊆ insert g (X 0)) :
    IsBundleAllocation H (mkAlloc3 Z (X 1) (((X 2).erase g) ∪ ((insert g (X 0)) \ Z))) := by
  have hg_not0 : g ∉ X 0 := Finset.disjoint_left.mp (hX.1 2 0 (by decide)) hg
  have hg_not1 : g ∉ X 1 := Finset.disjoint_left.mp (hX.1 2 1 (by decide)) hg
  have hdisj01 : Disjoint (X 0) (X 1) := hX.1 0 1 (by decide)
  have hdisj02 : Disjoint (X 0) (X 2) := hX.1 0 2 (by decide)
  have hdisj12 : Disjoint (X 1) (X 2) := hX.1 1 2 (by decide)
  have hins_disj1 : Disjoint (insert g (X 0)) (X 1) :=
    Finset.disjoint_insert_left.mpr ⟨hg_not1, hdisj01⟩
  have hins_disj2 : Disjoint (insert g (X 0)) ((X 2).erase g) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_erase] at hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx0
    · exact hx2.1 rfl
    · exact Finset.disjoint_left.mp hdisj02 hx0 hx2.2
  refine isBundleAllocation_mkAlloc3 (Finset.disjoint_of_subset_left hZ_sub hins_disj1) ?_ ?_ ?_
  · exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_of_subset_left hZ_sub hins_disj2, Finset.disjoint_sdiff⟩
  · exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_of_subset_right (Finset.erase_subset g (X 2)) hdisj12,
       Finset.disjoint_of_subset_right Finset.sdiff_subset hins_disj1.symm⟩
  · rw [← hX.2, univ_fin3_biUnion]
    ext x
    have hZ_iff : x ∈ insert g (X 0) ↔ x ∈ Z ∨ x ∈ insert g (X 0) \ Z := by
      constructor
      · intro hx
        by_cases hxZ : x ∈ Z
        · exact Or.inl hxZ
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)
      · rintro (hxZ | hxs)
        · exact hZ_sub hxZ
        · exact (Finset.mem_sdiff.mp hxs).1
    simp only [Finset.mem_union]
    constructor
    · rintro ((hxZ | hx1) | (hxe | hxs))
      · rcases Finset.mem_insert.mp (hZ_sub hxZ) with rfl | hx0
        · exact Or.inr hg
        · exact Or.inl (Or.inl hx0)
      · exact Or.inl (Or.inr hx1)
      · exact Or.inr (Finset.mem_of_mem_erase hxe)
      · rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hxs).1 with rfl | hx0
        · exact Or.inr hg
        · exact Or.inl (Or.inl hx0)
    · rintro ((hx0 | hx1) | hx2)
      · rcases hZ_iff.mp (Finset.mem_insert_of_mem hx0) with hxZ | hxs
        · exact Or.inl (Or.inl hxZ)
        · exact Or.inr (Or.inr hxs)
      · exact Or.inl (Or.inr hx1)
      · by_cases hxg : x = g
        · subst hxg
          rcases hZ_iff.mp (Finset.mem_insert_self x (X 0)) with hxZ | hxs
          · exact Or.inl (Or.inl hxZ)
          · exact Or.inr (Or.inr hxs)
        · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hxg, hx2⟩))

theorem aac3_step_or_efx0 {w : Fin 3 → G → ℝ} (hw_pos : ∀ i g, 0 < w i g)
    (hw_nd : ∀ i : Fin 3, ∀ A B : Finset G, A ≠ B → bundleVal (w i) A ≠ bundleVal (w i) B)
    {H : Finset G} {X : Fin 3 → Finset G} (hX : IsBundleAllocation H X)
    (h0_pos : 0 < bundleVal (w 0) (X 0))
    (h01_lt : bundleVal (w 0) (X 0) < bundleVal (w 0) (X 1))
    (hF0_0 : IsEFXFeasible3 (w 0) X 0) (hF0_1 : IsEFXFeasible3 (w 0) X 1)
    {a b : Fin 3} (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))
    (hFa_2 : IsEFXFeasible3 (w a) X 2) :
    (∃ Z : Fin 3 → Finset G, IsBundleAllocation H Z ∧ IsEFX0 w Z) ∨
    (∃ W : Fin 3 → Finset G, IsAAC3Inv w H W ∧ bundleVal (w 0) (X 0) < phi3 (w 0) W) := by
  have hw : IsNonnegProfile w := fun i g => le_of_lt (hw_pos i g)
  have hcov_120 : ∀ k : Fin 3, k = 1 ∨ k = 2 ∨ k = 0 := fun k => by
    match k with | ⟨0, _⟩ => right; right; rfl | ⟨1, _⟩ => left; rfl | ⟨2, _⟩ => right; left; rfl
  have hcov_021 : ∀ k : Fin 3, k = 0 ∨ k = 2 ∨ k = 1 := fun k => by
    match k with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; right; rfl | ⟨2, _⟩ => right; left; rfl
  have hcov_102 : ∀ k : Fin 3, k = 1 ∨ k = 0 ∨ k = 2 := fun k => by
    match k with | ⟨0, _⟩ => right; left; rfl | ⟨1, _⟩ => left; rfl | ⟨2, _⟩ => right; right; rfl
  have hcov_012 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k => by
    match k with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; left; rfl | ⟨2, _⟩ => right; right; rfl
  by_cases hFb0 : IsEFXFeasible3 (w b) X 0
  · exact Or.inl (assign_efx_of_feasible hw hX hab 1 2 0 (by decide) (by decide) (by decide) hcov_120 hF0_1 hFa_2 hFb0)
  by_cases hFb1 : IsEFXFeasible3 (w b) X 1
  · exact Or.inl (assign_efx_of_feasible hw hX hab 0 2 1 (by decide) (by decide) (by decide) hcov_021 hF0_0 hFa_2 hFb1)
  by_cases hFa0 : IsEFXFeasible3 (w a) X 0
  · rcases exists_max_bundle3 (w b) X with ⟨kb, hkb⟩
    have hFb_kb : IsEFXFeasible3 (w b) X kb := isEFXFeasible3_of_max (hw b) hkb
    match kb with
    | ⟨0, _⟩ => exact (hFb0 hFb_kb).elim
    | ⟨1, _⟩ => exact (hFb1 hFb_kb).elim
    | ⟨2, _⟩ => exact Or.inl (assign_efx_of_feasible hw hX hab 1 0 2 (by decide) (by decide) (by decide) hcov_102 hF0_1 hFa0 hFb_kb)
  by_cases hFa1 : IsEFXFeasible3 (w a) X 1
  · rcases exists_max_bundle3 (w b) X with ⟨kb, hkb⟩
    have hFb_kb : IsEFXFeasible3 (w b) X kb := isEFXFeasible3_of_max (hw b) hkb
    match kb with
    | ⟨0, _⟩ => exact (hFb0 hFb_kb).elim
    | ⟨1, _⟩ => exact (hFb1 hFb_kb).elim
    | ⟨2, _⟩ => exact Or.inl (assign_efx_of_feasible hw hX hab 0 1 2 (by decide) (by decide) (by decide) hcov_012 hF0_0 hFa1 hFb_kb)
  -- Observation 7 for both agents `a` and `b`
  have hObs_a := obs7_remVal_gt (hw a) hFa0 hFa1
  have hObs_b := obs7_remVal_gt (hw b) hFb0 hFb1
  have hX2_ne : (X 2).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, remVal_empty] at hObs_a
    have hnn : 0 ≤ bundleVal (w a) (X 0) := Finset.sum_nonneg fun x _ => hw a x
    linarith [hObs_a.1]
  rcases exists_mem_remVal_eq (w a) hX2_ne with ⟨ga, hga2, hrem_a, hsum_a, _⟩
  rcases exists_mem_remVal_eq (w b) hX2_ne with ⟨gb, hgb2, hrem_b, hsum_b, _⟩
  -- Helper for Subcase 1 on either `c ∈ {a, b}`
  have hsub1 : ∀ (c : Fin 3) (gc : G), (c = 1 ∨ c = 2) → gc ∈ X 2 →
      bundleVal (w c) (X 1) < bundleVal (w c) ((X 2).erase gc) →
      bundleVal (w c) (insert gc (X 0)) < bundleVal (w c) ((X 2).erase gc) →
      ∃ W : Fin 3 → Finset G, IsAAC3Inv w H W ∧ bundleVal (w 0) (X 0) < phi3 (w 0) W := by
    intro c gc hc_or hgc2 h1_lt hins_lt
    have hgc_not0 : gc ∉ X 0 := Finset.disjoint_left.mp (hX.1 2 0 (by decide)) hgc2
    have h0_nn : 0 ≤ bundleVal (w 0) (X 0) := le_of_lt h0_pos
    have hins0_gt : bundleVal (w 0) (X 0) < bundleVal (w 0) (insert gc (X 0)) := by
      rw [bundleVal_insert (w 0) hgc_not0]; linarith [hw_pos 0 gc]
    rcases exists_min_subset_gt (w 0) h0_nn hins0_gt with ⟨Z, hZ_sub, _, hZ_gt, hZ_rem, _⟩
    let C' := ((X 2).erase gc) ∪ ((insert gc (X 0)) \ Z)
    have hAlloc' := partition_subcase1 hX hgc2 hZ_sub
    have hC'_ge : bundleVal (w c) ((X 2).erase gc) ≤ bundleVal (w c) C' :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => hw c x)
    have hZ_le : bundleVal (w c) Z ≤ bundleVal (w c) (insert gc (X 0)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hZ_sub (fun x _ _ => hw c x)
    have hC'_max : ∀ j : Fin 3, bundleVal (w c) (mkAlloc3 Z (X 1) C' j) ≤ bundleVal (w c) C' := by
      intro j
      match j with
      | ⟨0, _⟩ => dsimp; linarith
      | ⟨1, _⟩ => dsimp; linarith
      | ⟨2, _⟩ => exact le_rfl
    have hC'_feas_c : IsEFXFeasible3 (w c) (mkAlloc3 Z (X 1) C') 2 :=
      isEFXFeasible3_of_max (hw c) hC'_max
    have hC'_feas : IsEFXFeasible3 (w 1) (mkAlloc3 Z (X 1) C') 2 ∨
        IsEFXFeasible3 (w 2) (mkAlloc3 Z (X 1) C') 2 := by
      rcases hc_or with rfl | rfl
      · exact Or.inl hC'_feas_c
      · exact Or.inr hC'_feas_c
    exact exists_aac3_gt_of_trim hw_pos (hw_nd 0) h0_pos hAlloc' hZ_gt h01_lt
      (le_trans (hF0_0 1) (le_of_lt hZ_gt)) (le_trans hZ_rem (le_of_lt h01_lt)) hC'_feas
  have ha_or : a = 1 ∨ a = 2 := by rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩ <;> tauto
  have hb_or : b = 1 ∨ b = 2 := by rcases hab with ⟨_, h2⟩ | ⟨_, h2⟩ <;> tauto
  by_cases hcase_a : bundleVal (w a) (insert ga (X 0)) < bundleVal (w a) ((X 2).erase ga)
  · exact Or.inr (hsub1 a ga ha_or hga2 (by linarith [hObs_a.2]) hcase_a)
  by_cases hcase_b : bundleVal (w b) (insert gb (X 0)) < bundleVal (w b) ((X 2).erase gb)
  · exact Or.inr (hsub1 b gb hb_or hgb2 (by linarith [hObs_b.2]) hcase_b)
  push Not at hcase_a hcase_b
  -- Subcase 2: 2-agent PR split of `X 0 ∪ X 2` under `w a`
  have hga_not0 : ga ∉ X 0 := Finset.disjoint_left.mp (hX.1 2 0 (by decide)) hga2
  have hgb_not0 : gb ∉ X 0 := Finset.disjoint_left.mp (hX.1 2 0 (by decide)) hgb2
  have hdisj02 : Disjoint (X 0) (X 2) := hX.1 0 2 (by decide)
  have hdisj1_02 : Disjoint (X 1) (X 0 ∪ X 2) :=
    Finset.disjoint_union_right.mpr ⟨hX.1 1 0 (by decide), hX.1 1 2 (by decide)⟩
  have hPa_disj : Disjoint (insert ga (X 0)) ((X 2).erase ga) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_erase] at hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx0
    · exact hx2.1 rfl
    · exact Finset.disjoint_left.mp hdisj02 hx0 hx2.2
  have hPa_union : insert ga (X 0) ∪ (X 2).erase ga = X 0 ∪ X 2 := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hxg : x = ga
    · subst hxg; simp [hga2]
    · simp [hxg]
  have ht_a : 0 ≤ bundleVal (w a) (X 1) := Finset.sum_nonneg fun x _ => hw a x
  have h1_lt_er_a : bundleVal (w a) (X 1) < bundleVal (w a) ((X 2).erase ga) := by
    linarith [hObs_a.2]
  rcases exists_pr2_above_bound (hw_pos a) ht_a hPa_disj
      (lt_of_lt_of_le h1_lt_er_a hcase_a) h1_lt_er_a with
    ⟨T₁, T₂, hT_disj, hT_union_raw, hT₁_gt_a, hT₂_gt_a, hefx_T12, hefx_T21⟩
  have hT_union : T₁ ∪ T₂ = X 0 ∪ X 2 := hT_union_raw.trans hPa_union
  -- Additive MMS inequality for `w b` on `T₁ ∪ T₂ = X 0 ∪ X 2`
  have hsum_T_b : bundleVal (w b) T₁ + bundleVal (w b) T₂ =
      bundleVal (w b) (insert gb (X 0)) + bundleVal (w b) ((X 2).erase gb) := by
    have h1 := bundleVal_union_of_disjoint (w b) hT_disj
    rw [hT_union, bundleVal_union_of_disjoint (w b) hdisj02] at h1
    have h2 := bundleVal_insert (w b) hgb_not0
    linarith [h1, h2, hsum_b, hrem_b]
  have hmax_T_b : 2 * bundleVal (w b) (X 1) < bundleVal (w b) T₁ + bundleVal (w b) T₂ := by
    linarith [hObs_b.2, hrem_b, hcase_b, hsum_T_b]
  -- Pick `Y_b` as `b`'s favorite of `(T₁, T₂)`, and `Y_a` as the other
  have hpair : ∃ Ya Yb : Finset G,
      Disjoint Ya Yb ∧ Ya ∪ Yb = X 0 ∪ X 2 ∧
      bundleVal (w a) (X 1) < bundleVal (w a) Ya ∧ remVal (w a) Yb ≤ bundleVal (w a) Ya ∧
      bundleVal (w b) (X 1) < bundleVal (w b) Yb ∧ bundleVal (w b) Ya ≤ bundleVal (w b) Yb := by
    by_cases hT12_b : bundleVal (w b) T₁ ≤ bundleVal (w b) T₂
    · exact ⟨T₁, T₂, hT_disj, hT_union, hT₁_gt_a, hefx_T21, by linarith, hT12_b⟩
    · push Not at hT12_b
      refine ⟨T₂, T₁, hT_disj.symm, by rw [Finset.union_comm, hT_union],
        hT₂_gt_a, hefx_T12, by linarith, le_of_lt hT12_b⟩
  rcases hpair with ⟨Ya, Yb, hY_disj, hY_union, hYa_gt, hYa_rem, hYb_gt, hYb_ge⟩
  have hX1_Ya : Disjoint (X 1) Ya :=
    Finset.disjoint_of_subset_right (hY_union ▸ Finset.subset_union_left) hdisj1_02
  have hX1_Yb : Disjoint (X 1) Yb :=
    Finset.disjoint_of_subset_right (hY_union ▸ Finset.subset_union_right) hdisj1_02
  have hUH : X 1 ∪ Ya ∪ Yb = H := by
    rw [Finset.union_assoc, hY_union, ← hX.2, univ_fin3_biUnion]
    ext x; simp [or_left_comm]
  let P2 := mkAlloc3 (X 1) Ya Yb
  have hP2_alloc : IsBundleAllocation H P2 :=
    isBundleAllocation_mkAlloc3 hX1_Ya hX1_Yb hY_disj hUH
  have hFa_P2 : IsEFXFeasible3 (w a) P2 1 := by
    intro j
    match j with
    | ⟨0, _⟩ => exact le_trans (remVal_le_bundleVal (hw a) (X 1)) (le_of_lt hYa_gt)
    | ⟨1, _⟩ => exact remVal_le_bundleVal (hw a) Ya
    | ⟨2, _⟩ => exact hYa_rem
  have hFb_P2 : IsEFXFeasible3 (w b) P2 2 := by
    intro j
    match j with
    | ⟨0, _⟩ => exact le_trans (remVal_le_bundleVal (hw b) (X 1)) (le_of_lt hYb_gt)
    | ⟨1, _⟩ => exact le_trans (remVal_le_bundleVal (hw b) Ya) hYb_ge
    | ⟨2, _⟩ => exact remVal_le_bundleVal (hw b) Yb
  by_cases h0_Ya : remVal (w 0) Ya ≤ bundleVal (w 0) (X 1)
  · by_cases h0_Yb : remVal (w 0) Yb ≤ bundleVal (w 0) (X 1)
    · have hF0_P2 : IsEFXFeasible3 (w 0) P2 0 := by
        intro j
        match j with
        | ⟨0, _⟩ => exact remVal_le_bundleVal (hw 0) (X 1)
        | ⟨1, _⟩ => exact h0_Ya
        | ⟨2, _⟩ => exact h0_Yb
      exact Or.inl (assign_efx_of_feasible hw hP2_alloc hab 0 1 2
        (by decide) (by decide) (by decide) hcov_012 hF0_P2 hFa_P2 hFb_P2)
    · push Not at h0_Yb
      -- Trim `Yb` for `w 0` above `V_0(X 1)`, merge remainder into `Ya` (EFX-feasible for `w a`)
      have h1_nn : 0 ≤ bundleVal (w 0) (X 1) := le_of_lt (lt_trans h0_pos h01_lt)
      have hYb_val : bundleVal (w 0) (X 1) < bundleVal (w 0) Yb :=
        lt_of_lt_of_le h0_Yb (remVal_le_bundleVal (hw 0) Yb)
      rcases exists_min_subset_gt (w 0) h1_nn hYb_val with ⟨Z, hZ_sub, _, hZ_gt, hZ_rem, _⟩
      let C'' := Ya ∪ (Yb \ Z)
      have hUH_swap : X 1 ∪ Yb ∪ Ya = H := by
        rw [Finset.union_assoc, Finset.union_comm Yb Ya, ← Finset.union_assoc, hUH]
      have hAlloc'' : IsBundleAllocation H (mkAlloc3 (X 1) Z C'') :=
        partition_trim_merge hX1_Yb hX1_Ya hY_disj.symm hUH_swap hZ_sub
      have hCa : IsEFXFeasible3 (w a) (mkAlloc3 (X 1) Z C'') 2 := by
        have hC_ge : bundleVal (w a) Ya ≤ bundleVal (w a) C'' :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => hw a x)
        intro j
        match j with
        | ⟨0, _⟩ => exact le_trans (hFa_P2 0) hC_ge
        | ⟨1, _⟩ => exact le_trans (remVal_mono (hw a) hZ_sub) (le_trans hYa_rem hC_ge)
        | ⟨2, _⟩ => exact remVal_le_bundleVal (hw a) C''
      have hC_feas : IsEFXFeasible3 (w 1) (mkAlloc3 (X 1) Z C'') 2 ∨
          IsEFXFeasible3 (w 2) (mkAlloc3 (X 1) Z C'') 2 := by
        rcases ha_or with rfl | rfl
        · exact Or.inl hCa
        · exact Or.inr hCa
      exact Or.inr (exists_aac3_gt_of_trim hw_pos (hw_nd 0) h0_pos hAlloc'' h01_lt
        (lt_trans h01_lt hZ_gt) hZ_rem (le_trans (remVal_le_bundleVal (hw 0) (X 1)) (le_of_lt hZ_gt)) hC_feas)
  · push Not at h0_Ya
    -- Trim `Ya` for `w 0` above `V_0(X 1)`, merge remainder into `Yb` (EFX-feasible for `w b`)
    have h1_nn : 0 ≤ bundleVal (w 0) (X 1) := le_of_lt (lt_trans h0_pos h01_lt)
    have hYa_val : bundleVal (w 0) (X 1) < bundleVal (w 0) Ya :=
      lt_of_lt_of_le h0_Ya (remVal_le_bundleVal (hw 0) Ya)
    rcases exists_min_subset_gt (w 0) h1_nn hYa_val with ⟨Z, hZ_sub, _, hZ_gt, hZ_rem, _⟩
    let C'' := Yb ∪ (Ya \ Z)
    have hAlloc'' : IsBundleAllocation H (mkAlloc3 (X 1) Z C'') :=
      partition_trim_merge hX1_Ya hX1_Yb hY_disj hUH hZ_sub
    have hCb : IsEFXFeasible3 (w b) (mkAlloc3 (X 1) Z C'') 2 := by
      have hC_ge : bundleVal (w b) Yb ≤ bundleVal (w b) C'' :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => hw b x)
      intro j
      match j with
      | ⟨0, _⟩ => exact le_trans (hFb_P2 0) hC_ge
      | ⟨1, _⟩ => exact le_trans (remVal_mono (hw b) hZ_sub) (le_trans (hFb_P2 1) hC_ge)
      | ⟨2, _⟩ => exact remVal_le_bundleVal (hw b) C''
    have hC_feas : IsEFXFeasible3 (w 1) (mkAlloc3 (X 1) Z C'') 2 ∨
        IsEFXFeasible3 (w 2) (mkAlloc3 (X 1) Z C'') 2 := by
      rcases hb_or with rfl | rfl
      · exact Or.inl hCb
      · exact Or.inr hCb
    exact Or.inr (exists_aac3_gt_of_trim hw_pos (hw_nd 0) h0_pos hAlloc'' h01_lt
      (lt_trans h01_lt hZ_gt) hZ_rem (le_trans (remVal_le_bundleVal (hw 0) (X 1)) (le_of_lt hZ_gt)) hC_feas)

/-- **Complete 3-Agent `IsEFX0` Bundle Partition under Positive Tie-Free Valuations**:
For every finite good subset `H : Finset G` and strictly positive subset-sum tie-free additive
valuations `w : Fin 3 → G → ℝ`, `H` admits a complete 3-agent `IsEFX0` partition. -/
theorem exists_bundle_efx0_three_agents_pos_nondeg {w : Fin 3 → G → ℝ}
    (hw_pos : ∀ i g, 0 < w i g)
    (hw_nd : ∀ i : Fin 3, ∀ A B : Finset G, A ≠ B → bundleVal (w i) A ≠ bundleVal (w i) B)
    (H : Finset G) :
    ∃ X : Fin 3 → Finset G, IsBundleAllocation H X ∧ IsEFX0 w X := by
  have hw : IsNonnegProfile w := fun i g => le_of_lt (hw_pos i g)
  by_cases hlt3 : H.card < 3
  · exact exists_bundle_efx0_three_of_card_lt_three hw hlt3
  push Not at hlt3
  -- Construct initial nonempty 3-partition `P₀` of `H` (`3 ≤ H.card`)
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  rcases hH_ne with ⟨g₀, hg₀⟩
  have hH1_card : 2 ≤ (H.erase g₀).card := by
    have hc := Finset.card_erase_of_mem hg₀; omega
  have hH1_ne : (H.erase g₀).Nonempty := Finset.card_pos.mp (by omega)
  rcases hH1_ne with ⟨g₁, hg₁⟩
  have hg₁_H : g₁ ∈ H := Finset.mem_of_mem_erase hg₁
  have hg₁_ne₀ : g₁ ≠ g₀ := Finset.ne_of_mem_erase hg₁
  let R₀ : Finset G := (H.erase g₀).erase g₁
  have hR₀_ne : R₀.Nonempty := by
    have hc := Finset.card_erase_of_mem hg₁
    exact Finset.card_pos.mp (by dsimp [R₀]; omega)
  let P₀ := mkAlloc3 {g₀} {g₁} R₀
  have hP₀_alloc : IsBundleAllocation H P₀ := by
    refine isBundleAllocation_mkAlloc3 (Finset.disjoint_singleton.mpr hg₁_ne₀.symm)
      (Finset.disjoint_singleton_left.mpr (by dsimp [R₀]; simp))
      (Finset.disjoint_singleton_left.mpr (by dsimp [R₀]; simp)) ?_
    ext x
    simp only [R₀, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    by_cases hx0 : x = g₀
    · subst hx0; simp [hg₀]
    · by_cases hx1 : x = g₁
      · subst hx1; simp [hg₁_H]
      · simp [hx0, hx1]
  have hP₀_pos : 0 < minVal3 (w 0) P₀ := by
    rw [lt_minVal3_iff]
    intro i
    match i with
    | ⟨0, _⟩ => simpa [P₀] using hw_pos 0 g₀
    | ⟨1, _⟩ => simpa [P₀] using hw_pos 0 g₁
    | ⟨2, _⟩ =>
      rcases hR₀_ne with ⟨r, hr⟩
      have hr_pos : 0 < w 0 r := hw_pos 0 r
      have hrest : 0 ≤ bundleVal (w 0) (R₀.erase r) :=
        Finset.sum_nonneg fun x _ => hw 0 x
      have hins := Finset.insert_erase hr
      dsimp [P₀]
      rw [← hins, bundleVal_insert (w 0) (Finset.notMem_erase r R₀)]
      linarith
  rcases exists_aac3_of_pr3 hw_pos (hw_nd 0) hP₀_alloc hP₀_pos with ⟨Z₀, hZ₀_inv, _, _⟩
  let dom : Finset (Fin 3 → Finset G) := (allPartitions3 H).filter (IsAAC3Inv w H)
  have hZ₀_dom : Z₀ ∈ dom :=
    Finset.mem_filter.mpr ⟨mem_allPartitions3.mpr hZ₀_inv.1, hZ₀_inv⟩
  rcases Finset.exists_max_image dom (phi3 (w 0)) ⟨Z₀, hZ₀_dom⟩ with ⟨X, hX_dom, hX_max⟩
  have hX_inv : IsAAC3Inv w H X := (Finset.mem_filter.mp hX_dom).2
  -- Orient `X 0` and `X 1` so `V_0(X 0) < V_0(X 1)` while preserving `IsAAC3Inv` and `phi3`
  have hOrient : ∃ X' : Fin 3 → Finset G,
      IsAAC3Inv w H X' ∧ phi3 (w 0) X' = phi3 (w 0) X ∧
      bundleVal (w 0) (X' 0) < bundleVal (w 0) (X' 1) := by
    have h0_pos : 0 < bundleVal (w 0) (X 0) := lt_of_lt_of_le hX_inv.2.1 (min_le_left _ _)
    have h1_pos : 0 < bundleVal (w 0) (X 1) := lt_of_lt_of_le hX_inv.2.1 (min_le_right _ _)
    have hX0_ne : (X 0).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem] at h0_pos
      simp [bundleVal] at h0_pos
    have h01_ne_set : X 0 ≠ X 1 := by
      intro hEq; rcases hX0_ne with ⟨x, hx0⟩
      exact Finset.disjoint_left.mp (hX_inv.1.1 0 1 (by decide)) hx0 (hEq ▸ hx0)
    have h01_ne_val : bundleVal (w 0) (X 0) ≠ bundleVal (w 0) (X 1) := hw_nd 0 _ _ h01_ne_set
    rcases lt_or_gt_of_ne h01_ne_val with hlt | hgt
    · exact ⟨X, hX_inv, rfl, hlt⟩
    · let X' := mkAlloc3 (X 1) (X 0) (X 2)
      have hcov : ∀ k : Fin 3, k = 1 ∨ k = 0 ∨ k = 2 := fun k => by
        match k with | ⟨0, _⟩ => right; left; rfl | ⟨1, _⟩ => left; rfl | ⟨2, _⟩ => right; right; rfl
      have hX'_alloc : IsBundleAllocation H X' :=
        isBundleAllocation_perm_of H hX_inv.1 1 0 2 (by decide) (by decide) (by decide) hcov
      have hphi_eq : phi3 (w 0) X' = phi3 (w 0) X := by dsimp [phi3, X']; exact min_comm _ _
      have hmap : ∀ j : Fin 3, ∃ q : Fin 3, X' j = X q := fun j => by
        match j with | ⟨0, _⟩ => exact ⟨1, rfl⟩ | ⟨1, _⟩ => exact ⟨0, rfl⟩ | ⟨2, _⟩ => exact ⟨2, rfl⟩
      refine ⟨X', ⟨hX'_alloc, hphi_eq ▸ hX_inv.2.1, ?_, ?_, ?_⟩, hphi_eq, hgt⟩
      · intro j; rcases hmap j with ⟨q, hq⟩; rw [hq]; exact hX_inv.2.2.2.1 q
      · intro j; rcases hmap j with ⟨q, hq⟩; rw [hq]; exact hX_inv.2.2.1 q
      · rcases hX_inv.2.2.2.2 with h1 | h2
        · refine Or.inl fun j => ?_; rcases hmap j with ⟨q, hq⟩; rw [hq]; exact h1 q
        · refine Or.inr fun j => ?_; rcases hmap j with ⟨q, hq⟩; rw [hq]; exact h2 q
  rcases hOrient with ⟨X', hX'_inv, hphi_eq, h01_lt⟩
  have hphi_X' : phi3 (w 0) X' = bundleVal (w 0) (X' 0) := min_eq_left (le_of_lt h01_lt)
  have h0'_pos : 0 < bundleVal (w 0) (X' 0) := hphi_X' ▸ hX'_inv.2.1
  have hstep :
      (∃ Z : Fin 3 → Finset G, IsBundleAllocation H Z ∧ IsEFX0 w Z) ∨
      (∃ W : Fin 3 → Finset G, IsAAC3Inv w H W ∧ bundleVal (w 0) (X' 0) < phi3 (w 0) W) := by
    rcases hX'_inv.2.2.2.2 with hF1 | hF2
    · exact aac3_step_or_efx0 hw_pos hw_nd hX'_inv.1 h0'_pos h01_lt
        hX'_inv.2.2.1 hX'_inv.2.2.2.1 (a := 1) (b := 2) (Or.inl ⟨rfl, rfl⟩) hF1
    · exact aac3_step_or_efx0 hw_pos hw_nd hX'_inv.1 h0'_pos h01_lt
        hX'_inv.2.2.1 hX'_inv.2.2.2.1 (a := 2) (b := 1) (Or.inr ⟨rfl, rfl⟩) hF2
  rcases hstep with hdone | ⟨W, hW_inv, hW_gt⟩
  · exact hdone
  · have hW_dom : W ∈ dom :=
      Finset.mem_filter.mpr ⟨mem_allPartitions3.mpr hW_inv.1, hW_inv⟩
    have hW_le : phi3 (w 0) W ≤ phi3 (w 0) X := hX_max W hW_dom
    linarith [hphi_eq, hphi_X', hW_gt, hW_le]

end AACSection4

section ThreeAgentsMain

/-- **Complete Strong `EFX₀` Existence for Three Additive Agents over `ℝ`**
(Chaudhury–Garg–Mehlhorn, *JACM* 2024; Akrami et al., *Oper. Res.* 2024/2025):
For every finite set of indivisible goods `G` and nonnegative additive valuation profile
`v : Fin 3 → G → ℝ`, there exists a complete `IsEFX0` allocation. -/
theorem exists_complete_efx0_three_agents_real {G : Type*} [Fintype G] [DecidableEq G]
    (v : Fin 3 → G → ℝ) (hv : IsNonnegProfile v) :
    ∃ X : Fin 3 → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X := by
  by_cases hempty : IsEmpty G
  · have : IsEmpty G := hempty
    exact exists_complete_efx0_of_isEmpty v
  · have : Nonempty G := not_isEmpty_iff.mp hempty
    rcases exists_normalized_pos_nondeg_reduction v hv with ⟨vBar, hvBar, hpull⟩
    have hvBar_nd : ∀ i : Fin 3, ∀ A B : Finset G, A ≠ B → bundleVal (vBar i) A ≠ bundleVal (vBar i) B :=
      fun i _ _ hne => hvBar.2.2.bundleVal_ne_of_ne i hne
    rcases exists_bundle_efx0_three_agents_pos_nondeg hvBar.1 hvBar_nd Finset.univ with
      ⟨X, hX_alloc, hX_efx⟩
    exact ⟨X, hX_alloc, hpull X hX_efx⟩

/-- **Complete Strong `EFX₀` Existence for Three Additive Agents over `ℤ`**:
For every finite set of indivisible goods `G` and nonnegative integer additive valuation profile
`v : Fin 3 → G → ℤ`, there exists a complete `IsEFX0` allocation. -/
theorem exists_complete_efx0_three_agents_int {G : Type*} [Fintype G] [DecidableEq G]
    (v : Fin 3 → G → ℤ) (hv : IsNonnegProfile v) :
    ∃ X : Fin 3 → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X :=
  exists_complete_efx0_int_of_real exists_complete_efx0_three_agents_real v hv

end ThreeAgentsMain

end TruthMines.Core.GameTheory.AdditiveEFX

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Core.GameTheory.AdditiveEFX.Basic

/-!
# Max-After-One-Removal Valuation (`remVal`) and Two-Sided Seeded `PR-2`

This module develops the bundle-level removal operator `remVal u S = max_{g ∈ S} v_u(S \ {g})`
and proves the two-sided seeded Plaut–Roughgarden 2-agent split theorem (`exists_seeded_pr2_split`):

- `remVal u S` and `isEFX0_iff_remVal_le`: reformulates `IsEFX0 v X` for nonnegative valuations as
  `∀ i j, remVal (v i) (X j) ≤ bundleVal (v i) (X i)`.
- `remVal_erase_le_sub` and `two_min_subtraction_bound`: exact removal-value upper bounds under
  single-item deletion and nonempty two-way partitions.
- `exists_seeded_pr2_split`: starting from any disjoint pair `(A₀, C₀)` with
  `bundleVal u C₀ < remVal u A₀` under strictly positive item values `u`, maximizing the minimum
  bundle potential `min (bundleVal u P) (bundleVal u ((A₀ ∪ C₀) \ P))` over `(A₀ ∪ C₀).powerset`
  yields a nonempty 2-EFX partition `(T₁, T₂)` of `A₀ ∪ C₀` strictly improving upon
  `bundleVal u C₀` on both parts and satisfying the sharp 2-EFX floor
  `min((1/3) V_u(M), V_u(M) - max_{g ∈ M} u(g))`.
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

/-- Universal single-item removal bound: for any `e ∈ B` with `(B.erase e).Nonempty`,
`remVal u (B.erase e) ≤ remVal u B - u e`. -/
theorem remVal_erase_le_sub (u : G → ℝ) {B : Finset G} {e : G}
    (he : e ∈ B) (hne : (B.erase e).Nonempty) :
    remVal u (B.erase e) ≤ remVal u B - u e := by
  rcases exists_mem_remVal_eq u hne with ⟨g, hg_er, hEq, _, _⟩
  have hgB : g ∈ B := Finset.mem_of_mem_erase hg_er
  have hge : g ≠ e := Finset.ne_of_mem_erase hg_er
  have he_er : e ∈ B.erase g := Finset.mem_erase.mpr ⟨hge.symm, he⟩
  have hcomm : (B.erase e).erase g = (B.erase g).erase e := by
    ext x
    simp [and_left_comm]
  have hadd := bundleVal_erase_add u he_er
  have hle : bundleVal u (B.erase g) ≤ remVal u B := bundleVal_erase_le_remVal u hgB
  rw [← hcomm, hEq] at hadd
  linarith

/-- Two-minimum subtraction bound for any disjoint nonempty split `(T₁, T₂)`. -/
theorem two_min_subtraction_bound {u : G → ℝ} (hu : ∀ g, 0 ≤ u g)
    {T₁ T₂ : Finset G} (hdisj : Disjoint T₁ T₂) (h1 : T₁.Nonempty) (h2 : T₂.Nonempty) :
    ∃ g₁ ∈ T₁, ∃ g₂ ∈ T₂, g₁ ≠ g₂ ∧
      remVal u T₁ ≤ bundleVal u (T₁ ∪ T₂) - u g₁ - u g₂ := by
  rcases exists_mem_remVal_eq u h1 with ⟨g₁, hg₁, _, hsum1, _⟩
  rcases h2 with ⟨g₂, hg₂⟩
  have hne : g₁ ≠ g₂ := fun hEq => Finset.disjoint_left.mp hdisj hg₁ (hEq ▸ hg₂)
  have hg₂_le : u g₂ ≤ bundleVal u T₂ := by
    have hrest : 0 ≤ bundleVal u (T₂.erase g₂) := Finset.sum_nonneg fun x _ => hu x
    have hadd := bundleVal_erase_add u hg₂
    linarith
  have hunion := bundleVal_union_of_disjoint u hdisj
  refine ⟨g₁, hg₁, g₂, hg₂, hne, ?_⟩
  linarith

end RemVal

section SeededPR2

variable {G : Type*} [DecidableEq G]

theorem card_ge_two_min_le_half {u : G → ℝ} (hu : ∀ x, 0 ≤ u x) {S : Finset G}
    (hcard : 2 ≤ S.card) {g : G} (hg : g ∈ S) (hmin : ∀ x ∈ S, u g ≤ u x) :
    2 * u g ≤ bundleVal u S := by
  have hne : (S.erase g).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hg]
    omega
  rcases hne with ⟨h, hh⟩
  have hhS : h ∈ S := Finset.mem_of_mem_erase hh
  have hgh : u g ≤ u h := hmin h hhS
  have hrest : 0 ≤ bundleVal u ((S.erase g).erase h) := Finset.sum_nonneg fun x _ => hu x
  have h1 := bundleVal_erase_add u hh
  have h2 := bundleVal_erase_add u hg
  linarith

/-- Sharp 2-EFX floor: any nonempty 2-EFX partition `(T₁, T₂)` of `M` satisfies
`min(V_u(T₁), V_u(T₂)) ≥ (1/3) V_u(M)` or `≥ V_u(M) - u(g)` for some `g ∈ M`. -/
theorem two_efx_sharp_floor {u : G → ℝ} (hu : ∀ x, 0 ≤ u x)
    {T₁ T₂ : Finset G} (hdisj : Disjoint T₁ T₂) (h1 : T₁.Nonempty) (h2 : T₂.Nonempty)
    (hefx12 : remVal u T₁ ≤ bundleVal u T₂) (hefx21 : remVal u T₂ ≤ bundleVal u T₁) :
    (1 / 3 : ℝ) * bundleVal u (T₁ ∪ T₂) ≤ min (bundleVal u T₁) (bundleVal u T₂) ∨
      ∃ g ∈ T₁ ∪ T₂, bundleVal u (T₁ ∪ T₂) - u g ≤ min (bundleVal u T₁) (bundleVal u T₂) := by
  have hunion : bundleVal u (T₁ ∪ T₂) = bundleVal u T₁ + bundleVal u T₂ :=
    bundleVal_union_of_disjoint u hdisj
  by_cases hle : bundleVal u T₁ ≤ bundleVal u T₂
  · have hmin_eq : min (bundleVal u T₁) (bundleVal u T₂) = bundleVal u T₁ := min_eq_left hle
    rw [hmin_eq]
    by_cases hc2 : 2 ≤ T₂.card
    · left
      rcases exists_mem_remVal_eq u h2 with ⟨g, hg2, _, hsum2, hmin2⟩
      have h2g := card_ge_two_min_le_half hu hc2 hg2 hmin2
      linarith
    · right
      rcases h2 with ⟨g, hg2⟩
      have hcard1 : T₂.card = 1 := by
        have hpos : 0 < T₂.card := Finset.card_pos.mpr ⟨g, hg2⟩
        omega
      have hT2_eq : T₂ = {g} := Finset.card_eq_one.mp hcard1 |> Exists.elim <| fun x hx => by
        rw [hx] at hg2 ⊢
        simp [Finset.mem_singleton.mp hg2]
      refine ⟨g, Finset.mem_union_right T₁ hg2, ?_⟩
      rw [hunion, hT2_eq, bundleVal_singleton]
      linarith
  · push Not at hle
    have hmin_eq : min (bundleVal u T₁) (bundleVal u T₂) = bundleVal u T₂ :=
      min_eq_right (le_of_lt hle)
    rw [hmin_eq]
    by_cases hc1 : 2 ≤ T₁.card
    · left
      rcases exists_mem_remVal_eq u h1 with ⟨g, hg1, _, hsum1, hmin1⟩
      have h2g := card_ge_two_min_le_half hu hc1 hg1 hmin1
      linarith
    · right
      rcases h1 with ⟨g, hg1⟩
      have hcard1 : T₁.card = 1 := by
        have hpos : 0 < T₁.card := Finset.card_pos.mpr ⟨g, hg1⟩
        omega
      have hT1_eq : T₁ = {g} := Finset.card_eq_one.mp hcard1 |> Exists.elim <| fun x hx => by
        rw [hx] at hg1 ⊢
        simp [Finset.mem_singleton.mp hg1]
      refine ⟨g, Finset.mem_union_left T₂ hg1, ?_⟩
      rw [hunion, hT1_eq, bundleVal_singleton]
      linarith

/-- **Two-Sided Seeded `PR-2` Theorem**:
Given strictly positive item values `u` and disjoint bundles `A₀, C₀` with
`bundleVal u C₀ < remVal u A₀`, maximizing `min(V_u(P), V_u((A₀ ∪ C₀) \ P))` yields a nonempty
2-EFX partition `(T₁, T₂)` of `A₀ ∪ C₀` strictly improving upon `bundleVal u C₀` on both bundles
and satisfying the sharp 2-EFX floor. -/
theorem exists_seeded_pr2_split {u : G → ℝ} (hu : ∀ g, 0 < u g)
    {A₀ C₀ : Finset G} (hdisj : Disjoint A₀ C₀) (htrig : bundleVal u C₀ < remVal u A₀) :
    ∃ T₁ T₂ : Finset G,
      Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = A₀ ∪ C₀ ∧
      T₁.Nonempty ∧ T₂.Nonempty ∧
      bundleVal u C₀ < bundleVal u T₁ ∧ bundleVal u C₀ < bundleVal u T₂ ∧
      remVal u T₁ ≤ bundleVal u T₂ ∧ remVal u T₂ ≤ bundleVal u T₁ ∧
      ((1 / 3 : ℝ) * bundleVal u (A₀ ∪ C₀) ≤ min (bundleVal u T₁) (bundleVal u T₂) ∨
        ∃ g ∈ A₀ ∪ C₀, bundleVal u (A₀ ∪ C₀) - u g ≤ min (bundleVal u T₁) (bundleVal u T₂)) := by
  have hu_nn : ∀ g, 0 ≤ u g := fun g => le_of_lt (hu g)
  have hC0_nn : 0 ≤ bundleVal u C₀ := Finset.sum_nonneg fun g _ => hu_nn g
  have hA0_ne : A₀.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, remVal_empty] at htrig
    linarith
  rcases exists_mem_remVal_eq u hA0_ne with ⟨g₀, hg₀, hrem₀, _, _⟩
  let M : Finset G := A₀ ∪ C₀
  let P₁ : Finset G := A₀.erase g₀
  have hP₁_sub : P₁ ⊆ M := subset_trans (Finset.erase_subset g₀ A₀) Finset.subset_union_left
  have hP₁_mem : P₁ ∈ M.powerset := Finset.mem_powerset.mpr hP₁_sub
  have hg₀_not_C₀ : g₀ ∉ C₀ := Finset.disjoint_left.mp hdisj hg₀
  have hM_sdiff_P₁ : M \ P₁ = insert g₀ C₀ := by
    ext x
    simp only [M, P₁, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases hxg : x = g₀
    · subst hxg
      simp [hg₀, hg₀_not_C₀]
    · have hnotC : x ∈ C₀ → x ∉ A₀ := fun hxC hxA => Finset.disjoint_left.mp hdisj hxA hxC
      tauto
  let Φ : Finset G → ℝ := fun P => min (bundleVal u P) (bundleVal u (M \ P))
  have hΦ_P₁ : bundleVal u C₀ < Φ P₁ := by
    dsimp [Φ]
    rw [lt_min_iff, hM_sdiff_P₁, bundleVal_insert u hg₀_not_C₀]
    have hg₀_pos : 0 < u g₀ := hu g₀
    refine ⟨?_, by linarith⟩
    dsimp [P₁]
    linarith
  rcases Finset.exists_max_image M.powerset Φ ⟨P₁, hP₁_mem⟩ with ⟨T₁, hT₁_mem, hT₁_max⟩
  have hT₁_sub : T₁ ⊆ M := Finset.mem_powerset.mp hT₁_mem
  let T₂ : Finset G := M \ T₁
  have hdisj_T : Disjoint T₁ T₂ := Finset.disjoint_sdiff
  have hunion_T : T₁ ∪ T₂ = M := Finset.union_sdiff_of_subset hT₁_sub
  have hΦ_T₁ : bundleVal u C₀ < Φ T₁ := lt_of_lt_of_le hΦ_P₁ (hT₁_max P₁ hP₁_mem)
  have hT₁_gt : bundleVal u C₀ < bundleVal u T₁ := (lt_min_iff.mp hΦ_T₁).1
  have hT₂_gt : bundleVal u C₀ < bundleVal u T₂ := (lt_min_iff.mp hΦ_T₁).2
  have h0_empty : bundleVal u (∅ : Finset G) = 0 := by simp [bundleVal]
  have hT₁_ne : T₁.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, h0_empty] at hT₁_gt
    linarith
  have hT₂_ne : T₂.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, h0_empty] at hT₂_gt
    linarith
  have hefx12 : remVal u T₁ ≤ bundleVal u T₂ := by
    by_contra hnot
    push Not at hnot
    rcases exists_mem_remVal_eq u hT₁_ne with ⟨g, hg1, hEq1, _, _⟩
    let T' : Finset G := T₁.erase g
    have hT'_mem : T' ∈ M.powerset :=
      Finset.mem_powerset.mpr (subset_trans (Finset.erase_subset g T₁) hT₁_sub)
    have hg_not_T₂ : g ∉ T₂ := Finset.disjoint_left.mp hdisj_T hg1
    have hgM : g ∈ M := hT₁_sub hg1
    have hsdiff_T' : M \ T' = insert g T₂ := by
      ext x
      simp only [T', T₂, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hxg : x = g
      · subst hxg; simp [hgM]
      · tauto
    have hgt1 : bundleVal u T₂ < bundleVal u T' := by dsimp [T']; linarith
    have hgt2 : bundleVal u T₂ < bundleVal u (M \ T') := by
      rw [hsdiff_T', bundleVal_insert u hg_not_T₂]
      have hpos := hu g
      linarith
    have hΦ_T' : bundleVal u T₂ < Φ T' := lt_min hgt1 hgt2
    have hΦ_le : Φ T' ≤ Φ T₁ := hT₁_max T' hT'_mem
    have hΦ_le_T₂ : Φ T₁ ≤ bundleVal u T₂ := min_le_right _ _
    linarith
  have hefx21 : remVal u T₂ ≤ bundleVal u T₁ := by
    by_contra hnot
    push Not at hnot
    rcases exists_mem_remVal_eq u hT₂_ne with ⟨g, hg2, hEq2, _, _⟩
    let T' : Finset G := insert g T₁
    have hgM : g ∈ M := (Finset.mem_sdiff.mp hg2).1
    have hg_not_T₁ : g ∉ T₁ := (Finset.mem_sdiff.mp hg2).2
    have hT'_sub : T' ⊆ M := Finset.insert_subset_iff.mpr ⟨hgM, hT₁_sub⟩
    have hT'_mem : T' ∈ M.powerset := Finset.mem_powerset.mpr hT'_sub
    have hsdiff_T' : M \ T' = T₂.erase g := by
      ext x
      simp only [T', T₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hgt1 : bundleVal u T₁ < bundleVal u T' := by
      dsimp [T']
      rw [bundleVal_insert u hg_not_T₁]
      have hpos := hu g
      linarith
    have hgt2 : bundleVal u T₁ < bundleVal u (M \ T') := by
      rw [hsdiff_T']
      linarith
    have hΦ_T' : bundleVal u T₁ < Φ T' := lt_min hgt1 hgt2
    have hΦ_le : Φ T' ≤ Φ T₁ := hT₁_max T' hT'_mem
    have hΦ_le_T₁ : Φ T₁ ≤ bundleVal u T₁ := min_le_left _ _
    linarith
  have hfloor := two_efx_sharp_floor hu_nn hdisj_T hT₁_ne hT₂_ne hefx12 hefx21
  rw [hunion_T] at hfloor
  exact ⟨T₁, T₂, hdisj_T, hunion_T, hT₁_ne, hT₂_ne, hT₁_gt, hT₂_gt, hefx12, hefx21, hfloor⟩

end SeededPR2

end TruthMines.Core.GameTheory.AdditiveEFX

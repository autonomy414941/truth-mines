/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.ThreeAgentMMS.Defs

/-!
# Three-Agent Cut-and-Choose, Non-Unanimous Divider, and Singleton Reductions

This module establishes the three-agent structural reductions used in the `(12 / 13)`-MMS proof:

1. **Asymmetric 3-to-2 Lone-Bundle Reduction (`exists_three_agent_of_bundle_goods`)**:
   To allocate `M` among three agents `(π 0, π 1, π 2)` at thresholds `(t₀, t₁, t₂)`, it suffices
   to exhibit a bundle `S` worth `≥ t₀` to recipient `π 0` such that chooser `π 2` values
   `Finset.univ \ S` at `≥ 2 * t₂` and cutter `π 1` has a 2-way split `X ⊆ Finset.univ \ S` with
   both halves `≥ t₁`.
2. **Non-Unanimous Divider Theorem (`exists_three_agent_of_distinct_bundles_goods`)**:
   If divider `π 0` has a 3-partition `P` with all three bundles `≥ t₀` and the other two agents
   find two *distinct* bundles `P a` and `P b` (`a ≠ b`) worth `≥ t₁` and `≥ t₂`, permuting `P`
   satisfies all three agents simultaneously.
3. **Singleton Reduction R1 (`alphaMMSGoods_of_singleton`)**:
   On any nonnegative 3-agent goods instance (`α ≤ 1`), if some agent `i₀` values a single item `e`
   at `≥ α * maximinShare 3 (v i₀)`, then an `α`-MMS allocation exists immediately.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.ThreeAgentMMS

/-- Permuting the bundles of an `n`-partition by `τ : Equiv.Perm (Fin n)` preserves `IsPartition`. -/
lemma isPartition_comp_perm {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}
    {P : Fin n → Finset M} (hP : IsPartition n P) (τ : Equiv.Perm (Fin n)) :
    IsPartition n (fun i => P (τ i)) := by
  refine ⟨fun i j hij => hP.1 (τ i) (τ j) (τ.injective.ne hij), ?_⟩
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  rcases hP.exists_mem e with ⟨k, hk⟩
  exact ⟨τ.symm k, by simpa using hk⟩

/-- Construct a 3-partition assigning three pairwise disjoint covering sets `(S₀, S₁, S₂)` to
`(π 0, π 1, π 2)`. -/
def tripleRolePartition {M : Type*} (π : Equiv.Perm (Fin 3))
    (S₀ S₁ S₂ : Finset M) : Fin 3 → Finset M :=
  fun i =>
    match π.symm i with
    | 0 => S₀
    | 1 => S₁
    | 2 => S₂

@[simp]
lemma tripleRolePartition_apply_zero {M : Type*} (π : Equiv.Perm (Fin 3)) (S₀ S₁ S₂ : Finset M) :
    tripleRolePartition π S₀ S₁ S₂ (π 0) = S₀ := by
  simp [tripleRolePartition]

@[simp]
lemma tripleRolePartition_apply_one {M : Type*} (π : Equiv.Perm (Fin 3)) (S₀ S₁ S₂ : Finset M) :
    tripleRolePartition π S₀ S₁ S₂ (π 1) = S₁ := by
  simp [tripleRolePartition]

@[simp]
lemma tripleRolePartition_apply_two {M : Type*} (π : Equiv.Perm (Fin 3)) (S₀ S₁ S₂ : Finset M) :
    tripleRolePartition π S₀ S₁ S₂ (π 2) = S₂ := by
  simp [tripleRolePartition]

lemma isPartition_tripleRolePartition {M : Type*} [Fintype M] [DecidableEq M]
    (π : Equiv.Perm (Fin 3)) {S₀ S₁ S₂ : Finset M}
    (h01 : Disjoint S₀ S₁) (h02 : Disjoint S₀ S₂) (h12 : Disjoint S₁ S₂)
    (hU : S₀ ∪ S₁ ∪ S₂ = Finset.univ) :
    IsPartition 3 (tripleRolePartition π S₀ S₁ S₂) := by
  let B : Fin 3 → Finset M := fun
    | 0 => S₀
    | 1 => S₁
    | 2 => S₂
  have hB : IsPartition 3 B := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact h02
      · exact h01.symm
      · exact absurd rfl hij
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact absurd rfl hij
    · ext e
      have he : e ∈ S₀ ∪ S₁ ∪ S₂ := by rw [hU]; exact Finset.mem_univ e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      rcases Finset.mem_union.mp he with h01e | h2e
      · rcases Finset.mem_union.mp h01e with h0e | h1e
        · exact ⟨0, h0e⟩
        · exact ⟨1, h1e⟩
      · exact ⟨2, h2e⟩
  have heq : tripleRolePartition π S₀ S₁ S₂ = fun i => B (π.symm i) := by
    funext i
    simp only [tripleRolePartition]
    generalize π.symm i = k
    fin_cases k <;> rfl
  rw [heq]
  exact isPartition_comp_perm hB π.symm

/-- Decomposing `Finset.univ` into `S`, `X ⊆ Finset.univ \ S`, and `(Finset.univ \ S) \ X`. -/
lemma disjoint_cover_of_subset_compl {M : Type*} [Fintype M] [DecidableEq M]
    {S X : Finset M} (hX : X ⊆ Finset.univ \ S) :
    let Y := (Finset.univ \ S) \ X
    Disjoint S X ∧ Disjoint S Y ∧ Disjoint X Y ∧ S ∪ X ∪ Y = Finset.univ := by
  intro Y
  have hSX : Disjoint S X :=
    (Finset.sdiff_disjoint (s := S) (t := Finset.univ)).symm.mono_right hX
  have hSY : Disjoint S Y :=
    (Finset.sdiff_disjoint (s := S) (t := Finset.univ)).symm.mono_right Finset.sdiff_subset
  have hXY : Disjoint X Y := (Finset.sdiff_disjoint (s := X) (t := Finset.univ \ S)).symm
  have hXY_union : X ∪ Y = Finset.univ \ S := Finset.union_sdiff_of_subset hX
  have hU : S ∪ X ∪ Y = Finset.univ := by
    rw [Finset.union_assoc, hXY_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  exact ⟨hSX, hSY, hXY, hU⟩

/-- **Asymmetric 3-to-2 Lone-Bundle Allocation Theorem (Goods)**:
Given roles `π : Equiv.Perm (Fin 3)` (`π 0` recipient, `π 1` cutter, `π 2` chooser), thresholds
`t : Fin 3 → ℝ`, a bundle `S`, and `X ⊆ Finset.univ \ S` such that:
- `t (π 0) ≤ bundleVal (v (π 0)) S`,
- `t (π 1) ≤ bundleVal (v (π 1)) X` and `t (π 1) ≤ bundleVal (v (π 1)) ((Finset.univ \ S) \ X)`,
- `2 * t (π 2) ≤ bundleVal (v (π 2)) (Finset.univ \ S)`,
there exists a 3-partition `A` with `∀ i : Fin 3, t i ≤ bundleVal (v i) (A i)`. -/
theorem exists_three_agent_of_bundle_goods {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 3 → M → ℝ) (t : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3))
    {S X : Finset M} (hX : X ⊆ Finset.univ \ S)
    (hrec : t (π 0) ≤ bundleVal (v (π 0)) S)
    (hcutX : t (π 1) ≤ bundleVal (v (π 1)) X)
    (hcutY : t (π 1) ≤ bundleVal (v (π 1)) ((Finset.univ \ S) \ X))
    (hcho : 2 * t (π 2) ≤ bundleVal (v (π 2)) (Finset.univ \ S)) :
    ∃ A : Fin 3 → Finset M, IsPartition 3 A ∧ ∀ i : Fin 3, t i ≤ bundleVal (v i) (A i) := by
  let Y := (Finset.univ \ S) \ X
  rcases disjoint_cover_of_subset_compl hX with ⟨hSX, hSY, hXY, hU⟩
  have hsum_cho : bundleVal (v (π 2)) X + bundleVal (v (π 2)) Y =
      bundleVal (v (π 2)) (Finset.univ \ S) := by
    rw [← bundleVal_union_disjoint (v (π 2)) hXY, Finset.union_sdiff_of_subset hX]
  by_cases hY : t (π 2) ≤ bundleVal (v (π 2)) Y
  · refine ⟨tripleRolePartition π S X Y,
      isPartition_tripleRolePartition π hSX hSY hXY hU, fun i => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
    fin_cases k
    · simpa using hrec
    · simpa using hcutX
    · simpa using hY
  · have hX_cho : t (π 2) ≤ bundleVal (v (π 2)) X := by linarith
    have hU' : S ∪ Y ∪ X = Finset.univ := by
      rw [Finset.union_assoc, Finset.union_comm Y X, ← Finset.union_assoc, hU]
    refine ⟨tripleRolePartition π S Y X,
      isPartition_tripleRolePartition π hSY hSX hXY.symm hU', fun i => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
    fin_cases k
    · simpa using hrec
    · simpa using hcutY
    · simpa using hX_cho

/-- **Non-Unanimous Divider Theorem (Goods)**:
If divider `π 0` has a 3-partition `P` with all three bundles `≥ t (π 0)`, and agents `π 1`, `π 2`
find two *distinct* bundles `P a` and `P b` (`a ≠ b`) worth `≥ t (π 1)` and `≥ t (π 2)`
respectively, then assigning the third bundle `P (-(a + b))` to `π 0`, `P a` to `π 1`, and `P b`
to `π 2` satisfies all three agents. -/
theorem exists_three_agent_of_distinct_bundles_goods {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 3 → M → ℝ) (t : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3))
    {P : Fin 3 → Finset M} (hP : IsPartition 3 P)
    (hd : ∀ k : Fin 3, t (π 0) ≤ bundleVal (v (π 0)) (P k))
    {a b : Fin 3} (hab : a ≠ b)
    (ha : t (π 1) ≤ bundleVal (v (π 1)) (P a))
    (hb : t (π 2) ≤ bundleVal (v (π 2)) (P b)) :
    ∃ A : Fin 3 → Finset M, IsPartition 3 A ∧ ∀ i : Fin 3, t i ≤ bundleVal (v i) (A i) := by
  let c : Fin 3 := -(a + b)
  have hca : c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hU : P c ∪ P a ∪ P b = Finset.univ := by
    rw [← hP.2]
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ((he | he) | he)
      · exact ⟨c, he⟩
      · exact ⟨a, he⟩
      · exact ⟨b, he⟩
    · rintro ⟨k, hk⟩
      have hcov : k = c ∨ k = a ∨ k = b := by
        dsimp only [c]
        fin_cases a <;> fin_cases b <;> fin_cases k <;>
          first | exact absurd rfl hab | decide
      rcases hcov with rfl | rfl | rfl
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
  refine ⟨tripleRolePartition π (P c) (P a) (P b),
    isPartition_tripleRolePartition π (hP.1 c a hca.1) (hP.1 c b hca.2) (hP.1 a b hab) hU,
    fun i => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
  fin_cases k
  · simpa using hd c
  · simpa using ha
  · simpa using hb

/-- Removing any single item `e` from a 3-partition `P` whose bundles all have nonnegative value
`≥ μ` leaves two disjoint bundles partitioning `Finset.univ \ {e}` both of value `≥ μ`. -/
lemma twoWaySplit_compl_singleton {M : Type*} [Fintype M] [DecidableEq M]
    {w : M → ℝ} (hw : ∀ x, 0 ≤ w x) {μ : ℝ}
    {P : Fin 3 → Finset M} (hP : IsPartition 3 P) (hμ : ∀ k : Fin 3, μ ≤ bundleVal w (P k))
    (e : M) :
    ∃ X ⊆ Finset.univ \ ({e} : Finset M),
      μ ≤ bundleVal w X ∧ μ ≤ bundleVal w ((Finset.univ \ ({e} : Finset M)) \ X) := by
  rcases hP.exists_mem e with ⟨k₀, hk₀⟩
  let k₁ : Fin 3 := k₀ + 1
  let k₂ : Fin 3 := k₀ + 2
  have hk₁₀ : k₁ ≠ k₀ := by fin_cases k₀ <;> decide
  have hk₂₀ : k₂ ≠ k₀ := by fin_cases k₀ <;> decide
  have hk₂₁ : k₂ ≠ k₁ := by fin_cases k₀ <;> decide
  have hX_sub : P k₁ ⊆ Finset.univ \ ({e} : Finset M) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    rintro rfl
    exact Finset.disjoint_left.mp (hP.1 k₁ k₀ hk₁₀) hx hk₀
  have hY_sub : P k₂ ⊆ (Finset.univ \ ({e} : Finset M)) \ P k₁ := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    refine ⟨?_, fun hx1 => Finset.disjoint_left.mp (hP.1 k₂ k₁ hk₂₁) hx hx1⟩
    rintro rfl
    exact Finset.disjoint_left.mp (hP.1 k₂ k₀ hk₂₀) hx hk₀
  exact ⟨P k₁, hX_sub, hμ k₁, le_trans (hμ k₂) (bundleVal_mono hw hY_sub)⟩

/-- **Singleton Reduction R1**:
On any nonnegative 3-agent goods instance (`α ≤ 1`), if some agent `i₀` values a single item `e` at
`≥ α * maximinShare 3 (v i₀)`, then an `α`-MMS allocation exists immediately. -/
theorem alphaMMSGoods_of_singleton {M : Type*} [Fintype M] [DecidableEq M]
    {α : ℝ} (hα : α ≤ 1) (v : Fin 3 → M → ℝ) (hv : ∀ i x, 0 ≤ v i x)
    {i₀ : Fin 3} {e : M} (he : α * maximinShare 3 (v i₀) ≤ v i₀ e) :
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  have h3 : 0 < 3 := by decide
  rcases exists_isPartition_maximinShare h3 (v (π 1)) with ⟨P₁, hP₁, _, hP₁_val⟩
  rcases twoWaySplit_compl_singleton (hv (π 1)) hP₁ hP₁_val e with ⟨X, hX, hX₁, hY₁⟩
  rcases exists_isPartition_maximinShare h3 (v (π 2)) with ⟨P₂, hP₂, _, hP₂_val⟩
  rcases twoWaySplit_compl_singleton (hv (π 2)) hP₂ hP₂_val e with ⟨Z, hZ, hZ₂, hW₂⟩
  have hcho_sum : 2 * maximinShare 3 (v (π 2)) ≤
      bundleVal (v (π 2)) (Finset.univ \ ({e} : Finset M)) := by
    rcases disjoint_cover_of_subset_compl hZ with ⟨_, _, hZW, _⟩
    have h1 : bundleVal (v (π 2)) Z + bundleVal (v (π 2)) ((Finset.univ \ {e}) \ Z) =
        bundleVal (v (π 2)) (Finset.univ \ {e}) := by
      rw [← bundleVal_union_disjoint (v (π 2)) hZW, Finset.union_sdiff_of_subset hZ]
    linarith
  have hmms_cut_nn : 0 ≤ maximinShare 3 (v (π 1)) := maximinShare_nonneg 3 (hv (π 1))
  have hmms_cho_nn : 0 ≤ maximinShare 3 (v (π 2)) := maximinShare_nonneg 3 (hv (π 2))
  have hcut_α : α * maximinShare 3 (v (π 1)) ≤ maximinShare 3 (v (π 1)) := by nlinarith
  have hcho_α : 2 * (α * maximinShare 3 (v (π 2))) ≤ 2 * maximinShare 3 (v (π 2)) := by nlinarith
  rcases exists_three_agent_of_bundle_goods v (fun i => α * maximinShare 3 (v i)) π hX
    (by simpa [π] using he)
    (le_trans hcut_α hX₁) (le_trans hcut_α hY₁) (le_trans hcho_α hcho_sum) with
    ⟨A, hA_part, hA_val⟩
  exact ⟨A, hA_part, hA_val⟩

end TruthMines.Results.ThreeAgentMMS

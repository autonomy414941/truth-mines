/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

/-!
# Additive Indivisible-Goods Fair Division: Maximin Share Foundations

This module defines the standard model of indivisible-goods fair division among `n` agents with
equal entitlements and nonnegative additive valuations over an arbitrary finite item set `M`:

- `IsPartition n P`: an ordered `n`-partition `P : Fin n → Finset M` of `M` into pairwise disjoint
  bundles covering `Finset.univ`.
- `bundleVal v S`: additive bundle value `∑ e ∈ S, v e`.
- `proportionalShare n v`: `(∑ e : M, v e) / n`.
- `maximinShare n v`: Budish's (2011) maximin share for goods,
  `max_{P ∈ Partitions(n, M)} min_{k : Fin n} ∑ e ∈ P k, v e`.
- `IsAlphaMMSGoods α v A`: simultaneous multiplicative `α`-MMS guarantee (`∀ i, α * MMS_i ≤ v_i(A_i)`).
- `ThreeAgentAdditiveGoodsMMS α`: universal existence of an `α`-MMS allocation for three additive
  nonnegative agents over every finite set of indivisible goods `M`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ThreeAgentMMS

section Partitions

/-- An ordered `n`-partition of the finite item set `M` into `n` pairwise disjoint bundles whose
union is all of `M`. -/
def IsPartition {M : Type*} [Fintype M] [DecidableEq M] (n : ℕ) (P : Fin n → Finset M) : Prop :=
  (∀ i j : Fin n, i ≠ j → Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = Finset.univ

instance instDecidableIsPartition {M : Type*} [Fintype M] [DecidableEq M]
    (n : ℕ) (P : Fin n → Finset M) : Decidable (IsPartition n P) := by
  unfold IsPartition
  infer_instance

/-- Every item `e : M` belongs to at least one bundle of an `n`-partition `P`. -/
lemma IsPartition.exists_mem {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} {P : Fin n → Finset M} (hP : IsPartition n P) (e : M) :
    ∃ i : Fin n, e ∈ P i := by
  have he : e ∈ Finset.univ.biUnion P := by
    rw [hP.2]
    exact Finset.mem_univ e
  simpa [Finset.mem_biUnion] using he

/-- The trivial `n`-partition (`n > 0`) placing all items in bundle `0` and `∅` elsewhere. -/
def trivialPartition {M : Type*} [Fintype M] {n : ℕ} (hn : 0 < n) : Fin n → Finset M :=
  fun i => if i = ⟨0, hn⟩ then Finset.univ else ∅

lemma isPartition_trivialPartition {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 0 < n) : IsPartition n (trivialPartition (M := M) hn) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · simp only [trivialPartition]
    split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, trivialPartition]
    exact ⟨⟨0, hn⟩, by simp⟩

/-- The finite set of all `n`-partitions of `M`. -/
def partitionsFinset (M : Type*) [Fintype M] [DecidableEq M] (n : ℕ) :
    Finset (Fin n → Finset M) :=
  Finset.univ.filter (IsPartition n)

@[simp]
lemma mem_partitionsFinset {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} {P : Fin n → Finset M} :
    P ∈ partitionsFinset M n ↔ IsPartition n P := by
  simp [partitionsFinset]

lemma partitionsFinset_nonempty (M : Type*) [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 0 < n) : (partitionsFinset M n).Nonempty :=
  ⟨trivialPartition hn, mem_partitionsFinset.mpr (isPartition_trivialPartition hn)⟩

/-- Transporting an `n`-partition along an equivalence `σ : M₁ ≃ M₂`. -/
def mapPartition {M₁ M₂ : Type*} (σ : M₁ ≃ M₂) {n : ℕ}
    (P : Fin n → Finset M₁) : Fin n → Finset M₂ :=
  fun i => (P i).map σ.toEmbedding

lemma isPartition_mapPartition {M₁ M₂ : Type*} [Fintype M₁] [DecidableEq M₁]
    [Fintype M₂] [DecidableEq M₂] (σ : M₁ ≃ M₂) {n : ℕ} {P : Fin n → Finset M₁}
    (hP : IsPartition n P) : IsPartition n (mapPartition σ P) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro y hyi hyj
    simp only [mapPartition, Finset.mem_map_equiv] at hyi hyj
    exact Finset.disjoint_left.mp (hP.1 i j hij) hyi hyj
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mapPartition,
      Finset.mem_map_equiv]
    exact hP.exists_mem (σ.symm y)

end Partitions

section AdditiveShares

/-- Additive value of a bundle `S : Finset M` under item weights `v : M → ℝ`. -/
def bundleVal {M : Type*} (v : M → ℝ) (S : Finset M) : ℝ :=
  ∑ e ∈ S, v e

@[simp]
lemma bundleVal_empty {M : Type*} (v : M → ℝ) : bundleVal v ∅ = 0 := by
  simp [bundleVal]

@[simp]
lemma bundleVal_singleton {M : Type*} (v : M → ℝ) (e : M) : bundleVal v {e} = v e := by
  simp [bundleVal]

lemma bundleVal_nonneg {M : Type*} {v : M → ℝ} (hv : ∀ e, 0 ≤ v e) (S : Finset M) :
    0 ≤ bundleVal v S :=
  Finset.sum_nonneg fun e _ => hv e

lemma bundleVal_mono {M : Type*} {v : M → ℝ} (hv : ∀ e, 0 ≤ v e) {S T : Finset M} (hST : S ⊆ T) :
    bundleVal v S ≤ bundleVal v T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun e _ _ => hv e

lemma bundleVal_union_disjoint {M : Type*} [DecidableEq M] (v : M → ℝ) {S T : Finset M}
    (h : Disjoint S T) : bundleVal v (S ∪ T) = bundleVal v S + bundleVal v T :=
  Finset.sum_union h

lemma bundleVal_sdiff {M : Type*} [DecidableEq M] (v : M → ℝ) {S T : Finset M} (hST : S ⊆ T) :
    bundleVal v (T \ S) = bundleVal v T - bundleVal v S := by
  have hdisj : Disjoint (T \ S) S := Finset.sdiff_disjoint
  have hunion : (T \ S) ∪ S = T := Finset.sdiff_union_of_subset hST
  have := bundleVal_union_disjoint v hdisj
  rw [hunion] at this
  linarith

lemma bundleVal_map {M₁ M₂ : Type*} (σ : M₁ ≃ M₂) (v : M₂ → ℝ) (S : Finset M₁) :
    bundleVal v (S.map σ.toEmbedding) = bundleVal (fun x => v (σ x)) S := by
  simp [bundleVal]

/-- The sum of bundle values across an `n`-partition equals the grand-bundle value `∑ e : M, v e`. -/
lemma sum_bundleVal_of_isPartition {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} {P : Fin n → Finset M} (hP : IsPartition n P) (v : M → ℝ) :
    ∑ i : Fin n, bundleVal v (P i) = ∑ e : M, v e := by
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint P :=
    fun i _ j _ hij => hP.1 i j hij
  calc
    ∑ i : Fin n, bundleVal v (P i)
        = ∑ e ∈ Finset.univ.biUnion P, v e := (Finset.sum_biUnion hdisj).symm
    _ = ∑ e : M, v e := by rw [hP.2]

/-- Proportional share `(∑ e : M, v e) / n` of an additive valuation `v`. -/
noncomputable def proportionalShare {M : Type*} [Fintype M] (n : ℕ) (v : M → ℝ) : ℝ :=
  (∑ e : M, v e) / (n : ℝ)

/-- Minimum bundle value in an `n`-partition `P` (`n > 0`). -/
def minBundleVal {M : Type*} (v : M → ℝ) {n : ℕ} (hn : 0 < n) (P : Fin n → Finset M) : ℝ :=
  (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun k => bundleVal v (P k))

lemma minBundleVal_le {M : Type*} (v : M → ℝ) {n : ℕ} (hn : 0 < n)
    (P : Fin n → Finset M) (k : Fin n) :
    minBundleVal v hn P ≤ bundleVal v (P k) :=
  Finset.inf'_le _ (Finset.mem_univ k)

lemma le_minBundleVal_iff {M : Type*} (v : M → ℝ) {n : ℕ} (hn : 0 < n)
    (P : Fin n → Finset M) (μ : ℝ) :
    μ ≤ minBundleVal v hn P ↔ ∀ k : Fin n, μ ≤ bundleVal v (P k) := by
  simp [minBundleVal]

/-- Budish's `n`-agent **maximin share** (for goods):
`max_{P ∈ Partitions(n, M)} min_{k : Fin n} bundleVal v (P k)` (and `0` if `n = 0`). -/
def maximinShare {M : Type*} [Fintype M] [DecidableEq M] (n : ℕ) (v : M → ℝ) : ℝ :=
  if hn : 0 < n then
    (partitionsFinset M n).sup' (partitionsFinset_nonempty M hn) (minBundleVal v hn)
  else 0

/-- Any `n`-partition whose bundles all have value at least `μ` witnesses `μ ≤ maximinShare n v`. -/
lemma le_maximinShare_of_isPartition {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 0 < n) {P : Fin n → Finset M}
    (hP : IsPartition n P) {v : M → ℝ} {μ : ℝ} (hμ : ∀ k : Fin n, μ ≤ bundleVal v (P k)) :
    μ ≤ maximinShare n v := by
  simp only [maximinShare, hn, ↓reduceDIte]
  refine le_trans ((le_minBundleVal_iff v hn P μ).mpr hμ) ?_
  exact Finset.le_sup' (minBundleVal v hn) (mem_partitionsFinset.mpr hP)

/-- Attainment of `maximinShare n v` by an optimal `n`-partition (`n > 0`). -/
lemma exists_isPartition_maximinShare {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 0 < n) (v : M → ℝ) :
    ∃ P : Fin n → Finset M, IsPartition n P ∧
      minBundleVal v hn P = maximinShare n v ∧
      ∀ k : Fin n, maximinShare n v ≤ bundleVal v (P k) := by
  rcases Finset.exists_mem_eq_sup' (partitionsFinset_nonempty M hn) (minBundleVal v hn) with
    ⟨P, hPmem, hPeq⟩
  have hP : IsPartition n P := mem_partitionsFinset.mp hPmem
  have hval : maximinShare n v = minBundleVal v hn P := by
    simp only [maximinShare, hn, ↓reduceDIte, hPeq]
  refine ⟨P, hP, hval.symm, fun k => ?_⟩
  rw [hval]
  exact minBundleVal_le v hn P k

lemma maximinShare_nonneg {M : Type*} [Fintype M] [DecidableEq M]
    (n : ℕ) {v : M → ℝ} (hv : ∀ e, 0 ≤ v e) :
    0 ≤ maximinShare n v := by
  by_cases hn : 0 < n
  · refine le_maximinShare_of_isPartition hn (isPartition_trivialPartition hn) (fun k => ?_)
    exact bundleVal_nonneg hv _
  · simp [maximinShare, hn]

/-- For additive goods, `maximinShare n v ≤ proportionalShare n v` (`n > 0`). -/
lemma maximinShare_le_proportionalShare {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 0 < n) (v : M → ℝ) :
    maximinShare n v ≤ proportionalShare n v := by
  rcases exists_isPartition_maximinShare hn v with ⟨P, hP, _, hPk⟩
  have hsum : (n : ℝ) * maximinShare n v ≤ ∑ e : M, v e := by
    calc
      (n : ℝ) * maximinShare n v
          = ∑ _k : Fin n, maximinShare n v := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : Fin n, bundleVal v (P k) := Finset.sum_le_sum fun k _ => hPk k
      _ = ∑ e : M, v e := sum_bundleVal_of_isPartition hP v
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [proportionalShare, le_div_iff₀ hn_pos, mul_comm]
  exact hsum

/-- An allocation `A` is an `α`-maximin-share (`α`-MMS) allocation for additive goods `v` if `A`
partitions `M` and every agent `i` receives at least `α * maximinShare n (v i)`. -/
def IsAlphaMMSGoods {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (α : ℝ) (v : Fin n → M → ℝ) (A : Fin n → Finset M) : Prop :=
  IsPartition n A ∧ ∀ i : Fin n, α * maximinShare n (v i) ≤ bundleVal (v i) (A i)

/-- Universal existence of `α`-maximin-share (`α`-MMS) allocations for three agents with
nonnegative additive valuations over every finite set of indivisible goods `M`. -/
def ThreeAgentAdditiveGoodsMMS (α : ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] [DecidableEq M] (v : Fin 3 → M → ℝ),
    (∀ (i : Fin 3) (e : M), 0 ≤ v i e) →
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A

end AdditiveShares

end TruthMines.ThreeAgentMMS

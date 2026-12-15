/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Multiplicity-Vector Model, Strict-Order Perturbation, and Favorite-Round Lifting for Typed Goods

When indivisible goods belong to `t` homogeneous types (`τ : G → Fin t`, `v i g = w i (τ g)`),
complete strong `EFX₀` existence reduces without loss of generality to natural-number multiplicity
matrices `x : ι → Fin t → ℕ` whose column sums match the type inventory `m : Fin t → ℕ`.

This module establishes three load-bearing reductions for `t`-type `EFX₀` existence:

1. **Bundle–Multiplicity Equivalence (`exists_complete_efx0_typed_iff`)**:
   A typed valuation profile `v i g = w i (τ g)` admits a complete `EFX₀` bundle allocation
   `X : ι → Finset G` if and only if its multiplicity vector `typeInventory τ` admits a type-count
   allocation `x : ι → Fin t → ℕ` satisfying `IsTypeCountAlloc (typeInventory τ) x` and
   `IsTypeCountEFX0 w x`.
2. **Type-Preserving Strict-Order Positive Perturbation (`typedPerturb`)**:
   Scaling `w' i k = ((t + 1) * (M + 1)) * w i k + (k.val + 1)` (`M = ∑ k, m k`) makes all entries
   strictly positive (`0 < w' i k`), eliminates all intra-agent ties between distinct types
   (`k₁ ≠ k₂ → w' i k₁ ≠ w' i k₂`), and reflects `IsTypeCountEFX0 w' x` back to strong
   zero-tolerant `IsTypeCountEFX0 w x` (`isTypeCountEFX0_of_typedPerturb`).
3. **Favorite-Round Lifting (`isTypeCountEFX0_add_favRound`, `exists_typeCount_efx0_of_exhausted_fav`)**:
   Giving every agent one additional copy of her own `#1` favorite type preserves `IsTypeCountEFX0`,
   reducing arbitrary inventories `m : Fin t → ℕ` by strong induction on `∑ k, m k` to the base
   regime in which at least one favorite-active type `a` satisfies `m a < |{i : ι | fav i = a}|`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section GoodTypes

/-- Additive value `∑ k, (c k : ℤ) * u k` of a type-count bundle `c : Fin t → ℕ` under per-type
values `u : Fin t → ℤ`. -/
def typeVal {t : ℕ} (u : Fin t → ℤ) (c : Fin t → ℕ) : ℤ :=
  ∑ k : Fin t, (c k : ℤ) * u k

/-- Nonnegative per-type valuation matrix (`∀ i k, 0 ≤ w i k`). -/
def IsNonnegTypeProfile {ι : Type*} {t : ℕ} (w : ι → Fin t → ℤ) : Prop :=
  ∀ i : ι, ∀ k : Fin t, 0 ≤ w i k

/-- Strictly positive per-type valuation matrix (`∀ i k, 0 < w i k`). -/
def IsPosTypeProfile {ι : Type*} {t : ℕ} (w : ι → Fin t → ℤ) : Prop :=
  ∀ i : ι, ∀ k : Fin t, 0 < w i k

/-- Every agent assigns pairwise distinct values to distinct good types. -/
def IsStrictTypeOrder {ι : Type*} {t : ℕ} (w : ι → Fin t → ℤ) : Prop :=
  ∀ i : ι, ∀ ⦃k₁ k₂ : Fin t⦄, k₁ ≠ k₂ → w i k₁ ≠ w i k₂

/-- Multiplicity of each type `k : Fin t` under `τ : G → Fin t`. -/
def typeInventory {G : Type*} [Fintype G] {t : ℕ} (τ : G → Fin t) (k : Fin t) : ℕ :=
  (Finset.univ.filter (fun g : G => τ g = k)).card

/-- `x : ι → Fin t → ℕ` distributes all `m k` copies of each type `k : Fin t` across agents. -/
def IsTypeCountAlloc {ι : Type*} [Fintype ι] {t : ℕ}
    (m : Fin t → ℕ) (x : ι → Fin t → ℕ) : Prop :=
  ∀ k : Fin t, ∑ i : ι, x i k = m k

/-- Strong zero-tolerant `EFX₀` on type-count matrices: removing one copy of any present type
`k` (`1 ≤ x j k`, even when `w i k = 0`) eliminates agent `i`'s envy toward agent `j`. -/
def IsTypeCountEFX0 {ι : Type*} {t : ℕ}
    (w : ι → Fin t → ℤ) (x : ι → Fin t → ℕ) : Prop :=
  ∀ i j : ι, ∀ k : Fin t, 1 ≤ x j k →
    typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)

theorem typeVal_zero {t : ℕ} (u : Fin t → ℤ) :
    typeVal u (fun _ => 0) = 0 := by
  simp [typeVal]

theorem typeVal_nonneg {t : ℕ} {u : Fin t → ℤ} (hu : ∀ k, 0 ≤ u k) (c : Fin t → ℕ) :
    0 ≤ typeVal u c :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hu k))

theorem typeVal_add {t : ℕ} (u : Fin t → ℤ) (c₁ c₂ : Fin t → ℕ) :
    typeVal u (fun k => c₁ k + c₂ k) = typeVal u c₁ + typeVal u c₂ := by
  unfold typeVal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring

private theorem bundleVal_typed_eq_typeVal {G : Type*} [DecidableEq G] {t : ℕ}
    (τ : G → Fin t) (u : Fin t → ℤ) (S : Finset G) :
    bundleVal (fun g => u (τ g)) S =
      typeVal u (fun k => (S.filter (fun g => τ g = k)).card) := by
  unfold bundleVal typeVal
  rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hconst : ∑ x ∈ S.filter (fun g => τ g = k), u (τ x) =
      ∑ _x ∈ S.filter (fun g => τ g = k), u k := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private theorem exists_finset_partition_of_card_eq_sum {ι G : Type*}
    [DecidableEq ι] [DecidableEq G]
    (S : Finset ι) (F : Finset G) (c : ι → ℕ)
    (hcard : F.card = ∑ i ∈ S, c i) :
    ∃ B : ι → Finset G,
      (∀ i ∉ S, B i = ∅) ∧
      (∀ i ∈ S, (B i).card = c i) ∧
      (∀ i j : ι, i ≠ j → Disjoint (B i) (B j)) ∧
      S.biUnion B = F := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.sum_empty] at hcard
    have hF : F = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨fun _ => ∅, fun _ _ => rfl, fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ _ _ => Finset.disjoint_empty_left _, ?_⟩
    simp [hF]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha] at hcard
    have hle : c a ≤ F.card := by omega
    rcases Finset.exists_subset_card_eq hle with ⟨A, hAF, hAcard⟩
    have hrem : (F \ A).card = ∑ i ∈ S, c i := by
      have hsd := Finset.card_sdiff_add_card_eq_card hAF
      omega
    rcases ih (F \ A) hrem with ⟨B', hB'out, hB'card, hB'disj, hB'union⟩
    let B : ι → Finset G := fun i => if i = a then A else B' i
    have hB_on_S : S.biUnion B = S.biUnion B' := by
      refine Finset.biUnion_congr rfl (fun i hi => ?_)
      have hne : i ≠ a := fun hEq => ha (hEq ▸ hi)
      simp [B, hne]
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hna : i ≠ a := fun hEq => hi (hEq ▸ Finset.mem_insert_self a S)
      have hnS : i ∉ S := fun hm => hi (Finset.mem_insert_of_mem hm)
      simp [B, hna, hB'out i hnS]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp [B, hAcard]
      · have hna : i ≠ a := fun hEq => ha (hEq ▸ hiS)
        simp [B, hna, hB'card i hiS]
    · intro i j hij
      by_cases hia : i = a
      · have hja : j ≠ a := fun hEq => hij (hia.trans hEq.symm)
        have hsub : B' j ⊆ F \ A := by
          by_cases hjS : j ∈ S
          · rw [← hB'union]
            exact Finset.subset_biUnion_of_mem B' hjS
          · rw [hB'out j hjS]
            exact Finset.empty_subset _
        simp only [B, hia, hja, ↓reduceIte]
        exact Disjoint.mono_right hsub disjoint_sdiff_self_right
      · by_cases hja : j = a
        · have hsub : B' i ⊆ F \ A := by
            by_cases hiS : i ∈ S
            · rw [← hB'union]
              exact Finset.subset_biUnion_of_mem B' hiS
            · rw [hB'out i hiS]
              exact Finset.empty_subset _
          simp only [B, hia, hja, ↓reduceIte]
          exact Disjoint.mono_left hsub disjoint_sdiff_self_left
        · simp only [B, hia, hja, ↓reduceIte]
          exact hB'disj i j hij
    · rw [Finset.biUnion_insert, hB_on_S, hB'union]
      simp only [B, ↓reduceIte]
      exact Finset.union_sdiff_of_subset hAF

/-- **Bundle–Multiplicity Equivalence for Typed Profiles**:
For any finite agent set `ι`, item set `G`, type map `τ : G → Fin t`, and per-type valuation matrix
`w : ι → Fin t → ℤ`, a complete `EFX₀` bundle allocation exists for `v i g = w i (τ g)` if and only
if a type-count allocation exists for `typeInventory τ` and `w`. -/
theorem exists_complete_efx0_typed_iff {ι G : Type*} [Fintype ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G] {t : ℕ}
    (τ : G → Fin t) (w : ι → Fin t → ℤ) :
    (∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 (fun i g => w i (τ g)) X) ↔
      (∃ x : ι → Fin t → ℕ, IsTypeCountAlloc (typeInventory τ) x ∧ IsTypeCountEFX0 w x) := by
  constructor
  · rintro ⟨X, hXcomp, hXefx⟩
    let x : ι → Fin t → ℕ := fun i k => ((X i).filter (fun g => τ g = k)).card
    refine ⟨x, ?_, ?_⟩
    · intro k
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι))
          (fun i => (X i).filter (fun g => τ g = k)) := by
        intro i _ j _ hij
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (hXcomp.1 i j hij)
      have hunion : Finset.univ.biUnion (fun i => (X i).filter (fun g => τ g = k)) =
          Finset.univ.filter (fun g : G => τ g = k) := by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · rintro ⟨i, _, hτ⟩
          exact hτ
        · intro hτ
          have hmem : g ∈ Finset.univ.biUnion X := by
            rw [hXcomp.2]
            exact Finset.mem_univ g
          rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hgi⟩
          exact ⟨i, hgi, hτ⟩
      unfold typeInventory x
      rw [← hunion, Finset.card_biUnion hdisj]
    · intro i j k hxk
      have hpos : 0 < ((X j).filter (fun g => τ g = k)).card :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one hxk
      have hne : ((X j).filter (fun g => τ g = k)).Nonempty :=
        Finset.card_pos.mp hpos
      rcases hne with ⟨g, hgF⟩
      rcases Finset.mem_filter.mp hgF with ⟨hgj, hτg⟩
      have hefx := hXefx i j g hgj
      have herase : bundleVal (fun x => w i (τ x)) ((X j).erase g) + w i k =
          bundleVal (fun x => w i (τ x)) (X j) := by
        unfold bundleVal
        have hs := Finset.sum_erase_add (X j) (fun x => w i (τ x)) hgj
        simpa [hτg] using hs
      rw [bundleVal_typed_eq_typeVal τ (w i) (X j)] at herase
      rw [bundleVal_typed_eq_typeVal τ (w i) (X i)] at hefx
      change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
      linarith
  · rintro ⟨x, hxalloc, hxefx⟩
    have hfib : ∀ k : Fin t, ∃ B : ι → Finset G,
        (∀ i : ι, (B i).card = x i k) ∧
        (∀ i j : ι, i ≠ j → Disjoint (B i) (B j)) ∧
        Finset.univ.biUnion B = Finset.univ.filter (fun g : G => τ g = k) := by
      intro k
      have hc : (Finset.univ.filter (fun g : G => τ g = k)).card =
          ∑ i ∈ (Finset.univ : Finset ι), x i k := (hxalloc k).symm
      rcases exists_finset_partition_of_card_eq_sum Finset.univ
        (Finset.univ.filter (fun g : G => τ g = k)) (fun i => x i k) hc with
        ⟨B, _, hcard, hdisj, hunion⟩
      exact ⟨B, fun i => hcard i (Finset.mem_univ i), hdisj, hunion⟩
    choose B hBcard hBdisj hBunion using hfib
    let X : ι → Finset G := fun i => Finset.univ.biUnion (fun k : Fin t => B k i)
    have hB_type : ∀ (k : Fin t) (i : ι) {g : G}, g ∈ B k i → τ g = k := by
      intro k i g hg
      have hmem : g ∈ Finset.univ.biUnion (B k) :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hg⟩
      rw [hBunion k] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have hX_filter : ∀ (i : ι) (k : Fin t),
        (X i).filter (fun g => τ g = k) = B k i := by
      intro i k
      ext g
      simp only [X, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k', hgk'⟩, hτ⟩
        have hk' : k' = k := (hB_type k' i hgk').symm.trans hτ
        exact hk' ▸ hgk'
      · intro hgk
        exact ⟨⟨k, hgk⟩, hB_type k i hgk⟩
    refine ⟨X, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i j hij
        rw [Finset.disjoint_left]
        intro g hgi hgj
        rcases Finset.mem_biUnion.mp hgi with ⟨k₁, _, hg1⟩
        rcases Finset.mem_biUnion.mp hgj with ⟨k₂, _, hg2⟩
        have hk : k₁ = k₂ := (hB_type k₁ i hg1).symm.trans (hB_type k₂ j hg2)
        subst hk
        exact Finset.disjoint_left.mp (hBdisj k₁ i j hij) hg1 hg2
      · ext g
        simp only [X, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        have hmem : g ∈ Finset.univ.biUnion (B (τ g)) := by
          rw [hBunion (τ g)]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, rfl⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hgi⟩
        exact ⟨i, τ g, hgi⟩
    · intro i j g hgj
      have hfilter_card : ∀ l : ι, (fun k => ((X l).filter (fun y => τ y = k)).card) = x l := by
        intro l
        funext k
        rw [hX_filter l k, hBcard k l]
      have hgk_mem : g ∈ (X j).filter (fun y => τ y = τ g) :=
        Finset.mem_filter.mpr ⟨hgj, rfl⟩
      have hxk : 1 ≤ x j (τ g) := by
        rw [← hBcard (τ g) j, ← hX_filter j (τ g)]
        exact Finset.card_pos.mpr ⟨g, hgk_mem⟩
      have hefx := hxefx i j (τ g) hxk
      have herase : bundleVal (fun y => w i (τ y)) ((X j).erase g) + w i (τ g) =
          bundleVal (fun y => w i (τ y)) (X j) := by
        unfold bundleVal
        exact Finset.sum_erase_add (X j) (fun y => w i (τ y)) hgj
      rw [bundleVal_typed_eq_typeVal τ (w i) (X j), hfilter_card j] at herase
      rw [bundleVal_typed_eq_typeVal τ (w i) (X i), hfilter_card i]
      linarith

/-- **Type-Preserving Strict-Order Positive Perturbation**:
Scales `w i k` by `(t + 1) * (M + 1)` and adds `k.val + 1 ∈ {1, ..., t}`, eliminating zeros and
all intra-agent ties between distinct good types while preserving type homogeneity. -/
def typedPerturb {ι : Type*} {t : ℕ} (w : ι → Fin t → ℤ) (M : ℕ)
    (i : ι) (k : Fin t) : ℤ :=
  (((t + 1) * (M + 1) : ℕ) : ℤ) * w i k + ((k.val + 1 : ℕ) : ℤ)

theorem isPosTypeProfile_typedPerturb {ι : Type*} {t : ℕ}
    {w : ι → Fin t → ℤ} (hw : IsNonnegTypeProfile w) (M : ℕ) :
    IsPosTypeProfile (typedPerturb w M) := by
  intro i k
  unfold typedPerturb
  have h1 : 0 ≤ (((t + 1) * (M + 1) : ℕ) : ℤ) * w i k :=
    mul_nonneg (Nat.cast_nonneg _) (hw i k)
  have h2 : (1 : ℤ) ≤ ((k.val + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  linarith

theorem isStrictTypeOrder_typedPerturb {ι : Type*} {t : ℕ}
    (w : ι → Fin t → ℤ) (M : ℕ) :
    IsStrictTypeOrder (typedPerturb w M) := by
  intro i k₁ k₂ hne hEq
  unfold typedPerturb at hEq
  let S : ℤ := (((t + 1) * (M + 1) : ℕ) : ℤ)
  change S * w i k₁ + ((k₁.val + 1 : ℕ) : ℤ) = S * w i k₂ + ((k₂.val + 1 : ℕ) : ℤ) at hEq
  have hS : (t : ℤ) + 1 ≤ S := by
    unfold S
    push_cast
    nlinarith
  have hk1 : (1 : ℤ) ≤ ((k₁.val + 1 : ℕ) : ℤ) ∧ ((k₁.val + 1 : ℕ) : ℤ) ≤ (t : ℤ) := by
    constructor
    · exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    · exact_mod_cast k₁.isLt
  have hk2 : (1 : ℤ) ≤ ((k₂.val + 1 : ℕ) : ℤ) ∧ ((k₂.val + 1 : ℕ) : ℤ) ≤ (t : ℤ) := by
    constructor
    · exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    · exact_mod_cast k₂.isLt
  rcases lt_trichotomy (w i k₁) (w i k₂) with hlt | hw_eq | hgt
  · have hstep : w i k₁ + 1 ≤ w i k₂ := hlt
    nlinarith
  · rw [hw_eq] at hEq
    have hc : ((k₁.val + 1 : ℕ) : ℤ) = ((k₂.val + 1 : ℕ) : ℤ) := by linarith
    have hc' : k₁.val + 1 = k₂.val + 1 := Int.ofNat.inj hc
    exact hne (Fin.ext (Nat.succ.inj hc'))
  · have hstep : w i k₂ + 1 ≤ w i k₁ := hgt
    nlinarith

/-- Every `IsTypeCountEFX0` allocation for `typedPerturb w (∑ k, m k)` reflects back to a strong
zero-tolerant `IsTypeCountEFX0` allocation for `w`. -/
theorem isTypeCountEFX0_of_typedPerturb {ι : Type*} [Fintype ι] {t : ℕ}
    (w : ι → Fin t → ℤ) {m : Fin t → ℕ} {x : ι → Fin t → ℕ}
    (hx : IsTypeCountAlloc m x)
    (hefx : IsTypeCountEFX0 (typedPerturb w (∑ k : Fin t, m k)) x) :
    IsTypeCountEFX0 w x := by
  let M : ℕ := ∑ k : Fin t, m k
  let S : ℤ := (((t + 1) * (M + 1) : ℕ) : ℤ)
  have hval_expand : ∀ (i l : ι),
      typeVal (typedPerturb w M i) (x l) =
        S * typeVal (w i) (x l) + ∑ k : Fin t, (x l k : ℤ) * ((k.val + 1 : ℕ) : ℤ) := by
    intro i l
    unfold typeVal typedPerturb
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    change (x l k : ℤ) * (S * w i k + ((k.val + 1 : ℕ) : ℤ)) =
      S * ((x l k : ℤ) * w i k) + (x l k : ℤ) * ((k.val + 1 : ℕ) : ℤ)
    ring
  have hrow_le : ∀ l : ι, ∑ k : Fin t, x l k ≤ M := by
    intro l
    unfold M
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [← hx k]
    exact Finset.single_le_sum (f := fun i : ι => x i k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  intro i j k₀ hxk₀
  have hp := hefx i j k₀ hxk₀
  change typeVal (typedPerturb w M i) (x j) - typedPerturb w M i k₀ ≤
    typeVal (typedPerturb w M i) (x i) at hp
  rw [hval_expand i j, hval_expand i i] at hp
  unfold typedPerturb at hp
  change S * typeVal (w i) (x j) + ∑ k : Fin t, (x j k : ℤ) * ((k.val + 1 : ℕ) : ℤ) -
      (S * w i k₀ + ((k₀.val + 1 : ℕ) : ℤ)) ≤
    S * typeVal (w i) (x i) + ∑ k : Fin t, (x i k : ℤ) * ((k.val + 1 : ℕ) : ℤ) at hp
  have hj_nonneg : ((k₀.val + 1 : ℕ) : ℤ) ≤
      ∑ k : Fin t, (x j k : ℤ) * ((k.val + 1 : ℕ) : ℤ) := by
    have hsingle : (x j k₀ : ℤ) * ((k₀.val + 1 : ℕ) : ℤ) ≤
        ∑ k : Fin t, (x j k : ℤ) * ((k.val + 1 : ℕ) : ℤ) :=
      Finset.single_le_sum (f := fun k : Fin t => (x j k : ℤ) * ((k.val + 1 : ℕ) : ℤ))
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.mem_univ k₀)
    have hx1 : (1 : ℤ) ≤ (x j k₀ : ℤ) := by exact_mod_cast hxk₀
    have hk1 : (0 : ℤ) ≤ ((k₀.val + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hi_ub : ∑ k : Fin t, (x i k : ℤ) * ((k.val + 1 : ℕ) : ℤ) ≤
      (t : ℤ) * (M : ℤ) := by
    calc ∑ k : Fin t, (x i k : ℤ) * ((k.val + 1 : ℕ) : ℤ)
        ≤ ∑ k : Fin t, (x i k : ℤ) * (t : ℤ) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hkt : ((k.val + 1 : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast k.isLt
          exact mul_le_mul_of_nonneg_left hkt (Nat.cast_nonneg _)
      _ = (∑ k : Fin t, (x i k : ℤ)) * (t : ℤ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (M : ℤ) * (t : ℤ) := by
          have hr : (∑ k : Fin t, (x i k : ℤ)) ≤ (M : ℤ) := by exact_mod_cast hrow_le i
          exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
      _ = (t : ℤ) * (M : ℤ) := mul_comm _ _
  have hS_gt : (t : ℤ) * (M : ℤ) < S := by
    unfold S
    push_cast
    nlinarith
  have hmul_lt : S * (typeVal (w i) (x j) - w i k₀ - typeVal (w i) (x i)) < S := by
    linarith
  have hS_pos : 0 < S := by
    unfold S
    exact_mod_cast Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos M)
  have hle_zero : typeVal (w i) (x j) - w i k₀ - typeVal (w i) (x i) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hge1 : 1 ≤ typeVal (w i) (x j) - w i k₀ - typeVal (w i) (x i) := hgt
    nlinarith
  linarith

/-- **Universal Favorite-Round Lifting Theorem**:
If `f i` is a `#1` favorite type for every agent `i` (`∀ k, w i k ≤ w i (f i)`), adding one copy
of `f i` to each agent `i`'s bundle preserves `IsTypeCountEFX0 w`. -/
theorem isTypeCountEFX0_add_favRound {ι : Type*} {t : ℕ}
    {w : ι → Fin t → ℤ} (hw : IsNonnegTypeProfile w)
    {f : ι → Fin t} (hfav : ∀ i : ι, ∀ k : Fin t, w i k ≤ w i (f i))
    {y : ι → Fin t → ℕ} (hy : IsTypeCountEFX0 w y) :
    IsTypeCountEFX0 w (fun i k => y i k + if k = f i then 1 else 0) := by
  let x : ι → Fin t → ℕ := fun i k => y i k + if k = f i then 1 else 0
  have hx_val : ∀ (i l : ι), typeVal (w i) (x l) = typeVal (w i) (y l) + w i (f l) := by
    intro i l
    change typeVal (w i) (fun k => y l k + if k = f l then 1 else 0) = _
    rw [typeVal_add]
    congr 1
    unfold typeVal
    simp
  intro i j k hxk
  change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
  rw [hx_val i j, hx_val i i]
  by_cases hyjk : 1 ≤ y j k
  · have h1 := hy i j k hyjk
    have h2 := hfav i (f j)
    linarith
  · have hy0 : y j k = 0 := by omega
    have hk_eq : k = f j := by
      by_contra hne
      change 1 ≤ y j k + (if k = f j then 1 else 0) at hxk
      simp [hy0, hne] at hxk
    subst hk_eq
    by_cases hex : ∃ k' : Fin t, 1 ≤ y j k'
    · rcases hex with ⟨k', hk'⟩
      have h1 := hy i j k' hk'
      have h2 := hfav i k'
      linarith
    · push Not at hex
      have hy_zero : y j = fun _ => 0 := by
        funext k'
        have := hex k'
        omega
      rw [hy_zero, typeVal_zero]
      have h1 := typeVal_nonneg (hw i) (y i)
      have h2 := hw i (f i)
      linarith

/-- **Exhausted-Favorite Inductive Reduction**:
To prove `IsTypeCountEFX0` existence for a fixed nonnegative `w` across *all* inventories
`m : Fin t → ℕ`, it suffices to prove existence on base inventories where at least one
favorite-active type `a` satisfies `m a < |{i : ι | f i = a}|`. -/
theorem exists_typeCount_efx0_of_exhausted_fav {ι : Type*} [Fintype ι] [Nonempty ι] {t : ℕ}
    {w : ι → Fin t → ℤ} (hw : IsNonnegTypeProfile w)
    (f : ι → Fin t) (hfav : ∀ i : ι, ∀ k : Fin t, w i k ≤ w i (f i))
    (hbase : ∀ m : Fin t → ℕ,
      (∃ a : Fin t, m a < (Finset.univ.filter (fun i : ι => f i = a)).card) →
      ∃ x : ι → Fin t → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x)
    (m : Fin t → ℕ) :
    ∃ x : ι → Fin t → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let c : Fin t → ℕ := fun k => (Finset.univ.filter (fun i : ι => f i = k)).card
  have hc_sum : ∑ k : Fin t, c k = Fintype.card ι := by
    unfold c
    have h := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset (Fin t)))
      (fun _ _ => Finset.mem_univ _)
    simpa using h.symm
  have hc_pos : 0 < ∑ k : Fin t, c k := by
    rw [hc_sum]
    exact Fintype.card_pos
  suffices h : ∀ S : ℕ, ∀ m : Fin t → ℕ, ∑ k : Fin t, m k = S →
      ∃ x : ι → Fin t → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x from
    h (∑ k : Fin t, m k) m rfl
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro m hmS
    by_cases hexh : ∃ a : Fin t, m a < c a
    · exact hbase m hexh
    · push Not at hexh
      let m' : Fin t → ℕ := fun k => m k - c k
      have hm'_sum : ∑ k : Fin t, m' k < S := by
        have hadd : ∑ k : Fin t, m' k + ∑ k : Fin t, c k = S := by
          rw [← hmS, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          exact Nat.sub_add_cancel (hexh k)
        omega
      rcases ih (∑ k : Fin t, m' k) hm'_sum m' rfl with ⟨y, hyalloc, hyefx⟩
      refine ⟨fun i k => y i k + if k = f i then 1 else 0, ?_,
        isTypeCountEFX0_add_favRound hw hfav hyefx⟩
      intro k
      rw [Finset.sum_add_distrib, hyalloc k]
      have hcnt : (∑ i : ι, if k = f i then (1 : ℕ) else 0) = c k := by
        unfold c
        simp [eq_comm]
      rw [hcnt]
      exact Nat.sub_add_cancel (hexh k)

end GoodTypes

end TruthMines.AdditiveEFX

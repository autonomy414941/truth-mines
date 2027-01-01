/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.WellFoundedSet
public import TruthMines.Core.Order.KruskalTreeTheorem.LabeledTrees

/-!
# Kruskal's Tree Theorem

This module proves **Kruskal's Tree Theorem** (Kruskal 1960) via Nash-Williams's (1963)
minimal-bad-sequence method, directly reusing Mathlib's minimal-bad-sequence framework
(`Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq`) and **Higman's Lemma**
(`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`) from
`Mathlib.Order.WellFoundedSet`.

## Main Theorems

- `kruskal_tree_theorem`: for any reflexive, transitive relation `r` on `α` with
  `Set.PartiallyWellOrderedOn (Set.univ : Set α) r`, `Set.PartiallyWellOrderedOn (Set.univ : Set (LTree α)) (TreeEmbed r)`
  holds on `LTree α`.
- `wellQuasiOrdered_treeEmbed`: `WellQuasiOrdered r → WellQuasiOrdered (TreeEmbed r)`.
- `kruskal_tree_theorem_seq`: infinite-sequence form
  `∀ f : ℕ → LTree α, ∃ i j, i < j ∧ TreeEmbed r (f i) (f j)`.
- `kruskal_tree_theorem_finite`: finite-label specialization (`[Finite α]` with `r := Eq`).
- `kruskal_tree_theorem_unlabeled`: unlabeled rooted finite trees (`α = Unit`).
- `kruskal_unordered_tree_theorem`, `wellQuasiOrdered_unorderedTreeEmbed`,
  `kruskal_unordered_tree_theorem_finite`, `kruskal_unordered_tree_theorem_unlabeled`:
  unordered rooted tree counterparts derived directly via `TreeEmbed.toUnordered`.

## References

- J. B. Kruskal, *Well-quasi-ordering, the tree theorem, and Vazsonyi's conjecture*,
  Trans. Amer. Math. Soc. 95 (1960), 210–225.
- C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*,
  Proc. Cambridge Philos. Soc. 59 (1963), 833–835.
- J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Ann. Pure Appl. Logic 53 (1991), 199–260.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Order.KruskalTreeTheorem

universe u

open Set

/-- **Kruskal's Tree Theorem (1960)** for finite rooted ordered labeled trees (Kruskal 1960, §2;
Nash-Williams 1963, pp. 833–835; Gallier 1991, Thm. 4.5), proved by
Nash-Williams's minimal-bad-sequence method and Mathlib's Higman's Lemma
(`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`). -/
theorem kruskal_tree_theorem {α : Type u} (r : α → α → Prop) [IsPreorder α r]
    (hr : Set.PartiallyWellOrderedOn (Set.univ : Set α) r) :
    Set.PartiallyWellOrderedOn (Set.univ : Set (LTree α)) (TreeEmbed r) := by
  classical
  have : IsPreorder (LTree α) (TreeEmbed r) := TreeEmbed.isPreorder r
  rw [Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq LTree.size]
  rintro ⟨f, hf_bad, hf_min⟩
  -- Immediate children of all trees in the size-minimal bad sequence `f`.
  let S : Set (LTree α) := { t : LTree α | ∃ n : ℕ, t ∈ (f n).children }
  -- Step 1: `S` is well-quasi-ordered under `TreeEmbed r` by minimality of `f`.
  have hS : S.PartiallyWellOrderedOn (TreeEmbed r) := by
    rw [Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
    intro h hh_bad
    have hidx_ex : ∀ k : ℕ, ∃ n : ℕ, h k ∈ (f n).children := fun k => hh_bad.1 k
    let idx : ℕ → ℕ := fun k => Classical.choose (hidx_ex k)
    have hidx_mem : ∀ k : ℕ, h k ∈ (f (idx k)).children := fun k => Classical.choose_spec (hidx_ex k)
    have hex_min : ∃ m : ℕ, ∃ k : ℕ, idx k = m := ⟨idx 0, 0, rfl⟩
    let n₀ : ℕ := Nat.find hex_min
    obtain ⟨k₀, hk₀⟩ := Nat.find_spec hex_min
    have hn₀_le : ∀ k : ℕ, n₀ ≤ idx k := fun k =>
      Nat.find_min' hex_min ⟨k, rfl⟩
    -- Splice `f` below `n₀` with the shifted bad sequence `h` from `k₀` onward.
    let g : ℕ → LTree α := fun m => if m < n₀ then f m else h (k₀ + (m - n₀))
    have hg_agree : ∀ m : ℕ, m < n₀ → f m = g m := fun m hm => by simp [g, hm]
    have hg_lt : (g n₀).size < (f n₀).size := by
      have hgn₀ : g n₀ = h k₀ := by simp [g]
      rw [hgn₀]
      have hmem : h k₀ ∈ (f n₀).children := by dsimp only [n₀]; rw [← hk₀]; exact hidx_mem k₀
      exact LTree.size_lt_of_mem_children' hmem
    refine hf_min n₀ g hg_agree hg_lt ⟨fun _ => Set.mem_univ _, fun i j hij hEmbed => ?_⟩
    by_cases hj : j < n₀
    · have hi : i < n₀ := lt_trans hij hj
      simp only [g, hi, hj, ↓reduceIte] at hEmbed
      exact hf_bad.2 i j hij hEmbed
    · by_cases hi : i < n₀
      · simp only [g, hi, hj, ↓reduceIte] at hEmbed
        let k : ℕ := k₀ + (j - n₀)
        have hEmbed_f : TreeEmbed r (f i) (f (idx k)) :=
          TreeEmbed.of_mem_children' (hidx_mem k) hEmbed
        exact hf_bad.2 i (idx k) (lt_of_lt_of_le hi (hn₀_le k)) hEmbed_f
      · simp only [g, hi, hj, ↓reduceIte] at hEmbed
        have hlt : k₀ + (i - n₀) < k₀ + (j - n₀) := by omega
        exact hh_bad.2 _ _ hlt hEmbed
  -- Step 2: By Higman's Lemma, finite forests of trees in `S` are WQO under `List.SublistForall₂`.
  have hHigman : { l : List (LTree α) | ∀ x, x ∈ l → x ∈ S }.PartiallyWellOrderedOn
      (List.SublistForall₂ (TreeEmbed r)) :=
    Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (TreeEmbed r) hS
  -- Step 3: Extract a label-monotone subsequence from `f`, then apply Higman's Lemma to children.
  obtain ⟨φ, hφ⟩ := hr.exists_monotone_subseq (f := fun n => (f n).label) (fun _ => Set.mem_univ _)
  rw [Set.partiallyWellOrderedOn_iff_exists_lt] at hHigman
  obtain ⟨i, j, hij, hsub⟩ :=
    hHigman (fun k => (f (φ k)).children) (fun k x hx => ⟨φ k, hx⟩)
  have hroot : r (f (φ i)).label (f (φ j)).label := hφ i j (le_of_lt hij)
  have hembed : TreeEmbed r (f (φ i)) (f (φ j)) := by
    rw [← (f (φ i)).eta, ← (f (φ j)).eta]
    exact TreeEmbed.node hroot hsub
  exact hf_bad.2 (φ i) (φ j) (φ.strictMono hij) hembed

/-- `WellQuasiOrdered` form of Kruskal's Tree Theorem for ordered labeled trees. -/
theorem wellQuasiOrdered_treeEmbed {α : Type u} (r : α → α → Prop) [IsPreorder α r]
    (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (TreeEmbed r) :=
  Set.partiallyWellOrderedOn_univ_iff.mp <|
    kruskal_tree_theorem r (Set.partiallyWellOrderedOn_univ_iff.mpr hr)

/-- Infinite-sequence form of Kruskal's Tree Theorem: every infinite sequence of labeled trees
contains `i < j` with `TreeEmbed r (f i) (f j)`. -/
theorem kruskal_tree_theorem_seq {α : Type u} (r : α → α → Prop) [IsPreorder α r]
    (hr : WellQuasiOrdered r) (f : ℕ → LTree α) :
    ∃ i j : ℕ, i < j ∧ TreeEmbed r (f i) (f j) :=
  wellQuasiOrdered_treeEmbed r hr f

/-- Kruskal's Tree Theorem for finitely many labels under label equality (`r := Eq`;
Gallier 1991, Thm. 4.12). -/
theorem kruskal_tree_theorem_finite (α : Type u) [Finite α] :
    Set.PartiallyWellOrderedOn (Set.univ : Set (LTree α)) (TreeEmbed (Eq : α → α → Prop)) := by
  have : IsPreorder α Eq := { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans }
  exact kruskal_tree_theorem Eq
    (Set.partiallyWellOrderedOn_univ_iff.mpr (Finite.wellQuasiOrdered Eq))

/-- `WellQuasiOrdered` form of Kruskal's Tree Theorem for finitely many labels (`r := Eq`). -/
theorem wellQuasiOrdered_treeEmbed_eq_of_finite (α : Type u) [Finite α] :
    WellQuasiOrdered (TreeEmbed (Eq : α → α → Prop)) :=
  Set.partiallyWellOrderedOn_univ_iff.mp (kruskal_tree_theorem_finite α)

/-- Kruskal's Tree Theorem for finite rooted unlabeled ordered trees (`α = Unit`). -/
theorem kruskal_tree_theorem_unlabeled :
    Set.PartiallyWellOrderedOn (Set.univ : Set (LTree Unit)) (TreeEmbed (Eq : Unit → Unit → Prop)) :=
  kruskal_tree_theorem_finite Unit

/-- **Kruskal's Tree Theorem for unordered rooted labeled trees**: derived immediately from the
ordered theorem via `TreeEmbed.toUnordered`. -/
theorem kruskal_unordered_tree_theorem {α : Type u} (r : α → α → Prop) [IsPreorder α r]
    (hr : Set.PartiallyWellOrderedOn (Set.univ : Set α) r) :
    Set.PartiallyWellOrderedOn (Set.univ : Set (LTree α)) (UnorderedTreeEmbed r) := by
  rw [Set.partiallyWellOrderedOn_univ_iff]
  intro f
  obtain ⟨i, j, hij, h⟩ := (Set.partiallyWellOrderedOn_univ_iff.mp (kruskal_tree_theorem r hr)) f
  exact ⟨i, j, hij, h.toUnordered⟩

/-- `WellQuasiOrdered` form of Kruskal's Tree Theorem for unordered labeled trees. -/
theorem wellQuasiOrdered_unorderedTreeEmbed {α : Type u} (r : α → α → Prop) [IsPreorder α r]
    (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (UnorderedTreeEmbed r) :=
  Set.partiallyWellOrderedOn_univ_iff.mp <|
    kruskal_unordered_tree_theorem r (Set.partiallyWellOrderedOn_univ_iff.mpr hr)

/-- Unordered Kruskal's Tree Theorem for finitely many labels under label equality (`r := Eq`). -/
theorem kruskal_unordered_tree_theorem_finite (α : Type u) [Finite α] :
    Set.PartiallyWellOrderedOn (Set.univ : Set (LTree α)) (UnorderedTreeEmbed (Eq : α → α → Prop)) := by
  have : IsPreorder α Eq := { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans }
  exact kruskal_unordered_tree_theorem Eq
    (Set.partiallyWellOrderedOn_univ_iff.mpr (Finite.wellQuasiOrdered Eq))

/-- `WellQuasiOrdered` form of unordered Kruskal's Tree Theorem for finitely many labels. -/
theorem wellQuasiOrdered_unorderedTreeEmbed_eq_of_finite (α : Type u) [Finite α] :
    WellQuasiOrdered (UnorderedTreeEmbed (Eq : α → α → Prop)) :=
  Set.partiallyWellOrderedOn_univ_iff.mp (kruskal_unordered_tree_theorem_finite α)

/-- Unordered Kruskal's Tree Theorem for finite rooted unlabeled trees (`α = Unit`). -/
theorem kruskal_unordered_tree_theorem_unlabeled :
    Set.PartiallyWellOrderedOn (Set.univ : Set (LTree Unit)) (UnorderedTreeEmbed (Eq : Unit → Unit → Prop)) :=
  kruskal_unordered_tree_theorem_finite Unit

end TruthMines.Core.Order.KruskalTreeTheorem

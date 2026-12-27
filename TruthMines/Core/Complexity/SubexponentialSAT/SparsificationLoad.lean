module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparsificationBasic

/-! Size-priority invariants for weak-sunflower branching. The proof
uses the original set family, not a stronger disjoint-sunflower
hypothesis. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

open scoped BigOperators Classical
open Finset

variable {X : Type*} [DecidableEq X]

/-- Number of clauses of size l containing a given element. -/
noncomputable def load (F : ClauseFamily X) (l : ℕ) (x : X) : ℕ :=
  (F.filter fun p => p.card = l ∧ x ∈ p).card

/-- All clauses of size l. -/
noncomputable def ofSize (F : ClauseFamily X) (l : ℕ) : ClauseFamily X :=
  F.filter fun p => p.card = l

theorem load_one_le (F : ClauseFamily X) (x : X) : load F 1 x ≤ 1 := by
  unfold load
  have h : (F.filter fun p => p.card = 1 ∧ x ∈ p) ⊆ {{x}} := by
    intro p hp
    have hh := (mem_filter.mp hp).2
    exact mem_singleton.mpr (Finset.card_eq_one.mp hh.1 |>.elim fun y hy => by
      have hxy : x = y := by simpa [hy] using hh.2
      simpa [hxy] using hy)
  exact (card_le_card h).trans (by simp)

theorem load_mono {F G : ClauseFamily X} (h : F ⊆ G) (l : ℕ) (x : X) :
    load F l x ≤ load G l x := by
  unfold load
  exact card_le_card (filter_subset_filter _ h)

theorem load_union_le (F G : ClauseFamily X) (l : ℕ) (x : X) :
    load (F ∪ G) l x ≤ load F l x + load G l x := by
  unfold load
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

variable {F : ClauseFamily X} {threshold : ℕ → ℕ}

/-- The rule selects smallest clause size before smallest petal size,
exactly as in IPZ's Reduce algorithm. -/
def Flower.IsChosen (w : Flower F threshold) : Prop :=
  ∀ v : Flower F threshold, w.j ≤ v.j ∧ (w.j = v.j → w.i ≤ v.i)

/-- Such a priority minimum exists whenever any branching rule exists. -/
theorem exists_chosen_flower (h : Nonempty (Flower F threshold)) :
    ∃ w : Flower F threshold, w.IsChosen := by
  classical
  have hj : ∃ j : ℕ, ∃ w : Flower F threshold, w.j = j :=
    ⟨h.some.j, h.some, rfl⟩
  let m := Nat.find hj
  have hm := Nat.find_spec hj
  obtain ⟨w, hw⟩ := hm
  have hi : ∃ i : ℕ, ∃ v : Flower F threshold, v.j = m ∧ v.i = i :=
    ⟨w.i, w, hw, rfl⟩
  obtain ⟨v, hvj, hvi⟩ := Nat.find_spec hi
  refine ⟨v, fun z => ⟨?_, ?_⟩⟩
  · rw [hvj]
    exact Nat.find_min' hj ⟨z, rfl⟩
  · intro hz
    rw [hvi]
    exact Nat.find_min' hi ⟨z, hz.symm.trans hvj, rfl⟩

/-- Large load among smaller clauses would have triggered an earlier
singleton-heart flower. -/
theorem Flower.load_smaller_lt (w : Flower F threshold) (hw : w.IsChosen)
    (h0 : 1 < threshold 0) {l : ℕ} (hl : 0 < l) (hsmall : l < w.j) (x : X) :
    load F l x < threshold (l - 1) := by
  by_cases h : l = 1
  · subst l
    exact (load_one_le F x).trans_lt (by simpa using h0)
  · by_contra! hn
    have hpos : 0 < l - 1 := by omega
    let v : Flower F threshold :=
      { heart := {x}
        j := l
        i := l - 1
        heart_nonempty := singleton_nonempty _
        petal_pos := hpos
        size_eq := by simp; omega
        many := by simpa [flowerClauses, load, singleton_subset_iff] using hn }
    exact hsmall.not_ge (hw v).1

/-- Too many petals containing the same extra element would extend the
heart and trigger an earlier petal size. -/
theorem Flower.petal_load_lt (w : Flower F threshold) (hw : w.IsChosen)
    (h0 : 1 < threshold 0) (x : X) :
    load w.petals w.i x < threshold (w.i - 1) := by
  classical
  by_cases hi : w.i = 1
  · rw [hi]
    exact (load_one_le _ _).trans_lt (by simpa using h0)
  by_contra! hn
  have hpos : 0 < w.i - 1 := by have := w.petal_pos; omega
  by_cases hxH : x ∈ w.heart
  · have hz : load w.petals w.i x = 0 := by
      unfold load
      apply card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp hh
      exact Finset.disjoint_left.mp (w.petal_disjoint hp) hh.2 hxH
    -- The threshold is positive for relevant sizes; if not, a smaller
    -- flower exists even from an empty filtered family.
    have hv : threshold (w.i - 1) = 0 := by omega
    let v : Flower F threshold :=
      { heart := w.heart
        j := w.j - 1
        i := w.i - 1
        heart_nonempty := w.heart_nonempty
        petal_pos := hpos
        size_eq := by have := w.size_eq; have := w.petal_pos; omega
        many := by simp [hv] }
    have hle := (hw v).1
    dsimp [v] at hle
    have hp := w.petal_pos
    have hj := w.size_eq
    omega
  have hsub : (w.petals.filter fun p => p.card = w.i ∧ x ∈ p).card ≤
      (flowerClauses F w.j (insert x w.heart)).card := by
    apply card_le_card_of_injOn (fun p => w.heart ∪ p)
    · intro p hp
      have hh := mem_filter.mp hp
      obtain ⟨s, hs, hH, hc, hps⟩ := w.petal_source hh.1
      have heq : w.heart ∪ p = s := by rw [hps, union_sdiff_of_subset hH]
      change w.heart ∪ p ∈ flowerClauses F w.j (insert x w.heart)
      rw [heq]
      refine mem_filter.mpr ⟨hs, hc, ?_⟩
      exact insert_subset_iff.mpr ⟨by rw [← heq]; exact mem_union_right _ hh.2.2, hH⟩
    · intro p hp q hq he
      change w.heart ∪ p = w.heart ∪ q at he
      have hd1 := w.petal_disjoint (mem_filter.mp hp).1
      have hd2 := w.petal_disjoint (mem_filter.mp hq).1
      ext a
      constructor
      · intro hpa
        have ha : a ∈ w.heart ∪ q := he ▸ mem_union_right _ hpa
        exact (mem_union.mp ha).resolve_left (fun hh => Finset.disjoint_left.mp hd1 hpa hh)
      · intro hqa
        have ha : a ∈ w.heart ∪ p := he.symm ▸ mem_union_right _ hqa
        exact (mem_union.mp ha).resolve_left (fun hh => Finset.disjoint_left.mp hd2 hqa hh)
  let v : Flower F threshold :=
    { heart := insert x w.heart
      j := w.j
      i := w.i - 1
      heart_nonempty := ⟨x, mem_insert_self _ _⟩
      petal_pos := hpos
      size_eq := by rw [card_insert_of_notMem hxH]; have := w.size_eq; omega
      many := hn.trans hsub }
  have hh := (hw v).2 rfl
  dsimp [v] at hh
  omega

/-- The old load for the size of a new clause satisfies the small-size
bound, since all additions are strictly smaller than their flower
clauses. -/
theorem Flower.added_size_lt (w : Flower F threshold) (_hpos : 0 < threshold w.i)
    (b : FlowerBranch) {a : Finset X} (ha : a ∈ w.added b) :
    a.card < w.j := by
  cases b with
  | heart =>
      have he : a = w.heart := by simpa [Flower.added] using ha
      rw [he, w.size_eq]
      have := w.petal_pos
      omega
  | petals =>
      rw [w.petal_card ha, w.size_eq]
      have := w.heart_nonempty.card_pos
      omega
  | both =>
      rcases mem_insert.mp ha with rfl | ha
      · rw [w.size_eq]
        have := w.petal_pos
        omega
      · rw [w.petal_card ha, w.size_eq]
        have := w.heart_nonempty.card_pos
        omega

/-- The family of additions has at most one further unit of load beyond
the petal bound. This covers the intersection branch too. -/
theorem Flower.added_load_le (w : Flower F threshold) (hw : w.IsChosen)
    (hpos : ∀ i, 0 < threshold i) (h0 : 1 < threshold 0)
    (b : FlowerBranch) (l : ℕ) (x : X) :
    load (w.added b) l x ≤ threshold (l - 1) := by
  classical
  have hp : load w.petals l x < threshold (l - 1) := by
    by_cases hl : l = w.i
    · subst l
      exact w.petal_load_lt hw h0 x
    · unfold load
      have hz : (w.petals.filter fun p => p.card = l ∧ x ∈ p) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro p hp hh
        exact hl (hh.1.symm.trans (w.petal_card hp))
      rw [hz, card_empty]
      exact hpos _
  have hs : load {w.heart} l x ≤ 1 := (card_filter_le _ _).trans (by simp)
  cases b with
  | heart => exact hs.trans (hpos _)
  | petals => exact hp.le
  | both =>
      have he : w.added .both = {w.heart} ∪ w.petals := by simp [Flower.added]
      rw [he]
      have h := load_union_le {w.heart} w.petals l x
      omega

/-- Whenever a size-l clause is first introduced or introduced again,
the total size-l load in the child is at most twice its threshold.
When no clause of that size is added, the load cannot increase. -/
theorem Flower.child_load_le (w : Flower F threshold) (hw : w.IsChosen)
    (hpos : ∀ i, 0 < threshold i) (h0 : 1 < threshold 0)
    (b : FlowerBranch) (l : ℕ) (x : X)
    (hnew : (ofSize (w.added b) l).Nonempty) :
    load (w.child b) l x ≤ 2 * threshold (l - 1) := by
  obtain ⟨a, ha⟩ := hnew
  have hh := mem_filter.mp ha
  have hl : 0 < l := hh.2 ▸ (w.added_nonempty_clause b hh.1).card_pos
  have hs : l < w.j := hh.2 ▸ w.added_size_lt (hpos _) b hh.1
  have hf := w.load_smaller_lt hw h0 hl hs x
  have hg := w.added_load_le hw hpos h0 b l x
  have h1 := load_mono (prune_subset (F ∪ w.added b)) l x
  have h2 := load_union_le F (w.added b) l x
  unfold Flower.child
  omega

theorem Flower.child_load_le_of_no_new (w : Flower F threshold) (b : FlowerBranch)
    (l : ℕ) (x : X) (hnew : ofSize (w.added b) l = ∅) :
    load (w.child b) l x ≤ load F l x := by
  have hz : load (w.added b) l x = 0 := by
    unfold load
    have hs : (w.added b).filter (fun p => p.card = l ∧ x ∈ p) ⊆ ofSize (w.added b) l := by
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    rw [hnew] at hs
    simp [subset_empty.mp hs]
  have h1 := load_mono (prune_subset (F ∪ w.added b)) l x
  have h2 := load_union_le F (w.added b) l x
  unfold Flower.child
  omega

end TruthMines.Core.Complexity.SubexponentialSAT.Sparsification


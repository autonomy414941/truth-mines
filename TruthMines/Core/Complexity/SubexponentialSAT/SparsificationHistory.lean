module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparsificationLoad
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Accounting of the genuinely new clauses along the weak-sunflower
recursion. Removed clauses cannot be reintroduced, and the total number
removed is controlled by the load at the time of their removal. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

open scoped BigOperators Classical
open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def smaller (F : ClauseFamily X) (l : ℕ) : ClauseFamily X :=
  F.filter fun a => a.card < l

omit [Fintype X] [DecidableEq X] in
theorem smaller_mono {F G : ClauseFamily X} (h : F ⊆ G) (l : ℕ) :
    smaller F l ⊆ smaller G l := filter_subset_filter _ h

omit [Fintype X] in
theorem smaller_union (F G : ClauseFamily X) (l : ℕ) :
    smaller (F ∪ G) l = smaller F l ∪ smaller G l :=
  filter_union _ _ _

omit [Fintype X] in
theorem ofSize_union (F G : ClauseFamily X) (l : ℕ) :
    ofSize (F ∪ G) l = ofSize F l ∪ ofSize G l :=
  filter_union _ _ _

omit [Fintype X] in
/-- Each removed original clause is subsumed by an actual newly-added
strictly smaller clause. -/
theorem Flower.removed_has_new_subset {F : ClauseFamily X} {threshold : ℕ → ℕ}
    (w : Flower F threshold) (hF : IsAntichain F) (b : FlowerBranch)
    {a : Finset X} (ha : a ∈ F) (hnot : a ∉ w.child b) :
    ∃ t ∈ w.added b, t ⊂ a := by
  classical
  have h : ∃ t ∈ F ∪ w.added b, t ⊂ a := by
    by_contra! h
    exact hnot (mem_filter.mpr ⟨mem_union_left _ ha, by
      rintro ⟨t, ht, hta⟩
      exact h t ht hta⟩)
  obtain ⟨t, ht, hta⟩ := h
  rcases mem_union.mp ht with ht | ht
  · exact (hta.2 (hF t ht a ha hta.le ▸ Subset.refl _)).elim
  · exact ⟨t, ht, hta⟩

/-- A cardinality estimate for a family all of whose members contain
some point, via the sum of its point loads. -/
theorem ofSize_card_le_sum_load (F : ClauseFamily X) (l : ℕ) (hl : 0 < l) :
    (ofSize F l).card ≤ ∑ x : X, load F l x := by
  classical
  have hsub : ofSize F l ⊆ univ.biUnion (fun x : X =>
      F.filter fun a => a.card = l ∧ x ∈ a) := by
    intro a ha
    have hh := mem_filter.mp ha
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hh.2]; exact hl)
    exact mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨hh.1, hh.2, hx⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le)

/-- A bookkeeping state tracking every added clause along one branch
from the initial pruned family; it does not change the branching rule. -/
structure HistoryInvariant (threshold : ℕ → ℕ) (k : ℕ)
    (F A : ClauseFamily X) (depth rare : ℕ) : Prop where
  antichain : IsAntichain F
  width : ∀ a ∈ F, a.card ≤ k
  noEmpty : ∀ a ∈ F, a.Nonempty
  addedWidth : ∀ a ∈ A, 0 < a.card ∧ a.card ≤ k
  inClosure : A ⊆ upwardClosure F
  boundLoad : ∀ l, (ofSize A l).Nonempty → ∀ x : X,
    load F l x ≤ 2 * threshold (l - 1)
  boundRemoved : ∀ l, (ofSize (A \ F) l).card ≤
    (2 * threshold (l - 1)) * (smaller A l).card
  depth_le : depth ≤ A.card
  rareCost : (rare : ℚ) ≤ ∑ a ∈ A, 1 / (threshold a.card : ℚ)

/-- A new branch family is disjoint from all prior introductions. -/
theorem Flower.disjoint_history {F A : ClauseFamily X} {threshold : ℕ → ℕ}
    {k depth rare : ℕ} (h : HistoryInvariant threshold k F A depth rare)
    (w : Flower F threshold) (hpos : 0 < threshold w.i) (b : FlowerBranch) :
    Disjoint A (w.added b) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact w.added_not_subsumed h.antichain hpos b hb (mem_filter.mp (h.inClosure ha)).2

/-- No removed clause can contribute more than one unit to this
accounting bound, and a new strict subset can kill at most twice the
load threshold many active clauses of the given size. -/
theorem Flower.removed_increment {F A : ClauseFamily X} {threshold : ℕ → ℕ}
    {k depth rare : ℕ} (h : HistoryInvariant threshold k F A depth rare)
    (w : Flower F threshold) (hpos : 0 < threshold w.i) (b : FlowerBranch)
    (l : ℕ) :
    (ofSize ((A ∪ w.added b) \ w.child b) l).card ≤
      (ofSize (A \ F) l).card +
        (2 * threshold (l - 1)) * (smaller (w.added b) l).card := by
  classical
  let D := smaller (w.added b) l
  let kill (t : Finset X) := F.filter (fun s => s ∈ A ∧ s.card = l ∧ t ⊆ s)
  have hsub : ofSize ((A ∪ w.added b) \ w.child b) l ⊆
      ofSize (A \ F) l ∪ D.biUnion kill := by
    intro a ha
    have hh := mem_filter.mp ha
    have hsd := mem_sdiff.mp hh.1
    have haA : a ∈ A := by
      rcases mem_union.mp hsd.1 with haA | haB
      · exact haA
      · exact (hsd.2 (w.added_subset_child h.antichain hpos b haB)).elim
    by_cases hf : a ∈ F
    · obtain ⟨t, ht, hta⟩ := w.removed_has_new_subset h.antichain b hf hsd.2
      apply mem_union_right
      exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨ht, hh.2 ▸ card_lt_card hta⟩,
        mem_filter.mpr ⟨hf, haA, hh.2, hta.le⟩⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨haA, hf⟩, hh.2⟩)
  have hk : ∀ t ∈ D, (kill t).card ≤ 2 * threshold (l - 1) := by
    intro t ht
    by_cases hn : (ofSize A l).Nonempty
    · obtain ⟨x, hx⟩ := w.added_nonempty_clause b (mem_filter.mp ht).1
      refine (card_le_card (s := kill t)
          (t := F.filter fun a => a.card = l ∧ x ∈ a) ?_).trans (h.boundLoad l hn x)
      intro a ha
      have hh := mem_filter.mp ha
      exact mem_filter.mpr ⟨hh.1, hh.2.2.1, hh.2.2.2 hx⟩
    · have hz : kill t = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro a ha hh
        exact hn ⟨a, mem_filter.mpr ⟨hh.1, hh.2.1⟩⟩
      simp [hz]
  calc
    _ ≤ (ofSize (A \ F) l ∪ D.biUnion kill).card := card_le_card hsub
    _ ≤ (ofSize (A \ F) l).card + (D.biUnion kill).card := card_union_le _ _
    _ ≤ (ofSize (A \ F) l).card + ∑ t ∈ D, (kill t).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ (ofSize (A \ F) l).card + (2 * threshold (l - 1)) * D.card := by
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _ ∈ D, 2 * threshold (l - 1) := sum_le_sum hk
        _ = _ := by simp [Nat.mul_comm]


theorem history_initial (threshold : ℕ → ℕ) (F : ClauseFamily X) (k : ℕ)
    (hw : ∀ a ∈ F, a.card ≤ k) (hn : ∀ a ∈ F, a.Nonempty) :
    HistoryInvariant threshold k (prune F) ∅ 0 0 where
  antichain := prune_antichain _
  width := fun a ha => hw a (prune_subset F ha)
  noEmpty := fun a ha => hn a (prune_subset F ha)
  addedWidth := by simp
  inClosure := empty_subset _
  boundLoad := by simp [ofSize]
  boundRemoved := by simp [ofSize, smaller]
  depth_le := by simp
  rareCost := by simp

/-- A single branch step maintains all history bounds, including the
weighted potential which charges at most one rare choice for its
entire set of new petals. -/
theorem HistoryInvariant.step {F A : ClauseFamily X} {threshold : ℕ → ℕ}
    {k depth rare : ℕ} (h : HistoryInvariant threshold k F A depth rare)
    (w : Flower F threshold) (hw : w.IsChosen)
    (hpos : ∀ i, 0 < threshold i) (h0 : 1 < threshold 0)
    (b : FlowerBranch) :
    HistoryInvariant threshold k (w.child b) (A ∪ w.added b)
      (depth + 1) (rare + if b = .heart then 0 else 1) := by
  classical
  have hD := w.disjoint_history h (hpos _) b
  have hsurvive := w.added_subset_child h.antichain (hpos _) b
  have hwidth (a : Finset X) (ha : a ∈ w.added b) : a.card ≤ k := by
    obtain ⟨s, hs, hs'⟩ := w.added_proper_source (hpos _) b ha
    exact (card_le_card hs'.le).trans (h.width s hs)
  refine ⟨prune_antichain _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_union.mp (prune_subset _ ha) with ha | ha
    · exact h.width a ha
    · exact hwidth a ha
  · intro a ha
    rcases mem_union.mp (prune_subset _ ha) with ha | ha
    · exact h.noEmpty a ha
    · exact w.added_nonempty_clause b ha
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact h.addedWidth a ha
    · exact ⟨(w.added_nonempty_clause b ha).card_pos, hwidth a ha⟩
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · rw [Flower.child, upwardClosure_prune]
      exact upwardClosure_mono subset_union_left (h.inClosure ha)
    · exact mem_filter.mpr ⟨mem_univ _, ⟨a, hsurvive ha, Subset.refl _⟩⟩
  · intro l hl x
    rw [ofSize_union] at hl
    by_cases hn : (ofSize (w.added b) l).Nonempty
    · exact w.child_load_le hw hpos h0 b l x hn
    · have he := not_nonempty_iff_eq_empty.mp hn
      rw [he, union_empty] at hl
      exact (w.child_load_le_of_no_new b l x he).trans (h.boundLoad l hl x)
  · intro l
    have hi := w.removed_increment h (hpos _) b l
    have hd : Disjoint (smaller A l) (smaller (w.added b) l) :=
      hD.mono (filter_subset _ _) (filter_subset _ _)
    rw [smaller_union, card_union_of_disjoint hd, Nat.mul_add]
    exact hi.trans (Nat.add_le_add_right (h.boundRemoved l) _)
  · rw [card_union_of_disjoint hD]
    have hnew : (w.added b).Nonempty := by
      cases b with
      | heart | both => simp [Flower.added]
      | petals => exact card_pos.mp (lt_of_lt_of_le (hpos _) w.petal_many)
    have hg := h.depth_le
    have hp := hnew.card_pos
    omega
  · rw [sum_union hD, Nat.cast_add]
    apply add_le_add h.rareCost
    have hnonneg (a : Finset X) (_ : a ∈ w.added b) :
        0 ≤ (1 : ℚ) / threshold a.card := by positivity
    have hpetal : (1 : ℚ) ≤ ∑ a ∈ w.petals, 1 / (threshold a.card : ℚ) := by
      have he : (∑ a ∈ w.petals, 1 / (threshold a.card : ℚ)) =
          (w.petals.card : ℚ) * (1 / (threshold w.i : ℚ)) := by
        calc
          _ = ∑ _ ∈ w.petals, 1 / (threshold w.i : ℚ) := by
            apply sum_congr rfl
            intro a ha
            rw [w.petal_card ha]
          _ = _ := by simp [nsmul_eq_mul]
      rw [he, mul_one_div]
      apply (le_div_iff₀ (by exact_mod_cast hpos w.i)).mpr
      simpa using (show (threshold w.i : ℚ) ≤ w.petals.card by exact_mod_cast w.petal_many)
    cases b with
    | heart => simpa using (sum_nonneg hnonneg)
    | petals => simpa [Flower.added] using hpetal
    | both =>
        have hp : (1 : ℚ) ≤ ∑ a ∈ w.added .both, 1 / (threshold a.card : ℚ) :=
          hpetal.trans (sum_le_sum_of_subset_of_nonneg
            (fun a ha => mem_insert_of_mem ha) (fun a ha _ => hnonneg a ha))
        simpa using hp

end TruthMines.Core.Complexity.SubexponentialSAT.Sparsification



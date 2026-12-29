module

public import TruthMines.Core.Complexity.Sparsification.Budget
public import TruthMines.Core.Complexity.Sparsification.Candidates
public import Mathlib.Data.List.OfFn

/-! The actual finite weak-sunflower recursion tree and the injection
of its leaves into short words with few non-heart choices. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.Sparsification

open scoped BigOperators
open Finset

variable {X : Type*} [fintypeX : Fintype X] [DecidableEq X]

/-- The binary disjunction tree of IPZ Reduce. -/
inductive Tree (threshold : ℕ → ℕ) : ClauseFamily X → Type _
  | leaf (F : ClauseFamily X) (h : ¬Nonempty (Flower F threshold)) : Tree threshold F
  | branch {F : ClauseFamily X} (w : Flower F threshold) (hw : w.IsChosen)
      (heart : Tree threshold (w.child .heart)) (petals : Tree threshold (w.child .petals)) :
      Tree threshold F

include fintypeX in
/-- Existence of the reduction tree with a minimum-priority flower at
every internal node, proved using the finite candidate family. The recursive call terminates
by the proved strict growth of finiteUpperClosure. -/
theorem exists_tree (threshold : ℕ → ℕ) (hpos : ∀ i, 0 < threshold i)
    (k : ℕ) (F : ClauseFamily X)
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset X))) (hw : ∀ c ∈ F, c.card ≤ k) :
    Nonempty (Tree threshold F) := by
  generalize hN : 2 ^ Fintype.card X - (finiteUpperClosure F).card = N
  induction N using Nat.strong_induction_on generalizing F with
  | h N ih =>
      by_cases h : Nonempty (Flower F threshold)
      · obtain ⟨a, ha, hchosen⟩ := exists_chosen_candidate F threshold k hw hpos h
        let w := flowerOfCandidate F threshold a (mem_filter.mp ha).2
        have hex (b : FlowerBranch) : Nonempty (Tree threshold (w.child b)) := by
          have hu := card_lt_card (w.finiteUpperClosure_ssubset hF (hpos _) b)
          have hc : (finiteUpperClosure (w.child b)).card ≤ 2 ^ Fintype.card X := by
            calc
              _ ≤ ((univ : Finset X).powerset).card :=
                card_le_card fun p hp => mem_powerset.mpr (subset_univ p)
              _ = _ := by simp
          have hd : 2 ^ Fintype.card X - (finiteUpperClosure (w.child b)).card < N := by omega
          have childWidth (c : Finset X) (hc : c ∈ w.child b) : c.card ≤ k := by
            rcases mem_union.mp (prune_subset _ hc) with hc | hc
            · exact hw c hc
            · obtain ⟨d, hd, hcd⟩ := w.added_proper_source (hpos _) b hc
              exact (card_le_card hcd.le).trans (hw d hd)
          exact ih _ hd (w.child b) (prune_antichain _) childWidth rfl
        exact ⟨.branch w hchosen (hex .heart).some (hex .petals).some⟩
      · exact ⟨.leaf F h⟩

include fintypeX in
noncomputable def makeTree (threshold : ℕ → ℕ) (hpos : ∀ i, 0 < threshold i)
    (k : ℕ) (F : ClauseFamily X) (hF : IsAntichain (· ⊆ ·) (F : Set (Finset X)))
    (hw : ∀ c ∈ F, c.card ≤ k) : Tree threshold F :=
  (exists_tree threshold hpos k F hF hw).some

/-- Leaves carry both the exact resulting clause family and the unique
branch word from the root. -/
noncomputable def Tree.leaves {threshold : ℕ → ℕ} {F : ClauseFamily X} :
    Tree threshold F → List (List FlowerBranch × ClauseFamily X)
  | .leaf f _ => [([], f)]
  | .branch _ _ h p =>
    h.leaves.map (fun t => (.heart :: t.1, t.2)) ++
    p.leaves.map (fun t => (.petals :: t.1, t.2))

def rareCount (p : List FlowerBranch) : ℕ := (p.filter (· != .heart)).length

lemma rareCount_cons (b : FlowerBranch) (p : List FlowerBranch) :
    rareCount (b :: p) = rareCount p + if b = .heart then 0 else 1 := by
  cases b <;> simp [rareCount]

omit [Fintype X] in
/-- The disjunction represented by the leaves is exactly the original
covering problem, for every assignment of true literals. -/
theorem Tree.covers_leaf_iff {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (T : Tree threshold F) (s : Finset X) :
    Covers F s ↔ ∃ l ∈ T.leaves, Covers l.2 s := by
  induction T with
  | leaf f h => simp [Tree.leaves]
  | branch w hw heart petals hh hp =>
      rw [w.covers_branch_iff, hh, hp]
      simp only [Tree.leaves, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨l, hl, hc⟩ | ⟨l, hl, hc⟩)
        · exact ⟨(.heart :: l.1, l.2), Or.inl ⟨l, hl, rfl⟩, hc⟩
        · exact ⟨(.petals :: l.1, l.2), Or.inr ⟨l, hl, rfl⟩, hc⟩
      · rintro ⟨l, ⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩, hc⟩
        · exact Or.inl ⟨p, hp', hc⟩
        · exact Or.inr ⟨p, hp', hc⟩

/-- The full root-to-leaf history bound, including the leaf's final
no-flower condition. -/
theorem Tree.history_of_leaf {a k depth rare : ℕ} {F A : ClauseFamily X}
    (ha : 1 < a) (h : HistoryInvariant (thresholdFor a) k F A depth rare)
    (T : Tree (thresholdFor a) F) {l : List FlowerBranch × ClauseFamily X}
    (hl : l ∈ T.leaves) :
    ∃ A', HistoryInvariant (thresholdFor a) k l.2 A'
      (depth + l.1.length) (rare + rareCount l.1) ∧
      ¬Nonempty (Flower l.2 (thresholdFor a)) := by
  induction T generalizing A depth rare l with
  | leaf f hnf =>
      simp only [Tree.leaves, List.mem_singleton] at hl
      subst l
      exact ⟨A, by simpa [rareCount] using h, hnf⟩
  | branch w hw heart petals hh hp =>
      simp only [Tree.leaves, List.mem_append, List.mem_map] at hl
      have h0 : 1 < thresholdFor a 0 := by simpa [thresholdFor, introBudget] using ha
      have hpos := thresholdFor_pos (Nat.zero_lt_of_lt ha)
      rcases hl with ⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩
      · obtain ⟨A', hA', hnf⟩ := hh (h.step w hw hpos h0 .heart) hp'
        refine ⟨A', ?_, hnf⟩
        convert hA' using 1 <;> simp [rareCount_cons]
        all_goals omega
      · obtain ⟨A', hA', hnf⟩ := hp (h.step w hw hpos h0 .petals) hp'
        refine ⟨A', ?_, hnf⟩
        convert hA' using 1 <;> simp [rareCount_cons] <;> omega
omit [Fintype X] in
/-- When the process halts, every variable has bounded occurrences in
each clause-size class. -/
theorem load_le_of_no_flower {F : ClauseFamily X} {threshold : ℕ → ℕ}
    (hn : ¬Nonempty (Flower F threshold)) (h0 : 1 < threshold 0)
    (l : ℕ) (hl : 0 < l) (x : X) :
    load F l x < threshold (l - 1) := by
  by_cases h : l = 1
  · subst l
    exact (load_one_le F x).trans_lt h0
  · by_contra! hh
    let w : Flower F threshold :=
      { heart := {x}
        j := l
        i := l - 1
        heart_nonempty := singleton_nonempty _
        petal_pos := by omega
        size_eq := by simp; omega
        many := by simpa [flowerClauses, load, singleton_subset_iff] using hh }
    exact hn ⟨w⟩


/-- A family G is a restriction of F in the original IPZ sense: every
old clause contains a clause of G. -/
def IsRestriction (F G : ClauseFamily X) : Prop :=
  ∀ c ∈ F, ∃ d ∈ G, d ⊆ c

omit fintypeX [DecidableEq X] in
theorem IsRestriction.refl (F : ClauseFamily X) : IsRestriction F F :=
  fun c hc => ⟨c, hc, Subset.refl _⟩

omit fintypeX [DecidableEq X] in
theorem IsRestriction.trans {F G H : ClauseFamily X} (h₁ : IsRestriction F G)
    (h₂ : IsRestriction G H) : IsRestriction F H := by
  intro c hc
  obtain ⟨d, hd, hdc⟩ := h₁ c hc
  obtain ⟨e, he, hed⟩ := h₂ d hd
  exact ⟨e, he, hed.trans hdc⟩

omit fintypeX in
theorem prune_restriction (F : ClauseFamily X) : IsRestriction F (prune F) :=
  fun _ hc => exists_pruned_subset hc

omit fintypeX in
theorem Flower.child_restriction {F : ClauseFamily X} {threshold : ℕ → ℕ}
    (w : Flower F threshold) (b : FlowerBranch) : IsRestriction F (w.child b) :=
  fun _ hc => exists_pruned_subset (mem_union_left _ hc)

omit fintypeX in
theorem Tree.restriction_of_leaf {F : ClauseFamily X} {threshold : ℕ → ℕ}
    (T : Tree threshold F) {l : List FlowerBranch × ClauseFamily X} (hl : l ∈ T.leaves) :
    IsRestriction F l.2 := by
  induction T generalizing l with
  | leaf f hn =>
      simp only [Tree.leaves, List.mem_singleton] at hl
      subst l
      exact IsRestriction.refl _
  | branch w hw heart petals hh hp =>
      simp only [Tree.leaves, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩
      · exact (w.child_restriction .heart).trans (hh (l := p) hp')
      · exact (w.child_restriction .petals).trans (hp (l := p) hp')

end TruthMines.Core.Complexity.Sparsification

module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparsificationBudget
public import Mathlib.Data.List.OfFn

/-! The actual finite weak-sunflower recursion tree and the injection
of its leaves into short words with few non-heart choices. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

open scoped BigOperators Classical
open Finset

variable {X : Type*} [fintypeX : Fintype X] [DecidableEq X]

/-- A finite disjunction tree, also supporting signed inclusion-exclusion
for the exact counting version of sparsification. -/
inductive Tree (threshold : ℕ → ℕ) : ClauseFamily X → Type _
  | leaf (F : ClauseFamily X) (h : ¬Nonempty (Flower F threshold)) : Tree threshold F
  | branch {F : ClauseFamily X} (w : Flower F threshold) (hw : w.IsChosen)
      (heart : Tree threshold (w.child .heart)) (petals : Tree threshold (w.child .petals))
      (both : Tree threshold (w.child .both)) : Tree threshold F

include fintypeX in
/-- Existence by the strictly increasing upward closure; the next
flower can be selected through a finite search among all candidate
hearts and sizes. -/
theorem exists_tree (threshold : ℕ → ℕ) (hpos : ∀ i, 0 < threshold i)
    (F : ClauseFamily X) (hF : IsAntichain F) : Nonempty (Tree threshold F) := by
  generalize hN : 2 ^ Fintype.card X - (upwardClosure F).card = N
  induction N using Nat.strong_induction_on generalizing F with
  | h N ih =>
      by_cases h : Nonempty (Flower F threshold)
      · obtain ⟨w, hw⟩ := exists_chosen_flower h
        have hex (b : FlowerBranch) : Nonempty (Tree threshold (w.child b)) := by
          have hu := card_lt_card (w.upwardClosure_ssubset hF (hpos _) b)
          have hc : (upwardClosure (w.child b)).card ≤ 2 ^ Fintype.card X := by
            calc
              _ ≤ ((univ : Finset X).powerset).card :=
                card_le_card fun p hp => mem_powerset.mpr (subset_univ p)
              _ = _ := by simp
          have hd : 2 ^ Fintype.card X - (upwardClosure (w.child b)).card < N := by omega
          exact ih _ hd (w.child b) (prune_antichain _) rfl
        exact ⟨.branch w hw (hex .heart).some (hex .petals).some (hex .both).some⟩
      · exact ⟨.leaf F h⟩

include fintypeX in
noncomputable def makeTree (threshold : ℕ → ℕ) (hpos : ∀ i, 0 < threshold i)
    (F : ClauseFamily X) (hF : IsAntichain F) : Tree threshold F :=
  (exists_tree threshold hpos F hF).some

/-- Leaves carry both the exact resulting clause family and the unique
branch word from the root. -/
noncomputable def Tree.leaves {threshold : ℕ → ℕ} {F : ClauseFamily X} :
    Tree threshold F → List (List FlowerBranch × ClauseFamily X)
  | .leaf f _ => [([], f)]
  | .branch _ _ h p b =>
    h.leaves.map (fun t => (.heart :: t.1, t.2)) ++
    p.leaves.map (fun t => (.petals :: t.1, t.2)) ++
    b.leaves.map (fun t => (.both :: t.1, t.2))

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
  | branch w hw heart petals both hh hp hb =>
      rw [w.covers_branch_iff, hh, hp]
      simp only [Tree.leaves, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨l, hl, hc⟩ | ⟨l, hl, hc⟩)
        · exact ⟨(.heart :: l.1, l.2), Or.inl (Or.inl ⟨l, hl, rfl⟩), hc⟩
        · exact ⟨(.petals :: l.1, l.2), Or.inl (Or.inr ⟨l, hl, rfl⟩), hc⟩
      · rintro ⟨l, (⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩) | ⟨p, hp', rfl⟩, hc⟩
        · exact Or.inl ⟨p, hp', hc⟩
        · exact Or.inr ⟨p, hp', hc⟩
        · have hh' := hb.mpr ⟨p, hp', hc⟩
          exact Or.inl (hh.mp ((w.covers_both_iff s).mp hh').1)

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
  | branch w hw heart petals both hh hp hb =>
      simp only [Tree.leaves, List.mem_append, List.mem_map] at hl
      have h0 : 1 < thresholdFor a 0 := by simpa [thresholdFor, introBudget] using ha
      have hpos := thresholdFor_pos (Nat.zero_lt_of_lt ha)
      rcases hl with (⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩) | ⟨p, hp', rfl⟩
      · obtain ⟨A', hA', hnf⟩ := hh (h.step w hw hpos h0 .heart) hp'
        refine ⟨A', ?_, hnf⟩
        convert hA' using 1 <;> simp [rareCount_cons]
        all_goals omega
      · obtain ⟨A', hA', hnf⟩ := hp (h.step w hw hpos h0 .petals) hp'
        refine ⟨A', ?_, hnf⟩
        convert hA' using 1 <;> simp [rareCount_cons] <;> omega
      · obtain ⟨A', hA', hnf⟩ := hb (h.step w hw hpos h0 .both) hp'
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


/-- Sign of a branch word for exact inclusion-exclusion. -/
def wordSign (p : List FlowerBranch) : ℤ :=
  (-1) ^ (p.filter (· == .both)).length

theorem wordSign_cons (b : FlowerBranch) (p : List FlowerBranch) :
    wordSign (b :: p) = wordSign p * (if b = .both then -1 else 1) := by
  cases b <;> simp [wordSign, pow_succ]

omit fintypeX in
/-- Signed inclusion-exclusion holds pointwise at every assignment;
in particular it can be summed over actual Boolean assignments without
requiring the leaf covering problems to be disjoint. -/
theorem Tree.cover_indicator {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (T : Tree threshold F) (s : Finset X) :
    (if Covers F s then (1 : ℤ) else 0) =
      (T.leaves.map fun l => wordSign l.1 * (if Covers l.2 s then (1 : ℤ) else 0)).sum := by
  classical
  induction T with
  | leaf f h => simp [Tree.leaves, wordSign]
  | branch w hw heart petals both hh hp hb =>
      have hs (l : List (List FlowerBranch × ClauseFamily X)) (c : ℤ) :
          (l.map (fun t => wordSign t.1 * c * (if Covers t.2 s then (1 : ℤ) else 0))).sum =
          c * (l.map fun t => wordSign t.1 * (if Covers t.2 s then (1 : ℤ) else 0)).sum := by
        induction l with
        | nil => simp
        | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            ring
      simp only [Tree.leaves, List.map_append, List.map_map, List.sum_append]
      simp only [Function.comp_def, wordSign_cons, reduceCtorEq, ite_true, ite_false, hs,
        ← hh, ← hp, ← hb, one_mul, neg_one_mul]
      rw [w.covers_branch_iff, w.covers_both_iff]
      by_cases h₁ : Covers (w.child .heart) s <;>
        by_cases h₂ : Covers (w.child .petals) s <;> simp [h₁, h₂]

end TruthMines.Core.Complexity.SubexponentialSAT.Sparsification


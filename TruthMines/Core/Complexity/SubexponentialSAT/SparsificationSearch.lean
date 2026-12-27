module

public import TruthMines.Core.Complexity.SubexponentialSAT.Sparsification
public import Mathlib.Data.Nat.Choose.Basic

/-! Finite search for the IPZ priority rule, with a polynomial bound on
the number of candidate hearts. The search never enumerates all
subsets of the complete variable universe. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

open scoped BigOperators Classical
open Finset

variable {X : Type*} [DecidableEq X]

/-- Every possible nonempty heart is contained in an actual clause. -/
def candidateHearts (F : ClauseFamily X) : ClauseFamily X :=
  F.biUnion Finset.powerset

theorem candidateHearts_card (F : ClauseFamily X) (k : ℕ)
    (hw : ∀ c ∈ F, c.card ≤ k) :
    (candidateHearts F).card ≤ F.card * 2 ^ k := by
  unfold candidateHearts
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ F, 2 ^ k := by
      apply sum_le_sum
      intro c hc
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) (hw c hc)
    _ = _ := by simp

abbrev Candidate := ℕ × ℕ × Finset X

def candidateValid (F : ClauseFamily X) (threshold : ℕ → ℕ) (a : Candidate (X := X)) : Prop :=
  a.2.2.Nonempty ∧ 0 < a.2.1 ∧ a.1 = a.2.2.card + a.2.1 ∧
    threshold a.2.1 ≤ (flowerClauses F a.1 a.2.2).card

/-- Check all sizes and all hearts contained in one of the actual
clauses. Each candidate is checked by scanning the current family. -/
noncomputable def candidates (F : ClauseFamily X) (threshold : ℕ → ℕ) (k : ℕ) :
    Finset (Candidate (X := X)) :=
  ((range (k + 1)) ×ˢ ((range (k + 1)) ×ˢ candidateHearts F)).filter
    (candidateValid F threshold)

theorem candidates_card (F : ClauseFamily X) (threshold : ℕ → ℕ) (k : ℕ)
    (hw : ∀ c ∈ F, c.card ≤ k) :
    (candidates F threshold k).card ≤ (k + 1) * (k + 1) * (F.card * 2 ^ k) := by
  unfold candidates
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_product, card_range]
  have h := candidateHearts_card F k hw
  calc
    _ ≤ (k + 1) * ((k + 1) * (F.card * 2 ^ k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

/-- Valid candidates produce exactly the required weak flowers. -/
def flowerOfCandidate (F : ClauseFamily X) (threshold : ℕ → ℕ)
    (a : Candidate (X := X)) (ha : candidateValid F threshold a) :
    Flower F threshold where
  j := a.1
  i := a.2.1
  heart := a.2.2
  heart_nonempty := ha.1
  petal_pos := ha.2.1
  size_eq := ha.2.2.1
  many := ha.2.2.2

theorem Flower.mem_candidates {F : ClauseFamily X} {threshold : ℕ → ℕ} (w : Flower F threshold)
    (hpos : 0 < threshold w.i) (k : ℕ) (hw : ∀ c ∈ F, c.card ≤ k) :
    (w.j, w.i, w.heart) ∈ candidates F threshold k := by
  obtain ⟨c, hc⟩ := card_pos.mp (hpos.trans_le w.many)
  have hh := mem_filter.mp hc
  have hj : w.j ≤ k := hh.2.1 ▸ hw c hh.1
  have hi : w.i ≤ k := by have := w.size_eq; omega
  unfold candidates
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),
      mem_biUnion.mpr ⟨c, hh.1, mem_powerset.mpr hh.2.2⟩⟩⟩,
    w.heart_nonempty, w.petal_pos, w.size_eq, w.many⟩

theorem candidates_nonempty_iff (F : ClauseFamily X) (threshold : ℕ → ℕ) (k : ℕ)
    (hw : ∀ c ∈ F, c.card ≤ k) (hpos : ∀ i, 0 < threshold i) :
    (candidates F threshold k).Nonempty ↔ Nonempty (Flower F threshold) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨flowerOfCandidate F threshold a (mem_filter.mp ha).2⟩
  · rintro ⟨w⟩
    exact ⟨_, w.mem_candidates (hpos _) k hw⟩

/-- Encoding the lexicographic (clause size, petal size) priority by
a single natural number. -/
def candidatePriority (k : ℕ) (a : Candidate (X := X)) : ℕ :=
  a.1 * (k + 1) + a.2.1

omit [DecidableEq X] in
theorem candidatePriority_le_iff (k : ℕ) (a b : Candidate (X := X))
    (ha : a.2.1 ≤ k) (hb : b.2.1 ≤ k) :
    candidatePriority k a ≤ candidatePriority k b ↔
      a.1 ≤ b.1 ∧ (a.1 = b.1 → a.2.1 ≤ b.2.1) := by
  unfold candidatePriority
  constructor
  · intro h
    have hfirst : a.1 ≤ b.1 := by
      by_contra! hn
      have hh := Nat.mul_le_mul_right (k + 1) (show b.1 + 1 ≤ a.1 by omega)
      rw [Nat.add_mul, one_mul] at hh
      omega
    exact ⟨hfirst, fun he => by rw [he] at h; omega⟩
  · rintro ⟨h₁, h₂⟩
    by_cases he : a.1 = b.1
    · rw [he]
      exact Nat.add_le_add_left (h₂ he) _
    · have hh := Nat.mul_le_mul_right (k + 1) (show a.1 + 1 ≤ b.1 by omega)
      rw [Nat.add_mul, one_mul] at hh
      omega

/-- Choose a minimum-priority element among the finite candidates.
An enumeration of this very set, not of all literal subsets, implements
the priority rule in polynomially many candidate checks for fixed k. -/
theorem exists_chosen_candidate (F : ClauseFamily X) (threshold : ℕ → ℕ) (k : ℕ)
    (hw : ∀ c ∈ F, c.card ≤ k) (hpos : ∀ i, 0 < threshold i)
    (h : Nonempty (Flower F threshold)) :
    ∃ a : Candidate (X := X), ∃ ha : a ∈ candidates F threshold k,
      (flowerOfCandidate F threshold a (mem_filter.mp ha).2).IsChosen := by
  obtain ⟨a, ha, hmin⟩ := (candidates F threshold k).exists_min_image
    (candidatePriority k) ((candidates_nonempty_iff F threshold k hw hpos).mpr h)
  refine ⟨a, ha, fun b => ?_⟩
  have hb := b.mem_candidates (hpos _) k hw
  have hia := mem_range.mp (mem_product.mp (mem_product.mp (mem_filter.mp ha).1).2).1
  have hib := mem_range.mp (mem_product.mp (mem_product.mp (mem_filter.mp hb).1).2).1
  exact (candidatePriority_le_iff k a (b.j, b.i, b.heart) (by omega) (by omega)).mp
    (hmin _ hb)


section Work

variable [Fintype X]

/-- Crude uniform polynomial bound on all current clause families of
width at most k, even before sparsification (duplicates are absent). -/
def familyBudget (X : Type*) [Fintype X] (k : ℕ) : ℕ :=
  (k + 1) * (Fintype.card X + 1) ^ k

theorem family_card_le (F : ClauseFamily X) (k : ℕ) (hw : ∀ c ∈ F, c.card ≤ k) :
    F.card ≤ familyBudget X k := by
  classical
  have hs : F ⊆ (range (k + 1)).biUnion (fun n => (univ : Finset X).powersetCard n) := by
    intro c hc
    exact mem_biUnion.mpr ⟨c.card, mem_range.mpr (Nat.lt_succ_of_le (hw c hc)),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ n ∈ range (k + 1), ((univ : Finset X).powersetCard n).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range (k + 1), (Fintype.card X + 1) ^ k := by
      apply sum_le_sum
      intro n hn
      rw [card_powersetCard, card_univ]
      calc
        _ ≤ (Fintype.card X)^n := Nat.choose_le_pow _ _
        _ ≤ (Fintype.card X + 1)^n := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hn; omega)
    _ = _ := by simp [familyBudget]

/-- Count all candidate triples before validity filtering, including
the rejected candidates, so no search cost is hidden by filtering. -/
noncomputable def candidateSlots (F : ClauseFamily X) (k : ℕ) : ℕ :=
  ((range (k + 1)) ×ˢ ((range (k + 1)) ×ˢ candidateHearts F)).card

theorem candidateSlots_le (F : ClauseFamily X) (k : ℕ) (hw : ∀ c ∈ F, c.card ≤ k) :
    candidateSlots F k ≤ (k + 1) * (k + 1) * (familyBudget X k * 2 ^ k) := by
  unfold candidateSlots
  simp only [card_product, card_range]
  have hh := (candidateHearts_card F k hw).trans (Nat.mul_le_mul_right _ (family_card_le F k hw))
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)).trans_eq (by ring)

/-- A charged unit is one examination of a bounded-width clause or one
bounded-width subset comparison: pruning all pairs, generating all
hearts, and checking every candidate against the entire family. -/
noncomputable def nodeSearchWork (F : ClauseFamily X) (k : ℕ) : ℕ :=
  (F.card + 1) ^ 2 + 2 ^ k * (F.card + 1) + candidateSlots F k * (F.card + 1)

def nodeWorkBudget (X : Type*) [Fintype X] (k : ℕ) : ℕ :=
  (familyBudget X k + 1)^2 + 2^k * (familyBudget X k + 1) +
    ((k + 1) * (k + 1) * (familyBudget X k * 2^k)) * (familyBudget X k + 1)

theorem nodeSearchWork_le (F : ClauseFamily X) (k : ℕ) (hw : ∀ c ∈ F, c.card ≤ k) :
    nodeSearchWork F k ≤ nodeWorkBudget X k := by
  unfold nodeSearchWork nodeWorkBudget
  have hf := family_card_le F k hw
  have hc := candidateSlots_le F k hw
  gcongr

/-- Total combinatorial work of the selected tree is at most a
polynomial in the universe size, times its leaf bound. This counts
all local scans and comparisons, not just successful flowers. -/
theorem Tree.totalSearchWork_le {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (T : Tree threshold F) (hpos : ∀ i, 0 < threshold i)
    (k : ℕ) (hw : ∀ p ∈ F, p.card ≤ k) :
    (T.nodeFamilies.map (fun G => nodeSearchWork G k)).sum ≤
      2 * T.leaves.length * nodeWorkBudget X k := by
  have hsum (L : List (ClauseFamily X)) (hL : ∀ G ∈ L, G ∈ T.nodeFamilies) :
      (L.map (fun G => nodeSearchWork G k)).sum ≤ L.length * nodeWorkBudget X k := by
    induction L with
    | nil => simp
    | cons G L ih =>
        have hG := nodeSearchWork_le G k (T.node_width hpos k hw (hL G List.mem_cons_self))
        have hR := ih (fun G hG => hL G (List.mem_cons_of_mem _ hG))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  exact (hsum T.nodeFamilies (fun _ h => h)).trans
    (Nat.mul_le_mul_right _ (T.nodes_le_leaves.trans (Nat.sub_le _ _)))


/-- Uniform quantitative tree bound and total charge for the actual
weak-flower search. The finite local search at each node is bounded
by nodeWorkBudget, and this is a polynomial for fixed k. -/
theorem ipz_tree_search_bound (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 1 < a ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X], ∀ F : ClauseFamily X,
        (∀ c ∈ F, c.card ≤ k) → (∀ c ∈ F, c.Nonempty) →
        ∃ T : Tree (thresholdFor a) (prune F),
          (T.leaves.length : ℝ) ≤ Real.exp (ε * Fintype.card X) ∧
          ((T.nodeFamilies.map (fun G => nodeSearchWork G k)).sum : ℝ) ≤
            2 * Real.exp (ε * Fintype.card X) * nodeWorkBudget X k := by
  obtain ⟨a, ha, z, hz, hz1, hr⟩ := exists_small_sparsification_rate k ε hε
  refine ⟨a, ha, ?_⟩
  intro X _ _ F hw hn
  have hpos := thresholdFor_pos (Nat.zero_lt_of_lt ha)
  let T := makeTree (thresholdFor a) hpos (prune F) (prune_antichain _)
  have hT : (T.leaves.length : ℝ) ≤ Real.exp (ε * Fintype.card X) :=
    (T.initial_card_le_exp ha F hw hn z hz hz1).trans (Real.exp_le_exp.mpr (by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left hr.le (by positivity)))
  refine ⟨T, hT, ?_⟩
  have h := T.totalSearchWork_le hpos k (fun c hc => hw c (prune_subset _ hc))
  have h' : ((T.nodeFamilies.map (fun G => nodeSearchWork G k)).sum : ℝ) ≤
      2 * (T.leaves.length : ℝ) * nodeWorkBudget X k := by exact_mod_cast h
  exact h'.trans (by gcongr)

end Work

end TruthMines.Core.Complexity.SubexponentialSAT.Sparsification


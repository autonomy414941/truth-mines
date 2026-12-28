module

public import TruthMines.Core.Complexity.Sparsification.Load
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Explicit candidate generation and finite minimum-priority scan, with a polynomial bound on
the number of candidate hearts. The search never enumerates all
subsets of the complete variable universe. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.Sparsification

open scoped BigOperators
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

instance (F : ClauseFamily X) (threshold : ℕ → ℕ) (a : Candidate (X := X)) :
    Decidable (candidateValid F threshold a) := by
  unfold candidateValid
  infer_instance

/-- Check all sizes and all hearts contained in one of the actual
clauses. Each candidate is checked by scanning the current family. -/
def candidates (F : ClauseFamily X) (threshold : ℕ → ℕ) (k : ℕ) :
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

/-- Scan a concrete list of candidates from right to left, keeping
the minimum priority. This is a computable finite comparison procedure
and does not inspect or transform an unbounded search space. -/
def scanMinimum (k : ℕ) : List (Candidate (X := X)) → Option (Candidate (X := X))
  | [] => none
  | a :: as =>
    match scanMinimum k as with
    | none => some a
    | some b => some (if candidatePriority k a ≤ candidatePriority k b then a else b)

omit [DecidableEq X] in
theorem scanMinimum_spec (k : ℕ) (L : List (Candidate (X := X))) :
    match scanMinimum k L with
    | none => L = []
    | some a => a ∈ L ∧ ∀ b ∈ L, candidatePriority k a ≤ candidatePriority k b := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      simp only [scanMinimum]
      cases h : scanMinimum k as with
      | none =>
          rw [h] at ih
          subst as
          simp
      | some b =>
          rw [h] at ih
          by_cases hab : candidatePriority k a ≤ candidatePriority k b
          · simp only [ite_eq_left hab]
            refine ⟨List.mem_cons_self, fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact le_rfl
            · exact hab.trans (ih.2 c hc)
          · simp only [ite_eq_right hab]
            refine ⟨List.mem_cons_of_mem _ ih.1, fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact (le_of_not_ge hab)
            · exact ih.2 c hc

/-- Choose a minimum-priority element among the finite candidates.
An enumeration of this very set, not of all literal subsets, implements
the priority rule in polynomially many candidate checks for fixed k. -/
theorem exists_chosen_candidate (F : ClauseFamily X) (threshold : ℕ → ℕ) (k : ℕ)
    (hw : ∀ c ∈ F, c.card ≤ k) (hpos : ∀ i, 0 < threshold i)
    (h : Nonempty (Flower F threshold)) :
    ∃ a : Candidate (X := X), ∃ ha : a ∈ candidates F threshold k,
      (flowerOfCandidate F threshold a (mem_filter.mp ha).2).IsChosen := by
  let L := (candidates F threshold k).toList
  have hL := scanMinimum_spec k L
  cases hs : scanMinimum k L with
  | none =>
      rw [hs] at hL
      obtain ⟨w⟩ := h
      have hw' := w.mem_candidates (hpos _) k hw
      have hh : (w.j,w.i,w.heart) ∈ L := mem_toList.mpr hw'
      rw [hL] at hh
      simp at hh
  | some a =>
      rw [hs] at hL
      have ha := mem_toList.mp hL.1
      have hmin (b : Candidate (X := X)) (hb : b ∈ candidates F threshold k) :=
        hL.2 b (mem_toList.mpr hb)
      refine ⟨a, ha, fun b => ?_⟩
      have hb := b.mem_candidates (hpos _) k hw
      have hia := mem_range.mp (mem_product.mp (mem_product.mp (mem_filter.mp ha).1).2).1
      have hib := mem_range.mp (mem_product.mp (mem_product.mp (mem_filter.mp hb).1).2).1
      exact (candidatePriority_le_iff k a (b.j, b.i, b.heart) (by omega) (by omega)).mp
        (hmin _ hb)

end TruthMines.Core.Complexity.Sparsification

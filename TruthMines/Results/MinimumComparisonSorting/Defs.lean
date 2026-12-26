module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WellFoundedSet
public import TruthMines.Results.MinimumComparisonSorting.Statement

/-!
# Comparison-Based Sorting Decision Trees and Ford–Johnson Count

This module defines the comparison decision-tree model (`CompTree`) for sorting `n` distinct
elements, the worst-case optimal comparison count `minSortingComparisons n` ($S(n)$, OEIS A036604),
and the Ford–Johnson merge-insertion formula `fordJohnsonComparisons n`
($F(n) = \sum_{k=1}^n \lceil \log_2(3k/4) \rceil$, OEIS A001768).
-/

@[expose] public section

namespace TruthMines.MinimumComparisonSorting

/-- List of all leaf output lists in left-to-right order. -/
def CompTree.leafOutputs {n : ℕ} : CompTree n → List (List (Fin n))
  | .leaf perm => [perm]
  | .branch _ _ ltTree gtTree => ltTree.leafOutputs ++ gtTree.leafOutputs

lemma CompTree.eval_mem_leafOutputs {n : ℕ} (t : CompTree n) (v : Fin n → ℤ) :
    t.eval v ∈ t.leafOutputs := by
  induction t with
  | leaf _ => simp [CompTree.eval, CompTree.leafOutputs]
  | branch leftIdx rightIdx ltTree gtTree ihL ihR =>
      simp only [CompTree.eval, CompTree.leafOutputs, List.mem_append]
      split_ifs
      · exact Or.inl ihL
      · exact Or.inr ihR

lemma SortableIn.mono {n c d : ℕ} (h : SortableIn n c) (hcd : c ≤ d) : SortableIn n d := by
  rcases h with ⟨t, hs, hd⟩
  exact ⟨t, hs, le_trans hd hcd⟩

lemma minSortingComparisons_le_of_sortableIn {n c : ℕ} (h : SortableIn n c) :
    minSortingComparisons n ≤ c :=
  Nat.sInf_le h

lemma sortableIn_minSortingComparisons {n : ℕ} (hne : ∃ c, SortableIn n c) :
    SortableIn n (minSortingComparisons n) :=
  Nat.sInf_mem hne

lemma fordJohnsonComparisons_zero : fordJohnsonComparisons 0 = 0 := by
  rfl

lemma fordJohnsonComparisons_one : fordJohnsonComparisons 1 = 0 := by
  decide

lemma fordJohnsonComparisons_succ (n : ℕ) :
    fordJohnsonComparisons (n + 1) = fordJohnsonComparisons n + fordJohnsonStep (n + 1) := by
  simp only [fordJohnsonComparisons]
  have hEq : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hEq, Finset.sum_insert]
  · omega
  · simp

lemma fordJohnsonStep_characterization {k t : ℕ} (_hk : 1 ≤ k) :
    fordJohnsonStep k ≤ t ↔ 3 * k ≤ 4 * 2 ^ t := by
  rw [fordJohnsonStep, Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  have hPos : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

end TruthMines.MinimumComparisonSorting

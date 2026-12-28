/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Reduction
public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Finish

/-!
# Infinitely many optimal Gilbert–Levenshtein lengths

This answers the possibility raised by Blackburn in the introduction
of "A tight upper bound on non-overlapping codes" (arXiv:2611.21913).
For k at least 10^9, take n = 2^(k+1) − 1000 k − 1. The classical
binary code of words consisting of k zeros, a one, an interior
avoiding k successive zeros, and a final one has maximum size
among all binary non-overlapping codes of length n.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n : ℕ}

/-- An explicit infinite family of lengths with exact optimality. -/
theorem gilbert_optimal (hk : 10^9 ≤ k) (hn : n = 2^(k+1)-1000*k-1) :
    IsNonOverlappingCode 2 n (gilbert k n) ∧
    (gilbert k n).card = maxNonOverlappingCard 2 n := by
  have l : Length k n := hn.symm ▸ Length.family hk
  have h := gilbert_nonoverlap (by omega : 1 ≤ k) (by have := l.room; omega : k+2 ≤ n)
  refine ⟨h,le_antisymm (card_le_maxNonOverlappingCard h) ?_⟩
  exact (l.reduce (fun p => p.bound)).trans (classical_count (by omega) n)

/-- At infinitely many lengths the maximum is attained by a
Gilbert–Levenshtein code. The run length is allowed to vary. -/
theorem infinitely_many_optimal :
    Set.Infinite {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k+2 ≤ n ∧
      IsNonOverlappingCode 2 n (gilbert k n) ∧
      (gilbert k n).card = maxNonOverlappingCard 2 n} := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  let k := m + 10^9
  have hk : 10^9 ≤ k := by unfold k; omega
  have hm : m ≤ k := by unfold k; omega
  have hn := (Length.family hk).room
  exact ⟨2^(k+1)-1000*k-1,⟨k,by omega,by omega,gilbert_optimal hk rfl⟩,by omega⟩

end

end TruthMines.NonOverlappingCodes.ClassicalLengths

module

public import TruthMines.Results.PairedTrees.Statement
import TruthMines.Results.PairedTrees.FiniteTests
import TruthMines.Results.PairedTrees.Exceptional

/-!
# Proofs for Exponential Obstruction to Paired-Tree Component Cancellation
-/

noncomputable section

open scoped Classical
open Finset Matrix

namespace TruthMines.Results.PairedTrees

public theorem rare_cancellation : Claim.rare_cancellation := by
  intro T A B P S _ _ _ a b _ _ ha hb
  obtain ⟨W, hw, htest⟩ := finite_tests a b ha hb
  choose n hn using fun i => Population.can_detect (hw i)
  obtain ⟨N, hN⟩ := Finite.exists_le n
  let K := N + 1
  refine ⟨K, Nat.succ_pos _, ?_⟩
  intro X Y _ _ _ _ d ρ m hp h1 hd
  refine d.union_bound W htest fun i =>
    d.misses_bound (n := K) (m := m) (L := m * K) _
      (pow_le_one₀ hp.le h1) ?_ le_rfl
  intro l hl
  have hi : n i ≤ K := (hN i).trans (Nat.le_succ N)
  have ht := hn i d hd hp l (by omega)
  simpa only [Nat.sub_add_cancel hi] using ht.pad (K - n i)

end TruthMines.Results.PairedTrees

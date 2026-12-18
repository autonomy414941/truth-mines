/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
-- Sanity example (known result): re-checks the Ezra–Garbuz 20/21 instance.
-- Run with `lake env lean` on this file after building `TruthMines.MMSImpossibility.Checker`.
import TruthMines.MMSImpossibility.Checker
open TruthMines.MMSImpossibility TruthMines.ThreeAgentMMS

/-- Ezra–Garbuz instance, goods sorted by decreasing value (helps pruning). -/
def egCols : List (List Nat) :=
  [[18,18,19,19],[17,17,14,14],[10,10,10,10],[10,10,9,9],[7,7,7,7],[7,7,7,7],
   [7,7,6,6],[3,3,5,5],[3,3,5,5],[1,1,1,1],[1,1,1,1]]

def egPart (i : Fin 4) (j : Fin 11) : Fin 4 :=
  ⟨(if (i : Nat) < 2 then [3,0,1,1,2,2,2,0,3,0,1].getD j 0
    else [0,1,2,3,1,3,2,2,3,0,0].getD j 0) % 4, Nat.mod_lt _ (by decide)⟩

theorem egBnb_ok : bnb 21 egCols (List.replicate 4 0) [84,84,84,84] = true := by
  decide +kernel

theorem egPart_ok : ∀ i k : Fin 4,
    21 ≤ ∑ j ∈ Finset.univ.filter (fun j => egPart i j = k), colW egCols 11 i j := by
  decide +kernel

theorem eg_test (α : ℝ) (hα : (20 : ℝ) / 21 < α) :
    ¬ ∃ A : Fin 4 → Finset (Fin 11), IsAlphaMMSGoods α (fun i j => (colW egCols 11 i j : ℝ)) A := by
  refine not_alphaMMS_of_bnb (by norm_num) egCols rfl 21 21 (by norm_num) [84,84,84,84]
    egBnb_ok rfl (by decide +kernel) (by decide +kernel) egPart egPart_ok α ?_
  norm_num; linarith

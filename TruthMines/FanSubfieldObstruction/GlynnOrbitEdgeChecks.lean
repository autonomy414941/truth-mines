import TruthMines.FanSubfieldObstruction.GlynnOrbitImageEvaluation

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def chunkSlot (c : Fin 12) (j : Fin 13) (r : Fin 128) : Fin 19272 :=
  slot (Fin.ofNat 151 (13 * c.val + j.val)) r

private theorem edge_chunk_0 : ∀ j r, EdgeCheck (chunkSlot 0 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_1 : ∀ j r, EdgeCheck (chunkSlot 1 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_2 : ∀ j r, EdgeCheck (chunkSlot 2 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_3 : ∀ j r, EdgeCheck (chunkSlot 3 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_4 : ∀ j r, EdgeCheck (chunkSlot 4 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_5 : ∀ j r, EdgeCheck (chunkSlot 5 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_6 : ∀ j r, EdgeCheck (chunkSlot 6 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_7 : ∀ j r, EdgeCheck (chunkSlot 7 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_8 : ∀ j r, EdgeCheck (chunkSlot 8 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_9 : ∀ j r, EdgeCheck (chunkSlot 9 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_10 : ∀ j r, EdgeCheck (chunkSlot 10 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk_11 : ∀ j r, EdgeCheck (chunkSlot 11 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem edge_chunk (c : Fin 12) (j : Fin 13) (r : Fin 128) :
    EdgeCheck (chunkSlot c j r) := by
  fin_cases c
  · exact edge_chunk_0 j r
  · exact edge_chunk_1 j r
  · exact edge_chunk_2 j r
  · exact edge_chunk_3 j r
  · exact edge_chunk_4 j r
  · exact edge_chunk_5 j r
  · exact edge_chunk_6 j r
  · exact edge_chunk_7 j r
  · exact edge_chunk_8 j r
  · exact edge_chunk_9 j r
  · exact edge_chunk_10 j r
  · exact edge_chunk_11 j r

theorem edge_checks : ∀ i, EdgeCheck i := by
  apply each_slot
  intro q r
  let c : Fin 12 := ⟨q.val / 13, by omega⟩
  let j : Fin 13 := ⟨q.val % 13, by omega⟩
  have hq : chunkSlot c j r = slot q r := by
    simp only [chunkSlot]
    congr 1
    apply Fin.ext
    change (13 * (q.val / 13) + q.val % 13) % 151 = q.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt q.isLt]
  rw [← hq]
  exact edge_chunk c j r

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable

import TruthMines.FanSubfieldObstruction.NrcOrbitImages

/-!
# Verification of all 21,585 `PGL(2, 9)` orbit forest edges
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcOrbitTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def nrcChunkSlot (c j : Fin 13) (r : Fin 128) : Fin 21585 :=
  nrcSlot ⟨13 * c.val + j.val, by omega⟩ r

private theorem nrc_edge_chunk_0 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 0 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_1 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 1 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_2 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 2 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_3 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 3 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_4 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 4 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_5 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 5 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_6 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 6 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_7 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 7 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_8 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 8 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_9 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 9 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_10 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 10 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_11 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 11 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk_12 : ∀ j r, nrcEdgeCheck (nrcChunkSlot 12 j r) := by
  intro j; fin_cases j <;> decide +kernel

private theorem nrc_edge_chunk (c j : Fin 13) (r : Fin 128) :
    nrcEdgeCheck (nrcChunkSlot c j r) := by
  fin_cases c
  · exact nrc_edge_chunk_0 j r
  · exact nrc_edge_chunk_1 j r
  · exact nrc_edge_chunk_2 j r
  · exact nrc_edge_chunk_3 j r
  · exact nrc_edge_chunk_4 j r
  · exact nrc_edge_chunk_5 j r
  · exact nrc_edge_chunk_6 j r
  · exact nrc_edge_chunk_7 j r
  · exact nrc_edge_chunk_8 j r
  · exact nrc_edge_chunk_9 j r
  · exact nrc_edge_chunk_10 j r
  · exact nrc_edge_chunk_11 j r
  · exact nrc_edge_chunk_12 j r

theorem nrc_edge_checks : ∀ i : Fin 21585, nrcEdgeCheck i := by
  apply nrc_each_slot
  intro q r
  let c : Fin 13 := ⟨q.val / 13, by omega⟩
  let j : Fin 13 := ⟨q.val % 13, by omega⟩
  have hq : nrcChunkSlot c j r = nrcSlot q r := by
    simp only [nrcChunkSlot]
    congr 1
    apply Fin.ext
    dsimp [c, j]
    exact Nat.div_add_mod q.val 13
  rw [← hq]
  exact nrc_edge_chunk c j r

end TruthMines.FanSubfieldObstruction.NrcOrbitTable

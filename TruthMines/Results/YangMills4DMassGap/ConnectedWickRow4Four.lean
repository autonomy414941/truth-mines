/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows

/-! # Four-vertex Wick row with first partner four. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Results.YangMills4DMassGap

def rawRow4four : Finset (Finset (Finset (Fin 8))) :=
  {{{0,4},{1,2},{3,5},{6,7}},{{0,4},{1,2},{3,6},{5,7}},{{0,4},{1,2},{3,7},{5,6}},{{0,4},{1,3},{2,5},{6,7}},{{0,4},{1,3},{2,6},{5,7}},{{0,4},{1,3},{2,7},{5,6}},{{0,4},{1,5},{2,3},{6,7}},{{0,4},{1,5},{2,6},{3,7}},{{0,4},{1,5},{2,7},{3,6}},{{0,4},{1,6},{2,3},{5,7}},{{0,4},{1,6},{2,5},{3,7}},{{0,4},{1,6},{2,7},{3,5}},{{0,4},{1,7},{2,3},{5,6}},{{0,4},{1,7},{2,5},{3,6}},{{0,4},{1,7},{2,6},{3,5}}}

def connRow4four : Finset (Finset (Finset (Fin 8))) :=
  {{{0,4},{1,2},{3,6},{5,7}},{{0,4},{1,2},{3,7},{5,6}},{{0,4},{1,3},{2,6},{5,7}},{{0,4},{1,3},{2,7},{5,6}},{{0,4},{1,6},{2,5},{3,7}},{{0,4},{1,6},{2,7},{3,5}},{{0,4},{1,7},{2,5},{3,6}},{{0,4},{1,7},{2,6},{3,5}}}

theorem rawRow4four_exact : rawPairRow (0:Fin 8) 4=rawRow4four := by
  decide +kernel

theorem connRow4four_exact :
    connectedPairRow (wickLegVertex (n:=4)) 0 4=connRow4four := by
  rw [connectedPairRow,rawRow4four_exact]
  decide +kernel

theorem connRow4four_shapes (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRow4four) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨ boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  simp only [connRow4four,mem_insert,mem_singleton] at hQ
  rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem connRow4four_counts :
    (connRow4four.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=0 ∧
    (connRow4four.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=4 ∧
    (connRow4four.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=4 := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap

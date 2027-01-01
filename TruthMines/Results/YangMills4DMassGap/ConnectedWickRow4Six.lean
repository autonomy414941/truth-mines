/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows

/-! # Four-vertex Wick row with first partner six. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Results.YangMills4DMassGap

def rawRow4six : Finset (Finset (Finset (Fin 8))) :=
  {{{0,6},{1,2},{3,4},{5,7}},{{0,6},{1,2},{3,5},{4,7}},{{0,6},{1,2},{3,7},{4,5}},{{0,6},{1,3},{2,4},{5,7}},{{0,6},{1,3},{2,5},{4,7}},{{0,6},{1,3},{2,7},{4,5}},{{0,6},{1,4},{2,3},{5,7}},{{0,6},{1,4},{2,5},{3,7}},{{0,6},{1,4},{2,7},{3,5}},{{0,6},{1,5},{2,3},{4,7}},{{0,6},{1,5},{2,4},{3,7}},{{0,6},{1,5},{2,7},{3,4}},{{0,6},{1,7},{2,3},{4,5}},{{0,6},{1,7},{2,4},{3,5}},{{0,6},{1,7},{2,5},{3,4}}}

def connRow4six : Finset (Finset (Finset (Fin 8))) :=
  {{{0,6},{1,2},{3,4},{5,7}},{{0,6},{1,2},{3,5},{4,7}},{{0,6},{1,3},{2,4},{5,7}},{{0,6},{1,3},{2,5},{4,7}},{{0,6},{1,4},{2,5},{3,7}},{{0,6},{1,4},{2,7},{3,5}},{{0,6},{1,5},{2,4},{3,7}},{{0,6},{1,5},{2,7},{3,4}}}

theorem rawRow4six_exact : rawPairRow (0:Fin 8) 6=rawRow4six := by
  decide +kernel

theorem connRow4six_exact :
    connectedPairRow (wickLegVertex (n:=4)) 0 6=connRow4six := by
  rw [connectedPairRow,rawRow4six_exact]
  decide +kernel

theorem connRow4six_shapes (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRow4six) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨ boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  simp only [connRow4six,mem_insert,mem_singleton] at hQ
  rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem connRow4six_counts :
    (connRow4six.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=4 ∧
    (connRow4six.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=0 ∧
    (connRow4six.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=4 := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap

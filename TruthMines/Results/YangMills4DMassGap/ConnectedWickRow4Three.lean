/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows

/-! # Four-vertex Wick row with first partner three. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Results.YangMills4DMassGap

def rawRow4three : Finset (Finset (Finset (Fin 8))) :=
  {{{0,3},{1,2},{4,5},{6,7}},{{0,3},{1,2},{4,6},{5,7}},{{0,3},{1,2},{4,7},{5,6}},{{0,3},{1,4},{2,5},{6,7}},{{0,3},{1,4},{2,6},{5,7}},{{0,3},{1,4},{2,7},{5,6}},{{0,3},{1,5},{2,4},{6,7}},{{0,3},{1,5},{2,6},{4,7}},{{0,3},{1,5},{2,7},{4,6}},{{0,3},{1,6},{2,4},{5,7}},{{0,3},{1,6},{2,5},{4,7}},{{0,3},{1,6},{2,7},{4,5}},{{0,3},{1,7},{2,4},{5,6}},{{0,3},{1,7},{2,5},{4,6}},{{0,3},{1,7},{2,6},{4,5}}}

def connRow4three : Finset (Finset (Finset (Fin 8))) :=
  {{{0,3},{1,4},{2,6},{5,7}},{{0,3},{1,4},{2,7},{5,6}},{{0,3},{1,5},{2,6},{4,7}},{{0,3},{1,5},{2,7},{4,6}},{{0,3},{1,6},{2,4},{5,7}},{{0,3},{1,6},{2,5},{4,7}},{{0,3},{1,7},{2,4},{5,6}},{{0,3},{1,7},{2,5},{4,6}}}

theorem rawRow4three_exact : rawPairRow (0:Fin 8) 3=rawRow4three := by
  decide +kernel

theorem connRow4three_exact :
    connectedPairRow (wickLegVertex (n:=4)) 0 3=connRow4three := by
  rw [connectedPairRow,rawRow4three_exact]
  decide +kernel

theorem connRow4three_shapes (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRow4three) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨ boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  simp only [connRow4three,mem_insert,mem_singleton] at hQ
  rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem connRow4three_counts :
    (connRow4three.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=4 ∧
    (connRow4three.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=4 ∧
    (connRow4three.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=0 := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap

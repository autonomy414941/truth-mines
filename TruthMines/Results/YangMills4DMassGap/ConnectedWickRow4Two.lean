/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows

/-! # Four-vertex Wick row with first partner two. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Results.YangMills4DMassGap

def rawRow4two : Finset (Finset (Finset (Fin 8))) :=
  {{{0,2},{1,3},{4,5},{6,7}},{{0,2},{1,3},{4,6},{5,7}},{{0,2},{1,3},{4,7},{5,6}},{{0,2},{1,4},{3,5},{6,7}},{{0,2},{1,4},{3,6},{5,7}},{{0,2},{1,4},{3,7},{5,6}},{{0,2},{1,5},{3,4},{6,7}},{{0,2},{1,5},{3,6},{4,7}},{{0,2},{1,5},{3,7},{4,6}},{{0,2},{1,6},{3,4},{5,7}},{{0,2},{1,6},{3,5},{4,7}},{{0,2},{1,6},{3,7},{4,5}},{{0,2},{1,7},{3,4},{5,6}},{{0,2},{1,7},{3,5},{4,6}},{{0,2},{1,7},{3,6},{4,5}}}

def connRow4two : Finset (Finset (Finset (Fin 8))) :=
  {{{0,2},{1,4},{3,6},{5,7}},{{0,2},{1,4},{3,7},{5,6}},{{0,2},{1,5},{3,6},{4,7}},{{0,2},{1,5},{3,7},{4,6}},{{0,2},{1,6},{3,4},{5,7}},{{0,2},{1,6},{3,5},{4,7}},{{0,2},{1,7},{3,4},{5,6}},{{0,2},{1,7},{3,5},{4,6}}}

theorem rawRow4two_exact : rawPairRow (0:Fin 8) 2=rawRow4two := by
  decide +kernel

theorem connRow4two_exact :
    connectedPairRow (wickLegVertex (n:=4)) 0 2=connRow4two := by
  rw [connectedPairRow,rawRow4two_exact]
  decide +kernel

theorem connRow4two_shapes (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRow4two) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨ boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  simp only [connRow4two,mem_insert,mem_singleton] at hQ
  rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem connRow4two_counts :
    (connRow4two.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=4 ∧
    (connRow4two.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=4 ∧
    (connRow4two.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=0 := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap
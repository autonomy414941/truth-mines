/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows

/-! # Four-vertex Wick row with first partner seven. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Results.YangMills4DMassGap

def rawRow4seven : Finset (Finset (Finset (Fin 8))) :=
  {{{0,7},{1,2},{3,4},{5,6}},{{0,7},{1,2},{3,5},{4,6}},{{0,7},{1,2},{3,6},{4,5}},{{0,7},{1,3},{2,4},{5,6}},{{0,7},{1,3},{2,5},{4,6}},{{0,7},{1,3},{2,6},{4,5}},{{0,7},{1,4},{2,3},{5,6}},{{0,7},{1,4},{2,5},{3,6}},{{0,7},{1,4},{2,6},{3,5}},{{0,7},{1,5},{2,3},{4,6}},{{0,7},{1,5},{2,4},{3,6}},{{0,7},{1,5},{2,6},{3,4}},{{0,7},{1,6},{2,3},{4,5}},{{0,7},{1,6},{2,4},{3,5}},{{0,7},{1,6},{2,5},{3,4}}}

def connRow4seven : Finset (Finset (Finset (Fin 8))) :=
  {{{0,7},{1,2},{3,4},{5,6}},{{0,7},{1,2},{3,5},{4,6}},{{0,7},{1,3},{2,4},{5,6}},{{0,7},{1,3},{2,5},{4,6}},{{0,7},{1,4},{2,5},{3,6}},{{0,7},{1,4},{2,6},{3,5}},{{0,7},{1,5},{2,4},{3,6}},{{0,7},{1,5},{2,6},{3,4}}}

theorem rawRow4seven_exact : rawPairRow (0:Fin 8) 7=rawRow4seven := by
  decide +kernel

theorem connRow4seven_exact :
    connectedPairRow (wickLegVertex (n:=4)) 0 7=connRow4seven := by
  rw [connectedPairRow,rawRow4seven_exact]
  decide +kernel

theorem connRow4seven_shapes (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRow4seven) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨ boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  simp only [connRow4seven,mem_insert,mem_singleton] at hQ
  rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem connRow4seven_counts :
    (connRow4seven.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=4 ∧
    (connRow4seven.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=0 ∧
    (connRow4seven.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=4 := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap

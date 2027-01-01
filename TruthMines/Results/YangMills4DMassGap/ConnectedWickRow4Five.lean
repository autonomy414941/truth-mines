/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows

/-! # Four-vertex Wick row with first partner five. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Results.YangMills4DMassGap

def rawRow4five : Finset (Finset (Finset (Fin 8))) :=
  {{{0,5},{1,2},{3,4},{6,7}},{{0,5},{1,2},{3,6},{4,7}},{{0,5},{1,2},{3,7},{4,6}},{{0,5},{1,3},{2,4},{6,7}},{{0,5},{1,3},{2,6},{4,7}},{{0,5},{1,3},{2,7},{4,6}},{{0,5},{1,4},{2,3},{6,7}},{{0,5},{1,4},{2,6},{3,7}},{{0,5},{1,4},{2,7},{3,6}},{{0,5},{1,6},{2,3},{4,7}},{{0,5},{1,6},{2,4},{3,7}},{{0,5},{1,6},{2,7},{3,4}},{{0,5},{1,7},{2,3},{4,6}},{{0,5},{1,7},{2,4},{3,6}},{{0,5},{1,7},{2,6},{3,4}}}

def connRow4five : Finset (Finset (Finset (Fin 8))) :=
  {{{0,5},{1,2},{3,6},{4,7}},{{0,5},{1,2},{3,7},{4,6}},{{0,5},{1,3},{2,6},{4,7}},{{0,5},{1,3},{2,7},{4,6}},{{0,5},{1,6},{2,4},{3,7}},{{0,5},{1,6},{2,7},{3,4}},{{0,5},{1,7},{2,4},{3,6}},{{0,5},{1,7},{2,6},{3,4}}}

theorem rawRow4five_exact : rawPairRow (0:Fin 8) 5=rawRow4five := by
  decide +kernel

theorem connRow4five_exact :
    connectedPairRow (wickLegVertex (n:=4)) 0 5=connRow4five := by
  rw [connectedPairRow,rawRow4five_exact]
  decide +kernel

theorem connRow4five_shapes (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRow4five) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨ boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  simp only [connRow4five,mem_insert,mem_singleton] at hQ
  rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem connRow4five_counts :
    (connRow4five.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=0 ∧
    (connRow4five.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=4 ∧
    (connRow4five.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=4 := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap

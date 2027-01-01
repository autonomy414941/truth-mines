/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows

/-! # Four-vertex Wick row with first partner one. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Results.YangMills4DMassGap

def rawRow4one : Finset (Finset (Finset (Fin 8))) :=
  {{{0,1},{2,3},{4,5},{6,7}},{{0,1},{2,3},{4,6},{5,7}},{{0,1},{2,3},{4,7},{5,6}},{{0,1},{2,4},{3,5},{6,7}},{{0,1},{2,4},{3,6},{5,7}},{{0,1},{2,4},{3,7},{5,6}},{{0,1},{2,5},{3,4},{6,7}},{{0,1},{2,5},{3,6},{4,7}},{{0,1},{2,5},{3,7},{4,6}},{{0,1},{2,6},{3,4},{5,7}},{{0,1},{2,6},{3,5},{4,7}},{{0,1},{2,6},{3,7},{4,5}},{{0,1},{2,7},{3,4},{5,6}},{{0,1},{2,7},{3,5},{4,6}},{{0,1},{2,7},{3,6},{4,5}}}

def connRow4one : Finset (Finset (Finset (Fin 8))) :=
  ∅

theorem rawRow4one_exact : rawPairRow (0:Fin 8) 1=rawRow4one := by
  decide +kernel

theorem connRow4one_exact :
    connectedPairRow (wickLegVertex (n:=4)) 0 1=connRow4one := by
  rw [connectedPairRow,rawRow4one_exact]
  decide +kernel

theorem connRow4one_shapes (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRow4one) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨ boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  simp [connRow4one] at hQ

theorem connRow4one_counts :
    (connRow4one.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=0 ∧
    (connRow4one.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=0 ∧
    (connRow4one.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=0 := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap

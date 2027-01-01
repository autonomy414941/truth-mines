/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows

/-! # Four-vertex Wick row with first partner zero. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TruthMines.Results.YangMills4DMassGap

def rawRow4zero : Finset (Finset (Finset (Fin 8))) :=
  ∅

def connRow4zero : Finset (Finset (Finset (Fin 8))) :=
  ∅

theorem rawRow4zero_exact : rawPairRow (0:Fin 8) 0=rawRow4zero := by
  decide +kernel

theorem connRow4zero_exact :
    connectedPairRow (wickLegVertex (n:=4)) 0 0=connRow4zero := by
  rw [connectedPairRow,rawRow4zero_exact]
  decide +kernel

theorem connRow4zero_shapes (Q : Finset (Finset (Fin 8))) (hQ : Q∈connRow4zero) :
    Q.card=4 ∧ (boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a ∨
      boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b ∨ boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c) := by
  simp [connRow4zero] at hQ

theorem connRow4zero_counts :
    (connRow4zero.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4a)).card=0 ∧
    (connRow4zero.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4b)).card=0 ∧
    (connRow4zero.filter (fun Q=>boundaryEdgeImage (wickLegVertex (n:=4)) Q=wickCycle4c)).card=0 := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap

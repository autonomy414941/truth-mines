/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRows
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Three-vertex exact matching rows, three raw matchings per nonempty row. -/

@[expose] public section
set_option autoImplicit false
open Finset
namespace TruthMines.Results.YangMills4DMassGap

def rawRows3 : Fin 6→Finset (Finset (Finset (Fin 6))) :=
  ![∅,
    {{{0,1},{2,3},{4,5}},{{0,1},{2,4},{3,5}},{{0,1},{2,5},{3,4}}},
    {{{0,2},{1,3},{4,5}},{{0,2},{1,4},{3,5}},{{0,2},{1,5},{3,4}}},
    {{{0,3},{1,2},{4,5}},{{0,3},{1,4},{2,5}},{{0,3},{1,5},{2,4}}},
    {{{0,4},{1,2},{3,5}},{{0,4},{1,3},{2,5}},{{0,4},{1,5},{2,3}}},
    {{{0,5},{1,2},{3,4}},{{0,5},{1,3},{2,4}},{{0,5},{1,4},{2,3}}}]

def connRows3 : Fin 6→Finset (Finset (Finset (Fin 6))) :=
  ![∅,
    ∅,
    {{{0,2},{1,4},{3,5}},{{0,2},{1,5},{3,4}}},
    {{{0,3},{1,4},{2,5}},{{0,3},{1,5},{2,4}}},
    {{{0,4},{1,2},{3,5}},{{0,4},{1,3},{2,5}}},
    {{{0,5},{1,2},{3,4}},{{0,5},{1,3},{2,4}}}]

theorem rawRows3_exact (b : Fin 6) : rawPairRow (0:Fin 6) b=rawRows3 b := by
  fin_cases b <;> decide +kernel

theorem connRows3_exact (b : Fin 6) :
    connectedPairRow (wickLegVertex (n:=3)) 0 b=connRows3 b := by
  rw [connectedPairRow,rawRows3_exact]
  fin_cases b <;> decide +kernel

theorem connRows3_shapes (b : Fin 6) (Q : Finset (Finset (Fin 6))) (hQ : Q∈connRows3 b) :
    Q.card=3 ∧ boundaryEdgeImage (wickLegVertex (n:=3)) Q=wickCycle3 := by
  fin_cases b <;> simp [connRows3] at hQ
  all_goals rcases hQ with rfl|rfl <;> decide +kernel

theorem connRows3_counts (b : Fin 6) :
    (connRows3 b).card=(![0,0,2,2,2,2]:Fin 6→ℕ) b := by
  fin_cases b <;> decide +kernel

end TruthMines.Results.YangMills4DMassGap

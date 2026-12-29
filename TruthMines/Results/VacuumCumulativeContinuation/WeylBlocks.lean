module

public import TruthMines.Results.VacuumCumulativeContinuation.Bivectors
import Mathlib.Tactic.Linarith

/-! # Vacuum and cyclic equations on the six by six table -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumCumulativeContinuation

namespace Polar

def trace (W : Entries) (i j : Fin 4) :=
  -W 0 i 0 j + W 1 i 1 j + W 2 i 2 j + W 3 i 3 j

private theorem table {U : Blocks} (hs : ∀ i j, U i j = U j i)
    (ht : ∀ i j, trace (expand U) i j = 0)
    (hb : expand U 0 1 2 3 + expand U 1 2 0 3 + expand U 2 0 1 3 = 0) :
    ∃ A B, U = pair A B := by
  let A : STF := ⟨U 0 0,U 0 1,U 0 2,U 1 1,U 1 2⟩
  let B : STF := ⟨U 0 3,U 0 4,U 0 5,U 1 4,U 1 5⟩
  have t0 := ht 0 0
  have t1 := ht 1 1
  have t2 := ht 2 2
  have t3 := ht 3 3
  have s1 := ht 0 1
  have s2 := ht 0 2
  have s3 := ht 0 3
  have v1 := ht 1 2
  have v2 := ht 1 3
  have v3 := ht 2 3
  norm_num [trace,expand,skew] at t0 t1 t2 t3 s1 s2 s3 v1 v2 v3 hb
  have t : U 2 2 = -A.xx-A.yy := by dsimp [A];linarith only [t0]
  have b : U 2 5 = -B.xx-B.yy := by dsimp [B];linarith only [hb,hs 5 2]
  have d1 : U 3 3 = -A.xx := by dsimp [A];linarith only [t0,t1,t2,t3]
  have d2 : U 4 4 = -A.yy := by dsimp [A];linarith only [t0,t1,t2,t3]
  have d3 : U 5 5 = A.xx+A.yy := by dsimp [A];linarith only [t0,t1,t2,t3]
  refine ⟨A,B,?_⟩
  funext i j
  simp only [A,B] at t b d1 d2 d3
  fin_cases i <;> fin_cases j <;> (try first | rfl | exact hs _ _)
  all_goals
    norm_num [pair,A,B]
    linarith only [t,b,d1,d2,d3,s1,s2,s3,v1,v2,v3,hs 5 2,hs 4 2,hs 3 2,
      hs 3 1,hs 3 4,hs 3 5,hs 4 5]

theorem decompose {W : Entries} (h : ∀ i j k l, W i j k l = -W j i k l)
    (h' : ∀ i j k l, W i j k l = W k l i j) (ht : ∀ i j, trace W i j = 0)
    (hb : W 0 1 2 3 + W 1 2 0 3 + W 2 0 1 3 = 0) :
    ∃ A B, W = expand (pair A B) := by
  have he := rebuild h h'
  obtain ⟨A,B,eq⟩ := table (take_symmetric h') (he.symm ▸ ht) (by rwa [he])
  exact ⟨A,B,he.symm.trans (congrArg expand eq)⟩

end Polar

end TruthMines.Results.VacuumCumulativeContinuation

module

public import TruthMines.HodgeChernLifting.Tangent
import Mathlib.Tactic.Ring

/-!
# Degree-four trace on the square of a compact complex torus

The sign and factor below follow from the unnormalized matrix trace
and from the six shuffles in the actual exterior product. Coordinates
are ordered as first i, second i, first j, second j.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open TorusHodge TorusHodge.Spectral TorusHodgeRiemann

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (L : Submodule ℤ (Space ι × Space ι)) [DiscreteTopology L] [IsZLattice ℝ L]

def plane (i j : ι) : Fin 4 → Space ι × Space ι :=
  ![left (axis i),right (axis i),left (axis j),right (axis j)]

omit [DecidableEq ι] in
private theorem eval_skew (a b : H L 2) (x y z w : Space ι × Space ι) :
    rep (k := 4) (compose !![0,a;-a,0] !![0,b;-b,0]).trace ![x,y,z,w] =
    -2 * wedgeCovector (rep a) (rep b) ![x,y,z,w] := by
  have e (p q : H L 2) : rep (k := 4) (cup p q) ![x,y,z,w] =
      wedgeCovector (rep p) (rep q) ![x,y,z,w] :=
    congrArg (fun a : Alt 4 _ => a ![x,y,z,w]) (rep_cup p q)
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, compose, e, wedge_two_two]
  ring

omit [DecidableEq ι] in
private theorem coeff_obstruction (u : ι → ℂ) (x y : Space ι × Space ι) :
    rep (obstruction L u 0 1) ![x,y] =
      2 * (cov u x.1 * cov u y.2 - cov u y.1 * cov u x.2) :=
  congrArg (fun m : Mat ℂ => m 0 1) (ev_obstruction L u x y)

/-- The actual trace of two primary obstructions recovers each principal
minor functional required in the propagation criterion. -/
theorem quartic_trace (u v : ι → ℂ) (i j : ι) :
    rep (k := 4) (compose (obstruction L u) (obstruction L v)).trace (plane i j) =
      (-8:ℂ) * (u i * v j - u j * v i)^2 := by
  rw [skew_of_trace (obstruction_fixed L u) (obstruction_trace L u),
    skew_of_trace (obstruction_fixed L v) (obstruction_trace L v), plane,
    eval_skew, wedge_two_two]
  simp only [coeff_obstruction, left, right, cov_axis, map_zero]
  ring

theorem obstructed (u : ι → ℂ) (hu : u ≠ 0) : obstruction L u ≠ 0 := by
  intro h
  apply hu
  funext i
  have e := obstruction_block L u (axis i) (axis i)
  rw [h,cov_axis] at e
  simpa [block] using e

end TruthMines.HodgeChernLifting.Torus

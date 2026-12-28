module

public import TruthMines.Results.VacuumPastContinuation.Optics
public import TruthMines.Results.VacuumCurvatureContinuation.LightMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normal positive metric in a zero shift splitting -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

structure Block (m : Mat) : Prop where
  symm : m.IsSymm
  cross : ∀ i : Fin 3, m 0 i.succ = 0
  pos : (spatial m).PosDef
  time : 0 < -m 0 0

def lengthSq (m : Mat) (x : Space) :=
  dotProduct (fun i => x i) ((spatial m).mulVec (fun i => x i))

variable {m : Mat}

theorem noShift (h : ∀ i : Fin 3, m 0 i.succ = 0) : shift m = 0 := by
  ext i
  unfold shift
  simp [h, Matrix.mulVec, dotProduct]

theorem clockSq (h : ∀ i : Fin 3, m 0 i.succ = 0) : lapseSq m = -m 0 0 := by
  simp [lapseSq, noShift h, dotProduct]

theorem Block.column (h : Block m) (i : Fin 3) : m i.succ 0 = 0 :=
  (h.symm.apply 0 i.succ).trans (h.cross i)

theorem Block.split (h : Block m) (v : V) :
    quad m v = m 0 0 * v 0^2 + lengthSq m (space v) := by
  unfold quad lengthSq
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h.cross,h.column,zero_mul,
    Finset.sum_const_zero,add_zero,zero_add,space_apply',spatial,Matrix.of_apply]
  ring

theorem Block.size (h : Block m) (v : V) :
    sizeSq m v = (-m 0 0) * v 0^2 + lengthSq m (space v) := by
  rw [sizeSq,h.split]
  ring

theorem length_zero (m : Mat) : lengthSq m 0 = 0 := by
  simp [lengthSq,dotProduct]

theorem Block.spatial (h : Block m) (x : Space) (hx : x ≠ 0) :
    0 < lengthSq m x := by
  have hn : (fun i => x i) ≠ 0 := fun e => hx (by ext i; exact congrFun e i)
  simpa [lengthSq] using h.pos.dotProduct_mulVec_pos hn

theorem Block.nonneg (h : Block m) (x : Space) : 0 ≤ lengthSq m x := by
  by_cases hx : x = 0
  · rw [hx,length_zero]
  exact (h.spatial x hx).le

theorem spatial_size (m : Mat) (x : Space) :
    sizeSq m (event 0 x) = lengthSq m x := by
  have e : quad m (event 0 x) = lengthSq m x := Model.horizontal m x
  simp [sizeSq,e]

theorem Block.clock (h : Block m) : sizeSq m (event 1 0) = -m 0 0 := by
  simp [h.size,length_zero]

theorem Block.definite (h : Block m) {v : V} (hv : v ≠ 0) : 0 < sizeSq m v := by
  rw [h.size]
  by_cases hz : v 0 = 0
  · have hn : space v ≠ 0 := by
      intro hh
      exact hv (vec_ext hz fun i => congrArg (fun x : Space => x i) hh)
    simpa [hz] using h.spatial _ hn
  exact add_pos_of_pos_of_nonneg (mul_pos h.time (sq_pos_of_ne_zero hz)) (h.nonneg _)

end Geometry

end TruthMines.Results.VacuumPastContinuation

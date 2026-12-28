module

public import TruthMines.Results.VacuumCurvatureContinuation.Region
import Mathlib.Tactic.Ring

/-! # Mutually inverse frame and coframe -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
namespace Frame

def sgn (i : Idx) : ℝ := if i = 0 then -1 else 1
def legs (E : Tetrad) (p : V) := columns (E p)
def project (g : Tensor) (E : Tetrad) (p : V) := columns fun i a =>
  sgn a * ((g p).mulVec (E p a)) i

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

@[simp] theorem abs_sign (a : Idx) : |sgn a| = 1 := by simp [sgn,apply_ite abs]
@[simp] theorem legs_e (E : Tetrad) (p : V) (a : Idx) : legs E p (e a) = E p a :=
  columns_e _ _

theorem project_apply (g : Tensor) (E : Tetrad) (p : V) (x : Col) (a : Idx) :
    project g E p x a = sgn a * dotProduct x ((g p).mulVec (E p a)) := by
  rw [project,columns_apply,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Data.restore (h : Data g E R Λ) (hp : p ∈ cone R) (x : Col) :
    legs E p (project g E p x) = x := by
  ext i
  rw [legs,columns_apply,Fin.sum_univ_succ]
  have hh := (lorentzOrthonormalFrame_props h.reg.vacuum.lorentzian (h.sub hp)
    (ortho h.frame hp)).2.2.2.2.1 x i
  have he (k : Fin 3) : spatialIdx4 k = k.succ := rfl
  simpa [project_apply,sgn,he] using hh.symm

theorem Data.inverse (h : Data g E R Λ) (hp : p ∈ cone R) (w : Col) :
    project g E p (legs E p w) = w := by
  have hi (a : Idx) : project g E p (legs E p (e a)) = e a := by
    ext i
    rw [legs_e,project_apply,h.frame.ortho p hp,e_at]
    by_cases he : a = i
    · subst a
      simp [sgn]
      split <;> norm_num
    simp [he, Ne.symm he]
  rw [← expand w,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul,map_smul,hi]

theorem Data.legs_smooth (h : Data g E R Λ) (hp : p ∈ cone R) :
    ContDiffAt ℝ ∞ (legs E) p :=
  smooth_columns (h.axes hp)

theorem Data.project_smooth (h : Data g E R Λ) (hp : p ∈ cone R) :
    ContDiffAt ℝ ∞ (project g E) p := by
  refine smooth_columns (B := fun q i a => sgn a * ((g q).mulVec (E q a)) i) ?_
  intro i a
  exact contDiffAt_const.mul (ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (h.smooth hp i j).mul (h.axes hp a j))

end Frame

end TruthMines.Results.VacuumCurvatureContinuation

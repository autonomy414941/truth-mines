module

public import TruthMines.Results.VacuumPastContinuation.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Homogeneity and convexity of the optical indicatrix -/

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

variable (m : Mat)

theorem quad_scale (v : V) (r : ℝ) : quad m (r • v) = r^2 * quad m v := by
  change dotProduct (r • (fun i => v i)) (m.mulVec (r • (fun i => v i))) = r^2 * formAt m v v
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  rfl

theorem size_scale (v : V) (r : ℝ) : sizeSq m (r • v) = r^2 * sizeSq m v := by
  simp only [sizeSq,quad_scale,PiLp.smul_apply,smul_eq_mul]
  ring

theorem length_scale (v : Space) (r : ℝ) :
    lengthSq m (r • v) = r^2 * lengthSq m v := by
  rw [← spatial_size,← spatial_size]
  change sizeSq m (includeSpace (r • v)) = r^2 * sizeSq m (includeSpace v)
  rw [map_smul,size_scale]

theorem combination (v w : Space) (r s : ℝ) :
    lengthSq m (r • v + s • w) =
      (r+s)*(r*lengthSq m v + s*lengthSq m w) - r*s*lengthSq m (v-w) := by
  let a := fun i => v i
  let b := fun i => w i
  let h := spatial m
  change dotProduct (r • a + s • b) (h.mulVec (r • a + s • b)) =
    (r+s)*(r*dotProduct a (h.mulVec a) + s*dotProduct b (h.mulVec b)) -
      r*s*dotProduct (a-b) (h.mulVec (a-b))
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub,add_dotProduct,dotProduct_add,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

def optical (m : Mat) (v : Space) := lengthSq m v / (-m 0 0)

variable {m}

theorem Block.light (h : Block m) (v : Space) : optical m v ≤ 1 ↔ lengthSq m v ≤ -m 0 0 :=
  div_le_one h.time

theorem Block.convex (h : Block m) (v w : Space)
    (hv : optical m v ≤ 1) (hw : optical m w ≤ 1)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s ≤ 1) :
    optical m (r • v + s • w) ≤ r+s := by
  refine (div_le_iff₀ h.time).mpr ?_
  rw [combination]
  refine (sub_le_self _ (mul_nonneg (mul_nonneg hr hs) (h.nonneg _))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hr hs)
  calc
    _ ≤ r*(-m 0 0) + s*(-m 0 0) :=
      add_le_add (mul_le_mul_of_nonneg_left ((h.light v).mp hv) hr)
        (mul_le_mul_of_nonneg_left ((h.light w).mp hw) hs)
    _ ≤ -m 0 0 := by rw [← add_mul]; exact mul_le_of_le_one_left h.time.le he

end Geometry

end TruthMines.Results.VacuumPastContinuation

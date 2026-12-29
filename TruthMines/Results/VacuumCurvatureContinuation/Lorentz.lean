module

public import TruthMines.Results.VacuumCurvatureContinuation.TransportEstimate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Bilinear forms in frame coordinates -/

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

def inner (g : Tensor) (p : V) (x y : Col) := dotProduct x ((g p).mulVec y)

def eta (x y : Col) := ∑ a, sgn a * x a * y a

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem inner_eq (g : Tensor) (p : V) (x y : Col) :
    inner g p x y = ∑ i, x i * ∑ j, g p i j * y j := rfl

theorem Data.symm (h : Data g E R Λ) (hp : p ∈ cone R) (x y : Col) :
    inner g p x y = inner g p y x := by
  simp only [inner_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.symmetry hp j i]
  ring

theorem inner_scale (g : Tensor) (p : V) (c : ℝ) (x y : Col) :
    inner g p (c • x) y = c * inner g p x y := by
  simp only [inner_eq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem inner_right (g : Tensor) (p : V) (c : ℝ) (x y : Col) :
    inner g p x (c • y) = c * inner g p x y := by
  simp only [inner_eq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem inner_legs (g : Tensor) (E : Tetrad) (p : V) (x w : Col) :
    inner g p x (legs E p w) = eta (project g E p x) w := by
  have ht (i : Idx) : ((g p).mulVec (legs E p w)) i =
      ∑ a, w a * ((g p).mulVec (E p a)) i := by
    simp only [Matrix.mulVec,dotProduct,legs,columns_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [inner,dotProduct,eta]
  simp_rw [ht,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [project_apply,← mul_assoc,show sgn a * sgn a = 1 from by unfold sgn; split <;> norm_num,
    one_mul,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Data.isometry (h : Data g E R Λ) (hp : p ∈ cone R) (v w : Col) :
    inner g p (legs E p v) (legs E p w) = eta v w := by
  rw [inner_legs,h.inverse hp]

theorem inner_time (g : Tensor) (E : Tetrad) (p : V) (x : Col) :
    -inner g p x (E p 0) = project g E p x 0 := by
  rw [project_apply]
  simp [inner,sgn]

theorem coordinate_abs (x : Col) (i : Idx) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

theorem eta_bound (v w : Col) : |eta v w| ≤ 4 * (‖v‖ * ‖w‖) := by
  refine sum_abs4 fun i => ?_
  rw [abs_mul,abs_mul,abs_sign,one_mul]
  exact mul_le_mul (coordinate_abs _ _) (coordinate_abs _ _) (abs_nonneg _) (norm_nonneg _)

end Frame

end TruthMines.Results.VacuumCurvatureContinuation

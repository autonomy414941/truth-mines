module

public import TruthMines.Results.VacuumCurvatureContinuation.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rescaled energy and fourth moments -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

def fourth (g : Tensor) (E : Tetrad) (j : ℕ) (t : ℝ) :=
  Time.weight (3/2) t * normFour g E j t

def mixed (g : Tensor) (E : Tetrad) (i k : ℕ) :=
  Energy.spatial (fun p => amplitude g E i p * amplitude g E k p)

variable {g : Tensor} {E : Tetrad} {R Λ t : ℝ}

theorem fourth_nn (g : Tensor) (E : Tetrad) (j : ℕ) (ht : t < 0) : 0 ≤ fourth g E j t :=
  mul_nonneg (Time.weight_pos ht _).le (normFour_nn _ _ _ _)

theorem spatial_scale (f : V → ℝ) (ht : t < 0) :
    Energy.spatial f t = Time.weight (3/2) t * two (profile f t) := by
  have hp := neg_pos.mpr ht
  have hs : Time.weight (3/2) t ^ 2 = (-t)^3 := by
    rw [sq,Time.weight_mul ht]
    norm_num [Time.weight]
  refine (sq_eq_sq₀ (spatial_nn _ _) (mul_nonneg (Time.weight_pos ht _).le (two_nn _))).mp ?_
  rw [spatial_sq,body_eq,setIntegral_closedBall_smul hp,mul_pow,hs,two_sq]
  rfl

theorem scale_sobolev (h : Data g E R Λ) (ht : t ∈ Time.span R)
    {j : ℕ} (hs : small g E Λ j t) :
    fourth g E j t ≤ stepCost Λ j * (normTwo g E j t + (-t)*normTwo g E (j+1) t) := by
  refine (mul_le_mul_of_nonneg_left (gain h ht hs) (Time.weight_pos ht.2 (3/2)).le).trans_eq ?_
  unfold normTwo unitTwo
  rw [spatial_scale _ ht.2,spatial_scale _ ht.2]
  ring

theorem unscale (g : Tensor) (E : Tetrad) (j : ℕ) (ht : t < 0) :
    normFour g E j t = Time.weight (-3/2) t * fourth g E j t := by
  rw [fourth,← mul_assoc,Time.weight_mul ht]
  norm_num [Time.weight]

theorem mixed_comm (g : Tensor) (E : Tetrad) (i k : ℕ) : mixed g E i k = mixed g E k i := by
  unfold mixed
  simp_rw [mul_comm (amplitude g E i _)]

theorem mixed_le (h : Data g E R Λ) (ht : t ∈ Time.span R) (i k : ℕ) :
    mixed g E i k t ≤ normFour g E i t * fourth g E k t := by
  rw [mixed,spatial_scale _ ht.2,fourth,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (two_product (profile_cont (h.amp_cont i) ht)
    (profile_cont (h.amp_cont k) ht)) (Time.weight_pos ht.2 _).le

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation

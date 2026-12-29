module

public import TruthMines.Results.VacuumCurvatureContinuation.Launch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Comparison velocities in the flat frame -/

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
namespace Radial

def straight (z : V) (v : Space) (s : ℝ) := z - s • includeSpace (track v z)

variable {v v' : Space} {s d : ℝ} {z : V}

theorem straight_time (z : V) (v : Space) (s : ℝ) : straight z v s 0 = z 0 := by
  change z 0 - s * event 0 (track v z) 0 = _
  simp

theorem straight_forward (hz : forward z) (hv : ‖v‖ ≤ 1) (hs : s ∈ Icc (0:ℝ) 1) :
    forward (straight z v s) := by
  have he : space (straight z v s) = (1-s) • space z - (s * z 0) • v := by
    rw [← spatialMap_apply,straight,map_sub,map_smul]
    change space z - s • space (event 0 (track v z)) = _
    rw [space_event,track_eq]
    module
  unfold forward
  rw [he,straight_time]
  refine (norm_sub_le _ _).trans ?_
  have ha := sub_nonneg.mpr hs.2
  have hb := mul_nonneg hs.1 hz.time
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left (show ‖space z‖ ≤ z 0 from hz) ha,
    mul_le_mul_of_nonneg_left hv hb]

theorem straight_near (hv : ‖v-v'‖ ≤ d) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖straight z v s - straight z v' s‖ ≤ ‖z‖ * d := by
  rw [straight,straight,sub_sub_sub_cancel_left,← smul_sub,← map_sub,norm_smul,norm_includeSpace,
    Real.norm_eq_abs,abs_of_nonneg hs.1,norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (track_near hv z)

theorem shrink_direction (hd : 0 < d) (hv : ‖v‖ ≤ 1+d) :
    ∃ w : Space, ‖w‖ ≤ 1 ∧ ‖v-w‖ ≤ d := by
  let w := (1+d)⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity),mul_one]
    exact hv
  have he : v - w = d • w := by
    have hh : (1+d) • w = v := smul_inv_smul₀ (by positivity) _
    rw [add_smul,one_smul] at hh
    exact sub_eq_of_eq_add' hh.symm
  refine ⟨w,hw,?_⟩
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  exact mul_le_of_le_one_right hd.le hw

theorem flat_straight (g : Tensor) (E : Tetrad) {t : ℝ} (ht : t < 0) (v : Space) (s : ℝ) :
    flat (straight (tangent g E t) v s) =
      co g E (center t) (orig (direction (tangent g E t) v)) +
      s • shot (direction (tangent g E t) v) := by
  rw [straight,map_sub,map_smul,dir_origin,dir_shot,smul_neg,← sub_eq_add_neg]
  rw [tangent,ite_eq_left ht]
  rfl

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

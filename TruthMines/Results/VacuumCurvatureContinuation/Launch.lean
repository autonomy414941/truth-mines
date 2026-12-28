module

public import TruthMines.Results.VacuumCurvatureContinuation.Remaining
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moving labels for the enlarged backward cones -/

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

def track (v : Space) : V →L[ℝ] Space := spatialMap + (EuclideanSpace.proj 0).smulRight v

def launch (g : Tensor) (E : Tetrad) (b : ℝ) (v : Space) (t : ℝ) :=
  center t + includeSpace (track v (remaining g E b t))

def direction (z : V) (v : Space) := timeUnit - includeSpace (track v z)

theorem track_eq (v : Space) (z : V) : track v z = space z + z 0 • v := rfl

theorem track_le {v : Space} (hv : ‖v‖ ≤ 2) (z : V) : ‖track v z‖ ≤ 3*‖z‖ := by
  rw [track_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith [space_le z,mul_le_mul (time_le z) hv (norm_nonneg _) (norm_nonneg _)]

theorem track_near {v v' : Space} {d : ℝ} (hv : ‖v-v'‖ ≤ d) (z : V) :
    ‖track v z - track v' z‖ ≤ ‖z‖*d := by
  rw [track_eq,track_eq,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (time_le z) hv (norm_nonneg _) (norm_nonneg _)

theorem dir_origin (z : V) (v : Space) : orig (direction z v) = timeUnit := by
  rw [orig_eq,direction]
  have he : (timeUnit - includeSpace (track v z)) 0 = 1 := by
    change timeUnit 0 - event 0 (track v z) 0 = 1
    simp [timeUnit]
  rw [he,one_smul]

theorem dir_shot (z : V) (v : Space) :
    shot (direction z v) = -flat (includeSpace (track v z)) := by
  have he : spatialMap timeUnit = 0 := by
    ext i
    simp [timeUnit]
  rw [shot_eq,direction,← spatialMap_apply,map_sub,he,zero_sub,map_neg,map_neg]
  change -flat (includeSpace (space (event 0 (track v z)))) = _
  rw [space_event]

variable {g : Tensor} {E : Tetrad} {R Λ M t b : ℝ} {v : Space}

theorem launch_eq (g : Tensor) (E : Tetrad) (b : ℝ) (v : Space) (t : ℝ) :
    launch g E b v t = event t (track v (remaining g E b t)) := by
  rw [launch,event_sum]
  rfl

theorem launch_origin (g : Tensor) (E : Tetrad) (b : ℝ) (v : Space) (t : ℝ) :
    orig (launch g E b v t) = center t := by
  rw [orig_event,launch_eq,event_time,center_eq]

theorem launch_rate (c : Control g E R Λ M) (ht : t ∈ Ioo (-R) 0)
    (htb : t ≤ b) (hb : b ≤ 0) (v : Space) : HasDerivAt (launch g E b v)
      (direction (tangent g E t) v) t := by
  have hi := (includeSpace.comp (track v)).hasFDerivAt.comp_hasDerivAt t
    (remaining_rate c ht htb hb)
  have he : HasDerivAt center timeUnit t :=
    (hasDerivAt_id' t).smul_const timeUnit |>.congr_deriv (one_smul _ _)
  rw [map_neg] at hi
  exact he.add hi

theorem launch_le (c : Control g E R Λ M) (ht : -R ≤ t) (htb : t ≤ b)
    (hb : b ≤ 0) (hv : ‖v‖ ≤ 2) :
    ‖shot (launch g E b v t)‖ ≤ 6*M*(-t) := by
  have hm := c.positive
  rw [shot_eq,launch_eq,space_event]
  refine (flat_le _).trans ((norm_includeSpace _).trans_le ((track_le hv _).trans ?_))
  linarith [remaining_norm c ht htb hb,mul_nonpos_of_nonneg_of_nonpos hm.le hb]

theorem dir_le (c : Control g E R Λ M) (ht : t ∈ Time.span R) (hv : ‖v‖ ≤ 2) :
    ‖direction (tangent g E t) v‖ ≤ 1+6*M := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_includeSpace,show ‖timeUnit‖ = 1 from d_len 0]
  linarith [track_le hv (tangent g E t),tangent_bound c ⟨ht.1,ht.2.le⟩]

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

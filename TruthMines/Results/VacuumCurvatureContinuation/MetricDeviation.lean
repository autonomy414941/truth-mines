module

public import TruthMines.Results.VacuumCurvatureContinuation.InducedMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Preserving the strict light-speed margin under change of coordinates -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

namespace Model

variable {m : Mat} {J : V →L[ℝ] V} {r d : ℝ} (h : Model m J r d)

include h

omit h in
theorem bilinear (x y : V) : |mink x y| ≤ 4*(‖x‖*‖y‖) :=
  (eta_bound _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (flat_le x) (flat_le y) (norm_nonneg _) (norm_nonneg _)) (by norm_num))

omit h in
theorem split_form (x y v w : V) :
    mink x y - mink v w = mink (x-v) y + mink v (y-w) := by
  simp only [mink,Frame.eta,map_sub,Pi.sub_apply,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem error (x : V) : ‖J x - diag d x‖ ≤ r/256*‖x‖ := op_le h.near le_rfl

theorem upper (x : V) : ‖J x‖ ≤ 3*‖x‖ := by
  linarith [h.error x,norm_sub_norm_le (J x) (diag d x),
    (diag_norm h.pos h.small h.scale x).2,mul_le_mul_of_nonneg_right h.small.le (norm_nonneg x),
    norm_nonneg x]

theorem lower (x : V) : ‖x‖ ≤ 2*‖J x‖ := by
  have hh := norm_sub_norm_le (diag d x) (J x)
  rw [norm_sub_rev] at hh
  linarith [h.error x,(diag_norm h.pos h.small h.scale x).1,
    mul_le_mul_of_nonneg_right h.small.le (norm_nonneg x),norm_nonneg x]

theorem compare (x y : V) :
    |formAt m x y - mink (diag d x) (diag d y)| ≤ r/8*‖x‖*‖y‖ := by
  have hr := h.pos
  rw [h.pair,split_form]
  have h₁ := (bilinear (J x - diag d x) (J y)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (h.error x) (h.upper y)
      (norm_nonneg _) (by positivity)) (by norm_num))
  have h₂ := (bilinear (diag d x) (J y - diag d y)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (diag_norm h.pos h.small h.scale x).2
      (h.error y) (norm_nonneg _) (by positivity)) (by norm_num))
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith [show 0 ≤ r*‖x‖*‖y‖ by positivity]

theorem quadratic (x : V) :
    |formAt m x x - (d^2*‖space x‖^2 - x 0^2)| ≤ r/8*‖x‖^2 := by
  have h₁ := h.compare x x
  rwa [mink_sq,diag_eq,event_time,space_event,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,mul_assoc,← sq] at h₁

end Model

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

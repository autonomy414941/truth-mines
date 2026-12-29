module

public import TruthMines.Results.VacuumCurvatureContinuation.MetricDeviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial ellipticity and the new lateral cone -/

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

theorem stretch : 1+r/2 ≤ d^2 ∧ d^2 ≤ 2 := by
  have he : |d| = 1+r/4 := h.scale
  have eq : d^2 = (1+r/4)^2 := by rw [← he,sq_abs]
  rw [eq]
  constructor <;> nlinarith [h.pos,h.small]

theorem light (x : V) (hc : formAt m x x ≤ 0) : ‖space x‖ ≤ |x 0| := by
  have he := (abs_le.mp (h.quadratic x)).1
  rw [norm_eq] at he
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  by_contra! ha
  linarith [mul_le_mul_of_nonneg_left ha.le h.pos.le,
    mul_le_mul_of_nonneg_right h.stretch.1 (sq_nonneg ‖space x‖),
    mul_nonneg h.pos.le (sq_nonneg ‖space x‖),mul_nonneg h.pos.le (sq_nonneg (x 0))]

omit h in
theorem horizontal (m : Mat) (x : Space) :
    formAt m (event 0 x) (event 0 x) =
      dotProduct (fun i => x i) ((spatial m).mulVec (fun i => x i)) := by
  unfold formAt
  simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_succ]
  simp [flat,spatial]
  rfl

theorem block (x : Space) :
    1/2*‖x‖^2 ≤ dotProduct (fun i => x i) ((spatial m).mulVec (fun i => x i)) ∧
    dotProduct (fun i => x i) ((spatial m).mulVec (fun i => x i)) ≤ 3*‖x‖^2 := by
  have hh := h.quadratic (event 0 x)
  rw [space_event,event_time,norm_event,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero] at hh
  rw [← horizontal]
  have hl := mul_le_mul_of_nonneg_right h.stretch.1 (sq_nonneg ‖x‖)
  have hu := mul_le_mul_of_nonneg_right h.stretch.2 (sq_nonneg ‖x‖)
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,sq_nonneg ‖x‖,
    mul_nonneg h.pos.le (sq_nonneg ‖x‖),mul_le_mul_of_nonneg_right h.small.le (sq_nonneg ‖x‖)]

omit h in
theorem entry (m : Mat) (i j : Idx) : formAt m (Frame.d i) (Frame.d j) = m i j := by
  simp [formAt,Matrix.mulVec,dotProduct]

theorem symmetric : m.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,← entry m j i,← entry m i j,h.pair,h.pair,mink_inner,mink_inner]
  rw [real_inner_comm,mul_comm]

theorem positive : (spatial m).PosDef := by
  apply posDef_of_lower_bound3 _ (by norm_num : (0:ℝ) < 1/2) (fun x => (h.block x).1)
  ext i j
  exact congrFun (congrFun h.symmetric i.succ) j.succ

end Model

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

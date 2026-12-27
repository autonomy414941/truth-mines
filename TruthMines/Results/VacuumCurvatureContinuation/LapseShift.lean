module

public import TruthMines.Results.VacuumCurvatureContinuation.LightMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform lapse and shift without differentiating the slicing -/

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

theorem vertical : -2 ≤ m 0 0 ∧ m 0 0 ≤ -(1/2) := by
  have he := h.quadratic (event 1 0)
  rw [space_event,norm_zero,event_time,norm_event,norm_zero,
    show event 1 0 = Frame.d 0 by rw [event_sum,map_zero,one_smul,add_zero]; rfl,entry] at he
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,h.small]

theorem lapse_sq : 1/2 ≤ lapseSq m := by
  unfold lapseSq
  linarith [(h.block (shift m)).1,h.vertical.2,sq_nonneg ‖shift m‖]

theorem lapse_pos : 0 < lapse m :=
  Real.sqrt_pos_of_pos (lt_of_lt_of_le (by norm_num) h.lapse_sq)

theorem normal_unit : formAt m (vec (normal m)) (vec (normal m)) = -1 :=
  (admObserverCovec4_eq_and_unit (fun _ => m) 0 h.symmetric h.positive h.lapse_pos).2

theorem normal_time : 0 < vec (normal m) 0 := inv_pos.mpr h.lapse_pos

omit h in
theorem normal_space (m : Mat) :
    space (vec (normal m)) = (-(lapse m)⁻¹) • shift m := by
  ext i
  change normal m i.succ = -(lapse m)⁻¹ * shift m i
  simp [normal]

theorem drift : ‖shift m‖ ≤ 1 := by
  have hh := h.light _ (h.normal_unit.trans_le (by norm_num))
  rw [normal_space,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr h.lapse_pos),
    abs_of_pos h.normal_time] at hh
  exact le_of_mul_le_mul_left (hh.trans_eq (mul_one _).symm) (inv_pos.mpr h.lapse_pos)

theorem clock : 0 ≤ lapseSq m ∧ (4:ℝ)⁻¹ ≤ lapse m ∧ lapse m ≤ 4 := by
  refine ⟨le_trans (by norm_num) h.lapse_sq,?_,?_⟩
  · apply le_of_sq_le_sq _ h.lapse_pos.le
    rw [lapse,Real.sq_sqrt (le_trans (by norm_num) h.lapse_sq)]
    linarith [h.lapse_sq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  unfold lapseSq
  linarith [(h.block (shift m)).2,h.vertical.1,pow_le_pow_left₀ (norm_nonneg _) h.drift 2]

theorem preserved {x : V} (ht : 0 < x 0) (hx : formAt m x x ≤ 0) :
    0 < J x 0 ∧ forward (J x) := by
  have ha : forward x := (h.light x hx).trans_eq (abs_of_pos ht)
  have hv := (time_le _).trans (h.error x)
  rw [PiLp.sub_apply,diag_eq,event_time] at hv
  have hu : 0 < J x 0 := by
    linarith [(abs_le.mp hv).1,light_norm ha,
      mul_le_mul_of_nonneg_right h.small.le (norm_nonneg x)]
  rw [h.pair,mink_sq] at hx
  exact ⟨hu,le_of_sq_le_sq (sub_nonpos.mp hx) hu.le⟩

end Model

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation

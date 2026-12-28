module

public import TruthMines.Results.VacuumCurvatureContinuation.Naturality
import Mathlib.Tactic.Abel

/-! # Infinitesimal equation of a frame in a regular chart -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
namespace Terminal

def carried (E : Tetrad) (F : V → V) (q : V) := (fderiv ℝ F q).comp (push E q)

variable {g m : Tensor} {E : Tetrad} {F : V → V} {R Λ M : ℝ} {q : V}

theorem carry_smooth (h : Data g E R Λ) (hq : q ∈ cone R) (hf : ContDiffAt ℝ ∞ F q) :
    ContDiffAt ℝ ∞ (carried E F) q :=
  (hf.fderiv_right (by simp)).clm_comp (push_smooth h hq)

theorem carry_restore (h : Data g E R Λ) (hq : q ∈ cone R) (F : V → V) (v : V) :
    carried E F q (co g E q v) = fderiv ℝ F q v := by
  rw [carried,ContinuousLinearMap.comp_apply,push_co h hq]

theorem map_rate (h : Data g E R Λ) (hq : q ∈ cone R) (v : V) (y : Col) :
    push E q (gauge g E q v y) = fderiv ℝ (push E) q v y + term g q v (push E q y) := by
  have hl := (h.legs_smooth hq).differentiableAt (by simp)
  have he := compose_deriv (differentiableAt_const (𝕜 := ℝ) vec) hl v
  simp only [fderiv_const_apply,zero_apply,ContinuousLinearMap.zero_comp,add_zero] at he
  unfold Radial.push
  rw [he,ContinuousLinearMap.comp_apply,legs_rate h hq,map_add,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,term,flat_vec]

theorem carry_rate (h : Data g E R Λ) (hq : q ∈ cone R) (hf : ContDiffAt ℝ ∞ F q)
    (hm : transforms g m F q) (v : V) (y : Col) :
    fderiv ℝ (carried E F) q v y =
      carried E F q (gauge g E q v y) - term m (F q) (fderiv ℝ F q v) (carried E F q y) := by
  have hl : ContDiffAt ℝ ∞ (fderiv ℝ F) q := hf.fderiv_right (by simp)
  have he := compose_deriv (hl.differentiableAt (by simp))
    ((push_smooth h hq).differentiableAt (by simp)) v
  have hr := natural hf hm v (push E q y)
  unfold carried
  rw [he,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_rate h hq,map_add,hr]
  abel

theorem carry_speed (c : Control g E R Λ M) (hq : q ∈ cone R) (F : V → V) (v : V) :
    ‖fderiv ℝ F q v‖ ≤ ‖carried E F q‖ * (M * ‖v‖) := by
  rw [← carry_restore c.data hq F v]
  exact op_le le_rfl (op_le (c.dual _ hq) le_rfl)

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.PushedFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Two speeds controlling change of the frame -/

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

variable {g m : Tensor} {E : Tetrad} {F : V → V} {R Λ M C N : ℝ} {p q : V}

theorem term_bound (hc : ‖symbol m p‖ ≤ C) (v u : V) :
    ‖term m p v u‖ ≤ 2*C*‖v‖*‖u‖ :=
  (vec_le _).trans ((mul_le_mul_of_nonneg_left (op_le (op_le hc le_rfl) (flat_le u))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem carry_bound (c : Control g E R Λ M) (hq : q ∈ cone R) (hf : ContDiffAt ℝ ∞ F q)
    (hm : transforms g m F q) (hc : ‖symbol m (F q)‖ ≤ C) (v : V) :
    ‖fderiv ℝ (carried E F) q v‖ ≤ (M*‖v‖ + 2*C*‖fderiv ℝ F q v‖)*‖carried E F q‖ := by
  have hC := (norm_nonneg (symbol m (F q))).trans hc
  have hM := c.positive
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  rw [carry_rate c.data hq hf hm]
  refine (norm_sub_le _ _).trans ?_
  have hu := (carried E F q).le_opNorm y
  have ha := op_le (op_le (c.connection _ hq) (le_refl ‖v‖)) hy.le
  rw [hy,mul_one] at hu
  rw [mul_one] at ha
  have hl := op_le (le_refl ‖carried E F q‖) ha
  have hr := (term_bound hc (fderiv ℝ F q v) (carried E F q y)).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  exact (add_le_add hl hr).trans_eq (by ring)

def slope (M C N : ℝ) := (M+2*C*(N*M))*N

theorem carry_spatial (c : Control g E R Λ M) (hq : q ∈ cone R) (hf : ContDiffAt ℝ ∞ F q)
    (hm : transforms g m F q) (hc : ‖symbol m (F q)‖ ≤ C) (hn : ‖carried E F q‖ ≤ N) (v : V) :
    ‖fderiv ℝ (carried E F) q v‖ ≤ slope M C N*‖v‖ := by
  have hC := (norm_nonneg (symbol m (F q))).trans hc
  have hN := (norm_nonneg (carried E F q)).trans hn
  have hM := c.positive
  have hh := (carry_speed c hq F v).trans
    (mul_le_mul_of_nonneg_right hn (by positivity))
  refine (carry_bound c hq hf hm hc v).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*C by positivity)
  exact (mul_le_mul (add_le_add (le_refl (M*‖v‖)) h₁) hn (norm_nonneg _)
    (by positivity)).trans_eq (by unfold slope; ring)

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.Bounds
public import TruthMines.Results.VacuumCurvatureContinuation.Evaluation
public import TruthMines.Results.VacuumCurvatureContinuation.OperatorBounds
public import TruthMines.Results.VacuumCurvatureContinuation.Correction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transported frame meets the hypotheses of the averaging theorem -/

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

def multiplier (Λ : ℝ) := 64 * (scale Λ)^4
def major (Λ : ℝ) (g : Tensor) (E : Tetrad) (p : V) := multiplier Λ * size g E p

theorem multiplier_nn (Λ : ℝ) : 0 ≤ multiplier Λ := by unfold multiplier; positivity

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem major_nn (Λ : ℝ) (g : Tensor) (E : Tetrad) (p : V) : 0 ≤ major Λ g E p :=
  mul_nonneg (multiplier_nn _) (Real.sqrt_nonneg _)

theorem Data.field_estimate (h : Data g E R Λ) (hp : p ∈ cone R) (v u : V) :
    ‖Average.field (gauge g E) p v u‖ ≤ major Λ g E p * ‖v‖ * ‖u‖ := by
  refine (field_le (gauge g E) p (h.entry_le hp) v u).trans_eq ?_
  rw [major,multiplier,← mul_assoc 64]

theorem Data.parallel (h : Data g E R Λ) (hp : p ∈ cone R) (v : V) :
    fderiv ℝ (gauge g E) p v timeUnit = 0 := by
  have ha := (h.gauge_smooth hp).differentiableAt (by simp)
  have he := cone_deriv h.pos hp (ha.clm_apply (differentiableAt_const timeUnit))
    (differentiableAt_const (0 : End)) (fun _ hq => h.time_zero hq)
  rw [← eval_deriv ha,he,(hasFDerivAt_const (0 : End) p).fderiv]
  rfl

theorem Data.temporal (h : Data g E R Λ) (hp : p ∈ cone R) (v : V) :
    fderiv ℝ (gauge g E) p timeUnit v = Average.field (gauge g E) p timeUnit v := by
  rw [Average.field,Average.curl,h.parallel hp,h.time_zero hp,sub_zero,
    ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,add_zero,sub_zero]

theorem Data.derivative_le (h : Data g E R Λ) (hp : p ∈ cone R) :
    ‖fderiv ℝ (gauge g E) p timeUnit‖ ≤ major Λ g E p := by
  apply ContinuousLinearMap.opNorm_le_bound _ (major_nn _ _ _ _)
  intro v
  rw [h.temporal hp]
  refine (h.field_estimate hp timeUnit v).trans_eq ?_
  rw [show ‖timeUnit‖ = 1 from d_len 0,mul_one]

theorem Data.budget (h : Data g E R Λ) (hf : finiteCurvature g E R) :
    Temporal (gauge g E) (major Λ g E) R :=
  ⟨fun _ hp => (h.gauge_smooth hp).of_le (by simp),
    h.size_cont.const_mul _,fun _ _ => major_nn _ _ _ _,
    fun _ hp => h.field_estimate hp,fun _ hp => h.derivative_le hp,
    scale_budget (multiplier_nn _) h.size_cont (cost_budget h.pos h.size_cont hf)⟩

theorem Data.correct (h : Data g E R Λ) (hf : finiteCurvature g E R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ X : ℝ → ℝ, Time.Budget r X ∧
      ∀ b ∈ Time.span r, ∃ w : V → Col, ContDiff ℝ 1 w ∧
        ∀ p ∈ strip r b, corrected (gauge g E) w X p :=
  (h.budget hf).correction

end Frame

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.Operator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covariant exterior differentiation of the correction form -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

abbrev End := Col →L[ℝ] Col
abbrev Gauge := V → V →L[ℝ] End

def action (A : Gauge) (w : V → Col) (p : V) : V →L[ℝ] Col :=
  (A p).flip (w p)

def rate (A : Gauge) (w : V → Col) (p : V) :=
  fderiv ℝ w p + action A w p

def field (A : Gauge) (p v u : V) :=
  curl A p v u + (A p v).comp (A p u) - (A p u).comp (A p v)

variable {A : V → V →L[ℝ] End} {w : V → Col}

def swap : (V →L[ℝ] End) →L[ℝ] (Col →L[ℝ] V →L[ℝ] Col) :=
  (ContinuousLinearMap.flipₗᵢ ℝ V Col Col).toContinuousLinearEquiv.toContinuousLinearMap

theorem action_smooth (hA : ContDiff ℝ 1 A) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (action A w) := by
  unfold action
  exact (swap.contDiff.comp hA).clm_apply hw

theorem diff_action (hA : ContDiff ℝ 1 A) (hw : ContDiff ℝ 1 w) (p v u : V) :
    fderiv ℝ (action A w) p v u =
      fderiv ℝ A p v u (w p) + A p u (fderiv ℝ w p v) := by
  have hc := ((action_smooth hA hw).differentiable one_ne_zero p).hasFDerivAt.clm_apply
    (hasFDerivAt_const u p)
  have hb := ((hA.differentiable one_ne_zero p).hasFDerivAt.clm_apply
    (hasFDerivAt_const u p)).clm_apply (hw.differentiable one_ne_zero p).hasFDerivAt
  have he := congrArg (fun d : V →L[ℝ] Col => d v) (hc.unique hb)
  simpa only [ContinuousLinearMap.comp_zero,zero_add,add_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, add_comm] using he

theorem compensation (hA : ContDiff ℝ 1 A) (hw : ContDiff ℝ 1 w) (p v u : V) :
    curl (action A w) p v u = field A p v u (w p) +
      A p u (rate A w p v) - A p v (rate A w p u) := by
  rw [curl,diff_action hA hw,diff_action hA hw]
  simp only [field,curl,rate,action,sub_apply,add_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply,map_add]
  abel

theorem action_norm (A : Gauge) (w : V → Col) (p : V) :
    ‖action A w p‖ ≤ ‖A p‖ * ‖w p‖ := by
  unfold action
  exact ((A p).flip.le_opNorm _).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])

theorem rate_bound (hA : ContDiff ℝ 1 A) (hw : ContDiff ℝ 1 w) (p v u : V)
    {K M : ℝ} (hk : ∀ x y, ‖field A p x y‖ ≤ K * ‖x‖ * ‖y‖)
    (hn : 0 ≤ K) (hm : ‖rate A w p‖ ≤ M) (hs : ‖w p‖ ≤ 2) :
    ‖curl (action A w) p v u‖ ≤ (2*K+2*M*‖A p‖) * ‖v‖ * ‖u‖ := by
  have h₁ (x y : V) : ‖A p x (rate A w p y)‖ ≤ (‖A p‖*‖x‖)*(M*‖y‖) := by
    exact ((A p x).le_opNorm _).trans (mul_le_mul ((A p).le_opNorm _)
      ((rate A w p).le_of_opNorm_le hm y) (norm_nonneg _) (by positivity))
  have h₂ := ((field A p v u).le_opNorm (w p)).trans
    (mul_le_mul (hk v u) hs (norm_nonneg _) (by positivity))
  rw [compensation hA hw]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₂ (h₁ u v))) (h₁ v u)).trans_eq ?_)
  ring

end Average

end TruthMines.Results.VacuumCurvatureContinuation

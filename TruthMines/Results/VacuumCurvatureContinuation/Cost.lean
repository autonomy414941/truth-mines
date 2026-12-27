module

public import TruthMines.Results.VacuumCurvatureContinuation.Column
public import TruthMines.Results.VacuumCurvatureContinuation.Expense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact normalization of the spacetime curvature test -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Average

open TruthMines.VacuumShrinkingEndContinuation

variable {R t : ℝ} {m : Tensor} {E : Tetrad} {f : V → ℝ}

theorem cost_identity (ht : t < 0) (f : V → ℝ) :
    Real.sqrt (Real.sqrt ((-t) * ∫ x in Metric.closedBall (0 : Space) (-t),
      f (event t x) ^ 4)) = cost f t := by
  have hp := neg_pos.mpr ht
  rw [setIntegral_closedBall_smul hp (fun x => f (event t x)^4)]
  change Real.sqrt (Real.sqrt ((-t) * ((-t)^3 * ∫ x in ball, profile f t x ^ 4))) = _
  rw [← four_pow (profile f t)]
  have he : (-t) * ((-t)^3 * four (profile f t)^4) = ((cost f t)^2)^2 := by
    unfold cost moment
    ring
  have hn := mul_nonneg hp.le (four_nn (profile f t))
  rw [he, Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (show 0 ≤ cost f t from hn)]

theorem cost_budget (hR : 0 < R) (hf : ContinuousOn (size m E) (cone R))
    (h : finiteCurvature m E R) : Time.Budget R (cost (size m E)) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨hR,cost_cont hf,fun _ ht => cost_nonneg _ ht,C,fun t ht => ?_⟩
  have hh := hC (-t) ⟨neg_pos.mpr ht.2,neg_le.mp ht.1⟩
  rw [neg_neg] at hh
  refine le_trans (le_of_eq ?_) hh
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro u hu
  exact (cost_identity (hu.2.trans_lt ht.2) _).symm

theorem cost_scale (t : ℝ) {a : ℝ} (ha : 0 ≤ a) (f : V → ℝ) :
    cost (fun q => a*f q) t = a * cost f t := by
  change (-t)*four (fun x => a*profile f t x) = _
  rw [four_scale _ ha,cost,moment,mul_left_comm]

theorem scale_budget {c : ℝ} (hc : 0 ≤ c) (h : Time.Budget R (cost f)) :
    Time.Budget R (cost (fun q => c*f q)) := by
  have he : cost (fun q => c*f q) = fun t => c * cost f t :=
    funext fun t => cost_scale t hc f
  rw [he]
  exact h.mul hc

end Average

end TruthMines.Results.VacuumCurvatureContinuation

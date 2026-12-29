module

public import TruthMines.Results.VacuumCurvatureContinuation.Profile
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

theorem cost_budget (hR : 0 < R) (hf : ContinuousOn (size m E) (cone R))
    (h : finiteCurvature m E R) : Time.Budget R (cost (size m E)) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨hR,cost_cont hf,fun _ ht => cost_nonneg hf ht,C,fun t ht => ?_⟩
  have hh := hC (-t) ⟨neg_pos.mpr ht.2,neg_le.mp ht.1⟩
  rw [neg_neg] at hh
  exact hh

theorem scale_budget {c : ℝ} (hc : 0 ≤ c) (hf : ContinuousOn f (cone R))
    (h : Time.Budget R (cost f)) : Time.Budget R (cost (fun q => c*f q)) := by
  refine (h.mul hc).dominate (cost_cont (hf.const_mul c))
    (fun _ ht => cost_nonneg (hf.const_mul c) ht) ?_
  intro t ht
  change (-t)*scales (fun x => c*profile f t x) ≤ _
  rw [scales_scale (profile_cont hf ht) hc,mul_left_comm]
  exact le_rfl

end Average

end TruthMines.Results.VacuumCurvatureContinuation

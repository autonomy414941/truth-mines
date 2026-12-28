module

public import TruthMines.Results.VacuumCurvatureContinuation.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rules for finite expenses on a shrinking interval -/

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

namespace Time

variable {R c : ℝ} {f g : ℝ → ℝ}

theorem constant (hR : 0 < R) (hc : 0 ≤ c) : Budget R (fun _ => c) := by
  refine ⟨hR,continuousOn_const,fun _ _ => hc,R*c,fun t ht => ?_⟩
  rw [total,intervalIntegral.integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hc

theorem Budget.add (hf : Budget R f) (hg : Budget R g) :
    Budget R (fun u => f u + g u) := by
  obtain ⟨A,hA⟩ := hf.finite
  obtain ⟨B,hB⟩ := hg.finite
  refine ⟨hf.positive,hf.smooth.add hg.smooth,fun u hu => add_nonneg (hf.sign _ hu) (hg.sign _ hu),
    A+B,fun t ht => ?_⟩
  rw [total,intervalIntegral.integral_add (local_int hf.smooth ht) (local_int hg.smooth ht)]
  exact add_le_add (hA _ ht) (hB _ ht)

theorem Budget.mul (hf : Budget R f) (hc : 0 ≤ c) : Budget R (fun u => c*f u) := by
  obtain ⟨A,hA⟩ := hf.finite
  refine ⟨hf.positive,hf.smooth.const_mul c,fun u hu => mul_nonneg hc (hf.sign _ hu),
    c*A,fun t ht => ?_⟩
  rw [total,intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hA _ ht) hc

theorem Budget.dominate (hf : Budget R f) (hg : ContinuousOn g (span R))
    (hn : ∀ t ∈ span R, 0 ≤ g t) (he : ∀ t ∈ span R, g t ≤ f t) : Budget R g := by
  obtain ⟨A,hA⟩ := hf.finite
  refine ⟨hf.positive,hg,hn,A,fun t ht => ?_⟩
  exact (intervalIntegral.integral_mono_on ht.1 (local_int hg ht)
    (local_int hf.smooth ht) (fun u hu => he u (earlier ht hu))).trans (hA t ht)

end Time

end TruthMines.Results.VacuumCurvatureContinuation

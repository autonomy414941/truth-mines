module

public import TruthMines.Results.VacuumPastContinuation.Buffer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided optical speeds and an unweighted coordinate derivative estimate -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

variable {m : Mat} {K : ℝ} (p : Pinch m K) (h : Block m) (hk : 1 ≤ K)

include p h hk

theorem Pinch.fast {v : Space} (hv : optical m v ≤ 1) : ‖v‖ ≤ K := by
  have hp := zero_le_one.trans hk
  apply le_of_sq_le_sq _ hp
  exact (p.spatial v).1.trans (by
    rw [sq K]
    exact mul_le_mul_of_nonneg_left (((h.light v).mp hv).trans (p.clock h).2) hp)

theorem Pinch.slow {v : Space} (hv : K * ‖v‖ ≤ 1) : optical m v ≤ 1 := by
  have hp := zero_lt_one.trans_le hk
  apply (h.light v).mpr
  refine (p.spatial v).2.trans ?_
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ (p.clock h).1
  have ht := pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg v)) hv 2
  nlinarith only [ht]

theorem Pinch.scale (v : V) :
    Real.sqrt (sizeSq m v) ≤ Real.sqrt (-m 0 0) * (K * ‖v‖) := by
  have hp := zero_le_one.trans hk
  have hn := h.time
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(p v).2.trans ?_⟩
  rw [mul_pow,Real.sq_sqrt hn.le]
  have hs := mul_le_mul_of_nonneg_right (p.clock h).1
    (show 0 ≤ K * ‖v‖^2 by positivity)
  nlinarith only [hs]

omit p h in
theorem raw {g : Tensor} {q : V} {A : ℝ} (hq : Block (g q)) (hp : Pinch (g q) K)
    (hA : 0 ≤ A) (hv : variationLe g q A) (u v : V) :
    |rate g q u v| ≤ K^2 * A * ‖u‖ * ‖v‖^2 := by
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hq.time)
  have hk' := zero_le_one.trans hk
  refine (hv u v).trans ?_
  have hm := mul_le_mul
    (mul_le_mul_of_nonneg_left (hp.scale hq hk u) hA) (hp v).2
    (show 0 ≤ sizeSq (g q) v by
      by_cases e : v = 0
      · simp [e,size_zero]
      exact (hq.definite e).le) (by positivity)
  exact hm.trans (le_of_eq (by ring))

end Geometry

end TruthMines.Results.VacuumPastContinuation

module

public import TruthMines.Results.VacuumCurvatureContinuation.MetricBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling the deformation in the observer's own metric -/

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

def loss (Λ : ℝ) := 524288 * cap Λ ^ 3

theorem loss_pos {Λ : ℝ} (hl : 0 < Λ) : 0 < loss Λ := by
  have hc := cap_pos hl
  unfold loss
  positivity

variable {g : Tensor} {E : Tetrad} {R Λ z : ℝ} {p : V} {u : V → Col}

theorem Fit.metric_bound (f : Fit g E p u z) (h : Data g E R Λ) (hp : p ∈ cone R)
    (i j : Idx) : |unitObserverMetric4 g p (u p) i j| ≤ 8192 * cap Λ ^ 2 := by
  have hb (a : Idx) : |unitObserverCovec4 g p (u p) a| ≤ 16 * cap Λ := by
    rw [unitObserverCovec4,h.eta_coord hp]
    refine (eta_bound _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (h.dual_bound hp a) f.value
      (norm_nonneg _) (cap_pos h.positive).le) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  have hh := bound_mul (bound_mul (le_of_eq (abs_of_pos (by norm_num : (0:ℝ)<2))) (hb i)) (hb j)
  exact (bound_add (h.g_bound hp i j) hh).trans (by linarith [sq_nonneg (cap Λ)])

theorem Fit.inv_bound (f : Fit g E p u z) (h : Data g E R Λ) (hp : p ∈ cone R)
    (i j : Idx) : |unitObserverInv4 g p (u p) i j| ≤ 8192 * cap Λ ^ 2 := by
  have hb (a : Idx) : |u p a| ≤ 16 * cap Λ := by
    refine (h.obtain_bound hp _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f.value
      (cap_pos h.positive).le) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  have hh := bound_mul (bound_mul (le_of_eq (abs_of_pos (by norm_num : (0:ℝ)<2))) (hb i)) (hb j)
  exact (bound_add (h.inv_bound hp i j) hh).trans (by linarith [sq_nonneg (cap Λ)])

theorem Fit.cov_bound (f : Fit g E p u z) (h : Data g E R Λ) (hp : p ∈ cone R)
    (μ i : Idx) : |covDerivVec4 g u p μ i| ≤ 4 * (z * cap Λ) := by
  refine (h.obtain_bound hp _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (f.deriv μ)
    (cap_pos h.positive).le) (by norm_num)

theorem Fit.deform (f : Fit g E p u z) (h : Data g E R Λ) (hp : p ∈ cone R) :
    unitObserverDeformationNorm4 g u p ≤ loss Λ * z := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (loss_pos h.positive).le f.nonneg,?_⟩
  refine (le_abs_self _).trans ?_
  refine (sum_abs4 (fun a => sum_abs4 fun b => sum_abs4 fun i => sum_abs4 fun j =>
    bound_mul (bound_mul (bound_mul (f.inv_bound h hp a b) (f.metric_bound h hp i j))
      (f.cov_bound h hp a i)) (f.cov_bound h hp b j))).trans_eq ?_
  unfold loss
  ring

end Frame

end TruthMines.Results.VacuumCurvatureContinuation

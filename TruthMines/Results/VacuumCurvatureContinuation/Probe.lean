module

public import TruthMines.Results.VacuumCurvatureContinuation.Coordinates
import Mathlib.Tactic.Positivity

/-! # The unit radial functional -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Radial

section
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def probe (x : Y) : Y := ‖x‖⁻¹ • x

theorem probe_le (x : Y) : ‖probe x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [probe,hx]
  rw [probe,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem probe_value (x : Y) : inner ℝ (probe x) x = ‖x‖ := by
  by_cases hx : x = 0
  · simp [probe,hx]
  rw [probe,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),one_mul]

theorem probe_test (x y : Y) : inner ℝ (probe x) y ≤ ‖y‖ :=
  (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (probe_le x))

end

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

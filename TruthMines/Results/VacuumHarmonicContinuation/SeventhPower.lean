module

public import TruthMines.Results.VacuumHarmonicContinuation.WeightCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A full power to spare for all lower order terms -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

def tailK (C P : ℝ) := C^6+C^4+P^3*C

variable {C A d y s z P : ℝ}

namespace Profile
variable (h : Profile C A d y s)
include h

theorem ninth : d^6*y^9 ≤ C^4*A^7*y^2 := by
  have hd := h.depth
  have hy := h.low
  have he := pow_le_pow_left₀ (mul_nonneg hd.le hy) h.second 3
  have hv := mul_le_mul he h.fourth (by positivity) ((by positivity : 0 ≤ (d*y)^3).trans he)
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg y)]

theorem third_cube : d^6*s^3 ≤ C^4*A^7*s^2 := by
  have hc := zero_le_one.trans h.big
  have hs := h.next
  have he := pow_le_pow_left₀ h.depth.le h.radius 3
  have hv := mul_le_mul he h.third (mul_nonneg (pow_nonneg h.depth.le _) hs) (pow_nonneg hc _)
  have hk := pow_le_pow_right₀ h.unit (show 3 ≤ 7 by decide)
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg s),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ C^4*s^2 by positivity)]

theorem cost_cube (hz : 0 ≤ z) (hp : 0 ≤ P) (hb : d*z ≤ P*A) :
    d^6*(z*s)^3 ≤ P^3*C*A^7*s^2 := by
  have hc := zero_le_one.trans h.big
  have hs := h.next
  have he := pow_le_pow_left₀ (mul_nonneg h.depth.le hz) hb 3
  have ha := zero_le_one.trans h.unit
  have hv := mul_le_mul he h.third (mul_nonneg (pow_nonneg h.depth.le _) hs) (by positivity)
  have hk := pow_le_pow_right₀ h.unit (show 6 ≤ 7 by decide)
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg s),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ P^3*C*s^2 by positivity)]

theorem seventh (hz : 0 ≤ z) (hp : 0 ≤ P) (hb : d*z ≤ P*A) :
    d^6 * (1 + (z*s)^3 + y^9 + s^3) ≤ tailK C P*A^7*(1+y^2+s^2) := by
  have hc := zero_le_one.trans h.big
  have ha := zero_le_one.trans h.unit
  have he := (pow_le_pow_left₀ h.depth.le h.radius 6).trans
    (le_mul_of_one_le_right (pow_nonneg hc _) (one_le_pow₀ (n := 7) h.unit))
  have hv : d^6 * (1 + (z*s)^3 + y^9 + s^3) ≤ C^6*A^7 + P^3*C*A^7*s^2 +
      C^4*A^7*y^2 + C^4*A^7*s^2 := by
    linarith only [he,h.ninth,h.third_cube,h.cost_cube hz hp hb]
  refine hv.trans (sub_nonneg.mp ?_)
  unfold tailK
  ring_nf
  positivity

end Profile

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

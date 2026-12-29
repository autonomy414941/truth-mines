module

public import TruthMines.Results.VacuumHarmonicContinuation.MixedAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing nonlinearities in the highest wave equation -/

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

variable {y s j m l z h : ℝ}

theorem with_lapse (hy : 0 ≤ y) (hh : y ≤ 4*h) (l x : ℝ) :
    l*y*x ≤ h*l^2 + y*x^2 := by
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg l),
    mul_nonneg hy (sq_nonneg (l-2*x))]

theorem high_pair (hh : 0 < h) (hy : 0 ≤ y) (hs : 0 ≤ s) (l : ℝ) :
    l*y*s^2 ≤ h*l^2 + s^6/h^3 + (y*s)^3 := by
  have hv := mix_cubic (mul_nonneg hy hs) (div_nonneg (sq_nonneg s) hh.le)
  rw [div_pow,← pow_mul,show 2*3 = 6 from rfl] at hv
  have hm := mul_le_mul_of_nonneg_left hv hh.le
  rw [mul_left_comm h,mul_div_cancel₀ _ hh.ne'] at hm
  apply le_of_mul_le_mul_left _ hh
  linarith only [sq_nonneg (h*l-y*s^2),hm,sq_nonneg (h*l),sq_nonneg (y*s^2)]

theorem top_products (hh : 0 < h) (hy : 0 ≤ y) (hs : 0 ≤ s) (hj : 0 ≤ j)
    (hl : 0 ≤ l) (hc : y ≤ 4*h) (he : j ≤ m) (hz : y ≤ z) :
    l * source₄ y s j l ≤
      8 * (h*l^2 + (m^3 + s^6/h^3 + s*m*l) + (1 + (z*s)^3 + y^9)) := by
  have h₁ : l*y^2*j ≤ h*l^2 + m^3 + y^9 := by
    linarith only [with_lapse hy hc l (y*j),mix_cubic hj (pow_nonneg hy 3),
      pow_le_pow_left₀ hj he 3]
  have h₂ : l*y^3*s ≤ h*l^2 + y^9 + (y*s)^3 := by
    linarith only [with_lapse hy hc l (y^2*s),mix_cubic (mul_nonneg hy hs) (pow_nonneg hy 3)]
  have h₃ := high_pair hh hy hs l
  have h₄ := pow_le_pow_left₀ (mul_nonneg hy hs) (mul_le_mul_of_nonneg_right hz hs) 3
  have hm := hj.trans he
  have hv := hy.trans hz
  unfold source₄
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hc (sq_nonneg l),
    mul_le_mul_of_nonneg_left he (mul_nonneg hs hl),
    show 0 ≤ h*l^2 by positivity,show 0 ≤ s*m*l by positivity,
    show 0 ≤ s^6/h^3 by positivity,pow_nonneg hm 3,pow_nonneg hy 9,
    pow_nonneg (mul_nonneg hv hs) 3]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

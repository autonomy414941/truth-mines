module

public import TruthMines.Results.VacuumHarmonicContinuation.DepthBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the middle derivative in a spatial divergence -/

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

variable {C A d y s j l z H e K E Λ m : ℝ}

def midLoss (C E K Λ : ℝ) :=
  4*E^2*C^3 + C*(2*E^2*(9*Λ+K*C))^2

theorem Profile.lower_square (h : Profile C A d y s) :
    d^3*(y*s)^2 ≤ C^3*A^2*s^2 := by
  have hu := pow_le_pow_left₀ (mul_nonneg h.depth.le h.low) h.second 2
  have he := mul_le_mul h.radius hu (sq_nonneg _) (zero_le_one.trans h.big)
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg s)]

theorem Profile.spatial_cost (h : Profile C A d y s)
    (hl : 0 < Λ) (hk : 0 ≤ K) (hj : 0 ≤ j)
    (hh : |H-z^2| ≤ K*s*(l+y*j)) (hr : |e| ≤ 3*(3*d^2*Λ*(s*j))) :
    d^3*z^2 ≤ d^3*H+e+K*(s*(d^3*l))+(9*Λ+K*C)*A*d^2*s*j := by
  have hd := h.depth
  have hs := h.next
  have he := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (pow_nonneg hd.le 3)
  have hu := mul_le_mul_of_nonneg_left h.second (show 0 ≤ K*s*j*d^2 by positivity)
  have hv := mul_le_mul_of_nonneg_left h.unit (show 0 ≤ 9*Λ*d^2*s*j by positivity)
  linarith only [he,hu,hv,(abs_le.mp hr).1]

theorem Profile.middle (h : Profile C A d y s) (hl : 0 < Λ) (hk : 0 ≤ K) (hj : 0 ≤ j)
    (hj' : j ≤ E*(z+y*s)) (hh : |H-z^2| ≤ K*s*(l+y*j))
    (hr : |e| ≤ 3*(3*d^2*Λ*(s*j))) :
    d^3*j^2 ≤ 4*E^2*(d^3*H+e) +
      (midLoss C E K Λ * (A^2*s^2) + 4*E^2*K*(s*(d^3*l))) := by
  have hd := h.depth
  have ht : d^3*j^2 ≤ 2*E^2*(d^3*z^2 + d^3*(y*s)^2) := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj hj' 2) (pow_nonneg hd.le 3),
      mul_nonneg (show 0 ≤ E^2*d^3 by positivity) (sq_nonneg (z-y*s))]
  have hv := mul_le_mul_of_nonneg_left
    (add_le_add (h.spatial_cost hl hk hj hh hr) h.lower_square) (sq_nonneg E)
  have hu := mul_nonneg hd.le (sq_nonneg (d*j-2*E^2*(9*Λ+K*C)*A*s))
  have hw := mul_le_mul_of_nonneg_right h.radius (sq_nonneg (2*E^2*(9*Λ+K*C)*A*s))
  unfold midLoss
  linarith only [ht,hv,hu,hw]

theorem density_remove {x y z w : ℝ} (hl : 0 < Λ) (hm : (Λ^3)⁻¹ ≤ m ∧ m ≤ Λ^3)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (he : x ≤ w*y + z) :
    x ≤ Λ^3*w*(m*y) + Λ^6*z := by
  have h₀ := inv_pos.mpr (show 0 < Λ^3 by positivity)
  have hu := (inv_le_iff_one_le_mul₀ (by positivity)).mp hm.1
  linarith only [mul_le_mul_of_nonneg_right hu hx,
    mul_le_mul_of_nonneg_left he (mul_nonneg (pow_nonneg hl.le 3) (h₀.le.trans hm.1)),
    mul_le_mul_of_nonneg_right hm.2 (mul_nonneg (pow_nonneg hl.le 3) hz)]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

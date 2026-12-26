module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Final scalar incompatibility

Here T is the time moment to the right of the horizon, d is the distance
between the two exterior corners divided by the lapse at the left one,
and Z is the absolute spin in units of the transverse projection bound.
-/

public section

namespace TruthMines.Results.VacuumLens

theorem closeEnergy {T d c Z L E : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hZ : 0 ≤ Z)
    (hscale : d ≤ c) (hwidth : T ≤ d^2) (hbudget : L+E+T ≤ 1)
    (hL : T ≤ d*L) (hE : c*Z ≤ E) (hK : c*Z^2 ≤ T^2)
    (hI : T*(1-Z) ≤ Z^2) : False := by
  have h₁ : 81/256 < T := by
    by_contra! ht
    have h₂ : T ≤ (9/16)*d := by
      have h := mul_le_mul_of_nonneg_left ht hT.le
      nlinarith only [h,hwidth,hT,hd,sq_nonneg (T-9/16*d)]
    have h₃ : Z^2 ≤ (9/16)*T := by
      apply le_of_mul_le_mul_left _ hd
      nlinarith only [hK, mul_le_mul_of_nonneg_right hscale (sq_nonneg Z),
        mul_le_mul_of_nonneg_left h₂ hT.le]
    have h₄ : Z ≤ 27/64 := by nlinarith only [ht,h₃,hZ]
    nlinarith only [hI,h₃,hT,mul_le_mul_of_nonneg_left h₄ hT.le]
  have h₂ : 2/5 < Z := by
    by_contra! hz
    nlinarith only [hI, h₁, mul_le_mul_of_nonneg_left hz hT.le,
      mul_le_mul_of_nonneg_left hz hZ,hz]
  have h₃ : 2/5*d < E := by
    nlinarith only [hE, mul_lt_mul_of_pos_left h₂ hd,
      mul_le_mul_of_nonneg_right hscale hZ]
  have h₄ : 0 < L := pos_of_mul_pos_right (hT.trans_le hL) hd.le
  have h₅ : 2/5*T < L*E := by
    nlinarith only [hL, mul_lt_mul_of_pos_left h₃ h₄]
  have h₆ : 0 < E := lt_trans (by positivity) h₃
  nlinarith only [h₁, hbudget, h₄, h₅, h₆, sq_nonneg (L-E),
    mul_le_mul_of_nonneg_left (show L+E ≤ 175/256 by linarith) (add_pos h₄ h₆).le]

end TruthMines.Results.VacuumLens

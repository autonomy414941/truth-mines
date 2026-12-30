module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Twist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-! An exact telescoping remainder for the discrete antiperiodic Poincaré inequality. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Band

open Real

private theorem weighted (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a = 0 → x = 0) (hy : b = 0 → y = 0) :
    2*x*y ≤ (b/a)*x^2 + (a/b)*y^2 := by
  rcases ha.eq_or_lt with h | h
  · simp [← h,hx h.symm]
  rcases hb.eq_or_lt with g | g
  · simp [← g,hy g.symm]
  rw [← mul_le_mul_iff_right₀ (mul_pos h g)]
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

private def h (a x : ℝ) := (cos a/sin a) * x^2

private theorem edge (a t x y : ℝ) (ha : 0 ≤ sin a) (hb : 0 ≤ sin (a+t))
    (hx : sin a = 0 → x = 0) (hy : sin (a+t) = 0 → y = 0) :
    sin t * (h (a+t) y - h a x) ≤ cos t * (x^2 + y^2) - 2*x*y := by
  have h1 : sin (a+t) / sin a * x^2 = cos t * x^2 + sin t * h a x := by
    by_cases h0 : sin a = 0
    · simp [h,hx h0]
    unfold h
    rw [sin_add]
    field_simp
  have h2 : sin a / sin (a+t) * y^2 = cos t * y^2 - sin t * h (a+t) y := by
    by_cases h0 : sin (a+t) = 0
    · simp [h,hy h0]
    have he : sin a = sin (a+t)*cos t - cos (a+t)*sin t := by
      rw [← sin_sub,add_sub_cancel_right]
    unfold h
    rw [he]
    field_simp
  linarith only [weighted (sin a) (sin (a+t)) x y ha hb hx hy,h1,h2]

private theorem remove_mode (a t b x y : ℝ) :
    let u := x-b*cos a
    let v := y-b*cos (a+t)
    cos t * (x^2 + y^2) - 2*x*y =
      cos t * (u^2 + v^2) - 2*u*v +
        b * sin t * ((x+u)*sin a - (y+v)*sin (a+t)) := by
  have h1 : cos t * cos a - cos (a+t) = sin a * sin t := by rw [cos_add]; ring
  have h2 : cos t * cos (a+t) - cos a = -sin (a+t) * sin t := by
    have he : cos a = cos (a+t)*cos t + sin (a+t)*sin t := by
      rw [← cos_sub,add_sub_cancel_right]
    linear_combination -he
  dsimp
  linear_combination b * (2*x-b*cos a)*h1 + b * (2*y-b*cos (a+t))*h2

public def flux (t b a x : ℝ) :=
  sin t * h a (x-b*cos a) - b * sin t * ((x+(x-b*cos a))*sin a)

public theorem flux_zero (t b a x : ℝ) (h0 : sin a = 0) : flux t b a x = 0 := by
  simp [flux,h,h0]

public theorem flux_le (a t b x y : ℝ) (ha : 0 ≤ sin a) (hb : 0 ≤ sin (a+t))
    (hx : sin a = 0 → x = b * cos a) (hy : sin (a+t) = 0 → y = b * cos (a+t)) :
    flux t b (a+t) y - flux t b a x ≤
      (y-x)^2 - (1-cos t)*(x^2+y^2) := by
  have hw := edge a t (x-b*cos a) (y-b*cos (a+t)) ha hb
    (fun h => sub_eq_zero.mpr (hx h)) (fun h => sub_eq_zero.mpr (hy h))
  unfold flux
  linarith only [hw, remove_mode a t b x y]

/-- This form of the endpoint remainder is independent of the increment. -/
public def potential (b a x : ℝ) := h a (x-b*cos a) - b * ((x+(x-b*cos a))*sin a)

public theorem flux_factor (t b a x : ℝ) : flux t b a x = sin t * potential b a x := by
  unfold flux potential
  ring

public theorem potential_zero (b a x : ℝ) (hz : sin a = 0) : potential b a x = 0 := by
  simp [potential,h,hz]

public theorem flux_equal (a t b : ℝ) :
    sin t * (potential b (a+t) (b*cos (a+t)) - potential b a (b*cos a)) =
      (b*cos (a+t)-b*cos a)^2 - (1-cos t)*((b*cos a)^2+(b*cos (a+t))^2) := by
  have hm := remove_mode a t b (b*cos a) (b*cos (a+t))
  simp only [potential,h,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
    zero_sub,add_zero]
  linarith only [hm]

end Band

end
end TruthMines.Results.DistributedReadoutBarrier

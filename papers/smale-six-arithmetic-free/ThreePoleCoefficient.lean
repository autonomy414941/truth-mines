import Mathlib

/-! The real arithmetic used in the three-pole obstruction.
The cubic root classification and central-configuration reduction
are not formalized by this file. -/

namespace ThreePoleCoefficient

theorem bracket_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : a + b < 1) :
    0 < (1-b^2)^2 - a^2*(3*(1-a^2)+(b^2-a^2)^2) := by
  have ha1 : a < 1 := by linarith
  have hsq : b^2 < (1-a)^2 := by
    gcongr
    linarith
  have ha2 : 0 < 1-a^2 := by nlinarith [mul_pos ha (sub_pos.mpr ha1)]
  have hsum : 0 < 1+a^2+2*a-b^2 := by
    nlinarith [sq_nonneg a]
  have hpos := mul_pos (mul_pos ha2 (sub_pos.mpr hsq)) hsum
  convert hpos using 1; ring

theorem scaled_evaluation (a b r : ℝ)
    (hr : a*(b^2-a^2)*r = 1-b^2) :
    a^2*(b^2-a^2)^2*
      (a*(b^2-a^2)*r^3 - 3*a^2*r^2 -3*a*r+b^2-1) =
      (1-b^2)*((1-b^2)^2-a^2*(3*(1-a^2)+(b^2-a^2)^2)) := by
  linear_combination
    (((a*(b^2-a^2)*r)^2 +
      (a*(b^2-a^2)*r)*(1-b^2)+(1-b^2)^2) -
       3*a^2*(a*(b^2-a^2)*r+1-b^2)-3*a^2*(b^2-a^2))*hr

end ThreePoleCoefficient

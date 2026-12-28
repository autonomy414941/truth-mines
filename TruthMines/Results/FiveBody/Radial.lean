module

public import TruthMines.Results.FiveBody.Frame

/-!
# Scalar remainder bounds for the Newton kernel

For a = ‖y‖, b = ‖y+z‖, u = ‖z‖, d = ⟪y,z⟫ the identity
2a(b-a)-2d = u²-(b-a)² controls the error made by linearizing
the distance. Only the inequality a ≤ 2b is needed below.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Radial

variable {a b d u : ℝ}

lemma distance_error (ha : 0 < a) (hu : |b-a| ≤ u)
    (hid : b^2 = a^2 + 2*d + u^2) :
    |(b-a) - d/a| ≤ u^2 / (2*a) := by
  rw [← mul_le_mul_iff_right₀ (show 0 < 2*a by positivity),
    mul_div_cancel₀ _ (by positivity), ← abs_of_pos (show 0 < 2*a by positivity)]
  rw [← abs_mul, show 2*a * (b-a-d/a) = u^2 - (b-a)^2 by
    field_simp; nlinarith only [hid]]
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_self _ (sq_nonneg _)

lemma inv_error (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b)
    (hu : |b-a| ≤ u) (hid : b^2 = a^2 + 2*d + u^2) :
    |-(1/b) + 1/a - d/a^3| ≤ 3 * u^2 / a^3 := by
  have he := distance_error ha hu hid
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  rw [show -(1/b) + 1/a - d/a^3 = ((b-a) - d/a)/a^2 - (b-a)^2/(a^2*b)
      by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (show 0 < a^2 by positivity),
      abs_of_nonneg (show 0 ≤ (b-a)^2/(a^2*b) by positivity)]
  calc
    _ ≤ u^2 / (2*a) / a^2 + u^2 / (a^2*(a/2)) := by gcongr; linarith
    _ = 5/2 * u^2 / a^3 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

lemma inv_cube_diff (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b)
    (hu : |b-a| ≤ u) : |1/b^3 - 1/a^3| ≤ 14*u/a^4 := by
  have hu0 := (abs_nonneg _).trans hu
  rw [show 1/b^3 - 1/a^3 = -(b-a)*(a^2+a*b+b^2)/(a^3*b^3) by field_simp; ring,
    abs_div, abs_mul, abs_neg, abs_of_pos (show 0 < a^2+a*b+b^2 by positivity),
    abs_of_pos (show 0 < a^3*b^3 by positivity)]
  have he : a^2 + a*b + b^2 ≤ 7*b^2 := by
    nlinarith only [pow_le_pow_left₀ ha.le hab 2, mul_le_mul_of_nonneg_right hab hb.le]
  calc
    _ ≤ u*(7*b^2)/(a^3*b^3) := by gcongr
    _ = 7*u/(a^3*b) := by field_simp
    _ ≤ 7*u/(a^3*(a/2)) := by gcongr; linarith
    _ = _ := by field_simp; ring

lemma inv_cube_error (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b)
    (hu : |b-a| ≤ u) (hid : b^2 = a^2 + 2*d + u^2) :
    |1/b^3 - 1/a^3 + 3*d/a^5| ≤ 24*u^2/a^5 := by
  have he := distance_error ha hu hid
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  have hp : a^2 + 2*a*b + 3*b^2 ≤ 11*b^2 := by
    nlinarith only [pow_le_pow_left₀ ha.le hab 2, mul_le_mul_of_nonneg_right hab hb.le]
  rw [show 1/b^3 - 1/a^3 + 3*d/a^5 =
    (b-a)^2*(a^2+2*a*b+3*b^2)/(a^4*b^3) - 3*((b-a)-d/a)/a^4 by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ (b-a)^2*(a^2+2*a*b+3*b^2)/(a^4*b^3) by positivity),
    abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 3 by norm_num),
    abs_of_pos (show 0 < a^4 by positivity)]
  calc
    _ ≤ u^2 * (11*b^2)/(a^4*b^3) + 3*(u^2/(2*a))/a^4 := by gcongr
    _ = 11*u^2/(a^4*b) + 3*(u^2/(2*a))/a^4 := by field_simp
    _ ≤ 11*u^2/(a^4*(a/2)) + 3*(u^2/(2*a))/a^4 := by gcongr; linarith
    _ = 47/2*u^2/a^5 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

end Radial
end TruthMines.FiveBody

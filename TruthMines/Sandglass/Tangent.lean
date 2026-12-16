module

public import TruthMines.Sandglass.Law

/-!
# A quadratic remainder in the entropy tangent bound

The log inequality applied to square roots lower bounds the binary
relative entropy by the squared Hellinger distance (without the factor
1/2). Cauchy–Schwarz then gives a squared probability difference.
Keeping this remainder allows us to treat unequal marginals.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

private theorem log_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y - x * log x ≤ 2 * √x * √y - 2 * x := by
  rcases hx.eq_or_lt with he|hx
  · simp [← he]
  have h := log_le_sub_one_of_pos (div_pos (sqrt_pos_of_pos hy) (sqrt_pos_of_pos hx))
  rw [log_div (by positivity) (by positivity),log_sqrt hy.le,log_sqrt hx.le] at h
  have hh := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul,sub_mul,one_mul,show √y / √x * x = √x * √y by
    conv_lhs => rhs; rw [← sq_sqrt hx.le]
    field_simp] at hh
  linarith

private theorem root_distance {a b c d : ℝ} (h : a^2 + b^2 = 1) (k : c^2 + d^2 = 1) :
    (a^2 - c^2)^2 ≤ 2 - 2*a*c - 2*b*d := by
  have hcross : 2*(a^2-c^2) = (a-c)*(a+c) + (b-d)*(-(b+d)) := by linear_combination h-k
  have hd : (a-c)^2+(b-d)^2 = 2-2*a*c-2*b*d := by linear_combination h+k
  have hs : (a+c)^2+(b+d)^2 ≤ 4 := by
    linarith only [h,k,sq_nonneg (a-c),sq_nonneg (b-d)]
  have he : (2*(a^2-c^2))^2 ≤ ((a-c)^2+(b-d)^2) * ((a+c)^2+(b+d)^2) := by
    rw [hcross]
    linarith only [sq_nonneg ((a-c)*(b+d)+(b-d)*(a+c))]
  have hh := he.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [hd] at hh
  linarith only [hh]

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1) :
    binEntropy x ≤ (1-x) * (-log (1-y)) + x * (-log y) - (x-y)^2 := by
  have hx1 := sub_nonneg.mpr hx'
  have hy1 := sub_pos.mpr hy'
  have hd := root_distance (a := √x) (b := √(1-x)) (c := √y) (d := √(1-y))
    (by rw [sq_sqrt hx,sq_sqrt hx1]; ring) (by rw [sq_sqrt hy.le,sq_sqrt hy1.le]; ring)
  rw [sq_sqrt hx,sq_sqrt hy.le] at hd
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  linarith only [hd,log_root hx hy,log_root hx1 hy1]

end TruthMines.Sandglass

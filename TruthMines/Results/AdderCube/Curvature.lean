module

public import TruthMines.Results.AdderCube.Moments

/-!
# Interpolating the curvature between adjacent even powers
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open AdderSquare (sym)

private theorem exp_bound {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hu : s ≤ 1) (x : ℝ) :
    |x|^(p+2*s) ≤ (1-s)*|x|^p+s*|x|^(p+2) := by
  rcases hs.eq_or_lt with he|hl
  · simp [← he]
  by_cases hx : x = 0
  · subst x
    rw [abs_zero, zero_rpow (by linarith : p+2*s ≠ 0)]
    have := sub_nonneg.mpr hu
    positivity
  have hh := convexOn_exp.2 (Set.mem_univ (log |x| *p)) (Set.mem_univ (log |x| *(p+2)))
    (sub_nonneg.mpr hu) hs (by ring)
  simp only [smul_eq_mul] at hh
  rw [rpow_def_of_pos (abs_pos.mpr hx), rpow_def_of_pos (abs_pos.mpr hx),
    rpow_def_of_pos (abs_pos.mpr hx)]
  convert hh using 2
  ring

private theorem sym_bound {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hu : s ≤ 1) (x y : ℝ) :
    sym (p+2*s) x y ≤ (1-s)*sym p x y + s*sym (p+2) x y := by
  unfold sym
  linarith only [exp_bound hp hs hu (x+y), exp_bound hp hs hu (x-y)]

theorem sym_mul {c : ℝ} (hc : 0 ≤ c) (p x y : ℝ) :
    sym p (c*x) (c*y) = c^p*sym p x y := by
  rw [sym, sym, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hc,
    mul_rpow hc (abs_nonneg _), mul_rpow hc (abs_nonneg _)]
  ring

namespace Index

variable (v : Index)

def curve (p x y : ℝ) :=
  v.outer*v.extreme^2*sym p x (v.extreme*y) +
    (1-v.outer)*v.radius^2*sym p x (v.radius*y)

theorem interpolate {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hu : s ≤ 1) (x y : ℝ) :
    v.curve (p+2*s) x y ≤ (1-s)*v.curve p x y+s*v.curve (p+2) x y := by
  unfold curve
  linarith only [mul_le_mul_of_nonneg_left (sym_bound hp hs hu x (v.extreme*y))
      (mul_nonneg v.outer_pos.le (sq_nonneg v.extreme)),
    mul_le_mul_of_nonneg_left (sym_bound hp hs hu x (v.radius*y))
      (mul_nonneg (by linarith [v.outer_le] : 0 ≤ 1-v.outer) (sq_nonneg v.radius))]

theorem curve_mul {c : ℝ} (hc : 0 ≤ c) (p x y : ℝ) :
    v.curve p (c*x) (c*y) = c^p * v.curve p x y := by
  rw [curve, curve, mul_left_comm v.extreme c, mul_left_comm v.radius c,
    sym_mul hc, sym_mul hc]
  ring

theorem curve_zero (x y : ℝ) :
    v.curve 0 x y = v.moment 1 := by
  simp [curve, moment, sym]

theorem curve_two (x y : ℝ) :
    v.curve 2 x y = v.moment 1*x^2 + v.moment 2*y^2 := by
  norm_num [curve, moment, sym, sq_abs]
  ring

theorem curve_four (x y : ℝ) :
    v.curve 4 x y =
      v.moment 1*x^4 + 6*v.moment 2*x^2*y^2 + v.moment 3*y^4 := by
  have h (z : ℝ) : |z|^4 = z^4 := (Even.pow_abs (by decide : Even 4)) z
  norm_num [curve, moment, sym, h]
  ring

theorem curve_six (x y : ℝ) :
    v.curve 6 x y = v.moment 1*x^6 + 15*v.moment 2*x^4*y^2 +
      15*v.moment 3*x^2*y^4 + v.moment 4*y^6 := by
  have h (z : ℝ) : |z|^6 = z^6 := (Even.pow_abs (by decide : Even 6)) z
  norm_num [curve, moment, sym, h]
  ring

end Index

end TruthMines.Results.AdderCube

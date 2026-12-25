module

public import TruthMines.Results.Autoconvolution.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

variable {y b : ℝ}

/-- The tangent estimate includes x = 0. -/
lemma tangent (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ p + p * x ^ (p-1) * (y-x) ≤ y ^ p := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    simp [Real.zero_rpow (show p ≠ 0 by linarith), Real.zero_rpow (show p-1 ≠ 0 by linarith),
      Real.rpow_nonneg hy]
  have hs : -1 ≤ (y-x)/x := (le_div_iff₀ hx).mpr (by linarith)
  have hc : 0 ≤ 1 + (y-x)/x := by linarith
  calc
    _ = x ^ p * (1 + p * ((y-x)/x)) := by
      rw [Real.rpow_sub_one hx.ne']
      field_simp
    _ ≤ x ^ p * (1 + (y-x)/x)^p :=
      mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add hs hp.le)
        (Real.rpow_nonneg hx.le _)
    _ = y ^ p := by
      rw [← Real.mul_rpow hx.le hc]
      congr 1
      field_simp
      ring

private lemma slope_mul (hp : 2 < p) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    (y ^ (p-1) - x ^ (p-1)) * (y-x) ≤ (p-1) * b ^ (p-2) * (y-x)^2 := by
  have t := tangent (p := p-1) (by linarith) (hx.trans hxy) hx
  rw [show p-1-1 = p-2 by ring] at t
  have u : y ^ (p-1) - x ^ (p-1) ≤ (p-1) * y ^ (p-2) * (y-x) := by linarith
  calc
    _ ≤ (p-1) * y ^ (p-2) * (y-x) * (y-x) :=
      mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hxy)
    _ = (p-1) * y ^ (p-2) * (y-x)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hx.trans hxy) hy (by linarith)) (by linarith)) (sq_nonneg _)

/-- Reverse the tangent inequality, then use it once more for exponent p−1. -/
lemma upper_quad (hp : 2 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxb : x ≤ b) (hyb : y ≤ b) :
    y ^ p ≤ x ^ p + p * x ^ (p-1) * (y-x) + p * (p-1) * b ^ (p-2) * (y-x)^2 := by
  have h : (y ^ (p-1) - x ^ (p-1)) * (y-x) ≤ (p-1) * b ^ (p-2) * (y-x)^2 := by
    rcases le_total x y with h | h
    · exact slope_mul hp hx h hyb
    · linarith only [slope_mul hp hy h hxb]
  linarith only [tangent (p := p) (by linarith) hy hx, mul_le_mul_of_nonneg_left h
    (show 0 ≤ p by linarith)]

lemma rp_step (hp : 1 < p) (hx : 0 ≤ x) : x ^ (p-1) * x = x ^ p := by
  rcases hx.eq_or_lt with he|hx
  · subst x
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  rw [Real.rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']

lemma rp_two (hp : 2 < p) (hx : 0 ≤ x) : x ^ (p-2) * x ^ 2 = x ^ p := by
  rw [show p-2 = p-1-1 by ring, pow_two, ← mul_assoc, rp_step (by linarith) hx,
    rp_step (by linarith) hx]

end TruthMines.Results.Autoconvolution

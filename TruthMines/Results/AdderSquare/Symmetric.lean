module

public import TruthMines.Results.AdderSquare.Rational
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Bounds on a symmetric two-point power mean
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

def avg (q z : ℝ) : ℝ := ((1+z)^q + (1-z)^q)/2

def grad (q z : ℝ) : ℝ := q * ((1+z)^(q-1) - (1-z)^(q-1))/2

variable {q d z : ℝ}

theorem avg_pos (q : ℝ) (hz : 0 ≤ z) (hu : z < 1) : 0 < avg q z := by
  have := sub_pos.mpr hu
  unfold avg
  positivity

theorem diff_avg (q : ℝ) (hz : 0 ≤ z) (hu : z < 1) :
    HasDerivAt (avg q) (grad q z) z := by
  convert ((((hasDerivAt_id' z).const_add 1).rpow_const (p := q) (.inl (by positivity))).add
    (((hasDerivAt_id' z).const_sub 1).rpow_const (p := q)
      (.inl (sub_pos.mpr hu).ne'))).div_const 2 using 1
  · rfl
  unfold grad
  ring

theorem diff_grad (q : ℝ) (hz : 0 ≤ z) (hu : z < 1) :
    HasDerivAt (grad q) (q * (q-1) * avg (q-2) z) z := by
  convert (((((hasDerivAt_id' z).const_add 1).rpow_const (p := q-1) (.inl (by positivity))).sub
    (((hasDerivAt_id' z).const_sub 1).rpow_const (p := q-1)
      (.inl (sub_pos.mpr hu).ne'))).const_mul q).div_const 2 using 1
  · rfl
  unfold avg
  rw [show q-1-1 = q-2 by ring]
  ring

private def adj (q d z : ℝ) := avg q z ^ d - d * q * (q-1) / 2 * z^2

private def adjGrad (q d z : ℝ) :=
  grad q z * d * avg q z ^ (d-1) - d * q * (q-1) * z

private theorem diff_adj (q d : ℝ) (hz : 0 ≤ z) (hu : z < 1) :
    HasDerivAt (adj q d) (adjGrad q d z) z := by
  convert ((diff_avg q hz hu).rpow_const (p := d) (.inl (avg_pos q hz hu).ne')).sub
    (((hasDerivAt_id' z).pow 2).const_mul (d*q*(q-1)/2)) using 1
  · rfl
  unfold adjGrad
  norm_num
  ring

private def adjCurv (q d z : ℝ) :=
  (grad q z)^2 * d * (d-1) * avg q z ^ (d-2) +
  d * q * (q-1) * (avg (q-2) z * avg q z ^ (d-1) - 1)

private theorem diff_adjGrad (q d : ℝ) (hz : 0 ≤ z) (hu : z < 1) :
    HasDerivAt (adjGrad q d) (adjCurv q d z) z := by
  convert (((diff_grad q hz hu).mul_const d).mul
    ((diff_avg q hz hu).rpow_const (p := d-1) (.inl (avg_pos q hz hu).ne'))).sub
    ((hasDerivAt_id' z).const_mul (d*q*(q-1))) using 1
  · rfl
  unfold adjCurv
  rw [show d-1-1 = d-2 by ring]
  ring

/-- A common second derivative argument for the quadratic and Bonami bounds. -/
theorem avg_bound (hq : 2 ≤ q) (hd : 0 < d) (hle : d ≤ 1)
    (h : ∀ x : ℝ, 0 ≤ x → x < 1 → avg (q-2) x ≤ avg q x ^ (1-d))
    (hz : 0 ≤ z) (hu : z ≤ 1) :
    avg q z ^ d ≤ 1 + d * q * (q-1) / 2 * z^2 := by
  have hc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (adj q d) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := adjGrad q d) (f'' := adjCurv q d)
    · have hq' : 0 ≤ q := by linarith
      unfold adj avg
      apply Continuous.continuousOn
      fun_prop
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      exact (diff_adj q d hx.1.le hx.2).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      exact (diff_adjGrad q d hx.1.le hx.2).hasDerivWithinAt
    intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    have hp := avg_pos q hx.1.le hx.2
    have hq' : 0 < q := by linarith
    have hmul := mul_le_mul_of_nonneg_right (h x hx.1.le hx.2)
      (rpow_nonneg hp.le (d-1))
    rw [← rpow_add hp, show 1-d+(d-1) = 0 by ring, rpow_zero] at hmul
    exact add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr hle)) (by positivity))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (by linarith))
        (sub_nonpos.mpr hmul))
  rcases hz.eq_or_lt with he|hp
  · norm_num [← he, avg]
  have hs := hc.slope_le_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ ⟨hz,hu⟩ hp
    (diff_adj q d le_rfl zero_lt_one)
  have he : adj q d 0 = 1 := by norm_num [adj, avg]
  have he' : adjGrad q d 0 = 0 := by simp [adjGrad, grad]
  rw [slope_def_field, he, he', div_le_iff₀ (sub_pos.mpr hp), adj] at hs
  linarith

end TruthMines.Results.AdderSquare

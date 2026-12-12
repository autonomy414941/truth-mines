import TruthMines.UnitDistanceDensity5D.BesselDualBarrier
import Mathlib.Analysis.Convex.Deriv

/-!
# Scalar estimates for the five-dimensional hypermetric certificate

We use the continuous part of the correlation, including at the origin. Its alternating
Taylor sums give rational bounds at the grid nodes. Between nodes we control the curvature
as a function of squared distance using the integral for the seven-dimensional profile.
-/

namespace TruthMines.UnitDistanceDensity5D.Hypermetric

noncomputable section

open Finset

def smooth (r : ℝ) : ℝ := dualWeightZero + dualWeightShell * omega5 (besselRoot5D * r)

theorem shell_bounds :
    490124 / 10^6 < dualWeightShell ∧ dualWeightShell < 490126 / 10^6 := by
  have hy := besselRoot5D_pos
  have hl : (57634591968 / 10000000000 : ℝ)^2 < besselRoot5D ^ 2 :=
    sq_lt_sq' (by linarith) besselRoot5D_gt_rat
  have hu : besselRoot5D ^ 2 < (57634591970 / 10000000000 : ℝ)^2 :=
    sq_lt_sq' (by linarith) besselRoot5D_lt_rat
  have ⟨cl, cu⟩ := cos_besselRoot5D_bounds
  unfold dualWeightShell
  rw [lt_div_iff₀ besselDualDen_pos, div_lt_iff₀ besselDualDen_pos]
  unfold besselDualDen
  constructor <;> nlinarith

theorem inf_lower : 4675 / 10000 < dualWeightInf := by
  have hz : dualWeightZero < 423 / 10000 := lt_trans besselDualOpt_lt_rat (by norm_num)
  linarith [dualWeights_sum_eq_one, shell_bounds.2]

private def cosSum (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, (-1 : ℝ)^k * x^(2*k) / (Nat.factorial (2*k) : ℝ)

private def sinSum (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, (-1 : ℝ)^k * x^(2*k+1) / (Nat.factorial (2*k+1) : ℝ)

private def primitive (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, (-1 : ℝ)^k * x^(2*k+3) /
    ((Nat.factorial (2*k+1) : ℝ) * (2*(k : ℝ)+3))

private theorem sinSum_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (sinSum n) (cosSum n x) x := by
  unfold sinSum cosSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := ((hasDerivAt_pow (2*k+1) x).const_mul ((-1 : ℝ)^k)).div_const
    (Nat.factorial (2*k+1) : ℝ)
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul] at h
  convert h using 1
  · simp [Nat.factorial_succ]
  · have hp : (0 : ℝ) < ↑(2*k+1 : ℕ) := by positivity
    field_simp

private theorem cosSum_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (cosSum (n+1)) (-sinSum n x) x := by
  have he : cosSum (n+1) = fun t => 1 + ∑ k ∈ range n,
      (-1 : ℝ)^(k+1) * t^(2*k+1+1) / (Nat.factorial (2*k+1+1) : ℝ) := by
    funext t
    rw [cosSum, sum_range_succ', add_comm]
    simp [show ∀ k : ℕ, 2*(k+1) = 2*k+1+1 by intro k; omega]
  rw [he, sinSum, ← sum_neg_distrib]
  apply HasDerivAt.const_add
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := ((hasDerivAt_pow (2*k+1+1) x).const_mul ((-1 : ℝ)^(k+1))).div_const
    (Nat.factorial (2*k+1+1) : ℝ)
  rw [Nat.add_sub_cancel] at h
  convert h using 1
  rw [Nat.factorial_succ (2*k+1), Nat.cast_mul, pow_succ]
  have hp : (0 : ℝ) < ↑(2*k+1+1 : ℕ) := by positivity
  field_simp
  ring

private theorem primitive_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive n) (x * sinSum n x) x := by
  rw [sinSum, mul_sum]
  unfold primitive
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := ((hasDerivAt_pow (2*k+3) x).const_mul ((-1 : ℝ)^k)).div_const
    ((Nat.factorial (2*k+1) : ℝ) * (2*(k : ℝ)+3))
  convert h using 1
  rw [show 2*k+3-1 = 2*k+1+1 by omega, pow_succ x]
  push_cast
  field_simp
  ring

private theorem from_zero {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (h0 : f 0 = 0) (hg : ∀ t, 0 ≤ t → 0 ≤ g t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).hasDerivWithinAt) (fun t ht => hg t (interior_subset ht))
  simpa only [h0] using hm (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hx hx

private theorem sin_bound (n : ℕ) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ)^(n+1) * (Real.sin x - sinSum (n+1) x) := by
  induction n with
  | zero =>
    intro x hx
    simpa [sinSum] using Real.sin_le hx
  | succ n ih =>
    have hc : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ)^(n+2) * (Real.cos x - cosSum (n+2) x) := by
      intro x hx
      refine from_zero (f := fun t => (-1 : ℝ)^(n+2) * (Real.cos t - cosSum (n+2) t))
        (g := fun t => (-1 : ℝ)^(n+1) * (Real.sin t - sinSum (n+1) t)) ?_ ?_ ih hx
      · intro t
        convert ((Real.hasDerivAt_cos t).sub (cosSum_deriv (n+1) t)).const_mul
          ((-1 : ℝ)^(n+2)) using 1
        rw [pow_succ (-1 : ℝ) (n+1)]
        ring
      · simp [cosSum, sum_range_succ']
    intro x hx
    exact from_zero (fun t => ((Real.hasDerivAt_sin t).sub (sinSum_deriv (n+2) t)).const_mul
      ((-1 : ℝ)^(n+2))) (by simp [sinSum]) hc hx

def series (n : ℕ) (z : ℝ) :=
  ∑ k ∈ range n, (-1 : ℝ)^k * 3 * z^k /
    ((Nat.factorial (2*k+1) : ℝ) * (2*(k : ℝ)+3))

theorem series_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ)^(n+1) * (omega5 x - series (n+1) (x^2)) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [series, sum_range_succ']
  have hb : 0 ≤ (-1 : ℝ)^(n+1) *
      (Real.sin x - x * Real.cos x - primitive (n+1) x) := by
    refine from_zero (fun t => ((hasDerivAt_sin_sub_mul_cos t).sub
      (primitive_deriv (n+1) t)).const_mul ((-1 : ℝ)^(n+1)))
      (by simp [primitive]) ?_ hx.le
    intro t ht
    simpa only [mul_sub, mul_left_comm, mul_assoc, mul_comm] using
      mul_nonneg ht (sin_bound n t ht)
  have he : series (n+1) (x^2) = 3 * primitive (n+1) x / x^3 := by
    rw [series, primitive, mul_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [← pow_mul, pow_add]
    field_simp
  rw [omega5_of_ne_zero hx.ne', he, ← sub_div, ← mul_sub]
  rw [← mul_div_assoc]
  exact div_nonneg (by linarith only [hb]) (by positivity)

private theorem omega7_diff {x y : ℝ} (h : x^2 ≤ y^2) :
    omega7 x - omega7 y ≤ (y^2 - x^2) / 14 := by
  have hp : (∫ u in (-1 : ℝ)..1, (1-u^2)^2 * ((y^2-x^2)*u^2/2)) =
      (y^2-x^2) * (8/105) := by
    have hd : ∀ t : ℝ, HasDerivAt
        (fun u : ℝ => (y^2-x^2)/2 * (u^3/3 - 2*(u^5/5) + u^7/7))
        ((1-t^2)^2 * ((y^2-x^2)*t^2/2)) t := by
      intro t
      convert (((((hasDerivAt_pow 3 t).div_const 3).sub
        (((hasDerivAt_pow 5 t).div_const 5).const_mul 2)).add
        ((hasDerivAt_pow 7 t).div_const 7)).const_mul ((y^2-x^2)/2)) using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    ring
  rw [omega7_eq_integral, omega7_eq_integral, ← mul_sub,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine le_trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (g := fun u => (1-u^2)^2 * ((y^2-x^2)*u^2/2))
    (by norm_num : (-1 : ℝ) ≤ 1) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_)
      (by norm_num : (0 : ℝ) ≤ 15/16)) ?_
  · intro u _
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Real.cos_sub_cos]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _))
      Real.abs_sin_le_abs (abs_nonneg _) (by positivity)).trans ?_
    rw [← abs_mul, ← abs_mul, show -2 * ((x*u+y*u)/2) * ((x*u-y*u)/2) =
      (y^2-x^2)*u^2/2 by ring, abs_of_nonneg (by have := sub_nonneg.mpr h; positivity)]
  · rw [hp]
    linarith

def value (z : ℝ) : ℝ := smooth (Real.sqrt z)

theorem value_concave : ConcaveOn ℝ (Set.Ici 0) (fun z => value z - 2*z^2) := by
  let f := fun z => value z - 2*z^2
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt f (-(dualWeightShell * besselRoot5D^2 / 10) *
        omega7 (besselRoot5D * Real.sqrt z) - 4*z) z := by
    have hy := besselRoot5D_pos
    have hs := Real.sqrt_pos.mpr hz
    have h := (hasDerivAt_omega5_omega7 (mul_pos hy hs).ne').comp z
      ((Real.hasDerivAt_sqrt hz.ne').const_mul besselRoot5D)
    convert (((h.const_mul dualWeightShell).const_add dualWeightZero).sub
      ((hasDerivAt_pow 2 z).const_mul 2)) using 1
    · rfl
    norm_num
    field_simp
    ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _) ?_ ?_ ?_
  · unfold value smooth
    exact ((continuous_const.add (continuous_const.mul
      (continuous_omega5.comp (continuous_const.mul Real.continuous_sqrt)))).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
  · rw [interior_Ici]
    exact fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    change deriv f y ≤ deriv f x
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have h := omega7_diff (x := besselRoot5D * Real.sqrt x)
      (y := besselRoot5D * Real.sqrt y) (by
        rw [mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
        gcongr)
    rw [mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at h
    have hroot : besselRoot5D^2 < 167/5 := by
      have hh := sq_lt_sq' (show -(57634591970 / 10000000000 : ℝ) < besselRoot5D by
        linarith [besselRoot5D_pos]) besselRoot5D_lt_rat
      linarith
    have hw := dualWeightShell_pos
    have ht : dualWeightShell * besselRoot5D^2 * besselRoot5D^2 ≤ 560 :=
      (mul_le_mul (mul_le_mul shell_bounds.2.le hroot.le (by positivity) (by norm_num))
        hroot.le (by positivity) (by norm_num)).trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ dualWeightShell * besselRoot5D^2 by
      positivity), mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hxy)]

theorem tail {r : ℝ} (hr : 9/5 ≤ r) : 26/1000 ≤ smooth r ∧ smooth r ≤ 58/1000 := by
  let x := besselRoot5D * r
  have hx : 103/10 ≤ x := by
    dsimp [x]
    nlinarith [besselRoot5D_gt_rat]
  have hx0 : 0 < x := by linarith
  have h : |omega5 x| ≤ 32/1000 := by
    refine (abs_omega5_le_tail hx0).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x + 5))]
  have hl : 42234/10^6 < dualWeightZero := lt_trans (by norm_num) besselDualOpt_gt_rat
  have hu : dualWeightZero < 42235/10^6 := lt_trans besselDualOpt_lt_rat (by norm_num)
  have he := mul_le_mul shell_bounds.2.le h (abs_nonneg _) (by norm_num)
  rw [← abs_of_pos dualWeightShell_pos, ← abs_mul, abs_le] at he
  change _ ≤ dualWeightZero + dualWeightShell * omega5 x ∧
    dualWeightZero + dualWeightShell * omega5 x ≤ _
  constructor <;> linarith

theorem tail_upper {r : ℝ} (hr : 2 ≤ r) : smooth r ≤ 56/1000 := by
  let x := besselRoot5D * r
  have hx : 23/2 ≤ x := by dsimp [x]; nlinarith [besselRoot5D_gt_rat]
  have hx0 : 0 < x := by linarith
  have h : |omega5 x| ≤ 27/1000 := by
    refine (abs_omega5_le_tail hx0).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x + 5))]
  have hu : dualWeightZero < 42235/10^6 := lt_trans besselDualOpt_lt_rat (by norm_num)
  have he := mul_le_mul shell_bounds.2.le h (abs_nonneg _) (by norm_num)
  rw [← abs_of_pos dualWeightShell_pos, ← abs_mul, abs_le] at he
  change dualWeightZero + dualWeightShell * omega5 x ≤ _
  linarith

end

end TruthMines.UnitDistanceDensity5D.Hypermetric

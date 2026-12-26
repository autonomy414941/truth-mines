module

public import TruthMines.Results.AdderSquare.TwoPoint

/-!
# Averaging two independent signs
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

variable {m q x y d : ℝ}

theorem sq_power (q x : ℝ) : (x^2) ^ (q/2) = |x|^q := by
  rw [← sq_abs, ← rpow_two, ← rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem shift_mean (hm : 1 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) :
    (((x+d)^m + (y+d)^m)/2) ^ m⁻¹ ≤ ((x^m + y^m)/2) ^ m⁻¹ + d := by
  have hh := Real.Lp_add_le_of_nonneg (univ : Finset Bool) (f := fun b ↦ if b then x else y)
    (g := fun _ ↦ d) hm (by intro i _; split <;> assumption) (fun _ _ ↦ hd)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_div] at hh
  have ht := mul_le_mul_of_nonneg_right hh
    (rpow_nonneg (show 0 ≤ (2:ℝ)⁻¹ by positivity) m⁻¹)
  have he : (d^m+d^m)^m⁻¹ * ((2:ℝ)⁻¹)^m⁻¹ = d := by
    rw [← mul_rpow (by positivity) (by positivity), show (d^m+d^m)*(2:ℝ)⁻¹ = d^m by ring,
      rpow_rpow_inv hd (by linarith)]
  rw [add_mul, he] at ht
  rwa [div_eq_mul_inv, div_eq_mul_inv, mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity)]

private theorem single (hq : 2 ≤ q) (x y : ℝ) :
    sym q x y ≤ (x^2 + (q-1)*y^2) ^ (q/2) := by
  have hp : 0 < q := by linarith
  have hr : 0 ≤ q-1 := by linarith
  rw [← rpow_inv_le_iff_of_pos (sym_nonneg ..) (by positivity) (by positivity), inv_div]
  exact bonami hq x y

theorem two_signs (hq : 2 ≤ q) (x y : ℝ) :
    (|x|^q + sym q x (2*y)) / 2 ≤ (x^2 + 2*(q-1)*y^2) ^ (q/2) := by
  let d := (q-1)*y^2
  have hp : 0 < q := by linarith
  have hd : 0 ≤ d := mul_nonneg (by linarith) (sq_nonneg _)
  have hm : 1 ≤ q/2 := by linarith
  have h := shift_mean hm (sq_nonneg (x+y)) (sq_nonneg (x-y)) hd
  rw [sq_power q (x+y), sq_power q (x-y), inv_div] at h
  have he : (|x|^q + sym q x (2*y)) / 2 = (sym q (x+y) y + sym q (x-y) y)/2 := by
    simp only [sym, show x+y+y = x+2*y by ring, show x-y-y = x-2*y by ring,
      add_sub_cancel_right, sub_add_cancel]
    ring
  rw [he]
  refine (div_le_div_of_nonneg_right (add_le_add (single hq (x+y) y) (single hq (x-y) y))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hb : 0 ≤ q - 1 := by linarith
  rw [← rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), inv_div]
  refine h.trans ((add_le_add_left (bonami hq x y) d).trans_eq ?_)
  unfold d
  ring

namespace Param

private theorem scale (v : Param) (hq : 3 ≤ v.q) : (v.q-1)*v.r^2 ≤ 2 := by
  have hu : 2*v.b ≤ 1 := by
    nlinarith [v.q_sub, mul_nonneg (sub_nonneg.mpr hq) v.pos.le]
  have h0 := v.pos
  have ht := convexOn_exp.2 (Set.mem_univ (log 2)) (Set.mem_univ 0)
    (show 0 ≤ 2*v.b by positivity) (sub_nonneg.mpr hu) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, exp_zero,
    exp_log (by norm_num)] at ht
  have he : v.r ^ 2 ≤ 2 * v.b := by
    rw [v.r_sq, t, ← rpow_mul_natCast (by norm_num), rpow_def_of_pos (by norm_num),
      show log 2 * (v.b * ((2:ℕ):ℝ)) = 2*v.b*log 2 by norm_num; ring]
    linarith
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ v.q-1 by linarith), v.q_sub]

/-- At larger exponents the three-point law is controlled by a sum of two signs. -/
theorem large (v : Param) (hq : 3 ≤ v.q) (x y : ℝ) :
    v.t * |x| ^ v.q + sym v.q x (v.r*y) ≤
      (v.t+1) * (x^2+y^2) ^ (v.q/2) := by
  have hp := v.q_pos
  have hb := two_signs v.q_ge x (v.r*y/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hb
  have hh : x^2 + 2*(v.q-1)*(v.r*y/2)^2 ≤ x^2+y^2 := by
    linarith only [mul_le_mul_of_nonneg_right (v.scale hq) (sq_nonneg y)]
  have hn : 0 ≤ v.q-1 := by linarith
  have ht := hb.trans (rpow_le_rpow (by positivity) hh (by positivity))
  have hs : |x|^v.q ≤ (x^2+y^2)^(v.q/2) := by
    rw [← sq_power]
    exact rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  linarith only [ht, mul_le_mul_of_nonneg_left hs (sub_pos.mpr v.t_gt).le]

end Param

end TruthMines.Results.AdderSquare

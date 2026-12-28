/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Renewal
public import TruthMines.Results.NonOverlappingCodes.SecondOrder.LogWindow

/-!
# The scale for the lower bound

The first k gaps are exact. At the opposite end, starting at
distance k from the target, the fourth power of the geometric
tail already suffices to make the total error quadratic in 1/n.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {q k n m : ℕ} {t d : ℝ}

structure Window (q n k : ℕ) (t d : ℝ) : Prop where
  alphabet : 2 ≤ q
  length : 1024 ≤ n
  room : 5*(k+1)+1 ≤ n
  lower : 4*q^k ≤ n
  upper : n ≤ 4*q^(k+1)
  unit : n*d = 1
  scale : q*t = 1+d

namespace Window
variable (w : Window q n k t d)
include w

lemma n_large : (1024:ℝ) ≤ n := by exact_mod_cast w.length
lemma q_large : (2:ℝ) ≤ q := by exact_mod_cast w.alphabet
lemma d_pos : 0 < d := pos_of_mul_pos_right (by rw [w.unit]; norm_num) (by positivity)
lemma d_small : d ≤ 1/1024 := by nlinarith [w.n_large, w.d_pos, w.unit]
lemma t_pos : 0 < t := pos_of_mul_pos_right (by rw [w.scale]; linarith [w.d_pos]) (by positivity)
lemma t_small : t ≤ 2/3 := by nlinarith [w.t_pos, w.q_large, w.scale, w.d_small]

lemma approx : t ≤ 1/(q:ℝ)+d := by
  have hh : 0 < (q:ℝ) := by linarith [w.q_large]
  apply le_of_mul_le_mul_left _ hh
  rw [mul_add, mul_one_div, div_self hh.ne']
  nlinarith [w.scale, w.d_pos, w.q_large]

lemma large_power {i : ℕ} (hi : i ≤ k) : 4*d ≤ t^i := by
  have hu : 4*d ≤ t^k := by
    have hq : (4:ℝ)*q^k ≤ n := by exact_mod_cast w.lower
    apply le_of_mul_le_mul_left _ (pow_pos (show (0:ℝ)<q by linarith [w.q_large]) k)
    rw [← mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hq w.d_pos.le, w.unit,
      one_le_pow₀ (show 1 ≤ q*t by linarith [w.d_pos, w.scale]) (n := k)]
  exact hu.trans (pow_le_pow_of_le_one w.t_pos.le (by linarith [w.t_small]) hi)

lemma small_power : t^(k+1) ≤ 8*d := by
  have hk : 2*((k:ℝ)+1) ≤ n := by
    exact_mod_cast (show 2*(k+1) ≤ n by have := w.room; omega)
  have he : (1/2:ℝ) ≤ (1-d)^(k+1) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [w.d_small] : -2 ≤ -d) _)
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk w.d_pos.le, w.unit]
  have hv : (1+d)^(k+1) ≤ 2 := by
    have hh := one_le_pow₀ (show 1 ≤ 1+d by linarith [w.d_pos]) (n := k+1)
    have hl := mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ (1+d)^(k+1))
    rw [← mul_pow] at hl
    have hu : ((1-d)*(1+d))^(k+1) ≤ 1 := pow_le_one₀
      (mul_nonneg (by linarith [w.d_small]) (by linarith [w.d_pos])) (by nlinarith [sq_nonneg d])
    linarith
  have hq : (n:ℝ) ≤ 4*q^(k+1) := by exact_mod_cast w.upper
  rw [← w.scale, mul_pow] at hv
  apply le_of_mul_le_mul_left _ (by linarith [w.n_large] : (0:ℝ)<n)
  linarith only [w.unit, hv, mul_le_mul_of_nonneg_right hq (pow_pos w.t_pos (k+1)).le]

lemma negligible (hm : n-k ≤ m) (hmn : m ≤ n) : (m:ℝ)*t^m ≤ 4*d^2 := by
  have hh : 4*(k+1) ≤ m := by have := w.room; omega
  have hu : t^m ≤ (8*d)^4 := by
    refine le_trans (pow_le_pow_of_le_one w.t_pos.le (by linarith [w.t_small]) hh) ?_
    rw [mul_comm 4, pow_mul]
    exact pow_le_pow_left₀ (pow_pos w.t_pos _).le w.small_power _
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  refine (mul_le_mul hm' hu (pow_pos w.t_pos _).le (by positivity)).trans ?_
  linarith only [congrArg (fun x => x*d^3) w.unit, mul_le_mul_of_nonneg_right w.d_small (sq_nonneg d)]

lemma scale_power : (q*t)^n ≤ Real.exp 1 := by
  rw [w.scale]
  calc
    _ ≤ (Real.exp d)^n := pow_le_pow_left₀ (by linarith [w.d_pos]) (by linarith [Real.add_one_le_exp d]) _
    _ = _ := by rw [← Real.exp_nat_mul, w.unit]

end Window

end

end TruthMines.NonOverlappingCodes.SecondOrder

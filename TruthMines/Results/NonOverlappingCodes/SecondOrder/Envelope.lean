/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.LogWindow

/-!
# Optimizing the scaled upper bound

The linear term k*d is included in (1+d)^k before optimizing.
This keeps the exact logarithmic coefficient. Three copies of
Bernoulli's inequality absorb every higher-order error term.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {n k : ℕ} {a d E L : ℝ}

private lemma cubic (hn : 1024 ≤ n) (hd : 0 ≤ d) :
    (1+(n:ℝ)*d/4)^3 ≤ (1+d)^n := by
  have hh : (n:ℝ) ≤ 4*((n/3:ℕ):ℝ) := by exact_mod_cast (show n ≤ 4*(n/3) by omega)
  have he : 1+(n:ℝ)*d/4 ≤ (1+d)^(n/3) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ d) _)
    linarith [mul_le_mul_of_nonneg_right hh hd]
  refine le_trans (pow_le_pow_left₀ (by positivity) he 3) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)

private lemma remainder (hn : 1024 ≤ n) (hd : 0 ≤ d) (hk : 2*(k+10)^2 ≤ n)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (he : 0 ≤ E) (he' : E ≤ (k+10:ℝ)*d + 1/n) :
    (n:ℝ)^2 * ((a+d+(a+E)*E)*d+d^2) ≤
      n^2 * (a*d*(1+d)^k) + 64*(1+d)^n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk' : 2*((k:ℝ)+10)^2 ≤ n := by exact_mod_cast hk
  have he1 : (n:ℝ)*E ≤ (k+10:ℝ)*(n*d)+1 := by
    have hh := mul_le_mul_of_nonneg_left he' (by linarith : 0 ≤ (n:ℝ))
    rw [mul_add, mul_one_div, div_self (by linarith)] at hh
    linarith
  have he2 : ((n:ℝ)*E)^2 ≤ n*(n*d)^2+2 := by
    refine (pow_le_pow_left₀ (by positivity) he1 2).trans ?_
    linarith only [sq_nonneg ((k+10:ℝ)*(n*d)-1),
      mul_le_mul_of_nonneg_right hk' (sq_nonneg (n*d))]
  have hl : (n:ℝ)^2*a*d*(1+E) ≤ n^2*a*d*(1+d)^k + 10*(n*d)^2 + n*d := by
    have h1 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ (n:ℝ)*a*d by positivity)
    have h2 := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ d) k)
      (show 0 ≤ (n:ℝ)^2*a*d by positivity)
    linarith only [h1,h2,mul_le_mul_of_nonneg_right ha1
      (show 0 ≤ 10*((n:ℝ)*d)^2 + n*d by positivity)]
  have hs : (n:ℝ)^2*E^2*d ≤ (n*d)^3 + 2*n*d := by
    linarith only [mul_le_mul_of_nonneg_right he2 hd, mul_le_mul_of_nonneg_right hn' hd]
  linarith only [hl, hs, cubic hn hd, show 0 ≤ (n:ℝ)*d by positivity]

/-- A scaled form of the elementary exponential envelope. -/
private lemma optimize (hd : 0 ≤ d) (m : ℕ) :
    m * d * Real.exp 1 ≤ (1+d)^(m+1) := by
  let x := d / (1+d)
  have hv : (1:ℝ) ≤ (1+d) * Real.exp (-x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (by positivity))
    unfold x
    field_simp
    linarith
  have hu : (m:ℝ)*x ≤ Real.exp (m*x-1) := by linarith [Real.add_one_le_exp (m*x-1)]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hu
  have ht := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+d by positivity)
  have he : x*(1+d) = d := div_mul_cancel₀ _ (by positivity)
  have hz : Real.exp (m*x) ≤ (1+d)^m := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at hv
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hv _
  rw [pow_succ]
  linarith only [ht, congrArg (fun w => (m:ℝ)*w*Real.exp 1) he,
    mul_le_mul_of_nonneg_right hz (show 0 ≤ 1+d by positivity)]

private lemma main_term (hd : 0 ≤ d) (hk : 2*(k+10)^2 ≤ n)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hl : (k:ℝ) ≤ L+1) :
    (n:ℝ)^2 * (a*d*(1+d)^k) ≤ (a/Real.exp 1 * (n+L)+4) * (1+d)^n := by
  let m := n-k-1
  have hk' : 2*((k:ℝ)+10)^2 ≤ n := by exact_mod_cast hk
  have hn : k+1 ≤ n := by nlinarith
  have he : m+1+k=n := by unfold m; omega
  have hm : (m:ℝ)+1+k=n := by exact_mod_cast he
  have hsq : (n:ℝ)^2 ≤ (n+(k:ℝ)+3)*m := by
    rw [show (m:ℝ)=n-(k:ℝ)-1 by linarith]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hr : a/Real.exp 1 ≤ 1 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 1]
  have ho : (m:ℝ)*d*(1+d)^k ≤ (1+d)^n/Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1), ← he, pow_add]
    linarith only [mul_le_mul_of_nonneg_right (optimize hd m)
      (show 0 ≤ (1+d)^k by positivity)]
  calc
    _ ≤ ((n:ℝ)+k+3)*m * (a*d*(1+d)^k) := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = ((n:ℝ)+k+3)*a * (m*d*(1+d)^k) := by ring
    _ ≤ ((n:ℝ)+k+3)*a * ((1+d)^n/Real.exp 1) :=
      mul_le_mul_of_nonneg_left ho (by positivity)
    _ = (a/Real.exp 1 * ((n:ℝ)+k+3))*(1+d)^n := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [hr, mul_le_mul_of_nonneg_left hl (show 0 ≤ a/Real.exp 1 by positivity)]

theorem envelope (hn : 1024 ≤ n) (hd : 0 ≤ d) (hk : 2*(k+10)^2 ≤ n)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hl : (k:ℝ) ≤ L+1) (he : 0 ≤ E)
    (he' : E ≤ (k+10:ℝ)*d + 1/n) :
    (n:ℝ)^2 * ((a+d+(a+E)*E)*d+d^2) ≤ (a/Real.exp 1 * (n+L)+68)*(1+d)^n := by
  linarith only [remainder hn hd hk ha ha1 he he', main_term hd hk ha ha1 hl]

end

end TruthMines.NonOverlappingCodes.SecondOrder

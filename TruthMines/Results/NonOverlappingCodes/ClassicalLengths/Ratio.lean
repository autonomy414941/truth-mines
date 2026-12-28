/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Extension

/-!
# A quadratic cost for changing the root

Split the odd exponent into two equal parts and a singleton.
Bernoulli on each half retains a quadratic term, which will
localize the competing scale to much better than relative 1/k.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

def ceiling (k : ℕ) (d : ℝ) : ℝ := 1/2 + (((k:ℝ)-1)/2+1/10^6)*d

def bench (k : ℕ) (d : ℝ) : ℝ := 1/2 + (((k:ℝ)-1)/2-1/10^6)*d

def goal (k : ℕ) (d : ℝ) : ℝ := ceiling k d - d/1000

def penalty (k : ℕ) (d : ℝ) : ℝ := 2000*((k:ℝ)+1)*d

namespace Root
variable (p : Root k n d t)
include p

lemma bench_bounds : 1/2 ≤ bench k d ∧ bench k d ≤ 1 := by
  unfold bench
  constructor <;> linarith only [p.kd,p.pos,mul_le_mul_of_nonneg_right p.toScale.k_big p.pos.le]

lemma count_lower : bench k d * d ≤ (comp k (n-k-1):ℝ)*t^n := by
  have := p.length.room
  rw [p.size_identity, mul_comm]
  exact mul_le_mul_of_nonneg_left (p.plateau (by omega)) p.pos.le

private lemma half_bound {b : ℝ} (hb : b*(1+d)=d) {x : ℝ} (hx : -1 ≤ x) :
    1+n*(b*x) + x^2/10 ≤ (1+b*x)^n := by
  let h := n/2
  have hh : (h:ℝ)+h+1=n := by exact_mod_cast p.length.odd
  have hb0 : 0 < b := pos_of_mul_pos_left (by rw [hb]; exact p.pos) (by linarith [p.pos])
  have hb1 : b ≤ d := by nlinarith [p.pos]
  have hbc : 0 < (h:ℝ)+1 := by positivity
  have hl : 2/5 ≤ h*b := by
    apply le_of_mul_le_mul_right _ (by linarith [p.pos] : 0 < 1+d)
    rw [mul_assoc, hb]
    linarith only [congrArg (fun w => w*d) hh, p.near.1, p.tiny]
  have hu : h*b ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg (α := ℝ) h),
      congrArg (fun w => w*d) hh, p.near.2, p.pos]
  have hs : 9/10 ≤ 1+b*x := by linarith [mul_le_mul_of_nonneg_left hx hb0.le,p.tiny]
  have hv : 0 ≤ 1 + h*(b*x) := by
    linarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ h*b)]
  have he := one_add_mul_le_pow (by linarith : -2 ≤ b*x) h
  have hw := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv he 2)
    (by linarith : 0 ≤ 1+b*x)
  rw [← pow_mul, ← pow_succ, show h*2+1=n by unfold h; have := p.length.odd; omega] at hw
  have hmain : 1/10 ≤ (h*b)^2*(1+b*x) := by
    have := mul_le_mul (pow_le_pow_left₀ (by norm_num) hl 2) hs (by norm_num)
      (sq_nonneg _)
    linarith
  linarith only [hw, mul_le_mul_of_nonneg_right hmain (sq_nonneg x),
    congrArg (fun w => w*(b*x)) hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sq_nonneg (b*x))]

lemma ratio {x : ℝ} (hx : -1 ≤ x) :
    1+x-penalty k d*|x|+x^2/10 ≤ ((1+d*(1+x))/(1+d))^n := by
  let b := d/(1+d)
  have he : b*(1+d) = d := div_mul_cancel₀ _ (by linarith [p.pos])
  have h0 : 0 ≤ 1-(n:ℝ)*b := by
    apply nonneg_of_mul_nonneg_left _ (by linarith [p.pos] : 0 < 1+d)
    rw [sub_mul, one_mul, mul_assoc, he]
    linarith [p.near.2, p.pos]
  have hp : 0 ≤ penalty k d := by have := p.pos; unfold penalty; positivity
  have h1 : 1-(n:ℝ)*b ≤ penalty k d := by
    apply le_of_mul_le_mul_right _ (by linarith [p.pos] : 0 < 1+d)
    rw [sub_mul, one_mul, mul_assoc, he]
    refine le_trans ?_ (le_mul_of_one_le_right hp (by linarith [p.pos] : 1 ≤ 1+d))
    unfold penalty
    linarith only [p.nd_lo, p.pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p.pos.le]
  have hr : (1+d*(1+x))/(1+d) = 1+b*x := by
    rw [div_eq_iff (by linarith [p.pos] : 1+d ≠ 0)]
    linarith only [congrArg (fun w => w*x) he]
  rw [hr]
  linarith only [p.half_bound he hx, mul_le_mul_of_nonneg_left (le_abs_self x) h0,
    mul_le_mul_of_nonneg_right h1 (abs_nonneg x)]

end Root

end

end TruthMines.NonOverlappingCodes.ClassicalLengths

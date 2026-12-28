/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Window

/-!
# A quadratic remainder at the maximizing scale

Bernoulli's inequality on each half of the exponent gives a
uniform penalty for using a scale away from the maximizer 1/k.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

/-- Ratio of the two exponential factors in the density comparison. -/
def ratio (k : ℕ) (d y : ℝ) := ((1+y)/(1+d))^(k+1)

lemma ratio_times (k : ℕ) (hd : 0 ≤ d) (y : ℝ) :
    ratio k d y * (1+d)^(k+1) = (1+y)^(k+1) := by
  rw [ratio,← mul_pow,div_mul_cancel₀ _ (by positivity)]

lemma ratio_pos (k : ℕ) (hd : 0 ≤ d) (hy : 0 ≤ y) : 0 < ratio k d y := by
  unfold ratio; positivity

private lemma half_power (hi : 3*i ≤ 2*(k+1)) (h : -1 ≤ (k+1:ℝ)*x) :
    0 ≤ 1+i*x := by
  have ht : 3*(i:ℝ) ≤ 2*((k:ℝ)+1) := by exact_mod_cast hi
  rcases le_total x 0 with hn|hn
  · linarith only [mul_le_mul_of_nonpos_right ht hn,h]
  · have := Nat.cast_nonneg (α := ℝ) i
    positivity

variable (w : Window q k l t d)
include w

lemma ratio_quadratic (hy : 0 ≤ y) :
    k*y + ((k:ℝ)*y-1)^2/9 ≤ ratio k d y := by
  let x := (1+y)/(1+d)-1
  have hd := w.d_pos
  have hx : -1 ≤ x := by unfold x; linarith [show 0 ≤ (1+y)/(1+d) by positivity]
  have he : (k+1:ℝ)*x = k*y-1 := by
    unfold x
    field_simp
    linarith only [w.unit,congrArg (fun z => y*z) w.unit]
  have hv : -1 ≤ (k+1:ℝ)*x := by rw [he]; linarith [mul_nonneg (Nat.cast_nonneg k) hy]
  let i := (k+1)/2
  let j := k+1-i
  have hn := w.length
  have hi : k+1 ≤ 3*i := by unfold i; omega
  have hj : k+1 ≤ 3*j := by unfold j i; omega
  have hij : i+j = k+1 := by unfold j i; omega
  have hl := half_power (show 3*j ≤ 2*(k+1) by omega) hv
  have hu := mul_le_mul (one_add_mul_le_pow (by linarith : -2 ≤ x) i)
    (one_add_mul_le_pow (by linarith : -2 ≤ x) j) hl
    (pow_nonneg (by linarith : 0 ≤ 1+x) i)
  rw [← pow_add,hij] at hu
  have hr : (1+x)^(k+1) = ratio k d y := by unfold x ratio; rw [add_sub_cancel]
  rw [hr] at hu
  have hs : ((k:ℝ)+1)^2 ≤ 9*(i:ℝ)*j := by
    have him : (k:ℝ)+1 ≤ 3*i := by exact_mod_cast hi
    have hjm : (k:ℝ)+1 ≤ 3*j := by exact_mod_cast hj
    linarith only [mul_le_mul him hjm (by positivity) (by positivity)]
  have he' : (i:ℝ)+j = k+1 := by exact_mod_cast hij
  rw [← he]
  linarith only [hu,he,congrArg (fun z => z*x) he',mul_le_mul_of_nonneg_right hs (sq_nonneg x)]

lemma ratio_linear (hy : 0 ≤ y) : y ≤ d * ratio k d y := by
  have ht : (k:ℝ)*y ≤ ratio k d y := by linarith [ratio_quadratic w hy,sq_nonneg (k*y-1)]
  have hh := mul_le_mul_of_nonneg_left ht w.d_pos.le
  rwa [← mul_assoc,mul_comm d (k:ℝ),w.unit,one_mul] at hh

lemma ratio_square (hy : 0 ≤ y) : y^2 ≤ 9*d^2 * ratio k d y := by
  have ht : ((k:ℝ)*y)^2 ≤ 9*ratio k d y := by
    linarith only [ratio_quadratic w hy,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hy]
  have he : d^2 * ((k:ℝ)*y)^2 = y^2 := by rw [← mul_pow,← mul_assoc,mul_comm d,w.unit,one_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg d),he]

end

end TruthMines.NonOverlappingCodes.OverlapTransition

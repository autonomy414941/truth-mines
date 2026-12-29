/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Family

/-!
# A quadratic comparison between scales
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y : ℝ}
variable {D : ℕ → ℕ}

def factor (m : ℕ) (d y : ℝ) := ((1+y)/(1+d))^m

def slope (m : ℕ) (d : ℝ) := m*d/(1+d)

lemma factor_pos (m : ℕ) (hd : 0 < d) (hy : 0 ≤ y) : 0 < factor m d y := by
  unfold factor; positivity

namespace Family
variable (p : Family z k d t)
include p

lemma slope_short : 1-5*d ≤ slope k d ∧ slope k d ≤ 1 := by
  have hd : 0 < 1+d := by linarith [p.pos]
  rw [slope,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith only [p.length_est,sq_nonneg d,p.pos]

lemma slope_long :
    1+((z:ℝ)-5)*d ≤ slope (k+z+1) d ∧ slope (k+z+1) d ≤ 1+((z:ℝ)-3)*d := by
  have hd : 0 < 1+d := by linarith [p.pos]
  rw [slope,le_div_iff₀ hd,div_le_iff₀ hd]
  push_cast
  constructor <;> linarith only [p.length_est,p.pos,
    mul_le_mul_of_nonneg_right p.kd p.pos.le,sq_nonneg d,
    mul_le_mul_of_nonneg_right p.z_big (sq_nonneg d)]

private lemma part (hi : k ≤ 3*i) (hu : 3*i ≤ 2*(k+z+1)) :
    1/4 ≤ (i:ℝ)*d ∧ (i:ℝ)*d ≤ 9/10 := by
  have h : (k:ℝ) ≤ 3*i := by exact_mod_cast hi
  have h' : 3*(i:ℝ) ≤ 2*(k+z+1) := by exact_mod_cast hu
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h p.pos.le,
    mul_le_mul_of_nonneg_right h' p.pos.le,p.close,p.kd]

private lemma nonneg_part (hi : (i:ℝ)*d ≤ 9/10) (hy : 0 ≤ y) :
    0 ≤ 1+i*((y-d)/(1+d)) := by
  rw [← mul_div_assoc]
  have hd : 0 < 1+d := by linarith [p.pos]
  have hh : -1 ≤ i*(y-d)/(1+d) := (le_div_iff₀ hd).mpr
    (by linarith only [hi,p.pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hy])
  linarith

lemma quadratic (hy : 0 ≤ y) (hm : k ≤ m) (hm' : m ≤ k+z+1) :
    d^2 + slope m d*d*(y-d) + (y-d)^2/32 ≤ d^2 * factor m d y := by
  let i := m/2
  let j := m-i
  have hk := p.room
  have h1 := p.part (i := i) (by unfold i; omega) (by unfold i; omega)
  have h2 := p.part (i := j) (by unfold j i; omega) (by unfold j i; omega)
  have hd := p.pos
  have he : 1 + (y-d)/(1+d) = (1+y)/(1+d) := by field_simp; ring
  have hx : -2 ≤ (y-d)/(1+d) := by
    linarith [he,show 0 ≤ (1+y)/(1+d) by positivity]
  have hij : i+j=m := by unfold j i; omega
  have hv := mul_le_mul (one_add_mul_le_pow hx i) (one_add_mul_le_pow hx j)
    (p.nonneg_part h2.2 hy) (pow_nonneg (by rw [he]; positivity : 0 ≤ 1+(y-d)/(1+d)) i)
  rw [← pow_add,hij,he] at hv
  have hc : 1/32 ≤ i*d*(j*d)/(1+d)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+d by positivity)
      (show 1+d ≤ 11/10 by linarith [p.tiny]) 2
    linarith only [hh,mul_le_mul h1.1 h2.1 (by norm_num) (by linarith [h1.1])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg d))
  have hr : (m:ℝ) = i+j := by exact_mod_cast hij.symm
  unfold slope
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (y-d)),
    show d^2 * ((1+i*((y-d)/(1+d))) * (1+j*((y-d)/(1+d)))) =
      d^2+(i+j:ℝ)*d/(1+d)*d*(y-d) + (i*d*(j*d)/(1+d)^2)*(y-d)^2 by field_simp; ring]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock

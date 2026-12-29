/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Secant

/-!
# Controlling the sign on either side of the classical scale
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

def linear (z : ℕ) (d s g r : ℝ) :=
  (1-d)*((1-z*d)*(r-1)+s*d)+d*(1-z*d)*g

def scaleGap (z k : ℕ) (d u y : ℝ) :=
  d*(1-d)*height z u y * factor (k+z+1) d y - (1-z*d)*y*(1-u^(z+1))

namespace Family
variable (p : Family z k d t)
include p

lemma unit_bounds : 99/100 ≤ 1-z*d ∧ 1-z*d ≤ 1 := by
  constructor <;> linarith only [p.kd,p.pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) z) p.pos.le]

lemma linear_bounds (hl : -(z:ℝ)-1 ≤ s) (hh : s ≤ 2-(z:ℝ))
    (hgl : 0 ≤ g) (hgu : g ≤ 1/100) :
    -8*d ≤ linear z d s g (slope (k+z+1) d) ∧ linear z d s g (slope (k+z+1) d) ≤ -d/2 := by
  have hd := p.pos
  have ha := p.slope_long
  have hb := p.unit_bounds
  let r := slope (k+z+1) d
  have hr : 0 ≤ r-1 := by unfold r; linarith only [ha,mul_le_mul_of_nonneg_right p.z_big hd.le,hd]
  have h0 : 0 ≤ 1-z*d := by linarith
  have h1 : -7*d ≤ (1-z*d)*(r-1)+s*d := by
    have hu : (1-z*d)*(((z:ℝ)-5)*d) ≤ (1-z*d)*(r-1) :=
      mul_le_mul_of_nonneg_left (by unfold r; linarith) h0
    linarith only [hu,mul_le_mul_of_nonneg_right hl hd.le,
      mul_le_mul_of_nonneg_right p.small hd.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (sq_nonneg d),sq_nonneg d,hd]
  have h2 : (1-z*d)*(r-1)+s*d ≤ -d := by
    have hu := mul_le_mul_of_nonneg_right hb.2 hr
    unfold r at *
    linarith only [hu,ha,mul_le_mul_of_nonneg_right hh hd.le]
  have hv : d*(1-z*d)*g ≤ d*(1/100) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul hb.2 hgu hgl zero_le_one]) hd.le
  have hu : 0 ≤ 1-d := by linarith [p.tiny]
  unfold linear
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1 hu,hd,sq_nonneg d,
      show 0 ≤ d*(1-z*d)*g by positivity]
  linarith only [mul_le_mul_of_nonneg_left h2 hu,hv,mul_le_mul_of_nonneg_right p.tiny hd.le,hd]

lemma second_coeff (hl : -(z:ℝ)-1 ≤ s) (hgl : 0 ≤ g) (hh : 9/10 ≤ x) :
    1/100 ≤ (1-d)*x/32 + (1-d)*s*d*slope (k+z+1) d + d*(1-z*d)*g := by
  have hd := p.pos
  have h0 : 0 ≤ 1-z*d := by linarith [p.unit_bounds]
  have hs : 0 ≤ slope (k+z+1) d := by unfold slope; positivity
  have h1 : (1-d)*s*d*slope (k+z+1) d ≥ -1/1000 := by
    have h2 : (1-d)*slope (k+z+1) d ≤ 2 := by
      linarith only [p.slope_long,p.kd,hd,mul_nonneg hd.le hs]
    have h3 : 0 ≤ 1-d := by linarith [p.tiny]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hd.le)
      (mul_nonneg h3 hs)
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ((z:ℝ)+1)*d by positivity)
    linarith only [hh,h4,p.kd]
  have ha : 9/10 ≤ 1-d := by linarith [p.tiny]
  linarith only [h1,mul_le_mul ha hh (by norm_num) (by linarith),
    show 0 ≤ d*(1-z*d)*g by positivity]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock

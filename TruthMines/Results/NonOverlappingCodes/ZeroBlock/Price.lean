/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.ScaleGap

/-!
# The classical comparison value at a competing scale
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

/-- Leading value of the classical product after changing scale. -/
def price (z k : ℕ) (d t y : ℝ) :=
  share (initial z) k / mean (initial z) k t * factor k d y

namespace Family
variable (p : Family z k d t)
include p

lemma mean_pos : 0 < mean (initial z) k t := by
  linarith [(p.at_root.mean_bounds p.micro).1]

lemma price_pos (hy : 0 ≤ y) : 0 < price z k d t y := by
  have hp := p.mean_pos
  have hs := p.pos.trans_le p.share_close.1
  unfold price
  exact mul_pos (div_pos hs hp) (factor_pos k p.pos hy)

lemma price_identity :
    share (initial z) k / mean (initial z) k t * ((1-z*d)*(1+d)^(z+1)) = d*(1-d) := by
  have hm := p.mean_pos
  field_simp
  linarith only [congrArg (fun x => (1-z*d)*x) p.classical_share,
    congrArg (fun x => d*x) p.mean_at]

lemma price_eq (y : ℝ) :
    price z k d t y * (1+y)^(z+1)*(1-z*d) = d*(1-d)*factor (k+z+1) d y := by
  have hd := p.pos
  have hm := p.mean_pos
  unfold price
  rw [← p.price_identity,show k+z+1=k+(z+1) by omega,factor,factor,pow_add _ k (z+1),div_pow _ _ (z+1)]
  field_simp

lemma price_lower (hy : 0 ≤ y) : d*(1-4*d)*factor k d y ≤ price z k d t y := by
  have hd := p.pos
  have hh := p.power_bound (i := z+1) le_rfl
  push_cast at hh
  have h0 : 0 ≤ 1-z*d := by linarith [p.unit_bounds]
  have hu : (1-z*d)*(1+d)^(z+1) ≤ 1+2*d := by
    have := mul_le_mul_of_nonneg_left hh h0
    linarith only [this,hd,mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (sq_nonneg d),
      mul_nonneg (sq_nonneg (z:ℝ)) (sq_nonneg d)]
  have hs : 0 < 1-z*d := by linarith [p.unit_bounds]
  refine mul_le_mul_of_nonneg_right ?_ (factor_pos k hd hy).le
  apply le_of_mul_le_mul_right _ (show 0 < (1-z*d)*(1+d)^(z+1) by positivity)
  rw [p.price_identity]
  have hx : 0 ≤ d*(1-4*d) := mul_nonneg hd.le (by linarith [p.tiny])
  linarith only [mul_le_mul_of_nonneg_left hu hx,sq_nonneg d,pow_nonneg hd.le 3]

lemma price_quadratic (hy : 0 ≤ y) :
    d^2 + slope k d*d*(y-d)+(y-d)^2/32 ≤ 2*d*price z k d t y := by
  have hd := p.pos
  refine (p.quadratic hy le_rfl (by omega)).trans ?_
  have h : d/2 ≤ d*(1-4*d) := by linarith [mul_le_mul_of_nonneg_right p.tiny hd.le]
  have hh := (mul_le_mul_of_nonneg_right h (factor_pos k hd hy).le).trans (p.price_lower hy)
  linarith only [mul_le_mul_of_nonneg_left hh hd.le]

lemma outside (hy : 0 ≤ y) (hn : y < d/10^4 ∨ 10^4*d < y) : 20*y ≤ price z k d t y := by
  have hd := p.pos
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  refine le_trans ?_ (p.price_quadratic hy)
  rcases hn with h|h
  · have hh : y ≤ d := by linarith
    have hs := mul_le_mul_of_nonpos_right p.slope_short.2
      (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hh))
    linarith only [hs,mul_le_mul_of_nonneg_right h.le hd.le,sq_nonneg y,sq_nonneg d]
  have hs : 0 ≤ slope k d*d*(y-d) := by
    unfold slope
    have : 0 ≤ y-d := by linarith
    positivity
  linarith only [hs,mul_le_mul_of_nonneg_right h.le hy,sq_nonneg d,mul_nonneg hd.le hy]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock

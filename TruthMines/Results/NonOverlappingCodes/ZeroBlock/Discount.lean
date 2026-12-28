/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Price

/-!
# Geometric differences centered at the balancing position
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

def disc (y : ℝ) (i : ℕ) := (1/(1+y))^i

lemma disc_mul (hu : 2*u=1+y) (hy : 0 ≤ y) (i : ℕ) : disc y i * u^i = (1/2:ℝ)^i := by
  rw [disc,← mul_pow,show 1/(1+y)*u=1/2 by field_simp; linarith]

private lemma disc_first (hy : 0 ≤ y) (hi : i*y ≤ 1) :
    disc y i ≤ 1-i*y/2 := by
  have hh := one_add_mul_le_pow (by linarith : -2 ≤ y) i
  rw [disc,div_pow,one_pow,div_le_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-i*y/2 by linarith)
  linarith only [hu,mul_le_mul_of_nonneg_left hi (show 0 ≤ i*y by positivity)]

private lemma disc_step (hy : 0 ≤ y) (i : ℕ) : disc y i - disc y (i+1) = y*disc y (i+1) := by
  rw [disc,disc,pow_succ]
  field_simp
  ring

lemma disc_early (hy : 0 ≤ y) (hi : i ≤ j) (hj : j*y ≤ 1) :
    disc y i - disc y j ≤ ((j:ℝ)-i)*(y-(i+j+1:ℝ)*y^2/4) := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have hu := mul_le_mul_of_nonneg_left (disc_first hy hj) hy
    have hh := disc_step hy j
    rw [Nat.cast_succ] at hj hu ⊢
    linarith only [ih (by linarith),hu,hh]

lemma disc_late (hy : 0 ≤ y) (hi : j ≤ i) (hj : j*y ≤ 1) :
    disc y j - disc y i ≤ ((i:ℝ)-j)*(y-j*y^2/2) := by
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    have he : disc y (i+1) ≤ disc y j :=
      pow_le_pow_of_le_one (by positivity) (div_le_self (by norm_num) (by linarith)) (by omega)
    rw [Nat.cast_succ]
    linarith only [ih,disc_step hy i,mul_le_mul_of_nonneg_left (he.trans (disc_first hy hj)) hy]

namespace Family
variable (p : Family z k d t)
include p

lemma price_near (hy : 0 ≤ y) (hy' : y ≤ 10^4*d) : y-50000*d^2 ≤ price z k d t y := by
  have hd := p.pos
  have hh := p.quadratic hy (m := k) le_rfl (by omega)
  have he : y-200*d^3 ≤ d*factor k d y := by
    apply le_of_mul_le_mul_left _ hd
    rcases le_total y d with h|h
    · have h' := mul_le_mul_of_nonpos_right p.slope_short.2
        (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h))
      linarith only [hh,h',sq_nonneg (y-d),pow_nonneg hd.le 4]
    have h' := mul_le_mul_of_nonneg_right p.slope_short.1 (mul_nonneg hd.le (sub_nonneg.mpr h))
    linarith only [hh,h',sq_nonneg (y-d-80*d^2)]
  have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-4*d by linarith [p.tiny])
  linarith only [hx,p.price_lower hy,mul_le_mul_of_nonneg_left hy' hd.le,
    mul_le_mul_of_nonneg_right p.tiny (sq_nonneg d),pow_nonneg hd.le 4,sq_nonneg d]

lemma price_margin (hl : d/10^4 ≤ y) (hy : y ≤ 10^4*d) :
    y-((z:ℝ)+1)*y^2/4+10^6*d^2 ≤ price z k d t y := by
  have hd := p.pos
  have h0 := pow_le_pow_left₀ (by positivity) hl 2
  have hh := mul_le_mul p.z_big h0 (sq_nonneg _) (by positivity)
  linarith only [hh,p.price_near (by linarith : 0 ≤ y) hy,sq_nonneg d,sq_nonneg y]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock

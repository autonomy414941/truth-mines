/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Tangent

/-!
# The cost of the missing early layers

Sum the first-order bounds for the earlier windows. A comparison
at the full root converts this summed deficit into a loss of
1/((q−1)k) relative to the general finite upper bound.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

variable (w : Window q k l t d)
include w

private lemma early_sum (F : FeasibleProfile q (k+1)) :
    ∑ i ∈ Icc 1 (width l), adjusted F d i ≤
      (width l:ℝ)*d - correction q*d + (4 + width l*(1000*((l:ℝ)+1)^2))*d^2 := by
  have hh : ∑ i ∈ Icc 1 (width l), adjusted F d i ≤
      ∑ i ∈ Icc 1 (width l), ((1-(1/(q:ℝ))^i)*d + 1000*((l:ℝ)+1)^2*d^2) :=
    sum_le_sum fun i hi => first_upper w F (mem_Icc.mp hi).2
  rw [sum_add_distrib,← sum_mul,geom_deficit w.alphabet,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel] at hh
  have hc := correction_bounds w.alphabet
  have hp := mul_le_mul hc.2 (width_power w) (by positivity) (by norm_num)
  linarith only [hh,mul_le_mul_of_nonneg_right hp w.d_pos.le]

private lemma slope_bound (F : FeasibleProfile q (k+1)) (ha : width l ≤ a)
    (hx : x = correction q*d - (4 + width l*(1000*((l:ℝ)+1)^2) + width l)*d^2) :
    adjusted F d a ≤ d - x*d + 3*d^3 := by
  have hd := w.d_pos
  rcases le_or_gt 0 x with h0|hn
  · have h1 : x ≤ d := by
      rw [hx]
      refine (sub_le_self _ (by positivity)).trans ?_
      exact mul_le_of_le_one_left hd.le (correction_bounds w.alphabet).2
    obtain ⟨y,hy,h⟩ := full_root w F a
    have hu := (h _ ha).trans (tangent w hy h0 h1)
    have hs := mul_le_mul_of_nonneg_left (early_sum w F) hy
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+(width l:ℝ)*y)
    have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (width l:ℝ)*y*d by positivity)
    linarith only [hu,hs,congrArg (fun z => z*y) hx,hh,
      show 0 ≤ (width l:ℝ)*y*d^3 by positivity]
  · linarith only [trivial_bound w F a,mul_nonpos_of_nonpos_of_nonneg hn.le hd.le,pow_pos hd 3]

theorem sharp_upper (F : FeasibleProfile q (k+1)) (ha : width l ≤ a) :
    adjusted F d a ≤ d - correction q*d^2 + 5000*((l:ℝ)+1)^3*d^3 := by
  have hl : 4 + width l*(1000*((l:ℝ)+1)^2) + (width l:ℝ) + 3 ≤ 5000*((l:ℝ)+1)^3 := by
    unfold width
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) l,sq_nonneg (l:ℝ),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) l) 3]
  linarith only [slope_bound w F ha rfl,mul_le_mul_of_nonneg_right hl (pow_nonneg w.d_pos.le 3)]

end

end TruthMines.NonOverlappingCodes.OverlapTransition

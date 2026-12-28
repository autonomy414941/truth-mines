/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Tail
public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Tangent

/-!
# Returning the greedy counts to the original scale

For a small number of permitted layers, bound the scale change
by the largest included distance. Once there are enough layers,
use the sum of the earlier deficits instead.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

variable (w : Window q k l t d)
include w

variable {F : FeasibleProfile q (k+1)}

lemma first_lower (hf : F.l = digit t)
    (f : Segment k (scaled (digit t) t) (scaled F.r t) d) (ha : a ≤ width l) :
    (1-(1/(q:ℝ))^a)*d - 1000*((l:ℝ)+1)^2*d^2 ≤ adjusted F d a := by
  let Q := fun i => mass k i (scaled (digit t) t) (scaled F.r t)
  have hc := scale_down F w.alphabet w.d_pos.le w.scale a
  dsimp only at hc
  rw [hf] at hc
  have hp (i : ℕ) : 0 ≤ Q i := by
    simpa [Q] using mass_mono (k := k) f.left f.right (Nat.zero_le i)
  have hs : 0 ≤ ∑ i ∈ Icc 1 a, Q i := sum_nonneg fun _ _ => hp _
  have hd := w.d_pos
  have he : (1-a*d)*Q a ≤ adjusted F d a :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hd.le hs)) hc
  have hh : (a:ℝ) ≤ width l := by exact_mod_cast ha
  have hu : 0 ≤ 1-a*d := by
    linarith only [mul_le_mul_of_nonneg_right hh hd.le,width_small w]
  have hx : ((1-(1/(q:ℝ))^a)*d - 44*((l:ℝ)+1)*d^2) ≤ d := by
    have := mul_nonneg (pow_nonneg (reciprocal w.alphabet).1.le a) hd.le
    linarith only [this,mul_nonneg (show 0 ≤ (l:ℝ)+1 by positivity) (sq_nonneg d)]
  have he' := (mul_le_mul_of_nonneg_left (all_layers_lower w f a) hu).trans he
  have hl : 44*((l:ℝ)+1)+a ≤ 1000*((l:ℝ)+1)^2 := by
    unfold width at hh
    push_cast at hh
    linarith only [hh,sq_nonneg (l:ℝ),Nat.cast_nonneg (α := ℝ) l]
  linarith only [he',mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (a:ℝ)*d),
    mul_le_mul_of_nonneg_right hl (sq_nonneg d)]

private lemma early_total (f : Segment k (scaled (digit t) t) B d) :
    (width l - correction q)*d - width l*(44*((l:ℝ)+1))*d^2 ≤
      ∑ i ∈ Icc 1 (width l), mass k i (scaled (digit t) t) B := by
  have hh : (∑ i ∈ Icc 1 (width l), ((1-(1/(q:ℝ))^i)*d - 44*((l:ℝ)+1)*d^2)) ≤
      ∑ i ∈ Icc 1 (width l), mass k i (scaled (digit t) t) B :=
    sum_le_sum fun i _ => all_layers_lower w f i
  rw [sum_sub_distrib,← sum_mul,geom_deficit w.alphabet,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel] at hh
  have hp := mul_nonneg (mul_nonneg (correction_bounds w.alphabet).1
    (pow_nonneg (reciprocal w.alphabet).1.le (width l))) w.d_pos.le
  linarith only [hp,hh]

theorem sharp_lower (hf : F.l = digit t)
    (f : Segment k (scaled (digit t) t) (scaled F.r t) d) (ha : width l ≤ a) :
    d - correction q*d^2 - 5000*((l:ℝ)+1)^3*d^3 ≤ adjusted F d a := by
  have hc := scale_down F w.alphabet w.d_pos.le w.scale (width l)
  dsimp only at hc
  rw [hf] at hc
  have hu := mul_le_mul_of_nonneg_left (almost_full w f) (sub_nonneg.mpr (width_small w))
  have hs := mul_le_mul_of_nonneg_left (early_total w f) w.d_pos.le
  have hl : 4096 + width l*(44*((l:ℝ)+1)) ≤ 5000*((l:ℝ)+1)^3 := by
    unfold width
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) l,sq_nonneg (l:ℝ),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) l) 3]
  refine le_trans ?_ (adjusted_mono F w.d_pos.le ha)
  unfold adjusted
  linarith only [hc,hu,hs,mul_le_mul_of_nonneg_right hl (pow_nonneg w.d_pos.le 3),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (width l)) (pow_nonneg w.d_pos.le 4)]

end

end TruthMines.NonOverlappingCodes.OverlapTransition

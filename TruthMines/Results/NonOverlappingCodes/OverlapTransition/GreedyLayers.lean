/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.FirstUpper

/-!
# The first layers of the greedy construction

At the scale (1+1/k)/q, use greedy digits for the left counts.
For short shifts the remaining left masses are approximately
geometric. Near the other end the right masses are at least
(1−1/q)/k up to a quadratic loss.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

variable (w : Window q k l t d)
include w

private lemma early (hi : 1 ≤ i) (hu : i ≤ l) :
    gap (scaled (digit t) t) t i = -d :=
  early_gap w.t_pos w.t_small w.d_pos w.scale hi (w.large_power hu)

lemma left_lower (hi : i ≤ l) :
    (1/(q:ℝ))^i - 3*d ≤ rest (scaled (digit t) t) i := by
  obtain ⟨hc,hu⟩ := reciprocal w.alphabet
  have ht : 1/(q:ℝ) ≤ t :=
    (div_le_iff₀ (by linarith [w.q_large])).mpr (by linarith [w.scale,w.d_pos])
  induction i with
  | zero => rw [rest_zero,pow_zero]; linarith [w.d_pos]
  | succ i ih =>
    have hg := early w (by omega) hi
    rw [gap,Nat.add_sub_cancel] at hg
    have hh := mul_le_mul_of_nonneg_left (ih (by omega)) hc.le
    have hs := mul_le_mul_of_nonneg_right ht (greedy_bounds w.t_pos i).1
    rw [pow_succ]
    linarith only [hg,hh,hs,mul_le_mul_of_nonneg_right hu w.d_pos.le,w.d_pos]

variable (f : Segment k (scaled (digit t) t) B d)
include f

lemma right_lower (hi : k-l ≤ i) (hu : i ≤ k) :
    (1-1/(q:ℝ))*d - 29*d^2 ≤ B i := by
  have := w.room
  have hs := f.right_gain w.t_pos w.t_small w.d_pos (greedy_bounds w.t_pos)
    (fun _ hl hh => early w hl hh) w.small_power (w.negligible hi hu)
    (by omega) (by omega) hu
  have ht : 0 ≤ ∑ j ∈ Icc 1 l, B (i-j) := sum_nonneg fun _ _ => f.right _
  linarith only [hs,mul_le_mul_of_nonneg_right w.approx w.d_pos.le,mul_nonneg w.d_pos.le ht]

lemma layer_lower (hi : i ≤ l) :
    (1-1/(q:ℝ))*(1/(q:ℝ))^i*d - 40*d^2 ≤
      mass k (i+1) (scaled (digit t) t) B - mass k i (scaled (digit t) t) B := by
  let A := scaled (digit t) t
  let M := (1-1/(q:ℝ))*d - 29*d^2
  obtain ⟨hc,hu⟩ := reciprocal w.alphabet
  have hd := w.d_pos
  have hroom := w.room
  have hz : 0 ≤ M := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_right hu hd.le,
      mul_le_mul_of_nonneg_right w.d_small hd.le,hd]
  have hl : (1/(q:ℝ))^i-11*d ≤ rest A i - rest A (l+1) := by
    unfold A
    linarith only [left_lower w hi,(greedy_bounds w.t_pos (l+1)).2,w.small_power]
  have h1 : (1-1/(q:ℝ))*(1/(q:ℝ))^i*d - 40*d^2 ≤ ((1/(q:ℝ))^i-11*d)*M := by
    have hp := pow_le_one₀ hc.le (show 1/(q:ℝ) ≤ 1 by linarith) (n := i)
    unfold M
    linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg d),mul_nonneg hc.le (sq_nonneg d),
      pow_nonneg hd.le 3]
  refine h1.trans ((mul_le_mul_of_nonneg_right hl hz).trans ?_)
  rw [rest_diff A (by omega),sum_mul,increment]
  have hs : Icc (i+1) (l+1) ⊆ Icc 1 k := Icc_subset_Icc (by omega) (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
    sum_nonneg fun r _ => ite_nonneg (mul_nonneg (f.left j) (f.right r)) le_rfl))
  refine sum_le_sum fun j hj => ?_
  have := mem_Icc.mp hj
  let m := k+(i+1)-j
  have hm : k-l ≤ m := by unfold m; omega
  have hm' : m ≤ k := by unfold m; omega
  have hem : j+m=k+(i+1) := by unfold m; omega
  refine le_trans (mul_le_mul_of_nonneg_left (right_lower w f hm hm') (f.left j)) ?_
  have hx := single_le_sum (f := fun r => if j+r=k+(i+1) then A j * B r else 0)
    (fun r _ => ite_nonneg (mul_nonneg (f.left j) (f.right r)) le_rfl)
    (mem_Icc.mpr ⟨(by omega : 1 ≤ m),hm'⟩)
  rwa [ite_eq_left hem] at hx

lemma layers_lower (ha : a ≤ l+1) :
    (1-(1/(q:ℝ))^a)*d - 40*a*d^2 ≤ mass k a (scaled (digit t) t) B := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih (by omega),layer_lower w f (i := a) (by omega)]

lemma all_layers_lower (a : ℕ) :
    (1-(1/(q:ℝ))^a)*d - 44*((l:ℝ)+1)*d^2 ≤ mass k a (scaled (digit t) t) B := by
  rcases le_total a (l+1) with ha|ha
  · have hh : (a:ℝ) ≤ l+1 := by exact_mod_cast ha
    linarith only [layers_lower w f ha,mul_le_mul_of_nonneg_right hh (sq_nonneg d),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sq_nonneg d)]
  have hs := (layers_lower w f (a := l+1) le_rfl).trans (mass_mono f.left f.right ha)
  push_cast at hs
  linarith only [hs,mul_le_mul_of_nonneg_right (power_small w) w.d_pos.le,
    mul_nonneg (pow_nonneg (reciprocal w.alphabet).1.le a) w.d_pos.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (sq_nonneg d)]

end

end TruthMines.NonOverlappingCodes.OverlapTransition

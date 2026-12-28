/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Count

/-!
# Uniform bounds on the classical sequence

At the positive root the recurrence is a convex combination
once all k terms are present. One extra subtraction at step k+1
is needed before the values stay close to the plateau.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

lemma sum_start (f : ℕ → ℝ) (hj : 1 ≤ j) :
    ∑ i ∈ Icc 1 j, f i = f 1 + ∑ i ∈ Icc 2 j, f i := by
  have hs : Icc 1 j = insert 1 (Icc 2 j) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hs, sum_insert (by simp)]

private lemma v_shift (k j b : ℕ) (t : ℝ) :
    t * (∑ i ∈ Icc 1 b, t^i * v k t (j-i)) =
      ∑ i ∈ Icc 2 (b+1), t^i * v k t (j+1-i) := by
  rw [mul_sum]
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · simp only [mem_Icc]; intros; omega
  · intros; omega
  · intro i hi
    have := mem_Icc.mp hi
    exact ⟨i-1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro i _
    rw [Nat.add_sub_add_right, pow_succ', mul_assoc]

lemma v_early (t : ℝ) (hi : 1 ≤ i) (hik : i ≤ k) :
    v k t i = (2*t)^i/2 := by
  induction i, hi using Nat.le_induction with
  | base => simp [v_rec k t (by omega : 1 ≤ 1), min_eq_right hik]
  | succ i hi ih =>
    have he := v_rec k t hi
    rw [min_eq_right (by omega : i ≤ k)] at he
    have hs := v_shift k i i t
    rw [← he] at hs
    rw [v_rec k t (by omega : 1 ≤ i+1), min_eq_right hik, sum_start _ (by omega),
      ← hs, Nat.add_sub_cancel, pow_one, ih (by omega), pow_succ]
    ring

lemma v_late (t : ℝ) (hk : 1 ≤ k) (hj : k ≤ j) :
    v k t (j+1) = 2*t * v k t j - t^(k+1) * v k t (j-k) := by
  have he := v_rec k t (hk.trans hj)
  rw [min_eq_left hj] at he
  have hs := v_shift k j k t
  rw [← he, sum_Icc_succ_top (by omega), Nat.add_sub_add_right] at hs
  rw [v_rec k t (by omega : 1 ≤ j+1), min_eq_left (by omega : k ≤ j+1),
    sum_start _ hk, Nat.add_sub_cancel, pow_one]
  linarith

namespace Root

variable (p : Root k n d t)
include p

lemma basic_bounds (hi : 1 ≤ i) : 1/2 ≤ v k t i ∧ v k t i ≤ 1/2+k*d := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i k with hu | hu
    · rw [v_early t hi hu, p.eq]
      have h := p.power_bound (i := i) (by omega)
      have hi' : (i:ℝ) ≤ k := by exact_mod_cast hu
      exact ⟨by linarith [one_le_pow₀ (by linarith [p.pos] : 1 ≤ 1+d) (n := i)],
        by linarith only [h, mul_le_mul_of_nonneg_right hi' p.pos.le,
          mul_le_mul_of_nonneg_right p.toScale.k_big p.pos.le, p.pos]⟩
    rw [v_rec k t hi, min_eq_left hu.le]
    constructor
    · calc
        _ = (∑ j ∈ Icc 1 k, t^j) * (1/2) := by rw [p.sum,one_mul]
        _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun j hj => ?_
          have := mem_Icc.mp hj
          exact mul_le_mul_of_nonneg_left (ih (i-j) (by omega) (by omega)).1 (pow_pos p.t_pos _).le
    · calc
        _ ≤ (∑ j ∈ Icc 1 k, t^j) * (1/2+k*d) := by
          rw [sum_mul]
          refine sum_le_sum fun j hj => ?_
          have := mem_Icc.mp hj
          exact mul_le_mul_of_nonneg_left (ih (i-j) (by omega) (by omega)).2 (pow_pos p.t_pos _).le
        _ = _ := by rw [p.sum,one_mul]

private lemma transition (hi : k+1 ≤ i) :
    1/2 + (k-1:ℝ)*d/2 - i*k*d^2 ≤ v k t i := by
  have hk : 1 ≤ k := by have := p.large; omega
  induction i, hi using Nat.le_induction with
  | base =>
    have he := v_late t hk (le_refl k)
    rw [v_early t hk le_rfl, p.eq, p.root, Nat.sub_self, v_zero] at he
    have hh := one_add_mul_le_pow (by linarith [p.pos] : -2 ≤ d) (k+1)
    rw [pow_succ', Nat.cast_succ] at hh
    linarith only [hh,he,show 0 ≤ ((k+1:ℕ):ℝ)*k*d^2 by positivity]
  | succ i hi ih =>
    rw [v_late t hk (by omega), p.eq, p.root, Nat.cast_succ]
    have hl := (p.basic_bounds (i := i) (by omega)).1
    have hu := (p.basic_bounds (i := i-k) (by omega)).2
    linarith only [ih,mul_le_mul_of_nonneg_left hl p.pos.le,mul_le_mul_of_nonneg_left hu p.pos.le]

lemma plateau (hi : k+1 ≤ i) :
    1/2 + ((k-1:ℝ)/2 - 1/10^6)*d ≤ v k t i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i (2*k) with hu | hu
    · have h : (i:ℝ) ≤ 2*k := by exact_mod_cast hu
      linarith only [p.transition hi, mul_le_mul_of_nonneg_right h
        (show 0 ≤ (k:ℝ)*d^2 by positivity), mul_le_mul_of_nonneg_right p.small p.pos.le,
        p.pos,show 0 ≤ (k:ℝ)*d^2 by positivity,sq_nonneg d]
    rw [v_rec k t (by omega : 1 ≤ i), min_eq_left (by omega : k ≤ i)]
    conv_lhs =>
      rw [← one_mul (1/2 + ((k-1:ℝ)/2 - 1/10^6)*d)]
      lhs
      rw [← p.sum]
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have := mem_Icc.mp hj
    exact mul_le_mul_of_nonneg_left (ih (i-j) (by omega) (by omega)) (pow_pos p.t_pos _).le

end Root

end

end TruthMines.NonOverlappingCodes.ClassicalLengths

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Prefix

/-!
# Only logarithmically many large contributions

A level contributes when it takes more than the fraction 1-c
of the remaining mass on its side. It then leaves less than the
fraction c. On the other side, once at least c+1/8 has been used,
a contribution can only come from the last 8d units of mass.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {A B : ℕ → ℝ} {c d : ℝ} {h i j : ℕ}

def excess (A : ℕ → ℝ) (c : ℝ) (j : ℕ) : ℝ :=
  max 0 (A j - (1-c) * rest A (j-1))

def cost (A B : ℕ → ℝ) (c : ℝ) (j : ℕ) : ℝ :=
  max (excess A c j) (excess B c j)

/-- Counts up to a cutoff, scaled so that neither side has exceeded
unit mass. Each singleton part accounts for at least c. -/
structure Capped (h : ℕ) (A B : ℕ → ℝ) (c d : ℝ) : Prop extends Segment h A B d where
  lo : 0 ≤ c
  hi : c ≤ 1/2
  positive : 0 ≤ d
  left_one : c ≤ A 1
  right_one : c ≤ B 1
  capL : 0 ≤ rest A h
  capR : 0 ≤ rest B h

private lemma split_sum (f : ℕ → ℝ) (hij : i < j) :
    ∑ t ∈ Icc (i+1) j, f t = f (i+1) + ∑ t ∈ Icc (i+2) j, f t := by
  have he : Icc (i+1) j = insert (i+1) (Icc (i+2) j) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [he, sum_insert (by simp)]

namespace Capped

variable (f : Capped h A B c d)
include f

lemma flip : Capped h B A c d :=
  ⟨f.toSegment.flip, f.lo, f.hi, f.positive, f.right_one, f.left_one, f.capR, f.capL⟩

lemma rem_nonneg (hi : i ≤ h) : 0 ≤ rest A i :=
  f.capL.trans (rest_anti f.left hi)

lemma charge_le (hi : 1 ≤ i) (hih : i ≤ h) : excess A c i ≤ d := by
  refine max_le f.positive ?_
  rcases hi.eq_or_lt with he | ht
  · subst i
    simp
    linarith [f.first, f.right_one]
  have hr : rest B (i-1) ≤ 1-c :=
    (rest_anti f.right (by omega : 1 ≤ i-1)).trans (by rw [rest_one]; linarith [f.right_one])
  linarith [f.available ht hih, f.right i,
    mul_le_mul_of_nonneg_left hr (f.rem_nonneg (i := i-1) (by omega))]

private lemma charge_mass (hi : 1 ≤ i) (hih : i ≤ h) : excess A c i ≤ A i := by
  refine max_le (f.left _) (sub_le_self _ ?_)
  exact mul_nonneg (by linarith [f.hi]) (f.rem_nonneg (by omega))

private lemma large_side (hi : i ≤ h) (k : ℕ) :
    ∑ j ∈ Icc (i+1) h, excess A c j ≤ k*d + c^k * rest A i := by
  induction hi using Nat.decreasingInduction generalizing k with
  | self =>
    rw [Icc_eq_empty_of_lt (by omega : h < h+1), sum_empty]
    exact add_nonneg (mul_nonneg (by positivity) f.positive)
      (mul_nonneg (pow_nonneg f.lo _) f.capL)
  | of_succ i hi ih =>
    rw [split_sum _ hi]
    have hc := f.charge_mass (i := i+1) (by omega) hi
    by_cases hz : excess A c (i+1) = 0
    · rw [hz, zero_add]
      exact (ih k).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (rest_anti f.left (by omega : i ≤ i+1))
          (pow_nonneg f.lo _)) _)
    have hdrop : rest A (i+1) ≤ c * rest A i := by
      unfold excess at hz
      rw [Nat.add_sub_cancel] at hz
      rw [rest_step]
      have he := lt_of_not_ge (fun hu => hz (max_eq_left hu))
      linarith
    cases k with
    | zero =>
      have hh := ih 0
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add] at hh ⊢
      linarith [rest_step A i]
    | succ k =>
      rw [Nat.cast_succ, pow_succ, mul_assoc (c^k)]
      linarith only [f.charge_le (i := i+1) (by omega) hi, ih k,
        mul_le_mul_of_nonneg_left hdrop (pow_nonneg f.lo k)]

private lemma small_side (hfirst : c+1/8 ≤ B 1 + B 2) (hi : i ≤ h) (hi2 : 2 ≤ i) :
    ∑ j ∈ Icc (i+1) h, excess A c j ≤ min (rest A i) (8*d) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [Icc_eq_empty_of_lt (by omega : h < h+1), sum_empty]
    exact le_min f.capL (by linarith [f.positive])
  | of_succ i hi ih =>
    specialize ih (by omega)
    rw [split_sum _ hi]
    have hl := le_trans ih (min_le_left _ _)
    have hr := le_trans ih (min_le_right _ _)
    have hs : excess A c (i+1) + ∑ j ∈ Icc (i+2) h, excess A c j ≤ rest A i := by
      linarith [f.charge_mass (i := i+1) (by omega) hi, rest_step A i]
    refine le_min hs ?_
    rcases le_or_gt (rest A i) (8*d) with hle | hgt
    · exact hs.trans hle
    have hu := f.available (m := i+1) (by omega) hi
    rw [Nat.add_sub_cancel] at hu
    have hv : rest B i ≤ 1-c-1/8 := by
      refine (rest_anti f.right hi2).trans ?_
      rw [show 2 = 1+1 by rfl, rest_step, rest_one]
      linarith
    have hz : excess A c (i+1) = 0 := by
      rw [excess, Nat.add_sub_cancel]
      apply max_eq_left
      linarith [mul_le_mul_of_nonneg_left hv (f.rem_nonneg hi.le), f.right (i+1)]
    rw [hz, zero_add]
    exact hr

private lemma small_total (hh : 2 ≤ h) (hfirst : c+1/8 ≤ B 1 + B 2) :
    ∑ j ∈ Icc 1 h, excess A c j ≤ 10*d := by
  rw [split_sum (i := 0) _ (by omega), split_sum (i := 1) _ (by omega)]
  linarith [f.charge_le (i := 1) le_rfl (by omega), f.charge_le (i := 2) (by omega) hh,
    (f.small_side hfirst hh le_rfl).trans (min_le_right _ _)]

lemma cost_total (hh : 2 ≤ h) (k : ℕ) :
    ∑ j ∈ Icc 1 h, cost A B c j ≤ (k+10:ℝ)*d + c^k := by
  have hs : c+1/8 ≤ A 1 + A 2 ∨ c+1/8 ≤ B 1 + B 2 := by
    have ht := f.step 2 le_rfl hh
    rw [show 2-1 = 1 by rfl, Icc_self, sum_singleton] at ht
    norm_num at ht
    have hc : 0 ≤ (1/2-c)*(3/2-c) := mul_nonneg (by linarith [f.hi]) (by linarith [f.hi])
    by_contra! h
    nlinarith [f.first, f.positive, f.lo, mul_le_mul f.left_one f.right_one f.lo (f.left _)]
  have ha := f.large_side (i := 0) (by omega) k
  have hb := f.flip.large_side (i := 0) (by omega) k
  simp only [rest_zero, mul_one] at ha hb
  calc
    _ ≤ ∑ j ∈ Icc 1 h, (excess A c j + excess B c j) := by
      exact sum_le_sum fun j _ => max_le (le_add_of_nonneg_right (le_max_left _ _))
        (le_add_of_nonneg_left (le_max_left _ _))
    _ ≤ _ := by
      rw [sum_add_distrib]
      rcases hs with h1 | h2
      · linarith [f.flip.small_total hh h1]
      · linarith [f.small_total hh h2]

end Capped

end

end TruthMines.NonOverlappingCodes.SecondOrder

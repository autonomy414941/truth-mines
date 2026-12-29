/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.HalfHorizonDuality

/-!
# Partition counts at an arbitrary scale

At scale t, the first two counts sum to 1 + d = qt. Summing
the partition equations gives a short identity for the remaining
mass on either side. We use it at two different scales, one chosen
from the profile and one fixed in advance.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {A B : ℕ → ℝ} {d : ℝ} {h m i j : ℕ}

/-- Unused mass after accounting for indices one through j. -/
def rest (A : ℕ → ℝ) (j : ℕ) : ℝ := 1 - ∑ i ∈ Icc 1 j, A i

@[simp] lemma rest_zero (A : ℕ → ℝ) : rest A 0 = 1 := by simp [rest]

lemma rest_step (A : ℕ → ℝ) (j : ℕ) : rest A (j+1) = rest A j - A (j+1) := by
  rw [rest, sum_Icc_succ_top (by omega), rest, sub_add_eq_sub_sub]

@[simp] lemma rest_one (A : ℕ → ℝ) : rest A 1 = 1 - A 1 := by simp [rest]

lemma rest_anti (ha : ∀ i, 0 ≤ A i) (hij : i ≤ j) : rest A j ≤ rest A i := by
  unfold rest
  exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hij)
    (fun t _ _ => ha t)) _

lemma rest_diff (A : ℕ → ℝ) (hij : i ≤ j) :
    rest A i - rest A j = ∑ t ∈ Icc (i+1) j, A t := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hs ih =>
    rw [rest_step, sum_Icc_succ_top (by omega), ← ih]
    ring

lemma reflected (f : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Icc 1 (m-1), f i (m-i) = ∑ i ∈ Icc 1 (m-1), f (m-i) i := by
  refine sum_bij (fun i _ => m-i) ?_ ?_ ?_ ?_
  · simp only [mem_Icc]; intros; omega
  · simp only [mem_Icc]; intros; omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨m-j, mem_Icc.mpr ⟨by omega,by omega⟩, by omega⟩
  · intro i hi
    rw [mem_Icc] at hi
    rw [show m-(m-i) = i by omega]

/-- Initial segment of a scaled partition. -/
structure Segment (h : ℕ) (A B : ℕ → ℝ) (d : ℝ) : Prop where
  left : ∀ i, 0 ≤ A i
  right : ∀ i, 0 ≤ B i
  first : A 1 + B 1 = 1+d
  step : ∀ j, 2 ≤ j → j ≤ h → A j + B j = ∑ i ∈ Icc 1 (j-1), A i * B (j-i)

namespace Segment

variable (f : Segment h A B d)
include f

lemma flip : Segment h B A d where
  left := f.right
  right := f.left
  first := by rw [add_comm, f.first]
  step := by
    intro j hj hu
    rw [add_comm, f.step j hj hu, reflected (fun i k => A i * B k)]
    exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Summing the convolution equations through index m. -/
lemma cumulative (hm : 1 ≤ m) (hmh : m ≤ h) :
    ∑ i ∈ Icc 1 m, B i * rest A (m-i) = d + rest A m := by
  induction m, hm using Nat.le_induction with
  | base => simp; linarith [f.first]
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega), Nat.sub_self, rest_zero, mul_one]
    have he : ∑ i ∈ Icc 1 m, B i * rest A (m+1-i) =
        (∑ i ∈ Icc 1 m, B i * rest A (m-i)) - ∑ i ∈ Icc 1 m, B i * A (m+1-i) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have := mem_Icc.mp hi
      rw [show m+1-i = m-i+1 by omega, rest_step, mul_sub]
    have hs := f.flip.step (m+1) (by omega) hmh
    rw [Nat.add_sub_cancel] at hs
    rw [he, ih (by omega), ← hs, rest_step A m]
    ring

lemma available (hm : 2 ≤ m) (hmh : m ≤ h) :
    A m + B m ≤ d + rest A (m-1) * rest B (m-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
  have he := f.cumulative (m := j+1) (by omega) hmh
  rw [sum_Icc_succ_top (by omega), Nat.sub_self, rest_zero, mul_one, rest_step A j] at he
  have hl : (∑ i ∈ Icc 1 j, B i) * rest A j ≤ ∑ i ∈ Icc 1 j, B i * rest A (j+1-i) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (rest_anti f.left ?_) (f.right i)
    have := mem_Icc.mp hi
    omega
  rw [Nat.add_sub_cancel]
  unfold rest at *
  linarith

lemma beyond (hh : 1 ≤ h) (he : rest A h * rest B h = 0) :
    ∑ i ∈ Icc 1 h, ∑ j ∈ Icc (h-i+1) h, B i * A j = d := by
  simp_rw [← mul_sum, ← rest_diff A (Nat.sub_le h _), mul_sub]
  rw [sum_sub_distrib, f.cumulative hh le_rfl, ← sum_mul]
  unfold rest at *
  linarith

end Segment

end

end TruthMines.NonOverlappingCodes.SecondOrder

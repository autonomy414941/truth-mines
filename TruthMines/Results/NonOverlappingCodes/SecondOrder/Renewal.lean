/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Greedy

/-!
# Estimating the right counts by a renewal identity

Subtract t times the preceding cumulative equation. A gap of -d
at each of the first k indices then contributes d times a preceding
right count. The other terms admit a geometric bound.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {A B : ℕ → ℝ} {k m n : ℕ} {t d : ℝ}

private lemma geometric (ht : 0 < t) (ht' : t ≤ 2/3) (hk : k+1 ≤ m) :
    ∑ i ∈ Icc (k+1) (m-1), t^i ≤ 3*t^(k+1) := by
  have hh (j : ℕ) (hj : k ≤ j) :
      ∑ i ∈ Icc (k+1) j, t^i ≤ 3*(t^(k+1)-t^(j+1)) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hs ih =>
      rw [sum_Icc_succ_top (by omega), pow_succ t (j+1)]
      linarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ t^(j+1) by positivity)]
  exact (hh (m-1) (by omega)).trans (by linarith [show 0 ≤ t^(m-1+1) by positivity])

private lemma split_at (f : ℕ → ℝ) (hkm : k+1 ≤ m) :
    ∑ i ∈ Icc 1 (m-1), f i =
      (∑ i ∈ Icc 1 k, f i) + ∑ i ∈ Icc (k+1) (m-1), f i := by
  have hh := rest_diff f (show k ≤ m-1 by omega)
  unfold rest at hh
  linarith

namespace Segment

variable (f : Segment n A B d)
include f

lemma gap_identity (hm : 2 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    B m + ∑ i ∈ Icc 1 (m-1), gap A t i * B (m-i) = (1-t)*d + gap A t m := by
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
  have ht := f.cumulative (m := j+1) (by omega) hmn
  rw [sum_Icc_succ_top (by omega), Nat.sub_self, rest_zero, mul_one] at ht
  have ht' := f.cumulative (m := j) (by omega) (by omega)
  rw [reflected (fun i r => gap A t i * B r), Nat.add_sub_cancel]
  have he : ∑ i ∈ Icc 1 j, gap A t (j+1-i) * B i =
      (∑ i ∈ Icc 1 j, B i * rest A (j+1-i)) - t * ∑ i ∈ Icc 1 j, B i * rest A (j-i) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    rw [gap, show j+1-i-1 = j-i by omega]
    ring
  rw [he, ht', gap, Nat.add_sub_cancel]
  linarith

lemma right_mass (hx : ∀ i, 0 ≤ rest A i ∧ rest A i ≤ t^i)
    (hm : 1 ≤ m) (hmn : m ≤ n) : B m ≤ d+t^m := by
  have hu := single_le_sum (f := fun i => B i * rest A (m-i))
    (fun i (_ : i ∈ Icc 1 m) => mul_nonneg (f.right i) (hx _).1)
    (mem_Icc.mpr ⟨hm, le_rfl⟩)
  rw [Nat.sub_self, rest_zero, mul_one, f.cumulative hm hmn] at hu
  exact hu.trans (add_le_add_right (hx _).2 _)

private lemma late_error (ht : 0 < t) (ht' : t ≤ 2/3) (hd : 0 < d)
    (hx : ∀ i, 0 ≤ rest A i ∧ rest A i ≤ t^i) (hk : k+1 ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Icc (k+1) (m-1), gap A t i * B (m-i) ≤ 3*t^(k+1)*d + (m-1:ℝ)*t^m := by
  calc
    _ ≤ ∑ i ∈ Icc (k+1) (m-1), (t^i*d + t^m) := by
      refine sum_le_sum fun i hi => ?_
      have := mem_Icc.mp hi
      have hh : gap A t i ≤ t^i :=
        (sub_le_self _ (mul_nonneg ht.le (hx _).1)).trans (hx _).2
      refine (mul_le_mul hh (f.right_mass hx (by omega) (by omega)) (f.right _) (by positivity)).trans ?_
      rw [mul_add, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ m)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right (geometric ht ht' hk) hd.le)
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [Nat.card_Icc]
      have h : m-1+1-(k+1) ≤ m-1 := by omega
      have hh := (Nat.cast_le (α := ℝ)).mpr h
      rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hh

lemma right_gain (ht : 0 < t) (ht' : t ≤ 2/3) (hd : 0 < d)
    (hx : ∀ i, 0 ≤ rest A i ∧ rest A i ≤ t^i)
    (hg : ∀ i, 1 ≤ i → i ≤ k → gap A t i = -d)
    (hsmall : t^(k+1) ≤ 8*d) (hmass : (m:ℝ)*t^m ≤ 4*d^2)
    (hm : 2 ≤ m) (hk : k+1 ≤ m) (hmn : m ≤ n) :
    (1-t)*d + d*(∑ i ∈ Icc 1 k, B (m-i)) - 28*d^2 ≤ B m := by
  have he := f.gap_identity hm hmn t
  rw [split_at _ hk] at he
  have hu : ∑ i ∈ Icc 1 k, gap A t i * B (m-i) = -d * ∑ i ∈ Icc 1 k, B (m-i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [hg i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  rw [hu] at he
  have hl : -t^m ≤ gap A t m := by
    have hh := mul_le_mul_of_nonneg_left (hx (m-1)).2 ht.le
    rw [← pow_succ', Nat.sub_add_cancel (by omega)] at hh
    unfold gap
    linarith [(hx m).1]
  linarith only [he, hl, hmass, f.late_error ht ht' hd hx hk hmn,
    mul_le_mul_of_nonneg_right hsmall hd.le]

end Segment

end

end TruthMines.NonOverlappingCodes.SecondOrder

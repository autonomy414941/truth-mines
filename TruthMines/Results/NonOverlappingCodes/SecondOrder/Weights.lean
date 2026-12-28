/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Excess

/-!
# A convolution estimate on the backward weights

At each distance the weight is the larger of two convolutions.
Expand around the constant 1-c and bound the accumulated error
by the convolution of the positive costs with the weights themselves.
A second application preserves the factor 1-c in the logarithmic term.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {A B W : ℕ → ℝ} {c d : ℝ} {h m : ℕ}

def applySeq (A W : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 m, A i * W (m-i)

@[simp] lemma apply_zero (A W : ℕ → ℝ) : applySeq A W 0 = 0 := by simp [applySeq]

lemma apply_succ (A W : ℕ → ℝ) (j : ℕ) :
    applySeq A W (j+1) = (∑ i ∈ Icc 1 j, A i * W (j+1-i)) + A (j+1) * W 0 := by
  rw [applySeq, sum_Icc_succ_top (by omega), Nat.sub_self]

lemma interchange (A E W : ℕ → ℝ) (m : ℕ) :
    applySeq A (applySeq E W) m = applySeq E (applySeq A W) m := by
  unfold applySeq
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun v _ => ⟨v.2,v.1⟩) ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_Icc]; intros; omega
  · intro i _ j _ he
    cases i; cases j; simpa using And.symm (by simpa using he : _ ∧ _)
  · intro i hi
    simp only [mem_sigma, mem_Icc] at hi
    exact ⟨⟨i.2,i.1⟩, by simp only [mem_sigma, mem_Icc]; omega, rfl⟩
  · intro i _
    simp only [Nat.sub_sub, add_comm i.1 i.2, mul_left_comm]

structure Weights (h : ℕ) (A B W : ℕ → ℝ) : Prop where
  start : W 0 = 1
  nonneg : ∀ i, 0 ≤ W i
  step : ∀ i, 1 ≤ i → i ≤ h → W i = max (applySeq A W i) (applySeq B W i)

namespace Weights

variable (w : Weights h A B W)
include w

lemma flip : Weights h B A W :=
  ⟨w.start, w.nonneg, fun i hi hu => (w.step i hi hu).trans (max_comm _ _)⟩

lemma unit (f : Capped h A B c d) (hmh : m ≤ h) : W m ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · rw [hm, w.start]
    have aux (D : ℕ → ℝ) (hd : ∀ i, 0 ≤ D i) (hc : 0 ≤ rest D m) :
        applySeq D W m ≤ 1 := by
      refine le_trans (b := ∑ i ∈ Icc 1 m, D i) (sum_le_sum fun i hi => ?_) (sub_nonneg.mp hc)
      have := mem_Icc.mp hi
      exact mul_le_of_le_one_right (hd i) (ih (m-i) (by omega) (by omega))
    rw [w.step _ (by omega) hmh]
    exact max_le (aux A f.left (f.rem_nonneg hmh)) (aux B f.right (f.flip.rem_nonneg hmh))

private lemma branch {E : ℕ → ℝ} (ha : ∀ i, 0 ≤ A i)
    (he : ∀ i, 0 ≤ E i) (hc : excess A c (m+1) ≤ E (m+1)) (hu : m+1 ≤ h)
    (ih : ∀ i, 1 ≤ i → i ≤ m → W i ≤ 1-c + applySeq E W i) :
    applySeq A W (m+1) ≤ 1-c + applySeq E W (m+1) := by
  have hh : ∑ i ∈ Icc 1 m, A i * W (m+1-i) ≤
      (∑ i ∈ Icc 1 m, A i) * (1-c) + applySeq A (applySeq E W) (m+1) := by
    rw [apply_succ A (applySeq E W), apply_zero, mul_zero, add_zero, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have := mem_Icc.mp hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ih _ (by omega) (by omega)) (ha i)
  rw [interchange] at hh
  have ht : applySeq E (applySeq A W) (m+1) ≤ ∑ i ∈ Icc 1 m, E i * W (m+1-i) := by
    rw [apply_succ, apply_zero, mul_zero, add_zero]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (he _)
    have := mem_Icc.mp hi
    exact (le_max_left _ _).trans (w.step (m+1-i) (by omega) (by omega)).ge
  have hx := (le_max_right _ _).trans hc
  change A (m+1) - (1-c) * rest A (m+1-1) ≤ E (m+1) at hx
  rw [Nat.add_sub_cancel, rest] at hx
  rw [apply_succ, apply_succ E W, w.start]
  linarith

lemma expansion (f : Capped h A B c d) (hm : 1 ≤ m) (hmh : m ≤ h) :
    W m ≤ 1-c + applySeq (cost A B c) W m := by
  have he (i : ℕ) : 0 ≤ cost A B c i := (le_max_left _ _).trans (le_max_left _ _)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
    rw [w.step _ hm hmh]
    have ht (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :=
      ih i (by omega) hi (by omega)
    exact max_le (w.branch f.left he (le_max_left _ _) hmh ht)
      (w.flip.branch f.right he (le_max_right _ _) hmh ht)

lemma bound (f : Capped h A B c d) {E : ℝ} (hb : ∑ i ∈ Icc 1 h, cost A B c i ≤ E)
    (hm : 1 ≤ m) (hmh : m ≤ h) :
    W m ≤ 1-c + d + (1-c + E)*E := by
  have he (i : ℕ) : 0 ≤ cost A B c i := (le_max_left _ _).trans (le_max_left _ _)
  have he0 : 0 ≤ E := le_trans (sum_nonneg fun i _ => he i) hb
  have hlo : 0 ≤ 1-c+E := by linarith [f.hi]
  have sub {i : ℕ} (hi : i ≤ h) : ∑ j ∈ Icc 1 i, cost A B c j ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hi) fun j _ _ => he j).trans hb
  have crude (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ h) : W i ≤ 1-c + E := by
    refine (w.expansion f hi hu).trans (add_le_add_right ((sum_le_sum fun j hj => ?_).trans (sub hu)) _)
    exact mul_le_of_le_one_right (he j) (w.unit f (by omega))
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
  have hh : ∑ i ∈ Icc 1 j, cost A B c i * W (j+1-i) ≤ E*(1-c+E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub (i := j) (by omega)) hlo)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have := mem_Icc.mp hi
    exact mul_le_mul_of_nonneg_left (crude _ (by omega) (by omega)) (he i)
  have hc : cost A B c (j+1) ≤ d := max_le (f.charge_le hm hmh) (f.flip.charge_le hm hmh)
  refine (w.expansion f hm hmh).trans ?_
  rw [apply_succ, w.start]
  linarith

end Weights

end

end TruthMines.NonOverlappingCodes.SecondOrder

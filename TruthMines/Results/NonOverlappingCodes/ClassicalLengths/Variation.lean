/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Renewal

/-!
# A finite change in the left polynomial

For a first departure strictly beyond k, it suffices to sign
the first variation of the classical recurrence through n-k-1.
The comparison uses the full change in the right sequence, even
if the later left coefficients are large.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

/-- Solve the inhomogeneous recurrence with classical left levels. -/
def solve (k : ℕ) (t : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  b 0 * v k t j + applySeq b (v k t) j

lemma solve_eq (k : ℕ) (ht : 0 ≤ t) (b : ℕ → ℝ) (j : ℕ) :
    solve k t b j = b j + applySeq (kernel k t) (solve k t b) j := by
  cases j with
  | zero => simp [solve]
  | succ j =>
    have he : applySeq (kernel k t) (solve k t b) (j+1) =
        b 0 * applySeq (kernel k t) (v k t) (j+1) +
        applySeq b (applySeq (kernel k t) (v k t)) (j+1) := by
      rw [interchange b]
      unfold applySeq
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold solve applySeq
      ring
    rw [he, ← v_step _ ht (by omega : 1 ≤ j+1), solve, apply_succ b, apply_succ b, apply_zero,
      v_zero, mul_zero, mul_one, add_zero]
    have hs : ∑ i ∈ Icc 1 j, b i * applySeq (kernel k t) (v k t) (j+1-i) =
        ∑ i ∈ Icc 1 j, b i * v k t (j+1-i) := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_Icc.mp hi
      rw [← v_step _ ht (by omega : 1 ≤ j+1-i)]
    rw [hs]
    ring

def source (t : ℝ) : ℕ → ℝ
  | 0 => -1
  | 1 => 2*t
  | _+2 => 0

def classicalRight (k : ℕ) (t : ℝ) := solve k t (source t)

def variation (k : ℕ) (t : ℝ) := solve k t (classicalRight k t)

@[simp] lemma right_zero (k : ℕ) (t : ℝ) : classicalRight k t 0 = -1 := by
  simp [classicalRight,solve,source]

lemma right_succ (k : ℕ) (t : ℝ) (j : ℕ) :
    classicalRight k t (j+1) = 2*t*v k t j - v k t (j+1) := by
  rw [classicalRight, solve, applySeq, sum_start _ (by omega : 1 ≤ j+1), source, source,
    Nat.add_sub_cancel]
  have hz : ∑ i ∈ Icc 2 (j+1), source t i * v k t (j+1-i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_Icc.mp hi
    obtain ⟨u,rfl⟩ : ∃ u, i = u+2 := ⟨i-2, by omega⟩
    simp [source]
  rw [hz]
  ring

lemma right_one (hk : 1 ≤ k) (t : ℝ) : classicalRight k t 1 = t := by
  rw [right_succ, v_zero, v_early t le_rfl hk, pow_one]
  ring

lemma right_short (hi : 2 ≤ i) (hik : i ≤ k) (t : ℝ) : classicalRight k t i = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by omega⟩
  rw [right_succ, v_early t (by omega : 1 ≤ j) (by omega), v_early t (by omega : 1 ≤ j+1) hik,
    pow_succ]
  ring

lemma Root.right_late (p : Root k n d t) (hi : k+1 ≤ i) :
    classicalRight k t i = d * v k t (i-k-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by omega⟩
  have := p.large
  rw [right_succ, v_late t (by omega : 1 ≤ k) (by omega), p.root,
    show j+1-k-1=j-k by omega]
  ring

variable {A R : ℕ → ℝ}

private lemma first_change (ht : 0 ≤ t)
    (he : R j = source t j + applySeq A R j) :
    let V := applySeq (A - kernel k t) (variation k t)
    R j - classicalRight k t j =
      V j + applySeq A (R - classicalRight k t) j - applySeq (kernel k t) V j := by
  intro V
  have hv : V j = applySeq (A-kernel k t) (classicalRight k t) j +
      applySeq (kernel k t) V j := by
    unfold V
    rw [interchange (kernel k t)]
    unfold applySeq
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add, variation, solve_eq k ht (classicalRight k t) (j-i)]
    rfl
  have hr : classicalRight k t j = source t j + applySeq (kernel k t) (classicalRight k t) j :=
    solve_eq k ht _ _
  have hs : applySeq (A-kernel k t) (classicalRight k t) j +
      applySeq A (R - classicalRight k t) j =
      applySeq A R j - applySeq (kernel k t) (classicalRight k t) j := by
    unfold applySeq
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  linarith

theorem extended_le (ht : 0 ≤ t)
    (he : ∀ j, j ≤ n → R j = source t j + applySeq A R j)
    (hs : ∀ i, 1 ≤ i → i ≤ k → A i = t^i) (ha : ∀ i, 0 ≤ A i)
    (hd : ∀ i, i ≤ n-k-1 → variation k t i ≤ 0) :
    R n ≤ classicalRight k t n := by
  let V := applySeq (A - kernel k t) (variation k t)
  have hlo (i : ℕ) (hi : 1 ≤ i) : kernel k t i ≤ A i := by
    unfold kernel scaled initial
    by_cases h : i ≤ k
    · simp [h, hs i hi h]
    · simpa [h] using ha i
  have hV (j : ℕ) (hj : j ≤ n) : V j ≤ 0 := by
    refine sum_nonpos fun i hi => ?_
    have hh := mem_Icc.mp hi
    rw [Pi.sub_apply]
    by_cases h : i ≤ k
    · simp [kernel,scaled,initial,h,hs i hh.1 h]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlo i hh.1)) (hd _ (by omega))
  have hr (j : ℕ) (hj : j ≤ n) : R j - classicalRight k t j ≤ V j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hh := first_change (k := k) ht (he j hj)
      change R j - classicalRight k t j =
        V j + applySeq A (R - classicalRight k t) j - applySeq (kernel k t) V j at hh
      rw [hh]
      refine sub_le_iff_le_add.mpr (add_le_add_right (sum_le_sum fun i hi => ?_) _)
      have := mem_Icc.mp hi
      exact (mul_le_mul_of_nonneg_left (ih (j-i) (by omega) (by omega)) (ha i)).trans
        (mul_le_mul_of_nonpos_right (hlo i this.1) (hV (j-i) (by omega)))
  exact sub_nonpos.mp ((hr n le_rfl).trans (hV n le_rfl))

end

end TruthMines.NonOverlappingCodes.ClassicalLengths

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Scaled

/-!
# Compressing longer blocks at a fixed left root

Let `b` be the original right sequence, with constant term `-1`. Its
quotient by `1-(1-u)X-uX² = (1-X)(1+uX)` has coefficients `prefixSum`
(indexed by length, starting with length one). The effect of moving
left mass from level i to level two is a difference of these coefficients.
The quotient involves the *original* right sequence and the *trial* left
polynomial, so this is an identity for a finite change.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

open Finset
noncomputable section

private def increment (u : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | j+1 => b (j+1) - u * increment u b j

private def prefixSum (u : ℝ) (b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, increment u b j

private lemma pref_zero (u : ℝ) (b : ℕ → ℝ) : prefixSum u b 0 = 0 := by
  simp [prefixSum]

private lemma pref_succ (u : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    prefixSum u b (m+1) = prefixSum u b m + increment u b m :=
  sum_range_succ _ _

private lemma pref_rec (u : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    prefixSum u b (m+1) =
      (1-u) * prefixSum u b m + u * prefixSum u b (m-1) + b m := by
  cases m with
  | zero => simp [pref_succ, pref_zero, increment]
  | succ m =>
    rw [pref_succ, pref_succ, Nat.add_sub_cancel, increment]
    ring

private lemma pref_delay (u : ℝ) (b : ℕ → ℝ) (i j : ℕ) :
    prefixSum u b (j+1-i) =
      (1-u) * prefixSum u b (j-i) + u * prefixSum u b (j-1-i) + delay b i j := by
  by_cases hij : i ≤ j
  · rw [show j+1-i = j-i+1 by omega, show j-1-i = j-i-1 by omega,
      pref_rec, delay, ite_eq_left hij]
  · simp [Nat.sub_eq_zero_of_le (by omega : j+1 ≤ i),
      Nat.sub_eq_zero_of_le (by omega : j ≤ i),
      Nat.sub_eq_zero_of_le (by omega : j-1 ≤ i), delay, hij, pref_zero]

namespace Scaled

variable {n : ℕ} {a b : ℕ → ℝ} {u d z : ℝ} (f : Scaled n a b)
include f

private lemma difference (hl : a 1 = 1-u) (hr : b 1 = d+u) {m : ℕ} (hm : m ≤ n) :
    trial u d u m - b m = ∑ i ∈ Icc 3 (n-1), a i *
      (prefixSum u b (m-1) - prefixSum u b (m+1-i)) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [sum_eq_zero]
    · simp [trial, f.start]
    · intro i hi
      have := mem_Icc.mp hi
      simp [Nat.sub_eq_zero_of_le (by omega : 1 ≤ i), pref_zero]
  | one =>
    rw [sum_eq_zero]
    · simp [trial, hr]
    · intro i hi
      have := mem_Icc.mp hi
      simp [Nat.sub_eq_zero_of_le (by omega : 2 ≤ i), pref_zero]
  | more m h0 h1 =>
    have hstep := f.sep_two hm
    rw [hl] at hstep
    have ha := f.total_three
    rw [hl] at ha
    specialize h0 (by omega)
    specialize h1 (by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [trial, show m+2-1 = m+1 by omega]
    calc
      _ = (1-u) * (trial u d u (m+1) - b (m+1)) + u * (trial u d u m - b m) +
          (∑ i ∈ Icc 3 (n-1), a i) * b m -
          ∑ i ∈ Icc 3 (n-1), a i * delay b i (m+2) := by
        rw [ha]
        linarith
      _ = _ := by
        rw [h1, h0, mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib,
          ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [pref_rec u b m, pref_delay u b i (m+2),
          show m+2-1 = m+1 by omega]
        ring

end Scaled

namespace Scaled

variable {n : ℕ} {a b : ℕ → ℝ} {u d z : ℝ} (f : Scaled n a b) (h : Scale n u d z)
include f h

private lemma inc_bounds (hr : b 1 = d+u) {j : ℕ} (hj : j ≤ n) :
    -1 ≤ increment u b j ∧ increment u b j ≤ 3*d := by
  have hd := h.dpos
  induction j with
  | zero =>
    rw [increment, f.start]
    constructor <;> linarith
  | succ j ih =>
    specialize ih (by omega)
    rw [increment]
    constructor
    · nlinarith [f.right (j+1) (by omega) hj, h.u12, h.upper,
        mul_le_mul_of_nonneg_left ih.2 h.nonneg]
    · linarith [f.right_le hj, h.ud, mul_le_mul_of_nonneg_left ih.1 h.nonneg]

private lemma pref_bound (hr : b 1 = d+u) {k j : ℕ} (hk : k+1 ≤ n) (hj : j ≤ k+1) :
    prefixSum u b (k+1) - prefixSum u b j ≤ k * (3*d) := by
  have hd := h.dpos
  induction k with
  | zero =>
    interval_cases j <;> simp [pref_succ, pref_zero, increment, f.start]
  | succ k ih =>
    by_cases he : j = k+1+1
    · rw [he, sub_self]
      positivity
    · rw [pref_succ]
      push_cast
      linarith [ih (by omega) (by omega), (f.inc_bounds h hr (j := k+1) (by omega)).2]

private lemma pref_peak (hr : b 1 = d+u) {k j : ℕ} (hk : k+1 ≤ n) (hj : j ≤ k+2) (hj1 : 1 ≤ j)
    (hb : d/4 ≤ b (k+1)) :
    prefixSum u b j ≤ prefixSum u b (k+2) := by
  by_cases he : j = k+2
  · rw [he]
  have hsum : ∀ t : ℕ, t ≤ k →
      prefixSum u b (t+1) + u * prefixSum u b t ≤
      prefixSum u b (k+1) + u * prefixSum u b k := by
    intro t ht
    clear hj he hb
    induction k, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih =>
      have hm := pref_rec u b (r+1)
      rw [Nat.add_sub_cancel] at hm
      linarith [ih (by omega), f.right (r+1) (by omega) (by omega)]
  have hs' : 0 ≤ increment u b (k+1) := by
    rw [increment]
    nlinarith [h.u12, h.dpos,
      mul_le_mul_of_nonneg_left (f.inc_bounds h hr (j := k) (by omega)).2 h.nonneg]
  have hm := pref_rec u b (k+1)
  rw [Nat.add_sub_cancel] at hm
  have hp := pref_succ u b (k+1)
  have hfirst : 1 ≤ j → prefixSum u b j ≤ prefixSum u b (k+2) := by
    intro hj1
    obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    have hu : u * increment u b i ≤ d/4 := by
      nlinarith [h.u12, h.dpos,
        mul_le_mul_of_nonneg_left (f.inc_bounds h hr (j := i) (by omega)).2 h.nonneg]
    apply le_of_mul_le_mul_left _ (show 0 < 1+u by linarith [h.nonneg])
    linarith [hsum i (by omega), mul_nonneg h.nonneg hs',
      congrArg (fun x => u*x) (pref_succ u b i), congrArg (fun x => u*x) hp]
  exact hfirst hj1

private lemma back_bound (hl : a 1 = 1-u) (hr : b 1 = d+u)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j+1 ≤ n) :
    12 * b (j+1) ≤ 11 * b j + 2*d := by
  have hstep := f.backward hj hjn
  rw [hl] at hstep
  linarith [mul_le_mul_of_nonneg_right h.u12 (sub_nonneg.mpr (f.right_le (j := j) (by omega))),
    h.ud]

private lemma late_bound (hl : a 1 = 1-u) (hr : b 1 = d+u) (hm : 9/10*d ≤ b n) :
    13/20*d ≤ b (n-2) ∧ d/4 ≤ b (n-3) := by
  have hn := h.length
  have h1 := f.back_bound h hl hr (j := n-1) (by omega) (by omega)
  have h2 := f.back_bound h hl hr (j := n-2) (by omega) (by omega)
  have h3 := f.back_bound h hl hr (j := n-3) (by omega) (by omega)
  rw [show n-1+1 = n by omega] at h1
  rw [show n-2+1 = n-1 by omega] at h2
  rw [show n-3+1 = n-2 by omega] at h3
  constructor <;> linarith [h.dpos]

private lemma thin_bound (hl : a 1 = 1-u) (hr : b 1 = d+u)
    (hthin : u - a 2 ≤ 3/8*z^2) :
    17/20*d ≤ b (n-2) := by
  have hn := h.length
  have hd := h.dpos
  have hs : trial u d u (n-2) - b (n-2) ≤ (u - a 2) * ((n-4 : ℕ) * (3*d)) := by
    rw [f.difference hl hr (by omega : n-2 ≤ n)]
    have ht := f.total_three
    rw [hl, show 1 - (1-u) = u by ring] at ht
    rw [← ht, sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (f.left i)
    have := mem_Icc.mp hi
    rw [show n-2-1 = n-4+1 by omega]
    exact f.pref_bound h hr (by omega) (by omega)
  have hn' : 11 ≤ (n:ℝ) := by exact_mod_cast hn
  have hz : (3/8*z^2) * ((n-4:ℕ) * 3 : ℝ) ≤ 1/15 := by
    rw [Nat.cast_sub (by omega : 4 ≤ n)]
    push_cast
    have hq : (n:ℝ)^2 * z^2 ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by positivity) h.pos.le) h.mesh
    have hp : (3/8 : ℝ) * ((n:ℝ)-4)*3 ≤ n^2/15 := by
      nlinarith [sq_nonneg ((n:ℝ)-11)]
    linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg z)]
  linarith only [hs, h.trial_lower (m := n-2) (by omega), mul_le_mul_of_nonneg_right h.u12 hd.le,
    mul_le_mul_of_nonneg_right hz hd.le, mul_le_mul_of_nonneg_right hthin
      (show 0 ≤ ((n-4:ℕ):ℝ) * (3*d) by positivity)]

/-- The gap to the real two-level profile covers the rounding cost,
including when there is less than one mesh unit of mass to move. -/
theorem compress (hl : a 1 = 1-u) (hr : b 1 = d+u) (hm : 9/10*d ≤ b n) :
    b n + (3/5)*d * min (u-a 2) (z^2/4) ≤ trial u d u n := by
  have hn := h.length
  have hd := h.dpos
  have hb := f.late_bound h hl hr hm
  have hs : d * (3/5) * min (u-a 2) (z^2/4) ≤ (u-a 2) * (b (n-2) - d/4) := by
    have ht := f.total_three
    rw [hl, show 1 - (1-u) = u by ring] at ht
    have ha : 0 ≤ u-a 2 := ht ▸ sum_nonneg (fun i _ => f.left i)
    by_cases hthin : u - a 2 ≤ 3/8*z^2
    · linarith only [mul_le_mul_of_nonneg_left (f.thin_bound h hl hr hthin) ha,
        mul_le_mul_of_nonneg_left (min_le_left (u-a 2) (z^2/4)) hd.le]
    · linarith only [mul_le_mul_of_nonneg_left hb.1 ha,
        mul_le_mul_of_nonneg_left (min_le_right (u-a 2) (z^2/4)) hd.le,
        mul_le_mul_of_nonneg_left (le_of_not_ge hthin) hd.le]
  have hw : (u-a 2) * (b (n-2) - d/4) ≤ trial u d u n - b n := by
    have ht := f.total_three
    rw [hl, show 1 - (1-u) = u by ring] at ht
    rw [f.difference hl hr le_rfl, ← ht, sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (f.left i)
    have := mem_Icc.mp hi
    have hp : prefixSum u b (n+1-i) ≤ prefixSum u b (n-2) := by
      rw [show n-2 = n-4+2 by omega]
      apply f.pref_peak h hr (by omega) (by omega) (by omega)
      rw [show n-4+1 = n-3 by omega]
      exact hb.2
    rw [show n-1 = n-2+1 by omega, pref_succ, show n-2 = n-3+1 by omega, increment]
    rw [show n-2 = n-3+1 by omega] at hp
    nlinarith [h.u12, mul_le_mul_of_nonneg_left
      (f.inc_bounds h hr (j := n-3) (by omega)).2 h.nonneg]
  linarith

end Scaled
end

end TruthMines.NonOverlappingCodes.TwoLevel

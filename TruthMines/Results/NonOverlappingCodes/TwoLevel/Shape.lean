/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Rounding

/-!
# Shape of the two-level objective

An induction on divided differences proves the signs needed for
tangents and midpoint comparisons without expanding the polynomial.
The midpoint comparison saves a candidate in the final integer maximum.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

private lemma slope_zero (u d : ℝ) (j : ℕ) :
    slope u d 0 (j+3) = (1-u)^j * (((j:ℝ)+1)*(d+u)-(1-u)) := by
  have ht : ∀ i : ℕ, trial u d 0 (i+1) = (1-u)^i * (d+u) := by
    intro i
    induction i with
    | zero => simp [trial]
    | succ i ih => rw [trial, ih, pow_succ]; ring
  induction j with
  | zero => simp [slope, trial]; ring
  | succ j ih =>
    rw [slope, ih, ht (j+1), pow_succ]
    push_cast
    ring

private lemma rem_zero (u d : ℝ) (j : ℕ) :
    remTerm u d 0 0 (j+5) =
      (1-u)^j * ((j:ℝ)+2) * (((j:ℝ)+1)*(d+u) - 2*(1-u)) / 2 := by
  induction j with
  | zero => norm_num [remTerm, slope, trial]; ring
  | succ j ih =>
    rw [remTerm, ih, slope_zero u d (j+1), pow_succ]
    push_cast
    ring

variable {n : ℕ} {u d : ℝ}

/-- The second coefficient at zero has the correct sign all the way
up to length n. -/
private lemma rem_zero_nonpos (ha : 0 ≤ 1-u) (hb : 0 ≤ d+u)
    (hs : ((n:ℝ)-4)*(d+u) ≤ 2*(1-u)) {j : ℕ} (hj : j ≤ n) :
    remTerm u d 0 0 j ≤ 0 := by
  by_cases hj5 : 5 ≤ j
  · obtain ⟨i,rfl⟩ : ∃ i, j = i+5 := ⟨j-5, by omega⟩
    rw [rem_zero]
    have hi : (i:ℝ)+5 ≤ n := by exact_mod_cast hj
    have hh : ((i:ℝ)+1)*(d+u) - 2*(1-u) ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh) (by norm_num)
  · interval_cases j <;> norm_num [remTerm, slope, trial]

private lemma shape (ha : 0 ≤ 1-u) (hb : 0 ≤ d+u)
    (hs : ((n:ℝ)-4)*(d+u) ≤ 2*(1-u)) {j : ℕ} (hj : j ≤ n) :
    (∀ t p : ℝ, 0 ≤ t → 0 ≤ p → remTerm u d t p j ≤ remTerm u d 0 0 j) ∧
    (∀ t : ℝ, 0 ≤ t → slope u d t j ≤ slope u d 0 j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hrem : ∀ t p : ℝ, 0 ≤ t → 0 ≤ p → remTerm u d t p j ≤ remTerm u d 0 0 j := by
      intro t p ht hp
      match j with
      | 0 | 1 => simp [remTerm]
      | i+2 =>
        rw [remTerm, remTerm, zero_mul, add_zero]
        have h1 := (ih (i+1) (by omega) (by omega)).1 t p ht hp
        have h2 := ((ih i (by omega) (by omega)).1 t p ht hp).trans
          (rem_zero_nonpos ha hb hs (by omega))
        have h3 := (ih i (by omega) (by omega)).2 t ht
        linarith only [mul_le_mul_of_nonneg_left h1 ha,
          mul_nonpos_of_nonneg_of_nonpos hp h2, h3]
    refine ⟨hrem, ?_⟩
    intro t ht
    rcases ht.eq_or_lt with he | hp
    · rw [← he]
    have hl := (hrem t 0 ht le_rfl).trans (rem_zero_nonpos ha hb hs hj)
    have hr := (hrem 0 t le_rfl ht).trans (rem_zero_nonpos ha hb hs hj)
    apply le_of_mul_le_mul_left _ hp
    linarith only [expansion u d t 0 j, expansion u d 0 t j,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hl,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hr]

private lemma rem_mono (ha : 0 ≤ 1-u) (hb : 0 ≤ d+u)
    (hs : ((n:ℝ)-4)*(d+u) ≤ 2*(1-u)) {t p q : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hpq : p ≤ q)
    {j : ℕ} (hj : j ≤ n) : remTerm u d t q j ≤ remTerm u d t p j := by
  induction j using Nat.twoStepInduction with
  | zero | one => exact le_rfl
  | more j h0 h1 =>
    have h2 := ((shape ha hb hs (j := j) (by omega)).1 t p ht hp).trans
      (rem_zero_nonpos ha hb hs (by omega))
    rw [remTerm, remTerm]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h1 (by omega)) ha)
      ((mul_le_mul_of_nonneg_left (h0 (by omega)) (hp.trans hpq)).trans
        (mul_le_mul_of_nonpos_right hpq h2))) le_rfl

theorem trial_tangent (ha : 0 ≤ 1-u) (hb : 0 ≤ d+u)
    (hs : ((n:ℝ)-4)*(d+u) ≤ 2*(1-u)) {p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) :
    trial u d p n ≤ trial u d u n + (p-u) * slope u d u n := by
  have hh := ((shape ha hb hs le_rfl).1 u p hu hp).trans (rem_zero_nonpos ha hb hs le_rfl)
  rw [expansion u d u p n]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh)

theorem trial_midpoint (ha : 0 ≤ 1-u) (hb : 0 ≤ d+u)
    (hs : ((n:ℝ)-4)*(d+u) ≤ 2*(1-u)) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hm : p+q = 2*u) (hd : slope u d u n ≤ 0) :
    trial u d q n ≤ trial u d p n := by
  have hr := rem_mono ha hb hs (by linarith : 0 ≤ u) hp hpq le_rfl
  rw [expansion u d u q n, expansion u d u p n, show q-u = -(p-u) by linarith, neg_sq]
  linarith only [mul_nonneg_of_nonpos_of_nonpos (show p-u ≤ 0 by linarith) hd,
    mul_le_mul_of_nonneg_left hr (sq_nonneg (p-u))]

end TruthMines.NonOverlappingCodes.TwoLevel

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Digits

/-!
# Greedy counts in powers of the target scale

At t = (1+1/n)/q greedily fill the remaining mass using units t^i.
The residual X_i is less than t^i. For at least the first
floor(log_q(n/4)) indices, X_i - t X_(i-1) equals -1/n exactly.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {q k n j : ℕ} {t d : ℝ}

/-- Discrepancy relative to a geometric tail. -/
def gap (A : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ := rest A i - t * rest A (i-1)

def residual (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => residual t i - (⌊residual t i / t^(i+1)⌋₊:ℝ) * t^(i+1)

def digit (t : ℝ) (i : ℕ) : ℕ := ⌊residual t (i-1) / t^i⌋₊

private lemma rem_eq (t : ℝ) (i : ℕ) : rest (scaled (digit t) t) i = residual t i := by
  induction i with
  | zero => simp [residual]
  | succ i ih => rw [rest_step, ih, residual, scaled, digit, Nat.add_sub_cancel]

private lemma residual_bound (ht : 0 < t) (i : ℕ) :
    0 ≤ residual t i ∧ residual t i ≤ t^i := by
  induction i with
  | zero => simp [residual]
  | succ i ih =>
    rw [residual]
    have h := (le_div_iff₀ (pow_pos ht (i+1))).mp
      (Nat.floor_le (div_nonneg ih.1 (pow_pos ht (i+1)).le))
    have h' := (div_lt_iff₀ (pow_pos ht (i+1))).mp
      (Nat.lt_floor_add_one (residual t i / t^(i+1)))
    constructor <;> linarith

lemma digit_bound (ht : 0 < t) (hq : 1 < q*t) (i : ℕ) (hi : 1 ≤ i) :
    digit t i < q := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  rw [digit, Nat.add_sub_cancel]
  rw [Nat.floor_lt (div_nonneg (residual_bound ht j).1 (pow_pos ht _).le), div_lt_iff₀ (by positivity)]
  rw [pow_succ]
  linarith [(residual_bound ht j).2, mul_lt_mul_of_pos_right hq (pow_pos ht j)]

lemma first_digit (ht : 0 < t) (ht' : t ≤ 2/3) : 1 ≤ digit t 1 := by
  simp only [digit, Nat.sub_self, residual, pow_one]
  rw [Nat.le_floor_iff (by positivity), Nat.cast_one, le_div_iff₀ ht]
  linarith

lemma greedy_bounds (ht : 0 < t) (j : ℕ) :
    0 ≤ rest (scaled (digit t) t) j ∧ rest (scaled (digit t) t) j ≤ t^j := by
  rw [rem_eq]
  exact residual_bound ht j

private lemma fill (ht : 0 < t) (ht' : t ≤ 2/3) (hd : 0 < d)
    (he : q*t = 1+d) (j : ℕ) : t^j - 3*d*(1-t^j) ≤ residual t j := by
  induction j with
  | zero => simp [residual]
  | succ j ih =>
    have hh := digit_bound ht (show 1 < q*t by linarith) (j+1) (by omega)
    have hx : (digit t (j+1) : ℝ)+1 ≤ q := by exact_mod_cast hh
    rw [← rem_eq, rest_step, rem_eq, scaled, pow_succ]
    linarith only [ih, mul_le_mul_of_nonneg_right hx (show 0 ≤ t^j*t by positivity),
      congrArg (fun w => t^j * w) he,
      mul_le_mul_of_nonneg_left ht' (show 0 ≤ d*t^j by positivity)]

private lemma full_digit (ht : 0 < t) (ht' : t ≤ 2/3) (hd : 0 < d)
    (he : q*t = 1+d) (hj : 1 ≤ j) (hlarge : 4*d ≤ t^j) :
    (digit t j : ℝ) = (q:ℝ)-1 := by
  have hh := digit_bound ht (show 1 < q*t by linarith) j hj
  have hq : 1 ≤ q := by omega
  have hx : q-1 ≤ digit t j := by
    rw [digit, Nat.le_floor_iff (div_nonneg (residual_bound ht _).1 (pow_pos ht _).le),
      le_div_iff₀ (by positivity), Nat.cast_sub hq, Nat.cast_one]
    have hstep : t^j = t^(j-1)*t := by rw [← pow_succ, Nat.sub_add_cancel hj]
    have ht1 := pow_le_one₀ ht.le (show t ≤ 1 by linarith) (n := j-1)
    linarith only [fill ht ht' hd he (j-1), hlarge, hstep,
      congrArg (fun w => t^(j-1)*w) he, congrArg (fun w => (q:ℝ)*w) hstep,
      mul_le_mul_of_nonneg_left ht1 hd.le, show 0 ≤ d*t^(j-1) by positivity]
  rw [show digit t j = q-1 by omega, Nat.cast_sub hq, Nat.cast_one]

lemma early_gap (ht : 0 < t) (ht' : t ≤ 2/3) (hd : 0 < d)
    (he : q*t = 1+d) (hj : 1 ≤ j) (hlarge : 4*d ≤ t^j) :
    gap (scaled (digit t) t) t j = -d := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [gap, Nat.sub_self, rest_zero, rest_one, scaled, full_digit ht ht' hd he le_rfl hlarge,
      pow_one]
    linarith
  | succ j hj ih =>
    have hl := hlarge.trans (pow_le_pow_of_le_one ht.le (by linarith : t ≤ 1) (by omega : j ≤ j+1))
    specialize ih hl
    have hr := rest_step (scaled (digit t) t) (j-1)
    rw [Nat.sub_add_cancel hj, scaled, full_digit ht ht' hd he hj hl] at hr
    rw [gap, rest_step, Nat.add_sub_cancel, scaled, full_digit ht ht' hd he (by omega) hlarge,
      pow_succ]
    rw [gap] at ih
    linarith only [ih, congrArg (fun w => t*w) hr]

end

end TruthMines.NonOverlappingCodes.SecondOrder

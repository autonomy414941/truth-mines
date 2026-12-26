/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Barrier
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace TruthMines.Results.LogarithmicWaveContinuation

/-- Half the exponential decay absorbs the two logarithmic losses. -/
private theorem log_loss {q h w : ℝ} (hh : 16 ≤ h) (hq : h ≤ q)
    (hw : w ≤ (q-h)/2) :
    exp (-q) * q^2 * (log q)^3 ≤ exp (-h) * (h^2 * (log h)^3) * exp (-w) := by
  have h0 : 0 < h := by linarith
  have q0 : 0 < q := by linarith
  have hl := log_large hh
  let t := (q-h)/h
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq) h0.le
  have ht' : t*h = q-h := div_mul_cancel₀ _ h0.ne'
  have he : q ≤ h*exp t := by nlinarith [add_one_le_exp t]
  have he' : log q ≤ log h*exp t := by
    have hle := log_le_log q0 he
    rw [log_mul h0.ne' (exp_pos t).ne', log_exp] at hle
    nlinarith [add_one_le_exp t]
  have he5 : -q+2*t+3*t ≤ -h-w := by nlinarith
  have hlog : 0 < log h := by linarith
  calc
    _ ≤ exp (-q)*(h*exp t)^2 * (log h*exp t)^3 := by
      have : 0 ≤ log q := by linarith [log_large (hh.trans hq)]
      gcongr
    _ = exp (-q+2*t+3*t) * (h^2 * (log h)^3) := by
      rw [exp_add, exp_add, show exp (2*t) = exp t ^ 2 by
        simpa using exp_nat_mul t 2, show exp (3*t) = exp t ^ 3 by
        simpa using exp_nat_mul t 3]
      ring
    _ ≤ exp (-h-w) * (h^2 * (log h)^3) := by gcongr
    _ = _ := by rw [sub_eq_add_neg, exp_add]; ring

theorem allowance_nonneg {H : ℝ} (h0 : 0 ≤ H) (h : H ≤ exp (-16)) :
    0 ≤ allowance H := by
  rcases h0.eq_or_lt with he | hp
  · simp [allowance, ← he]
  have hl := log_large (show 16 ≤ -log H from le_neg.mpr ((log_le_iff_le_exp hp).mpr h))
  have : 0 < log (-log H) := by linarith
  unfold allowance
  positivity

/-- The whole past of a contact lies below a single exponential density.
This saves a factor of A h log h in the accumulated error. -/
theorem tail_bound {A s l t C X Y : ℝ} (hA : 1 ≤ A) (hh : 16 ≤ exp l)
    (hl : 1 ≤ l) (ht : t ≤ s) (hC : 0 ≤ C)
    (hx : 0 ≤ X) (hcap : X ≤ cap A s l t) (hy : Y ≤ C * allowance X) :
    X + Y ≤ (1+C) * exp (-exp l) * (exp l*l) * (exp l*l^2) *
      exp (A*(exp l*l)/2*(t-s)) := by
  have l0 : 0 < l := by linarith
  rcases hx.eq_or_lt with he | hp
  · rw [← he] at hy ⊢
    simp only [allowance, zero_mul, mul_zero] at hy
    exact (add_nonpos le_rfl hy).trans (by positivity)
  let q := -log X
  have hq : exp (phase A s l t) ≤ q := by
    rw [cap, ← log_le_iff_le_exp hp] at hcap
    exact le_neg.mpr hcap
  have hb : exp l + A*(exp l*l)*(s-t) ≤ q := by
    have h1 : l*A*(s-t) ≤ phase A s l t-l := by
      unfold phase
      nlinarith [add_one_le_exp (A*(s-t))]
    have h2 := mul_le_mul_of_nonneg_left
      ((add_le_add_left h1 1).trans (by linarith [add_one_le_exp (phase A s l t-l)] :
        phase A s l t-l + 1 ≤ exp (phase A s l t-l))) (exp_pos l).le
    rw [← exp_add, add_sub_cancel] at h2
    exact le_trans (by linarith) hq
  have hA0 : 0 < A := by linarith
  have hq' : exp l ≤ q := le_trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr ht))) hb
  have he : X = exp (-q) := by simp [q, exp_log hp]
  have h1 : X ≤ allowance X := by
    have h2 : 1 ≤ q^2 := one_le_pow₀ (by linarith)
    have h3 : 1 ≤ (log q)^3 := one_le_pow₀ (log_large (hh.trans hq'))
    exact (le_mul_of_one_le_right hp.le h2).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ X*q^2) h3)
  have h2 := log_loss (w := -(A*(exp l*l)/2*(t-s))) hh hq' (by linarith)
  rw [← he, neg_neg, log_exp] at h2
  calc
    X+Y ≤ allowance X + C*allowance X := add_le_add h1 hy
    _ = (1+C)*(X*q^2*(log q)^3) := by unfold allowance q; ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+C) using 1
      ring

end TruthMines.Results.LogarithmicWaveContinuation

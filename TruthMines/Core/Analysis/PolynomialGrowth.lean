-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Relocate the existing Frames/Boundary slow-step
-- theorem with its original license; add its natural-valued specialization.
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Slow relative increments of polynomially bounded sequences -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Analysis

open Filter

/-- Find a step of slow relative growth. -/
lemma exists_slow_step {g : ℕ → ℝ} (pos : ∀ n, 0 < g n)
    {d : ℕ} (bound : ∀ n, g n ≤ ((n : ℝ) + 1) ^ d)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (b : ℕ) :
    ∃ n, C * (g (n + b) - g n) < δ * g (n + b) := by
  by_contra! fast
  let r := 1 + δ / (C+1)
  have hr : 1 < r := (lt_add_iff_pos_right _).mpr (by positivity)
  have hr0 : 0 < r := one_pos.trans hr
  have step (n) : r * g n ≤ g (n + b) := by
    have hp := mul_pos hδ (pos (n+b))
    have mono : 0 ≤ g (n+b) - g n := by
      by_contra! h
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC h.le)
        (hp.trans_le (fast n))
    dsimp only [r]
    rw [add_mul, one_mul, ← le_sub_iff_add_le', div_mul_eq_mul_div,
      div_le_iff₀' (by positivity)]
    exact ((mul_le_mul_of_nonneg_left (sub_nonneg.mp mono) hδ.le).trans (fast n)).trans
      (mul_le_mul_of_nonneg_right (by simp) mono)
  have lower (n : ℕ) : r ^ n * g 0 ≤ g (n*b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (step _)
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul (((b:ℝ)+1)^d)
  rw [mul_zero] at t
  obtain ⟨n,hn,hn'⟩ :=
    ((t.eventually (gt_mem_nhds (pos 0))).and (eventually_ge_atTop 1)).exists
  apply hn.not_ge
  rw [← mul_div_assoc, ← mul_pow, le_div_iff₀' (pow_pos hr0 _)]
  refine ((lower n).trans (bound _)).trans (pow_le_pow_left₀ (by positivity) ?_ d)
  rw [Nat.cast_mul, mul_comm (_+1), mul_add, mul_one]
  exact add_le_add le_rfl (by exact_mod_cast hn')

/-- A polynomially bounded natural-valued sequence cannot more than double
at every fixed step. The established positive initial-value interface is
retained; adding one makes the real sequence strictly positive everywhere. -/
theorem slow_growth (r : ℕ → ℕ) {C d : ℕ}
    (_hp : 0 < r 0) (hr : ∀ m, r m ≤ C * (m + 1) ^ d) (N : ℕ) :
    ∃ m, r (m + N) ≤ 2 * r m := by
  let g (n : ℕ) : ℝ := ((r n : ℝ) + 1) / ((C : ℝ) + 1)
  have hden : 0 < (C : ℝ) + 1 := by positivity
  have hg n : 0 < g n := by dsimp [g]; positivity
  have hbound n : g n ≤ ((n : ℝ) + 1) ^ d := by
    dsimp [g]
    apply (div_le_iff₀ hden).mpr
    have hr' : (r n : ℝ) ≤ C * ((n : ℝ) + 1) ^ d := by exact_mod_cast hr n
    have hone : 1 ≤ ((n : ℝ) + 1) ^ d :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    calc
      (r n : ℝ) + 1 ≤ (C : ℝ) * ((n : ℝ) + 1) ^ d + ((n : ℝ) + 1) ^ d :=
        add_le_add hr' hone
      _ = ((n : ℝ) + 1) ^ d * ((C : ℝ) + 1) := by ring
  obtain ⟨n, hn⟩ := exists_slow_step hg hbound (C := 2) (δ := 1)
    (by norm_num) (by norm_num) N
  have hlt : g (n + N) < 2 * g n := by linarith only [hn]
  dsimp [g] at hlt
  rw [← mul_div_assoc] at hlt
  have he : (r (n + N) : ℝ) + 1 < 2 * ((r n : ℝ) + 1) :=
    (div_lt_div_iff_of_pos_right hden).mp hlt
  have hn' : r (n + N) + 1 < 2 * (r n + 1) := by exact_mod_cast he
  exact ⟨n, by omega⟩

end TruthMines.Core.Analysis

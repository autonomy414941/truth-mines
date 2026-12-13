-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Conditions

@[expose] public section

namespace TruthMines.Core.BooleanAnalysis.AsymmetricSplitting

open TruthMines.Core.BooleanAnalysis

/-- Generic rational criterion for (S5) `RootMono c`:
with `a = 1 - max(α, 1 - α)/Λ` and `s₁ = r₁² - 1`, `0 < a` and `s₁² μ < a² L_G² Λ`. -/
theorem rootMono_of_rat {c : Cell} (hsane : CellSane c)
    (hrat :
      let a := 1 - max c.alpha (1 - c.alpha) / c.Lam
      let s1 := c.r1 ^ 2 - 1
      0 < a ∧ s1 ^ 2 * c.mu < a ^ 2 * LG ^ 2 * c.Lam) :
    RootMono c := by
  intro s hs0 hs1
  obtain ⟨_, _, _, _, _, hLam, hmu, _, _, _⟩ := hsane
  dsimp only at hrat
  set a : ℚ := 1 - max c.alpha (1 - c.alpha) / c.Lam
  set s1 : ℚ := c.r1 ^ 2 - 1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hrat.1
  have hineq : ((s1 : ℝ) ^ 2 * (c.mu : ℝ)) < (a : ℝ) ^ 2 * (LG : ℝ) ^ 2 * (c.Lam : ℝ) := by
    exact_mod_cast hrat.2
  have hLamR : (0 : ℝ) < (c.Lam : ℝ) := by exact_mod_cast hLam
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  have hLGR : (0 : ℝ) < (LG : ℝ) := by unfold LG; norm_num
  have ha_eq : (a : ℝ) = 1 - max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ) := by
    dsimp [a]; push_cast; rfl
  have hs1_eq : (s1 : ℝ) = (c.r1 : ℝ) ^ 2 - 1 := by
    dsimp [s1]; push_cast; rfl
  rw [← ha_eq]
  have hle : (s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) ≤
      ((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right (hs1.trans_eq hs1_eq.symm) hLGR.le
  have hlt : ((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) < (a : ℝ) := by
    have hsq_eq : (((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) ^ 2 =
        ((s1 : ℝ) ^ 2 * (c.mu : ℝ)) / ((LG : ℝ) ^ 2 * (c.Lam : ℝ)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), div_mul_div_comm]
    have hsq_lt : (((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) ^ 2 < (a : ℝ) ^ 2 := by
      rw [hsq_eq, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 ha_pos.le hsq_lt
  linarith

private lemma le_of_four_mul_one_sub_le {a b : ℝ} (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2)
    (h : 4 * a * (1 - a) ≤ 4 * b * (1 - b)) : a ≤ b := by
  have hdiff : 0 ≤ 4 * (b - a) * (1 - a - b) := by
    calc 0 ≤ 4 * b * (1 - b) - 4 * a * (1 - a) := sub_nonneg.mpr h
      _ = 4 * (b - a) * (1 - a - b) := by ring
  have hsum : 0 < 1 - a - b ∨ a = b := by
    rcases (show a + b ≤ 1 by linarith).lt_or_eq with hlt | heq
    · left; linarith
    · right; linarith
  rcases hsum with hpos | rfl
  · nlinarith
  · exact le_refl a

/-- Generic rational criterion for (S6) `LinkageCell c`:
`4 d₀ (1 - d₀) ≤ (r₀² - 1)²` and `(r₁² - 1)² ≤ 4 d₁ (1 - d₁)`. -/
theorem linkageCell_of_rat {c : Cell} (hsane : CellSane c)
    (hrat : 4 * c.d0 * (1 - c.d0) ≤ (c.r0 ^ 2 - 1) ^ 2 ∧
      (c.r1 ^ 2 - 1) ^ 2 ≤ 4 * c.d1 * (1 - c.d1)) :
    LinkageCell c := by
  intro ρ ⟨hρ0, hρ1, hr0, hr1⟩
  obtain ⟨hc_r0, _, _, _, _, _, _, _, hd01, hd1⟩ := hsane
  have h1r0 : (1 : ℝ) < (c.r0 : ℝ) := by exact_mod_cast hc_r0
  have hd01R : (c.d0 : ℝ) < (c.d1 : ℝ) := by exact_mod_cast hd01
  have hd1_le : (c.d1 : ℝ) ≤ 1 / 2 := by
    have : (c.d1 : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hd1
    push_cast at this; exact this.le
  have hd0_le : (c.d0 : ℝ) ≤ 1 / 2 := hd01R.le.trans hd1_le
  have hδ_le : (1 - ρ) / 2 ≤ 1 / 2 := by linarith
  have hs_eq : (D ρ ^ 2 - 1) ^ 2 = 1 - ρ ^ 2 := by
    rw [sq_D_sub_one, Real.sq_sqrt (by nlinarith)]
  have hs_lo : ((c.r0 : ℝ) ^ 2 - 1) ^ 2 ≤ (D ρ ^ 2 - 1) ^ 2 := by
    apply pow_le_pow_left₀ (by nlinarith); nlinarith
  have hs_hi : (D ρ ^ 2 - 1) ^ 2 ≤ ((c.r1 : ℝ) ^ 2 - 1) ^ 2 := by
    have : 0 ≤ D ρ ^ 2 - 1 := by nlinarith
    apply pow_le_pow_left₀ this; nlinarith [D_nonneg ρ]
  have hrat1 : 4 * (c.d0 : ℝ) * (1 - (c.d0 : ℝ)) ≤ ((c.r0 : ℝ) ^ 2 - 1) ^ 2 := by exact_mod_cast hrat.1
  have hrat2 : ((c.r1 : ℝ) ^ 2 - 1) ^ 2 ≤ 4 * (c.d1 : ℝ) * (1 - (c.d1 : ℝ)) := by exact_mod_cast hrat.2
  have hδ4 : 4 * ((1 - ρ) / 2) * (1 - (1 - ρ) / 2) = 1 - ρ ^ 2 := four_delta_mul_one_sub ρ
  exact ⟨le_of_four_mul_one_sub_le hd0_le hδ_le (by linarith),
    le_of_four_mul_one_sub_le hδ_le hd1_le (by linarith)⟩

end TruthMines.Core.BooleanAnalysis.AsymmetricSplitting

end

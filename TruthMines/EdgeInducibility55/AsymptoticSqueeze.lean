module

public import TruthMines.EdgeInducibility55.BlowupLowerBound

/-!
# Asymptotic Squeeze Bridge for `λ_{5, 5} = 45 / 128`

Combines the explicit finite-`n` 4-part looped-path blow-up lower bound
`(45 : ℝ) / 128 - 45 / n ≤ maxEdgeInducibilityDensity 5 5 n` (`n ≥ 20`) from
`BlowupLowerBound.lean` with any finite-`n` `O(1 / (n - 7))` flag-algebra upper bound to establish
full convergence `maxEdgeInducibilityDensity 5 5 n → 45 / 128` as `n → ∞`, and hence both
`edgeInducibility 5 5 = 45 / 128` and `edgeInducibilityUpper 5 5 = 45 / 128`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology

namespace TruthMines.EdgeInducibility55

/-- Full asymptotic convergence `Λ_{5, 5}(n) / C(n, 5) → 45 / 128` from a finite-`n`
`O(1 / (n - 7))` upper bound combined with `maxEdgeInducibilityDensity_55_ge`. -/
theorem tendsto_maxEdgeInducibilityDensity_55_of_upper
    (C_ub : ℝ)
    (h_ub : ∀ {n : ℕ}, 8 ≤ n →
      maxEdgeInducibilityDensity 5 5 n ≤ (45 : ℝ) / 128 + C_ub / ((n : ℝ) - 7)) :
    Filter.Tendsto (maxEdgeInducibilityDensity 5 5) Filter.atTop (𝓝 ((45 : ℝ) / 128)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max 45 (|C_ub| + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 45) (le_max_left _ _)
  have hM_ge45 : (45 : ℝ) ≤ M := le_max_left _ _
  have hM_geC : C_ub ≤ M := (le_abs_self C_ub).trans ((by linarith : |C_ub| ≤ |C_ub| + 1).trans (le_max_right _ _))
  obtain ⟨N0, hN0⟩ := exists_nat_gt (7 + M / (ε / 2))
  refine ⟨max 20 N0, fun n hn => ?_⟩
  have hn20 : 20 ≤ n := (le_max_left 20 N0).trans hn
  have hn8 : 8 ≤ n := by omega
  have hnN0 : N0 ≤ n := (le_max_right 20 N0).trans hn
  have hn_gt : 7 + M / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
  have hε2 : 0 < ε / 2 := by linarith
  have hnm7_gt : M / (ε / 2) < (n : ℝ) - 7 := by linarith
  have hnm7_pos : 0 < (n : ℝ) - 7 := lt_trans (div_pos hM_pos hε2) hnm7_gt
  have hn_pos : 0 < (n : ℝ) := by linarith
  have h_up_err : C_ub / ((n : ℝ) - 7) < ε / 2 := by
    have h1 : C_ub / ((n : ℝ) - 7) ≤ M / ((n : ℝ) - 7) :=
      div_le_div_of_nonneg_right hM_geC hnm7_pos.le
    have h2 : M / ((n : ℝ) - 7) < ε / 2 := by
      rw [div_lt_iff₀ hnm7_pos]
      have h3 := (div_lt_iff₀ hε2).mp hnm7_gt
      linarith
    exact lt_of_le_of_lt h1 h2
  have h_lo_err : (45 : ℝ) / (n : ℝ) < ε / 2 := by
    have h1 : (45 : ℝ) / (n : ℝ) ≤ M / ((n : ℝ) - 7) := by
      have h2 : (45 : ℝ) / (n : ℝ) ≤ M / (n : ℝ) :=
        div_le_div_of_nonneg_right hM_ge45 hn_pos.le
      have h3 : M / (n : ℝ) ≤ M / ((n : ℝ) - 7) :=
        div_le_div_of_nonneg_left hM_pos.le hnm7_pos (by linarith)
      exact h2.trans h3
    have h2 : M / ((n : ℝ) - 7) < ε / 2 := by
      rw [div_lt_iff₀ hnm7_pos]
      have h3 := (div_lt_iff₀ hε2).mp hnm7_gt
      linarith
    exact lt_of_le_of_lt h1 h2
  have hlo := maxEdgeInducibilityDensity_55_ge hn20
  have hhi := h_ub hn8
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith, by linarith⟩

theorem edgeInducibility_55_eq_of_upper
    (C_ub : ℝ)
    (h_ub : ∀ {n : ℕ}, 8 ≤ n →
      maxEdgeInducibilityDensity 5 5 n ≤ (45 : ℝ) / 128 + C_ub / ((n : ℝ) - 7)) :
    edgeInducibility 5 5 = (45 : ℝ) / 128 :=
  edgeInducibility_eq_of_tendsto 5 5 ((45 : ℝ) / 128)
    (tendsto_maxEdgeInducibilityDensity_55_of_upper C_ub h_ub)

theorem edgeInducibilityUpper_55_eq_of_upper
    (C_ub : ℝ)
    (h_ub : ∀ {n : ℕ}, 8 ≤ n →
      maxEdgeInducibilityDensity 5 5 n ≤ (45 : ℝ) / 128 + C_ub / ((n : ℝ) - 7)) :
    edgeInducibilityUpper 5 5 = (45 : ℝ) / 128 :=
  edgeInducibilityUpper_eq_of_tendsto 5 5 ((45 : ℝ) / 128)
    (tendsto_maxEdgeInducibilityDensity_55_of_upper C_ub h_ub)

end TruthMines.EdgeInducibility55

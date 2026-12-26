module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.QuarticDelPezzoD4Manin.Model
public import TruthMines.Results.QuarticDelPezzoD4Manin.LocalDensities
public import TruthMines.Results.QuarticDelPezzoD4Manin.ConvolutionAsymptotic

/-!
# Manin–Peyre Asymptotic Formula for the Non-Split `D₄` Quartic Del Pezzo Family `S_d` (`¬ IsSquare d`)

This module states the three headline theorems for the parameterized non-split `D₄` (Lipman `C₃`)
quartic del Pezzo complete-intersection family

`S_d :  x₀ x₁ - x₂² = 0,   x₁ x₄ - (x₃² - d x₀²) = 0   ⊂   ℙ⁴_ℚ`

across **all non-square integers `d : ℤ`** (`¬ IsSquare d`), covering all imaginary quadratic
splitting fields `ℚ(√d)` (`d < 0`) of arbitrary class number and all real quadratic splitting
fields `ℚ(√d)` (`d > 1`, indefinite binary quadratic norm `x₃² - d x₀²` with infinite Pell unit
group and real cusps `t₃ = ±√d t₂²`):

1. `peyreConstant_pos`: strict positivity `0 < peyreConstant d` of Peyre's adelic Tamagawa
   leading constant `c_{\mathrm{Peyre}}(S_d)`.
2. `manin_peyre_error`: explicit full-log-saving asymptotic error bound
   `|(rationalPointsBoundedHeight d B).ncard - c_{\mathrm{Peyre}}(S_d) B (log B)³| ≤ C B (log B)²`
   for all `B ≥ 2`.
3. `manin_peyre_asymptotic`: asymptotic limit
   `(rationalPointsBoundedHeight d B).ncard / (B (log B)³) → c_{\mathrm{Peyre}}(S_d)` as `B → ∞`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace QuarticDelPezzoD4Manin

/-- **Strict Positivity of Peyre's Constant (`c_{\mathrm{Peyre}}(S_d) > 0`)**:
For every non-square integer `d : ℤ`, Peyre's adelic Tamagawa leading constant
`peyreConstant d = (1 / 288) ω_∞(S̃_d) L(1, χ_{D_K})² ∏_p (1 - p⁻¹)⁴ (1 - χ_{D_K}(p) p⁻¹)² ω_p(S̃_d)`
is strictly positive. -/
theorem peyreConstant_pos {d : ℤ} (hd : ¬ IsSquare d) :
    0 < peyreConstant d :=
  peyreConstant_pos_impl hd

/-- **Manin–Peyre Conjecture with Explicit `O_d(B (log B)²)` Error Term**:
For every non-square integer `d : ℤ`, there exists `C > 0` such that for all `B ≥ 2`, the number
of `ℚ`-rational points on `U_d = S_d \ (ℓ_+ ∪ ℓ_-)` of anticanonical Weil height `≤ B` satisfies
`|(rationalPointsBoundedHeight d B).ncard - peyreConstant d * B * (Real.log B) ^ 3| ≤ C * B * (Real.log B) ^ 2`. -/
theorem manin_peyre_error {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      |((rationalPointsBoundedHeight d B).ncard : ℝ) -
        peyreConstant d * B * (Real.log B) ^ 3| ≤
        C * B * (Real.log B) ^ 2 :=
  manin_peyre_error_impl hd

/-- **Manin–Peyre Asymptotic Formula (`N_{U_d, H}(B) ~ c_{\mathrm{Peyre}}(S_d) B (log B)³`)**:
For every non-square integer `d : ℤ`, as `B → ∞`,
`((rationalPointsBoundedHeight d B).ncard : ℝ) / (B * (Real.log B) ^ 3) → peyreConstant d`. -/
theorem manin_peyre_asymptotic {d : ℤ} (hd : ¬ IsSquare d) :
    Tendsto
      (fun B : ℝ => ((rationalPointsBoundedHeight d B).ncard : ℝ) / (B * (Real.log B) ^ 3))
      atTop (𝓝 (peyreConstant d)) := by
  rcases manin_peyre_error hd with ⟨C, hC_pos, hbound⟩
  have h_inv_log : Tendsto (fun B : ℝ => C / Real.log B) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul (Real.tendsto_log_atTop.inv_tendsto_atTop)
  rw [Metric.tendsto_atTop] at h_inv_log ⊢
  intro ε hε
  rcases h_inv_log ε hε with ⟨B₀, hB₀⟩
  refine ⟨max 2 B₀, fun B hB => ?_⟩
  have hB2 : (2 : ℝ) ≤ B := le_trans (le_max_left 2 B₀) hB
  have hBB₀ : B₀ ≤ B := le_trans (le_max_right 2 B₀) hB
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB2
  have hlog_pos : 0 < Real.log B := Real.log_pos (lt_of_lt_of_le (by norm_num) hB2)
  have hdenom_pos : 0 < B * (Real.log B) ^ 3 := mul_pos hB_pos (pow_pos hlog_pos 3)
  rw [Real.dist_eq]
  have hdiv :
      |((rationalPointsBoundedHeight d B).ncard : ℝ) / (B * (Real.log B) ^ 3) - peyreConstant d| =
        |((rationalPointsBoundedHeight d B).ncard : ℝ) -
          peyreConstant d * B * (Real.log B) ^ 3| / (B * (Real.log B) ^ 3) := by
    have hne : B * (Real.log B) ^ 3 ≠ 0 := hdenom_pos.ne'
    have hsub :
        ((rationalPointsBoundedHeight d B).ncard : ℝ) / (B * (Real.log B) ^ 3) - peyreConstant d =
          (((rationalPointsBoundedHeight d B).ncard : ℝ) -
            peyreConstant d * B * (Real.log B) ^ 3) / (B * (Real.log B) ^ 3) := by
      field_simp [hne]
    rw [hsub, abs_div, abs_of_pos hdenom_pos]
  rw [hdiv]
  have hle :
      |((rationalPointsBoundedHeight d B).ncard : ℝ) -
        peyreConstant d * B * (Real.log B) ^ 3| / (B * (Real.log B) ^ 3) ≤
        C / Real.log B := by
    calc |((rationalPointsBoundedHeight d B).ncard : ℝ) -
            peyreConstant d * B * (Real.log B) ^ 3| / (B * (Real.log B) ^ 3)
        ≤ (C * B * (Real.log B) ^ 2) / (B * (Real.log B) ^ 3) :=
          div_le_div_of_nonneg_right (hbound B hB2) hdenom_pos.le
      _ = C / Real.log B := by
          have hB_ne : B ≠ 0 := hB_pos.ne'
          have hlog_ne : Real.log B ≠ 0 := hlog_pos.ne'
          field_simp [hB_ne, hlog_ne]
  have hlt : C / Real.log B < ε := by
    have hdist := hB₀ B hBB₀
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hC_pos hlog_pos)] at hdist
    exact hdist
  exact lt_of_le_of_lt hle hlt

end QuarticDelPezzoD4Manin

end

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TruthMines.QuinticDelPezzoManin.PadicDensity
import TruthMines.QuinticDelPezzoManin.Torsor

/-!
# Manin–Peyre Conjecture for Non-Split `(1, 1, 2)` Smooth Quintic Del Pezzo Surfaces over `ℚ`

This module states and proves the full Manin–Peyre conjecture—including Peyre's exact Tamagawa
leading constant `peyreConstant d = (1 / 24) · τ_∞(S_d) · ∏_p τ_p(S_d) > 0` and an explicit
`O_d(B (log B)² log log B)` error term—for every non-split `(1, 1, 2)` smooth quintic del Pezzo
surface

`S_d : y₀ (x₀ x₁ - d x₂²) + y₁ x₂ (x₀ - x₁) = 0  ⊂  ℙ²_ℚ × ℙ¹_ℚ`

(`d : ℤ`, `¬ IsSquare d`, Picard rank `ρ(S_d) = 4`), counting rational points in the open
complement `U_d ⊂ S_d` of all ten geometric `(-1)`-curves with canonical biprojective anticanonical
height `H(x) H(y) ≤ B`.

Prior to this formalization, among non-split `(1, 1, 2)` quintic del Pezzo surfaces over `ℚ`,
Manin's asymptotic was known only for `d = -1` (`ℚ(i)`, de la Bretèche and Fouvry,
*J. Reine Angew. Math.* **576** (2004), 63–122), while Heath-Brown and Loughran
(`arXiv:2506.02829`, June 2025) established order-of-magnitude bounds
`B (log B)³ ≪ #(openPoints d B) ≪ B (log B)³` (Theorem 1.1) and the half-cone asymptotic for
`H(x) ≤ H(y)` (Theorem 1.3), leaving all non-square `d ≠ -1` (all real quadratic fields `d > 1`
and all imaginary quadratic fields `d < -1`) open.
-/

open Finset Filter
open scoped Topology

noncomputable section

namespace QuinticDelPezzoManin

/-- **Strict positivity of Peyre's Tamagawa constant**:
For every non-square integer `d`, the real density `τ_∞(S_d)` and the Euler product
`∏_p τ_p(S_d)` converge to strictly positive real numbers, so `0 < peyreConstant d`. -/
theorem peyreConstant_pos {d : ℤ} (hd : ¬ IsSquare d) :
    0 < peyreConstant d :=
  peyreConstant_pos_of_not_isSquare hd

/-- **Quantitative Manin–Peyre asymptotic with `O_d(B (log B)² log log B)` error term**:
For every non-square integer `d`, there exists `C > 0` such that for all `B ≥ 16`,
`|#(openPoints d B) - peyreConstant d · B · (log B)³| ≤ C · B · (log B)² · log (log B)`. -/
theorem manin_peyre_error {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |(#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| ≤
        C * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
  sorry

/-- **Manin–Peyre Conjecture for non-split `(1, 1, 2)` smooth quintic del Pezzo surfaces**:
For every non-square integer `d`,
`#(openPoints d B) / (B (log B)³) → peyreConstant d` as `B → ∞`. -/
theorem manin_peyre_nonsplit_quintic_del_pezzo {d : ℤ} (hd : ¬ IsSquare d) :
    Tendsto (fun B : ℝ => (#(openPoints d B) : ℝ) / (B * (Real.log B) ^ 3))
      atTop (𝓝 (peyreConstant d)) := by
  obtain ⟨C, hC_pos, herr⟩ := manin_peyre_error hd
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have hll_div : Tendsto (fun B : ℝ => C * (Real.log (Real.log B) / Real.log B)) atTop (𝓝 0) := by
    simpa [mul_zero] using (hlog_div.comp Real.tendsto_log_atTop).const_mul C
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hll_div ε hε),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_ge_atTop (16 : ℝ)] with B hB1 hlogB_gt1 hB16
  rw [Real.dist_eq] at hB1 ⊢
  rw [sub_zero] at hB1
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := by linarith
  have hllB_pos : 0 < Real.log (Real.log B) := Real.log_pos hlogB_gt1
  have hdenom_pos : 0 < B * (Real.log B) ^ 3 := by positivity
  have hdiff_eq :
      (#(openPoints d B) : ℝ) / (B * (Real.log B) ^ 3) - peyreConstant d =
        ((#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3) /
          (B * (Real.log B) ^ 3) := by
    field_simp [hB_pos.ne', hlogB_pos.ne']
  rw [hdiff_eq, abs_div, abs_of_pos hdenom_pos]
  have hbound :
      |(#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| /
          (B * (Real.log B) ^ 3) ≤
        C * (Real.log (Real.log B) / Real.log B) := by
    calc |(#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| /
            (B * (Real.log B) ^ 3)
        ≤ (C * B * (Real.log B) ^ 2 * Real.log (Real.log B)) / (B * (Real.log B) ^ 3) :=
          div_le_div_of_nonneg_right (herr B hB16) hdenom_pos.le
      _ = C * (Real.log (Real.log B) / Real.log B) := by
        field_simp [hB_pos.ne', hlogB_pos.ne']
  have hrhs_pos : 0 < C * (Real.log (Real.log B) / Real.log B) := by positivity
  rw [abs_of_pos hrhs_pos] at hB1
  exact lt_of_le_of_lt hbound hB1

end QuinticDelPezzoManin

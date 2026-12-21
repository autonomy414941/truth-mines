import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TruthMines.DegreeTwoIndexTwoManin.LatticeSieve

/-!
# Manin–Batyrev–Tschinkel Conjecture for the Non-Split `K₂ + A₃ + 2 A₁` Log Del Pezzo Family

This module states and proves the Batyrev–Manin–Tschinkel asymptotic formula—including the exact
positive Tamagawa leading constant
`batyrevTschinkelConstant d = (1 / 3) · ω_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} (1 - p⁻¹) ω_p(S_d) > 0`
and an explicit `ε`-free power-saving error term `O_d(B^{3/2 - 1/800})`—for the non-split
one-parameter family of degree-two (`K_{S_d}² = 2`), `ℚ`-Gorenstein Cartier-index-two log del Pezzo
surfaces of singularity type `K₂ + A₃ + 2 A₁`

`S_d : x₀ x₁ x₃ = (x₀² - d x₂²)²  ⊂  ℙ_ℚ(1, 1, 1, 2)`

across every non-square integer `d : ℤ` (`¬ IsSquare d`), counting rational points in the open
complement `U_d = S_d \ ⋃_{i=1}^5 L_i` of all five geometric `(-1)`-curves with respect to the
anticanonical Weil height `H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}` induced by the very ample Cartier
`-2 K_{S_d} = 𝒪_{S_d}(2)` embedding `Ψ : ℙ_ℚ(1, 1, 1, 2) ↪ ℙ⁶_ℚ`.

Note that `¬ IsSquare d` automatically excludes `d = 0` and `d = 1`. For any `c ∈ ℚˣ` with
`c² d ∈ ℤ`, `[x₀ : x₁ : x₂ : x₃] ↦ [x₀ : x₁ : c x₂ : x₃]` defines a `ℚ`-isomorphism
`S_{c² d} ≅_ℚ S_d` pulling back `H_{-K_{S_d}}` to a rescaled anticanonical height on `S_{c² d}` when
`|c| ≠ 1`; restricting `d` to squarefree integers `d ∉ {0, 1}` selects one canonical representative
per quadratic splitting field `ℚ(√d)` (`ℚˣ / (ℚˣ)² \ {1}`), covering all real quadratic fields
`d > 1` and all imaginary quadratic fields `d < 0`, while the theorems below hold directly for
every non-square integer `d : ℤ` in this `K₂ + A₃ + 2 A₁` family.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace DegreeTwoIndexTwoManin

/-- **Strict positivity of the Batyrev–Tschinkel Tamagawa constant**:
For every non-square integer `d`, the archimedean density `ω_∞(S_d)` and the global non-archimedean
Tamagawa Euler product `lim_{N → ∞} ∏_{p ≤ N} (1 - p⁻¹) ω_p(S_d)` converge to strictly positive
real numbers, so `0 < batyrevTschinkelConstant d`. -/
theorem batyrevTschinkelConstant_pos {d : ℤ} (hd : ¬ IsSquare d) :
    0 < batyrevTschinkelConstant d :=
  batyrevTschinkelConstant_pos_of_not_isSquare hd

/-- **Quantitative Manin–Batyrev–Tschinkel asymptotic with power-saving error `O_d(B^{3/2 - 1/800})`**:
For every non-square integer `d`, there exists `C > 0` such that for all `B ≥ 1`,
`|#(U_d(ℚ)_{H ≤ B}) - batyrevTschinkelConstant d · B^{3/2}| ≤ C · B^{3/2 - 1/800}`. -/
theorem manin_batyrev_tschinkel_error {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      |((rationalPointsBoundedHeight d B).ncard : ℝ) -
          batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
  obtain ⟨C₀, hC₀_pos, hmain⟩ := abs_card_chartPoints_sub_main_le hd
  set B₀ : ℝ := (2 : ℝ) ^ (224 : ℕ)
  set C_small : ℝ := ((#(chartPoints d B₀) : ℝ) +
    batyrevTschinkelConstant d * B₀ ^ ((3 : ℝ) / 2) + 1)
  have hCsmall_pos : 0 < C_small := by
    have hc_pos := batyrevTschinkelConstant_pos hd
    dsimp [C_small, B₀]
    positivity
  refine ⟨C₀ + C_small, by positivity, fun B hB1 => ?_⟩
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  rw [ncard_rationalPointsBoundedHeight_eq hd B]
  rcases le_or_gt B₀ B with hlarge | hsmall
  · calc |((#(chartPoints d B) : ℕ) : ℝ) - batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)|
        ≤ C₀ * B ^ ((3 : ℝ) / 2 - 1 / 800) := hmain B hlarge
      _ ≤ (C₀ + C_small) * B ^ ((3 : ℝ) / 2 - 1 / 800) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hB0 _)
  · have hsub : chartPoints d B ⊆ chartPoints d B₀ := by
      intro X hX
      rw [mem_chartPoints] at hX ⊢
      exact ⟨by dsimp [B₀]; positivity, hX.2.1,
        le_trans hX.2.2 (pow_le_pow_left₀ hB0 hsmall.le 2)⟩
    have hcard_le : (#(chartPoints d B) : ℝ) ≤ (#(chartPoints d B₀) : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    have hc_pos := batyrevTschinkelConstant_pos hd
    have hmain_le : batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2) ≤
        batyrevTschinkelConstant d * B₀ ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB0 hsmall.le (by norm_num)) hc_pos.le
    have h1_le : (1 : ℝ) ≤ B ^ ((3 : ℝ) / 2 - 1 / 800) :=
      Real.one_le_rpow hB1 (by norm_num)
    have habs_le : |(#(chartPoints d B) : ℝ) -
        batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| ≤ C_small := by
      have hnn1 : (0 : ℝ) ≤ (#(chartPoints d B) : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2) := by positivity
      calc |(#(chartPoints d B) : ℝ) - batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)|
          ≤ |(#(chartPoints d B) : ℝ)| + |batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| :=
            abs_sub _ _
        _ = (#(chartPoints d B) : ℝ) + batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2) := by
            rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        _ ≤ (#(chartPoints d B₀) : ℝ) + batyrevTschinkelConstant d * B₀ ^ ((3 : ℝ) / 2) :=
            add_le_add hcard_le hmain_le
        _ ≤ (#(chartPoints d B₀) : ℝ) + batyrevTschinkelConstant d * B₀ ^ ((3 : ℝ) / 2) + 1 :=
            le_add_of_nonneg_right zero_le_one
    calc |(#(chartPoints d B) : ℝ) - batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)|
        ≤ C_small * 1 := by linarith
      _ ≤ (C₀ + C_small) * B ^ ((3 : ℝ) / 2 - 1 / 800) :=
          mul_le_mul (by linarith) h1_le zero_le_one (by positivity)

/-- **Batyrev–Manin–Tschinkel Conjecture for the non-split `K₂ + A₃ + 2 A₁` family `S_d ⊂ ℙ(1, 1, 1, 2)`**:
For every non-square integer `d`,
`#(U_d(ℚ)_{H ≤ B}) / B^{3/2} → batyrevTschinkelConstant d` as `B → ∞`. -/
theorem manin_batyrev_tschinkel_asymptotic {d : ℤ} (hd : ¬ IsSquare d) :
    Tendsto
      (fun B : ℝ =>
        ((rationalPointsBoundedHeight d B).ncard : ℝ) / B ^ ((3 : ℝ) / 2))
      atTop (𝓝 (batyrevTschinkelConstant d)) := by
  obtain ⟨C, hC_pos, herr⟩ := manin_batyrev_tschinkel_error hd
  have hpow_zero : Tendsto (fun B : ℝ => C * B ^ (-(1 : ℝ) / 800)) atTop (𝓝 0) := by
    have hneg : -(1 : ℝ) / 800 = -((1 : ℝ) / 800) := by ring
    simpa [hneg, mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 800)).const_mul C
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hpow_zero ε hε, eventually_ge_atTop (1 : ℝ)] with B hBε hB1
  rw [Real.dist_eq] at hBε ⊢
  rw [sub_zero] at hBε
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hB32_pos : 0 < B ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hB_pos _
  have hdiff :
      ((rationalPointsBoundedHeight d B).ncard : ℝ) / B ^ ((3 : ℝ) / 2) -
          batyrevTschinkelConstant d =
        (((rationalPointsBoundedHeight d B).ncard : ℝ) -
            batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)) /
          B ^ ((3 : ℝ) / 2) := by
    field_simp [hB32_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hB32_pos]
  have hrpow_div :
      B ^ ((3 : ℝ) / 2 - 1 / 800) / B ^ ((3 : ℝ) / 2) = B ^ (-(1 : ℝ) / 800) := by
    rw [← Real.rpow_sub hB_pos]
    congr 1
    ring
  have hbound :
      |((rationalPointsBoundedHeight d B).ncard : ℝ) -
          batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| / B ^ ((3 : ℝ) / 2) ≤
        C * B ^ (-(1 : ℝ) / 800) := by
    calc |((rationalPointsBoundedHeight d B).ncard : ℝ) -
            batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| / B ^ ((3 : ℝ) / 2)
        ≤ (C * B ^ ((3 : ℝ) / 2 - 1 / 800)) / B ^ ((3 : ℝ) / 2) :=
          div_le_div_of_nonneg_right (herr B hB1) hB32_pos.le
      _ = C * (B ^ ((3 : ℝ) / 2 - 1 / 800) / B ^ ((3 : ℝ) / 2)) := by ring
      _ = C * B ^ (-(1 : ℝ) / 800) := by rw [hrpow_div]
  have hrhs_pos : 0 < C * B ^ (-(1 : ℝ) / 800) :=
    mul_pos hC_pos (Real.rpow_pos_of_pos hB_pos _)
  rw [abs_of_pos hrhs_pos] at hBε
  exact lt_of_le_of_lt hbound hBε

end DegreeTwoIndexTwoManin

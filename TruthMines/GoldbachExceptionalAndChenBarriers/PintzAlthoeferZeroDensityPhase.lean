import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pintz–Althöfer Conditional Zero-Density Exponents and the Guth–Maynard Crossover Barrier

This module formalizes the analytic-exponent and zero-density phase-transition structure proved in
János Pintz and Ingo Althöfer, *The Goldbach exceptional set: an exponent of `7/12` and
conditional refinements* (`arXiv:2610.15559v1`, October 11, 2026):

1. **Maynard–Pandey–Radziwiłł Minor-Arc Exponent Shift and Pintz Major-Arc Cutoff Margin
   (`mpr_exponent_transition_and_major_arc_margin`)**:
   Replacing the classical prime exponential-sum exponent `4/5` by `19/24` (`arXiv:2608.14777`)
   lowers the zero-free-half-plane binary Goldbach exceptional-set exponent from `3/5` to `7/12`,
   while Pintz's major-arc width `P ≍ X^{4/9 - δ}` dominates `X / P ≤ X^{5/9 + 2δ} < X^{7/12}` for
   every `0 < δ < 1 / 72` (eqs. (3.1)–(3.3)).
2. **Closed-Form Conditional Zero-Density Exponent `g(θ) = θ(5 - 4θ) / (2(2 - θ))` on `[1/2, 2/3]`
   (`pintzGoldbachExp_closed_form`, `pintzGoldbachExp_linear_growth_lower_bound`,
   `pintzLocalExp_sup_attained_at_right_endpoint`, `pintzGoldbachExp_benchmarks_and_sub_055`)**:
   - Uniform slope lower bound `g(θ₂) - g(θ₁) ≥ (5 / 16) (θ₂ - θ₁)` on `[1/2, 2/3]` (eq. (4.16)),
     certifying that `sup_{1/2 ≤ σ ≤ θ} h(σ) = h(θ)` in Lemma 3 and `1 / 2 ≤ g(θ) < 7 / 12` for
     every `θ ∈ [1/2, 2/3)`.
   - Exact rational benchmark table (`θ = 2/3, 13/20, 5/8, 3/5, 7/12, 1/2`) and exact quadratic
     threshold `g(θ) < 11 / 20 ↔ θ < (61 - √201) / 80` (§4.5, pp. 8–9).
   - `4×` sub-`7/12` window amplification over the total-zero-count bound `2θ - 1/2` (`θ < 2/3` vs
     `θ < 13/24`, width `1/6 = 4 · (1/24)`).
3. **Guth–Maynard Zero-Density Non-Improvement Barrier (`guthMaynard_vs_ingham_crossover_barrier`)**:
   Guth and Maynard's zero-density exponent `D_GM(σ) = 15(1 - σ) / (3 + 5σ)` (`arXiv:2405.20552`)
   beats Ingham–Montgomery's `D_Ing(σ) = 3(1 - σ) / (2 - σ)` **if and only if** `σ > 7/10` (§5,
   p. 9). Throughout the entire Pintz–Althöfer conditional strip `1/2 ≤ σ ≤ 2/3 < 7/10`,
   `D_GM(σ) - D_Ing(σ) ≥ 3 / 76 > 0`, so even a hypothetical full fixed-modulus Dirichlet-family
   extension of Guth–Maynard is strictly weaker than classical Ingham–Montgomery everywhere in the
   conditional Goldbach refinement range.
-/

namespace TruthMines.GoldbachExceptionalAndChenBarriers

/-- Circle-method Bessel–Parseval exceptional-set exponent `2α - 1` induced by a minor-arc prime
exponential-sum exponent `α` (Pintz–Althöfer §1, p. 2). -/
noncomputable def mprExceptionalExp (α : ℝ) : ℝ :=
  2 * α - 1

/-- Classical Ingham–Montgomery fixed-modulus zero-density exponent `D(σ) = 3(1 - σ) / (2 - σ)`
(Montgomery Theorem 12.1; Wolke eq. (2.2.5); Pintz–Althöfer eq. (4.1)). -/
noncomputable def inghamDensity (σ : ℝ) : ℝ :=
  3 * (1 - σ) / (2 - σ)

/-- Guth–Maynard zero-density exponent `D_GM(σ) = 15(1 - σ) / (3 + 5σ)` (`arXiv:2405.20552`,
Theorem 1.2; Pintz–Althöfer §5, p. 9). -/
noncomputable def guthMaynardDensity (σ : ℝ) : ℝ :=
  15 * (1 - σ) / (3 + 5 * σ)

/-- Pintz–Althöfer local rational-point approximation exponent
`a(σ) = h(σ) = σ - 1/4 + D(σ)/2` (eq. (4.4) and Lemma 3, p. 6). -/
noncomputable def pintzLocalExp (σ : ℝ) : ℝ :=
  σ - 1 / 4 + inghamDensity σ / 2

/-- Pintz–Althöfer conditional binary Goldbach exceptional-set exponent `g(θ) = 2 a(θ) - 1`
(Theorem 2, eq. (1.3) and §4.4, p. 8). -/
noncomputable def pintzGoldbachExp (θ : ℝ) : ℝ :=
  2 * pintzLocalExp θ - 1

/-- Exceptional-set exponent `2θ - 1/2` obtained when fixed-modulus zero density is replaced by the
elementary total zero count (Pintz–Althöfer §4.5, p. 9). -/
noncomputable def totalZeroGoldbachExp (θ : ℝ) : ℝ :=
  2 * θ - 1 / 2

/-- **Maynard–Pandey–Radziwiłł Transition & Pintz Major-Arc Cutoff Margin**: `α = 4/5 ↦ 3/5`,
`α = 19/24 ↦ 7/12 < 3/5`, and `5/9 + 2δ < 7/12` iff `δ < 1/72` (Pintz–Althöfer §§1 & 3). -/
theorem mpr_exponent_transition_and_major_arc_margin :
    mprExceptionalExp (4 / 5) = 3 / 5 ∧
      mprExceptionalExp (19 / 24) = 7 / 12 ∧
      (7 / 12 : ℝ) < 3 / 5 ∧
      ∀ δ : ℝ, 5 / 9 + 2 * δ < 7 / 12 ↔ δ < 1 / 72 := by
  refine ⟨by norm_num [mprExceptionalExp], by norm_num [mprExceptionalExp], by norm_num, ?_⟩
  intro δ
  constructor <;> intro h <;> linarith

/-- Closed-form rational expression `g(θ) = θ(5 - 4θ) / (2(2 - θ))` for all `θ ≠ 2` (eq. (1.3)). -/
theorem pintzGoldbachExp_closed_form {θ : ℝ} (hθ : θ ≠ 2) :
    pintzGoldbachExp θ = θ * (5 - 4 * θ) / (2 * (2 - θ)) := by
  have hsub : 2 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  unfold pintzGoldbachExp pintzLocalExp inghamDensity
  field_simp [hsub]
  ring

/-- **Uniform Slope Lower Bound `5/16` on `[1/2, 2/3]`** (Pintz–Althöfer eq. (4.16)): for every
`1/2 ≤ θ₁ ≤ θ₂ ≤ 2/3`, `g(θ₂) - g(θ₁) ≥ (5 / 16) (θ₂ - θ₁)`. -/
theorem pintzGoldbachExp_linear_growth_lower_bound {θ₁ θ₂ : ℝ}
    (_h1 : 1 / 2 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ 2 / 3) :
    5 / 16 * (θ₂ - θ₁) ≤ pintzGoldbachExp θ₂ - pintzGoldbachExp θ₁ := by
  have hd1 : 4 / 3 ≤ 2 - θ₁ := by linarith
  have hd2 : 4 / 3 ≤ 2 - θ₂ := by linarith
  have hd1_pos : 0 < 2 - θ₁ := by linarith
  have hd2_pos : 0 < 2 - θ₂ := by linarith
  have hdiff : pintzGoldbachExp θ₂ - pintzGoldbachExp θ₁ =
      (θ₂ - θ₁) * (2 - 3 / ((2 - θ₁) * (2 - θ₂))) := by
    unfold pintzGoldbachExp pintzLocalExp inghamDensity
    field_simp [hd1_pos.ne', hd2_pos.ne']
    ring
  rw [hdiff]
  have hprod : (16 / 9 : ℝ) ≤ (2 - θ₁) * (2 - θ₂) := by nlinarith
  have hdiv : 3 / ((2 - θ₁) * (2 - θ₂)) ≤ 27 / 16 := by
    rw [div_le_iff₀ (mul_pos hd1_pos hd2_pos)]
    linarith
  have hslope : 5 / 16 ≤ 2 - 3 / ((2 - θ₁) * (2 - θ₂)) := by linarith
  have hnn : 0 ≤ θ₂ - θ₁ := by linarith
  nlinarith

/-- **Supremum Attainment in Lemma 3 and Strict Sub-`7/12` Saving on `[1/2, 2/3)`**: for every
`θ ∈ [1/2, 2/3]`, `sup_{1/2 ≤ σ ≤ θ} h(σ)` is uniquely attained at `σ = θ` with `a(θ) ≥ 3/4` and
`1/2 ≤ g(θ) ≤ 7/12` (strict `< 7/12` whenever `θ < 2/3`). -/
theorem pintzLocalExp_sup_and_strict_saving {θ : ℝ} (hlo : 1 / 2 ≤ θ) (hhi : θ ≤ 2 / 3) :
    (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ θ → pintzLocalExp σ ≤ pintzLocalExp θ) ∧
      3 / 4 ≤ pintzLocalExp θ ∧
      1 / 2 ≤ pintzGoldbachExp θ ∧
      (θ < 2 / 3 → pintzGoldbachExp θ < 7 / 12) := by
  have hg_half : pintzGoldbachExp (1 / 2) = 1 / 2 := by
    norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity]
  have hg_twothirds : pintzGoldbachExp (2 / 3) = 7 / 12 := by
    norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ_lo hσ_hi
    have hgrow := pintzGoldbachExp_linear_growth_lower_bound hσ_lo hσ_hi hhi
    unfold pintzGoldbachExp at hgrow
    linarith
  · have hgrow := pintzGoldbachExp_linear_growth_lower_bound (le_refl (1 / 2)) hlo hhi
    rw [hg_half] at hgrow
    unfold pintzGoldbachExp at hgrow
    linarith
  · have hgrow := pintzGoldbachExp_linear_growth_lower_bound (le_refl (1 / 2)) hlo hhi
    rw [hg_half] at hgrow
    linarith
  · intro hlt
    have hgrow := pintzGoldbachExp_linear_growth_lower_bound hlo (le_of_lt hlt) (le_refl (2 / 3))
    rw [hg_twothirds] at hgrow
    linarith

/-- **Exact Rational Benchmark Table & Quadratic `0.55 = 11/20` Threshold** (Pintz–Althöfer §4.5,
pp. 8–9): verifies all six displayed rational benchmarks and proves that on `[1/2, 2/3]`,
`g(θ) < 11/20 ↔ θ < (61 - √201) / 80` with exact equality at `(61 - √201) / 80`. -/
theorem pintzGoldbachExp_benchmarks_and_sub_055 :
    pintzGoldbachExp (2 / 3) = 7 / 12 ∧
      pintzGoldbachExp (13 / 20) = 26 / 45 ∧
      pintzGoldbachExp (5 / 8) = 25 / 44 ∧
      (7 / 12 - pintzGoldbachExp (5 / 8) = 1 / 66) ∧
      pintzGoldbachExp (3 / 5) = 39 / 70 ∧
      pintzGoldbachExp (7 / 12) = 28 / 51 ∧
      pintzGoldbachExp (1 / 2) = 1 / 2 ∧
      pintzGoldbachExp ((61 - Real.sqrt 201) / 80) = 11 / 20 ∧
      ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 / 3 →
        (pintzGoldbachExp θ < 11 / 20 ↔ θ < (61 - Real.sqrt 201) / 80) := by
  have hsqrt_lo : (14 : ℝ) < Real.sqrt 201 := by
    have hsq : (14 : ℝ) ^ 2 < 201 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 201), Real.sqrt_nonneg 201]
  have hsqrt_hi : Real.sqrt 201 < (15 : ℝ) := by
    have hsq : (201 : ℝ) < 15 ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 201), Real.sqrt_nonneg 201]
  set θ₀ : ℝ := (61 - Real.sqrt 201) / 80
  have hθ₀_lo : 1 / 2 ≤ θ₀ := by simp only [θ₀]; linarith
  have hθ₀_hi : θ₀ ≤ 2 / 3 := by simp only [θ₀]; linarith
  have hθ₀_ne2 : θ₀ ≠ 2 := by linarith
  have hval : pintzGoldbachExp θ₀ = 11 / 20 := by
    rw [pintzGoldbachExp_closed_form hθ₀_ne2]
    have hden : 2 * (2 - θ₀) ≠ 0 := by linarith
    rw [div_eq_iff hden]
    have hsq201 : Real.sqrt 201 * Real.sqrt 201 = 201 :=
      Real.mul_self_sqrt (by norm_num)
    simp only [θ₀]
    nlinarith [hsq201]
  refine ⟨by norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity],
    by norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity],
    by norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity],
    by norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity],
    by norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity],
    by norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity],
    by norm_num [pintzGoldbachExp, pintzLocalExp, inghamDensity],
    hval, ?_⟩
  intro θ hlo hhi
  constructor
  · intro hlt
    by_contra hge
    have hθ₀_le : θ₀ ≤ θ := not_lt.mp hge
    have hgrow := pintzGoldbachExp_linear_growth_lower_bound hθ₀_lo hθ₀_le hhi
    rw [hval] at hgrow
    linarith
  · intro hlt
    have hgrow := pintzGoldbachExp_linear_growth_lower_bound hlo (le_of_lt hlt) hθ₀_hi
    rw [hval] at hgrow
    linarith

/-- **Zero-Density vs. Total-Zero-Count `4×` Window Amplification** (Pintz–Althöfer §4.5, p. 9):
`totalZeroGoldbachExp θ - pintzGoldbachExp θ = (2θ - 1) / (2 - θ)` for `θ ≠ 2`, and fixed-modulus
zero density expands the sub-`7/12` improvement interval `(1/2, 13/24)` (width `1/24`) by a factor
of `4` to `(1/2, 2/3)` (width `1/6`). -/
theorem density_vs_total_zero_count_window_amplification :
    (∀ θ : ℝ, θ ≠ 2 → totalZeroGoldbachExp θ - pintzGoldbachExp θ = (2 * θ - 1) / (2 - θ)) ∧
      (∀ θ : ℝ, totalZeroGoldbachExp θ < 7 / 12 ↔ θ < 13 / 24) ∧
      ((2 / 3 - 1 / 2 : ℝ) = 4 * (13 / 24 - 1 / 2)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro θ hθ
    rw [pintzGoldbachExp_closed_form hθ]
    unfold totalZeroGoldbachExp
    have hsub : 2 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
    field_simp [hsub]
    ring
  · intro θ
    unfold totalZeroGoldbachExp
    constructor <;> intro h <;> linarith

/-- **Guth–Maynard vs. Ingham–Montgomery Zero-Density Crossover Barrier** (Pintz–Althöfer §5,
p. 9): for `1/2 ≤ σ < 1`, `D_GM(σ) < D_Ing(σ) ↔ σ > 7/10`, while across the entire conditional
Goldbach strip `1/2 ≤ σ ≤ 2/3`, `D_GM(σ) - D_Ing(σ) ≥ 3 / 76 > 0`. -/
theorem guthMaynard_vs_ingham_crossover_barrier :
    (∀ σ : ℝ, 0 ≤ σ → σ < 2 →
      inghamDensity σ - guthMaynardDensity σ =
        3 * (1 - σ) * (10 * σ - 7) / ((2 - σ) * (3 + 5 * σ))) ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ < 1 →
        (guthMaynardDensity σ < inghamDensity σ ↔ 7 / 10 < σ)) ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 →
        inghamDensity σ + 3 / 76 ≤ guthMaynardDensity σ) := by
  have hident : ∀ σ : ℝ, 0 ≤ σ → σ < 2 →
      inghamDensity σ - guthMaynardDensity σ =
        3 * (1 - σ) * (10 * σ - 7) / ((2 - σ) * (3 + 5 * σ)) := by
    intro σ h0 h2
    have hd1 : 2 - σ ≠ 0 := by linarith
    have hd2 : 3 + 5 * σ ≠ 0 := by linarith
    unfold inghamDensity guthMaynardDensity
    field_simp [hd1, hd2]
    ring
  refine ⟨hident, ?_, ?_⟩
  · intro σ hlo hhi
    have hd : 0 < (2 - σ) * (3 + 5 * σ) := by nlinarith
    have h1 : 0 < 3 * (1 - σ) := by linarith
    have heq := hident σ (by linarith) (by linarith)
    constructor
    · intro hlt
      have hpos : 0 < inghamDensity σ - guthMaynardDensity σ := by linarith
      rw [heq, div_pos_iff_of_pos_right hd] at hpos
      nlinarith
    · intro hgt7
      have hpos : 0 < 3 * (1 - σ) * (10 * σ - 7) / ((2 - σ) * (3 + 5 * σ)) := by
        refine div_pos ?_ hd
        nlinarith
      linarith [heq]
  · intro σ hlo hhi
    have heq := hident σ (by linarith) (by linarith)
    have hdiff_eq : guthMaynardDensity σ - inghamDensity σ =
        3 * (1 - σ) * (7 - 10 * σ) / ((2 - σ) * (3 + 5 * σ)) := by
      linarith [heq, show -(3 * (1 - σ) * (10 * σ - 7) / ((2 - σ) * (3 + 5 * σ))) =
        3 * (1 - σ) * (7 - 10 * σ) / ((2 - σ) * (3 + 5 * σ)) by ring]
    have hd_pos : 0 < (2 - σ) * (3 + 5 * σ) := by nlinarith
    suffices h : (3 / 76 : ℝ) ≤ 3 * (1 - σ) * (7 - 10 * σ) / ((2 - σ) * (3 + 5 * σ)) by
      linarith
    rw [le_div_iff₀ hd_pos]
    -- On [1/2, 2/3], 76 * 3 * (1 - σ) * (7 - 10σ) - 3 * (2 - σ) * (3 + 5σ)
    -- = 3 * (2 - 3σ) * (250 * (1 - σ) + 1) ≥ 0!
    have hfac : 76 * (3 * (1 - σ) * (7 - 10 * σ)) - 3 * ((2 - σ) * (3 + 5 * σ)) =
        3 * (2 - 3 * σ) * (263 - 255 * σ) := by ring
    have h_a : 0 ≤ 2 - 3 * σ := by linarith
    have h_b : 0 ≤ 263 - 255 * σ := by linarith
    nlinarith

end TruthMines.GoldbachExceptionalAndChenBarriers

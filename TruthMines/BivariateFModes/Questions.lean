import TruthMines.Frontier
import TruthMines.BivariateFModes.Classification

/-! # Modes, conditional bimodality, and total positivity of the bivariate F distribution -/

open Filter Set

namespace TruthMines.BivariateFModes

/-- Joint and boundary modes, radial strict descent, axis divergence below degree two,
opposite-direction conditional unimodality, and the sharp total-positivity (`TP₂`) boundary
`ν₂ - ν₁ ∈ {0} ∪ [2, ∞)` for the El-Bassiouny–Jones bivariate `F` distribution. -/
@[open_question, search_keys "El-Bassiouny Jones" "bivariate F unimodality" "bivariate F TP2"]
def BivariateFJointModesAndTP2Classification : Prop :=
  (∀ ⦃n₁ n₂ ν₁ ν₂ : ℝ⦄, 2 ≤ n₁ → 2 ≤ n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
    (ContinuousOn (fun p : ℝ × ℝ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2)
      (Ici 0 ×ˢ Ici 0) ∧
      closure (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = Ici 0 ×ˢ Ici 0) ∧
    (∃ F₁Star F₂Star : ℝ,
      0 ≤ F₁Star ∧ 0 ≤ F₂Star ∧
      ((0 < F₁Star ∧ 0 < F₂Star) ↔ (2 < n₁ ∧ 2 < n₂)) ∧
      (∀ F₁ F₂ : ℝ, (F₁, F₂) ≠ (F₁Star, F₂Star) →
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁Star F₂Star) ∧
      (∀ F₁ F₂ : ℝ, 0 ≤ F₁ → 0 ≤ F₂ → (F₁, F₂) ≠ (F₁Star, F₂Star) →
        StrictAntiOn (fun t : ℝ ↦
          bivariateFDensity n₁ n₂ ν₁ ν₂
            ((1 - t) * F₁Star + t * F₁) ((1 - t) * F₂Star + t * F₂))
          (Icc 0 1)) ∧
      (n₁ = 2 ∧ 2 < n₂ → F₁Star = 0 ∧ F₂Star = ν₂ * (n₂ - 2) / (n₂ * (ν₂ + 4))))) ∧
  (∀ ⦃n₁ n₂ ν₁ ν₂ : ℝ⦄, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
    (n₁ < 2 → ∀ F₂ > 0,
      Tendsto (fun F₁ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (nhdsWithin 0 (Ioi 0)) atTop) ∧
    (n₂ < 2 → ∀ F₁ > 0,
      Tendsto (fun F₂ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (nhdsWithin 0 (Ioi 0)) atTop) ∧
    (n₁ < 2 ∨ n₂ < 2 →
      (∀ B : ℝ, ∃ F₁ > 0, ∃ F₂ > 0, B < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) ∧
      ¬ ∃ p : ℝ × ℝ, ∀ F₁ > 0, ∀ F₂ > 0,
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ ≤ bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2)) ∧
  (∀ ⦃n₁ n₂ ν₁ ν₂ f₂ : ℝ⦄, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ → 0 < f₂ →
    (n₁ ≤ 2 → StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Ioi 0)) ∧
    (2 < n₁ → ∃ f₁Star : ℝ, 0 < f₁Star ∧
      StrictMonoOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Ioc 0 f₁Star) ∧
      StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Ici f₁Star) ∧
      ∀ f₁ ∈ Ioi (0 : ℝ), f₁ ≠ f₁Star →
        condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁ <
          condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁Star)) ∧
  (∀ ⦃n₁ n₂ ν₁ ν₂ : ℝ⦄, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
    (IsTP2OnOpenQuadrant (bivariateFDensity n₁ n₂ ν₁ ν₂) ↔
      (ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁)) ∧
    ((ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁) →
      (∀ F₁ > 0, ∀ F₂ > 0,
        0 < deriv (fun u₁ ↦ deriv (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) F₂) F₁) ∧
      (∀ ⦃F₁ F₁' F₂ F₂' : ℝ⦄, 0 < F₁ → F₁ < F₁' → 0 < F₂ → F₂ < F₂' →
        0 < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂)) ∧
    (0 < ν₂ - ν₁ ∧ ν₂ - ν₁ < 2 →
      ∃ F₁ F₁' F₂ F₂' : ℝ, 0 < F₁ ∧ F₁ < F₁' ∧ 0 < F₂ ∧ F₂ < F₂' ∧
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂ < 0))

theorem bivariateFJointModesAndTP2Classification_proved :
    BivariateFJointModesAndTP2Classification :=
  ⟨fun _ _ _ _ hn₁ hn₂ hν₁ hν₂ ↦
    ⟨continuousOn_bivariateFDensity_closedQuadrant hn₁ hn₂ hν₁ hν₂,
      bivariate_f_joint_and_boundary_modes hn₁ hn₂ hν₁ hν₂⟩,
   fun _ _ _ _ hn₁ hn₂ hν₁ hν₂ ↦ bivariate_f_axis_divergence hn₁ hn₂ hν₁ hν₂,
   fun _ _ _ _ _ hn₁ hn₂ hν₁ hν₂ hf₂ ↦ condDensityF1GivenF2_classification hn₁ hn₂ hν₁ hν₂ hf₂,
   fun _ _ _ _ hn₁ hn₂ hν₁ hν₂ ↦ bivariate_f_tp2_sharp_boundary hn₁ hn₂ hν₁ hν₂⟩

/-- For `(n₁, n₂, ν₁, ν₂) = (40, 50, 40, 41)`, the conditional density of `F₂` given `F₁ = 100`
has exactly two strict local modes separated by a strict local minimum (isolated to width `10⁻³`
in `y = 50 F₂ / 41`), and this bimodal structure persists on an open interval of `F₁` about `100`,
disproving the conditional unimodality assertion in §2.6 of El-Bassiouny and Jones (2009). -/
@[open_question, search_keys "El-Bassiouny Jones" "bivariate F conditional bimodality" "bimodal generalized F conditional"]
def BivariateFConditionalBimodality : Prop :=
  HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 100) ∧
  (∃ m₁ u m₂ : ℝ,
    50 * m₁ / 41 ∈ Ioo (19744 / 1000 : ℝ) (19745 / 1000 : ℝ) ∧
    50 * u / 41 ∈ Ioo (31395 / 1000 : ℝ) (31396 / 1000 : ℝ) ∧
    50 * m₂ / 41 ∈ Ioo (39327 / 1000 : ℝ) (39328 / 1000 : ℝ) ∧
    StrictMonoOn (condDensityF2GivenF1 40 50 40 41 100) (Ioc 0 m₁) ∧
    StrictAntiOn (condDensityF2GivenF1 40 50 40 41 100) (Icc m₁ u) ∧
    StrictMonoOn (condDensityF2GivenF1 40 50 40 41 100) (Icc u m₂) ∧
    StrictAntiOn (condDensityF2GivenF1 40 50 40 41 100) (Ici m₂)) ∧
  (∃ δ > 0, ∀ f₁ ∈ Ioo (100 - δ) (100 + δ),
    HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 f₁))

theorem bivariateFConditionalBimodality_proved : BivariateFConditionalBimodality :=
  condDensityF2GivenF1_bimodal_counterexample

end TruthMines.BivariateFModes

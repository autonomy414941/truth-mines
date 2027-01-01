module

public import TruthMines.Results.PostHocOraclePowerLoss.Score

/-! # The likelihood ratio as a single score for all positive levels -/

@[expose] public section

open Set MeasureTheory

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem likelihood_isScore (h : Q ≪ P) : IsScore P (likelihood P Q) :=
  ⟨likelihood_measurable P Q, likelihood_nonneg P Q, likelihood_integrable P Q, (integral_likelihood h).le⟩

private lemma likelihood_gap_bound {α y φ : ℝ} (hα : 0 < α) (hy : 0 ≤ y)
    (hφ : φ ∈ Icc 0 1) :
    y * φ - y * min 1 (α*y) ≤ φ / (4*α) := by
  have hcap := le_min zero_le_one (mul_nonneg hα.le hy)
  have hquad := likelihood_cap_gap hα y
  have h₁ := mul_nonneg (mul_nonneg hy hcap) (sub_nonneg.mpr hφ.2)
  have h₂ := mul_le_mul_of_nonneg_left hquad hφ.1
  rw [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁, h₂]

/-- When the menu spans from zero to one, the ordinary likelihood ratio itself
satisfies the simultaneous quarter-power guarantee (even under one-sided
absolute continuity). -/
theorem likelihood_endpoint (h : Q ≪ P) :
    IsScore P (likelihood P Q) ∧ ∀ α : ℝ, 0 < α →
      0 ≤ oracle P Q α - power Q (likelihood P Q) α ∧
      oracle P Q α - power Q (likelihood P Q) α ≤ 1 / 4 := by
  have hs := likelihood_isScore h
  refine ⟨hs, fun α hα => ⟨sub_nonneg.mpr (le_oracle (score_test hs hα.le)), ?_⟩⟩
  apply (sub_le_iff_le_add).mpr
  apply oracle_le hα.le
  intro φ hφ
  let R := likelihood P Q
  let ψ (x : Ω) := min 1 (α * R x)
  have hψ : IsTest P α ψ := score_test hs hα.le
  have hφi := integrable_unit (Q := P) hφ.1 hφ.2.1
  have hRφ : Integrable (fun x => R x * φ x) P :=
    (integrable_toReal_rnDeriv_mul_iff h).mpr (integrable_unit hφ.1 hφ.2.1)
  have hRψ : Integrable (fun x => R x * ψ x) P :=
    (integrable_toReal_rnDeriv_mul_iff h).mpr (integrable_unit hψ.1 hψ.2.1)
  have hpoint (x : Ω) : R x * φ x - R x * ψ x ≤ φ x / (4*α) :=
    likelihood_gap_bound hα (likelihood_nonneg P Q x) (hφ.2.1 x)
  have hh := integral_mono (hRφ.sub hRψ) (hφi.div_const (4*α)) hpoint
  change (∫ x, R x * φ x - R x * ψ x ∂P) ≤ ∫ x, φ x / (4*α) ∂P at hh
  rw [integral_sub hRφ hRψ, integral_div, integral_likelihood_mul h φ, integral_likelihood_mul h ψ] at hh
  have hbudget : (∫ x, φ x ∂P) / (4*α) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [hφ.2.2]
  change (∫ x, φ x ∂Q) ≤ 1/4 + ∫ x, ψ x ∂Q
  linarith

end TruthMines.Results.PostHocOraclePowerLoss

module

public import TruthMines.Results.PostHocOraclePowerLoss.PooledScore
public import TruthMines.Results.PostHocOraclePowerLoss.LikelihoodScore
public import TruthMines.Results.PostHocOraclePowerLoss.Menu

/-! # Post-hoc guarantees for probability laws -/

@[expose] public section

open MeasureTheory

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma oracle_regret_le_of_density {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) {α C : ℝ} (hα : 0 ≤ α) {E : Ω → ℝ}
    (H : ∀ φ, IsTest P α φ →
      (∫ x, φ x * likelihood P Q x ∂P) -
        (∫ x, min 1 (α * E x) * likelihood P Q x ∂P) ≤ C) :
    oracle P Q α - power Q E α ≤ C := by
  apply (sub_le_iff_le_add).2
  apply oracle_le hα
  intro φ hφ
  have hv (g : Ω → ℝ) : (∫ x, g x * likelihood P Q x ∂P) = ∫ x, g x ∂Q := by
    simpa only [mul_comm] using integral_likelihood_mul hQP g
  have hh := H _ hφ
  rw [hv, hv] at hh
  exact (sub_le_iff_le_add).mp hh

/-- A single score works on the entire interval. The power loss at a level
is bounded by the larger of its two relative gaps from the endpoints, times
one quarter of the oracle power at the largest level. -/
theorem measure_levelwise_upper (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ E, IsScore P E ∧ ∀ α, 0 < α → a ≤ α → α ≤ b →
      0 ≤ oracle P Q α - power Q E α ∧
      oracle P Q α - power Q E α ≤ oracle P Q b / 4 * max (1 - α/b) (1 - a/α) := by
  let R := likelihood P Q
  have hR : Measurable R := likelihood_measurable P Q
  have hR0 : ∀ x, 0 ≤ R x := likelihood_nonneg P Q
  let T := thresholdTest P R hR hR0 hb hb1
  obtain ⟨E, hE, H⟩ := density_levelwise_upper hR (likelihood_integrable P Q) hR0
    (integral_likelihood hQP) ha hab hb hb1
  have hmass : (∫ x, T.test x * R x ∂P) ≤ oracle P Q b := by
    calc
      _ = ∫ x, T.test x ∂Q := by
        simpa only [R, mul_comm] using integral_likelihood_mul hQP T.test
      _ ≤ _ := (T.power_eq_oracle hQP hb.le).le
  refine ⟨E, hE, ?_⟩
  intro α hα haα hαb
  refine ⟨regret_nonneg hα.le hE, oracle_regret_le_of_density hQP hα.le ?_⟩
  intro φ hφ
  exact (H α hα haα hαb φ hφ).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hmass (by norm_num))
    ((sub_nonneg.mpr ((div_le_one hb).mpr hαb)).trans (le_max_left _ _)))

/-- The same witnessing score can be chosen equal to the likelihood ratio on
the full range of positive levels. -/
theorem simultaneous_score (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ E, IsScore P E ∧ (a = 0 → b = 1 → E = likelihood P Q) ∧
      ∀ α, 0 < α → a ≤ α → α ≤ b →
        0 ≤ oracle P Q α - power Q E α ∧
        oracle P Q α - power Q E α ≤ oracle P Q b / 4 * max (1 - α/b) (1 - a/α) := by
  by_cases h : a = 0 ∧ b = 1
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨hE, H⟩ := likelihood_endpoint hQP
    refine ⟨_, hE, fun _ _ => rfl, fun α hα _ _ => ⟨(H α hα).1, ?_⟩⟩
    simpa [oracle_one, max_eq_right (show 1-α ≤ 1 by linarith)] using (H α hα).2
  · obtain ⟨E,hE,H⟩ := measure_levelwise_upper P Q hQP ha hab hb hb1
    exact ⟨E,hE,fun ha0 hb0 => (h ⟨ha0,hb0⟩).elim,H⟩

/-- Uniform absolute power loss for all levels in a menu with endpoints
`a` and `b`. Only absolute continuity of the alternative is required. -/
theorem measure_upper (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ E, IsScore P E ∧ ∀ α, 0 < α → a ≤ α → α ≤ b →
      oracle P Q α - power Q E α ≤ (1-a/b)/4 := by
  obtain ⟨E, hE, H⟩ := density_upper (likelihood_measurable P Q) (likelihood_integrable P Q)
    (likelihood_nonneg P Q) (integral_likelihood hQP) ha hab hb hb1
  exact ⟨E, hE, fun α hα haα hαb => oracle_regret_le_of_density hQP hα.le (H α hα haα hαb)⟩

end TruthMines.Results.PostHocOraclePowerLoss

module

public import TruthMines.Core.Probability.NeymanPearson

/-! # E-values and randomized post-hoc power -/

@[expose] public section

open MeasureTheory Set

namespace TruthMines.PostHocOraclePowerLoss

open TruthMines.Core.NeymanPearson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An e-value has null expectation at most one. -/
def IsScore (P : Measure Ω) (E : Ω → ℝ) : Prop :=
  Measurable E ∧ (∀ x, 0 ≤ E x) ∧ Integrable E P ∧ (∫ x, E x ∂P) ≤ 1

/-- Power when the level is chosen after the score has been fixed. -/
noncomputable def power (Q : Measure Ω) (E : Ω → ℝ) (α : ℝ) : ℝ :=
  ∫ x, min 1 (α * E x) ∂Q

/-- The maximum pointwise loss from capping a scaled nonnegative score. -/
lemma likelihood_cap_gap {k : ℝ} (hk : 0 < k) (z : ℝ) :
    z * (1 - min 1 (k*z)) ≤ 1 / (4*k) := by
  rcases le_total 1 (k*z) with h | h
  · rw [min_eq_left h, sub_self, mul_zero]
    positivity
  · rw [min_eq_right h, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*k*z-1)]

lemma score_test {P : Measure Ω} {E : Ω → ℝ} (hE : IsScore P E) {α : ℝ}
    (hα : 0 ≤ α) [IsProbabilityMeasure P] : IsTest P α (fun x => min 1 (α * E x)) := by
  have hm : Measurable (fun x => min 1 (α * E x)) := measurable_const.min (measurable_const.mul hE.1)
  have hv : ∀ x, min 1 (α * E x) ∈ Icc 0 1 := fun x =>
    ⟨le_min zero_le_one (mul_nonneg hα (hE.2.1 x)), min_le_left ..⟩
  refine ⟨hm, hv, ?_⟩
  calc
    _ ≤ ∫ x, α * E x ∂P := integral_mono (integrable_unit hm hv)
      (hE.2.2.1.const_mul _) (fun _ => min_le_right ..)
    _ ≤ α := by rw [integral_const_mul]; simpa using mul_le_mul_of_nonneg_left hE.2.2.2 hα

end TruthMines.PostHocOraclePowerLoss

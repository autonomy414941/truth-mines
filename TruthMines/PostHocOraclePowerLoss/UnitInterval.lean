module

public import TruthMines.PostHocOraclePowerLoss.Score
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Uniform null law and the two-prefix alternative -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace TruthMines.PostHocOraclePowerLoss

open TruthMines.Core.NeymanPearson

/-- Uniform null law on the closed unit interval, realized on the Borel line. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

noncomputable def prefixTest (j : ℝ) : ℝ → ℝ := (Iio j).indicator fun _ => 1

lemma prefix_measurable (j : ℝ) : Measurable (prefixTest j) :=
  measurable_const.indicator measurableSet_Iio

lemma prefix_mem (j x : ℝ) : prefixTest j x ∈ Icc 0 1 := by
  by_cases h : x < j <;> simp [prefixTest, Set.indicator, h]

lemma integral_prefix {j : ℝ} (hj : 0 ≤ j) (hj' : j ≤ 1) : ∫ x, prefixTest j x ∂unitLaw = j := by
  have heq : Iio j ∩ Icc (0 : ℝ) 1 = Ico 0 j := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor <;> rintro ⟨h, h'⟩
    · exact ⟨h'.1,h⟩
    · exact ⟨h', h, h'.le.trans hj'⟩
  simp [prefixTest, integral_indicator measurableSet_Iio, unitLaw, Measure.real,
    heq, Real.volume_Ico, ENNReal.toReal_ofReal hj]

/-- Equal mixture of uniform alternative laws on the two null prefixes. -/
noncomputable def stepDensity (l h x : ℝ) : ℝ :=
  prefixTest l x / (2*l) + prefixTest h x / (2*h)

lemma stepDensity_integrable (l h : ℝ) : Integrable (stepDensity l h) unitLaw :=
  ((integrable_unit (prefix_measurable l) (prefix_mem l)).div_const _).add
    ((integrable_unit (prefix_measurable h) (prefix_mem h)).div_const _)

lemma integral_stepDensity {l h : ℝ} (hl : 0 < l) (hlh : l < h) (hh : h ≤ 1) :
    (∫ x, stepDensity l h x ∂unitLaw) = 1 := by
  unfold stepDensity
  rw [integral_add ((integrable_unit (prefix_measurable l) (prefix_mem l)).div_const _)
    ((integrable_unit (prefix_measurable h) (prefix_mem h)).div_const _),
    integral_div, integral_div, integral_prefix hl.le (hlh.le.trans hh),
    integral_prefix (hl.trans hlh).le hh]
  field_simp [hl.ne', (hl.trans hlh).ne']
  ring

end TruthMines.PostHocOraclePowerLoss

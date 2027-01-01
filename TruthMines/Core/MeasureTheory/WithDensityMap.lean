/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Transport determinant densities through actual measurable coordinates. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TruthMines.Core.MeasureTheory.MeasureTransport

/-- Push a density through a measurable equivalence by composing it with the inverse. -/
theorem map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, setLIntegral_map hS (hf.comp e.symm.measurable) e.measurable]
  simp

/-- A relative Jacobian on the ambient space restricts to a commuting
measurable embedded chart. -/
theorem map_comap_embedding_of_scale {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ X) {E : Y → Y} (hE : Measurable E) (hEi : Function.Injective E)
    {j : X → Y} (hj : MeasurableEmbedding j) (hComm : ∀ x, j (e x) = E (j x))
    (μ : Measure Y) (c : ℝ≥0∞) (hmap : μ.map E = c • μ) :
    (μ.comap j).map e = c • μ.comap j := by
  ext S hS
  have hpre : j '' (e ⁻¹' S) = E ⁻¹' (j '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, hx, hComm x⟩
    · rintro ⟨x, hx, he⟩
      refine ⟨e.symm x, ?_, hEi ?_⟩
      · simpa only [mem_preimage, MeasurableEquiv.apply_symm_apply] using hx
      · rw [← hComm, MeasurableEquiv.apply_symm_apply]
        exact he
  rw [Measure.map_apply e.measurable hS, hj.comap_apply, hpre,
    ← Measure.map_apply hE (hj.measurableSet_image' hS), hmap,
    Measure.smul_apply, Measure.smul_apply, hj.comap_apply]

/-- A reciprocal density multiplier cancels a relative Jacobian. -/
theorem map_withDensity_eq_self_of_reciprocal {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    (μ : Measure X) {w : X → ℝ≥0∞} (hw : Measurable w) {a b : ℝ≥0∞}
    (hμ : μ.map e = a • μ) (hw' : w ∘ e.symm = b • w) (hab : a * b = 1) :
    (μ.withDensity w).map e = μ.withDensity w := by
  rw [map_withDensity_equiv e μ hw, hμ, withDensity_smul_measure, hw',
    withDensity_smul _ hw, smul_smul, hab, one_smul]

end TruthMines.Core.MeasureTheory.MeasureTransport

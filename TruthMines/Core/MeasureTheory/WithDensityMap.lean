/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Transport determinant densities through actual measurable coordinates. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TruthMines.Core.MeasureTransport

/-- Push a density through a measurable equivalence by composing it with the inverse. -/
theorem map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, setLIntegral_map hS (hf.comp e.symm.measurable) e.measurable]
  simp

end TruthMines.Core.MeasureTransport

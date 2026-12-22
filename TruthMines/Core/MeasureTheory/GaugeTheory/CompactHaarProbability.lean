module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Normalized Haar measure on compact groups

Compact left Haar probability is right invariant. This is shared by the
Peter–Weyl Fourier applications so their public statements do not need a
separate right invariance hypothesis.
-/

@[expose] public section

open MeasureTheory

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

/-- Uniqueness of normalized Haar makes the left-invariant measure right invariant. -/
theorem compactProbability_isMulRightInvariant :
    Measure.IsMulRightInvariant μ := by
  let : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) Set.univ isCompact_univ (by simp)
  let : μ.IsHaarMeasure := ⟨⟩
  constructor
  intro g
  let ν := μ.map (fun x => x * g)
  have hm : Measurable (fun x : G => x * g) := measurable_mul_const g
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    (inferInstance : IsProbabilityMeasure μ)
  let : Measure.IsMulLeftInvariant ν := MeasureTheory.isMulLeftInvariant_map_mul_right g
  let : ν.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := ν) Set.univ isCompact_univ (by simp)
  let : ν.IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

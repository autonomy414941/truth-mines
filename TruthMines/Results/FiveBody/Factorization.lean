module

public import TruthMines.Results.FiveBody.BinaryVolume
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Discarding the bounded center-of-mass factor

The constant from changing coordinates depends only on the chosen
linear equivalence. In particular it is independent of every scale
and every phase test.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

set_option synthInstance.maxSize 512

scoped instance productHaar {X Y : Type*} [AddGroup X] [AddGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasureSpace X] [MeasureSpace Y]
    [MeasurableAdd₂ X] [MeasurableAdd₂ Y] [SFinite (volume : Measure Y)]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    Measure.IsAddHaarMeasure (volume : Measure (X × Y)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A] [Measure.IsAddHaarMeasure (volume : Measure A)]

def jacobian (e : E ≃ₗ[ℝ] PairPhase × A) : ENNReal :=
  (Measure.addHaarScalarFactor (volume.map e) volume : NNReal)

lemma jacobian_finite (e : E ≃ₗ[ℝ] PairPhase × A) : jacobian e ≠ ⊤ :=
  ENNReal.coe_ne_top

end PhaseChange
end TruthMines.FiveBody

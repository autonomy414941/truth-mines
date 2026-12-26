module

public import TruthMines.Results.WilsonElectricTail.Basic

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]

def avLin (μ : Measure X) [IsProbabilityMeasure μ] : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (cInt f.continuous) (cInt g.continuous)
  map_smul' c f := integral_const_mul c f

/-- We also need to take averages of continuous functions with parameters. -/
def av (μ : Measure X) [IsProbabilityMeasure μ] : C(X, ℝ) →L[ℝ] ℝ :=
  (avLin μ).mkContinuous 1 fun f => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f‖) (f := f)
      (ae_of_all _ fun x => f.norm_coe_le_norm x)
    simpa [avLin, Measure.real_def] using h

theorem cAv {μ : Measure X} [IsProbabilityMeasure μ] {f : Y → X → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun y => ∫ x, f y x ∂μ) :=
  (av μ).continuous.comp (ContinuousMap.curry ⟨_,hf⟩).continuous

theorem cSwap [MeasurableSpace Y] [OpensMeasurableSpace Y] [CompactSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  integral_integral_swap_of_hasCompactSupport hf (HasCompactSupport.of_compactSpace _)

omit [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem int_eq {μ : Measure X} {f g : X → ℝ} (h : ∀ x, f x = g x) :
    (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by rw [funext h]

end TruthMines.Results.WilsonElectricTail

module

public import TruthMines.Results.PlanarSlicing.Uniform

/-!
# Compact parameters and angular integration
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

lemma direction_support : ∀ᵐ z ∂directions, z ∈ closedBall (0:ℂ) 1 :=
  unit_ae.mono fun z hz => by simp [mem_closedBall, hz]

lemma angle_product_int {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] {P : Measure B} [IsFiniteMeasure P] {K : Set B}
    (hc : IsCompact K) (hk : ∀ᵐ b ∂P, b ∈ K) {f : ℂ → B → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Integrable (Function.uncurry f) (directions.prod P) := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) 1).prod hc).bddAbove_image
    hf.norm.continuousOn
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae direction_support,
    Measure.quasiMeasurePreserving_snd.ae hk] with p hp hq
  exact hC (mem_image_of_mem _ (show p ∈ closedBall (0:ℂ) 1 ×ˢ K from ⟨hp,hq⟩))

lemma angular_continuous {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [LocallyCompactSpace T] {f : T → ℂ → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun t => ∫ z, f t z ∂directions := by
  have H := continuous_parametric_integral_of_continuous (μ := directions) hf
    (isCompact_closedBall (0:ℂ) 1)
  rwa [Measure.restrict_eq_self_of_ae_mem direction_support] at H

end TruthMines.Results.PlanarSlicing

/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Integration of left subgroup averages

The product integral of a left translation against subgroup probability
preserves the original Haar integral. Both the real and the finite-place
Godement--Jacquet compact-picture coefficient evaluations use this lemma.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure

namespace TruthMines.Core.MeasureTheory.HaarAverage

/-- Averaging a left-Haar-integrable function by a subgroup probability
preserves both integrability and its integral. -/
theorem integral_leftSubgroupAverage {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (K : Subgroup G) (κ : Measure K) [IsProbabilityMeasure κ]
    (μ : Measure G) [SFinite μ] [IsMulLeftInvariant μ]
    (F : G → ℂ) (hF : Measurable F) (hI : Integrable F μ) :
    Integrable (fun g => ∫ k : K, F (k.val * g) ∂κ) μ ∧
      (∫ g, (∫ k : K, F (k.val * g) ∂κ) ∂μ) = ∫ g, F g ∂μ := by
  let B : K × G → ℂ := fun p => F (p.1.val * p.2)
  have hB : Measurable B :=
    hF.comp ((measurable_subtype_coe.comp measurable_fst).mul measurable_snd)
  have hN (k : K) : (∫ g, ‖B (k,g)‖ ∂μ) = ∫ g, ‖F g‖ ∂μ :=
    (measurePreserving_mul_left μ k.val).integral_comp
      (MeasurableEquiv.mulLeft k.val).measurableEmbedding (fun g => ‖F g‖)
  have hJ : Integrable B (κ.prod μ) := by
    refine (integrable_prod_iff hB.aestronglyMeasurable).2 ⟨?_,?_⟩
    · exact Filter.Eventually.of_forall fun k =>
        (measurePreserving_mul_left μ k.val).integrable_comp_of_integrable hI
    · simp only [hN]
      exact integrable_const _
  have hFub : (∫ k, ∫ g, B (k,g) ∂μ ∂κ) = ∫ g, ∫ k, B (k,g) ∂κ ∂μ :=
    integral_integral_swap (f := fun k g => B (k,g)) hJ
  have hK (k : K) : (∫ g, B (k,g) ∂μ) = ∫ g, F g ∂μ :=
    (measurePreserving_mul_left μ k.val).integral_comp (MeasurableEquiv.mulLeft k.val).measurableEmbedding F
  refine ⟨hJ.integral_prod_right,?_⟩
  change (∫ g, ∫ k, B (k,g) ∂κ ∂μ) = _
  rw [← hFub]
  simp only [hK, integral_const, probReal_univ, one_smul]

end TruthMines.Core.MeasureTheory.HaarAverage

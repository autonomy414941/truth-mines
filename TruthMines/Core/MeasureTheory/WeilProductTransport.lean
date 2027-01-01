/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.WeilTransport
import TruthMines.Core.MeasureTheory.FactorizationHaar

/-! # Product-group Weil cutoff and isomorphism transport

The exact general Weil quotient construction admits finite normalized
cutoffs and functorial Haar transport along actual group isomorphisms.
These are used for cyclic product orbital integration. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set Topology Function
open scoped Classical ENNReal Pointwise
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
namespace TruthMines.Core.MeasureTheory.Weil

section Cutoff
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]
variable (H : Subgroup G)

/-- A normalized cutoff can always be made everywhere finite without
changing the exact fiber mass. -/
theorem exists_finite_normalizedCutoff
    (η : Measure H) [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) :
    ∃ c : G → ℝ≥0∞, Measurable c ∧ (∀ x, c x < ∞) ∧
      ∀ x, (∫⁻ u : H, c (u.val*x) ∂η) = 1 := by
  obtain ⟨a,ha,ha1⟩ := exists_normalizedCutoff H η hH
  let c (x : G) := if a x = ∞ then 0 else a x
  have hc : Measurable c := Measurable.ite (measurableSet_eq_fun ha measurable_const) measurable_const ha
  refine ⟨c,hc,fun x => ?_,fun g => ?_⟩
  · by_cases hx : a x = ∞ <;> simp [c,hx,lt_top_iff_ne_top]
  · rw [← ha1 g]
    apply lintegral_congr_ae
    have hf : Measurable (fun u : H => a (u.val*g)) := ha.comp (measurable_subtype_coe.mul measurable_const)
    have hF := ae_lt_top hf (by rw [ha1]; exact ENNReal.one_ne_top)
    filter_upwards [hF] with u hu
    simp [c,hu.ne]



/-- Any measurable normalized cutoff gives the canonical Weil quotient measure. -/
theorem quotientMeasureLCSC_eq_cutoff (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) {c : G → ℝ≥0∞} (hc : Measurable c)
    (hc₁ : ∀ x, (∫⁻ u : H, c (u.val*x) ∂η) = 1) :
    (μ.withDensity c).map (inverseCoset H) = quotientMeasureLCSC H μ η hH := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  let : IsInvInvariant η := TruthMines.Core.MeasureTheory.HaarFactorization.invInvariant_of_left_right η
    (Classical.arbitrary (TopologicalSpace.PositiveCompacts H))
  exact quotientMeasureLCSC_unique H μ η hH _
    (fun hf => lintegral_of_normalizedCutoff H μ η hc hc₁ hf)


end Cutoff

section Transport
variable {G G' : Type*} [Group G] [Group G']
    [TopologicalSpace G] [TopologicalSpace G'] [IsTopologicalGroup G] [IsTopologicalGroup G']
variable {H : Subgroup G} {H' : Subgroup G'} (e : G ≃ₜ* G')
    (he : ∀ g : G, g ∈ H ↔ e g ∈ H')

/-- The map of actual left cosets induced by an ambient group isomorphism
carrying one actual subgroup onto the other. -/
def quotientTransport : G ⧸ H → G' ⧸ H' :=
  descend H (fun g => inverseCoset H' (e g)) (by
    intro u g
    rw [map_mul]
    exact inverseCoset_subgroup_mul H' (restrictedTransport e he u) (e g))

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
@[simp] theorem quotientTransport_inverseCoset (g : G) :
    quotientTransport e he (inverseCoset H g) = inverseCoset H' (e g) := by
  exact descend_inverseCoset H _ _ g

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']
    [LocallyCompactSpace G] [LocallyCompactSpace G'] [T2Space G] [T2Space G']
    [SecondCountableTopology G] [SecondCountableTopology G']

omit [LocallyCompactSpace G] [LocallyCompactSpace G'] [T2Space G] [T2Space G'] [SecondCountableTopology G] [SecondCountableTopology G'] in
theorem measurable_quotientTransport : Measurable (quotientTransport e he) :=
  measurable_descend H ((measurable_inverseCoset H').comp e.continuous.measurable) _

/-- Functoriality of the canonical Weil quotient under exact Haar
transport, including arbitrary closed noncompact subgroups. -/
theorem map_quotientMeasureLCSC_transport (hH : IsClosed (H : Set G)) (hH' : IsClosed (H' : Set G'))
    (μ : Measure G) (μ' : Measure G') [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (η : Measure H) (η' : Measure H') [η.IsHaarMeasure] [η.IsMulRightInvariant]
    [η'.IsHaarMeasure] [η'.IsMulRightInvariant]
    (hμ : MeasurePreserving e μ μ') (hη : MeasurePreserving (restrictedTransport e he) η η') :
    (quotientMeasureLCSC H μ η hH).map (quotientTransport e he) =
      quotientMeasureLCSC H' μ' η' hH' := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace H' := hH'.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  let : SecondCountableTopology H' :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H' → G')).secondCountableTopology
  apply quotientMeasureLCSC_unique H' μ' η' hH'
  intro f hf
  have hav : (leftAverage H' η' f) ∘ quotientTransport e he =
      leftAverage H η (f ∘ e) := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    rw [Function.comp_apply,quotientTransport_inverseCoset,leftAverage_projection η' hf,
      leftAverage_projection η (hf.comp hμ.measurable)]
    have ht : Measurable (fun u : H' => f (u.val*e g)) :=
      hf.comp (measurable_subtype_coe.mul measurable_const)
    have hh := hη.lintegral_comp ht
    simpa [Function.comp_apply,←map_mul] using hh.symm
  rw [lintegral_map (measurable_leftAverage η' hf) (measurable_quotientTransport e he),←Function.comp_def,hav,
    lintegral_quotientMeasureLCSC H μ η hH (hf.comp hμ.measurable)]
  exact hμ.lintegral_comp hf

end Transport

end TruthMines.Core.MeasureTheory.Weil

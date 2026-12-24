/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration

/-! # Exact transport of Weil quotient measures under group isomorphisms -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set Function Topology
open scoped ENNReal Classical
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
namespace TruthMines.Core.MeasureTheory.Weil
variable {G G' : Type*} [Group G] [Group G']
    [TopologicalSpace G] [TopologicalSpace G'] [IsTopologicalGroup G] [IsTopologicalGroup G']
variable {H : Subgroup G} {H' : Subgroup G'} (e : G ≃ₜ* G')
    (he : ∀ g : G, g ∈ H ↔ e g ∈ H')

/-- The exact restriction of the ambient continuous group isomorphism. -/
def restrictedTransport : H ≃ₜ* H' where
  toMulEquiv := {
    toFun := fun g => ⟨e g.val,(he g.val).mp g.property⟩
    invFun := fun g => ⟨e.symm g.val,(he (e.symm g.val)).mpr (by simp)⟩
    left_inv := fun g => Subtype.ext (e.symm_apply_apply g.val)
    right_inv := fun g => Subtype.ext (e.apply_symm_apply g.val)
    map_mul' := fun a b => Subtype.ext (e.map_mul a.val b.val) }
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
@[simp] theorem restrictedTransport_apply (g : H) :
    (restrictedTransport e he g).val = e g.val := rfl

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

theorem continuous_quotientTransport :
    Continuous (quotientTransport e he) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  have hf : quotientTransport e he ∘ QuotientGroup.mk =
      fun g => inverseCoset H' (e g⁻¹) := by
    funext g
    change quotientTransport e he (QuotientGroup.mk g) = _
    rw [show (QuotientGroup.mk g : G ⧸ H) = inverseCoset H g⁻¹ by simp [inverseCoset],
      quotientTransport_inverseCoset]
  rw [hf]
  exact (continuous_inverseCoset H').comp (e.continuous.comp continuous_inv)

def quotientTransportHomeomorph : (G ⧸ H) ≃ₜ (G' ⧸ H') where
  toFun := quotientTransport e he
  invFun := quotientTransport e.symm (by intro g; simpa using (he (e.symm g)).symm)
  left_inv := by
    intro q
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    simp
  right_inv := by
    intro q
    obtain ⟨g,rfl⟩ := inverseCoset_surj H' q
    simp
  continuous_toFun := continuous_quotientTransport e he
  continuous_invFun := continuous_quotientTransport e.symm (by intro g; simpa using (he (e.symm g)).symm)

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

end TruthMines.Core.MeasureTheory.Weil

noncomputable section
open scoped ENNReal Classical
open Set Function Topology MeasureTheory MeasureTheory.Measure
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil

namespace TruthMines.Core.MeasureTheory.Weil
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {C C' H : Subgroup G} (t : G)
variable (e : C ≃ₜ* C') (he : ∀ c : C, (e c : G) = t * c.val * t⁻¹)

/-- Left translation of representatives gives the genuine quotient map
for conjugate subgroups, with the displayed actual conjugation. -/
def translateQuotient : G ⧸ C → G ⧸ C' :=
    descend C (fun g => inverseCoset C' (t*g)) (by
      intro c g
      rw [show t*((c:G)*g) = (e c:G)*(t*g) by rw [he]; group]
      exact inverseCoset_subgroup_mul C' (e c) _)

omit [IsTopologicalGroup G] in
@[simp] theorem translateQuotient_inverseCoset (g : G) :
    translateQuotient t e he (inverseCoset C g) = inverseCoset C' (t*g) :=
  descend_inverseCoset C _ _ g

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

omit [SecondCountableTopology G] in
theorem measurable_translateQuotient : Measurable (translateQuotient t e he) :=
  measurable_descend C ((measurable_inverseCoset C').comp (measurable_const_mul t)) _

/-- The canonical quotient measures transport under left translation
when subgroup Haar measures are transported by its conjugation. -/
theorem map_quotientMeasure_leftTranslate (μ : Measure G)
    [SigmaFinite μ] [IsMulLeftInvariant μ]
    (η : Measure C) [SigmaFinite η] [IsHaarMeasure η] [IsMulRightInvariant η]
    (η' : Measure C') [SigmaFinite η'] [IsHaarMeasure η'] [IsMulRightInvariant η']
    (hη : MeasurePreserving e η η')
    (hC : IsClosed (C : Set G)) (hC' : IsClosed (C' : Set G))
    (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G)) :
    (quotientMeasure C H μ η).map (translateQuotient t e he) =
      quotientMeasure C' H μ η' := by
  apply quotientMeasure_unique μ η' hC' ho hc
  intro f hf
  let L : G→G := fun x => t*x
  have hL : Measurable L := measurable_const_mul t
  have hav : (leftAverage C' η' f) ∘ translateQuotient t e he =
      leftAverage C η (f ∘ L) := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj C q
    rw [Function.comp_apply,translateQuotient_inverseCoset,
      leftAverage_projection η' hf,leftAverage_projection η (hf.comp hL)]
    have hm := hf.comp (measurable_subtype_coe.mul measurable_const :
      Measurable (fun c : C' => (c:G)*(t*g)))
    calc
      _ = ∫⁻ c : C,f ((e c:G)*(t*g)) ∂η := (hη.lintegral_comp hm).symm
      _ = _ := by
        apply lintegral_congr
        intro c
        change f ((e c:G)*(t*g)) = f (t*((c:G)*g))
        rw [he]
        congr 1
        group
  rw [lintegral_map (measurable_leftAverage η' hf) (measurable_translateQuotient t e he)]
  change (∫⁻ q, ((leftAverage C' η' f) ∘ translateQuotient t e he) q
      ∂quotientMeasure C H μ η) = _
  rw [hav,lintegral_quotientMeasure_leftAverage μ η hC ho hc (hf.comp hL)]
  exact (measurePreserving_mul_left μ t).lintegral_comp hf

end TruthMines.Core.MeasureTheory.Weil

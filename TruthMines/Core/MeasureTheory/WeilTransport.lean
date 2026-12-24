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

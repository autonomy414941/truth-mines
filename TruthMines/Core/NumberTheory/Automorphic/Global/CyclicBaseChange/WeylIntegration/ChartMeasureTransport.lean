/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.ChartTopology

@[expose] public section
noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

section Transfer
variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace X'] [BorelSpace X']
variable [MeasurableSpace Y] [BorelSpace Y]

theorem continuousOn_of_chart {U : Set X} {Z : Set Y} (c : U≃ₜ Z) (f : X→Y)
    (hc : ∀ x : U, (c x).val=f x.val) : ContinuousOn f U := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp c.continuous).congr hc

/-- Transport a local Haar chart by homeomorphisms preserving the
specified source and target measures. -/
theorem transport_measureChart {U : Set X} {Z : Set Y} (hU : IsOpen U) (hZ : IsOpen Z)
    (c : U≃ₜ Z) (f : X→Y) (hc : ∀ x : U, (c x).val=f x.val)
    (d : X≃ₜ X') (b : Y≃ₜ Y) (F : X'→Y)
    (hF : ∀ x, F (d x)=b (f x))
    (μ : Measure X) (μ' : Measure X') (ν : Measure Y) (D : ℝ≥0∞)
    (hd : μ.map d=μ') (hb : ν.map b=ν)
    (hμ : ν.restrict Z=D • (μ.restrict U).map f) :
    ∃ c' : (d '' U)≃ₜ (b '' Z), (∀ x, (c' x).val=F x.val) ∧
      ν.restrict (b '' Z)=D • (μ'.restrict (d '' U)).map F := by
  let c' := (d.image U).symm.trans (c.trans (b.image Z))
  have hc' (x : d '' U) : (c' x).val=F x.val := by
    let z := (d.image U).symm x
    have hz : d z.val=x.val := congrArg Subtype.val ((d.image U).apply_symm_apply x)
    change b (c z).val=F x.val
    rw [hc z,← hF z.val,hz]
  have hm (x : X) : (F ∘ d) x=(b ∘ f) x := hF x
  have hfd : AEMeasurable f (μ.restrict U) :=
    (continuousOn_of_chart c f hc).aemeasurable hU.measurableSet
  have hFd : AEMeasurable F (μ'.restrict (d '' U)) :=
    (continuousOn_of_chart c' F hc').aemeasurable (d.isOpenMap _ hU).measurableSet
  have hd' : (μ.restrict U).map d=μ'.restrict (d '' U) := by
    rw [← hd,Measure.restrict_map d.continuous.measurable (d.isOpenMap _ hU).measurableSet,d.injective.preimage_image]
  have hb' : (ν.restrict Z).map b=ν.restrict (b '' Z) := by
    calc
      _ = (ν.map b).restrict (b '' Z) := by
        rw [Measure.restrict_map b.continuous.measurable (b.isOpenMap _ hZ).measurableSet,b.injective.preimage_image]
      _ = _ := by rw [hb]
  refine ⟨c',hc',?_⟩
  rw [← hb',hμ,Measure.map_smul _ b.continuous.measurable.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable b.continuous.measurable.aemeasurable hfd,
    ← show F ∘ d=b ∘ f from funext hm,← AEMeasurable.map_map_of_aemeasurable
      (hd'.symm ▸ hFd) d.continuous.measurable.aemeasurable,hd']

/-- Restrict the exact change-of-variables equation to any measurable
part of an open homeomorphic chart. -/
theorem restrict_measureChart {U : Set X} {Z : Set Y} (hU : IsOpen U) (hZ : IsOpen Z)
    (c : U≃ₜ Z) (f : X→Y) (hc : ∀ x : U, (c x).val=f x.val)
    (μ : Measure X) (ν : Measure Y) (D : ℝ≥0∞) (hμ : ν.restrict Z=D • (μ.restrict U).map f)
    (S : Set X) (hS : MeasurableSet S) (hs : S⊆U) :
    MeasurableSet (f '' S) ∧ ν.restrict (f '' S)=D • (μ.restrict S).map f := by
  have hsub : f '' S⊆Z := by rintro y ⟨x,hx,rfl⟩; exact (hc ⟨x,hs hx⟩) ▸ (c ⟨x,hs hx⟩).prop
  have he : f '' S = Subtype.val '' (c '' (Subtype.val ⁻¹' S : Set U)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨c ⟨x,hs hx⟩,⟨⟨x,hs hx⟩,hx,rfl⟩,hc ⟨x,hs hx⟩⟩
    · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x.val,hx,(hc x).symm⟩
  have hm : MeasurableSet (f '' S) := by
    rw [he]
    exact (MeasurableEmbedding.subtype_coe hZ.measurableSet).measurableSet_image.mpr
      (c.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (measurable_subtype_coe hS))
  have hf : AEMeasurable f (μ.restrict U) :=
    (continuousOn_of_chart c f hc).aemeasurable hU.measurableSet
  have hpre : f ⁻¹' (f '' S) ∩ U=S := by
    ext x
    constructor
    · rintro ⟨⟨z,hz,heq⟩,hx⟩
      have h : (⟨z,hs hz⟩:U)=⟨x,hx⟩ := c.injective (Subtype.ext
        ((hc ⟨z,hs hz⟩).trans (heq.trans (hc ⟨x,hx⟩).symm)))
      have he' : z=x := congrArg Subtype.val h
      exact he' ▸ hz
    · intro hx; exact ⟨⟨x,hx,rfl⟩,hs hx⟩
  refine ⟨hm,?_⟩
  calc
    _ = (ν.restrict Z).restrict (f '' S) := by rw [Measure.restrict_restrict hm,inter_eq_left.mpr hsub]
    _ = _ := by
      rw [hμ,Measure.restrict_smul,Measure.restrict_map_of_aemeasurable hf hm,
        Measure.restrict_restrict₀ (hf.nullMeasurable hm),hpre]

end Transfer
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

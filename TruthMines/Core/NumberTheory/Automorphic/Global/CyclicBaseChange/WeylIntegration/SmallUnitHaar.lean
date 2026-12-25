/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.SmallUnitBall

/-!
# Haar normalization in small unit charts

The actual Haar measure of the small compact open subgroup fixes the
coordinate density. No compatibility of arbitrary Haar normalizations
is assumed.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {k A V : Type*} [NontriviallyNormedField k]
variable [NormedRing A] [NormedAlgebra k A] [CompleteSpace A]
variable [NormedAddCommGroup V] [NormedSpace k V] [IsUltrametricDist V]
variable [CompleteSpace V] [ProperSpace V] [SecondCountableTopology V]
variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Aˣ] [BorelSpace Aˣ] [SecondCountableTopology Aˣ]

/-- Actual multiplicative Haar, in the coordinate ball about the identity,
is a constant multiple of the additive Haar restriction; the constant
is the ratio of the masses of the full balls. -/
theorem map_restrict_coordinateUnitBall (e : V ≃L[k] A) {r : ℝ}
    (h : SmallUnitBallData e r) (μ : Measure Aˣ) [μ.IsHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] :
    (μ.restrict (coordinateUnitBall e h : Set Aˣ)).map (unitCoord e) =
      (μ (coordinateUnitBall e h : Set Aˣ) / ν (closedBall 0 r)) • ν.restrict (closedBall 0 r) := by
  let B := closedBall (0:V) r
  let K := coordinateUnitBall e h
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (coordinateUnitBall e h : Set Aˣ))
  let i : B → V := Subtype.val
  let j : K → Aˣ := Subtype.val
  let E := coordinateUnitHomeomorph e h
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK : MeasurableSet (K : Set Aˣ) := (isOpen_coordinateUnitBall e h).measurableSet
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hB
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hK
  let νB := ν.comap i
  let μK := μ.comap j
  let νK := νB.map E
  have hνB : νB.map i = ν.restrict B := map_comap_subtype_coe hB ν
  have hμK : μK.map j = μ.restrict (K : Set Aˣ) := map_comap_subtype_coe hK μ
  have hν : νB univ = ν B := by
    have hh := congrArg (fun m : Measure V => m univ) hνB
    simpa [Measure.map_apply hi.measurable,Measure.restrict_apply_univ] using hh
  have hμ : μK univ = μ (K : Set Aˣ) := by
    have hh := congrArg (fun m : Measure Aˣ => m univ) hμK
    simpa [Measure.map_apply hj.measurable,Measure.restrict_apply_univ] using hh
  have hνK : νK univ = ν B := by
    rw [Measure.map_apply E.continuous.measurable MeasurableSet.univ,preimage_univ,hν]
  let : IsFiniteMeasure μK :=
    ⟨by rw [hμ]; exact (isCompact_coordinateUnitBall e h).measure_lt_top⟩
  let : IsFiniteMeasure νK :=
    ⟨by rw [hνK]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let : IsMulLeftInvariant μK :=
    (Measure.IsHaarMeasure.comap μ (f:=K.subtype) (mH:=inferInstance)
      (isOpen_coordinateUnitBall e h).isOpenEmbedding_subtypeVal).toIsMulLeftInvariant
  let : IsMulLeftInvariant νK := by
    constructor
    intro g
    let c := coordLeft e (unitCoord e g.val)
    have hc := coordLeft_ball_bijective e h g.prop
    have hcont : Continuous c := by
      unfold c coordLeft coordMul
      exact (continuous_const.add continuous_id).add
        (e.symm.continuous.comp (continuous_const.mul e.continuous))
    have hcenter : closedBall (c 0) r = B := by
      change closedBall (coordLeft e (unitCoord e g.val) 0) r = B
      rw [coordLeft_apply_zero]
      ext z
      have hgp : dist (unitCoord e g.val) 0 ≤ r := g.prop
      exact ⟨fun hz => (dist_triangle_max z (unitCoord e g.val) 0).trans (max_le hz hgp),
        fun hz => (dist_triangle_max z 0 (unitCoord e g.val)).trans (max_le hz (by rw [dist_comm]; exact hgp))⟩
    have hs : SurjOn c B (closedBall (c 0) r) := by rw [hcenter]; exact hc.2.surjOn
    have hmap := map_restrict_closedBall_of_isometric_surj ν c 0 r h.pos.le hc.1 hs
    change (ν.restrict B).map c = _ at hmap
    rw [hcenter] at hmap
    let f : B → B := fun x => ⟨c x.val,hc.2.mapsTo x.prop⟩
    have hf : Measurable f := (hcont.comp continuous_subtype_val).subtype_mk _ |>.measurable
    have hif : i ∘ f = c ∘ i := rfl
    have hpres : νB.map f = νB := by
      apply hi.map_injective
      rw [Measure.map_map hi.measurable hf,hif,← Measure.map_map hcont.measurable hi.measurable,hνB,hmap]
    have hEq : (fun z : K => g*z) ∘ E = E ∘ f := by
      funext x
      apply Subtype.ext
      apply unitCoord_injective e
      change unitCoord e (g.val * coordUnit e x.val) = unitCoord e (coordUnit e (f x).val)
      rw [unitCoord_mul,unitCoord_coordUnit e h x.prop,unitCoord_coordUnit e h (f x).prop]
    change (νB.map E).map (fun z : K => g*z) = νB.map E
    rw [Measure.map_map (measurable_const_mul g) E.continuous.measurable,hEq,
      ← Measure.map_map E.continuous.measurable hf,hpres]
  have hpos : νK univ ≠ 0 := by
    rw [hνK]
    exact (IsUltrametricDist.isOpen_closedBall (0:V) h.pos.ne').measure_ne_zero ν
      ⟨0,mem_closedBall_self h.pos.le⟩
  have hfin : νK univ ≠ ∞ := measure_ne_top _ _
  have heq : μK = (μ (K : Set Aˣ) / ν B) • νK := by
    have hh := measure_eq_div_smul μK νK hpos hfin
    simpa only [hμ,hνK] using hh
  have hcoord : Measurable (unitCoord e) :=
    (e.symm.continuous.comp (Units.continuous_val.sub continuous_const)).measurable
  have he : (unitCoord e ∘ j) ∘ E = i := by
    funext x
    exact unitCoord_coordUnit e h x.prop
  rw [← hμK,Measure.map_map hcoord hj.measurable,heq,
    Measure.map_smul _ (hcoord.comp hj.measurable).aemeasurable]
  change _ = _ • _
  rw [show νK = νB.map E from rfl,
    Measure.map_map (hcoord.comp hj.measurable) E.continuous.measurable,he,hνB]

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

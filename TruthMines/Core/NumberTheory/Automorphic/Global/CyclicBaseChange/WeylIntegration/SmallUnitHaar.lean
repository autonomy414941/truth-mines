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

omit [IsUltrametricDist V] [CompleteSpace V] [ProperSpace V] [SecondCountableTopology V] [SecondCountableTopology Aˣ] in
theorem measurable_coordUnit (e : V ≃L[k] A) : Measurable (coordUnit e) := by
  let S := (fun p : V => 1+e p) ⁻¹' {a : A | IsUnit a}
  have hS : IsOpen S := Units.isOpen.preimage (continuous_const.add e.continuous)
  have hc : ContinuousOn (coordUnit e) S := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuousOn_iff.mpr
    have hcont : Continuous (fun p : V => 1+e p) := continuous_const.add e.continuous
    apply hcont.continuousOn.congr
    intro p hp
    change IsUnit (1+e p) at hp
    exact (by rw [Function.comp_apply,coordUnit,dite_eq_left hp,IsUnit.unit_spec])
  have hm := hc.measurable_piecewise (g:=fun _=> (1:Aˣ)) continuous_const.continuousOn hS.measurableSet
  have he : S.piecewise (coordUnit e) (fun _ => (1:Aˣ)) = coordUnit e := by
    funext p
    by_cases hp : p∈S
    · exact Set.piecewise_eq_of_mem _ _ _ hp
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp,coordUnit]
      change ¬IsUnit (1+e p) at hp
      rw [dite_eq_right hp]
  rwa [he] at hm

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

/-- Change of variables on any measurable portion of the actual small
unit ball; the same density works even when the portion is much smaller. -/
theorem map_coordUnit_restrict_subset (e : V ≃L[k] A) {r : ℝ} (h : SmallUnitBallData e r)
    (μ : Measure Aˣ) [μ.IsHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
    {S : Set V} (hS : MeasurableSet S) (hsub : S⊆closedBall 0 r) :
    μ.restrict (coordUnit e '' S) =
      (μ (coordinateUnitBall e h : Set Aˣ) / ν (closedBall 0 r)) •
        ((ν.restrict S).map (coordUnit e)) := by
  let K := coordinateUnitBall e h
  let B := closedBall (0:V) r
  let c := μ (K:Set Aˣ)/ν B
  have hcoord : Measurable (unitCoord e) :=
    (e.symm.continuous.comp (Units.continuous_val.sub continuous_const)).measurable
  have hmap := map_restrict_coordinateUnitBall e h μ ν
  have he : (coordUnit e ∘ unitCoord e) =ᵐ[μ.restrict (K:Set Aˣ)] id := by
    filter_upwards [ae_restrict_mem (isOpen_coordinateUnitBall e h).measurableSet] with g hg
    exact unitCoord_injective e (unitCoord_coordUnit e h hg)
  have hfull : μ.restrict (K:Set Aˣ) = c • (ν.restrict B).map (coordUnit e) := by
    have hh := congrArg (Measure.map (coordUnit e)) hmap
    rw [Measure.map_map (measurable_coordUnit e) hcoord,Measure.map_congr he,Measure.map_id,
      Measure.map_smul _ (measurable_coordUnit e).aemeasurable] at hh
    exact hh
  have himage : coordUnit e '' S = (K:Set Aˣ) ∩ unitCoord e ⁻¹' S := by
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hb := hsub hx
      exact ⟨by change unitCoord e (coordUnit e x)∈B; rw [unitCoord_coordUnit e h hb]; exact hb,
        by change unitCoord e (coordUnit e x)∈S; rw [unitCoord_coordUnit e h hb]; exact hx⟩
    · rintro ⟨hg,hs⟩
      exact ⟨unitCoord e g,hs,unitCoord_injective e (unitCoord_coordUnit e h hg)⟩
  have hD : MeasurableSet (coordUnit e '' S) := by
    rw [himage]; exact (isOpen_coordinateUnitBall e h).measurableSet.inter (hcoord hS)
  have hpre : coordUnit e ⁻¹' (coordUnit e '' S) ∩ B = S := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,hEq⟩,hx⟩
      have hc := congrArg (unitCoord e) hEq
      rw [unitCoord_coordUnit e h (hsub hy),unitCoord_coordUnit e h hx] at hc
      exact hc ▸ hy
    · intro hx; exact ⟨⟨x,hx,rfl⟩,hsub hx⟩
  calc
    _ = (μ.restrict (K:Set Aˣ)).restrict (coordUnit e '' S) := by
      rw [Measure.restrict_restrict hD]
      have hi : coordUnit e '' S ∩ (K:Set Aˣ) = coordUnit e '' S :=
        inter_eq_left.mpr (by rw [himage]; exact inter_subset_left)
      rw [hi]
    _ = _ := by
      rw [hfull,Measure.restrict_smul,
        Measure.restrict_map (measurable_coordUnit e) hD,
        Measure.restrict_restrict ((measurable_coordUnit e) hD),hpre]

theorem coordUnit_image_closedBall (e : V≃L[k] A) {r : ℝ} (h : SmallUnitBallData e r) :
    coordUnit e '' closedBall 0 r = (coordinateUnitBall e h : Set Aˣ) := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    change unitCoord e (coordUnit e x)∈closedBall 0 r
    rw [unitCoord_coordUnit e h hx]; exact hx
  · intro hg
    exact ⟨unitCoord e g,hg,unitCoord_injective e (unitCoord_coordUnit e h hg)⟩

theorem smallUnitDensity_eq (e : V≃L[k] A) {r R : ℝ} (h : SmallUnitBallData e r)
    (hR : SmallUnitBallData e R) (hrR : r≤R)
    (μ : Measure Aˣ) [μ.IsHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure] :
    μ (coordinateUnitBall e h : Set Aˣ) / ν (closedBall 0 r) =
      μ (coordinateUnitBall e hR : Set Aˣ) / ν (closedBall 0 R) := by
  have hm := map_coordUnit_restrict_subset e hR μ ν
    (S:=closedBall 0 r) isClosed_closedBall.measurableSet (closedBall_subset_closedBall hrR)
  rw [coordUnit_image_closedBall e h] at hm
  have he := congrArg (fun m : Measure Aˣ => m univ) hm
  simp only [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_coordUnit e) MeasurableSet.univ,Set.preimage_univ] at he
  rw [he,mul_div_assoc,ENNReal.div_self
    ((IsUltrametricDist.isOpen_closedBall (0:V) h.pos.ne').measure_ne_zero ν
      ⟨0,mem_closedBall_self h.pos.le⟩) (isCompact_closedBall _ _).measure_ne_top,mul_one]

/-- An analytic coordinate change on a smaller source ball has exactly
its linear Jacobian, multiplied by the actual target unit-chart density. -/
theorem map_unitJacobian (e : V≃L[k] A) {r R : ℝ}
    (hR : SmallUnitBallData e R) (μ : Measure Aˣ) [μ.IsHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] {f : V→V} {J : ℝ≥0∞}
    (hJ : J≠0) (hJ' : J≠∞) (hf : ContinuousOn f (closedBall 0 r))
    (hS : IsOpen (f '' closedBall 0 r)) (hsub : f '' closedBall 0 r⊆closedBall 0 R)
    (hjac : (ν.restrict (closedBall 0 r)).map f = J⁻¹ • ν.restrict (f '' closedBall 0 r)) :
    μ.restrict (coordUnit e '' (f '' closedBall 0 r)) =
      (μ (coordinateUnitBall e hR : Set Aˣ) / ν (closedBall 0 R) * J) •
        ((ν.restrict (closedBall 0 r)).map (coordUnit e ∘ f)) := by
  have hm := map_coordUnit_restrict_subset e hR μ ν hS.measurableSet hsub
  have hmf := congrArg (Measure.map (coordUnit e)) hjac
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_coordUnit e).aemeasurable
    (hf.aemeasurable isClosed_closedBall.measurableSet),
    Measure.map_smul _ (measurable_coordUnit e).aemeasurable] at hmf
  rw [hm,hmf,smul_smul]
  congr 1
  rw [mul_assoc,ENNReal.mul_inv_cancel hJ hJ',mul_one]

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # Weil quotient normalization by a covolume-one lattice in a closed subgroup. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Function _root_.MeasureTheory Topology
open scoped ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
namespace TruthMines.Core.MeasureTheory.Weil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]
variable (H : Subgroup G) (hH : IsClosed (H : Set G)) (Λ : Subgroup H)
variable (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant]
variable (μ : Measure G) [μ.IsHaarMeasure]
variable {D : Set G} (hD : MeasurableSet D)
variable (hUniq : ∀ g : G,∃! γ : Λ.map H.subtype,γ.val*g∈D)
variable (hVol : ∀ C : Set H,IsFundamentalDomain Λ C η→η C=1)

include hD hUniq hVol in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [η.IsHaarMeasure] [η.IsMulRightInvariant] in
private theorem fiber_volume_one (g : G) :
    η {u : H | u.val*g∈D}=1 := by
  apply hVol
  apply IsFundamentalDomain.mk'
  · exact (hD.preimage (measurable_subtype_coe.mul_const _)).nullMeasurableSet
  · intro u
    obtain ⟨z,hz,hzu⟩ := hUniq (u.val*g)
    let e := Λ.equivMapOfInjective H.subtype Subtype.val_injective
    let a := e.symm z
    have ha : (e a)=z := e.apply_symm_apply _
    refine ⟨a,?_,?_⟩
    · change a.val.val*u.val*g ∈ D
      have ha' : a.val.val=z.val := congrArg Subtype.val ha
      rw [ha',mul_assoc]
      exact hz
    · intro b hb
      apply e.injective
      rw [ha]
      apply hzu
      change b.val.val*(u.val*g)∈D
      rw [←mul_assoc]
      exact hb

include hD hUniq hVol in
/-- The ambient exact rational domain pushes to the canonical quotient
by the adelic subgroup precisely when its rational lattice is normalized
to covolume one. This does not require a special determinant slice. -/
theorem map_restrict_normalized_lattice_quotient :
    (μ.restrict D).map (inverseCoset H)=quotientMeasureLCSC H μ η hH := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H→G)).secondCountableTopology
  apply Measure.ext
  intro s hs
  let F := s.indicator (fun _ : G⧸H=>(1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hs
  let f := F ∘ inverseCoset H
  have hf : Measurable f := hF.comp (measurable_inverseCoset H)
  have hp : (fun g=>D.indicator f g) =
      (D ∩ inverseCoset H ⁻¹' s).indicator (fun _=>1) := by
    funext g
    by_cases hg : g∈D <;> by_cases hs' : inverseCoset H g∈s <;> simp [f,F,hg,hs']
  have hleft (q : G⧸H) : leftAverage H η (D.indicator f) q=F q := by
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    rw [leftAverage_projection η (hf.indicator hD)]
    let C : Set H := {u : H | u.val*g∈D}
    have hC : MeasurableSet C := hD.preimage (measurable_subtype_coe.mul_const _)
    have hterm (u : H) : D.indicator f (u.val*g) =
        C.indicator (fun _=>F (inverseCoset H g)) u := by
      by_cases hu : u.val*g∈D <;> simp [C,hu,f,inverseCoset_subgroup_mul]
    simp_rw [hterm]
    rw [MeasureTheory.lintegral_indicator hC,lintegral_const,Measure.restrict_apply_univ,
      fiber_volume_one H Λ η hD hUniq hVol g,mul_one]
  have h := lintegral_quotientMeasureLCSC H μ η hH (hf.indicator hD)
  simp_rw [hleft] at h
  rw [Measure.map_apply (measurable_inverseCoset H) hs,Measure.restrict_apply ((measurable_inverseCoset H) hs)]
  rw [hp] at h
  change (∫⁻ q,s.indicator (1 : (G⧸H)→ℝ≥0∞) q ∂quotientMeasureLCSC H μ η hH) =
    ∫⁻ g,(D ∩ inverseCoset H ⁻¹' s).indicator (1 : G→ℝ≥0∞) g ∂μ at h
  rw [lintegral_indicator_one hs,lintegral_indicator_one (hD.inter ((measurable_inverseCoset H) hs))] at h
  rw [Set.inter_comm]
  exact h.symm

include hD hUniq hVol in
theorem integral_normalized_lattice_quotient (f : G→ℂ) (hf : Measurable f)
    (hInv : ∀ (u : H) g,f (u.val*g)=f g) :
    (∫ g in D,f g ∂μ)=
      ∫ q,descend H f hInv q ∂quotientMeasureLCSC H μ η hH := by
  rw [←map_restrict_normalized_lattice_quotient H hH Λ η μ hD hUniq hVol]
  rw [integral_map (measurable_inverseCoset H).aemeasurable
    (measurable_descend H hf hInv).aestronglyMeasurable]
  simp_rw [descend_inverseCoset]

end TruthMines.Core.MeasureTheory.Weil
end

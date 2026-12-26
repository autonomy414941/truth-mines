/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.WeilProductTransport

/-! # A normalized Weil cutoff adapted to a reference open subgroup -/

@[expose] public noncomputable section
set_option autoImplicit false
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set Topology
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal

namespace TruthMines.Core.MeasureTheory.Weil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

variable (H K : Subgroup G)

/-- In the unit-mass reference fiber of a Weil quotient the normalized
cutoff can be chosen to be the indicator of the actual reference group.
Its value is one at every point of that group, not just almost everywhere. -/
theorem exists_finite_normalizedCutoff_reference
    (η : Measure H) [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hK : IsOpen (K : Set G))
    (hmass : η (K.comap H.subtype : Set H)=1) :
    ∃ c : G→ℝ≥0∞, Measurable c ∧ (∀ g,c g<∞) ∧
      (∀ g, (∫⁻ u : H,c (u.val*g) ∂η)=1) ∧ ∀ g∈K,c g=1 := by
  obtain ⟨c,hc,hfin,hcut⟩ := exists_finite_normalizedCutoff H η hH
  let B : Set G := ⋃ u : H, (fun k : G => u.val*k) '' (K : Set G)
  have hB : IsOpen B := isOpen_iUnion fun u : H =>
    (Homeomorph.mulLeft u.val).isOpenMap _ hK
  have hi (g : G) : g∈B ↔ ∃ u : H,∃ k : K,u.val*k.val=g := by
    simp only [B,Set.mem_iUnion,Set.mem_image]
    constructor
    · rintro ⟨u,k,hk,rfl⟩
      exact ⟨u,⟨k,hk⟩,rfl⟩
    · rintro ⟨u,k,rfl⟩
      exact ⟨u,k.val,k.property,rfl⟩
  have hstable (u : H) (g : G) : u.val*g∈B ↔ g∈B := by
    rw [hi,hi]
    constructor
    · rintro ⟨a,k,ha⟩
      refine ⟨u⁻¹*a,k,?_⟩
      calc
        _ = u.val⁻¹*(a.val*k.val) := by simp [mul_assoc]
        _ = g := by rw [ha,inv_mul_cancel_left]
    · rintro ⟨a,k,rfl⟩
      exact ⟨u*a,k,by simp [mul_assoc]⟩
  let c' (g : G) : ℝ≥0∞ := if g∈B then (K : Set G).indicator (fun _=>1) g else c g
  have hcm : Measurable c' := Measurable.ite hB.measurableSet
    (measurable_const.indicator hK.measurableSet) hc
  have htop (g : G) : c' g<∞ := by
    by_cases hg : g∈B
    · by_cases hk : g∈K
      · simp [c',hg,Set.indicator_of_mem hk]
      · simp [c',hg,Set.indicator_of_notMem hk]
    · simpa [c',hg] using hfin g
  refine ⟨c',hcm,htop,?_,?_⟩
  · intro g
    by_cases hg : g∈B
    · obtain ⟨a,k,ha⟩ := (hi g).mp hg
      let d : H→ℝ≥0∞ := (K.comap H.subtype : Set H).indicator (fun _=>1)
      have hKm : MeasurableSet (K.comap H.subtype : Set H) :=
        hK.measurableSet.preimage measurable_subtype_coe
      have hdm : Measurable d := measurable_const.indicator hKm
      have hpoint (u : H) : c' (u.val*g)=d (u*a) := by
        rw [show c' (u.val*g)=(K : Set G).indicator (fun _=>1) (u.val*g)
          from if_pos ((hstable u g).mpr hg),←ha,←mul_assoc]
        have hk (x : H) : x.val*k.val∈K ↔ x∈K.comap H.subtype :=
          K.mul_mem_cancel_right k.property
        change (K : Set G).indicator (fun _=>1) ((u*a).val*k.val)=d (u*a)
        by_cases hu : u*a∈K.comap H.subtype
        · rw [Set.indicator_of_mem ((hk _).mpr hu),show d (u*a)=1 from Set.indicator_of_mem hu _]
        · rw [Set.indicator_of_notMem (mt (hk _).mp hu),
            show d (u*a)=0 from Set.indicator_of_notMem hu _]
      calc
        _ = ∫⁻ u : H,d (u*a) ∂η := lintegral_congr hpoint
        _ = ∫⁻ u : H,d u ∂η := (measurePreserving_mul_right η a).lintegral_comp hdm
        _ = 1 := by
          change (∫⁻ u : H, (K.comap H.subtype : Set H).indicator (fun _=>1) u ∂η)=1
          rw [lintegral_indicator_const hKm,hmass,mul_one]
    · have hcon (u : H) : c' (u.val*g)=c (u.val*g) :=
        if_neg (mt (hstable u g).mp hg)
      exact (lintegral_congr hcon).trans (hcut g)
  · intro g hg
    have hb : g∈B := (hi g).mpr ⟨1,⟨g,hg⟩,by simp⟩
    rw [show c' g=(K : Set G).indicator (fun _=>1) g from if_pos hb,
      Set.indicator_of_mem hg]

/-- The ordinary Bochner version of the quotient cutoff formula, with
absolute integrability transferred in either direction. -/
theorem quotientMeasureLCSC_cutoff_integral
    (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]
    (η : Measure H) [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) {c : G→ℝ≥0∞} (hc : Measurable c)
    (hfin : ∀ x,c x<∞) (hc1 : ∀ x,(∫⁻ u : H,c (u.val*x) ∂η)=1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : G⧸H → E) (hF : Measurable F) :
    (Integrable F (quotientMeasureLCSC H μ η hH) ↔
      Integrable (fun g=>(c g).toReal • F (inverseCoset H g)) μ) ∧
    (∫ q,F q ∂quotientMeasureLCSC H μ η hH) =
      ∫ g,(c g).toReal • F (inverseCoset H g) ∂μ := by
  have hq := quotientMeasureLCSC_eq_cutoff H μ η hH hc hc1
  have hfin' : ∀ᵐ x ∂μ,c x<∞ := Filter.Eventually.of_forall hfin
  constructor
  · rw [←hq]
    exact (integrable_map_measure hF.aestronglyMeasurable
      (measurable_inverseCoset H).aemeasurable).trans
      (integrable_withDensity_iff_integrable_smul' hc hfin')
  · rw [←hq,integral_map (measurable_inverseCoset H).aemeasurable hF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hc hfin']

end TruthMines.Core.MeasureTheory.Weil
end

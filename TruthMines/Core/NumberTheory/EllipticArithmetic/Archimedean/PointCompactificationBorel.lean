/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.CompactifiedAffineX
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.TamagawaHaar

/-!
# The Borel space of the ordinary elliptic point compactification

The affine chart and the identity singleton generate both measurable
structures on the existing point type.
-/

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Classical

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

private theorem chart_measurable_iff {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {j : E → G} (hj : MeasurableEmbedding j) {O : G}
    (hO : MeasurableSet ({O} : Set G)) (cover : range j ∪ {O} = univ) (S : Set G) :
    MeasurableSet S ↔ MeasurableSet (j ⁻¹' S) := by
  refine ⟨fun h ↦ h.preimage hj.measurable, fun h ↦ ?_⟩
  have hpart : MeasurableSet (j '' (j ⁻¹' S)) := hj.measurableSet_image.mpr h
  have hpt : MeasurableSet (S ∩ {O}) := by
    by_cases hOmem : O ∈ S
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hOmem)]
      exact hO
    · have : S ∩ {O} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxo⟩
        exact hOmem ((mem_singleton_iff.mp hxo) ▸ hx)
      rw [this]
      exact MeasurableSet.empty
  have hsplit : S = j '' (j ⁻¹' S) ∪ (S ∩ {O}) := by
    rw [image_preimage_eq_inter_range, ← inter_union_distrib_left, cover, inter_univ]
  rw [hsplit]
  exact hpart.union hpt

/-- The ambient point-group measurable space is exactly the Borel space of
the ordinary affine compactification. The identity is a Borel singleton,
not an isolated point of a disjoint-union topology. -/
theorem nativePointAmbientBorel_eq_borel_compactification {K : Type*}
    [NontriviallyNormedField K] [SecondCountableTopology K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    nativePointAmbientBorel W = @borel W.toAffine.Point (nativePointAffineCompactificationTopology W) := by
  let G := W.toAffine.Point
  let E := NativeAffineLocus W
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let e : G ≃ₜ OnePoint E := nativePointAffineCompactificationHomeomorph W
  let j : E → G := fun x ↦ e.symm (x : OnePoint E)
  let M : MeasurableSpace G := nativePointAmbientBorel W
  let B : MeasurableSpace G := borel G
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let f := nativePointAffineBorelCoordinates W
  have cover : range j ∪ {(0 : G)} = univ := by
    apply eq_univ_of_forall
    intro P
    cases P with
    | zero => exact Or.inr rfl
    | some x y h => exact Or.inl ⟨⟨(x,y),h.1⟩,rfl⟩
  have hM0 : MeasurableSet[M] ({(0 : G)} : Set G) := by
    have hf : Measurable[M] f := comap_measurable f
    have heq : ({(0 : G)} : Set G) = f ⁻¹' {Sum.inl PUnit.unit} := by
      ext P
      cases P with
      | zero => simp [f, nativePointAffineBorelCoordinates, show (Affine.Point.zero : G) = 0 from rfl]
      | some x y he => simp [f, nativePointAffineBorelCoordinates]
    rw [heq]
    have hU : ({PUnit.unit} : Set PUnit.{1}) = univ := by
      ext x
      cases x
      simp
    have hI : MeasurableSet (Sum.inl '' ({PUnit.unit} : Set PUnit.{1}) :
        Set (PUnit.{1} ⊕ K × K)) := by
      rw [hU]
      exact MeasurableSet.univ.inl_image
    rw [image_singleton] at hI
    exact hI.preimage hf
  have hB0 : MeasurableSet[B] ({(0 : G)} : Set G) := by
    let : MeasurableSpace G := B
    let : BorelSpace G := ⟨rfl⟩
    have heq : ({(0 : G)} : Set G) = e ⁻¹' {OnePoint.infty} := by
      ext P
      cases P with
      | zero => simp [e, nativePointAffineCompactificationHomeomorph,
          nativePointAffineCompactificationEquiv, show (Affine.Point.zero : G) = 0 from rfl]
      | some x y he => simp [e, nativePointAffineCompactificationHomeomorph,
          nativePointAffineCompactificationEquiv]
    rw [heq]
    exact (OnePoint.isClosed_infty.preimage e.continuous).measurableSet
  have hB : @MeasurableEmbedding E G inferInstance B j := by
    let : MeasurableSpace G := B
    let : BorelSpace G := ⟨rfl⟩
    let : MeasurableSpace (OnePoint E) := borel (OnePoint E)
    let : BorelSpace (OnePoint E) := ⟨rfl⟩
    exact (e.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).measurableEmbedding
  have hM : @MeasurableEmbedding E G inferInstance M j := by
    let : MeasurableSpace G := M
    have hf : MeasurableEmbedding f := measurableEmbedding_nativePointAffineBorelCoordinates W
    have hc : MeasurableEmbedding (Subtype.val : E → K × K) :=
      MeasurableEmbedding.subtype_coe (nativeAffineLocus_isClosed W).measurableSet
    have he : f ∘ j = Sum.inr ∘ (Subtype.val : E → K × K) := rfl
    refine ⟨e.symm.injective.comp OnePoint.coe_injective, ?_, ?_⟩
    · apply measurable_comap_iff.mpr
      rw [he]
      exact measurable_inr.comp hc.measurable
    · intro s hs
      apply hf.measurableSet_image.mp
      rw [image_image]
      change MeasurableSet ((f ∘ j) '' s)
      rw [he]
      simpa only [image_image, Function.comp_def] using
        ((hc.measurableSet_image.mpr hs).inr_image :
          MeasurableSet (Sum.inr '' (Subtype.val '' s) : Set (PUnit.{1} ⊕ K × K)))
  apply MeasurableSpace.ext
  intro S
  exact (@chart_measurable_iff E G inferInstance M j hM 0 hM0 cover S).trans
    (@chart_measurable_iff E G inferInstance B j hB 0 hB0 cover S).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

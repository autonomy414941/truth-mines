/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.StrictSpatial
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullBaseChange

/-! # The deformation open is the complement of the strict transform

This is a comparison of the genuine open and closed immersions in the
affine-line blowup, not a comparison only away from the exceptional
fibre. -/
@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open scoped Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)
local notation "A" => affineAlgebra I a
local notation "B" => affineAlgebra (center I) (spatialGenerator I a)

private theorem strictSpatial_ker_native :
    RingHom.ker (strictSpatialQuotient I a) = Ideal.span {transverse I a} := by
  rw [strictSpatialQuotient,←RingHom.comap_ker,Polynomial.ker_evalRingHom]
  simp only [map_zero,sub_zero]
  refine (Ideal.map_symm (I := Ideal.span ({X} : Set A[X])) (spatialChartEquiv I a)).symm.trans ?_
  rw [Ideal.map_span,Set.image_singleton]
  exact congrArg (fun x : B ↦ Ideal.span ({x} : Set B)) (spatialBack_X I a)

private theorem strictSpatial_range :
    Set.range (Spec.map (CommRingCat.ofHom (strictSpatialQuotient I a))) =
      PrimeSpectrum.zeroLocus ({transverse I a} : Set B) := by
  have hg : Function.Surjective (strictSpatialQuotient I a) := by
    refine (show Function.Surjective (evalRingHom (0:A)) from fun x ↦ ⟨C x,eval_C ..⟩).comp
      (spatialChartEquiv I a).surjective
  change Set.range (PrimeSpectrum.comap (strictSpatialQuotient I a)) = _
  rw [range_comap_of_surjective _ _ hg,strictSpatial_ker_native,PrimeSpectrum.zeroLocus_span]

/-- The ambient time chart is exactly the complement of the actual closed
strict transform on the complete affine-line blowup. -/
theorem affineStrict_range :
    Set.range (affineStrictInclusion I) =
      ((deformationInclusion I).opensRange : Set (overAffine (center I)))ᶜ := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩ hy
    have H : y ∈ affineStrictInclusion I ⁻¹ᵁ (deformationInclusion I).opensRange := hy
    rw [strict_avoids_deformation] at H
    exact H
  · intro hx
    have H : x ∈ (deformationInclusion I).opensRange ⊔
        (⨆ b : I, (chartInclusion (center I) (spatialGenerator I b)).opensRange) := by
      rw [deformationCharts_cover]; exact Set.mem_univ x
    obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((TopologicalSpace.Opens.mem_sup.mp H).resolve_left hx)
    let j := chartInclusion (center I) (spatialGenerator I b)
    obtain ⟨y,rfl⟩ := (show x ∈ Set.range j from hb)
    have ht : ¬ y ∈ j ⁻¹ᵁ (deformationInclusion I).opensRange := hx
    rw [deformationInclusion_range,chartInclusion_preimage_chart] at ht
    have hm : transverse I b ∈ y.asIdeal := Classical.not_not.mp ht
    have hr := range_of_pullback_square (strictSpatial_cartesian I b)
    exact (Set.ext_iff.mp hr y).mp (by
      rw [strictSpatial_range]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.singleton_subset_iff.mpr hm))

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end

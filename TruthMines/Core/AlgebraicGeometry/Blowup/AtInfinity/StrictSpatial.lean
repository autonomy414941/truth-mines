/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.DeformationCover
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.StrictRees
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.InfinityDivisors

/-! # The strict transform in every spatial affine chart

The morphism is the restriction of the graded Rees quotient, not
merely one with the same support. In the chart with equation time = a·q
it is the polynomial section q = 0, retaining every nilpotent. -/
@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)
local notation "A" => affineAlgebra I a
local notation "B" => affineAlgebra (center I) (spatialGenerator I a)

/-- The polynomial zero section in the *actual* spatial chart ring. -/
def strictSpatialQuotient : B →+* A :=
  (evalRingHom (0 : A)).comp (spatialChartEquiv I a).toRingHom

private theorem strictSpatialQuotient_base :
    (strictSpatialQuotient I a).comp (algebraMap R[X] B) =
      (algebraMap R A).comp (evalRingHom (0:R)) := by
  apply Polynomial.ringHom_ext
  · intro r
    change (spatialMap I a (algebraMap R[X] B (C r))).eval 0 = _
    simp
  · change (spatialMap I a (algebraMap R[X] B X)).eval 0 = _
    simp

theorem strictSpatial_ker :
    (RingHom.ker (strictSpatialQuotient I a)).map (spatialChartEquiv I a).toRingHom =
      Ideal.span ({X} : Set A[X]) := by
  rw [strictSpatialQuotient,←RingHom.comap_ker,Ideal.map_comap_of_surjective (spatialChartEquiv I a).toRingHom
    (show Function.Surjective (spatialChartEquiv I a).toRingHom from (spatialChartEquiv I a).surjective),Polynomial.ker_evalRingHom]
  simp

/-- The actual closed embedding has the saturated inverse-image ideal:
membership in its kernel means that a power of the exceptional equation
takes the element into the original fibre ideal. -/
theorem strictSpatial_saturated_kernel (b : B) :
    strictSpatialQuotient I a b = 0 ↔ ∃ n : ℕ,
      (algebraMap R[X] B (C a.val)) ^ n * b ∈ Ideal.span ({algebraMap R[X] B X} : Set B) := by
  change (spatialChartEquiv I a b).eval 0 = 0 ↔ _
  rw [←transverse_mem_iff,←strict_saturation]
  apply exists_congr
  intro n
  rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton,← map_dvd_iff (spatialChartEquiv I a)]
  rw [map_mul,map_pow,spatial_total_equation]
  have h : spatialChartEquiv I a (algebraMap R[X] B (C a.val)) =
      C (algebraMap R A a.val) :=
    (spatialMap_base I a (C a.val)).trans (spatialTimeMap_C I a a.val)
  rw [h]

theorem strictSpatial_square :
    chartInclusion I a ≫ affineStrictInclusion I =
      Spec.map (CommRingCat.ofHom (strictSpatialQuotient I a)) ≫
        chartInclusion (center I) (spatialGenerator I a) := by
  let f := evalRingHom (0 : R)
  let p := blowupProjection I ≫ Spec.map (CommRingCat.ofHom f)
  have hp : CartierTest (center I) (chartInclusion I a ≫ p) :=
    (compareTo_cartier (center I) f I (center_map_eval I)).comp_flat _ _
  apply ext_of_cartier (center I) hp
  · simp only [Category.assoc,affineStrictInclusion_over,p,f]
  · rw [Category.assoc,chartInclusion_projection]
    change _ = chartInclusion I a ≫ blowupProjection I ≫ Spec.map (CommRingCat.ofHom f)
    rw [←Category.assoc,chartInclusion_projection,←Spec.map_comp,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (strictSpatialQuotient_base I a))

private theorem eval_parameter_spatial :
    mapReesPieces (evalRingHom (0:R)) (center I) I (center_map_eval I).le
      (parameter (center I) (spatialGenerator I a)) = parameter I a := by
  apply Subtype.ext
  change (monomial 1 (C a.val)).map (evalRingHom (0:R)) = monomial 1 a.val
  simp

private theorem eval_parameter_time :
    mapReesPieces (evalRingHom (0:R)) (center I) I (center_map_eval I).le
      (parameter (center I) (timeGenerator I)) = 0 := by
  apply Subtype.ext
  change (monomial 1 X).map (evalRingHom (0:R)) = 0
  simp

/-- These polynomial sections describe the whole inverse image of
each spatial chart in the strict transform, including its scheme structure. -/
theorem strictSpatial_cartesian :
    CategoryTheory.IsPullback (Spec.map (CommRingCat.ofHom (strictSpatialQuotient I a)))
      (chartInclusion I a) (chartInclusion (center I) (spatialGenerator I a))
      (affineStrictInclusion I) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (strictSpatial_square I a)
  rw [chartInclusion_range,chartInclusion_range,affineStrictInclusion,←reesProjMap_eq_compareTo,
    Proj.map_preimage_basicOpen,eval_parameter_spatial]

/-- No component of the strict transform meets the extended-deformation
open, scheme-theoretically: its inverse-image open is empty. -/
theorem strict_avoids_deformation :
    affineStrictInclusion I ⁻¹ᵁ (deformationInclusion I).opensRange = ⊥ := by
  rw [deformationInclusion_range,affineStrictInclusion,←reesProjMap_eq_compareTo,
    Proj.map_preimage_basicOpen,eval_parameter_time,Proj.basicOpen_zero]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end

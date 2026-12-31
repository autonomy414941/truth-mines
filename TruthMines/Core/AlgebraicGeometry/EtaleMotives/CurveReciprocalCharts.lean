/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveProjectiveLine
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteNormChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldCycleDimension
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Reciprocal affine coordinates on the proper projective line
The equalities are on the actual scheme overlap and its generic stalk. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

/-- The generic point of the ordinary projective line has true residue-field
transcendence degree one, for the given structural morphism. -/
theorem generic_trdeg_one : pointTranscendenceDegree (toBase K) (genericPoint (lineScheme K)) = 1 := by
  let j := chartMap K false
  rw [← genericPoint_eq_of_isOpenImmersion j,pointTranscendenceDegree_open j]
  rw [chartMap_toBase]
  change pointTranscendenceDegree (Spec.map (CommRingCat.ofHom (algebraMap K K[X])))
    (genericPoint (Spec (.of K[X]))) = 1
  rw [pointTranscendenceDegree_affine,genericPoint_eq_bot_of_affine]
  exact (trdeg_primeResidueField K (⊥ : PrimeSpectrum K[X])).trans
    ((AlgEquiv.quotientBot K K[X]).trdeg_eq.trans Polynomial.trdeg_of_isDomain)

abbrev overlapDen : Binary K := variableAt K false * variableAt K true
abbrev Overlap := Away (grading K) (overlapDen K)

theorem overlapDen_eq (b : Bool) : overlapDen K = variableAt K b * variableAt K (!b) := by
  cases b <;> simp [overlapDen,mul_comm]

abbrev toOverlap (b : Bool) : Chart K b →+* Overlap K :=
  awayMap (grading K) (MvPolynomial.isHomogeneous_X K (!b)) (overlapDen_eq K b)

private instance overlapDomain : IsDomain (Overlap K) := by
  have h : overlapDen K ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
  have : IsDomain (Localization.Away (overlapDen K)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr h))
  exact (HomogeneousLocalization.val_injective (𝒜 := grading K) (Submonoid.powers (overlapDen K))).isDomain
    (algebraMap (Overlap K) (Localization.Away (overlapDen K)))

/-- On the intersection of the two affine charts the two coordinate
functions multiply to one. -/
theorem reciprocal_on_overlap :
    toOverlap K false (coord K false) * toOverlap K true (coord K true) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [toOverlap,coord,Bool.not_false,Bool.not_true,val_mul,val_one,awayMap_mk,Away.val_mk,
    Localization.mk_mul,pow_one]
  rw [← Localization.mk_one,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,mul_one,overlapDen]
  ring

abbrev polyToOverlap (b : Bool) : K[X] →+* Overlap K :=
  (toOverlap K b).comp (chartEquiv K b).symm.toRingHom

abbrev overlapToAffine (b : Bool) : Spec (.of (Overlap K)) ⟶ affineScheme K :=
  Spec.map (CommRingCat.ofHom (polyToOverlap K b))

abbrev overlapToLine : Spec (.of (Overlap K)) ⟶ lineScheme K :=
  Proj.awayι (grading K) _ (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X K false)
    (MvPolynomial.isHomogeneous_X K true)) (by decide : 0 < 1+1)

theorem overlap_commutes (b : Bool) :
    overlapToAffine K b ≫ chartMap K b = overlapToLine K := by
  rw [chartMap_eq_away]
  change Spec.map (CommRingCat.ofHom (polyToOverlap K b)) ≫
    Spec.map (CommRingCat.ofHom (chartEquiv K b).toRingHom) ≫ _ = _
  rw [← Spec.map_comp_assoc,← CommRingCat.ofHom_comp]
  have he : (polyToOverlap K b).comp (chartEquiv K b).toRingHom = toOverlap K b := by
    ext1 p
    simp [polyToOverlap]
  rw [he]
  exact Proj.SpecMap_awayMap_awayι (grading K) (MvPolynomial.isHomogeneous_X K b) zero_lt_one
    (MvPolynomial.isHomogeneous_X K (!b)) (overlapDen_eq K b)

instance (b : Bool) : IsOpenImmersion (overlapToAffine K b) := by
  have : IsOpenImmersion (overlapToAffine K b ≫ chartMap K b) := by
    rw [overlap_commutes]
    dsimp only [overlapToLine]
    exact IsOpenImmersion.comp _ _
  exact IsOpenImmersion.of_comp _ (chartMap K b)

private theorem affine_variable_overlap (b : Bool) : polyToOverlap K b Polynomial.X =
    toOverlap K b (coord K b) := by
  apply congrArg (toOverlap K b)
  exact (chartEquiv K b).symm_apply_eq.mpr (chartEquiv_coord K b).symm

abbrev affineInc (R : CommRingCat.{u}) [IsDomain R] : R →+* (Spec R).functionField := algebraMap _ _

/-- Viewed in the generic stalk, this is the coordinate on a specified chart. -/
abbrev affineParameter : (affineScheme K).functionField :=
  affineInc (CommRingCat.of K[X]) Polynomial.X

def parameter (b : Bool) : (lineScheme K).functionField :=
  (openFunctionFieldIso (chartMap K b)).inv (affineParameter K)

theorem restrict_parameter (b : Bool) : (openFunctionFieldIso (chartMap K b)).hom (parameter K b) =
    affineParameter K := by
  simp [parameter]

private theorem parameter_on_overlap (b : Bool) :
    functionFieldMapOfGeneric (overlapToLine K) (genericPoint_eq_of_isOpenImmersion _)
      (parameter K b) = affineInc (CommRingCat.of (Overlap K)) (toOverlap K b (coord K b)) := by
  let f := overlapToAffine K b
  have : IsDominant f := ⟨f.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have he : functionFieldMapOfGeneric (overlapToLine K) (genericPoint_eq_of_isOpenImmersion _) =
      (openFunctionFieldIso (chartMap K b)).hom ≫ functionFieldMapOfGeneric f (map_generic_of_dominant f) := by
    refine (field_map_congr (overlap_commutes K b).symm _ (by rw [overlap_commutes]; exact genericPoint_eq_of_isOpenImmersion _)).trans ?_
    exact fraction_pull_comp f (chartMap K b) (map_generic_of_dominant f) (genericPoint_eq_of_isOpenImmersion _)
  rw [he,CommRingCat.comp_apply,restrict_parameter]
  exact (affine_pull_constants (CommRingCat.ofHom (polyToOverlap K b)) Polynomial.X).trans
    (congrArg (affineInc (CommRingCat.of (Overlap K))) (affine_variable_overlap K b))

theorem parameter_mul_opposite : parameter K false * parameter K true = 1 := by
  let F := functionFieldMapOfGeneric (overlapToLine K) (genericPoint_eq_of_isOpenImmersion _)
  apply F.hom.injective
  rw [map_mul,map_one]
  change functionFieldMapOfGeneric _ _ _ * functionFieldMapOfGeneric _ _ _ = 1
  rw [parameter_on_overlap,parameter_on_overlap,← map_mul,reciprocal_on_overlap,map_one]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine

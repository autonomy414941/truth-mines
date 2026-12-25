/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProperChowDegree
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Local rings of the generic fiber
The scheme-theoretic fiber above the generic point of an integral base is a
flat preimmersion into the total space. Thus all local rings, not merely their
residue fields, are unchanged. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

/-- A stalk spectrum is flat over its scheme by its affine localization
description. No finiteness or regularity is required. -/
theorem flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
  dsimp only [IsAffineOpen.fromSpecStalk]
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [Flat.SpecMap_iff]
    let : Algebra Γ(X,U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x,hx⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  infer_instance

/-- The residue map at the generic point of an integral scheme is an
isomorphism, since the generic stalk is already a field. -/
theorem generic_residue_isIso (Y : Scheme.{u}) [IsIntegral Y] :
    IsIso (Y.residue (genericPoint Y)) := by
  let r : Y.functionField ⟶ Y.residueField (genericPoint Y) := Y.residue _
  exact (ConcreteCategory.isIso_iff_bijective r).2
    ⟨r.hom.injective, IsLocalRing.residue_surjective⟩

theorem flat_generic_fiberι (f : X ⟶ Y) [IsIntegral Y] :
    Flat (f.fiberι (genericPoint Y)) := by
  let y := genericPoint Y
  have : IsIso (Y.residue y) := generic_residue_isIso _
  have := flat_fromSpecStalk Y y
  have : Flat (Y.fromSpecResidueField y) := by
    dsimp only [Scheme.fromSpecResidueField]
    infer_instance
  exact inferInstanceAs (Flat (pullback.fst f (Y.fromSpecResidueField y)))

/-- Every stalk map of a flat preimmersion is an isomorphism. -/
theorem stalk_iso_flat_preimmersion (f : X ⟶ Y) [Flat f] [IsPreimmersion f] (x : X) :
    IsIso (f.stalkMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  refine ⟨?_,f.stalkMap_surjective x⟩
  algebraize [(f.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap f x) (f.toLRSHom.prop x)
  exact ‹RingHom.FaithfullyFlat _›.injective

theorem generic_fiber_stalk_iso (f : X ⟶ Y) [IsIntegral Y] (x : f.fiber (genericPoint Y)) :
    IsIso ((f.fiberι (genericPoint Y)).stalkMap x) := by
  let := flat_generic_fiberι f
  exact stalk_iso_flat_preimmersion _ _

/-- The generic fiber of a dominant morphism of integral schemes is integral. -/
theorem generic_fiber_integral (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    IsIntegral (f.fiber (genericPoint Y)) := by
  let y := genericPoint Y
  let i := f.fiberι y
  let g := (f.fiberHomeo y).symm ⟨genericPoint X,map_generic_of_dominant f⟩
  have hg : i g = genericPoint X := f.fiberι_fiberHomeo_symm _ _
  have hgen : IsGenericPoint g Set.univ := by
    refine isGenericPoint_iff_specializes.mpr fun t ↦ ⟨fun _ ↦ Set.mem_univ _,fun _ ↦ ?_⟩
    apply i.isEmbedding.isInducing.specializes_iff.mp
    rw [hg]
    exact (genericPoint_spec X).specializes (Set.mem_univ _)
  have : IrreducibleSpace (f.fiber y) := (irreducibleSpace_def _).mpr hgen.isIrreducible
  have (x : f.fiber y) : _root_.IsReduced ((f.fiber y).presheaf.stalk x) := by
    let := generic_fiber_stalk_iso f x
    let e := asIso (i.stalkMap x)
    exact isReduced_of_injective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).1
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨inferInstance,isReduced_of_isReduced_stalk _⟩

/-- Residue field degrees on a scheme-theoretic fiber agree with those on
the original morphism, including inseparable extensions. -/
theorem fiber_residueDegree (f : X ⟶ Y) (y : Y) (x : f.fiber y) :
    (f.fiberToSpecResidueField y).residueDegree x = f.residueDegree (f.fiberι y x) := by
  have h := congrArg (fun k : f.fiber y ⟶ Y ↦ k.residueDegree x) (f.fiber_fac y)
  simpa only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk,one_mul,mul_one] using h.symm

/-- The scalar map on a point of the fiber over the original base is the
composite through the actual residue field of the base point. -/
theorem fiber_pointScalar {K : Type u} [Field K] (f : X ⟶ Y) (s : Y ⟶ Spec (.of K))
    (y : Y) (x : f.fiber y) :
    pointScalar s y ≫ pointScalar (f.fiberToSpecResidueField y) x =
      pointScalar (f.fiberι y ≫ f ≫ s) x := by
  apply Spec.map_inj.mp
  simp only [Spec.map_comp,specMap_pointScalar,Category.assoc]
  rw [← Category.assoc (f.fiberToSpecResidueField y),← f.fiber_fac y,Category.assoc]

/-- Addition of the base point dimension and the intrinsic dimension in
its fiber, for the field dimension functions used on Chow groups. -/
theorem fieldDimension_fiber_add {K : Type u} [Field K] (f : X ⟶ Y) [LocallyOfFiniteType f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (y : Y) (x : f.fiber y) :
    let g := f.fiberToSpecResidueField y
    have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (pullback.snd f _))
    (CycleDimensionFunction.ofField (f ≫ s)).dim (f.fiberι y x) =
      (CycleDimensionFunction.ofField s).dim y + (CycleDimensionFunction.ofField g).dim x := by
  let i := f.fiberι y
  let g := f.fiberToSpecResidueField y
  have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (pullback.snd f _))
  let L := Y.residueField y
  let E := (f.fiber y).residueField x
  let : Algebra K L := (pointScalar s y).hom.toAlgebra
  let : Algebra L E := (pointScalar g x).hom.toAlgebra
  let : Algebra K E := (pointScalar (i ≫ f ≫ s) x).hom.toAlgebra
  have : FaithfulSMul L E := (faithfulSMul_iff_algebraMap_injective L E).mpr (pointScalar g x).hom.injective
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (fiber_pointScalar f s y x).symm)
  have : IsIso (i.residueFieldMap x) := (ConcreteCategory.isIso_iff_bijective _).mpr (residueFieldMap_bijective i x)
  have h : pointTranscendenceDegree (f ≫ s) (i x) = pointTranscendenceDegree s y + pointTranscendenceDegree g x := by
    rw [pointTranscendenceDegree_of_residue_iso i]
    exact (trdeg_add_eq K L (A := E)).symm
  change ((pointTranscendenceDegree (f ≫ s) (i x)).toNat : ℤ) = _ + _
  rw [h,Cardinal.toNat_add (pointTranscendenceDegree_lt_aleph0 s y) (pointTranscendenceDegree_lt_aleph0 g x),Nat.cast_add]
  rfl

/-- On the generic fiber the length-valued order is the actual order on
the total space; neither normality nor smoothness of the fiber is assumed. -/
theorem generic_fiber_order (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]
    [IsLocallyNoetherian X] [IsLocallyNoetherian (f.fiber (genericPoint Y))]
    [IsIntegral (f.fiber (genericPoint Y))] (z : X.functionField) (x : f.fiber (genericPoint Y)) :
    let i := f.fiberι (genericPoint Y)
    ∃ h : i (genericPoint (f.fiber (genericPoint Y))) = genericPoint X,
      (f.fiber (genericPoint Y)).ord (functionFieldMapOfGeneric i h z) x = X.ord z (i x) := by
  let y := genericPoint Y
  let i := f.fiberι y
  let g := (f.fiberHomeo y).symm ⟨genericPoint X,map_generic_of_dominant f⟩
  have h : i g = genericPoint X := f.fiberι_fiberHomeo_symm _ _
  have : IsDominant i := dominant_of_hits_generic i h
  have := generic_fiber_stalk_iso f x
  exact ⟨map_generic_of_dominant i,order_of_stalk_iso i (map_generic_of_dominant i) z x⟩

end TruthMines.Core.Geometry.EtaleMotives.ChowPush

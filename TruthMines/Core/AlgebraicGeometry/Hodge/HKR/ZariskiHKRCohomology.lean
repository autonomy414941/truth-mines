module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiHKRSheaf

/-!
# Intrinsic cohomological HKR on the small affine Zariski site

Ordinary diagonal self-Ext on affine charts of a smooth morphism to an
affine scheme, with its native restrictions, is a sheaf of modules.
The intrinsic HKR isomorphism identifies it with the duals of the exterior
Kähler sheaves. The additive comparison extends to ordinary Zariski opens
through the dense affine subsite.

The native sheaf is assembled from affine-envelope Ext. This module does
not compare it with the sheaf Ext on the scheme fiber product or give a
derived splitting.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped ModuleCat.Algebra TensorProduct ChangeOfRings TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.EtaleHKR

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
universe u v w

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
variable (M : PresheafOfModulesOfCommRing.{w} R)

/-- Extend a functional across the canonical scalar-extension comparison. -/
def dualMove {U V : Cᵒᵖ} (e : U ⟶ V) [IsIso (comparison M e)]
    (x : Module.Dual (R.obj U) (M.obj U)) : Module.Dual (R.obj V) (M.obj V) :=
  (extensionAt M (PresheafOfModulesOfCommRing.unit R) e (ModuleCat.ofHom x)).hom

set_option backward.isDefEq.respectTransparency false in
theorem dualMove_on_image {U V : Cᵒᵖ} (e : U ⟶ V) [IsIso (comparison M e)]
    (x : Module.Dual (R.obj U) (M.obj U)) (m : M.obj U) :
    dualMove M e x (M.map e m) = R.map e (x m) :=
  extensionAt_restrict M (PresheafOfModulesOfCommRing.unit R) e (ModuleCat.ofHom x) m

set_option backward.isDefEq.respectTransparency false in
/-- A linear map on a cartesian chart module is determined by the restricted
sections, with arbitrary target module. -/
theorem linear_eq_of_image {U V : Cᵒᵖ} (e : U ⟶ V) [IsIso (comparison M e)]
    (N : ModuleCat.{w} (R.obj V)) (x y : M.obj V →ₗ[R.obj V] N)
    (h : ∀ m : M.obj U, x (M.map e m) = y (M.map e m)) : x = y := by
  let X : M.obj V ⟶ N := ModuleCat.ofHom (X := M.obj V) (Y := N) x
  let Y : M.obj V ⟶ N := ModuleCat.ofHom (X := M.obj V) (Y := N) y
  have hXY : X = Y := by
    apply (cancel_epi (comparison M e)).mp
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change X (comparison M e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] m)) =
      Y (comparison M e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] m))
    rw [comparison_one]
    exact h m
  exact congrArg ModuleCat.Hom.hom hXY

set_option backward.isDefEq.respectTransparency false in
theorem dual_eq_of_image {U V : Cᵒᵖ} (e : U ⟶ V) [IsIso (comparison M e)]
    (x y : Module.Dual (R.obj V) (M.obj V))
    (h : ∀ m : M.obj U, x (M.map e m) = y (M.map e m)) : x = y := by
  exact linear_eq_of_image M e (ModuleCat.of (R.obj V) (R.obj V)) x y h

set_option backward.isDefEq.respectTransparency false in
theorem dualMove_comp {U V W : Cᵒᵖ} (e : U ⟶ V) (g : V ⟶ W)
    [IsIso (comparison M e)] [IsIso (comparison M g)] [IsIso (comparison M (e ≫ g))]
    (x : Module.Dual (R.obj U) (M.obj U)) : dualMove M (e ≫ g) x =
      dualMove M g (dualMove M e x) := by
  apply dual_eq_of_image M (e ≫ g)
  intro m
  calc
    _ = R.map (e ≫ g) (x m) := dualMove_on_image M (e ≫ g) x m
    _ = R.map g (R.map e (x m)) := by simp only [R.map_comp, CommRingCat.comp_apply]
    _ = R.map g (dualMove M e x (M.map e m)) :=
      congrArg (fun y : R.obj V => R.map g y) (dualMove_on_image M e x m).symm
    _ = dualMove M g (dualMove M e x) (M.map g (M.map e m)) :=
      (dualMove_on_image M g (dualMove M e x) (M.map e m)).symm
    _ = _ := congrArg (fun z : M.obj W => dualMove M g (dualMove M e x) z)
      (M.map_comp_apply e g m).symm

set_option backward.isDefEq.respectTransparency false in
theorem dualMove_id (U : Cᵒᵖ) [IsIso (comparison M (𝟙 U))]
    (x : Module.Dual (R.obj U) (M.obj U)) :
    dualMove M (𝟙 U) x = x := by
  apply dual_eq_of_image M (𝟙 U)
  intro m
  calc
    _ = R.map (𝟙 U) (x m) := dualMove_on_image M (𝟙 U) x m
    _ = x m := by simp only [R.map_id, CommRingCat.id_apply]
    _ = _ := congrArg (fun z : M.obj U => x z) (presheafMap_id_apply M U m).symm

abbrev dualObj (U : Cᵒᵖ) : ModuleCat.{w} (R.obj U) :=
  ModuleCat.of (R.obj U) (Module.Dual (R.obj U) (M.obj U))

set_option backward.isDefEq.respectTransparency false in
def dualRes {U V : Cᵒᵖ} (e : U ⟶ V) [IsIso (comparison M e)] :
    dualObj M U ⟶ (restrictionFunctor e).obj (dualObj M V) :=
  ModuleCat.ofHom (X := dualObj M U) (Y := (restrictionFunctor e).obj (dualObj M V)) {
    toFun := dualMove M e
    map_add' := fun x y => by
      apply dual_eq_of_image M e
      intro m
      change dualMove M e (x + y) (M.map e m) =
        dualMove M e x (M.map e m) + dualMove M e y (M.map e m)
      simp only [dualMove_on_image, LinearMap.add_apply, map_add]
    map_smul' := fun r x => by
      change dualMove M e (r • x) = R.map e r • dualMove M e x
      apply dual_eq_of_image M e
      intro m
      simp only [dualMove_on_image, LinearMap.smul_apply, smul_eq_mul, map_mul] }

set_option backward.isDefEq.respectTransparency false in
/-- The chartwise dual with restrictions defined by scalar-extension adjunction. -/
def dualPresheaf (h : ∀ ⦃U V : Cᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison M e)) :
    PresheafOfModulesOfCommRing.{w} R := by
  letI (U V : Cᵒᵖ) (e : U ⟶ V) : IsIso (comparison M e) := h e
  refine PresheafOfModulesOfCommRing.mk (dualObj M) (fun e => dualRes M e) ?_ ?_
  · intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact dualMove_id M U x
  · intro U V W e g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact dualMove_comp M e g x

open _root_.AlgebraicGeometry

variable {X S : Scheme.{w}} (f : X ⟶ S)

set_option backward.isDefEq.respectTransparency false in
theorem formsCompareIso (n : ℕ) {U V : X.AffineZariskiSiteᵒᵖ} (e : U ⟶ V) :
    IsIso (comparison (siteFormsPresheaf f n) e) := by
  let := siteGroundAlgebra f U.unop
  let := siteGroundAlgebra f V.unop
  let := siteResAlgebra e.unop
  let := siteResTower f e.unop
  let := siteResEtale e.unop
  let d := etaleFormsBaseChangeIso (baseGlobalSections S) (affineSectionRing U.unop)
    (affineSectionRing V.unop) n
  let a := (ModuleCat.extendRestrictScalarsAdj (siteRes e.unop).hom).homEquiv
    (siteForms f n U.unop) (siteForms f n V.unop)
  have h : comparison (siteFormsPresheaf f n) e = d.hom := a.symm_apply_apply d.hom
  rw [h]
  infer_instance

/-- Duals of the exterior form modules with their canonical Zariski restriction. -/
abbrev sitePolyDual (n : ℕ) : PresheafOfModulesOfCommRing (siteRings X) :=
  dualPresheaf (siteFormsPresheaf f n) (by
    intro U V e
    exact formsCompareIso f n e)

/-- Ordinary diagonal self-Ext over the relative enveloping algebra of an affine chart. -/
def extSections (U : X.AffineZariskiSite) (n : ℕ) : ModuleCat (affineSectionRing U) :=
  letI := siteGroundAlgebra f U
  ModuleCat.of _ (relativeCohomology (baseGlobalSections S) (affineSectionRing U)
    (ModuleCat.of (affineSectionRing U) (affineSectionRing U)) n)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the true Ext class along an affine Zariski restriction. -/
def extRes {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) :
    extSections f U n ⟶ (ModuleCat.restrictScalars (siteRes e).hom).obj (extSections f V n) := by
  letI := siteGroundAlgebra f U
  letI := siteGroundAlgebra f V
  letI := siteResAlgebra e
  letI := siteResTower f e
  letI := siteResEtale e
  let a := (ModuleCat.extendRestrictScalarsAdj (siteRes e).hom).homEquiv
    (extSections f U n) (extSections f V n)
  let s := extendScalarsTensorIso (B := affineSectionRing V) (extSections f U n)
  exact a (s.hom ≫ ModuleCat.ofHom
    (etaleHHBaseChange (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n))

set_option backward.isDefEq.respectTransparency false in
/-- The chart restriction is the actual derived étale pullback. -/
theorem extRes_value {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) (x : extSections f U n) :
    letI := siteGroundAlgebra f U
    letI := siteGroundAlgebra f V
    letI := siteResAlgebra e
    letI := siteResTower f e
    letI := siteResEtale e
    extRes f e n x =
      etaleCohomologyPullback (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) x := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  change etaleHHBaseChange (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n
    ((extendScalarsTensorIso (B := affineSectionRing V) (extSections f U n)).hom
      ((1 : affineSectionRing V) ⊗ₜ[affineSectionRing U,(siteRes e).hom] x)) = _
  rw [extendScalarsTensorIso_tmul, etaleHHBaseChange_tmul, one_smul]

/-- Intrinsic cohomological HKR followed by the perfect exterior pairing. -/
def extToPolyDual [IsAffine S] [Smooth f] (U : X.AffineZariskiSite) (n : ℕ) :
    extSections f U n ≅ (sitePolyDual f n).obj (op U) := by
  letI := siteGroundAlgebra f U
  letI := siteGroundSmooth f U
  exact ((intrinsicSmoothAffineHKRClass (baseGlobalSections S) (affineSectionRing U) n).symm.trans
    (exteriorDualIso (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S] n)).toModuleIso

set_option backward.isDefEq.respectTransparency false in
theorem extToPolyDual_natural [IsAffine S] [Smooth f] {U V : X.AffineZariskiSite}
    (e : V ⟶ U) (n : ℕ) :
    extRes f e n ≫ (ModuleCat.restrictScalars (siteRes e).hom).map (extToPolyDual f V n).hom =
      (extToPolyDual f U n).hom ≫ (sitePolyDual f n).map e.op := by
  let R₀ := baseGlobalSections S
  let A := affineSectionRing U
  let B := affineSectionRing V
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  let := siteGroundSmooth f U
  let := siteGroundSmooth f V
  let : IsIso (comparison (siteFormsPresheaf f n) e.op) := formsCompareIso f n e.op
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (extToPolyDual f V n).hom (extRes f e n x) =
    dualMove (siteFormsPresheaf f n) e.op ((extToPolyDual f U n).hom x)
  apply dual_eq_of_image (siteFormsPresheaf f n) e.op
  intro w
  rw [dualMove_on_image]
  let z := (intrinsicSmoothAffineHKRClass R₀ A n).symm x
  let b := etalePolyvectorsBaseChange R₀ A B n ((1 : B) ⊗ₜ[A] z)
  have hx := etaleCohomologyPullback_exterior R₀ A B n z
  have hx' : etaleCohomologyPullback R₀ A B x =
      intrinsicSmoothAffineHKRClass R₀ B n b := by
    simpa only [z, b, LinearEquiv.apply_symm_apply] using hx
  have hw : siteFormRes f e n w = etaleFormsBaseChange R₀ A B n ((1 : B) ⊗ₜ[A] w) :=
    etaleFormsBaseChangeIso_one R₀ A B n w
  change exteriorDualIso B Ω[B⁄R₀] n ((intrinsicSmoothAffineHKRClass R₀ B n).symm (extRes f e n x))
      (siteFormRes f e n w) = algebraMap A B (exteriorDualIso A Ω[A⁄R₀] n z w)
  rw [extRes_value, hx', LinearEquiv.symm_apply_apply, hw]
  change exteriorPower.pairingDual B Ω[B⁄R₀] n b
     (etaleFormsBaseChange R₀ A B n ((1 : B) ⊗ₜ[A] w)) =
      algebraMap A B (exteriorPower.pairingDual A Ω[A⁄R₀] n z w)
  exact etalePairing_one_tmul R₀ A B n z w

set_option backward.isDefEq.respectTransparency false in
theorem extToPolyDual_restrict [IsAffine S] [Smooth f] {U V : X.AffineZariskiSite}
    (e : V ⟶ U) (n : ℕ) (x : extSections f U n) :
    (extToPolyDual f V n).hom (extRes f e n x) =
      (sitePolyDual f n).map e.op ((extToPolyDual f U n).hom x) :=
  congrArg (fun k : extSections f U n ⟶
    (ModuleCat.restrictScalars (siteRes e).hom).obj ((sitePolyDual f n).obj (op V)) => k x)
    (extToPolyDual_natural f e n)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine diagonal self-Ext presheaf with its native restrictions. -/
def siteExtPresheaf [IsAffine S] [Smooth f] (n : ℕ) :
    PresheafOfModulesOfCommRing.{w} (siteRings X) := by
  refine PresheafOfModulesOfCommRing.mk (fun U => extSections f U.unop n)
    (fun e => extRes f e.unop n) ?_ ?_
  · intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change extRes f (𝟙 U).unop n w = w
    apply (ModuleCat.mono_iff_injective (extToPolyDual f U.unop n).hom).mp inferInstance
    rw [extToPolyDual_restrict]
    exact presheafMap_id_apply (sitePolyDual f n) U ((extToPolyDual f U.unop n).hom w)
  · intro U V W e g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change extRes f (e ≫ g).unop n w = extRes f g.unop n (extRes f e.unop n w)
    apply (ModuleCat.mono_iff_injective (extToPolyDual f W.unop n).hom).mp inferInstance
    rw [extToPolyDual_restrict, extToPolyDual_restrict, extToPolyDual_restrict]
    exact (sitePolyDual f n).map_comp_apply e g ((extToPolyDual f U.unop n).hom w)

/-- The natural isomorphism from diagonal self-Ext to dual exterior forms. -/
def siteExtHKRIso [IsAffine S] [Smooth f] (n : ℕ) :
    siteExtPresheaf f n ≅ sitePolyDual f n :=
  PresheafOfModulesOfCommRing.isoMk (fun U => extToPolyDual f U.unop n) (by
    intro U V e
    exact extToPolyDual_natural f e.unop n)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar-extension adjoint of native Ext restriction is an isomorphism. -/
theorem siteExtComparisonIso [IsAffine S] [Smooth f] (n : ℕ) {U V : X.AffineZariskiSiteᵒᵖ}
    (e : U ⟶ V) : IsIso (comparison (siteExtPresheaf f n) e) := by
  let R₀ := baseGlobalSections S
  let A := affineSectionRing U.unop
  let B := affineSectionRing V.unop
  let := siteGroundAlgebra f U.unop
  let := siteGroundAlgebra f V.unop
  let := siteResAlgebra e.unop
  let := siteResTower f e.unop
  let := siteResEtale e.unop
  let := siteGroundSmooth f U.unop
  let := siteGroundSmooth f V.unop
  let a := (ModuleCat.extendRestrictScalarsAdj (siteRes e.unop).hom).homEquiv
    (extSections f U.unop n) (extSections f V.unop n)
  let E := extendScalarsTensorIso (B := B) (extSections f U.unop n)
  let H := (etaleHochschildCohomologyIso R₀ A B n).toModuleIso
  have h : comparison (siteExtPresheaf f n) e = (E ≪≫ H).hom := by
    change a.symm (a (E.hom ≫ ModuleCat.ofHom (etaleHHBaseChange R₀ A B n))) = _
    rw [a.symm_apply_apply, Iso.trans_hom]
    congr 1
    apply ModuleCat.hom_ext
    exact (etaleHochschildCohomologyIso_toLinearMap R₀ A B n).symm
  rw [h]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Exterior forms have finite projective fibers on every smooth affine chart. -/
theorem siteFormsFiniteProjective [IsAffine S] [Smooth f] (U : X.AffineZariskiSite) (n : ℕ) :
    Module.Finite (affineSectionRing U) (siteForms f n U) ∧
    Module.Projective (affineSectionRing U) (siteForms f n U) := by
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  exact ⟨inferInstance, exteriorPower_projective (affineSectionRing U)
    Ω[affineSectionRing U⁄baseGlobalSections S] n⟩

set_option backward.isDefEq.respectTransparency false in
/-- Native self-Ext fibers are finite projective by intrinsic HKR. -/
theorem siteExtFiniteProjective [IsAffine S] [Smooth f] (U : X.AffineZariskiSite) (n : ℕ) :
    Module.Finite (affineSectionRing U) (extSections f U n) ∧
    Module.Projective (affineSectionRing U) (extSections f U n) := by
  let := (siteFormsFiniteProjective f U n).1
  let := (siteFormsFiniteProjective f U n).2
  let : Module.Finite (affineSectionRing U) ((sitePolyDual f n).obj (op U)) := by
    change Module.Finite (affineSectionRing U) (Module.Dual (affineSectionRing U) (siteForms f n U))
    infer_instance
  let : Module.Projective (affineSectionRing U) ((sitePolyDual f n).obj (op U)) := by
    change Module.Projective (affineSectionRing U) (Module.Dual (affineSectionRing U) (siteForms f n U))
    infer_instance
  exact ⟨Module.Finite.equiv (R := affineSectionRing U) (extToPolyDual f U n).toLinearEquiv.symm,
    Module.Projective.of_equiv' (R := affineSectionRing U) (extToPolyDual f U n).toLinearEquiv.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Native diagonal self-Ext satisfies descent on the small affine Zariski site. -/
theorem siteExtIsSheaf [IsAffine S] [Smooth f] (n : ℕ) :
    Presheaf.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (siteExtPresheaf f n).presheaf := by
  apply module_isSheaf_of_projective _ (siteCommRingSheaf X).property (siteExtPresheaf f n)
  · intro U V e
    exact siteExtComparisonIso f n e
  · intro U
    exact (siteExtFiniteProjective f U.unop n).1
  · intro U
    exact (siteExtFiniteProjective f U.unop n).2

/-- The Zariski module sheaf of ordinary diagonal self-Ext. -/
def siteExtSheaf [IsAffine S] [Smooth f] (n : ℕ) : SheafOfModules (siteRingSheaf X) :=
  ⟨siteExtPresheaf f n, siteExtIsSheaf f n⟩

/-- The module sheaf of dual exterior forms on the small affine Zariski site. -/
def sitePolyDualSheaf [IsAffine S] [Smooth f] (n : ℕ) : SheafOfModules (siteRingSheaf X) :=
  ⟨sitePolyDual f n,
    (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso (siteExtHKRIso f n))).mp
      (siteExtIsSheaf f n)⟩

/-- Intrinsic cohomological HKR as an isomorphism of module sheaves. -/
def siteExtHKRSheafIso [IsAffine S] [Smooth f] (n : ℕ) :
    siteExtSheaf f n ≅ sitePolyDualSheaf f n :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (siteExtHKRIso f n)

/-- Cohomological HKR on ordinary Zariski opens via the dense affine subsite. -/
def schemeExtHKRAdditiveSheafIso [IsAffine S] [Smooth f] (n : ℕ) :
    let extensionFunctor := (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat)).functor
    let F := SheafOfModules.toSheaf (siteRingSheaf X)
    extensionFunctor.obj (F.obj (siteExtSheaf f n)) ≅ extensionFunctor.obj (F.obj (sitePolyDualSheaf f n)) :=
  (SheafOfModules.toSheaf (siteRingSheaf X) ⋙
    (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat)).functor).mapIso
      (siteExtHKRSheafIso f n)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

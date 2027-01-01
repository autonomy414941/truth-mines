/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBaseChangeCover
/-! # Morphisms to the total space induced by linear forms
For a scheme over the base and a linear form of the actual pulled sheaf,
construct its morphism into the honest relative spectrum. On each pair of
compatible affine opens it is induced by the symmetric-algebra extension
of the linear form on sections. -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule chartGraded chart_scalar chart_generator res)
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
open Projectivization Projectivization.ChangeBase
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (d : ℕ)
abbrev directStructure := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)

variable {f E d} (α : E ⟶ directStructure f)
abbrev overSection (U : X.Opens) (v : Γ(E,U)) : Γ(Y,f ⁻¹ᵁ U) := α.val.app (op U) v
abbrev localScalar (A : Pair f E d) := f.appLE A.target.val.val A.source.val A.property
abbrev localRes (A : Pair f E d) := Y.presheaf.map (homOfLE A.property).op
def pairForm (A : Pair f E d) :
    letI := (localScalar A).hom.toAlgebra
    sectionModule E d A.target →ₗ[sectionRing E d A.target] Γ(Y,A.source.val) := by
  letI := (localScalar A).hom.toAlgebra
  let p (x : sectionModule E d A.target) := localRes A (overSection α A.target.val.val x)
  refine { toFun := p, map_add' := fun x y ↦ ?_, map_smul' := fun a x ↦ ?_ }
  · change localRes A ((α.val.app (op A.target.val.val)) (x+y)) = _
    rw [map_add,map_add]
  · have e := (α.val.app (op A.target.val.val)).hom.map_smul a x
    change overSection α A.target.val.val (a • x) = (f.app A.target.val.val) a * (overSection α A.target.val.val x) at e
    change localRes A (overSection α A.target.val.val (a • x)) = (localScalar A) a * _
    rw [e,map_mul]
    rfl

def pairLiftRing (A : Pair f E d) :
    SymmetricAlgebra (sectionRing E d A.target) (sectionModule E d A.target) →+* Γ(Y,A.source.val) :=
  letI := (localScalar A).hom.toAlgebra
  (SymmetricAlgebra.lift (pairForm α A)).toRingHom

theorem pairLift_ι (A : Pair f E d) (v : sectionModule E d A.target) :
    pairLiftRing α A (ι (sectionRing E d A.target) _ v) = localRes A (α.app A.target.val.val v) := by
  let := (localScalar A).hom.toAlgebra
  exact SymmetricAlgebra.lift_ι_apply (pairForm α A) v

theorem pairLift_scalar (A : Pair f E d) (a : sectionRing E d A.target) :
    pairLiftRing α A (algebraMap (sectionRing E d A.target) _ a) = localScalar A a := by
  let := (localScalar A).hom.toAlgebra
  exact (SymmetricAlgebra.lift (pairForm α A)).commutes a

theorem pair_scalar_refine {A B : Pair f E d} (h : A ≤ B) :
    localScalar B ≫ affineRestriction (show A.source ≤ B.source from h.1) =
       affineRestriction (show A.target.val ≤ B.target.val from h.2) ≫ localScalar A := by
  unfold localScalar affineRestriction
  rw [Scheme.Hom.appLE_map,Scheme.Hom.map_appLE]

theorem pair_section_refine {A B : Pair f E d} (h : A ≤ B) (v : sectionModule E d B.target) :
    (affineRestriction (show A.source ≤ B.source from h.1)) (localRes B (α.app B.target.val.val v)) =
       localRes A (α.app A.target.val.val (res E d (show A.target ≤ B.target from h.2) v)) := by
  let b : A.target.val.val ≤ B.target.val.val := h.2
  let a : A.source.val ≤ B.source.val := h.1
  have e := PresheafOfModules.naturality_apply α.val (homOfLE b).op v
  change α.app A.target.val.val (res E d (show A.target ≤ B.target from h.2) v) =
    Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map f.base).monotone b)).op (α.app B.target.val.val v) at e
  rw [e]
  change (Y.presheaf.map (homOfLE a).op) ((Y.presheaf.map (homOfLE B.property).op) _) =
    (Y.presheaf.map (homOfLE A.property).op) ((Y.presheaf.map _ ) _)
  simp only [←CommRingCat.comp_apply,←Functor.map_comp]
  rfl

theorem pairLift_refine {A B : Pair f E d} (h : A ≤ B)
    (z : SymmetricAlgebra (sectionRing E d B.target) (sectionModule E d B.target)) :
    (affineRestriction (show A.source ≤ B.source from h.1)) (pairLiftRing α B z) =
      pairLiftRing α A ((chartGraded E d (show A.target ≤ B.target from h.2)) z) := by
  induction z using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [pairLift_scalar,chart_scalar,pairLift_scalar]
    exact congrArg (fun q ↦ q r) (pair_scalar_refine h)
  | ι v =>
    rw [pairLift_ι,chart_generator,pairLift_ι]
    exact pair_section_refine α h v
  | mul _ _ ha hb => simp [map_mul,ha,hb]
  | add _ _ ha hb => simp [map_add,ha,hb]
variable (he : HasLocalFrames E d)
def affineLift (A : Pair f E d) : A.source.val.toScheme ⟶ affineModel (sectionRing E d A.target) (sectionModule E d A.target) :=
  A.source.property.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (pairLiftRing α A))

theorem affineLift_refine {A B : Pair f E d} (h : A ≤ B) :
    Y.homOfLE (show A.source.val ≤ B.source.val from h.1) ≫ affineLift α B =
      affineLift α A ≫ (VectorTotalSpace.chartFunctor E d he).map (homOfLE (show A.target ≤ B.target from h.2)) := by
  have ee : Y.homOfLE (show A.source.val ≤ B.source.val from h.1) ≫ B.source.property.isoSpec.hom =
      A.source.property.isoSpec.hom ≫ Spec.map (affineRestriction (show A.source ≤ B.source from h.1)) := by
    exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map A.source.val B.source.val h.1).symm
  rw [affineLift,← Category.assoc,ee,Category.assoc,affineLift,Category.assoc]
  apply congrArg (A.source.property.isoSpec.hom ≫ ·)
  change _ ≫ _ = _ ≫ Spec.map (CommRingCat.ofHom (chartGraded E d _).toRingHom)
  rw [←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (pairLift_refine α h))

def localLift (A : Pair f E d) : A.source.val.toScheme ⟶ total E d he :=
  affineLift α A ≫ (VectorTotalSpace.gluing E d he).cover.f A.target

theorem localLift_restrict {A B : Pair f E d} (h : A ≤ B) :
    (pairCover f E d he).trans (homOfLE h) ≫ localLift α he B = localLift α he A := by
  rw [pairCover_trans,localLift,←Category.assoc,affineLift_refine α he h,Category.assoc]
  exact congrArg (affineLift α A ≫ ·) ((VectorTotalSpace.gluing E d he).cover.trans_map
    (show A.target ⟶ B.target from homOfLE h.2))

/-- The morphism of schemes induced by a linear form with values on Y. -/
def lift : Y ⟶ total E d he :=
  (pairCover f E d he).glueMorphismsOfLocallyDirected (localLift α he)
    (fun a ↦ localLift_restrict α he (leOfHom a))

@[reassoc] theorem lift_on_pair (A : Pair f E d) :
    A.source.val.ι ≫ lift α he = localLift α he A :=
  (pairCover f E d he).map_glueMorphismsOfLocallyDirected (localLift α he)
    (fun a ↦ localLift_restrict α he (leOfHom a)) A

theorem lift_over : lift α he ≫ projection E d he = f := by
  apply (pairCover f E d he).hom_ext
  intro A
  change A.source.val.ι ≫ lift α he ≫ projection E d he = A.source.val.ι ≫ f
  rw [lift_on_pair_assoc,localLift,Category.assoc,←(affineChart_isPullback E d he A.target).w]
  unfold affineLift chartProjection
  have hr : Spec.map (CommRingCat.ofHom (pairLiftRing α A)) ≫
      affineProjection (R := sectionRing E d A.target) (M := sectionModule E d A.target) = Spec.map (localScalar A) := by
    unfold affineProjection
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (pairLift_scalar α A)))
  simp only [Category.assoc,IsAffineOpen.isoSpec_inv_ι, reassoc_of% hr]
  rw [IsAffineOpen.SpecMap_appLE_fromSpec f A.target.val.property A.source.property A.property,
    IsAffineOpen.isoSpec_hom_fromSpec_assoc]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
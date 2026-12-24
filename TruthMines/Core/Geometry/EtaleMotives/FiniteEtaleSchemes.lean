module

public import TruthMines.Core.Geometry.EtaleMotives.FiniteEtaleEquivalence
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite étale schemes over a field

This identifies the finite étale algebra equivalence with the geometric one.
A finite morphism to an affine point is affine, so Mathlib's relative
spectrum equivalence restricts to the category of finite étale schemes. The
points of its fibres are the actual morphisms from the separable closure
over the base point, not an abstract finite set of equal cardinality.

Reference: Stacks Project, Lemma 58.6.3 (0BNE).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped FintypeCatDiscrete

namespace TruthMines.Core.Geometry.EtaleMotives

universe u

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

/-- The property of being a finite étale scheme over the field point. -/
def finiteEtaleSchemeProperty : ObjectProperty (Over (Spec (.of K))) :=
  fun X ↦ IsFinite X.hom ∧ Etale X.hom

/-- Finite étale schemes over a field, as a full subcategory of the actual
scheme over-category. -/
abbrev FiniteEtaleScheme := (finiteEtaleSchemeProperty K).FullSubcategory

/-- The image of an algebra under relative spectrum is finite étale exactly
when the algebra is finite étale. -/
theorem algSpec_finiteEtale_iff (A : (CommAlgCat.{u} K)ᵒᵖ) :
    finiteEtaleSchemeProperty K ((algSpec (.of K)).obj A) ↔
      CommAlgCat.finiteEtale K A.unop := by
  change (IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K A.unop))) ∧
    Etale (Spec.map (CommRingCat.ofHom (algebraMap K A.unop)))) ↔
    Module.Finite K A.unop ∧ Algebra.Etale K A.unop
  rw [IsFinite.SpecMap_iff, HasRingHomProperty.Spec_iff (P := @Etale)]
  change ((algebraMap K A.unop).Finite ∧ (algebraMap K A.unop).Etale) ↔ _
  rw [RingHom.finite_algebraMap, RingHom.etale_algebraMap]

/-- Relative spectrum restricts to a functor on finite étale objects. -/
def finiteEtaleSpec :
    (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ ⥤ FiniteEtaleScheme K :=
  ObjectProperty.lift (finiteEtaleSchemeProperty K)
    ((CommAlgCat.finiteEtale K).ι.op ⋙ algSpec (.of K)) (fun A ↦
      (algSpec_finiteEtale_iff K (.op A.unop.obj)).mpr A.unop.property)

private def specFullyFaithful :
    ((CommAlgCat.finiteEtale K).ι.op ⋙ algSpec (.of K)).FullyFaithful :=
  ((CommAlgCat.finiteEtale K).fullyFaithfulι.op).comp (algSpec.fullyFaithful (R := .of K))

instance : (finiteEtaleSpec K).Full where
  map_surjective := by
    intro X Y f
    obtain ⟨g, hg⟩ := (specFullyFaithful K).map_surjective f.hom
    exact ⟨g, ObjectProperty.hom_ext _ hg⟩

instance : (finiteEtaleSpec K).Faithful where
  map_injective := by
    intro X Y f g h
    apply (specFullyFaithful K).map_injective
    exact congrArg (fun h ↦ h.hom) h

instance : (finiteEtaleSpec K).EssSurj where
  mem_essImage X := by
    have hf : IsFinite X.obj.hom := X.property.1
    have he : Etale X.obj.hom := X.property.2
    have hA : IsAffine X.obj.left := isAffine_of_isAffineHom X.obj.hom
    obtain ⟨A, ⟨e⟩⟩ := (essImage_algSpec (G := X.obj)).mpr hA
    have hi : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    have h : finiteEtaleSchemeProperty K ((algSpec (.of K)).obj A) := by
      change IsFinite ((algSpec (.of K)).obj A).hom ∧ Etale ((algSpec (.of K)).obj A).hom
      rw [← e.hom.w]
      exact ⟨inferInstance, inferInstance⟩
    let B : CommAlgCat.FiniteEtale K := ⟨A.unop, (algSpec_finiteEtale_iff K A).mp h⟩
    exact ⟨.op B, ⟨ObjectProperty.isoMk _ e⟩⟩

instance : (finiteEtaleSpec K).IsEquivalence where

/-- Relative spectrum gives the finite étale affine-scheme anti-equivalence. -/
def finiteEtaleSpecEquiv : (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ ≌ FiniteEtaleScheme K :=
  (finiteEtaleSpec K).asEquivalence

/-- The genuine base geometric point, as a scheme over the field spectrum. -/
abbrev geometricPoint : Over (Spec (.of K)) :=
  (algSpec (.of K)).obj (.op (CommAlgCat.of K Ω))

/-- A Galois automorphism induces a base-preserving automorphism of the
geometric point by taking its spectrum. -/
def geometricPointMap (g : Ω ≃ₐ[K] Ω) :
    geometricPoint K Ω ⟶ geometricPoint K Ω :=
  (algSpec (.of K)).map (CommAlgCat.ofHom g.toAlgHom).op

/-- Algebra homomorphisms are precisely the actual geometric points of the
relative spectrum. -/
def algebraSchemePointsEquiv (A : CommAlgCat.FiniteEtale.{u} K) :
    (A →ₐ[K] Ω) ≃ (geometricPoint K Ω ⟶ (finiteEtaleSpec K |>.obj (.op A)).obj) :=
  let P : (CommAlgCat.{u} K)ᵒᵖ := .op (CommAlgCat.of K Ω)
  let Q : (CommAlgCat.{u} K)ᵒᵖ := .op A.obj
  let e : (A →ₐ[K] Ω) ≃ (P ⟶ Q) :=
    { toFun := fun f ↦ (CommAlgCat.ofHom f).op
      invFun := fun f ↦ f.unop.hom
      left_inv := fun _ ↦ rfl
      right_inv := by intro f; apply Quiver.Hom.unop_inj; rfl }
  e.trans ((algSpec.fullyFaithful (R := CommRingCat.of K)).homEquiv (X := P) (Y := Q))

@[simp] theorem algebraSchemePointsEquiv_apply (A : CommAlgCat.FiniteEtale.{u} K)
    (f : A →ₐ[K] Ω) :
    algebraSchemePointsEquiv K Ω A f = (algSpec (.of K)).map (CommAlgCat.ofHom f).op :=
  rfl

attribute [local instance] algHomPostcompositionAction

/-- The action on scheme-valued geometric points is exactly precomposition
with the spectrum of the Galois automorphism. -/
theorem algebraSchemePointsEquiv_smul (A : CommAlgCat.FiniteEtale.{u} K)
    (g : Ω ≃ₐ[K] Ω) (f : A →ₐ[K] Ω) :
    algebraSchemePointsEquiv K Ω A (g • f) =
      geometricPointMap K Ω g ≫ algebraSchemePointsEquiv K Ω A f := by
  exact ((algSpec (CommRingCat.of K)).map_comp
    (CommAlgCat.ofHom g.toAlgHom).op (CommAlgCat.ofHom f).op)

/-- The algebra-to-scheme identification is natural in every finite étale
morphism. -/
theorem algebraSchemePointsEquiv_map {A B : (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ}
    (f : A ⟶ B) (b : A.unop →ₐ[K] Ω) :
    algebraSchemePointsEquiv K Ω B.unop (b.comp f.unop.hom.hom) =
      algebraSchemePointsEquiv K Ω A.unop b ≫ ((finiteEtaleSpec K).map f).hom :=
  (algSpec (CommRingCat.of K)).map_comp (CommAlgCat.ofHom b).op f.unop.hom.op

/-- Precomposition acts on the actual morphisms from the geometric point. -/
@[instance_reducible]
def schemePointAction (X : FiniteEtaleScheme K) :
    MulAction (Ω ≃ₐ[K] Ω) (geometricPoint K Ω ⟶ X.obj) where
  smul g f := geometricPointMap K Ω g ≫ f
  one_smul f := by
    change (algSpec (.of K)).map (𝟙 _) ≫ f = f
    simp
  mul_smul g h f := by
    change geometricPointMap K Ω (g * h) ≫ f =
      geometricPointMap K Ω g ≫ geometricPointMap K Ω h ≫ f
    rw [← Category.assoc]
    congr 1
    unfold geometricPointMap
    rw [← Functor.map_comp]
    rfl

variable [IsSepClosure K Ω]

/-- The field case of the finite étale fundamental-group equivalence,
on the genuine native scheme category. -/
def finiteEtaleSchemeGaloisEquivalence :
    FiniteEtaleScheme K ≌ FiniteGaloisAction K Ω :=
  (finiteEtaleSpecEquiv K).symm.trans (finiteEtaleGaloisEquivalence K Ω)

/-- The underlying Galois fibre on a finite étale scheme is canonically
identified with the morphisms from its geometric base point. -/
def schemePointsEquiv (X : FiniteEtaleScheme K) :
    ((finiteEtaleSchemeGaloisEquivalence K Ω).functor.obj X).obj.V ≃
      (geometricPoint K Ω ⟶ X.obj) :=
  let e : (finiteEtaleSpec K).obj ((finiteEtaleSpecEquiv K).inverse.obj X) ≅ X :=
    (finiteEtaleSpecEquiv K).counitIso.app X
  (algebraSchemePointsEquiv K Ω ((finiteEtaleSpecEquiv K).inverse.obj X).unop).trans
    (((finiteEtaleSchemeProperty K).ι.mapIso e).homToEquiv)

/-- The geometric points of any finite étale scheme over the field point
form a finite set. -/
instance finiteSchemePoints (X : FiniteEtaleScheme K) :
    Finite (geometricPoint K Ω ⟶ X.obj) :=
  Finite.of_equiv _ (schemePointsEquiv K Ω X)


/-- The fibre comparison is natural in the actual scheme morphisms. -/
theorem schemePointsEquiv_natural {X Y : FiniteEtaleScheme K} (f : X ⟶ Y)
    (b : ((finiteEtaleSchemeGaloisEquivalence K Ω).functor.obj X).obj.V) :
    schemePointsEquiv K Ω Y (((finiteEtaleSchemeGaloisEquivalence K Ω).functor.map f).hom.hom b) =
      schemePointsEquiv K Ω X b ≫ f.hom := by
  let E := finiteEtaleSpecEquiv K
  let A := E.inverse.obj X
  let B := E.inverse.obj Y
  let h : A ⟶ B := E.inverse.map f
  let eX : (finiteEtaleSpec K).obj A ≅ X := E.counitIso.app X
  let eY : (finiteEtaleSpec K).obj B ≅ Y := E.counitIso.app Y
  have hh := algebraSchemePointsEquiv_map K Ω h b
  have hn : ((finiteEtaleSpec K).map h).hom ≫ eY.hom.hom =
      eX.hom.hom ≫ f.hom :=
    congrArg (fun a ↦ a.hom) (E.counitIso.hom.naturality f)
  change algebraSchemePointsEquiv K Ω B.unop (b.comp h.unop.hom.hom) ≫ eY.hom.hom =
    (algebraSchemePointsEquiv K Ω A.unop b ≫ eX.hom.hom) ≫ f.hom
  rw [hh, Category.assoc, hn, ← Category.assoc]

attribute [local instance] schemePointAction

/-- The fibre comparison intertwines the continuous Galois action with the
action on actual geometric morphisms, given by precomposition. -/
theorem schemePointsEquiv_smul (X : FiniteEtaleScheme K) (g : Ω ≃ₐ[K] Ω)
    (b : ((finiteEtaleSchemeGaloisEquivalence K Ω).functor.obj X).obj.V) :
    schemePointsEquiv K Ω X (g • b) = g • schemePointsEquiv K Ω X b := by
  let E := finiteEtaleSpecEquiv K
  let A := E.inverse.obj X
  let eX : (finiteEtaleSpec K).obj A ≅ X := E.counitIso.app X
  let b' : A.unop →ₐ[K] Ω := b
  change algebraSchemePointsEquiv K Ω A.unop (g • b') ≫ eX.hom.hom =
    geometricPointMap K Ω g ≫ algebraSchemePointsEquiv K Ω A.unop b' ≫ eX.hom.hom
  calc
    _ = (geometricPointMap K Ω g ≫ algebraSchemePointsEquiv K Ω A.unop b') ≫ eX.hom.hom :=
      congrArg (fun p ↦ p ≫ eX.hom.hom) (algebraSchemePointsEquiv_smul K Ω A.unop g b')
    _ = _ := Category.assoc _ _ _

end TruthMines.Core.Geometry.EtaleMotives

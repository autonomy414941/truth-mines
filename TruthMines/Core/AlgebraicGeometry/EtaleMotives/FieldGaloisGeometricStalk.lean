module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisModuleEquivalence
import Mathlib.CategoryTheory.Limits.Final

/-!
# Identification with the native separable-closure stalk

The finite Galois fibre's geometric neighbourhoods form a cofiltered
initial system in the category of neighbourhoods of the actual point
on the small étale site. Thus the stalk in the abelian Galois
equivalence is canonically the original abelian sheaf's native stalk,
with the germwise precomposition action.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open scoped FintypeCatDiscrete

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "C" => FiniteGaloisAction K Ω
local notation "X₀" => Spec (CommRingCat.of K)
local notation "Φ" => finiteGaloisPoint K Ω
local notation "Ψ" => fieldEtalePoint K Ω
local notation "E" => affineEtaleGaloisEquiv K Ω

/-- The finite Galois neighbourhoods, realized as native étale schemes. -/
def finiteGaloisEtaleEmbedding : C ⥤ (X₀).Etale :=
  (E).inverse ⋙ Scheme.AffineEtale.Spec X₀

instance : (finiteGaloisEtaleEmbedding K Ω).Full := by
  unfold finiteGaloisEtaleEmbedding
  infer_instance

instance : (finiteGaloisEtaleEmbedding K Ω).Faithful := by
  unfold finiteGaloisEtaleEmbedding
  infer_instance

/-- A point of a finite Galois set is exactly a geometric lift to the
corresponding genuine étale neighbourhood. -/
def finiteGaloisEtaleFiberEquiv (X : C) :
    X.obj.V ≃ (Ψ).fiber.obj ((finiteGaloisEtaleEmbedding K Ω).obj X) :=
  ((forget (FiniteGaloisAction K Ω)).mapIso ((E).counitIso.app X).symm).toEquiv.trans
    (affineGaloisPointEquiv K Ω ((E).inverse.obj X))

/-- The comparison of geometric points is natural. -/
theorem finiteGaloisEtaleFiberEquiv_natural {X Y : C} (f : X ⟶ Y) (x : X.obj.V) :
    finiteGaloisEtaleFiberEquiv K Ω Y (f.hom.hom x) =
      (Ψ).fiber.map ((finiteGaloisEtaleEmbedding K Ω).map f)
        (finiteGaloisEtaleFiberEquiv K Ω X x) := by
  change affineGaloisPointEquiv K Ω ((E).inverse.obj Y)
      (((E).counitIso.inv.app Y).hom.hom (f.hom.hom x)) =
    (Ψ).fiber.map ((Scheme.AffineEtale.Spec X₀).map ((E).inverse.map f))
      (affineGaloisPointEquiv K Ω ((E).inverse.obj X) (((E).counitIso.inv.app X).hom.hom x))
  rw [← affineGaloisPointEquiv_natural]
  congr 1
  exact congrArg (fun p ↦ p.hom.hom x) ((E).counitIso.inv.naturality f)

/-- On geometric lifts the original action is precomposition by the
spectrum of the Galois automorphism. -/
theorem finiteGaloisEtaleFiberEquiv_smul (X : C) (g : G) (x : X.obj.V) :
    finiteGaloisEtaleFiberEquiv K Ω X (g • x) =
      geometricPointMap K Ω g ≫ finiteGaloisEtaleFiberEquiv K Ω X x := by
  change affineGaloisPointEquiv K Ω ((E).inverse.obj X)
      (((E).counitIso.inv.app X).hom.hom (g • x)) =
    geometricPointMap K Ω g ≫ affineGaloisPointEquiv K Ω ((E).inverse.obj X)
      (((E).counitIso.inv.app X).hom.hom x)
  rw [finiteGaloisAction_map_smul, affineGaloisPointEquiv_smul]

/-- The induced functor on the categories of pointed neighbourhoods. -/
def finiteGaloisEtaleNeighbourhoods : (Φ).fiber.Elements ⥤ (Ψ).fiber.Elements where
  obj X := Functor.elementsMk _ ((finiteGaloisEtaleEmbedding K Ω).obj X.obj)
    (finiteGaloisEtaleFiberEquiv K Ω X.obj X.val)
  map f := Functor.Elements.homMk ((finiteGaloisEtaleEmbedding K Ω).map f.hom) (by
    rw [← finiteGaloisEtaleFiberEquiv_natural]
    exact congrArg (finiteGaloisEtaleFiberEquiv K Ω _) f.map_val)

instance : (finiteGaloisEtaleNeighbourhoods K Ω).Faithful where
  map_injective := by
    intro X Y f g h
    apply Functor.Elements.Hom.ext
    apply (finiteGaloisEtaleEmbedding K Ω).map_injective
    exact congrArg Functor.Elements.Hom.hom h

instance : (finiteGaloisEtaleNeighbourhoods K Ω).Full where
  map_surjective := by
    intro X Y f
    let p := (finiteGaloisEtaleEmbedding K Ω).preimage f.hom
    have hp : (finiteGaloisEtaleEmbedding K Ω).map p = f.hom := Functor.map_preimage _ _
    have h : (Φ).fiber.map p X.val = Y.val := by
      apply (finiteGaloisEtaleFiberEquiv K Ω Y.obj).injective
      change finiteGaloisEtaleFiberEquiv K Ω Y.obj (p.hom.hom X.val) =
        finiteGaloisEtaleFiberEquiv K Ω Y.obj Y.val
      rw [finiteGaloisEtaleFiberEquiv_natural, hp]
      exact f.map_val
    exact ⟨Functor.Elements.homMk p h, Functor.Elements.Hom.ext hp⟩

/-- Every native pointed étale neighbourhood admits a pointed affine
refinement, which is finite over the field. Full faithfulness then
gives initiality for the comparison of filtered stalk colimits. -/
instance : (finiteGaloisEtaleNeighbourhoods K Ω).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
  intro e
  let F := Scheme.AffineEtale.Spec X₀
  let R := Sieve.coverByImage F e.obj
  obtain ⟨Y, f, ⟨⟨A, l, r, hr⟩⟩, y, hy⟩ :=
    (Ψ).jointly_surjective R (F.is_cover_of_isCoverDense (X₀).smallEtaleTopology e.obj) e.val
  let X := (E).functor.obj A
  let i : (finiteGaloisEtaleEmbedding K Ω).obj X ≅ F.obj A :=
    F.mapIso ((E).unitIso.app A).symm
  let x := (finiteGaloisEtaleFiberEquiv K Ω X).symm
    ((Ψ).fiber.map i.inv ((Ψ).fiber.map l y))
  refine ⟨Functor.elementsMk (Φ).fiber X x, ⟨Functor.Elements.homMk (i.hom ≫ r) ?_⟩⟩
  change (Ψ).fiber.map (i.hom ≫ r) (finiteGaloisEtaleFiberEquiv K Ω X x) = e.val
  rw [Equiv.apply_symm_apply]
  calc
    _ = (Ψ).fiber.map ((l ≫ i.inv) ≫ (i.hom ≫ r)) y := by
      simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    _ = (Ψ).fiber.map f y := by simp [hr]
    _ = e.val := hy

/-- The stalk used in the Galois module equivalence agrees with the
native small étale sheaf stalk. -/
def fieldEtaleStalkComparison (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u}) :
    finiteGaloisStalk K Ω ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F) ≅
      (Ψ).sheafFiber.obj F := by
  let c := (Ψ).presheafFiberCocone F.obj
  let t := (finiteGaloisEtaleNeighbourhoods K Ω).op
  have h := (Functor.Final.isColimitWhiskerEquiv t c).2
    ((Ψ).isColimitPresheafFiberCocone F.obj)
  exact IsColimit.coconePointUniqueUpToIso
    ((Φ).isColimitPresheafFiberCocone
      ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F).obj) h

/-- The canonical stalk comparison sends the germ of any section over
a finite neighbourhood to the actual native étale germ. -/
@[simp, reassoc]
theorem fieldEtaleStalkComparison_germ (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u})
    (X : C) (x : X.obj.V) :
    finiteGaloisGerm K Ω ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F) X x ≫
      (fieldEtaleStalkComparison K Ω F).hom =
      (Ψ).toPresheafFiber ((finiteGaloisEtaleEmbedding K Ω).obj X)
        (finiteGaloisEtaleFiberEquiv K Ω X x) F.obj := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((Φ).isColimitPresheafFiberCocone
      ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F).obj) _
    (op (Functor.elementsMk (Φ).fiber X x))

/-- Elementwise form of the canonical comparison of geometric germs. -/
@[simp]
theorem fieldEtaleStalkComparison_germ_apply
    (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u}) (X : C) (x : X.obj.V)
    (a : F.obj.obj (op ((finiteGaloisEtaleEmbedding K Ω).obj X))) :
    (fieldEtaleStalkComparison K Ω F).hom
      (finiteGaloisGerm K Ω ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F) X x a) =
      (Ψ).toPresheafFiber ((finiteGaloisEtaleEmbedding K Ω).obj X)
        (finiteGaloisEtaleFiberEquiv K Ω X x) F.obj a :=
  congrArg (fun f ↦ f a) (fieldEtaleStalkComparison_germ K Ω F X x)

/-- The two stalk constructions agree as functors, not only
objectwise. -/
def fieldEtaleStalkNatIso :
    (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor ⋙ (Φ).sheafFiber ≅
      (Ψ).sheafFiber (A := AddCommGrpCat.{u}) :=
  NatIso.ofComponents (fieldEtaleStalkComparison K Ω) (by
    intro F F' f
    ext a
    let P := (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F
    let P' := (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F'
    let q := (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.map f
    obtain ⟨X, x, z, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := P.obj) a
    change (fieldEtaleStalkComparison K Ω F').hom
      ((Φ).sheafFiber.map q (finiteGaloisGerm K Ω P X x z)) =
      (Ψ).sheafFiber.map f
        ((fieldEtaleStalkComparison K Ω F).hom (finiteGaloisGerm K Ω P X x z))
    rw [finiteGaloisGerm_map]
    have h₁ := fieldEtaleStalkComparison_germ_apply K Ω F' X x (q.hom.app (op X) z)
    have h₂ := ((Ψ).toPresheafFiber_naturality_apply f.hom
      ((finiteGaloisEtaleEmbedding K Ω).obj X)
      (finiteGaloisEtaleFiberEquiv K Ω X x) z).symm
    have h₃ := congrArg ((Ψ).sheafFiber.map f)
      (fieldEtaleStalkComparison_germ_apply K Ω F X x z).symm
    exact h₁.trans (h₂.trans h₃))

/-- Under the identification with the native point, the action on
germs of a section is precomposition of its geometric lift. -/
theorem fieldEtaleStalkComparison_smul_germ
    (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u}) (X : C) (g : G) (x : X.obj.V)
    (a : F.obj.obj (op ((finiteGaloisEtaleEmbedding K Ω).obj X))) :
    (fieldEtaleStalkComparison K Ω F).hom
      (((fieldEtaleAbelianGaloisEquivalence K Ω).functor.obj F).obj.ρ g
        (finiteGaloisGerm K Ω ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F) X x a)) =
      (Ψ).toPresheafFiber ((finiteGaloisEtaleEmbedding K Ω).obj X)
        (geometricPointMap K Ω g ≫ finiteGaloisEtaleFiberEquiv K Ω X x) F.obj a := by
  change (fieldEtaleStalkComparison K Ω F).hom
    ((finiteGaloisStalkRepresentation K Ω
      ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F)).ρ g
      (finiteGaloisGerm K Ω ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F) X x a)) = _
  let P := (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F
  have h₁ := congrArg (fieldEtaleStalkComparison K Ω F).hom
    (finiteGaloisStalkRepresentation_germ K Ω P g X x a)
  have h₂ := fieldEtaleStalkComparison_germ_apply K Ω F X (g • x) a
  have h₃ := congrArg (fun y ↦ (Ψ).toPresheafFiber
    ((finiteGaloisEtaleEmbedding K Ω).obj X) y F.obj a)
    (finiteGaloisEtaleFiberEquiv_smul K Ω X g x)
  exact h₁.trans (h₂.trans h₃)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

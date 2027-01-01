module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleFunctoriality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicCoefficientCohomology

/-!
# Coefficient comparison along a scheme morphism

Topological coefficient functions pull back along the first projection of
the universal base-change square. Adjunction gives the actual inverse-image
comparison. Its unit, composition and scalar identities are inherited from
the projection maps.
-/

@[expose] public section

open CategoryTheory Limits Opposite MorphismProperty
open _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {X Y Z : Scheme.{u}}

abbrev proForget (X : Scheme.{u}) : X.ProEt ⥤ Scheme.{u} :=
  Scheme.ProEt.forget X ⋙ Over.forget X

/-- First projections give a natural map of the underlying schemes. -/
def baseProjection (f : X ⟶ Y) : proBase f ⋙ proForget X ⟶ proForget Y where
  app U := pullback.fst U.hom f
  naturality U V h := by
    change ((proBase f).map h).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ h.left
    simp [proBase]

/-- Actual precomposition of coefficient functions with the first projections. -/
def coefficientToPush (f : X ⟶ Y) : adicCoeff R Y ⟶ (pushImage f).obj (adicCoeff R X) :=
  ⟨{
    app := fun U =>
      (continuousMapPresheafAb R ⋙ AddCommGrpCat.uliftFunctor.{u+1}).map
        (pullback.fst U.unop.hom f).op
    naturality := by
      intro U V h
      let P : Scheme.{u}ᵒᵖ ⥤ Ab.{u+1} :=
        continuousMapPresheafAb R ⋙ AddCommGrpCat.uliftFunctor.{u+1}
      change P.map h.unop.left.op ≫ P.map (pullback.fst V.unop.hom f).op =
        P.map (pullback.fst U.unop.hom f).op ≫
          P.map ((proBase f).map h.unop).left.op
      rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
      congr 1
      exact congrArg Quiver.Hom.op ((baseProjection f).naturality h.unop).symm
  }⟩

lemma coefficientToPush_id (X : Scheme.{u}) :
    coefficientToPush R (𝟙 X) = (pushId X).inv.app (adicCoeff R X) := by
  ext U a
  rfl

lemma coefficientToPush_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    coefficientToPush R (f ≫ g) =
      coefficientToPush R g ≫ (pushImage g).map (coefficientToPush R f) ≫
        (pushComp f g).hom.app (adicCoeff R X) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let P : Scheme.{u}ᵒᵖ ⥤ Ab.{u+1} :=
    continuousMapPresheafAb R ⋙ AddCommGrpCat.uliftFunctor.{u+1}
  change P.map (pullback.fst U.unop.hom (f ≫ g)).op =
    P.map (pullback.fst U.unop.hom g).op ≫
      P.map (pullback.fst (pullback.snd U.unop.hom g) f).op ≫
        P.map (((proBaseComp f g).hom.app U.unop).left).op
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
  rw [Category.assoc]
  have h : ((proBaseComp f g).hom.app U.unop).left ≫
      pullback.fst (pullback.snd U.unop.hom g) f ≫ pullback.fst U.unop.hom g =
      pullback.fst U.unop.hom (f ≫ g) :=
    proBaseComp_fst_fst f g U.unop
  exact congrArg (fun k : pullback U.unop.hom (f ≫ g) ⟶ U.unop.left => P.map k.op) h.symm

lemma coefficientToPush_scalar (f : X ⟶ Y) (r : R) :
    coefficientScalar R Y r ≫ coefficientToPush R f =
      coefficientToPush R f ≫ (pushImage f).map (coefficientScalar R X r) := by
  ext U a
  rfl

/-- Adjoint coefficient comparison from the genuine inverse image. -/
def coefficientForward (f : X ⟶ Y) :
    (invImage f).obj (adicCoeff R Y) ⟶ adicCoeff R X :=
  transpose f (coefficientToPush R f)

lemma coefficientForward_id (X : Scheme.{u}) :
    coefficientForward R (𝟙 X) = (invId X).hom.app (adicCoeff R X) := by
  rw [coefficientForward, coefficientToPush_id]
  simpa using transpose_id (X := X) (𝟙 (adicCoeff R X))

lemma coefficientForward_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    coefficientForward R (f ≫ g) =
      (invComp f g).hom.app (adicCoeff R Z) ≫
        (invImage f).map (coefficientForward R g) ≫ coefficientForward R f := by
  rw [coefficientForward, coefficientToPush_comp, transpose_comp]
  rfl

lemma coefficientForward_scalar (f : X ⟶ Y) (r : R) :
    (invImage f).map (coefficientScalar R Y r) ≫ coefficientForward R f =
      coefficientForward R f ≫ coefficientScalar R X r := by
  apply ((invAdj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    coefficientForward, transpose, Equiv.apply_symm_apply]
  exact coefficientToPush_scalar R f r

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

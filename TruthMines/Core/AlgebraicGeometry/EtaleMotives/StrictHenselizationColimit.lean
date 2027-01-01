module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselization
/-!
# The actual filtered étale algebra colimit for strict henselization

The affine pointed étale neighborhoods are cofinal in the
genuine small étale point category. The stalk colimit therefore
computes the strict henselization of the local ring, and the
canonical cocone in the category of commutative algebras under
the original ring is a colimit. Every stage is étale.

Stacks, Algebra, Lemma 10.155.2 (04GP), strict case of
Étale Cohomology, Theorem 59.32.8 (03QL).
-/
@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open GrothendieckTopology
noncomputable section
universe u
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselization
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselizationColimit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
section AffineColimit
variable (R : Type u) [CommRing R] [IsLocalRing R]
abbrev pointedEtale := (Φ (geometricClosedPoint R)).fiber.Elements
def affinePointedProperty : ObjectProperty (pointedEtale R) :=
  fun P => IsAffine P.obj.left
abbrev affinePointed := (affinePointedProperty R).FullSubcategory
abbrev affineInclusion := (affinePointedProperty R).ι

theorem affineInclusion_exists (P : pointedEtale R) :
    ∃ Q : affinePointed R, Nonempty ((affineInclusion R).obj Q ⟶ P) := by
  obtain ⟨W,g,w,hW,hw⟩ := affineRefine R P.val
  exact ⟨⟨(Φ (geometricClosedPoint R)).fiber.elementsMk W w,hW⟩,⟨⟨g,hw⟩⟩⟩

instance affineInclusionInitial : (affineInclusion R).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ (affineInclusion_exists R)

instance affinePointedCofilteredOrEmpty : IsCofilteredOrEmpty (affinePointed R) :=
  IsCofilteredOrEmpty.of_exists_of_isCofiltered_of_fullyFaithful _ (affineInclusion_exists R)

abbrev affineRingDiagram : (affinePointed R)ᵒᵖ ⥤ CommRingCat.{u} :=
  (affineInclusion R).op ⋙ (Functor.Elements.π (Φ (geometricClosedPoint R)).fiber).op ⋙
    structurePresheaf (Spec (.of R))

/-- Affine pointed étale neighborhoods are cofinal in the actual ring colimit. -/
def affineRingColimitIso : colimit (affineRingDiagram R) ≅ strictHenselization R :=
  Functor.Final.colimitIso (affineInclusion R).op
    ((Functor.Elements.π (Φ (geometricClosedPoint R)).fiber).op ⋙ structurePresheaf (Spec (.of R)))

theorem affineRingColimitIso_ι (P : affinePointed R) :
    colimit.ι (affineRingDiagram R) (op P) ≫ (affineRingColimitIso R).hom =
      stageGerm R P.obj.val :=
  Functor.Final.ι_colimitIso_hom _ _ _

theorem affineStage_etale (P : affinePointed R) :
    (stageBase R P.obj.obj).hom.Etale := by
  letI : IsAffine P.obj.obj.left := P.property
  exact stageBase_etale R P.obj.obj

instance affinePointedNonempty : Nonempty (affinePointed R) := by
  refine ⟨⟨(Φ (geometricClosedPoint R)).fiber.elementsMk (V₀ R) (v₀ R),?_⟩⟩
  change IsAffine (Spec (.of R))
  infer_instance

instance affinePointedCofiltered : IsCofiltered (affinePointed R) where

/-- The structure maps from the original ring to the affine neighborhood rings. -/
def affineBaseDiagram : (Functor.const (affinePointed R)ᵒᵖ).obj (CommRingCat.of R) ⟶ affineRingDiagram R where
  app P := stageBase R P.unop.obj.obj
  naturality {P Q} f := by
    change 𝟙 _ ≫ stageBase R Q.unop.obj.obj =
      stageBase R P.unop.obj.obj ≫ (structurePresheaf (Spec (.of R))).map f.unop.hom.hom.op
    rw [Category.id_comp]
    exact (stageBase_natural R f.unop.hom.hom).symm

abbrev affineRingCocone : Cocone (affineRingDiagram R) :=
  (colimit.cocone ((Functor.Elements.π (Φ (geometricClosedPoint R)).fiber).op ⋙
    structurePresheaf (Spec (.of R)))).whisker (affineInclusion R).op

def affineRingCoconeIsColimit : IsColimit (affineRingCocone R) :=
  (Functor.Final.isColimitWhiskerEquiv (affineInclusion R).op _).symm (colimit.isColimit _)

/-- The genuine diagram in the category of commutative R-algebras. -/
def affineAlgebraDiagram : (affinePointed R)ᵒᵖ ⥤ Under (CommRingCat.of R) :=
  Under.lift (affineRingDiagram R) (affineBaseDiagram R)

theorem affineRingCocone_base (P : (affinePointed R)ᵒᵖ) :
    (affineBaseDiagram R).app P ≫ (affineRingCocone R).ι.app P = baseMap R := by
  change stageBase R P.unop.obj.obj ≫ stageGerm R P.unop.obj.val = baseMap R
  exact (Category.assoc _ _ _).trans (baseMap_factor R P.unop.obj.val)

def affineAlgebraCocone : Cocone (affineAlgebraDiagram R) :=
  Under.liftCocone _ _ (affineRingCocone R) (baseMap R) (affineRingCocone_base R)

/-- Strict henselization is a filtered colimit of actual étale R-algebras. -/
def affineAlgebraCoconeIsColimit : IsColimit (affineAlgebraCocone R) :=
  Under.isColimitLiftCocone _ _ _ _ _ (affineRingCoconeIsColimit R)

end AffineColimit
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselizationColimit

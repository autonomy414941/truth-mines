module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Stalks

/-!
# The inverse-image ring on the geometric diagonal

The inverse image of the ring of the scheme square is not its quotient
structure sheaf on the diagonal. The two projections give two honest
ring maps into it. These maps are the endpoints used to compare the
tensor envelope with the germ ring along the diagonal.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

universe u

variable {X Y S : Scheme.{u}}

/-- Inverse image of the ring of the target as a sheaf on the source,
before the scalar change to its structure sheaf. -/
abbrev inverseImageStructureRing (s : X ⟶ Y) : TopCat.Sheaf CommRingCat.{u} X :=
  (TopCat.Sheaf.pullback CommRingCat s.base).obj Y.sheaf

/-- The structure map to the coefficient ring, adjoint to the scheme
morphism's morphism of structure sheaves. -/
def inverseImageToStructure (s : X ⟶ Y) : inverseImageStructureRing s ⟶ X.sheaf :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).homEquiv _ _).symm
    ⟨s.c⟩

/-- Direct image by a section followed by direct image by its retraction
acts as the identity, already for abstract sheaves of commutative rings. -/
def sectionDirectRingIso (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X)
    (R : TopCat.Sheaf CommRingCat.{u} X) :
    (TopCat.Sheaf.pushforward CommRingCat r.base).obj
      ((TopCat.Sheaf.pushforward CommRingCat s.base).obj R) ≅ R :=
  (sheafToPresheaf _ _).preimageIso
    ((TopCat.Presheaf.Pushforward.comp s.base r.base R.obj).symm ≪≫
      TopCat.Presheaf.pushforwardEq (show s.base ≫ r.base = 𝟙 _ by
        change (s ≫ r).base = (𝟙 X : X ⟶ X).base
        rw [h]) R.obj ≪≫ TopCat.Presheaf.Pushforward.id R.obj)

/-- A retraction supplies a section of the multiplication map from the
inverse-image ring to the structure sheaf. -/
def retractionToInverseImage (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) :
    X.sheaf ⟶ inverseImageStructureRing s :=
  (show X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat r.base).obj Y.sheaf from ⟨r.c⟩) ≫
    (TopCat.Sheaf.pushforward CommRingCat r.base).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf) ≫
    (sectionDirectRingIso s r h (inverseImageStructureRing s)).hom

/-- The first projection gives the left tensor factor. -/
abbrev diagonalLeftGerm (f : X ⟶ S) :
    X.sheaf ⟶ inverseImageStructureRing (pullback.diagonal f) :=
  retractionToInverseImage _ (pullback.fst f f) (pullback.diagonal_fst f)

/-- The second projection gives the right tensor factor. -/
abbrev diagonalRightGerm (f : X ⟶ S) :
    X.sheaf ⟶ inverseImageStructureRing (pullback.diagonal f) :=
  retractionToInverseImage _ (pullback.snd f f) (pullback.diagonal_snd f)

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

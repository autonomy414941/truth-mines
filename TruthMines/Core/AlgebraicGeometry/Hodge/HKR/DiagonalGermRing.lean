module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Sheaves.Sheafify

/-!
# The inverse-image ring on the geometric diagonal

The inverse image of the ring of the scheme square is not its quotient
structure sheaf on the diagonal. The two projections give two honest
ring maps into it. These maps are the endpoints used to compare the
tensor envelope with the germ ring along the diagonal.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf
open scoped AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

variable {X Y S : Scheme.{u}}

/-- Inverse image of the ring of the target as a sheaf on the source,
before the scalar change to its structure sheaf. -/
abbrev inverseImageStructureRing (s : X ⟶ Y) : TopCat.Sheaf CommRingCat.{u} X :=
  (TopCat.Sheaf.pullback CommRingCat s.base).obj Y.sheaf

/-- Stalks of the actual sheaf inverse image of the structure ring, not
just of its presheaf inverse image. The sheafification unit induces an
isomorphism on stalks. -/
def inverseImageStructureRingStalkIso (s : X ⟶ Y) (x : X) :
    Y.presheaf.stalk (s x) ≅ TopCat.Presheaf.stalk (X := (X : TopCat)) (inverseImageStructureRing s).obj x := by
  let F := (TopCat.Presheaf.pullback CommRingCat s.base).obj Y.presheaf
  let T := TopCat.Presheaf.stalkFunctor CommRingCat.{u} x
  let α := CategoryTheory.toSheafify (Opens.grothendieckTopology X) F
  have hα : IsIso (T.map α) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat F
  exact TopCat.Presheaf.stalkPullbackIso CommRingCat s.base Y.presheaf x ≪≫
    @asIso _ _ _ _ (T.map α) hα ≪≫
    (TopCat.Sheaf.forget CommRingCat X ⋙ T).mapIso
      (((TopCat.Sheaf.pullbackIso CommRingCat s.base).app Y.sheaf).symm)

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
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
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

private theorem sectionDirectRingIso_top (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X)
    (R : TopCat.Sheaf CommRingCat.{u} X) :
    (sectionDirectRingIso s r h R).hom.hom.app (op ⊤) = 𝟙 (R.obj.obj (op ⊤)) := by
  let e : s.base ≫ r.base = 𝟙 _ := by
    change (s ≫ r).base = (𝟙 X : X ⟶ X).base
    rw [h]
  change ((TopCat.Presheaf.Pushforward.comp s.base r.base R.obj).inv.app (op ⊤) ≫
    (TopCat.Presheaf.pushforwardEq e R.obj).hom.app (op ⊤) ≫
    (TopCat.Presheaf.Pushforward.id R.obj).hom.app (op ⊤)) = _
  simp
  exact R.obj.map_id (op ⊤)

/-- Restrict a global section of the target to the inverse-image ring. -/
def inverseImageGlobalMap (s : X ⟶ Y) :
    Γ(Y, ⊤) ⟶ (inverseImageStructureRing s).obj.obj (op ⊤) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf).hom.app
    (op ⊤)

/-- On global sections a retraction first pulls the function back by r,
then takes its germ along s. -/
theorem retractionToInverseImage_top (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) :
    (retractionToInverseImage s r h).hom.app (op ⊤) = r.appTop ≫ inverseImageGlobalMap s := by
  change r.appTop ≫ inverseImageGlobalMap s ≫
    (sectionDirectRingIso s r h (inverseImageStructureRing s)).hom.hom.app (op ⊤) = _
  rw [sectionDirectRingIso_top, Category.comp_id]

/-- The two factors have identical action on all ground global sections.
This is the balancing condition for their tensor product into the
geometric germ ring; it follows from the geometric pullback square. -/
theorem diagonalGerms_groundSections (f : X ⟶ S) :
    f.appTop ≫ (diagonalLeftGerm f).hom.app (op ⊤) =
      f.appTop ≫ (diagonalRightGerm f).hom.app (op ⊤) := by
  simp only [diagonalLeftGerm, diagonalRightGerm, retractionToInverseImage_top,
    ← Category.assoc, ← Scheme.Hom.comp_appTop]
  rw [pullback.condition]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

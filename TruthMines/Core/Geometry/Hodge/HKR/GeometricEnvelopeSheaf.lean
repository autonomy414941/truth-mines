module

public import TruthMines.Core.Geometry.Hodge.HKR.DiagonalGermRing
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricDiagonalPrime
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Algebra.Category.Ring.Colimits

/-!
# The canonical map from the sheaf tensor envelope to geometric diagonal germs

The envelope is the coproduct of the two ordinary structure sheaves over the
constant sheaf of ground scalars. The structure maps to actual diagonal germs
are induced by the two scheme projections and agree on scalars by the square.
The stalk of a sheaf pushout is a pushout. No claim that the **presheaf** tensor
of sections is already a sheaf on every open is involved.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

local instance (Z : TopCat.{u}) : HasPushouts (TopCat.Sheaf CommRingCat.{u} Z) :=
  inferInstanceAs (HasPushouts (Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}))

private abbrev constAdj (X : Scheme.{u}) :=
  constantSheafAdj (Opens.grothendieckTopology X) CommRingCat.{u}
    (isTerminalTop (α := Opens X))

/-- The map from the ground constant ring sheaf corresponding to the action
of the actual base global sections. -/
@[no_expose] def groundStructure :
    (constantSheaf (Opens.grothendieckTopology X) CommRingCat.{u}).obj (Γ(S, ⊤)) ⟶ X.sheaf :=
  ((constAdj X).homEquiv _ _).symm f.appTop

/-- The adjunction unit followed by the ground morphism on global sections
is the actual pullback of base scalars. -/
theorem groundStructure_unit :
    (constantSheafAdj (Opens.grothendieckTopology X) CommRingCat.{u}
      (isTerminalTop (α := Opens X))).unit.app (Γ(S, ⊤)) ≫
      (groundStructure f).hom.app (op ⊤) = f.appTop := by
  change ((constAdj X).homEquiv (Γ(S, ⊤)) X.sheaf) (groundStructure f) = f.appTop
  unfold groundStructure
  exact Equiv.apply_symm_apply _ _

private theorem groundStructure_germs :
    groundStructure f ≫ diagonalLeftGerm f = groundStructure f ≫ diagonalRightGerm f := by
  apply ((constAdj X).homEquiv _ _).injective
  rw [(constAdj X).homEquiv_naturality_right, (constAdj X).homEquiv_naturality_right]
  simp only [groundStructure, Equiv.apply_symm_apply]
  exact diagonalGerms_groundSections f

/-- The actual sheaf tensor envelope, not the product of the two sheaves. -/
abbrev diagonalEnvelopeSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  pushout (groundStructure f) (groundStructure f)

/-- Canonical comparison from the tensor envelope to the inverse image
of the geometric product's structure sheaf. -/
@[no_expose] def envelopeToDiagonalGerms :
    diagonalEnvelopeSheaf f ⟶ inverseImageStructureRing (pullback.diagonal f) :=
  pushout.desc (diagonalLeftGerm f) (diagonalRightGerm f) (groundStructure_germs f)

@[reassoc (attr := simp)]
theorem left_envelopeToDiagonalGerms :
    pushout.inl (groundStructure f) (groundStructure f) ≫ envelopeToDiagonalGerms f =
      diagonalLeftGerm f := pushout.inl_desc ..

@[reassoc (attr := simp)]
theorem right_envelopeToDiagonalGerms :
    pushout.inr (groundStructure f) (groundStructure f) ≫ envelopeToDiagonalGerms f =
      diagonalRightGerm f := pushout.inr_desc ..

/-- The tensor presentation survives passage to the genuine sheaf stalk. -/
theorem envelopeStalk_isPushout (x : X) :
    let T := TopCat.Sheaf.forget CommRingCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor CommRingCat.{u} x
    IsPushout (T.map (groundStructure f)) (T.map (groundStructure f))
      (T.map (pushout.inl (groundStructure f) (groundStructure f)))
      (T.map (pushout.inr (groundStructure f) (groundStructure f))) := by
  let T := TopCat.Sheaf.forget CommRingCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor CommRingCat.{u} x
  classical
  have : T.IsLeftAdjoint := (stalkSkyscraperSheafAdjunction (C := CommRingCat.{u}) x).isLeftAdjoint
  exact (IsPushout.of_hasPushout (groundStructure f) (groundStructure f)).map T

/-- The stalk of the constant sheaf of rings is the ground ring: first take
the connected colimit of a constant diagram, then use the sheafification unit. -/
def constantRingStalkIso (X : Scheme.{u}) (x : X) (k : CommRingCat.{u}) :
    k ≅ TopCat.Presheaf.stalk (X := (X : TopCat))
      (((constantSheaf (Opens.grothendieckTopology X) CommRingCat).obj k).obj) x := by
  let P := (Functor.const (Opens X)ᵒᵖ).obj k
  let T := TopCat.Presheaf.stalkFunctor CommRingCat.{u} x
  let α := CategoryTheory.toSheafify (Opens.grothendieckTopology X) P
  have hα : IsIso (T.map α) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat P
  let e : k ≅ T.obj P := (isColimitConstCocone (OpenNhds x)ᵒᵖ k).coconePointUniqueUpToIso
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ P))
  exact e ≪≫ @asIso _ _ _ _ (T.map α) hα

/-- The action of global base scalars on an actual ordinary local ring. -/
def groundStructureStalk (x : X) : Γ(S, ⊤) ⟶ X.presheaf.stalk x :=
  (constantRingStalkIso X x (Γ(S, ⊤))).hom ≫
    (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (groundStructure f).hom

/-- The stalk of the sheaf tensor envelope is the algebraic tensor product
of the two local rings over the genuine ground ring. -/
def envelopeStalkTensorIso (x : X) :
    letI : Algebra (Γ(S, ⊤)) (X.presheaf.stalk x) := (groundStructureStalk f x).hom.toAlgebra
    TopCat.Presheaf.stalk (X := (X : TopCat)) (diagonalEnvelopeSheaf f).obj x ≅
      CommRingCat.of (Envelope (Γ(S, ⊤)) (X.presheaf.stalk x)) := by
  let k := Γ(S, ⊤)
  let A := X.presheaf.stalk x
  letI : Algebra k A := (groundStructureStalk f x).hom.toAlgebra
  let T := TopCat.Sheaf.forget CommRingCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor CommRingCat.{u} x
  let i : A ⟶ T.obj (diagonalEnvelopeSheaf f) := T.map (pushout.inl (groundStructure f) (groundStructure f))
  let j : A ⟶ T.obj (diagonalEnvelopeSheaf f) := T.map (pushout.inr (groundStructure f) (groundStructure f))
  have h : IsPushout (groundStructureStalk f x) (groundStructureStalk f x) i j :=
    (envelopeStalk_isPushout f x).of_iso' (constantRingStalkIso X x k)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id]; rfl)
      (by rw [Iso.refl_hom, Category.comp_id]; rfl) (by simp [i, T]) (by simp [j, T])
  exact h.isColimit.coconePointUniqueUpToIso (CommRingCat.pushoutCoconeIsColimit k A A)

/-- In an affine chart of the source over an affine base, the stalk of
the *inverse-image ring itself* is the localization at the geometric
diagonal prime. This uses the open immersion of squares, not a claim
that rectangular opens are cofinal at the diagonal. -/
def diagonalGermLocalRingIso (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (e : Spec (.of R) ≅ S) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e.hom)
    (p : PrimeSpectrum A) :
    TopCat.Presheaf.stalk (X := (X : TopCat))
      (inverseImageStructureRing (pullback.diagonal f)).obj (j p) ≅
      CommRingCat.of (Localization.AtPrime (diagonalPrime R A p).asIdeal) :=
  (inverseImageStructureRingStalkIso (pullback.diagonal f) (j p)).symm ≪≫
    geometricDiagonalStalkIso R A f e j hj p

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

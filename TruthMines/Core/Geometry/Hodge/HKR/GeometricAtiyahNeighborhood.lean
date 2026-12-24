module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricDiagonalExt
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # The actual first infinitesimal neighborhood of a geometric diagonal

Use the closed subscheme of the square defined by the square of the
scheme-theoretic diagonal ideal. Its sections on every affine open of the
ambient square are the actual quotient by the square of the kernel.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The square-zero thickening of the diagonal inside the geometric fiber square. -/
abbrev geometricFirstNeighborhood : Scheme.{u} := ((pullback.diagonal f).ker ^ 2).subscheme

/-- The closed inclusion into the actual geometric square. -/
abbrev firstNeighborhoodι : geometricFirstNeighborhood f ⟶ pullback f f :=
  ((pullback.diagonal f).ker ^ 2).subschemeι

/-- The square of the diagonal ideal is contained in the diagonal ideal. -/
theorem diagonal_sq_le :
    (pullback.diagonal f).ker ^ 2 ≤ (pullback.diagonal f).ker := by
  intro U
  exact Ideal.pow_le_self two_ne_zero

/-- The diagonal factors through its actual first neighborhood. -/
def diagonalToFirstNeighborhood : X ⟶ geometricFirstNeighborhood f :=
  (pullback.diagonal f).toImage ≫ Scheme.IdealSheafData.inclusion (diagonal_sq_le f)

@[reassoc, simp] theorem diagonalToFirstNeighborhood_ι :
    diagonalToFirstNeighborhood f ≫ firstNeighborhoodι f = pullback.diagonal f := by
  simp [diagonalToFirstNeighborhood, firstNeighborhoodι]

/-- The first-jet bimodule is the actual pushed-forward structure sheaf of the
nonreduced thickening, not a product of its quotient with its conormal. -/
abbrev geometricPrincipalParts : (pullback f f).Modules :=
  (Scheme.Modules.pushforward (firstNeighborhoodι f)).obj
    (SheafOfModules.unit (geometricFirstNeighborhood f).ringCatSheaf)

/-- The map of bimodules induced by the reduction onto the diagonal. -/
def geometricJetAugmentation :
    geometricPrincipalParts f ⟶
      (GlobalHKR.diagonalPushforward f).obj (SheafOfModules.unit X.ringCatSheaf) :=
  (Scheme.Modules.pushforward (firstNeighborhoodι f)).map
      (SheafOfModules.unitToPushforwardObjUnit (diagonalToFirstNeighborhood f).toRingCatSheafHom) ≫
    (Scheme.Modules.pushforwardComp (diagonalToFirstNeighborhood f) (firstNeighborhoodι f)).hom.app _ ≫
    eqToHom (congrArg (fun g : X ⟶ pullback f f =>
      (Scheme.Modules.pushforward g).obj (SheafOfModules.unit X.ringCatSheaf))
      (diagonalToFirstNeighborhood_ι f))

/-- On every affine open in the geometric square, coordinates of the actual
thickening are the quotient by the square of the kernel of diagonal restriction. -/
def geometricPrincipalPartsAffineIso [IsSeparated f] (U : (pullback f f).affineOpens) :
    Γ(geometricFirstNeighborhood f, firstNeighborhoodι f ⁻¹ᵁ U) ≅
      CommRingCat.of (Γ(pullback f f, U) ⧸ RingHom.ker ((pullback.diagonal f).app U).hom ^ 2) := by
  let e := ((pullback.diagonal f).ker ^ 2).subschemeObjIso U
  have h : ((pullback.diagonal f).ker ^ 2).ideal U =
      RingHom.ker ((pullback.diagonal f).app U).hom ^ 2 := by
    change ((pullback.diagonal f).ker.ideal U) ^ 2 = _
    rw [Scheme.Hom.ker_apply]
  exact e ≪≫ (Ideal.quotEquivOfEq h).toCommRingCatIso

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah

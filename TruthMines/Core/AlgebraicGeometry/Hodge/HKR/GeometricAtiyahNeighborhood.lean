module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalExt
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # The actual first infinitesimal neighborhood of a geometric diagonal

Use the closed subscheme of the square defined by the square of the
scheme-theoretic diagonal ideal. Its sections on every affine open of the
ambient square are the actual quotient by the square of the kernel.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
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

/-- The two splittings of the thickening by the two genuine projections. -/
abbrev firstJetLeft : geometricFirstNeighborhood f ⟶ X :=
  firstNeighborhoodι f ≫ pullback.fst f f

abbrev firstJetRight : geometricFirstNeighborhood f ⟶ X :=
  firstNeighborhoodι f ≫ pullback.snd f f

@[reassoc, simp] theorem diagonalToFirstNeighborhood_left :
    diagonalToFirstNeighborhood f ≫ firstJetLeft f = 𝟙 X := by
  simp [firstJetLeft, ← Category.assoc]

@[reassoc, simp] theorem diagonalToFirstNeighborhood_right :
    diagonalToFirstNeighborhood f ≫ firstJetRight f = 𝟙 X := by
  simp [firstJetRight, ← Category.assoc]

/-- The reduced diagonal and its first neighborhood have the same underlying
points. They need not have equal structure sheaves. -/
theorem diagonalToFirstNeighborhood_surjective [IsSeparated f] :
    Function.Surjective (diagonalToFirstNeighborhood f) := by
  intro z
  have h : Set.range (firstNeighborhoodι f) = Set.range (pullback.diagonal f) := by
    rw [firstNeighborhoodι, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.support_pow _ _ two_ne_zero, Scheme.Hom.support_ker,
      (pullback.diagonal f).isClosedEmbedding.isClosed_range.closure_eq]
  have hz : firstNeighborhoodι f z ∈ Set.range (pullback.diagonal f) :=
    h ▸ Set.mem_range_self z
  obtain ⟨x, hx⟩ := hz
  refine ⟨x, (firstNeighborhoodι f).isClosedEmbedding.injective ?_⟩
  exact (congrArg (fun t : X ⟶ pullback f f => t x)
    (diagonalToFirstNeighborhood_ι f)).trans hx

/-- The chart opens obtained from the two factors are identical on jets.
This does not identify the two algebra actions on principal parts. -/
theorem firstJet_preimages_eq [IsSeparated f] (V : X.Opens) :
    firstJetLeft f ⁻¹ᵁ V = firstJetRight f ⁻¹ᵁ V := by
  ext z
  obtain ⟨x, rfl⟩ := diagonalToFirstNeighborhood_surjective f z
  have h₁ := congrArg (fun t : X ⟶ X => t x) (diagonalToFirstNeighborhood_left f)
  have h₂ := congrArg (fun t : X ⟶ X => t x) (diagonalToFirstNeighborhood_right f)
  change firstJetLeft f (diagonalToFirstNeighborhood f x) ∈ V ↔
    firstJetRight f (diagonalToFirstNeighborhood f x) ∈ V
  exact iff_of_eq (congrArg (fun a : X => a ∈ V) (h₁.trans h₂.symm))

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

set_option backward.isDefEq.respectTransparency false in
/-- The chart isomorphism is compatible with the structure map from the
ambient ring; it is not merely a noncanonical coordinate identification. -/
theorem geometricPrincipalPartsAffineIso_ambient [IsSeparated f]
    (U : (pullback f f).affineOpens) (a : Γ(pullback f f, U)) :
    (geometricPrincipalPartsAffineIso f U).hom ((firstNeighborhoodι f).app U a) =
      Ideal.Quotient.mk _ a := by
  let I := (pullback.diagonal f).ker ^ 2
  let E := I.subschemeObjIso U
  have h₁ : E.hom ((firstNeighborhoodι f).app U a) = Ideal.Quotient.mk (I.ideal U) a := by
    have h := ConcreteCategory.congr_hom (I.subschemeι_app U) a
    change (firstNeighborhoodι f).app U a = E.inv (Ideal.Quotient.mk (I.ideal U) a) at h
    rw [h, CommRingCat.hom_inv_apply]
  have hI : I.ideal U = RingHom.ker ((pullback.diagonal f).app U).hom ^ 2 := by
    change ((pullback.diagonal f).ker.ideal U) ^ 2 = _
    rw [Scheme.Hom.ker_apply]
  change Ideal.quotEquivOfEq hI (E.hom ((firstNeighborhoodι f).app U a)) = _
  rw [h₁]
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

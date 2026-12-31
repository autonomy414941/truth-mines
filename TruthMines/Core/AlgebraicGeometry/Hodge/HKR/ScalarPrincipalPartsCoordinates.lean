module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricFirstPrincipalSequence
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-! # Identifying the two maps of the scalar principal-parts sequence
With structure-sheaf coefficients, the algebraic reduction and conormal
are the actual reduction and conormal of the diagonal neighborhood on
the affine basis. One cannot replace the nonreduced geometric ring by
its reduced support in this comparison.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev chartStructureCoefficient (X : Scheme.{u}) := 𝟙_ (PresheafOfModulesOfCommRing.{u} (siteRings X))

/-- With structure-sheaf coefficients a geometric jet j corresponds to
j ⊗ 1 over the actual right endpoint. -/
def scalarJetCoordinate (U : X.AffineZariskiSite) :
    jetsOver f U.toOpens ≃ ((siteJetCoefficient f).obj (chartStructureCoefficient X)).obj (op U) := by
  let A := affineSectionRing U
  let J := (siteJetRings f).obj (op U)
  letI : Algebra A J := ((siteJetRightRings f).app (op U)).hom.toAlgebra
  exact ((siteJetChart f U).commRingCatIsoToRingEquiv.toEquiv).trans
    (TensorProduct.AlgebraTensorModule.rid A J J).symm.toEquiv

theorem scalarJetCoordinate_apply (U : X.AffineZariskiSite) (j : jetsOver f U.toOpens) :
    scalarJetCoordinate f U j =
      siteJetTmul f (chartStructureCoefficient X) U ((siteJetChart f U).hom j) (1 : affineSectionRing U) := rfl

/-- This square identifies the quotient arrow, rather than only its endpoints. -/
theorem scalarJetCoordinate_reduction (U : X.AffineZariskiSite) (j : jetsOver f U.toOpens) :
    chartReduction f (chartStructureCoefficient X) U (scalarJetCoordinate f U j) =
      jetReduction f U.toOpens j := by
  letI := siteGroundAlgebra f U
  rw [scalarJetCoordinate_apply, chartReduction_tmul]
  change rightReduction (barChartAlgebra f U) _ * (1 : affineSectionRing U) = _
  rw [mul_one]
  exact siteJetChart_reduction f U j

/-- With the relative one-form in geometric coordinates, the same
comparison identifies the conormal arrow (left endpoint minus right). -/
theorem scalarJetCoordinate_conormal [Smooth f] (U : X.AffineZariskiSite)
    (v : (ordinaryForms f 1).val.obj (op U.toOpens)) :
    scalarJetCoordinate f U ((ordinaryConormalToRightJets f).val.app (op U.toOpens) v) =
      chartConormal f (chartStructureCoefficient X) U
        (((chartOneForm f U) ((ordinaryFormsSectionsIso f 1 U).hom v)) ⊗ₜ[affineSectionRing U] (1 : affineSectionRing U)) := by
  letI := siteGroundAlgebra f U
  rw [scalarJetCoordinate_apply, ordinaryConormal_affine f U]
  let a : (siteDifferentials f).obj (op U) := (chartOneForm f U) ((ordinaryFormsSectionsIso f 1 U).hom v)
  refine (congrArg (fun j => siteJetTmul f (chartStructureCoefficient X) U j (1 : affineSectionRing U))
    (siteJetChart_conormal f U a)).trans ?_
  exact (chartConormal_tmul f (chartStructureCoefficient X) U a (1 : affineSectionRing U)).symm

/-- On an ambient open with affine diagonal preimage, compare sections of
the true immersion pushforward with right-tensored scalar principal parts. -/
def ambientScalarCoordinate (W : (pullback f f).Opens) (hW : IsAffineOpen (pullback.diagonal f ⁻¹ᵁ W)) :
    Γ(geometricFirstNeighborhood f, firstNeighborhoodι f ⁻¹ᵁ W) ≃
      ((siteJetCoefficient f).obj (chartStructureCoefficient X)).obj (op ⟨_,hW⟩) :=
  (sourceToAmbientJets f W).commRingCatIsoToRingEquiv.symm.toEquiv.trans
    (scalarJetCoordinate f ⟨_,hW⟩)

/-- Both actual arrows of the ambient scalar short exact sequence agree
with those for arbitrary coefficients specialized to the structure sheaf.
The first equation compares injections, not only their kernels as sets. -/
theorem ambientScalarPrincipalSquares [Smooth f] (W : (pullback f f).Opens)
    (hW : IsAffineOpen (pullback.diagonal f ⁻¹ᵁ W)) :
    let U : X.AffineZariskiSite := ⟨_,hW⟩
    (∀ v : (diagonalOneForms f).val.obj (op W),
      ambientScalarCoordinate f W hW ((geometricAtiyahSequence f).f.val.app (op W) v) =
        chartConormal f (chartStructureCoefficient X) U
         (((chartOneForm f U) ((ordinaryFormsSectionsIso f 1 U).hom v)) ⊗ₜ[affineSectionRing U] (1 : affineSectionRing U))) ∧
    (∀ j : (geometricPrincipalParts f).val.obj (op W),
      chartReduction f (chartStructureCoefficient X) U (ambientScalarCoordinate f W hW j) =
        (geometricAtiyahSequence f).g.val.app (op W) j) := by
  let U : X.AffineZariskiSite := ⟨_,hW⟩
  let i := sourceToAmbientJets f W
  constructor
  · intro v
    let a := (ordinaryConormalToRightJets f).val.app (op U.toOpens) v
    change scalarJetCoordinate f U (i.inv (i.hom a)) = _
    have h : i.inv (i.hom a) = a := ConcreteCategory.congr_hom i.hom_inv_id a
    rw [h]
    exact scalarJetCoordinate_conormal f U v
  · intro j
    change chartReduction f (chartStructureCoefficient X) U (scalarJetCoordinate f U (i.inv j)) =
      (geometricJetAugmentation f).val.app (op W) j
    rw [scalarJetCoordinate_reduction, geometricJetAugmentation_apply]
    have hv := (ConcreteCategory.congr_hom (sourceToAmbientJets_reduction f W) (i.inv j)).symm
    have hi : i.hom (i.inv j) = j := ConcreteCategory.congr_hom i.inv_hom_id j
    exact hv.trans (congrArg (ambientJetReduction f W) hi)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

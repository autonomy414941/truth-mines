module

public import TruthMines.Core.Geometry.Hodge.HKR.UnboundedBarUnit
public import TruthMines.Core.Geometry.Hodge.HKR.ZeroRowTotal
public import TruthMines.Core.Geometry.Hodge.HKR.DerivedCoefficientCharacter

/-! # The actual coefficient endpoint of the unbounded bar roof

The total of the point kernel is not merely objectwise quasi-isomorphic
to the coefficient. It is naturally the coefficient complex, including
its differential, by the diagonal projection and the monoidal unit. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev pointKernelSingleIso := extendSingleIso ComplexShape.embeddingDownNat
  (diagramBimoduleAugmented (siteChartDiagram f)).right (0 : ℕ) (0 : ℤ) (by rfl)

def pointKernelCoeffUnit :
    (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip.obj
      (diagramBimoduleAugmented (siteChartDiagram f)).right ≅ 𝟭 _ := by
  apply Iso.symm
  apply NatIso.ofComponents (fun M => (coefficientAugmentedUnit f M).symm)

def zeroKernelCoeffUnit :
    (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip.obj
      ((sitePointKernel f).X 0) ≅ 𝟭 _ :=
  (coefficientActionBifunctor _ _).flip.mapIso
    (HomologicalComplex.Hom.isoApp (pointKernelSingleIso f) 0 ≪≫ singleObjXSelf upZ 0 _) ≪≫ pointKernelCoeffUnit f

variable (M : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ)

def pointKernelTotalIso :
    (kernelDouble (siteEnvelopeLeft f) (siteEnvelopeRight f) (sitePointKernel f) M).total upZ ≅ M := by
  let K := kernelDouble (siteEnvelopeLeft f) (siteEnvelopeRight f) (sitePointKernel f) M
  have hK (p : ℤ) (hp : p ≠ 0) (q : ℤ) : IsZero ((K.X p).X q) := by
    let z := (isZero_single_obj_X upZ 0 (diagramBimoduleAugmented (siteChartDiagram f)).right p hp).of_iso
      (HomologicalComplex.Hom.isoApp (pointKernelSingleIso f) p)
    exact (siteUnreduced f (M.X q)).map_isZero z
  exact (zeroRowTotalIso K hK).symm ≪≫ HomologicalComplex.Hom.isoOfComponents
    (fun n => (zeroKernelCoeffUnit f).app (M.X n))
    (fun i j _ => ((zeroKernelCoeffUnit f).hom.naturality (M.d i j)).symm)

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction

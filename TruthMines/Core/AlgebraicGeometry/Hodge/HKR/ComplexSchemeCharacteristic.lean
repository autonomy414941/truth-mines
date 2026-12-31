module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.UnboundedBarUnit
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZeroRowTotal
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedCoefficientCharacter

/-! # Complex Scheme Characteristic

The point kernel collapses to the ordinary coefficient complex. Its canonical augmentation gives the actual two-legged Hochschild characteristic in the derived category of the scheme. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory MonoidalCategory HomologicalComplex _root_.AlgebraicGeometry GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section PointKernelTotal
open CategoryTheory.Limits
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

abbrev rawPointDouble := kernelDouble (siteEnvelopeLeft f) (siteEnvelopeRight f) (sitePointKernel f) M

theorem pointRowOnly (p : ℤ) (hp : p ≠ 0) (q : ℤ) : IsZero (((rawPointDouble f M).X p).X q) := by
  let z := (isZero_single_obj_X upZ 0 (diagramBimoduleAugmented (siteChartDiagram f)).right p hp).of_iso
    (HomologicalComplex.Hom.isoApp (pointKernelSingleIso f) p)
  exact (siteUnreduced f (M.X q)).map_isZero z

def pointKernelTotalIso :
    (rawPointDouble f M).total upZ ≅ M := by
  exact (zeroRowTotalIso _ (pointRowOnly f M)).symm ≪≫ HomologicalComplex.Hom.isoOfComponents
    (fun n => (zeroKernelCoeffUnit f).app (M.X n))
    (fun i j _ => ((zeroKernelCoeffUnit f).hom.naturality (M.d i j)).symm)
end PointKernelTotal

section ComplexSchemeCharacteristic
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S)

instance ordinaryChartSections_additive (Y : Scheme.{u}) : (ordinaryChartSections Y).Additive := by
  let E := ordinaryModuleEquiv Y
  let : E.inverse.Additive := E.inverse.additive_of_preserves_binary_products
  constructor
  intro A B g k
  change (E.inverse.map (g+k)).val = (E.inverse.map g).val + (E.inverse.map k).val
  rw [Functor.map_add]
  rfl

def complexChartCounit (M : CochainComplex X.Modules ℤ) :
    ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj
      (((ordinaryChartSections X).mapHomologicalComplex upZ).obj M) ≅ M := by
  let E := ordinaryModuleEquiv X
  exact HomologicalComplex.Hom.isoOfComponents (fun i => ordinarySectionCounit (M.X i))
    (fun i j _ => by
      let h := M.d i j
      have e := ordinaryAlreadySheafIso_naturality (E.inverse.map h)
      have g := E.counitIso.hom.naturality h
      simp only [Functor.comp_map, Functor.id_map] at g
      change ((ordinaryAlreadySheafIso _).hom ≫ E.counitIso.hom.app _) ≫ h =
        (ordinaryModuleSheafification X).map (E.inverse.map h).val ≫
          (ordinaryAlreadySheafIso _).hom ≫ E.counitIso.hom.app _
      rw [Category.assoc, ← g, ← Category.assoc, ← e, Category.assoc])

abbrev complexChartCoefficient (M : CochainComplex X.Modules ℤ) :=
  ((ordinaryChartSections X).mapHomologicalComplex upZ).obj M
abbrev complexUnreducedBar (M : CochainComplex X.Modules ℤ) :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj
    ((kernelDouble (siteEnvelopeLeft f) (siteEnvelopeRight f) (siteBarKernel f) (complexChartCoefficient M)).total upZ)
abbrev complexReducedBar (M : CochainComplex X.Modules ℤ) :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj
    (mapBifunctor (siteBarKernel f) (complexChartCoefficient M) (reducedActionBifunctor (siteFoldRings f)).flip upZ)

def complexSchemeAugmentation (M : CochainComplex X.Modules ℤ) : complexUnreducedBar f M ⟶ M :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map (siteTotalAugmentation f (complexChartCoefficient M)) ≫
    ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map (pointKernelTotalIso f (complexChartCoefficient M)).hom ≫
      (complexChartCounit M).hom

instance (M : CochainComplex X.Modules ℤ) : QuasiIso (complexSchemeAugmentation f M) := by
  have : QuasiIso (siteTotalAugmentation f (complexChartCoefficient M)) :=
    siteTotalAugmentation_quasiIso f _
  dsimp only [complexSchemeAugmentation]
  infer_instance

def complexSchemeCharacteristic (M : CochainComplex X.Modules ℤ) : Q.obj M ⟶ Q.obj (complexReducedBar f M) :=
  inv (Q.map (complexSchemeAugmentation f M)) ≫ Q.map
    (((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
      (coefficientTotalUnit (siteEnvelopeLeft f) (siteEnvelopeRight f) (siteFoldRings f)
        (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) (complexChartCoefficient M)))
end ComplexSchemeCharacteristic

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

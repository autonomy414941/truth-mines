module

public import TruthMines.Core.Geometry.Hodge.HKR.PointKernelTotal

/-! # The unbounded geometric Hochschild characteristic morphism

Given any complex of ordinary module sheaves, construct the canonical
two-legged characteristic roof on the actual scheme. No local choice of
bundle representatives is used. This construction alone does not assert
a trace identity for perfect complexes or invariance of the reduced
target under arbitrary derived equivalences. -/
@[expose] public noncomputable section
open CategoryTheory HomologicalComplex DerivedCategory MonoidalCategory AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S)

instance ordinaryChartSections_additive (Y : Scheme.{u}) : (ordinaryChartSections Y).Additive := by
  let E := ordinaryModuleEquiv Y
  letI : E.inverse.Additive := E.inverse.additive_of_preserves_binary_products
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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction

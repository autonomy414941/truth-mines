module

public import TruthMines.Core.Geometry.Hodge.HKR.ComplexSchemeHKRSplitting
public import TruthMines.Core.Geometry.Hodge.HKR.SplitHorizontalTotal

/-! # The ordinary derived Hodge sum for an unbounded coefficient

Turn the HKR total into the actual coproduct of coefficient complexes
tensored with the exterior forms, with their cohomological shifts. The
signed coproduct maps are constructed before deriving; in particular
this does not assert that all globally nonzero Ext classes are detected
on affines. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory MonoidalCategory AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

abbrev siteExteriorTensorDouble (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) :=
  (((curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ).obj
    ((siteExteriorComplex f).extend ComplexShape.embeddingDownNat)).obj N

omit [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f] in
theorem exteriorTensorDouble_horizontal_zero
    (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) (a b : ℤ) :
    (siteExteriorTensorDouble f N).d a b = 0 := by
  have h := ResolvedCap.extend_d_zero (siteExteriorComplex f) ComplexShape.embeddingDownNat (fun _ _ => rfl) a b
  ext j : 1
  change (((siteExteriorComplex f).extend ComplexShape.embeddingDownNat).d a b ▷ N.X j) = 0
  rw [h]
  exact (tensorRight (N.X j)).map_zero _ _

abbrev geometricHodgeRow (M : CochainComplex X.Modules ℤ) (p : ℤ) :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj
    (horizontalRow (siteExteriorTensorDouble f (complexChartCoefficient M)) p)

def schemeExteriorRowsIso (M : CochainComplex X.Modules ℤ) :
    complexSchemeExterior f M ≅ ∐ geometricHodgeRow f M := by
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  let K := siteExteriorTensorDouble f (complexChartCoefficient M)
  exact V.mapIso (splitHorizontalTotalIso K (exteriorTensorDouble_horizontal_zero f _)).symm ≪≫
    PreservesCoproduct.iso V (horizontalRow K)

/-- The actual derived module-theoretic comparison, not just an equality of dimensions. -/
def schemeHochschildHodgeSumIso (M : CochainComplex X.Modules ℤ) :
    Q.obj (complexReducedBar f M) ≅ Q.obj (∐ geometricHodgeRow f M) :=
  complexSchemeHKRIso f M ≪≫ Q.mapIso (schemeExteriorRowsIso f M)

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction

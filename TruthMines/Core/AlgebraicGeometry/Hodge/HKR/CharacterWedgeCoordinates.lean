module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.IntrinsicAtiyahPowers

/-! # The normalized exterior projection in ordinary tensor coordinates

The diagonal action on a map of ordered forms is just the map tensored with
the coefficient, term by term. This makes the factorial and the order of
the cotangent factors in the derived Atiyah power explicit. -/
@[expose] public noncomputable section
open CategoryTheory HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)
variable {A B : PresheafOfModulesOfCommRing.{u} (siteRings X)}

def tensorFormsMap (z : A ⟶ B) :
    ((sectionTensorAction A).mapHomologicalComplex upZ).obj M ⟶
      ((sectionTensorAction B).mapHomologicalComplex upZ).obj M :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
    ((NatTrans.mapHomologicalComplex ((curriedTensor _).map z) upZ).app (complexChartCoefficient M))

theorem diagonalForms_naturality (z : A ⟶ B) :
    (actedDiagonalIdentification f M A).hom ≫ tensorFormsMap M z =
    (actedEnvelopeKernel f M).map ((restrictSiteFold f).map z) ≫ (actedDiagonalIdentification f M B).hom := by
  ext i : 1
  let N := (complexChartCoefficient M).X i
  let V := ordinaryModuleSheafification X
  change V.map (diagonalCoefficient f N A).hom ≫ V.map ((tensorRight N).map z) =
    V.map ((siteUnreduced f N).map ((restrictSiteFold f).map z)) ≫ V.map (diagonalCoefficient f N B).hom
  rw [← V.map_comp, ← V.map_comp]
  apply congrArg V.map
  exact (diagramDiagonalKernelNatIso _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) N).hom.naturality z |>.symm

variable [IsAffine S] [Smooth f] [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

/-- Move the nested ordinary tensor powers to the single left-associated
ordered word tensored with the coefficient. No wedge or scalar occurs here. -/
def wordToOrdinaryTensor (n : ℕ) :
    tensorIter (intrinsicCotangentAction f) (Q.obj M) n ≅ Q.obj (orderedTensorValue f M n) :=
  (tensorWordCoordinates f M n).symm ≪≫ Q.mapIso (actedDiagonalIdentification f M (siteOrderedForms f n))

/-- In the ordered tensor coordinates the morphism is literally the wedge
followed by multiplication by the inverse factorial, tensored with M. -/
theorem wordProjection_inJetCoordinates (n : ℕ) :
    (wordToOrdinaryTensor f M n).hom ≫
      Q.map (tensorFormsMap M (siteExteriorProjection f n ≫ siteInverseFactorial f n)) =
      (tensorWordCoordinates f M n).inv ≫ Q.map (exteriorJetProjection f M n) := by
  change ((tensorWordCoordinates f M n).inv ≫ Q.map _) ≫ Q.map _ = _
  rw [Category.assoc, ← Q.map_comp, diagonalForms_naturality]
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

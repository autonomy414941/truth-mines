module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CharacterWedgeCoordinates
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahCharacterComparison

/-! # The geometric Hochschild character is exp(−At) in every degree

This is the smooth characteristic-zero, degreewise form of
Buchweitz–Flenner, Theorem 5.1.3. The geometric map starts with the
actual two-ended bar and its HKR equivalence. On the other side we use
the given derived coefficient's own ordinary principal-parts class,
the exterior quotient and the inverse factorial. Neither character
is defined in terms of the other. This is an operator-valued
identity; taking a trace for locally perfect complexes is a further
operation. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
  [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]
variable (M : CochainComplex X.Modules ℤ)

def normalizedWordProjection (n : ℕ) : tensorIter (intrinsicCotangentAction f) (Q.obj M) n ⟶
    Q.obj (((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M) :=
  (wordToOrdinaryTensor f M n).hom ≫
    Q.map (tensorFormsMap M (siteExteriorProjection f n ≫ siteInverseFactorial f n))

/-- The normalized exterior image of the original object's own
ordered Atiyah power; inverse factorial is contained in the projection. -/
def originalExteriorAtiyahPower (n : ℕ) : ShiftedHom (Q.obj M)
    (Q.obj (((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M)) (n : ℤ) :=
  originalBoundaryPower (intrinsicCotangentAction f) (derivedJetAtiyah f) (Q.obj M) n ≫
    (normalizedWordProjection f M n)⟦(n : ℤ)⟧'

theorem hochschildCharacter_eq_originalAtiyah (n : ℕ) :
    projectedGeometricCharacteristic f M n = ((-1 : ℤ)^n) • originalExteriorAtiyahPower f M n := by
  let e := tensorWordCoordinates f M n
  let v := normalizedWordProjection f M n
  let z := complexOrderedJetPower f M n
  let s := Q.map (globalJetAugmentation f M)
  have hv : e.hom ≫ v = Q.map (exteriorJetProjection f M n) := by
    change e.hom ≫ (wordToOrdinaryTensor f M n).hom ≫ _ = _
    rw [wordProjection_inJetCoordinates]
    exact e.hom_inv_id_assoc _
  have hs : (jetSign n : ℤ) • projectedGeometricCharacteristic f M n =
      ((-1 : ℤ)^n.choose 2) • originalExteriorAtiyahPower f M n := by
    calc _ = inv s ≫ z ≫ (Q.map (exteriorJetProjection f M n))⟦(n : ℤ)⟧' := by
           simpa only [ShiftedHom.comp_mk₀] using (characteristic_eq_normalized_jet_power f M n).symm
         _ = inv s ≫ (z ≫ e.hom⟦(n : ℤ)⟧') ≫ v⟦(n : ℤ)⟧' := by
           rw [← hv, Functor.map_comp, Category.assoc]
         _ = successiveBoundaryPower (intrinsicCotangentAction f) (derivedJetAtiyah f) (Q.obj M) n ≫ v⟦(n : ℤ)⟧' := by
           rw [tensorWord_fullPower]
           simp only [s, Category.assoc, IsIso.inv_hom_id_assoc]
         _ = _ := by rw [intrinsicJet_decalage, Linear.smul_comp]; rfl
  rw [← diagonalSign_times_linear, mul_smul] at hs
  have h := congrArg (fun x : ShiftedHom (Q.obj M)
    (Q.obj (((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M)) (n : ℤ) =>
    (↑(jetSign n)⁻¹ : ℤ) • x) hs
  simpa only [← mul_smul, ← mul_assoc, Units.inv_mul, one_mul, one_smul] using h

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

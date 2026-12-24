module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahDiagonalCoefficient

/-! # Iteration of the actual second-endpoint principal parts on the geometric square
The left, middle, and right objects are identified as modules on the square.
In particular the middle term is obtained by pulling the coefficient along
the second endpoint of the genuine first infinitesimal neighborhood.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] localize_additive localize_left_exact germ_push_additive pushGerms_right_exact

/-- A short sequence on the actual product with diagonal-supported outer
terms and the genuine right pullback on the nonreduced middle term. -/
def squareRightJetSequence (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    ShortComplex (pullback f f).Modules := by
  let s := (siteCoefficientSequence f M).map (realizeEnvelope f)
  let a := realizedDiagonalCoefficientIso f (siteDifferentials f ⊗ M)
  let b := realizedRightJetIso f M
  let c := realizedDiagonalCoefficientIso f M
  exact ShortComplex.mk (a.inv ≫ s.f ≫ b.hom) (b.inv ≫ s.g ≫ c.hom) (by simp [Category.assoc, s.zero_assoc])

def squareRightJetSequenceIso (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (siteCoefficientSequence f M).map (realizeEnvelope f) ≅ squareRightJetSequence f M :=
  ShortComplex.isoMk (realizedDiagonalCoefficientIso f (siteDifferentials f ⊗ M))
    (realizedRightJetIso f M) (realizedDiagonalCoefficientIso f M) (by
      change _ ≫ (_ ≫ _ ≫ _) = _
      simp only [Iso.hom_inv_id_assoc]) (by
      change _ ≫ (_ ≫ _ ≫ _) = _
      simp only [Iso.hom_inv_id_assoc])

theorem squareRightJetSequence_shortExact (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (squareRightJetSequence f M).ShortExact :=
  ShortComplex.shortExact_of_iso (squareRightJetSequenceIso f M)
    ((siteCoefficientSequence_shortExact f M).map_of_exact (realizeEnvelope f))

/-- The native uncontracted product on the fiber square, with both
diagonal-supported endpoints expressed as ordinary scheme modules. -/
def squareOrderedJetPower (n : ℕ) :=
  (Ext.mk₀ (realizedAugmentationIso f).inv).comp
    (((siteUncontractedPower f n).mapExactFunctor (realizeEnvelope f)).comp
      (Ext.mk₀ (realizedDiagonalCoefficientIso f (siteOrderedForms f n)).hom) (add_zero n)) (zero_add n)

/-- Every step really is Yoneda composition with the true principal-parts
sequence on the product; the statement is not an identity imposed by
defining a class as the inverse of a degree projection. -/
theorem squareOrderedJetPower_succ (n : ℕ) :
    squareOrderedJetPower f (n+1) = (squareOrderedJetPower f n).comp
      (squareRightJetSequence_shortExact f (siteOrderedForms f n)).extClass rfl := by
  let M := siteOrderedForms f n
  let S := (siteCoefficientSequence_shortExact f M).map_of_exact (realizeEnvelope f)
  let T := squareRightJetSequence_shortExact f M
  have h := S.extClass_naturality T (squareRightJetSequenceIso f M).hom
  unfold squareOrderedJetPower
  rw [realizedPower_succ]
  rw [Ext.comp_assoc (Ext.mk₀ (realizedAugmentationIso f).inv) _ T.extClass (zero_add n) rfl (by omega)]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (fun w => (Ext.mk₀ (realizedAugmentationIso f).inv).comp
    (((siteUncontractedPower f n).mapExactFunctor (realizeEnvelope f)).comp w rfl) (zero_add _)) h

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah

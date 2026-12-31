module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahDiagonalCoefficient

/-! # Iteration of the actual second-endpoint principal parts on the geometric square
The left, middle, and right objects are identified as modules on the square.
In particular the middle term is obtained by pulling the coefficient along
the second endpoint of the genuine first infinitesimal neighborhood.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] localize_additive localize_left_exact germ_push_additive pushGerms_right_exact

/-- A short sequence on the actual product with diagonal-supported outer
terms and the genuine right pullback on the nonreduced middle term. -/
def jetSequenceWithMiddle (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) {J : (pullback f f).Modules}
    (b : (realizeEnvelope f).obj ((siteJetCoefficient f).obj M) ≅ J) :
    ShortComplex (pullback f f).Modules := by
  let s := (siteCoefficientSequence f M).map (realizeEnvelope f)
  let a := realizedDiagonalCoefficientIso f (siteDifferentials f ⊗ M)
  let c := realizedDiagonalCoefficientIso f M
  exact ShortComplex.mk (a.inv ≫ s.f ≫ b.hom) (b.inv ≫ s.g ≫ c.hom) (by simp [Category.assoc, s.zero_assoc])

def jetSequenceWithMiddleIso (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) {J : (pullback f f).Modules}
    (b : (realizeEnvelope f).obj ((siteJetCoefficient f).obj M) ≅ J) :
    (siteCoefficientSequence f M).map (realizeEnvelope f) ≅ jetSequenceWithMiddle f M b :=
  ShortComplex.isoMk (realizedDiagonalCoefficientIso f (siteDifferentials f ⊗ M))
    b (realizedDiagonalCoefficientIso f M) (by
      change _ ≫ (_ ≫ _ ≫ _) = _
      simp only [Iso.hom_inv_id_assoc]) (by
      change _ ≫ (_ ≫ _ ≫ _) = _
      simp only [Iso.hom_inv_id_assoc])

theorem jetSequenceWithMiddle_shortExact (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) {J : (pullback f f).Modules}
    (b : (realizeEnvelope f).obj ((siteJetCoefficient f).obj M) ≅ J) :
    (jetSequenceWithMiddle f M b).ShortExact :=
  ShortComplex.shortExact_of_iso (jetSequenceWithMiddleIso f M b)
    ((siteCoefficientSequence_shortExact f M).map_of_exact (realizeEnvelope f))

/-- The native uncontracted product on the fiber square, with both
diagonal-supported endpoints expressed as ordinary scheme modules. -/
def squareOrderedJetPower (n : ℕ) :=
  (Ext.mk₀ (realizedAugmentationIso f).inv).comp
    (((siteUncontractedPower f n).mapExactFunctor (realizeEnvelope f)).comp
      (Ext.mk₀ (realizedDiagonalCoefficientIso f (siteOrderedForms f n)).hom) (add_zero n)) (zero_add n)

/-- The first middle term is literally the ambient pushforward of the
structure sheaf of the first infinitesimal neighborhood. The later terms
are its second-endpoint pullbacks with the ordered differential tensor
coefficients, as in the defining exact sequence of the Atiyah powers. -/
def orderedJetMiddle : ℕ → (pullback f f).Modules
  | 0 => geometricPrincipalParts f
  | n+1 => (pushAmbientGerms f).obj ((germJetRestriction f).obj
      ((pullRightJet f).obj ((ordinaryModuleSheafification X).obj (siteOrderedForms f (n+1)))))

def orderedJetMiddleIso (n : ℕ) :
    (realizeEnvelope f).obj ((siteJetCoefficient f).obj (siteOrderedForms f n)) ≅
      orderedJetMiddle f n := by
  cases n with
  | zero => exact realizedScalarJetIso f
  | succ n => exact realizedRightJetIso f (siteOrderedForms f (n+1))

def orderedJetSequence (n : ℕ) : ShortComplex (pullback f f).Modules :=
  jetSequenceWithMiddle f (siteOrderedForms f n) (orderedJetMiddleIso f n)

theorem orderedJetSequence_shortExact (n : ℕ) : (orderedJetSequence f n).ShortExact :=
  jetSequenceWithMiddle_shortExact f (siteOrderedForms f n) (orderedJetMiddleIso f n)

/-- Every step really is Yoneda composition with the true principal-parts
sequence on the product; the statement is not an identity imposed by
defining a class as the inverse of a degree projection. -/
theorem squareOrderedJetPower_succ (n : ℕ) :
    squareOrderedJetPower f (n+1) = (squareOrderedJetPower f n).comp
      (orderedJetSequence_shortExact f n).extClass rfl := by
  let M := siteOrderedForms f n
  let S := (siteCoefficientSequence_shortExact f M).map_of_exact (realizeEnvelope f)
  let T := orderedJetSequence_shortExact f n
  have h := S.extClass_naturality T (jetSequenceWithMiddleIso f M (orderedJetMiddleIso f n)).hom
  unfold squareOrderedJetPower
  rw [realizedPower_succ]
  rw [Ext.comp_assoc (Ext.mk₀ (realizedAugmentationIso f).inv) _ T.extClass (zero_add n) rfl (by omega)]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (fun w => (Ext.mk₀ (realizedAugmentationIso f).inv).comp
    (((siteUncontractedPower f n).mapExactFunctor (realizeEnvelope f)).comp w rfl) (zero_add _)) h

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

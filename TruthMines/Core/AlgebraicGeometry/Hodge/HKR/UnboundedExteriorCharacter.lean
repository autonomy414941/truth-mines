module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexJetPowerComparison

/-! # Factorial-normalized HKR and iterated jets with unbounded coefficients

The HKR representative is the adjoint of the existing signed
Hochschild-to-forms map. The independent representative starts with
the diagonal augmentation, composes native connecting maps, and only
then applies the normalized exterior projection. Both are valued in
ordinary tensor products with the actual sheaves of differential forms. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
open CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)

def actedDiagonalIdentification (A : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (actedEnvelopeKernel f M).obj ((restrictSiteFold f).obj A) ≅
      ((sectionTensorAction A).mapHomologicalComplex upZ).obj M := by
  let N := complexChartCoefficient M
  let l := siteEnvelopeLeft f
  let r := siteEnvelopeRight f
  let μ := siteFoldRings f
  let E : ((tensorLeft A).mapHomologicalComplex upZ).obj N ≅
      (((coefficientActionBifunctor l r).flip.obj ((restrictSiteFold f).obj A)).mapHomologicalComplex upZ).obj N :=
    HomologicalComplex.Hom.isoOfComponents (fun j => (diagonalCoefficient f (N.X j) A).symm)
      (fun i j _ => (coeff_projection_inv l r μ (envelopeLeft_fold f) (envelopeRight_fold f) (N.d i j) A).symm)
  exact ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).mapIso E.symm

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

def exteriorJetProjection (n : ℕ) : (actedJetSequence f M n).X₃ ⟶
    ((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M :=
  (actedEnvelopeKernel f M).map ((restrictSiteFold f).map
    (siteExteriorProjection f n ≫ siteInverseFactorial f n)) ≫
      (actedDiagonalIdentification f M (siteFormsPresheaf f n)).hom

/-- Actual adjoint of signed HKR composed with the Hochschild unit. -/
def actedAdjointHKR (n : ℕ) : (ordinaryUnreducedDouble f M).X (-(n : ℤ)) ⟶
    ((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M :=
  (actedEnvelopeKernel f M).map ((barRowIso f n).hom ≫ siteNormalizedBarForm f n) ≫
    (actedDiagonalIdentification f M (siteFormsPresheaf f n)).hom

theorem actedAdjointHKR_comparison (n : ℕ) :
    actedWord f M n ≫ exteriorJetProjection f M n = actedAdjointHKR f M n := by
  unfold actedWord exteriorJetProjection actedAdjointHKR
  rw [← Functor.map_comp_assoc, Category.assoc, siteTensor_normalization]

theorem actedAdjointHKR_closed (n : ℕ) :
    (ordinaryUnreducedDouble f M).d (-(n+1 : ℕ)) (-(n : ℤ)) ≫ actedAdjointHKR f M n = 0 := by
  rw [← actedAdjointHKR_comparison, ← Category.assoc, actedWord_closed, zero_comp]

abbrev genuineAdjointClass (n : ℕ) : ShiftedHom (Q.obj ((ordinaryUnreducedDouble f M).total upZ))
    (Q.obj (((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M)) (n : ℤ) :=
  ShiftedHom.map (Cocycle.equivHomShift.symm
    (rowCocycle (n : ℤ) (actedAdjointHKR f M n) (actedAdjointHKR_closed f M n))) Q

theorem wordClass_post_exterior (n : ℕ) :
    (wordClass f M n).comp (ShiftedHom.mk₀ (0 : ℤ) rfl (Q.map (exteriorJetProjection f M n))) (zero_add _) =
      genuineAdjointClass f M n := by
  let x := rowCocycle (n : ℤ) (actedWord f M n) (actedWord_closed f M n)
  let y := rowCocycle (n : ℤ) (actedAdjointHKR f M n) (actedAdjointHKR_closed f M n)
  let h := exteriorJetProjection f M n
  have he : x.postcomp h = y := by
    apply Subtype.ext
    change (rowCochain _ _).comp (Cochain.ofHom h) (add_zero (n : ℤ)) = rowCochain _ _
    rw [rowCochain_postcomp, actedAdjointHKR_comparison]
  change (ShiftedHom.map (Cocycle.equivHomShift.symm x) Q).comp _ _ = ShiftedHom.map (Cocycle.equivHomShift.symm y) Q
  rw [← ShiftedHom.map_mk₀, ← ShiftedHom.map_comp, ShiftedHom.comp_mk₀,
    ← Cocycle.equivHomShift_symm_postcomp, he]

/-- Full geometric exterior-word identity, in all degrees and for
every ordinary (possibly unbounded and nonflat) coefficient complex. -/
theorem complexOrderedJetPower_post_exterior (n : ℕ) :
    (complexOrderedJetPower f M n).comp
        (ShiftedHom.mk₀ (0 : ℤ) rfl (Q.map (exteriorJetProjection f M n))) (zero_add _) =
      ((jetSign n : ℤˣ) : ℤ) • genuineAdjointClass f M n := by
  rw [complexOrderedJetPower_eq_word, ShiftedHom.smul_comp, wordClass_post_exterior]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

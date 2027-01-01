module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahScalarSequenceDescent

/-! # The canonical degree-zero and degree-one geometric jet powers
The comparison is the identity on the actual first-neighborhood module,
and uses the specified conormal and quotient, not merely some extension
with isomorphic objects.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] localize_additive localize_left_exact germ_push_additive pushGerms_right_exact

def scalarRealizationCoordinate {N : ringModules (inverseImageStructureRing (pullback.diagonal f))}
    {P : PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)} {T : (pullback f f).Modules}
    (i : (germChartSections f).obj N ≅ P) (j : (pushAmbientGerms f).obj N ≅ T) :
    (realizeEnvelope f).obj P ≅ T :=
  (realizeEnvelope f).mapIso i.symm ≪≫ germsRealizationIso f N ≪≫ j

theorem scalarRealizationCoordinate_natural
    {N M : ringModules (inverseImageStructureRing (pullback.diagonal f))}
    {P Q : PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)} {T V : (pullback f f).Modules}
    (i : (germChartSections f).obj N ≅ P) (j : (pushAmbientGerms f).obj N ≅ T)
    (i' : (germChartSections f).obj M ≅ Q) (j' : (pushAmbientGerms f).obj M ≅ V)
    (h : N ⟶ M) (a : P ⟶ Q) (b : T ⟶ V)
    (ha : (germChartSections f).map h ≫ i'.hom = i.hom ≫ a)
    (hb : (pushAmbientGerms f).map h ≫ j'.hom = j.hom ≫ b) :
    (realizeEnvelope f).map a ≫ (scalarRealizationCoordinate f i' j').hom =
      (scalarRealizationCoordinate f i j).hom ≫ b := by
  let L := realizeEnvelope f
  have hv : a ≫ i'.inv = i.inv ≫ (germChartSections f).map h := by
    apply (cancel_epi i.hom).mp
    rw [← Category.assoc, ← ha]
    simp
  change L.map a ≫ L.map i'.inv ≫ (germsRealizationIso f M).hom ≫ j'.hom =
    (L.map i.inv ≫ (germsRealizationIso f N).hom ≫ j.hom) ≫ b
  have hn : L.map ((germChartSections f).map h) ≫ (germsRealizationIso f M).hom =
    (germsRealizationIso f N).hom ≫ (pushAmbientGerms f).map h := germsRealization_natural f h
  rw [← Category.assoc, ← L.map_comp, hv, L.map_comp, Category.assoc, ← Category.assoc
    (L.map ((germChartSections f).map h)), hn, Category.assoc, hb]
  simp only [Category.assoc]

/-- The unit on the reduced geometric diagonal followed by the canonical
scalar-to-sheafified-unit comparison on the source. -/
def squareJetUnitIso :
    (diagonalPushforward f).obj (sourceUnit X) ≅
      (diagonalPushforward f).obj ((ordinaryModuleSheafification X).obj (siteOrderedForms f 0)) :=
  (realizedAugmentationIso f).symm ≪≫ (realizeEnvelope f).mapIso (siteDiagonalUnit f) ≪≫
    realizedDiagonalCoefficientIso f (siteOrderedForms f 0)

theorem squareOrderedJetPower_zero :
    squareOrderedJetPower f 0 = Ext.mk₀ (squareJetUnitIso f).hom := by
  simp only [squareOrderedJetPower, siteUncontractedPower, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀, squareJetUnitIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]

variable [Smooth f]

/-- The realized site sequence is the actual canonical first-neighborhood
sequence, by descending the two prescribed geometric arrows. -/
def realizedScalarSequenceIso :
    (siteCoefficientSequence f (siteOrderedForms f 0)).map (realizeEnvelope f) ≅ geometricAtiyahSequence f := by
  let l := (schemeGermPushIso (pullback.diagonal f)).app (ordinaryForms f 1)
  let r := (schemeGermPushIso (pullback.diagonal f)).app (sourceUnit X)
  let j := geometricGermJetPushIso f
  exact ShortComplex.isoMk (scalarRealizationCoordinate f (scalarConormalBasis f) l)
    (scalarRealizationCoordinate f (actualJetUnitSectionsIso f) j)
    (scalarRealizationCoordinate f (scalarQuotientBasis f) r)
    (scalarRealizationCoordinate_natural f _ _ _ _ (germJetConormal f) _ _
      (germBasis_conormal f) (pushGermJetConormal f)).symm
    (scalarRealizationCoordinate_natural f _ _ _ _ (germJetReduction f) _ _
      (germBasis_reduction f) (pushGermJetReduction f)).symm

/-- Identifies both arrows of the geometric recurrence, not merely its
objects or kernel. -/
def squareJetCanonicalSequenceIso :
    orderedJetSequence f 0 ≅ geometricAtiyahSequence f :=
  (jetSequenceWithMiddleIso f (siteOrderedForms f 0) (orderedJetMiddleIso f 0)).symm ≪≫ realizedScalarSequenceIso f

theorem squareJetCanonicalSequenceIso_middle :
    (squareJetCanonicalSequenceIso f).hom.τ₂ = 𝟙 (geometricPrincipalParts f) := by
  change (realizedScalarJetIso f).inv ≫ (realizedScalarJetIso f).hom = _
  exact (realizedScalarJetIso f).inv_hom_id

/-- The first native power, with the explicit scalar and differential
coordinates, is the actual conormal extension of the diagonal. -/
theorem squareOrderedJetPower_one_canonical :
    (squareOrderedJetPower f 1).comp (Ext.mk₀ (squareJetCanonicalSequenceIso f).hom.τ₁) (add_zero _) =
      (Ext.mk₀ ((squareJetUnitIso f).hom ≫ (squareJetCanonicalSequenceIso f).hom.τ₃)).comp
        (geometricAtiyahSequence_shortExact f).extClass (zero_add _) := by
  have h := (orderedJetSequence_shortExact f 0).extClass_naturality (geometricAtiyahSequence_shortExact f)
    (squareJetCanonicalSequenceIso f).hom
  rw [squareOrderedJetPower_succ f 0, squareOrderedJetPower_zero,
    Ext.comp_assoc_of_third_deg_zero, h, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

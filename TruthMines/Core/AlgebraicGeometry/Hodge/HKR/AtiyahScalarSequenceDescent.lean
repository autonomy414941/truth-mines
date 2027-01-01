module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahGermSequence

/-! # Descent of the prescribed scalar conormal and quotient arrows
The coordinate maps on the affine basis are the differential, tensor-unit,
and genuine first-neighborhood comparisons, not abstract kernel isomorphisms.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev germEnvelopeRestriction := coefficientPushforward (𝟙 (X : TopCat))
  (scalarMapOverId (envelopeToDiagonalGerms f))
abbrev germChartSections := germEnvelopeRestriction f ⋙ geometricEnvelopeSections f

def scalarQuotientBasis :
    (germChartSections f).obj ((germRestriction (pullback.diagonal f)).obj (sourceUnit X)) ≅
      (restrictSiteFold f).obj (siteOrderedForms f 0) :=
  (geometricCoefficientSectionsIso f).app (sourceUnit X) ≪≫
    (diagramAugmentationCoefficientIso f).symm ≪≫ siteDiagonalUnit f

def scalarConormalBasis [Smooth f] :
    (germChartSections f).obj ((germRestriction (pullback.diagonal f)).obj (ordinaryForms f 1)) ≅
      (restrictSiteFold f).obj (siteOrderedForms f 1) :=
  (geometricCoefficientSectionsIso f).app (ordinaryForms f 1) ≪≫
    (restrictSiteFold f).mapIso ((basisDifferentialSections f).symm ≪≫
      (ρ_ (siteDifferentials f)).symm)

theorem germBasis_reduction :
    (germChartSections f).map (germJetReduction f) ≫ (scalarQuotientBasis f).hom =
      (actualJetUnitSectionsIso f).hom ≫ (siteCoefficientSequence f (siteOrderedForms f 0)).g := by
  ext U : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (scalarJetCoordinate_reduction f U.unop x).symm

theorem germBasis_conormal [Smooth f] :
    (germChartSections f).map (germJetConormal f) ≫ (actualJetUnitSectionsIso f).hom =
      (scalarConormalBasis f).hom ≫ (siteCoefficientSequence f (siteOrderedForms f 0)).f := by
  ext U : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact scalarJetCoordinate_conormal f U.unop x

def envelopeSectionsCounit (N : ringModules (inverseImageStructureRing (pullback.diagonal f))) :
    (geometricEnvelopeSheafification f).obj ((germChartSections f).obj N) ≅
      (germEnvelopeRestriction f).obj N := by
  let H := geometricEnvelopeSheafificationAdj f
  have : IsIso (H.counit.app ((germEnvelopeRestriction f).obj N)) := by
    change IsIso (((PresheafOfModules.sheafificationAdjunction (R := basisEnvelopeModuleRing f)
      (basisEnvelopeModuleMap f)).comp (envelopeModuleEquivalence f).toAdjunction).counit.app _)
    rw [Adjunction.comp_counit_app]
    infer_instance
  exact asIso (H.counit.app _)

/-- Realizing the actual chart sections of an ambient-germ module recovers
its geometric pushforward, naturally for both arrows of the jet sequence. -/
def germsRealizationIso (N : ringModules (inverseImageStructureRing (pullback.diagonal f))) :
    (realizeEnvelope f).obj ((germChartSections f).obj N) ≅ (pushAmbientGerms f).obj N :=
  (localizeEnvelope f ⋙ pushAmbientGerms f).mapIso (envelopeSectionsCounit f N) ≪≫
    (pushAmbientGerms f).mapIso (localizeGermIso f N)

theorem germsRealization_natural {N M : ringModules (inverseImageStructureRing (pullback.diagonal f))}
    (h : N ⟶ M) :
    (realizeEnvelope f).map ((germChartSections f).map h) ≫ (germsRealizationIso f M).hom =
      (germsRealizationIso f N).hom ≫ (pushAmbientGerms f).map h := by
  let E := geometricEnvelopeSheafificationAdj f
  let R := germEnvelopeRestriction f
  let L := localizeEnvelope f
  let D := pushAmbientGerms f
  let A : L ⊣ R := SheafOfModules.pullbackPushforwardAdjunction _
  have he := E.counit.naturality (R.map h)
  have ha := A.counit.naturality h
  change (geometricEnvelopeSheafification f).map ((germChartSections f).map h) ≫ E.counit.app _ =
    E.counit.app _ ≫ R.map h at he
  change L.map (R.map h) ≫ A.counit.app M = A.counit.app N ≫ h at ha
  change D.map (L.map ((geometricEnvelopeSheafification f).map ((germChartSections f).map h))) ≫
      D.map (L.map (E.counit.app (R.obj M))) ≫ D.map (A.counit.app M) =
    (D.map (L.map (E.counit.app (R.obj N))) ≫ D.map (A.counit.app N)) ≫ D.map h
  simp only [← D.map_comp]
  apply congrArg D.map
  rw [← Category.assoc, ← L.map_comp, he, L.map_comp, Category.assoc, ha, Category.assoc]
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

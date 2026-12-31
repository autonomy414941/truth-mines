module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteExterior
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahEndpoints
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # Exact realization of two-sided jets on the actual fiber square
The chart-envelope sheafification is followed by the flat localization
to ambient germs and then the closed embedding. This does not send
first jets through the reduced diagonal.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev localizeEnvelope := coefficientPullback (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))

abbrev pushAmbientGerms := coefficientPushforward (pullback.diagonal f).base
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (pullback.diagonal f).base).unit.app (pullback f f).sheaf)

/-- Actual geometric realization of modules for the affine tensor-envelope diagram. -/
abbrev realizeEnvelope := geometricEnvelopeSheafification f ⋙ localizeEnvelope f ⋙ pushAmbientGerms f

local instance localize_additive : (localizeEnvelope f).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by rw [rightExactFunctor_iff]; infer_instance)

local instance germ_push_additive : (pushAmbientGerms f).Additive := { map_add := rfl }

local instance localize_left_exact [IsAffine S] : PreservesFiniteLimits (localizeEnvelope f) := by
  let q := scalarMapOverId (envelopeToDiagonalGerms f)
  have H := flatModulePullback_preservesHomology (inverseImageStructureRing (pullback.diagonal f))
    (𝟙 (X : TopCat)) q (fun x => by
      rw [coefficientStalkMap_id]
      exact (geometricEnvelope_stalk_flat_epi (baseGlobalSections S) S.isoSpec.symm f x).1)
  exact (localizeEnvelope f).preservesFiniteLimits_of_preservesHomology

local instance pushGerms_right_exact [IsSeparated f] : PreservesFiniteColimits (pushAmbientGerms f) := by
  let s := pullback.diagonal f
  let q := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app (pullback f f).sheaf
  have H := closedPushforward_preservesHomology s.base s.isClosedEmbedding
    (R := (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat.{u} RingCat.{u})).obj
      (inverseImageStructureRing s))
    (S := (sheafCompose (Opens.grothendieckTopology (pullback f f : Scheme.{u})) (forget₂ CommRingCat.{u} RingCat.{u})).obj
      (pullback f f).sheaf) (underlyingScalarMap s.base q)
  exact (pushAmbientGerms f).preservesFiniteColimits_of_preservesHomology

variable [IsAffine S] [IsSeparated f]

/-- Actual diagonal coefficients are unchanged by the flat localization:
its counit is an isomorphism on all ambient germ modules. -/
def localizeGermIso (M : ringModules (inverseImageStructureRing (pullback.diagonal f))) :
    (localizeEnvelope f).obj ((coefficientPushforward (𝟙 (X : TopCat))
      (scalarMapOverId (envelopeToDiagonalGerms f))).obj M) ≅ M := by
  let q := scalarMapOverId (envelopeToDiagonalGerms f)
  let A : coefficientPullback (𝟙 (X : TopCat)) q ⊣ coefficientPushforward (𝟙 (X : TopCat)) q :=
    SheafOfModules.pullbackPushforwardAdjunction _
  have : IsIso (A.counit.app M) := moduleEmbeddedCounit_isIso (𝟙 (X : TopCat)) q
    Topology.IsClosedEmbedding.id.isInducing (fun x => by
      have h : Epi (coefficientStalkMap (𝟙 (X : TopCat)) q x) := by
        rw [coefficientStalkMap_id]
        exact (geometricEnvelope_stalk_flat_epi (baseGlobalSections S) S.isoSpec.symm f x).2
      exact restrictScalars_full_of_epi _) M
  exact asIso (A.counit.app M)

/-- The augmentation realizes to the original diagonal structure sheaf
on the geometric fiber square. -/
def realizedAugmentationIso :
    (realizeEnvelope f).obj (diagramBimoduleAugmented (siteChartDiagram f)).right ≅
      (diagonalPushforward f).obj (sourceUnit X) :=
  (localizeEnvelope f ⋙ pushAmbientGerms f).mapIso (sheafifiedDiagonalAugmentationIso f) ≪≫
    (pushAmbientGerms f).mapIso (localizeGermIso f ((germRestriction (pullback.diagonal f)).obj (sourceUnit X))) ≪≫
    (schemeGermPushIso (pullback.diagonal f)).app (sourceUnit X)

/-- Realization preserves each true right-coefficient jet extension and its
Yoneda product, not merely a graded isomorphism of Ext groups. -/
theorem realizedPower_succ (n : ℕ) :
    (siteUncontractedPower f (n+1)).mapExactFunctor (realizeEnvelope f) =
      ((siteUncontractedPower f n).mapExactFunctor (realizeEnvelope f)).comp
        (((siteCoefficientSequence_shortExact f (siteOrderedForms f n)).map_of_exact (realizeEnvelope f)).extClass)
        rfl := by
  rw [siteUncontractedPower, CategoryTheory.Abelian.Ext.mapExactFunctor_comp,
    CategoryTheory.Abelian.Ext.mapExactFunctor_extClass]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.YonedaBoundarySquare
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoefficientJetSequence
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahPrincipalSequenceNaturality
public import Mathlib.RingTheory.Flat.CategoryTheory

/-! # Graded naturality of the principal-parts boundary

The jet of the cotangent tensor cannot simply be identified with the
cotangent tensor of a jet. Instead one applies the natural principal-parts
sequence to an extension and uses the negative Yoneda boundary square.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev basisJetFunctor := functorialSitePrincipalSequence f ⋙
  (PresheafOfModulesOfCommRing.restrictScalars (siteEnvelopeLeft f)).mapShortComplex
abbrev cotangentTensorFunctor := tensorLeft (siteDifferentials f)

instance : (cotangentTensorFunctor f).Additive where
  map_add {A B} g k := by
    apply PresheafOfModules.hom_ext
    intro U
    exact (tensorLeft ((siteDifferentials f).obj U)).map_add (f := g.app U) (g := k.app U)

/-- The same principal-parts sequence, with its endpoints in the
standard module coordinates. The unreduced middle is unchanged. -/
def standardJets (A : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    ShortComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) :=
  ShortComplex.mk ((foldLeftBasisIso f ((cotangentTensorFunctor f).obj A)).inv ≫ (basisFirstJetSequence f A).f)
    ((basisFirstJetSequence f A).g ≫ (foldLeftBasisIso f A).hom) (by
      simp only [Category.assoc, ShortComplex.zero_assoc, zero_comp, comp_zero])

def standardJetsIso (A : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    basisFirstJetSequence f A ≅ standardJets f A :=
  ShortComplex.isoMk (foldLeftBasisIso f ((cotangentTensorFunctor f).obj A)) (Iso.refl _)
    (foldLeftBasisIso f A) (by change _ ≫ _ ≫ _ = _ ≫ 𝟙 _; simp)
      (by change 𝟙 _ ≫ _ ≫ _ = _; simp)

theorem standardJets_shortExact (A : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (standardJets f A).ShortExact :=
  ShortComplex.shortExact_of_iso (standardJetsIso f A) (basisFirstJetSequence_shortExact f A)

abbrev transportedJetMap {A B : PresheafOfModulesOfCommRing.{u} (siteRings X)} (g : A ⟶ B) :=
  (standardJetsIso f A).inv ≫ (basisJetFunctor f).map g ≫ (standardJetsIso f B).hom

theorem transportedJetMap_left {A B : PresheafOfModulesOfCommRing.{u} (siteRings X)} (g : A ⟶ B) :
    (transportedJetMap f g).τ₁ = (cotangentTensorFunctor f).map g := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro v m
  rfl

theorem transportedJetMap_right {A B : PresheafOfModulesOfCommRing.{u} (siteRings X)} (g : A ⟶ B) :
    (transportedJetMap f g).τ₃ = g := by
  apply PresheafOfModules.hom_ext
  intro U
  rfl

/-- The functor has exactly the ordinary tensor functor on its first
endpoint and the identity on its third, including on morphisms. -/
def standardJetsFunctor : PresheafOfModulesOfCommRing.{u} (siteRings X) ⥤
    ShortComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) where
  obj := standardJets f
  map g := ShortComplex.homMk ((cotangentTensorFunctor f).map g) (transportedJetMap f g).τ₂ g
    (by rw [← transportedJetMap_left f g]; exact (transportedJetMap f g).comm₁₂)
    (by rw [← transportedJetMap_right f g]; exact (transportedJetMap f g).comm₂₃)
  map_id A := by
    apply ShortComplex.Hom.ext
    · exact (cotangentTensorFunctor f).map_id _
    · let F := PresheafOfModulesOfCommRing.restrictScalars (siteEnvelopeLeft f)
      change 𝟙 _ ≫ F.map ((siteJetCoefficient f).map (𝟙 A)) ≫ 𝟙 _ = 𝟙 _
      simp
    · rfl
  map_comp {A B C} g k := by
    apply ShortComplex.Hom.ext
    · exact (cotangentTensorFunctor f).map_comp g k
    · have h : transportedJetMap f (g ≫ k) = transportedJetMap f g ≫ transportedJetMap f k := by
        simp only [transportedJetMap, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
      exact congrArg ShortComplex.Hom.τ₂ h
    · rfl

instance : (standardJetsFunctor f).PreservesZeroMorphisms where
  map_zero A B := by
    apply ShortComplex.Hom.ext
    · exact (cotangentTensorFunctor f).map_zero _ _
    · let F := PresheafOfModulesOfCommRing.restrictScalars (siteEnvelopeLeft f)
      have : (siteJetCoefficient f).PreservesZeroMorphisms := by unfold siteJetCoefficient; infer_instance
      change 𝟙 _ ≫ F.map ((siteJetCoefficient f).map (0 : A ⟶ B)) ≫ 𝟙 _ = 0
      simp
    · rfl

/-- Exact graded interchange with *any* one-extension for which
tensoring with the cotangent sheaf is exact. The generic smooth
finite-projective case discharges that condition uniformly. -/
theorem atiyahBoundary_interchange (T : ShortComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)))
    (hT : T.ShortExact) (hΩ : (T.map (cotangentTensorFunctor f)).ShortExact) :
    (standardJets_shortExact f T.X₃).extClass.comp hΩ.extClass rfl =
      -(hT.extClass.comp (standardJets_shortExact f T.X₁).extClass rfl) := by
  let D := T.map (standardJetsFunctor f)
  have := modulePresheaf_enoughProjectives (siteRings X ⋙ forget₂ CommRingCat RingCat)
  exact yonedaBoundarySquare D (standardJets_shortExact f _) (standardJets_shortExact f _)
    (standardJets_shortExact f _) hΩ hT (ProjectiveResolution.of T.X₃)

/-- Smoothness discharges cotangent exactness: reflect homology on all
affine charts and use the projectivity of their actual Kähler modules. -/
theorem smoothCotangentTensor_preservesHomology [IsAffine S] [Smooth f] :
    (cotangentTensorFunctor f).PreservesHomology := by
  let F := cotangentTensorFunctor f
  apply (F.exact_tfae.out 2 3).mp
  intro T ht
  let A := T.map F
  change A.Exact
  rw [A.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply PresheafOfModules.hom_ext
  intro U
  let V := PresheafOfModules.evaluation.{u} (siteRings X ⋙ forget₂ CommRingCat RingCat) U
  let Ω := (siteDifferentials f).obj U
  let := siteGroundAlgebra f U.unop
  have := siteGroundSmooth f U.unop
  have : Module.Flat ((siteRings X).obj U) Ω :=
    inferInstanceAs (Module.Flat (affineSectionRing U.unop)
      (KaehlerDifferential (baseGlobalSections S) (affineSectionRing U.unop)))
  let raw := T.map V
  have hraw := ht.map V
  let t₀ : ShortComplex (ModuleCat.{u} ((siteRings X).obj U)) := raw
  have ht₀ : t₀.Exact := hraw
  have hlocal := Module.Flat.lTensor_shortComplex_exact Ω t₀ ht₀
  have hU : (A.map V).Exact := hlocal
  have hZ := ((A.map V).exact_iff_isZero_homology.mp hU).of_iso (A.mapHomologyIso V).symm
  exact (IsZero.iff_id_eq_zero _).mp hZ

theorem smoothCotangentTensor_shortExact [IsAffine S] [Smooth f]
    {T : ShortComplex (PresheafOfModulesOfCommRing.{u} (siteRings X))} (hT : T.ShortExact) :
    (T.map (cotangentTensorFunctor f)).ShortExact := by
  have h := smoothCotangentTensor_preservesHomology f
  have := Functor.preservesFiniteLimits_of_preservesHomology (cotangentTensorFunctor f)
  have := Functor.preservesFiniteColimits_of_preservesHomology (cotangentTensorFunctor f)
  exact hT.map_of_exact _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction

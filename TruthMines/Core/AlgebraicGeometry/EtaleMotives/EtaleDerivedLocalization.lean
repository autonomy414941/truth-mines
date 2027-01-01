module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
public import TruthMines.Core.CategoryTheory.DerivedLocalization
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
/-!
# Derived closed-support localization on the small étale site

For a closed immersion and its open complement, the actual support
adjunction gives a canonical distinguished triangle on the bounded-below
derived category, with the sheaf-level exact sequence and higher support
comparison of [Stacks Lemma 59.79.4 (0A45)](https://stacks.math.columbia.edu/tag/0A45).
The ambient inclusion is induced by the actual closed support kernel,
and the open term is the actual higher direct image after exact restriction.
The maps on the sheaf cohomology sequence are natural and independent
of the injective resolution. No unbounded derived or purity statement is
asserted.
-/
@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite HomologicalComplex Pretriangulated
open DerivedCategory
open TruthMines.Core.CategoryTheory.DerivedLocalization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDerivedLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- An actual map to the open direct image of an injective sheaf lifts to the sheaf. -/
theorem liftToInjective {F I : Sheaf X.smallEtaleTopology Ab.{u}} [Injective I]
    (f : F ⟶ ((etaleDirectImage (openComplement i).ι).obj ((restriction (openComplement i).ι).obj I))) :
    ∃ u : F ⟶ I, u ≫ (restrictDirectAdjunction (openComplement i).ι).unit.app I = f := by
  let j := (openComplement i).ι
  let r := restriction j
  let a := restrictDirectAdjunction j
  let b := etaleExtensionAdjunction j
  let g := (a.homEquiv F (r.obj I)).symm f
  let h := (b.homEquiv (r.obj F) I).symm g
  have hm : Mono (b.counit.app F) := (openClosedShortExact i F).mono_f
  let u := Injective.factorThru h (b.counit.app F)
  have hu : b.counit.app F ≫ u = h := Injective.comp_factorThru _ _
  have hg : r.map u = g := by
    have hc : b.homEquiv (r.obj F) F (b.counit.app F) = 𝟙 (r.obj F) := by
      rw [← b.homEquiv_symm_id F]
      exact (b.homEquiv (r.obj F) F).apply_symm_apply (𝟙 (r.obj F))
    have hh : b.homEquiv (r.obj F) I h = g :=
      (b.homEquiv (r.obj F) I).apply_symm_apply g
    have h₁ := congrArg (b.homEquiv (r.obj F) I) hu
    rw [Adjunction.homEquiv_naturality_right] at h₁
    change (b.homEquiv (r.obj F) F (b.counit.app F)) ≫ r.map u = b.homEquiv (r.obj F) I h at h₁
    rw [hc, Category.id_comp, hh] at h₁
    exact h₁
  refine ⟨u, ?_⟩
  apply (a.homEquiv F (r.obj I)).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_symm_unit,
    Category.comp_id]
  exact hg

/-- The actual restriction/direct-image unit is an epimorphism on injective abelian sheaves. -/
instance injectiveRestrictionUnitEpi (I : Sheaf X.smallEtaleTopology Ab.{u}) [Injective I] :
    Epi ((restrictDirectAdjunction (openComplement i).ι).unit.app I) := by
  obtain ⟨u,hu⟩ := liftToInjective i (F := (etaleDirectImage (openComplement i).ι).obj
      ((restriction (openComplement i).ι).obj I)) (I := I) (𝟙 _)
  exact ⟨fun g h w => by
    have he := congrArg (fun z => u ≫ z) w
    simpa only [← Category.assoc, hu, Category.id_comp] using he⟩


/-- The actual open-complement restriction functor. -/
abbrev openRestriction := restriction (openComplement i).ι

abbrev openDirectImage := etaleDirectImage (C := Ab.{u}) (openComplement i).ι

abbrev closedDirectImage := etaleDirectImage (C := Ab.{u}) i

instance openRestrictionLeftAdjoint : (openRestriction i).IsLeftAdjoint :=
  (restrictDirectAdjunction (openComplement i).ι).isLeftAdjoint

instance openRestrictionRightAdjoint : (openRestriction i).IsRightAdjoint :=
  (etaleExtensionAdjunction (openComplement i).ι).isRightAdjoint

instance openRestrictionFiniteLimits : PreservesFiniteLimits (openRestriction i) := inferInstance
instance openRestrictionFiniteColimits : PreservesFiniteColimits (openRestriction i) := inferInstance
instance openRestrictionAdditive : (openRestriction i).Additive :=
  Functor.additive_of_preserves_binary_products _
instance openRestrictionInjectives : (openRestriction i).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (etaleExtensionAdjunction (openComplement i).ι)

/-- The ambient supported sheaf, with its closed direct-image realization. -/
abbrev ambientSupport := supportSheaf i ⋙ closedDirectImage i

abbrev ambientOpen := openRestriction i ⋙ openDirectImage i

/-- The canonical inclusion of the ambient supported sheaf. -/
def ambientSupportToId : ambientSupport i ⟶ 𝟭 _ :=
  (supportSheafImage i).hom ≫ supportInclusion i

/-- The canonical restriction and direct-image unit. -/
abbrev idToAmbientOpen : 𝟭 _ ⟶ ambientOpen i :=
  (restrictDirectAdjunction (openComplement i).ι).unit

theorem support_open_zero : ambientSupportToId i ≫ idToAmbientOpen i = 0 := by
  ext F : 2
  change (supportSheafImage i).hom.app F ≫ kernel.ι (supportUnit i F) ≫ supportUnit i F = 0
  simp

/-- The canonical three sheaves form a short exact sequence when the middle one
is injective. -/
theorem support_open_injective_shortExact (I : Sheaf X.smallEtaleTopology Ab.{u}) (hI : Injective I) :
    (pointwiseSC (ambientSupport i) (𝟭 _) (ambientOpen i)
      (ambientSupportToId i) (idToAmbientOpen i) (support_open_zero i) I).ShortExact := by
  let S := ShortComplex.mk (kernel.ι (supportUnit i I)) (supportUnit i I) (kernel.condition _)
  have hS : S.ShortExact := by
    refine { exact := ShortComplex.exact_kernel _, mono_f := ?_, epi_g := ?_ }
    · dsimp [S]
      infer_instance
    · dsimp [S]
      infer_instance
  have e : S ≅ pointwiseSC (ambientSupport i) (𝟭 _) (ambientOpen i)
      (ambientSupportToId i) (idToAmbientOpen i) (support_open_zero i) I := by
    refine ShortComplex.isoMk ((supportSheafImage i).app I).symm (Iso.refl _) (Iso.refl _) ?_ ?_
    · simp [S, pointwiseSC, ambientSupportToId, supportInclusion]
    · simp [S, pointwiseSC]
  exact ShortComplex.shortExact_of_iso e hS

attribute [local instance] HasDerivedCategory.standard

/-- Canonical derived identification of ambient support with the exact closed direct
image of the derived support sheaf. -/
def supportDerivedImageIso :
    derivedAmbient (ambientSupport i) ≅
      (supportSheaf i).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
        (closedDirectImage i).mapDerivedCategory :=
  Functor.isoWhiskerRight (derivedCompIso (supportSheaf i) (closedDirectImage i)) _ ≪≫
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft _ (rightDerivedExactAmbientIso (closedDirectImage i))

/-- The right derived open term, canonically identified using exact restriction. -/
def openDerivedImageIso :
    derivedAmbient (ambientOpen i) ≅
      exactDerivedPlus (openRestriction i) ⋙ derivedAmbient (openDirectImage i) :=
  Functor.isoWhiskerRight (derivedCompIso (openRestriction i) (openDirectImage i)) _ ≪≫
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerRight (exactDerivedPlusIso (openRestriction i)) _

abbrev derivedClosedSupport :=
  (supportSheaf i).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    (closedDirectImage i).mapDerivedCategory

abbrev derivedOpenTerm :=
  exactDerivedPlus (openRestriction i) ⋙ derivedAmbient (openDirectImage i)

/-- The canonical first arrow of the closed-support derived localization triangle. -/
def derivedSupportInclusion : derivedClosedSupport i ⟶
    (DerivedCategory.Plus.ι : DerivedCategory.Plus (Sheaf X.smallEtaleTopology Ab.{u}) ⥤ _) :=
  (supportDerivedImageIso i).inv ≫ derivedAmbientMap (ambientSupportToId i) ≫
    rightDerivedIdAmbientIso.hom

/-- The canonical second arrow of the derived localization triangle. -/
def derivedOpenRestriction : (DerivedCategory.Plus.ι :
    DerivedCategory.Plus (Sheaf X.smallEtaleTopology Ab.{u}) ⥤ _) ⟶ derivedOpenTerm i :=
  rightDerivedIdAmbientIso.inv ≫ derivedAmbientMap (idToAmbientOpen i) ≫
    (openDerivedImageIso i).hom

/-- Stacks 59.79.4 (0A45), extended to every bounded-below object of the
native derived category. The first two arrows are the canonical derived
support inclusion and open restriction unit. -/
theorem derivedSupportLocalization (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology Ab.{u})) :
    ∃ δ : (derivedOpenTerm i).obj K ⟶ ((derivedClosedSupport i).obj K)⟦(1 : ℤ)⟧,
      Triangle.mk ((derivedSupportInclusion i).app K) ((derivedOpenRestriction i).app K) δ ∈
        distTriang (DerivedCategory (Sheaf X.smallEtaleTopology Ab.{u})) := by
  obtain ⟨δ, hδ⟩ := derived_distinguished_all (ambientSupport i) (𝟭 _) (ambientOpen i)
    (ambientSupportToId i) (idToAmbientOpen i) (support_open_zero i)
    (support_open_injective_shortExact i) K
  let eA := (supportDerivedImageIso i).app K
  let eB := (rightDerivedIdAmbientIso (C := Sheaf X.smallEtaleTopology Ab.{u})).app K
  let eE := (openDerivedImageIso i).app K
  let δ' := eE.inv ≫ δ ≫ eA.hom⟦(1 : ℤ)⟧'
  refine ⟨δ', isomorphic_distinguished _ hδ _ ?_⟩
  refine (Triangle.isoMk _ _ eA eB eE ?_ ?_ ?_).symm
  · simp [derivedSupportInclusion, eA, eB]
  · simp [derivedOpenRestriction, eB, eE]
  · simp [δ']


section SheafCohomology

variable {F : Sheaf X.smallEtaleTopology Ab.{u}} (I : InjectiveResolution F)

/-- The canonical short exact row of actual complexes computing the three terms
of the localization triangle on an injective resolution. -/
def resolutionSupportRow :=
  complexSC (ambientSupport i) (𝟭 _) (ambientOpen i)
    (ambientSupportToId i) (idToAmbientOpen i) (support_open_zero i) I.cocomplex

theorem resolutionSupportRow_shortExact : (resolutionSupportRow i I).ShortExact :=
  complexSC_shortExact (ambientSupport i) (𝟭 _) (ambientOpen i)
    (ambientSupportToId i) (idToAmbientOpen i) (support_open_zero i)
    (support_open_injective_shortExact i) _ I.injective

theorem resolutionMiddleHomologyZero (n : ℕ) :
    IsZero ((resolutionSupportRow i I).X₂.homology (n+1)) := by
  let e := (Functor.mapHomologicalComplexIdIso (Sheaf X.smallEtaleTopology Ab.{u})
    (.up ℕ)).app I.cocomplex
  have h := (CochainComplex.exactAt_succ_single_obj F n).isZero_homology
  let e' := asIso (HomologicalComplex.homologyMap I.ι (n+1))
  exact h.of_iso (homologyMapIso e (n+1) ≪≫ e'.symm)

abbrev openCohomologySheaf (n : ℕ) :=
  openRestriction i ⋙ (openDirectImage i).rightDerived n

abbrev ambientSupportedCohomologySheaf (n : ℕ) :=
  supportedCohomologySheaf i n ⋙ closedDirectImage i

/-- Exact restriction preserves injective resolutions, so the open term has
ordinary higher direct-image sheaves as its cohomology. -/
def openResolutionHomologyIso (n : ℕ) :
    (openCohomologySheaf i n).obj F ≅ (resolutionSupportRow i I).X₃.homology n :=
  (mapInjectiveResolution (openRestriction i) I).isoRightDerivedObj (openDirectImage i) n

/-- Exact closed direct image commutes with the homology computing the genuine
higher closed support sheaves. -/
def supportResolutionHomologyIso (n : ℕ) :
    (resolutionSupportRow i I).X₁.homology n ≅ (ambientSupportedCohomologySheaf i n).obj F := by
  let K := ((supportSheaf i).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let R := closedDirectImage i
  have e : (((R.mapHomologicalComplex (.up ℕ)).obj K).homology n) ≅ R.obj (K.homology n) :=
    (K.sc n).mapHomologyIso R
  exact e ≪≫ R.mapIso (I.isoRightDerivedObj (supportSheaf i) n).symm

/-- Positive higher open direct-image cohomology is isomorphic to closed
support cohomology shifted by one, through the connecting map. -/
def positiveSupportComparisonWithResolution (n : ℕ) :
    (openCohomologySheaf i (n+1)).obj F ≅ (ambientSupportedCohomologySheaf i (n+1+1)).obj F :=
  openResolutionHomologyIso i I (n+1) ≪≫
    (resolutionSupportRow_shortExact i I).δIso (n+1) (n+1+1) rfl
      (resolutionMiddleHomologyZero i I n) (resolutionMiddleHomologyZero i I (n+1)) ≪≫
    supportResolutionHomologyIso i I (n+1+1)

variable (F) in
/-- Stacks 59.79.4: the positive-degree comparison on actual derived sheaves. -/
def positiveSupportComparison (n : ℕ) :
    (openCohomologySheaf i (n+1)).obj F ≅ (ambientSupportedCohomologySheaf i (n+1+1)).obj F :=
  positiveSupportComparisonWithResolution i (injectiveResolution F) n

section GenericZero
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [EnoughInjectives C] {M : C} (J : InjectiveResolution M)
  (A : C ⥤ D) [A.Additive] [PreservesFiniteLimits A]

/-- Compute degree zero of a left exact functor via the canonical augmentation
to an injective resolution. -/
def resolutionZeroIso :
    A.obj M ≅ ((A.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).homology 0 :=
  asIso (J.toRightDerivedZero' A) ≪≫ CochainComplex.isoHomologyπ₀ _

variable {A} {B : C ⥤ D} [B.Additive] [PreservesFiniteLimits B]

omit [EnoughInjectives C] in
theorem resolutionZeroIso_natural (t : A ⟶ B) :
    t.app M ≫ (resolutionZeroIso J B).hom =
      (resolutionZeroIso J A).hom ≫
      homologyMap ((t.mapHomologicalComplex (.up ℕ)).app J.cocomplex) 0 := by
  let p := (t.mapHomologicalComplex (.up ℕ)).app J.cocomplex
  have h : t.app M ≫ J.toRightDerivedZero' B =
      J.toRightDerivedZero' A ≫ cyclesMap p 0 := by
    apply (cancel_mono (iCycles _ 0)).1
    simp only [Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles,
      cyclesMap_i, InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
    exact (t.naturality (J.ι.f 0)).symm
  change t.app M ≫ J.toRightDerivedZero' B ≫ homologyπ _ 0 =
    (J.toRightDerivedZero' A ≫ homologyπ _ 0) ≫ homologyMap p 0
  rw [← Category.assoc, h]
  simp only [Category.assoc, homologyπ_naturality]
end GenericZero

/-- In degree zero both maps on the resolution row are exactly the original
support inclusion and the restriction unit. -/
theorem resolutionSupportZeroMaps :
    (ambientSupportToId i).app F ≫ (resolutionZeroIso I (𝟭 _)).hom =
      (resolutionZeroIso I (ambientSupport i)).hom ≫ homologyMap (resolutionSupportRow i I).f 0 ∧
    (idToAmbientOpen i).app F ≫ (resolutionZeroIso I (ambientOpen i)).hom =
      (resolutionZeroIso I (𝟭 _)).hom ≫ homologyMap (resolutionSupportRow i I).g 0 :=
  ⟨resolutionZeroIso_natural I (ambientSupportToId i),
    resolutionZeroIso_natural I (idToAmbientOpen i)⟩

/-- The actual connecting map of the five-term support sequence. -/
def supportBoundaryWithResolution :
    (ambientOpen i).obj F ⟶ (ambientSupportedCohomologySheaf i 1).obj F :=
  (resolutionZeroIso I (ambientOpen i)).hom ≫
    (resolutionSupportRow_shortExact i I).δ 0 1 rfl ≫
    (supportResolutionHomologyIso i I 1).hom

variable (F) in
def supportBoundary :
    (ambientOpen i).obj F ⟶ (ambientSupportedCohomologySheaf i 1).obj F :=
  supportBoundaryWithResolution i (injectiveResolution F)

/-- The support inclusion, already a kernel, is a monomorphism. -/
theorem supportInclusion_mono :
    Mono ((ambientSupportToId i).app F) := by
  change Mono ((supportSheafImage i).hom.app F ≫ kernel.ι (supportUnit i F))
  infer_instance

/-- Exactness at the original sheaf. -/
theorem supportInclusion_exact :
    (pointwiseSC (ambientSupport i) (𝟭 _) (ambientOpen i)
      (ambientSupportToId i) (idToAmbientOpen i) (support_open_zero i) F).Exact := by
  let S := ShortComplex.mk (kernel.ι (supportUnit i F)) (supportUnit i F) (kernel.condition _)
  have e : S ≅ pointwiseSC (ambientSupport i) (𝟭 _) (ambientOpen i)
      (ambientSupportToId i) (idToAmbientOpen i) (support_open_zero i) F := by
    refine ShortComplex.isoMk ((supportSheafImage i).app F).symm (Iso.refl _) (Iso.refl _) ?_ ?_
    · simp [S, pointwiseSC, ambientSupportToId, supportInclusion]
    · simp [S, pointwiseSC]
  exact ShortComplex.exact_of_iso e (ShortComplex.exact_kernel _)

/-- The second composition of the five-term sequence vanishes. -/
theorem supportBoundaryWithResolution_zero :
    (idToAmbientOpen i).app F ≫ supportBoundaryWithResolution i I = 0 := by
  rw [supportBoundaryWithResolution, ← Category.assoc, (resolutionSupportZeroMaps i I).2,
    Category.assoc]
  simp

/-- Exactness at the underived open direct image. -/
theorem supportBoundaryWithResolution_exact :
    (ShortComplex.mk ((idToAmbientOpen i).app F) (supportBoundaryWithResolution i I)
      (supportBoundaryWithResolution_zero i I)).Exact := by
  let S := resolutionSupportRow i I
  let hS := resolutionSupportRow_shortExact i I
  let T := ShortComplex.mk (homologyMap S.g 0) (hS.δ 0 1 rfl) (hS.comp_δ 0 1 rfl)
  have e : ShortComplex.mk ((idToAmbientOpen i).app F) (supportBoundaryWithResolution i I)
      (supportBoundaryWithResolution_zero i I) ≅ T := by
    refine ShortComplex.isoMk (resolutionZeroIso I (𝟭 _))
      (resolutionZeroIso I (ambientOpen i)) (supportResolutionHomologyIso i I 1).symm ?_ ?_
    · exact (resolutionSupportZeroMaps i I).2.symm
    · simp [T, supportBoundaryWithResolution]
  exact ShortComplex.exact_of_iso e.symm (hS.homology_exact₃ 0 1 rfl)

/-- Surjectivity onto the first supported cohomology sheaf. -/
theorem supportBoundaryWithResolution_epi :
    Epi (supportBoundaryWithResolution i I) := by
  have : Epi ((resolutionSupportRow_shortExact i I).δ 0 1 rfl) :=
    (resolutionSupportRow_shortExact i I).epi_δ 0 1 rfl (resolutionMiddleHomologyZero i I 0)
  unfold supportBoundaryWithResolution
  infer_instance

variable (F) in
theorem supportBoundary_zero :
    (idToAmbientOpen i).app F ≫ supportBoundary i F = 0 :=
  supportBoundaryWithResolution_zero i (injectiveResolution F)

variable (F) in
/-- The entire five-term exact sequence in Stacks 59.79.4, with the actual
support inclusion, open restriction unit and connecting homomorphism. -/
theorem supportFiveTermExact :
    Mono ((ambientSupportToId i).app F) ∧
    (pointwiseSC (ambientSupport i) (𝟭 _) (ambientOpen i)
      (ambientSupportToId i) (idToAmbientOpen i) (support_open_zero i) F).Exact ∧
    (ShortComplex.mk ((idToAmbientOpen i).app F) (supportBoundary i F)
      (supportBoundary_zero i F)).Exact ∧ Epi (supportBoundary i F) :=
  ⟨supportInclusion_mono i, supportInclusion_exact i,
    supportBoundaryWithResolution_exact i (injectiveResolution F),
    supportBoundaryWithResolution_epi i (injectiveResolution F)⟩

section Naturality
variable {G : Sheaf X.smallEtaleTopology Ab.{u}} (J : InjectiveResolution G)
  (f : F ⟶ G) (φ : I.cocomplex ⟶ J.cocomplex)
  (hφ : I.ι ≫ φ = (CochainComplex.single₀ _).map f ≫ J.ι)

def resolutionSupportRowMap : resolutionSupportRow i I ⟶ resolutionSupportRow i J :=
  ShortComplex.homMk ((ambientSupport i).mapHomologicalComplex _ |>.map φ)
    (((𝟭 _ : Sheaf X.smallEtaleTopology Ab.{u} ⥤ _).mapHomologicalComplex _).map φ)
    (((ambientOpen i).mapHomologicalComplex _).map φ)
    (((ambientSupportToId i).mapHomologicalComplex _).naturality φ)
    (((idToAmbientOpen i).mapHomologicalComplex _).naturality φ)

include hφ in
theorem openResolutionHomologyIso_natural (n : ℕ) :
    (openCohomologySheaf i n).map f ≫ (openResolutionHomologyIso i J n).hom =
      (openResolutionHomologyIso i I n).hom ≫
        homologyMap (resolutionSupportRowMap i I J φ).τ₃ n := by
  exact InjectiveResolution.isoRightDerivedObj_hom_naturality
    ((openRestriction i).map f) (mapInjectiveResolution (openRestriction i) I)
    (mapInjectiveResolution (openRestriction i) J) ((openRestriction i).mapHomologicalComplex _ |>.map φ)
    (mapInjectiveResolution_commutes_zero (openRestriction i) I J f φ hφ) (openDirectImage i) n

include hφ in
theorem supportResolutionHomologyIso_natural (n : ℕ) :
    homologyMap (resolutionSupportRowMap i I J φ).τ₁ n ≫ (supportResolutionHomologyIso i J n).hom =
      (supportResolutionHomologyIso i I n).hom ≫ (ambientSupportedCohomologySheaf i n).map f := by
  let K := ((supportSheaf i).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let L := ((supportSheaf i).mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let k := ((supportSheaf i).mapHomologicalComplex (.up ℕ)).map φ
  let R := closedDirectImage i
  have a := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ (.up ℕ) n).map k) R
  change homologyMap ((R.mapHomologicalComplex (.up ℕ)).map k) n ≫ ((L.sc n).mapHomologyIso R).hom =
    ((K.sc n).mapHomologyIso R).hom ≫ R.map (homologyMap k n) at a
  have h0 : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 :=
    congrArg (fun z => z.f 0) hφ |>.trans (by simp)
  have b := InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ h0 (supportSheaf i) n
  change (I.isoRightDerivedObj (supportSheaf i) n).inv ≫ (supportedCohomologySheaf i n).map f =
    homologyMap k n ≫ (J.isoRightDerivedObj (supportSheaf i) n).inv at b
  change homologyMap ((R.mapHomologicalComplex (.up ℕ)).map k) n ≫
      ((L.sc n).mapHomologyIso R).hom ≫ R.map (J.isoRightDerivedObj (supportSheaf i) n).inv =
    (((K.sc n).mapHomologyIso R).hom ≫ R.map (I.isoRightDerivedObj (supportSheaf i) n).inv) ≫
      R.map ((supportedCohomologySheaf i n).map f)
  rw [reassoc_of% a, Category.assoc, ← R.map_comp, ← R.map_comp, b]

include hφ in
theorem ambientOpenZero_natural :
    (ambientOpen i).map f ≫ (resolutionZeroIso J (ambientOpen i)).hom =
      (resolutionZeroIso I (ambientOpen i)).hom ≫ homologyMap (resolutionSupportRowMap i I J φ).τ₃ 0 := by
  have h0 : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 :=
    congrArg (fun z => z.f 0) hφ |>.trans (by simp)
  have h := InjectiveResolution.toRightDerivedZero'_naturality f I J φ h0 (ambientOpen i)
  change (ambientOpen i).map f ≫ J.toRightDerivedZero' (ambientOpen i) ≫ homologyπ _ 0 =
    (I.toRightDerivedZero' (ambientOpen i) ≫ homologyπ _ 0) ≫
      homologyMap ((ambientOpen i).mapHomologicalComplex _ |>.map φ) 0
  rw [← Category.assoc, h]
  simp only [Category.assoc, homologyπ_naturality]

include hφ in
theorem positiveSupportComparisonWithResolution_natural (n : ℕ) :
    (openCohomologySheaf i (n+1)).map f ≫ (positiveSupportComparisonWithResolution i J n).hom =
      (positiveSupportComparisonWithResolution i I n).hom ≫
        (ambientSupportedCohomologySheaf i (n+1+1)).map f := by
  simp only [positiveSupportComparisonWithResolution, Iso.trans_hom, ShortComplex.ShortExact.δIso,
    asIso_hom, Category.assoc]
  erw [reassoc_of% openResolutionHomologyIso_natural i I J f φ hφ (n+1),
    ← reassoc_of% HomologySequence.δ_naturality (resolutionSupportRowMap i I J φ)
      (resolutionSupportRow_shortExact i I) (resolutionSupportRow_shortExact i J) (n+1) (n+1+1) rfl,
    supportResolutionHomologyIso_natural i I J f φ hφ (n+1+1)]

include hφ in
theorem supportBoundaryWithResolution_natural :
    (ambientOpen i).map f ≫ supportBoundaryWithResolution i J =
      supportBoundaryWithResolution i I ≫ (ambientSupportedCohomologySheaf i 1).map f := by
  simp only [supportBoundaryWithResolution, Category.assoc]
  erw [reassoc_of% ambientOpenZero_natural i I J f φ hφ,
    ← reassoc_of% HomologySequence.δ_naturality (resolutionSupportRowMap i I J φ)
      (resolutionSupportRow_shortExact i I) (resolutionSupportRow_shortExact i J) 0 1 rfl,
    supportResolutionHomologyIso_natural i I J f φ hφ 1]

end Naturality

/-- The positive-degree comparison is independent of the injective resolution. -/
theorem positiveSupportComparison_independent (J : InjectiveResolution F) (n : ℕ) :
    positiveSupportComparisonWithResolution i I n = positiveSupportComparisonWithResolution i J n := by
  apply Iso.ext
  have h := positiveSupportComparisonWithResolution_natural i I J (𝟙 F) (InjectiveResolution.desc (𝟙 F) J I)
      (InjectiveResolution.desc_commutes (𝟙 F) J I) n
  rw [(openCohomologySheaf i (n+1)).map_id F, (ambientSupportedCohomologySheaf i (n+1+1)).map_id F,
    Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- The connecting map is independent of the injective resolution. -/
theorem supportBoundary_independent (J : InjectiveResolution F) :
    supportBoundaryWithResolution i I = supportBoundaryWithResolution i J := by
  have h := supportBoundaryWithResolution_natural i I J (𝟙 F) (InjectiveResolution.desc (𝟙 F) J I)
      (InjectiveResolution.desc_commutes (𝟙 F) J I)
  rw [(ambientOpen i).map_id F, (ambientSupportedCohomologySheaf i 1).map_id F,
    Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- The canonical all-positive-degree natural isomorphism of higher direct
image sheaves with higher supported sheaves (Stacks 59.79.4). -/
def positiveSupportComparisonNatIso (n : ℕ) :
    openCohomologySheaf i (n+1) ≅ ambientSupportedCohomologySheaf i (n+1+1) :=
  NatIso.ofComponents (fun F => positiveSupportComparison i F n) (fun f =>
    positiveSupportComparisonWithResolution_natural i (injectiveResolution _) (injectiveResolution _)
      f (InjectiveResolution.desc f _ _) (InjectiveResolution.desc_commutes f _ _) n)

/-- The natural connecting map of the five-term exact sequence. -/
def supportBoundaryNatTrans : ambientOpen i ⟶ ambientSupportedCohomologySheaf i 1 where
  app F := supportBoundary i F
  naturality {F G} f := by
    let P := injectiveResolution F
    let Q := injectiveResolution G
    change (ambientOpen i).map f ≫ supportBoundaryWithResolution i Q =
      supportBoundaryWithResolution i P ≫ (ambientSupportedCohomologySheaf i 1).map f
    exact supportBoundaryWithResolution_natural i P Q f (InjectiveResolution.desc f Q P)
      (InjectiveResolution.desc_commutes f Q P)

end SheafCohomology

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDerivedLocalization

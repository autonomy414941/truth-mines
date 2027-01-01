module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDerivedLocalization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
/-!
# Global derived localization and cohomology with closed support

The genuine global support functor and ordinary sections on a scheme
and on its open complement yield the global distinguished triangle
and long exact cohomology sequence of Stacks Section 59.79 (09XP).
All sheaf coefficients are allowed. The total-derived construction
is on the native bounded-below derived categories.
-/
@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite HomologicalComplex Pretriangulated
open DerivedCategory
open TruthMines.Core.CategoryTheory.DerivedLocalization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDerivedLocalization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

instance globalSectionsAdditive (T : Scheme.{u}) : (globalSections T).Additive :=
  ⟨by intros; rfl⟩

/-- The actual sections on the open complement, regarded as a functor on
abelian étale sheaves of the ambient scheme. -/
abbrev globalOpenSections := openRestriction i ⋙ globalSections (openComplement i).toScheme

def globalOpenSectionsIso : ambientOpen i ⋙ globalSections X ≅ globalOpenSections i :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (directImageSectionsIso (openComplement i).ι)

/-- The actual restriction on global sections, obtained from the open
restriction/direct-image unit and the canonical sections comparison. -/
def globalRestrict : globalSections X ⟶ globalOpenSections i :=
  (Functor.leftUnitor _).inv ≫ Functor.whiskerRight (idToAmbientOpen i) _ ≫
    (globalOpenSectionsIso i).hom

theorem globalRestrict_app (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (globalRestrict i).app F = (globalSections X).map (supportUnit i F) ≫
      (globalOpenSectionsIso i).hom.app F := by
  simp [globalRestrict, idToAmbientOpen]

theorem globalSupport_open_zero :
    supportGlobalInclusion i ≫ globalRestrict i = 0 := by
  ext F : 2
  change (supportGlobalInclusion i).app F ≫ (globalRestrict i).app F = 0
  rw [globalRestrict_app]
  change (globalSections X).map (kernel.ι (supportUnit i F)) ≫
    (globalSections X).map (supportUnit i F) ≫ (globalOpenSectionsIso i).hom.app F = 0
  rw [← Functor.map_comp_assoc, kernel.condition, Functor.map_zero, zero_comp]

/-- On injective sheaves, supported global sections, all global sections
and sections on the complement form a short exact sequence. -/
theorem globalSupport_injective_shortExact (I : Sheaf X.smallEtaleTopology Ab.{u}) (hI : Injective I) :
    (pointwiseSC (supportedGlobalSections i) (globalSections X) (globalOpenSections i)
      (supportGlobalInclusion i) (globalRestrict i) (globalSupport_open_zero i) I).ShortExact := by
  let Γ := globalSections X
  let u := supportUnit i I
  let S := ShortComplex.mk (Γ.map (kernel.ι u)) (Γ.map u)
    (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero])
  have hK : IsLimit (KernelFork.ofι S.f S.zero) :=
    KernelFork.mapIsLimit _ (kernelIsKernel u) Γ
  have hS : S.ShortExact := by
    refine { exact := ShortComplex.exact_of_f_is_kernel _ hK, mono_f := ?_, epi_g := ?_ }
    · exact mono_of_isLimit_fork hK
    · obtain ⟨t,ht⟩ := liftToInjective i (F := (ambientOpen i).obj I) (I := I) (𝟙 _)
      have hΓ : Γ.map t ≫ Γ.map u = 𝟙 _ := by
        rw [← Γ.map_comp, ht, Γ.map_id]
      change Epi (Γ.map u)
      exact ⟨fun f g w => by
        have h := congrArg (fun z => Γ.map t ≫ z) w
        simpa only [← Category.assoc, hΓ, Category.id_comp] using h⟩
  have e : S ≅ pointwiseSC (supportedGlobalSections i) (globalSections X) (globalOpenSections i)
      (supportGlobalInclusion i) (globalRestrict i) (globalSupport_open_zero i) I := by
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) ((globalOpenSectionsIso i).app I) ?_ ?_
    · change 𝟙 _ ≫ Γ.map (kernel.ι u) = Γ.map (kernel.ι u) ≫ 𝟙 _
      simp
    · change 𝟙 _ ≫ (globalRestrict i).app I = Γ.map u ≫ (globalOpenSectionsIso i).hom.app I
      rw [globalRestrict_app, Category.id_comp]
  exact ShortComplex.shortExact_of_iso e hS

attribute [local instance] HasDerivedCategory.standard

/-- The canonical derived comparison identifies the global open term with
derived sections on the open scheme after ordinary exact restriction. -/
def derivedGlobalOpenIso :
    derivedAmbient (globalOpenSections i) ≅
      exactDerivedPlus (openRestriction i) ⋙ derivedAmbient (globalSections (openComplement i).toScheme) :=
  Functor.isoWhiskerRight (derivedCompIso (openRestriction i) (globalSections (openComplement i).toScheme)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerRight (exactDerivedPlusIso (openRestriction i)) _

abbrev derivedGlobalOpen :=
  exactDerivedPlus (openRestriction i) ⋙ derivedAmbient (globalSections (openComplement i).toScheme)

/-- Native derived global restriction map. -/
def derivedGlobalRestrict : derivedAmbient (globalSections X) ⟶ derivedGlobalOpen i :=
  derivedAmbientMap (globalRestrict i) ≫ (derivedGlobalOpenIso i).hom

/-- The global distinguished triangle for every bounded-below object K:
RΓ_Z(X,K) → RΓ(X,K) → RΓ(U,j^* K) → RΓ_Z(X,K)[1]. -/
theorem globalSupportLocalization (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology Ab.{u})) :
    ∃ δ : (derivedGlobalOpen i).obj K ⟶ ((derivedAmbient (supportedGlobalSections i)).obj K)⟦(1 : ℤ)⟧,
      Triangle.mk ((derivedAmbientMap (supportGlobalInclusion i)).app K)
        ((derivedGlobalRestrict i).app K) δ ∈ distTriang (DerivedCategory Ab.{u}) := by
  obtain ⟨δ,hδ⟩ := derived_distinguished_all (supportedGlobalSections i) (globalSections X) (globalOpenSections i)
    (supportGlobalInclusion i) (globalRestrict i) (globalSupport_open_zero i)
    (globalSupport_injective_shortExact i) K
  let e := (derivedGlobalOpenIso i).app K
  let T := Triangle.mk ((derivedAmbientMap (supportGlobalInclusion i)).app K)
    ((derivedAmbientMap (globalRestrict i)).app K) δ
  let T' := Triangle.mk ((derivedAmbientMap (supportGlobalInclusion i)).app K)
    ((derivedGlobalRestrict i).app K) (e.inv ≫ δ)
  have he : T ≅ T' := by
    refine Triangle.isoMk T T'
      (Iso.refl ((derivedAmbient (supportedGlobalSections i)).obj K))
      (Iso.refl ((derivedAmbient (globalSections X)).obj K)) e ?_ ?_ ?_
    · simp [T, T']
    · simp [T, T', derivedGlobalRestrict, e]
    · simp [T, T', e]
  exact ⟨e.inv ≫ δ, isomorphic_distinguished T hδ T' he.symm⟩

section Cohomology
variable {F : Sheaf X.smallEtaleTopology Ab.{u}} (I : InjectiveResolution F)

/-- The actual short exact sequence of complexes of abelian groups computing
global supported, ordinary and open-complement cohomology. -/
def globalSupportRow :=
  complexSC (supportedGlobalSections i) (globalSections X) (globalOpenSections i)
    (supportGlobalInclusion i) (globalRestrict i) (globalSupport_open_zero i) I.cocomplex

theorem globalSupportRow_shortExact : (globalSupportRow i I).ShortExact :=
  complexSC_shortExact (supportedGlobalSections i) (globalSections X) (globalOpenSections i)
    (supportGlobalInclusion i) (globalRestrict i) (globalSupport_open_zero i)
    (globalSupport_injective_shortExact i) _ I.injective

/-- The left group is the native right-derived support group. -/
def globalSupportHomologyIso (n : ℕ) :
    (globalSupportRow i I).X₁.homology n ≅ (supportedGlobalCohomology i n).obj F :=
  (I.isoRightDerivedObj (supportedGlobalSections i) n).symm

/-- The middle group is actual ordinary small-étale cohomology. -/
def globalOrdinaryHomologyIso (n : ℕ) :
    (globalSupportRow i I).X₂.homology n ≅ AddCommGrpCat.of (Sheaf.H F n) :=
  injectiveResolutionSectionsHIso I (isTerminalEtale X) n

/-- The open group is actual small-étale cohomology on U, because restriction
preserves injective resolutions. -/
def globalOpenHomologyIso (n : ℕ) :
    (globalSupportRow i I).X₃.homology n ≅
      AddCommGrpCat.of (Sheaf.H ((openRestriction i).obj F) n) :=
  injectiveResolutionSectionsHIso (mapInjectiveResolution (openRestriction i) I)
    (isTerminalEtale (openComplement i).toScheme) n

def supportCohomologyInclusionWithResolution (n : ℕ) :
    (supportedGlobalCohomology i n).obj F ⟶ AddCommGrpCat.of (Sheaf.H F n) :=
  (globalSupportHomologyIso i I n).inv ≫ homologyMap (globalSupportRow i I).f n ≫
    (globalOrdinaryHomologyIso i I n).hom

def globalRestrictionWithResolution (n : ℕ) :
    AddCommGrpCat.of (Sheaf.H F n) ⟶ AddCommGrpCat.of (Sheaf.H ((openRestriction i).obj F) n) :=
  (globalOrdinaryHomologyIso i I n).inv ≫ homologyMap (globalSupportRow i I).g n ≫
    (globalOpenHomologyIso i I n).hom

def globalSupportBoundaryWithResolution (n : ℕ) :
    AddCommGrpCat.of (Sheaf.H ((openRestriction i).obj F) n) ⟶ (supportedGlobalCohomology i (n+1)).obj F :=
  (globalOpenHomologyIso i I n).inv ≫ (globalSupportRow_shortExact i I).δ n (n+1) rfl ≫
    (globalSupportHomologyIso i I (n+1)).hom

/-- A five-arrow segment of the genuine global support exact sequence. -/
def globalSupportSequenceWithResolution (n : ℕ) : ComposableArrows Ab.{u} 5 :=
  ComposableArrows.mk₅ (supportCohomologyInclusionWithResolution i I n)
    (globalRestrictionWithResolution i I n) (globalSupportBoundaryWithResolution i I n)
    (supportCohomologyInclusionWithResolution i I (n+1))
    (globalRestrictionWithResolution i I (n+1))

def globalSupportSequenceIso (n : ℕ) :
    HomologySequence.composableArrows₅ (globalSupportRow_shortExact i I) n (n+1) rfl ≅
      globalSupportSequenceWithResolution i I n := by
  refine ComposableArrows.isoMk₅
    (f := HomologySequence.composableArrows₅ (globalSupportRow_shortExact i I) n (n+1) rfl)
    (g := globalSupportSequenceWithResolution i I n)
    (globalSupportHomologyIso i I n) (globalOrdinaryHomologyIso i I n) (globalOpenHomologyIso i I n)
    (globalSupportHomologyIso i I (n+1)) (globalOrdinaryHomologyIso i I (n+1))
    (globalOpenHomologyIso i I (n+1)) ?_ ?_ ?_ ?_ ?_
  · simp [globalSupportSequenceWithResolution, supportCohomologyInclusionWithResolution]
  · simp [globalSupportSequenceWithResolution, globalRestrictionWithResolution]
  · simp [globalSupportSequenceWithResolution, globalSupportBoundaryWithResolution]
  · simp [globalSupportSequenceWithResolution, supportCohomologyInclusionWithResolution]
  · simp [globalSupportSequenceWithResolution, globalRestrictionWithResolution]

theorem globalSupportSequenceWithResolution_exact (n : ℕ) :
    (globalSupportSequenceWithResolution i I n).Exact :=
  ComposableArrows.exact_of_iso (globalSupportSequenceIso i I n)
    (HomologySequence.composableArrows₅_exact (globalSupportRow_shortExact i I) n (n+1) rfl)

variable (F) in
/-- The full global localization long exact sequence, in every degree. -/
def globalSupportSequence (n : ℕ) : ComposableArrows Ab.{u} 5 :=
  globalSupportSequenceWithResolution i (injectiveResolution F) n

variable (F) in
theorem globalSupportSequence_exact (n : ℕ) : (globalSupportSequence i F n).Exact :=
  globalSupportSequenceWithResolution_exact i (injectiveResolution F) n

/-- The initial inclusion in degree zero is monomorphic. -/
theorem supportCohomologyInclusionZero_mono :
    Mono (supportCohomologyInclusionWithResolution i I 0) := by
  let S := globalSupportRow i I
  have := (globalSupportRow_shortExact i I).mono_f
  have h : Mono (homologyMap S.f 0) := by
    have : Mono S.f := (globalSupportRow_shortExact i I).mono_f
    apply mono_homologyMap_of_mono_of_not_rel
    intro k
    simp
  unfold supportCohomologyInclusionWithResolution
  exact mono_comp _ _

section Naturality
variable {G : Sheaf X.smallEtaleTopology Ab.{u}} (J : InjectiveResolution G)
  (f : F ⟶ G) (φ : I.cocomplex ⟶ J.cocomplex)
  (hφ : I.ι ≫ φ = (CochainComplex.single₀ _).map f ≫ J.ι)

/-- The morphism between support rows induced by an actual resolution map. -/
def globalSupportRowMap : globalSupportRow i I ⟶ globalSupportRow i J :=
  ShortComplex.homMk (((supportedGlobalSections i).mapHomologicalComplex _).map φ)
    (((globalSections X).mapHomologicalComplex _).map φ)
    (((globalOpenSections i).mapHomologicalComplex _).map φ)
    (((supportGlobalInclusion i).mapHomologicalComplex _).naturality φ)
    (((globalRestrict i).mapHomologicalComplex _).naturality φ)

include hφ in
theorem globalSupportHomologyIso_natural (n : ℕ) :
    homologyMap (globalSupportRowMap i I J φ).τ₁ n ≫ (globalSupportHomologyIso i J n).hom =
      (globalSupportHomologyIso i I n).hom ≫ (supportedGlobalCohomology i n).map f := by
  have h0 : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 :=
    congrArg (fun z => z.f 0) hφ |>.trans (by simp)
  exact (InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ h0
    (supportedGlobalSections i) n).symm

include hφ in
theorem globalOrdinaryHomologyIso_natural (n : ℕ) :
    homologyMap (globalSupportRowMap i I J φ).τ₂ n ≫ (globalOrdinaryHomologyIso i J n).hom =
      (globalOrdinaryHomologyIso i I n).hom ≫ (Sheaf.functorH X.smallEtaleTopology n).map f := by
  have h0 : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 :=
    congrArg (fun z => z.f 0) hφ |>.trans (by simp)
  exact injectiveResolutionSectionsHIso_natural I J (isTerminalEtale X) f φ h0 n

include hφ in
theorem globalOpenHomologyIso_natural (n : ℕ) :
    homologyMap (globalSupportRowMap i I J φ).τ₃ n ≫ (globalOpenHomologyIso i J n).hom =
      (globalOpenHomologyIso i I n).hom ≫
        (Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n).map ((openRestriction i).map f) := by
  exact injectiveResolutionSectionsHIso_natural
    (mapInjectiveResolution (openRestriction i) I) (mapInjectiveResolution (openRestriction i) J)
    (isTerminalEtale (openComplement i).toScheme) ((openRestriction i).map f)
    (((openRestriction i).mapHomologicalComplex _).map φ)
    (mapInjectiveResolution_commutes_zero (openRestriction i) I J f φ hφ) n

private theorem inv_natural {A B C D : Ab.{u}} (e₁ : A ≅ B) (e₂ : C ≅ D) (g : A ⟶ C) (h : B ⟶ D)
    (w : g ≫ e₂.hom = e₁.hom ≫ h) :
    h ≫ e₂.inv = e₁.inv ≫ g := by
  apply (cancel_mono e₂.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, w, Iso.inv_hom_id_assoc]

include hφ in
theorem supportCohomologyInclusionWithResolution_natural (n : ℕ) :
    (supportedGlobalCohomology i n).map f ≫ supportCohomologyInclusionWithResolution i J n =
      supportCohomologyInclusionWithResolution i I n ≫ (Sheaf.functorH X.smallEtaleTopology n).map f := by
  let k := globalSupportRowMap i I J φ
  have h₁ := inv_natural _ _ _ _ (globalSupportHomologyIso_natural i I J f φ hφ n)
  have h₂ : homologyMap k.τ₁ n ≫ homologyMap (globalSupportRow i J).f n =
      homologyMap (globalSupportRow i I).f n ≫ homologyMap k.τ₂ n := by
    rw [← homologyMap_comp, ← homologyMap_comp, k.comm₁₂]
  simp only [supportCohomologyInclusionWithResolution, Category.assoc]
  erw [reassoc_of% h₁, reassoc_of% h₂, globalOrdinaryHomologyIso_natural i I J f φ hφ n]

include hφ in
theorem globalRestrictionWithResolution_natural (n : ℕ) :
    (Sheaf.functorH X.smallEtaleTopology n).map f ≫ globalRestrictionWithResolution i J n =
      globalRestrictionWithResolution i I n ≫
        (Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n).map ((openRestriction i).map f) := by
  let k := globalSupportRowMap i I J φ
  have h₁ := inv_natural _ _ _ _ (globalOrdinaryHomologyIso_natural i I J f φ hφ n)
  have h₂ : homologyMap k.τ₂ n ≫ homologyMap (globalSupportRow i J).g n =
      homologyMap (globalSupportRow i I).g n ≫ homologyMap k.τ₃ n := by
    rw [← homologyMap_comp, ← homologyMap_comp, k.comm₂₃]
  simp only [globalRestrictionWithResolution, Category.assoc]
  erw [reassoc_of% h₁, reassoc_of% h₂, globalOpenHomologyIso_natural i I J f φ hφ n]

include hφ in
theorem globalSupportBoundaryWithResolution_natural (n : ℕ) :
    (Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n).map ((openRestriction i).map f) ≫
      globalSupportBoundaryWithResolution i J n =
      globalSupportBoundaryWithResolution i I n ≫ (supportedGlobalCohomology i (n+1)).map f := by
  have h₁ := inv_natural _ _ _ _ (globalOpenHomologyIso_natural i I J f φ hφ n)
  simp only [globalSupportBoundaryWithResolution, Category.assoc]
  erw [reassoc_of% h₁, ← reassoc_of% HomologySequence.δ_naturality (globalSupportRowMap i I J φ)
    (globalSupportRow_shortExact i I) (globalSupportRow_shortExact i J) n (n+1) rfl,
    globalSupportHomologyIso_natural i I J f φ hφ (n+1)]

end Naturality

/-- The supported-global inclusion, restriction and connecting maps are
independent of the resolution used to compute them. -/
theorem globalSupportMaps_independent (J : InjectiveResolution F) (n : ℕ) :
    supportCohomologyInclusionWithResolution i I n = supportCohomologyInclusionWithResolution i J n ∧
      globalRestrictionWithResolution i I n = globalRestrictionWithResolution i J n ∧
      globalSupportBoundaryWithResolution i I n = globalSupportBoundaryWithResolution i J n := by
  let f := 𝟙 F
  let k := InjectiveResolution.desc f J I
  have hk := InjectiveResolution.desc_commutes f J I
  have h₁ := supportCohomologyInclusionWithResolution_natural i I J f k hk n
  have h₂ := globalRestrictionWithResolution_natural i I J f k hk n
  have h₃ := globalSupportBoundaryWithResolution_natural i I J f k hk n
  dsimp only [f] at h₁ h₂ h₃
  erw [(supportedGlobalCohomology i n).map_id F, (Sheaf.functorH X.smallEtaleTopology n).map_id F,
    Category.id_comp, Category.comp_id] at h₁
  erw [(Sheaf.functorH X.smallEtaleTopology n).map_id F, (openRestriction i).map_id F,
    (Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n).map_id _, Category.id_comp,
    Category.comp_id] at h₂
  erw [(openRestriction i).map_id F,
    (Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n).map_id _,
    (supportedGlobalCohomology i (n+1)).map_id F, Category.id_comp, Category.comp_id] at h₃
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

/-- Natural cohomology inclusion of supported groups. -/
def globalSupportInclusionNatTrans (n : ℕ) :
    supportedGlobalCohomology i n ⟶ Sheaf.functorH X.smallEtaleTopology n where
  app F := supportCohomologyInclusionWithResolution i (injectiveResolution F) n
  naturality {F G} f := by
    let I := injectiveResolution F
    let J := injectiveResolution G
    change (supportedGlobalCohomology i n).map f ≫ supportCohomologyInclusionWithResolution i J n =
      supportCohomologyInclusionWithResolution i I n ≫ (Sheaf.functorH X.smallEtaleTopology n).map f
    exact supportCohomologyInclusionWithResolution_natural i I J f
      (InjectiveResolution.desc f J I) (InjectiveResolution.desc_commutes f J I) n

/-- Natural restriction to the actual open-complement cohomology. -/
def globalRestrictionNatTrans (n : ℕ) :
    Sheaf.functorH X.smallEtaleTopology n ⟶
      openRestriction i ⋙ Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n where
  app F := globalRestrictionWithResolution i (injectiveResolution F) n
  naturality {F G} f := by
    let I := injectiveResolution F
    let J := injectiveResolution G
    change (Sheaf.functorH X.smallEtaleTopology n).map f ≫ globalRestrictionWithResolution i J n =
      globalRestrictionWithResolution i I n ≫
        (Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n).map ((openRestriction i).map f)
    exact globalRestrictionWithResolution_natural i I J f
      (InjectiveResolution.desc f J I) (InjectiveResolution.desc_commutes f J I) n

/-- The connecting morphism in the global support sequence, natural in all
abelian sheaf coefficients. -/
def globalSupportBoundaryNatTrans (n : ℕ) :
    openRestriction i ⋙ Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n ⟶
      supportedGlobalCohomology i (n+1) where
  app F := globalSupportBoundaryWithResolution i (injectiveResolution F) n
  naturality {F G} f := by
    let I := injectiveResolution F
    let J := injectiveResolution G
    change (Sheaf.functorH (openComplement i).toScheme.smallEtaleTopology n).map ((openRestriction i).map f) ≫
      globalSupportBoundaryWithResolution i J n =
      globalSupportBoundaryWithResolution i I n ≫ (supportedGlobalCohomology i (n+1)).map f
    exact globalSupportBoundaryWithResolution_natural i I J f
      (InjectiveResolution.desc f J I) (InjectiveResolution.desc_commutes f J I) n

end Cohomology
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportLocalization

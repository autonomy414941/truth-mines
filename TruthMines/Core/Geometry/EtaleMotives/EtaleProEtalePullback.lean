module
public import TruthMines.Core.Geometry.EtaleMotives.ProEtalePullback
public import TruthMines.Core.Geometry.EtaleMotives.ProEtaleRoots
public import TruthMines.Core.Geometry.EtaleMotives.KummerSheaf
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import TruthMines.Core.Geometry.EtaleMotives.AdicExtTransport
public import TruthMines.Core.Geometry.EtaleMotives.ProEtaleConstantPullback
public import TruthMines.Core.Geometry.EtaleMotives.ProEtaleKummerConnecting
/-!
# Genuine étale to pro-étale inverse image and finite Kummer comparison

The inclusion of actual étale objects into the weakly étale site defines
the inverse/direct-image adjunction. The inverse image is exact, preceded
by the necessary coefficient universe change. The canonical integral
constant-generator comparison is an isomorphism. Transport of native
Ext cohomology commutes with the whole finite Kummer connecting sequence.

Reference: Bhatt--Scholze, The pro-étale topology for schemes, §5.1.
-/

@[expose] public section
open CategoryTheory Limits Opposite MorphismProperty AlgebraicGeometry
open CategoryTheory.Functor TruthMines.Core.Geometry.EtaleMotives Abelian
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.Geometry.EtaleMotives.EtaleProEtaleComparison

variable (X : Scheme.{u})
def incl : X.Etale ⥤ X.ProEt :=
  MorphismProperty.Over.changeProp X (P := @Etale) (P' := @WeaklyEtale)
    (Q := ⊤) (Q' := ⊤) (fun _ _ f _ => inferInstanceAs (WeaklyEtale f)) le_rfl

instance incl_preservesFiniteLimits : PreservesFiniteLimits (incl X) := by
  have : PreservesFiniteLimits (incl X ⋙ Scheme.ProEt.forget X) :=
    inferInstanceAs (PreservesFiniteLimits (Scheme.Etale.forget X))
  exact preservesFiniteLimits_of_reflects_of_preserves (incl X) (Scheme.ProEt.forget X)

instance incl_flat : RepresentablyFlat (incl X) := flat_of_preservesFiniteLimits _

instance incl_continuous : (incl X).IsContinuous X.smallEtaleTopology (Scheme.ProEt.topology X) := by
  rw [Functor.isContinuous_iff_coverPreserving]
  constructor
  intro U S hS
  have htop : Scheme.ProEt.topology X = (Scheme.ProEt.forget X).restrictedTopology (Scheme.proetaleTopology.over X) :=
    MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology _
      Scheme.proetalePrecoverage_le_precoverage_weaklyEtale
  rw [htop,Functor.mem_restrictedTopology_iff,← Sieve.functorPushforward_comp]
  change S.functorPushforward (Scheme.Etale.forget X) ∈
    Scheme.proetaleTopology.over X ((Scheme.Etale.forget X).obj U)
  change S ∈ (Scheme.Etale.forget X).restrictedTopology (Scheme.etaleTopology.over X) U at hS
  haveI : (Scheme.Etale.forget X).LocallyCoverDense (Scheme.etaleTopology.over X) :=
    inferInstanceAs ((MorphismProperty.Over.forget @Etale ⊤ X).LocallyCoverDense
      (X.overGrothendieckTopology @Etale))
  rw [Functor.mem_restrictedTopology_iff] at hS
  rw [GrothendieckTopology.mem_over_iff] at hS ⊢
  exact Scheme.etaleTopology_le_proetaleTopology _ hS

abbrev liftEtale : Sheaf X.smallEtaleTopology Ab.{u} ⥤ Sheaf X.smallEtaleTopology Ab.{u+1} :=
  sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u+1}

instance liftEtale_finiteLimits : PreservesFiniteLimits (liftEtale X) := by
  have : PreservesFiniteLimits (liftEtale X ⋙ sheafToPresheaf X.smallEtaleTopology Ab.{u+1}) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
      (Functor.whiskeringRight X.Etaleᵒᵖ Ab.{u} Ab.{u+1}).obj AddCommGrpCat.uliftFunctor.{u+1}))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf X.smallEtaleTopology Ab.{u+1})

instance liftEtale_additive : (liftEtale X).Additive :=
  Functor.additive_of_preserves_binary_products _

instance liftEtaleEpi : (liftEtale X).PreservesEpimorphisms where
  preserves {F G} f := by
    intro hf
    haveI := (Sheaf.isLocallySurjective_iff_epi' Ab.{u} f).2 (inferInstanceAs (Epi f))
    apply (Sheaf.isLocallySurjective_iff_epi' Ab.{u+1} ((liftEtale X).map f)).1
    constructor
    intro U s
    apply GrothendieckTopology.superset_covering _ _
      (Presheaf.imageSieve_mem X.smallEtaleTopology f.hom (s := s.down))
    intro V g hf
    obtain ⟨t,ht⟩ := hf
    exact ⟨ULift.up t,congrArg ULift.up ht⟩

instance liftEtale_finiteColimits : PreservesFiniteColimits (liftEtale X) := by
  haveI : (liftEtale X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

abbrev upperInv : Sheaf X.smallEtaleTopology Ab.{u+1} ⥤
    Sheaf (Scheme.ProEt.topology X) Ab.{u+1} :=
  (incl X).sheafPullback Ab.{u+1} _ _
abbrev upperPush : Sheaf (Scheme.ProEt.topology X) Ab.{u+1} ⥤
    Sheaf X.smallEtaleTopology Ab.{u+1} :=
  (incl X).sheafPushforwardContinuous Ab.{u+1} _ _
abbrev upperAdj : upperInv X ⊣ upperPush X :=
  (incl X).sheafAdjunctionContinuous Ab.{u+1} _ _
instance upperInv_finiteLimits : PreservesFiniteLimits (upperInv X) := by
  letI := flatLanPreservesFiniteLimits (incl X)
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _
instance upperInv_leftAdjoint : (upperInv X).IsLeftAdjoint := (upperAdj X).isLeftAdjoint
instance upperInv_finiteColimits : PreservesFiniteColimits (upperInv X) := inferInstance
instance upperInv_additive : (upperInv X).Additive := Functor.additive_of_preserves_binary_products _

abbrev gmUpper : Sheaf X.smallEtaleTopology Ab.{u+1} := (liftEtale X).obj (gmSheaf X)

def gmUnit : gmUpper X ⟶ (upperPush X).obj (gmProEtaleSheaf X) := 𝟙 _
def gmForward : (upperInv X).obj (gmUpper X) ⟶ gmProEtaleSheaf X :=
  ((upperAdj X).homEquiv _ _).symm (gmUnit X)

instance liftPreservesSheafification :
    X.smallEtaleTopology.PreservesSheafification (AddCommGrpCat.uliftFunctor.{u+1} : Ab.{u} ⥤ Ab.{u+1}) where
  le := by
    intro P Q f hf
    change X.smallEtaleTopology.W (whiskerRight f AddCommGrpCat.uliftFunctor.{u+1})
    obtain ⟨hi,hs⟩ := (X.smallEtaleTopology.W_iff_isLocallyBijective f).1 hf
    apply (X.smallEtaleTopology.W_iff_isLocallyBijective _).2
    constructor
    · constructor
      intro U x y hxy
      have hp := congrArg ULift.down hxy
      have h := hi.equalizerSieve_mem x.down y.down hp
      apply GrothendieckTopology.superset_covering _ _ h
      intro V g hg
      exact congrArg ULift.up hg
    · constructor
      intro U s
      apply GrothendieckTopology.superset_covering _ _ (hs.imageSieve_mem s.down)
      intro V g hg
      obtain ⟨t,ht⟩ := hg
      exact ⟨ULift.up t,congrArg ULift.up ht⟩

abbrev constEtaleLower : Sheaf X.smallEtaleTopology Ab.{u} :=
  (constantSheaf X.smallEtaleTopology Ab.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
abbrev constEtaleUpper : Sheaf X.smallEtaleTopology Ab.{u+1} :=
  (constantSheaf X.smallEtaleTopology Ab.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))

def doubledLiftIso : AddCommGrpCat.uliftFunctor.{u+1}.obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅
    AddCommGrpCat.of (ULift.{u+1} ℤ) :=
  (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)).toAddCommGrpIso

def constLiftIso : (liftEtale X).obj (constEtaleLower X) ≅ constEtaleUpper X :=
  ((sheafComposeNatIso X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u+1}
    (sheafificationAdjunction X.smallEtaleTopology Ab.{u})
    (sheafificationAdjunction X.smallEtaleTopology Ab.{u+1})).app
      ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).symm ≪≫
    (constantSheaf X.smallEtaleTopology Ab.{u+1}).mapIso doubledLiftIso


abbrev terminalEtale (X : Scheme.{u}) : X.Etale := Scheme.Etale.mk (𝟙 X)
def isTerminalEtale (X : Scheme.{u}) : IsTerminal (terminalEtale X) :=
  MorphismProperty.Over.mkIdTerminal (@Etale : MorphismProperty Scheme.{u}) X
abbrev etaleSectionsUpper (X : Scheme.{u}) : Sheaf X.smallEtaleTopology Ab.{u+1} ⥤ Ab.{u+1} :=
  (sheafSections X.smallEtaleTopology Ab.{u+1}).obj (op (terminalEtale X))
abbrev etaleConstAdj (X : Scheme.{u}) :
    constantSheaf X.smallEtaleTopology Ab.{u+1} ⊣ etaleSectionsUpper X :=
  constantSheafAdj _ _ (isTerminalEtale X)

def upperSectionsIso : upperPush X ⋙ etaleSectionsUpper X ≅ sectionsAt X :=
  Iso.refl _

def upperConstIso : (upperInv X).obj (constEtaleUpper X) ≅ constantGenerator X :=
  (((etaleConstAdj X).comp (upperAdj X)).ofNatIsoRight (upperSectionsIso X)).leftAdjointUniq
    (constAdj X) |>.app (AddCommGrpCat.of (ULift.{u+1} ℤ))

abbrev comparisonInv := liftEtale X ⋙ upperInv X

def comparisonConstBack : constantGenerator X ⟶ (comparisonInv X).obj (constEtaleLower X) :=
  (upperConstIso X).inv ≫ (upperInv X).map (constLiftIso X).inv

/-- Native Ext cohomology comparison, with its two different coefficient
universes and the canonical integral-generator endpoint map. -/
abbrev comparisonExtMap {F : Sheaf X.smallEtaleTopology Ab.{u}} {G : proAb X}
    (d : (comparisonInv X).obj F ⟶ G) (n : ℕ) : F.H n →+ G.H n :=
  extMapEndpoints.{u,u+1} (comparisonInv X) (comparisonConstBack X) d n

def gmCohomComparison (n : ℕ) : (gmSheaf X).H n →+ (gmProEtaleSheaf X).H n :=
  comparisonExtMap X (gmForward X) n

theorem gmForward_power (n : ℕ) :
    (comparisonInv X).map (gmPowHom X n) ≫ gmForward X =
      gmForward X ≫ gmProEtalePower X n := by
  change (comparisonInv X).map (n • 𝟙 (gmSheaf X)) ≫ gmForward X =
    gmForward X ≫ (n • 𝟙 (gmProEtaleSheaf X))
  rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]

def muForward (n : ℕ) : (comparisonInv X).obj (muSheaf X n) ⟶ muProEtaleSheaf X n :=
  kernel.lift _ ((comparisonInv X).map (muToGm X n) ≫ gmForward X) (by
    rw [Category.assoc,← gmForward_power,← Category.assoc,← Functor.map_comp,muToGm_comp_gmPowHom,Functor.map_zero,zero_comp])

def muCohomComparison (n q : ℕ) : (muSheaf X n).H q →+ (muProEtaleSheaf X n).H q :=
  comparisonExtMap X (muForward X n) q

def kummerHom (l n : ℕ) :
    (kummerShortComplex X (l^n)).map (comparisonInv X) ⟶ finiteProEtaleKummerComplex X l n where
  τ₁ := muForward X (l^n)
  τ₂ := gmForward X
  τ₃ := gmForward X
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := (gmForward_power X (l^n)).symm

set_option maxHeartbeats 1000000 in
theorem kummerCompare_natural (l n : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X,⊤)))
    (q : ℕ) (x : (gmSheaf X).H q) :
    muCohomComparison X (l^n) (q+1)
      (Sheaf.H.δ (kummerShortComplex_shortExact X (l^n)
        (by simpa only [Nat.cast_pow] using hu.pow n)) q (q+1) rfl x) =
    finiteProEtaleKummerConnecting X l hl hu n q (gmCohomComparison X q x) := by
  let S := kummerShortComplex X (l^n)
  let T := finiteProEtaleKummerComplex X l n
  let hS : S.ShortExact := kummerShortComplex_shortExact X (l^n) (by simpa only [Nat.cast_pow] using hu.pow n)
  let hT : T.ShortExact := finiteProEtaleKummer_shortExact X l hl hu n
  let L := comparisonInv X
  let c := comparisonConstBack X
  let f := kummerHom X l n
  change comparisonExtMap X f.τ₁ (q+1) (x.comp hS.extClass rfl) =
    (comparisonExtMap X f.τ₃ q x).comp hT.extClass rfl
  simp only [comparisonExtMap,extMapEndpoints_apply,Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass]
  rw [← Ext.comp_assoc (Ext.mk₀ c) (x.mapExactFunctor L) (hS.map_of_exact L).extClass (zero_add q) rfl (by omega)]
  rw [Ext.comp_assoc_of_third_deg_zero,ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact L) hT f,
      ← Ext.comp_assoc_of_second_deg_zero]

end TruthMines.Core.Geometry.EtaleMotives.EtaleProEtaleComparison

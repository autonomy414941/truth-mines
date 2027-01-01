module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedImmersionCohomology
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SheafAcyclicResolutionAllDegrees
/-!
# Closed support and its right derived sheaves on the small étale site

For every closed immersion of schemes, the actual ambient support kernel
is the kernel of restriction to the open complement. Its realization on
the closed subscheme is right adjoint to closed direct image, identifies
sections which vanish on the complement, and has vanishing positive
right derived functors on the entire closed-image class. No finiteness or
smoothness hypothesis on the schemes is needed.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
universe u v w
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (F : Sheaf X.smallEtaleTopology Ab.{u})

abbrev supportUnit := (restrictDirectAdjunction (openComplement i).ι).unit.app F

def supportKernel : Sheaf X.smallEtaleTopology Ab.{u} ⥤ Sheaf X.smallEtaleTopology Ab.{u} where
  obj F := kernel (supportUnit i F)
  map {F G} f := kernel.map (supportUnit i F) (supportUnit i G) f ((etaleDirectImage (C := Ab.{u}) (openComplement i).ι).map ((restriction (openComplement i).ι).map f))
    ((restrictDirectAdjunction (openComplement i).ι).unit.naturality f).symm
  map_id F := kernel.map_id _ _ _
  map_comp f g := by
    apply (cancel_mono (kernel.ι (supportUnit i _))).1
    simp [Category.assoc]

def supportInclusion : supportKernel i ⟶ 𝟭 _ where
  app F := kernel.ι (supportUnit i F)
  naturality f := by simp [supportKernel]

instance restrictUnitIsIso : IsIso ((restriction (openComplement i).ι).map (supportUnit i F)) := by
  let r := restriction (openComplement i).ι
  let a := restrictDirectAdjunction (openComplement i).ι
  have h : r.map (supportUnit i F) ≫ a.counit.app (r.obj F) = 𝟙 _ :=
    a.left_triangle_components F
  have hc : IsIso (r.map (supportUnit i F) ≫ a.counit.app (r.obj F)) := by
    rw [h]
    infer_instance
  let : IsIso (a.counit.app (r.obj F)) := restrictDirectCounitIsIso _ _
  exact (isIso_comp_right_iff (r.map (supportUnit i F)) (a.counit.app (r.obj F))).1 hc


theorem supportKernel_restrictZero : IsZero ((restriction (openComplement i).ι).obj ((supportKernel i).obj F)) := by
  let : (restriction (openComplement i).ι).IsRightAdjoint := (etaleExtensionAdjunction ((openComplement i).ι)).isRightAdjoint
  have h := KernelFork.mapIsLimit _ (kernelIsKernel (supportUnit i F)) (restriction (openComplement i).ι)
  change IsZero ((restriction (openComplement i).ι).obj (kernel (supportUnit i F)))
  exact KernelFork.IsLimit.isZero_of_mono h

/-- The genuine sheaf on the closed subscheme associated to sections supported there. -/
def supportSheaf : Sheaf X.smallEtaleTopology Ab.{u} ⥤ Sheaf Z.smallEtaleTopology Ab.{u} :=
  supportKernel i ⋙ (etaleInverseImage i Ab.{u})

instance supportUnitIsIso : IsIso ((etaleInverseAdjunction i Ab.{u}).unit.app ((supportKernel i).obj F)) := by
  let := (directImageFullyFaithful i Ab.{u}).full
  let := (directImageFullyFaithful i Ab.{u}).faithful
  exact ((etaleInverseAdjunction i Ab.{u}).isIso_unit_app_iff_mem_essImage).2
    ((closedImageAbelianRestriction i _).2 (supportKernel_restrictZero i F))

def supportImageIso : supportKernel i ≅ supportSheaf i ⋙ (etaleDirectImage (C := Ab.{u}) i) :=
  NatIso.ofComponents (fun F => asIso ((etaleInverseAdjunction i Ab.{u}).unit.app ((supportKernel i).obj F)))
    (by intro F G f; exact (etaleInverseAdjunction i Ab.{u}).unit.naturality ((supportKernel i).map f))

/-- The genuine ambient supported subobject is the direct image of the closed support sheaf. -/
def supportSheafImage : supportSheaf i ⋙ (etaleDirectImage (C := Ab.{u}) i) ≅ supportKernel i := (supportImageIso i).symm

variable (G : Sheaf Z.smallEtaleTopology Ab.{u})

theorem closedDirectRestrictZero :
    IsZero ((restriction (openComplement i).ι).obj ((etaleDirectImage i).obj G)) :=
  (closedImageAbelianRestriction i _).1 ⟨G, ⟨Iso.refl _⟩⟩

theorem morphismFromClosed_support (f : (etaleDirectImage i).obj G ⟶ F) :
    f ≫ supportUnit i F = 0 := by
  let adj := restrictDirectAdjunction (openComplement i).ι
  apply (adj.homEquiv _ _).symm.injective
  exact (closedDirectRestrictZero i G).eq_of_src _ _

def supportLiftEquiv :
    ((etaleDirectImage i).obj G ⟶ F) ≃
      ((etaleDirectImage i).obj G ⟶ (supportKernel i).obj F) where
  toFun f := kernel.lift (supportUnit i F) f (morphismFromClosed_support i F G f)
  invFun f := f ≫ kernel.ι (supportUnit i F)
  left_inv f := kernel.lift_ι _ _ _
  right_inv f := by
    apply (cancel_mono (kernel.ι (supportUnit i F))).1
    exact kernel.lift_ι _ _ _

def supportHomEquiv :
    ((etaleDirectImage i).obj G ⟶ F) ≃ (G ⟶ (supportSheaf i).obj F) :=
  (supportLiftEquiv i F G).trans
    (((Iso.refl _).homCongr ((supportImageIso i).app F)).trans
      (directImageFullyFaithful i Ab.{u}).homEquiv.symm)

theorem supportHomEquiv_symm_apply (f : G ⟶ (supportSheaf i).obj F) :
    (supportHomEquiv i F G).symm f =
      (etaleDirectImage i).map f ≫ (supportSheafImage i).hom.app F ≫ (supportInclusion i).app F := by
  change ((𝟙 _) ≫ (etaleDirectImage i).map f ≫ (supportSheafImage i).hom.app F) ≫
    (supportInclusion i).app F = _
  simp [Category.assoc]

def supportAdjunction : etaleDirectImage (C := Ab.{u}) i ⊣ supportSheaf i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F => supportHomEquiv i F G
      homEquiv_naturality_left_symm := by
        intro G' G F f g
        simp only [supportHomEquiv_symm_apply, Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := by
        intro G F F' f g
        apply (supportHomEquiv i F' G).symm.injective
        rw [Equiv.symm_apply_apply, supportHomEquiv_symm_apply, Functor.map_comp, Category.assoc]
        have h₁ : (etaleDirectImage i).map ((supportSheaf i).map g) ≫
            (supportSheafImage i).hom.app F' ≫ (supportInclusion i).app F' =
              (supportSheafImage i).hom.app F ≫ (supportKernel i).map g ≫ (supportInclusion i).app F' :=
          (supportSheafImage i).hom.naturality_assoc g _
        have h₂ : (supportKernel i).map g ≫ (supportInclusion i).app F' =
            (supportInclusion i).app F ≫ g :=
          (supportInclusion i).naturality g
        rw [h₁, h₂]
        have h := (supportHomEquiv i F G).symm_apply_apply f
        rw [supportHomEquiv_symm_apply] at h
        simpa only [Category.assoc] using congrArg (fun k => k ≫ g) h.symm }

instance : (supportSheaf i).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (supportAdjunction i)


def supportDirectImageIso : etaleDirectImage (C := Ab.{u}) i ⋙ supportSheaf i ≅ 𝟭 _ := by
  let := (directImageFullyFaithful i Ab.{u}).full
  let := (directImageFullyFaithful i Ab.{u}).faithful
  exact (asIso (supportAdjunction i).unit).symm


variable (V : X.Etale)

/-- The unit is restriction of the actual sections to the open-complement fiber product. -/
theorem supportUnit_sections :
    (supportUnit i F).hom.app (op V) =
      F.obj.map ((postBaseAdjunction (openComplement i).ι).counit.app V).op := rfl

abbrev sectionEval := (sheafSections X.smallEtaleTopology Ab.{u}).obj (op V)

instance supportSectionEvalPreservesLimits : PreservesLimits (sectionEval V) := by
  let : (sheafToPresheaf X.smallEtaleTopology Ab.{u}).IsRightAdjoint :=
    (sheafificationAdjunction X.smallEtaleTopology Ab.{u}).isRightAdjoint
  exact preservesLimits_of_natIso
    (sheafSectionsNatIsoEvaluation X.smallEtaleTopology Ab.{u} (X := V)).symm

/-- Kernel on the ambient sheaf is exactly the subgroup of sections which vanish on the complement. -/
def supportSectionsIso :
    ((supportKernel i).obj F).obj.obj (op V) ≅
      kernel (F.obj.map ((postBaseAdjunction (openComplement i).ι).counit.app V).op) :=
  PreservesKernel.iso (sectionEval V) (supportUnit i F)

def supportSectionsEquiv :
    ((supportKernel i).obj F).obj.obj (op V) ≃+
      (F.obj.map ((postBaseAdjunction (openComplement i).ι).counit.app V).op).hom.ker :=
  ((supportSectionsIso i F V) ≪≫ AddCommGrpCat.kernelIsoKer _).addCommGroupIsoToAddEquiv

theorem supportSectionsEquiv_apply (s : ((supportKernel i).obj F).obj.obj (op V)) :
    (supportSectionsEquiv i F V s).val = ((supportInclusion i).app F).hom.app (op V) s := by
  change ((AddCommGrpCat.kernelIsoKer _).hom ≫ AddCommGrpCat.ofHom (AddSubgroup.subtype _) )
    ((supportSectionsIso i F V).hom s) = _
  rw [AddCommGrpCat.kernelIsoKer_hom_comp_subtype]
  have h : (supportSectionsIso i F V).hom ≫ kernel.ι _ =
      ((supportInclusion i).app F).hom.app (op V) := by
    unfold supportSectionsIso
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι _ _
  exact congrArg (fun f => f s) h



instance supportSheafRightAdjoint : (supportSheaf i).IsRightAdjoint :=
  (supportAdjunction i).isRightAdjoint

instance supportSheafAdditive : (supportSheaf i).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The higher supported cohomology sheaves, the actual right derived functors. -/
def supportedCohomologySheaf (n : ℕ) :
    Sheaf X.smallEtaleTopology Ab.{u} ⥤ Sheaf Z.smallEtaleTopology Ab.{u} :=
  (supportSheaf i).rightDerived n

def supportedCohomologySheafZeroIso : supportedCohomologySheaf i 0 ≅ supportSheaf i :=
  (supportSheaf i).rightDerivedZeroIsoSelf

theorem supportedCohomologySheafInjective (n : ℕ) (I : Sheaf X.smallEtaleTopology Ab.{u}) [Injective I] :
    IsZero ((supportedCohomologySheaf i (n+1)).obj I) :=
  (supportSheaf i).isZero_rightDerived_obj_injective_succ n I


section Generic
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
variable (T : C ⥤ D) [T.Additive] [T.PreservesHomology] [T.PreservesInjectiveObjects]

/-- An exact functor preserving injectives transports the actual injective resolution. -/
def mapInjectiveResolution {M : C} (I : InjectiveResolution M) :
    InjectiveResolution (T.obj M) where
  cocomplex := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective n := T.injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex T (.up ℕ) 0).inv.app M ≫
    (T.mapHomologicalComplex (.up ℕ)).map I.ι
  quasiIso := inferInstance

end Generic

/-- Exact inverse image implies that the closed direct image preserves injectives. -/
instance closedDirectImagePreservesInjectiveObjects :
    (etaleDirectImage (C := Ab.{u}) i).PreservesInjectiveObjects := by
  let L := etaleInverseImage i Ab.{u}
  let : PreservesLimitsOfShape WalkingCospan L :=
    (inverseAbPreservesFiniteLimits i).preservesFiniteLimits WalkingCospan
  let : L.PreservesMonomorphisms := preservesMonomorphisms_of_preservesLimitsOfShape L
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (etaleInverseAdjunction i Ab.{u})

/-- All positive supported derived sheaves vanish on the actual closed direct image. -/
theorem supportedDirectImageAcyclic
    (G : Sheaf Z.smallEtaleTopology Ab.{u}) (n : ℕ) :
    IsZero ((supportedCohomologySheaf i (n+1)).obj ((etaleDirectImage i).obj G)) := by
  let I := InjectiveResolution.of G
  let J := mapInjectiveResolution (etaleDirectImage i) I
  let E : ((supportSheaf i).mapHomologicalComplex (.up ℕ)).obj J.cocomplex ≅ I.cocomplex :=
    (Functor.mapHomologicalComplexCompIso (supportDirectImageIso i) (.up ℕ)).app I.cocomplex ≪≫
    (Functor.mapHomologicalComplexIdIso _ (.up ℕ)).app I.cocomplex
  let h := (J.isoRightDerivedObj (supportSheaf i) (n+1)) ≪≫
    (HomologicalComplex.homologyFunctor _ _ (n+1)).mapIso E
  refine IsZero.of_iso ?_ h
  change IsZero (I.cocomplex.homology (n+1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact I.cocomplex_exactAt_succ n


section TerminalComparison
open HomologicalComplex Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
variable {C : Type*} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
variable {M : Sheaf J AddCommGrpCat.{w}} (I : InjectiveResolution M)

def injectiveResolutionCyclesIso : M ≅ I.cocomplex.cycles 0 :=
  (singleObjXSelf (.up ℕ) 0 M).symm ≪≫
    I.isLimitKernelFork.conePointUniqueUpToIso (I.cocomplex.cyclesIsKernel 0 1 (by simp))

variable {T : C} (hT : IsTerminal T)

def injectiveResolutionSectionsHIso (n : ℕ) :
    (resolutionSections (T := T) I.cocomplex).homology n ≅ AddCommGrpCat.of (Sheaf.H M n) :=
  resolutionCohomologyIso I.cocomplex I.cocomplex_exactAt_succ
    (fun _k q => Ext.subsingleton_of_injective _ _ q) hT n ≪≫
    (Sheaf.functorH J n).mapIso (injectiveResolutionCyclesIso I).symm

end TerminalComparison


section Global
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution

/-- Global sections supported on the actual closed image. -/
def supportedGlobalSections : Sheaf X.smallEtaleTopology Ab.{u} ⥤ Ab.{u} :=
  supportKernel i ⋙ terminalSections (terminalEtale X)

/-- The global sections of the true support kernel agree with sections of the closed support sheaf. -/
def supportedGlobalSectionsIso :
    supportedGlobalSections i ≅ supportSheaf i ⋙ terminalSections (terminalEtale Z) :=
  Functor.isoWhiskerRight (supportImageIso i) (terminalSections (terminalEtale X)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (directImageSectionsIso i)

instance supportedGlobalSectionsAdditive : (supportedGlobalSections i).Additive := by
  let Γ : Sheaf Z.smallEtaleTopology Ab.{u} ⥤ Ab.{u} := terminalSections (terminalEtale Z)
  let : Γ.Additive := ⟨by intros; rfl⟩
  let : (supportSheaf i ⋙ Γ).Additive := inferInstance
  exact Functor.additive_of_iso (supportedGlobalSectionsIso i).symm

instance supportedGlobalSectionsLeftExact : PreservesFiniteLimits (supportedGlobalSections i) :=
  preservesFiniteLimits_of_natIso (supportedGlobalSectionsIso i).symm

/-- The actual derived global section functors with support on the closed subscheme. -/
def supportedGlobalCohomology (n : ℕ) : Sheaf X.smallEtaleTopology Ab.{u} ⥤ Ab.{u} :=
  (supportedGlobalSections i).rightDerived n

def supportedGlobalCohomologyZeroIso : supportedGlobalCohomology i 0 ≅ supportedGlobalSections i :=
  (supportedGlobalSections i).rightDerivedZeroIsoSelf

/-- Supported global sections of an actual closed direct image are sections on the closed scheme. -/
def supportedGlobalDirectImageIso :
    etaleDirectImage (C := Ab.{u}) i ⋙ supportedGlobalSections i ≅ terminalSections (terminalEtale Z) :=
  Functor.isoWhiskerLeft _ (supportedGlobalSectionsIso i) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (supportDirectImageIso i) _ ≪≫ Functor.leftUnitor _

/-- Global cohomology with support on the closed image of a closed direct-image sheaf
is its ordinary étale cohomology on that closed scheme, in every degree. -/
def supportedGlobalClosedImageIso (G : Sheaf Z.smallEtaleTopology Ab.{u}) (n : ℕ) :
    (supportedGlobalCohomology i n).obj ((etaleDirectImage i).obj G) ≅ AddCommGrpCat.of (Sheaf.H G n) := by
  let I := InjectiveResolution.of G
  let J := mapInjectiveResolution (etaleDirectImage i) I
  let E : ((supportedGlobalSections i).mapHomologicalComplex (.up ℕ)).obj J.cocomplex ≅
      resolutionSections (T := terminalEtale Z) I.cocomplex :=
    (Functor.mapHomologicalComplexCompIso (supportedGlobalDirectImageIso i) (.up ℕ)).app I.cocomplex
  exact J.isoRightDerivedObj (supportedGlobalSections i) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso E ≪≫
    injectiveResolutionSectionsHIso I (isTerminalEtale Z) n

end Global

section Resolution
open HomologicalComplex
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
variable (T : C ⥤ D) [T.Additive] [T.PreservesHomology] [T.PreservesInjectiveObjects]
variable {M N : C} (I : InjectiveResolution M) (J : InjectiveResolution N)
variable (f : M ⟶ N) (φ : I.cocomplex ⟶ J.cocomplex)
variable (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι)

include hφ in
theorem mapInjectiveResolution_commutes :
    (mapInjectiveResolution T I).ι ≫ (T.mapHomologicalComplex (.up ℕ)).map φ =
      (CochainComplex.single₀ D).map (T.map f) ≫ (mapInjectiveResolution T J).ι := by
  simp only [mapInjectiveResolution, Category.assoc]
  rw [← Functor.map_comp, hφ, Functor.map_comp, ← Category.assoc]
  have h : (CochainComplex.single₀ D).map (T.map f) ≫
        (singleMapHomologicalComplex T (.up ℕ) 0).inv.app N =
      (singleMapHomologicalComplex T (.up ℕ) 0).inv.app M ≫
        (T.mapHomologicalComplex (.up ℕ)).map ((CochainComplex.single₀ C).map f) :=
    (singleMapHomologicalComplex T (.up ℕ) 0).inv.naturality f
  rw [← h, Category.assoc]

include hφ in
theorem mapInjectiveResolution_commutes_zero :
    (mapInjectiveResolution T I).ι.f 0 ≫ ((T.mapHomologicalComplex (.up ℕ)).map φ).f 0 =
      T.map f ≫ (mapInjectiveResolution T J).ι.f 0 :=
  congr($(mapInjectiveResolution_commutes T I J f φ hφ).f 0).trans (by simp)

end Resolution

section Terminal
open HomologicalComplex
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
variable {C : Type*} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
variable {M M' : Sheaf J AddCommGrpCat.{w}} (I : InjectiveResolution M) (I' : InjectiveResolution M')

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] in
lemma injectiveResolutionCyclesIso_hom_i :
    (injectiveResolutionCyclesIso I).hom ≫ I.cocomplex.iCycles 0 = I.ι.f 0 := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp I.isLimitKernelFork
    (I.cocomplex.cyclesIsKernel 0 1 (by simp)) WalkingParallelPair.zero
  change (I.isLimitKernelFork.conePointUniqueUpToIso (I.cocomplex.cyclesIsKernel 0 1 (by simp))).hom ≫
      I.cocomplex.iCycles 0 = I.ι.f 0 at h
  simp [injectiveResolutionCyclesIso, h, singleObjXSelf, singleObjXIsoOfEq]

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] in
lemma injectiveResolutionCyclesIso_natural (f : M ⟶ M') (φ : I.cocomplex ⟶ I'.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ I'.ι.f 0) :
    f ≫ (injectiveResolutionCyclesIso I').hom = (injectiveResolutionCyclesIso I).hom ≫ cyclesMap φ 0 := by
  apply (cancel_mono (I'.cocomplex.iCycles 0)).1
  rw [Category.assoc, injectiveResolutionCyclesIso_hom_i, Category.assoc, cyclesMap_i,
    ← Category.assoc, injectiveResolutionCyclesIso_hom_i, hφ]

variable {T : C} (hT : IsTerminal T)

omit [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] in
theorem injectiveResolutionSectionsHIso_natural (f : M ⟶ M') (φ : I.cocomplex ⟶ I'.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ I'.ι.f 0) (n : ℕ) :
    homologyMap (resolutionSectionsMap (T := T) I.cocomplex φ) n ≫
      (injectiveResolutionSectionsHIso I' hT n).hom =
    (injectiveResolutionSectionsHIso I hT n).hom ≫ (Sheaf.functorH J n).map f := by
  have h : cyclesMap φ 0 ≫ (injectiveResolutionCyclesIso I').inv =
      (injectiveResolutionCyclesIso I).inv ≫ f := by
    rw [Iso.comp_inv_eq, Category.assoc, injectiveResolutionCyclesIso_natural I I' f φ hφ,
      Iso.inv_hom_id_assoc]
  simp only [injectiveResolutionSectionsHIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, resolutionCohomologyIso_natural, Category.assoc]
  change (resolutionCohomologyIso I.cocomplex I.cocomplex_exactAt_succ _ hT n).hom ≫
      (Sheaf.functorH J n).map (cyclesMap φ 0) ≫
      (Sheaf.functorH J n).map (injectiveResolutionCyclesIso I').inv =
    _
  rw [← Functor.map_comp, h, Functor.map_comp, Category.assoc]
end Terminal


section GlobalNaturality
open HomologicalComplex
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
variable {G G' : Sheaf Z.smallEtaleTopology Ab.{u}} (f : G ⟶ G') (n : ℕ)

/-- The supported global comparison on the closed image is natural in its coefficient sheaf. -/
theorem supportedGlobalClosedImageIso_natural :
    (supportedGlobalCohomology i n).map ((etaleDirectImage i).map f) ≫ (supportedGlobalClosedImageIso i G' n).hom =
      (supportedGlobalClosedImageIso i G n).hom ≫ (Sheaf.functorH Z.smallEtaleTopology n).map f := by
  let R := etaleDirectImage (C := Ab.{u}) i
  let S := supportedGlobalSections i
  let I := InjectiveResolution.of G
  let I' := InjectiveResolution.of G'
  let J := mapInjectiveResolution R I
  let J' := mapInjectiveResolution R I'
  let φ := InjectiveResolution.desc f I' I
  let ψ := (R.mapHomologicalComplex (.up ℕ)).map φ
  let H := HomologicalComplex.homologyFunctor Ab.{u} (.up ℕ) n
  let Γ : Sheaf Z.smallEtaleTopology Ab.{u} ⥤ Ab.{u} := terminalSections (terminalEtale Z)
  let E := (Functor.mapHomologicalComplexCompIso (supportedGlobalDirectImageIso i) (.up ℕ)).app I.cocomplex
  let E' := (Functor.mapHomologicalComplexCompIso (supportedGlobalDirectImageIso i) (.up ℕ)).app I'.cocomplex
  have h₁ := InjectiveResolution.isoRightDerivedObj_hom_naturality (R.map f) J J' ψ
    (mapInjectiveResolution_commutes_zero R I I' f φ (InjectiveResolution.desc_commutes f I' I)) S n
  have h₂ : (S.mapHomologicalComplex (.up ℕ)).map ψ ≫ E'.hom =
      E.hom ≫ (Γ.mapHomologicalComplex (.up ℕ)).map φ :=
    (Functor.mapHomologicalComplexCompIso (supportedGlobalDirectImageIso i) (.up ℕ)).hom.naturality φ
  have hh₂ := congrArg (fun g => H.map g) h₂
  simp only [Functor.map_comp] at hh₂
  have h₃ := injectiveResolutionSectionsHIso_natural I I' (isTerminalEtale Z) f φ
    (InjectiveResolution.desc_commutes_zero f I' I) n
  change (S.rightDerived n).map (R.map f) ≫
      (J'.isoRightDerivedObj S n ≪≫ H.mapIso E' ≪≫ injectiveResolutionSectionsHIso I' (isTerminalEtale Z) n).hom =
    (J.isoRightDerivedObj S n ≪≫ H.mapIso E ≪≫ injectiveResolutionSectionsHIso I (isTerminalEtale Z) n).hom ≫
      (Sheaf.functorH Z.smallEtaleTopology n).map f
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% hh₂]
  exact congrArg (fun g => (J.isoRightDerivedObj S n).hom ≫ H.map E.hom ≫ g) h₃
end GlobalNaturality


/-- All-degree supported cohomology on a closed direct image is naturally the
ordinary small étale cohomology on the closed scheme. -/
def supportedGlobalClosedImageNatIso (n : ℕ) :
    etaleDirectImage (C := Ab.{u}) i ⋙ supportedGlobalCohomology i n ≅
      Sheaf.functorH Z.smallEtaleTopology n :=
  NatIso.ofComponents (fun G => supportedGlobalClosedImageIso i G n)
    (fun f => supportedGlobalClosedImageIso_natural i f n)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport

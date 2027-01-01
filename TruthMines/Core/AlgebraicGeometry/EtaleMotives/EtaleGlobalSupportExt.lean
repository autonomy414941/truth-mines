module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
public import TruthMines.Core.CategoryTheory.RepresentedRightDerived
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
/-!
# Global closed-support cohomology represented by Ext

For every closed immersion of schemes, native supported sections are
represented by the closed direct image of the constant integral sheaf.
Consequently all right-derived support groups of an abelian sheaf
identify naturally with Ext from this closed direct image, compatibly
with inclusions of supports. This is the sheaf-coefficient case of
[Stacks Lemma 59.79.1 (0HDL)](https://stacks.math.columbia.edu/tag/0HDL).
-/
@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry HomologicalComplex Abelian
open TruthMines.Core.CategoryTheory.RepresentedRightDerived
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The native constant integral sheaf, specialized to this small site. -/
abbrev constantGenerator (T : Scheme.{u}) :=
  (constantSheaf T.smallEtaleTopology Ab.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

abbrev closedSupportGenerator := (etaleDirectImage (C := Ab.{u}) i).obj (constantGenerator Z)

def closedGlobalHomEquiv (F : Sheaf Z.smallEtaleTopology Ab.{u}) :
    (constantGenerator Z ⟶ F) ≃+ (terminalSections (terminalEtale Z)).obj F :=
  ((constantSheafAdj Z.smallEtaleTopology Ab.{u} (isTerminalEtale Z)).homAddEquiv _ F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)

theorem closedGlobalHomEquiv_natural {F G : Sheaf Z.smallEtaleTopology Ab.{u}} (f : F ⟶ G)
    (g : constantGenerator Z ⟶ F) :
    closedGlobalHomEquiv G (g ≫ f) =
      (terminalSections (terminalEtale Z)).map f (closedGlobalHomEquiv F g) := by
  simp only [closedGlobalHomEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply,
    Adjunction.homEquiv_naturality_right]
  rfl

def supportedGlobalHomEquiv (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (closedSupportGenerator i ⟶ F) ≃+ (supportedGlobalSections i).obj F :=
  ((supportAdjunction i).homAddEquiv _ F).trans
    ((closedGlobalHomEquiv ((supportSheaf i).obj F)).trans
      ((supportedGlobalSectionsIso i).app F).symm.addCommGroupIsoToAddEquiv)

theorem supportedGlobalHomEquiv_natural {F G : Sheaf X.smallEtaleTopology Ab.{u}} (f : F ⟶ G)
    (g : closedSupportGenerator i ⟶ F) :
    supportedGlobalHomEquiv i G (g ≫ f) =
      (supportedGlobalSections i).map f (supportedGlobalHomEquiv i F g) := by
  simp only [supportedGlobalHomEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply,
    Adjunction.homEquiv_naturality_right, closedGlobalHomEquiv_natural]
  exact ConcreteCategory.congr_hom ((supportedGlobalSectionsIso i).inv.naturality f) _

abbrev globalSections (T : Scheme.{u}) := terminalSections (J := T.smallEtaleTopology) (terminalEtale T)

def closedConstantRestriction :
    constantGenerator X ⟶ closedSupportGenerator i :=
  (closedGlobalHomEquiv (closedSupportGenerator i)).symm
    (((directImageSectionsIso i).app (constantGenerator Z)).inv
      (closedGlobalHomEquiv (constantGenerator Z) (𝟙 _)))

def supportGlobalInclusion : supportedGlobalSections i ⟶ globalSections X :=
  Functor.whiskerRight (supportInclusion i) (globalSections X)

theorem supportedGlobalHomEquiv_eval (F : Sheaf X.smallEtaleTopology Ab.{u})
    (g : closedSupportGenerator i ⟶ F) :
    (supportGlobalInclusion i).app F (supportedGlobalHomEquiv i F g) =
      closedGlobalHomEquiv F (closedConstantRestriction i ≫ g) := by
  let R := etaleDirectImage (C := Ab.{u}) i
  let H := supportSheaf i
  let t := supportHomEquiv i F (constantGenerator Z) g
  let x := closedGlobalHomEquiv (constantGenerator Z) (𝟙 _)
  have ht : R.map t ≫ (supportSheafImage i).hom.app F ≫ (supportInclusion i).app F = g := by
    rw [← supportHomEquiv_symm_apply i F (constantGenerator Z) t]
    exact (supportHomEquiv i F (constantGenerator Z)).symm_apply_apply g
  have hx : closedGlobalHomEquiv (H.obj F) t = (globalSections Z).map t x := by
    simpa only [x, Category.id_comp] using closedGlobalHomEquiv_natural t (𝟙 (constantGenerator Z))
  have hn : (globalSections Z).map t ≫ ((directImageSectionsIso i).app (H.obj F)).inv =
      ((directImageSectionsIso i).app (constantGenerator Z)).inv ≫ (globalSections X).map (R.map t) :=
    (directImageSectionsIso i).inv.naturality t
  have hr := closedGlobalHomEquiv_natural g (closedConstantRestriction i)
  rw [hr]
  have hT : (supportAdjunction i).homEquiv (constantGenerator Z) F g = t := by
    unfold supportAdjunction
    rw [Adjunction.mkOfHomEquiv_homEquiv]
  simp only [supportedGlobalHomEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply, hT]
  have hL : ((supportedGlobalSectionsIso i).app F).inv =
      ((directImageSectionsIso i).app (H.obj F)).inv ≫
        (globalSections X).map ((supportSheafImage i).hom.app F) := by
    simp [supportedGlobalSectionsIso, supportSheafImage, H]
  rw [closedConstantRestriction, AddEquiv.apply_symm_apply]
  change (globalSections X).map ((supportInclusion i).app F)
    (((supportedGlobalSectionsIso i).app F).inv (closedGlobalHomEquiv (H.obj F) t)) =
      (globalSections X).map g (((directImageSectionsIso i).app (constantGenerator Z)).inv x)
  rw [hL, ConcreteCategory.comp_apply, hx]
  have hnx := ConcreteCategory.congr_hom hn x
  change ((directImageSectionsIso i).app (H.obj F)).inv ((globalSections Z).map t x) =
      (globalSections X).map (R.map t) (((directImageSectionsIso i).app (constantGenerator Z)).inv x) at hnx
  erw [hnx, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ht]
  rfl

variable {Z' : Scheme.{u}} (i' : Z' ⟶ X) [IsClosedImmersion i']
variable (h : Set.range i ⊆ Set.range i')

include h in
theorem supportKernel_image_enlarge (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (etaleDirectImage (C := Ab.{u}) i').essImage ((supportKernel i).obj F) := by
  apply (closedImageAbelianSupport i' _).2
  intro Ω _ _ s hs
  exact (closedImageAbelianSupport i _).1
    ⟨(supportSheaf i).obj F, ⟨(supportSheafImage i).app F⟩⟩ s (fun hx => hs (h hx))

include h in
theorem supportEnlarge_zero (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (supportInclusion i).app F ≫ supportUnit i' F = 0 := by
  obtain ⟨G,⟨e⟩⟩ := supportKernel_image_enlarge i i' h F
  apply (cancel_epi e.hom).1
  rw [← Category.assoc, comp_zero]
  exact morphismFromClosed_support i' F G (e.hom ≫ (supportInclusion i).app F)

/-- Inclusion of the actual support kernels, for any inclusion of their closed images. -/
def supportEnlargeKernel : supportKernel i ⟶ supportKernel i' where
  app F := kernel.lift (supportUnit i' F) ((supportInclusion i).app F)
    (supportEnlarge_zero i i' h F)
  naturality {F G} f := by
    apply (cancel_mono (kernel.ι (supportUnit i' G))).1
    simp only [Category.assoc, kernel.lift_ι]
    change (supportKernel i).map f ≫ (supportInclusion i).app G =
      kernel.lift (supportUnit i' F) ((supportInclusion i).app F) _ ≫
      (supportKernel i').map f ≫ (supportInclusion i').app G
    have hN := (supportInclusion i').naturality f
    change (supportKernel i').map f ≫ (supportInclusion i').app G = (supportInclusion i').app F ≫ f at hN
    erw [hN, ← Category.assoc]
    change (supportKernel i).map f ≫ (supportInclusion i).app G =
      (kernel.lift (supportUnit i' F) ((supportInclusion i).app F) _ ≫ kernel.ι _) ≫ f
    rw [kernel.lift_ι, (supportInclusion i).naturality]
    rfl

@[reassoc (attr := simp)]
theorem supportEnlargeKernel_inclusion (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (supportEnlargeKernel i i' h).app F ≫ (supportInclusion i').app F =
      (supportInclusion i).app F :=
  kernel.lift_ι _ _ _

def supportEnlargeGlobal : supportedGlobalSections i ⟶ supportedGlobalSections i' :=
  Functor.whiskerRight (supportEnlargeKernel i i' h) (globalSections X)

@[reassoc]
theorem supportEnlargeGlobal_inclusion (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    (supportEnlargeGlobal i i' h).app F ≫ (supportGlobalInclusion i').app F =
      (supportGlobalInclusion i).app F := by
  change (globalSections X).map ((supportEnlargeKernel i i' h).app F) ≫
    (globalSections X).map ((supportInclusion i').app F) =
      (globalSections X).map ((supportInclusion i).app F)
  rw [← Functor.map_comp, supportEnlargeKernel_inclusion]

def supportGeneratorRestriction : closedSupportGenerator i' ⟶ closedSupportGenerator i :=
  (supportedGlobalHomEquiv i' (closedSupportGenerator i)).symm
    ((supportEnlargeGlobal i i' h).app (closedSupportGenerator i)
      (supportedGlobalHomEquiv i (closedSupportGenerator i) (𝟙 _)))

theorem supportGeneratorRestriction_representation (F : Sheaf X.smallEtaleTopology Ab.{u})
    (g : closedSupportGenerator i ⟶ F) :
    supportedGlobalHomEquiv i' F (supportGeneratorRestriction i i' h ≫ g) =
      (supportEnlargeGlobal i i' h).app F (supportedGlobalHomEquiv i F g) := by
  rw [supportedGlobalHomEquiv_natural, supportGeneratorRestriction, AddEquiv.apply_symm_apply]
  have hn := ConcreteCategory.congr_hom ((supportEnlargeGlobal i i' h).naturality g)
    (supportedGlobalHomEquiv i (closedSupportGenerator i) (𝟙 _))
  change (supportEnlargeGlobal i i' h).app F
      ((supportedGlobalSections i).map g (supportedGlobalHomEquiv i _ (𝟙 _))) =
    (supportedGlobalSections i').map g
      ((supportEnlargeGlobal i i' h).app (closedSupportGenerator i) (supportedGlobalHomEquiv i _ (𝟙 _))) at hn
  rw [← hn, ← supportedGlobalHomEquiv_natural, Category.id_comp]

/-- This is the restriction of the constant generators, not a choice of maps
on the resulting cohomology groups. -/
theorem supportGeneratorRestriction_constant :
    closedConstantRestriction i' ≫ supportGeneratorRestriction i i' h =
      closedConstantRestriction i := by
  apply (closedGlobalHomEquiv (closedSupportGenerator i)).injective
  rw [← supportedGlobalHomEquiv_eval]
  have hm := supportGeneratorRestriction_representation i i' h (closedSupportGenerator i) (𝟙 _)
  simp only [Category.comp_id] at hm
  rw [hm, ← ConcreteCategory.comp_apply, supportEnlargeGlobal_inclusion,
    supportedGlobalHomEquiv_eval, Category.comp_id]


open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenClosedLocalization

set_option maxHeartbeats 500000 in
omit [IsClosedImmersion i] in
/-- The map of constant sheaves is the actual closed inverse/direct image
unit, followed by the canonical constant-sheaf base-change isomorphism. -/
theorem closedConstantRestriction_eq_unit :
    closedConstantRestriction i =
      toClosed i (constantGenerator X) ≫
        (etaleDirectImage i).map ((inverseConstantSheafIso i).hom.app (AddCommGrpCat.of (ULift ℤ))) := by
  let a := constantSheafAdj X.smallEtaleTopology Ab.{u} (isTerminalEtale X)
  let b := etaleInverseAdjunction i Ab.{u}
  let c := constantSheafAdj Z.smallEtaleTopology Ab.{u} (isTerminalEtale Z)
  let s := directImageSectionsIso i
  let d := (a.comp b).ofNatIsoRight s
  let t := AddCommGrpCat.of (ULift.{u} ℤ)
  let e := d.leftAdjointUniq c
  let g : constantGenerator X ⟶ closedSupportGenerator i :=
    b.unit.app (constantGenerator X) ≫ (etaleDirectImage i).map (e.hom.app t)
  have hb : (b.homEquiv (constantGenerator X) (constantGenerator Z)).symm g = e.hom.app t := by
    have hg : g = b.homEquiv _ _ (e.hom.app t) := by
      rw [Adjunction.homEquiv_unit]
    rw [hg, Equiv.symm_apply_apply]
  have hd := Adjunction.homEquiv_leftAdjointUniq_hom_app d c t
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at hd
  rw [← hb] at hd
  change (a.homEquiv t _ ((b.homEquiv (constantGenerator X) (constantGenerator Z))
    ((b.homEquiv (constantGenerator X) (constantGenerator Z)).symm g))) ≫
      s.hom.app (constantGenerator Z) = c.unit.app t at hd
  rw [Equiv.apply_symm_apply] at hd
  have hd' : (a.homEquiv t (closedSupportGenerator i) g) ≫
      s.hom.app (constantGenerator Z) = c.homEquiv t (constantGenerator Z) (𝟙 _) := by
    rw [c.homEquiv_id]
    exact hd
  have hEval : (s.hom.app (constantGenerator Z)) (closedGlobalHomEquiv (closedSupportGenerator i) g) =
      closedGlobalHomEquiv (constantGenerator Z) (𝟙 _) := by
    change (s.hom.app (constantGenerator Z)) ((a.homEquiv t (closedSupportGenerator i) g) (ULift.up 1)) =
      (c.homEquiv t (constantGenerator Z) (𝟙 _)) (ULift.up 1)
    have hh := ConcreteCategory.congr_hom hd' (ULift.up 1)
    exact hh
  apply (closedGlobalHomEquiv (closedSupportGenerator i)).injective
  rw [closedConstantRestriction, AddEquiv.apply_symm_apply]
  change (s.inv.app (constantGenerator Z)) (closedGlobalHomEquiv (constantGenerator Z) (𝟙 _)) =
    closedGlobalHomEquiv (closedSupportGenerator i) g
  rw [← hEval, ← ConcreteCategory.comp_apply, Iso.hom_inv_id_app]
  rfl

instance closedConstantRestrictionEpi : Epi (closedConstantRestriction i) := by
  rw [closedConstantRestriction_eq_unit]
  have : Epi (toClosed i (constantGenerator X)) := (openClosedShortExact i _).epi_g
  infer_instance



/-- The restriction of the closed constant generators is uniquely determined
by compatibility with restriction from the ambient constant sheaf. -/
theorem supportGeneratorRestriction_unique (g : closedSupportGenerator i' ⟶ closedSupportGenerator i)
    (hg : closedConstantRestriction i' ≫ g = closedConstantRestriction i) :
    g = supportGeneratorRestriction i i' h :=
  (cancel_epi (closedConstantRestriction i')).1 (hg.trans (supportGeneratorRestriction_constant i i' h).symm)

/-- The actual all-degree cohomology with closed support is native Ext
from the direct image of the constant integral sheaf. -/
def supportedGlobalExtIso (n : ℕ) :
    supportedGlobalCohomology i n ≅ extFunctorObj (closedSupportGenerator i) n :=
  rightDerivedRepresentedIso (closedSupportGenerator i) (supportedGlobalSections i)
    (supportedGlobalHomEquiv i) (supportedGlobalHomEquiv_natural i) n

/-- For an inclusion of supports, the actual map of supported global
cohomology groups corresponds exactly to Ext precomposition by the
restriction of the closed constant generators. -/
theorem supportedGlobalExtIso_enlarge (F : Sheaf X.smallEtaleTopology Ab.{u}) (n : ℕ) :
    ((supportEnlargeGlobal i i' h).rightDerived n).app F ≫ (supportedGlobalExtIso i' n).hom.app F =
      (supportedGlobalExtIso i n).hom.app F ≫
        ((extFunctor n).map (supportGeneratorRestriction i i' h).op).app F :=
  rightDerivedRepresented_change (closedSupportGenerator i) (supportedGlobalSections i)
    (supportedGlobalHomEquiv i) (supportedGlobalHomEquiv_natural i)
    (closedSupportGenerator i') (supportedGlobalSections i')
    (supportedGlobalHomEquiv i') (supportedGlobalHomEquiv_natural i')
    (supportGeneratorRestriction i i' h) (supportEnlargeGlobal i i' h)
    (supportGeneratorRestriction_representation i i' h) (F := F) n

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt

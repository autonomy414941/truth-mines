module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImageExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# Closed immersion and genuine étale cohomology

The inverse image preserves constant abelian sheaves. Exactness of
inverse image and of closed direct image then permits the ordinary
Ext adjunction to identify étale cohomology of any abelian sheaf on
a closed subscheme with cohomology of its direct image on the ambient
scheme, naturally in the coefficient sheaf and in every degree.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- Base change takes the terminal étale object of the ambient scheme to the terminal object. -/
def terminalBaseIso : (etaleBase i).obj (terminalEtale X) ≅ terminalEtale Z :=
  ((isTerminalEtale X).isTerminalObj (etaleBase i)).uniqueUpToIso (isTerminalEtale Z)

/-- Actual sections of the direct image are sections of the original sheaf. -/
def directImageSectionsIso :
    etaleDirectImage (C := Ab.{u}) i ⋙ (sheafSections X.smallEtaleTopology Ab.{u}).obj (op (terminalEtale X)) ≅
      (sheafSections Z.smallEtaleTopology Ab.{u}).obj (op (terminalEtale Z)) :=
  NatIso.ofComponents (fun F => F.obj.mapIso (terminalBaseIso i).op.symm) (by
    intro F G f
    exact (f.hom.naturality (terminalBaseIso i).inv.op).symm)

/-- Any scheme inverse image sends actual constant abelian sheaves to constant sheaves. -/
def inverseConstantSheafIso :
    constantSheaf X.smallEtaleTopology Ab.{u} ⋙ etaleInverseImage i Ab.{u} ≅
      constantSheaf Z.smallEtaleTopology Ab.{u} :=
  (((constantSheafAdj X.smallEtaleTopology Ab.{u} (isTerminalEtale X)).comp
      (etaleInverseAdjunction i Ab.{u})).ofNatIsoRight
      (directImageSectionsIso i)).leftAdjointUniq
    (constantSheafAdj Z.smallEtaleTopology Ab.{u} (isTerminalEtale Z))

instance directImageAdditive : (etaleDirectImage (C := Ab.{u}) i).Additive :=
  Functor.additive_of_preserves_binary_products _

instance [IsClosedImmersion i] : PreservesFiniteColimits (etaleDirectImage (C := Ab.{u}) i) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The exact inverse/direct image adjunction on actual Ext groups of abelian sheaves. -/
def closedExtAdjunctionIso [IsClosedImmersion i] (M : Sheaf X.smallEtaleTopology Ab.{u}) (n : ℕ) :
    extFunctorObj ((etaleInverseImage i Ab.{u}).obj M) n ≅
      etaleDirectImage i ⋙ extFunctorObj M n :=
  NatIso.ofComponents (fun F =>
    (etaleInverseAdjunction i Ab.{u}).extEquiv.toAddCommGrpIso) (by
    intro F G f
    apply ConcreteCategory.hom_ext
    intro e
    exact (etaleInverseAdjunction i Ab.{u}).extEquiv_naturality_right₀ e f)

/-- All-degree native cohomology comparison along an arbitrary closed immersion. -/
def closedCohomologyIso [IsClosedImmersion i] (n : ℕ) :
    etaleDirectImage (C := Ab.{u}) i ⋙ Sheaf.functorH X.smallEtaleTopology n ≅
      Sheaf.functorH Z.smallEtaleTopology n := by
  let M := (constantSheaf X.smallEtaleTopology Ab.{u}).obj (AddCommGrpCat.of (ULift ℤ))
  let c := (inverseConstantSheafIso i).app (AddCommGrpCat.of (ULift ℤ))
  exact (closedExtAdjunctionIso i M n).symm ≪≫ (extFunctor n).mapIso c.op.symm

/-- The cohomology of a sheaf on the closed scheme equals that of its actual direct image. -/
def closedCohomologyEquiv [IsClosedImmersion i] (F : Sheaf Z.smallEtaleTopology Ab.{u}) (n : ℕ) :
    Sheaf.H ((etaleDirectImage i).obj F) n ≃+ Sheaf.H F n :=
  ((closedCohomologyIso i n).app F).addCommGroupIsoToAddEquiv

theorem closedCohomologyEquiv_natural [IsClosedImmersion i]
    {F G : Sheaf Z.smallEtaleTopology Ab.{u}} (f : F ⟶ G) (n : ℕ)
    (x : Sheaf.H ((etaleDirectImage i).obj F) n) :
    closedCohomologyEquiv i G n (Sheaf.H.map ((etaleDirectImage i).map f) n x) =
      Sheaf.H.map f n (closedCohomologyEquiv i F n x) := by
  have h := congrArg (fun g => g x) ((closedCohomologyIso i n).hom.naturality f)
  exact h

/-- In degree zero the comparison is the canonical sections isomorphism. -/
theorem closedCohomologyEquiv_zero [IsClosedImmersion i] (F : Sheaf Z.smallEtaleTopology Ab.{u})
    (x : Sheaf.H ((etaleDirectImage i).obj F) 0) :
    Sheaf.H.equiv₀ F (isTerminalEtale Z) (closedCohomologyEquiv i F 0 x) =
      (directImageSectionsIso i).hom.app F
        (Sheaf.H.equiv₀ ((etaleDirectImage i).obj F) (isTerminalEtale X) x) := by
  let a := constantSheafAdj X.smallEtaleTopology Ab.{u} (isTerminalEtale X)
  let b := etaleInverseAdjunction i Ab.{u}
  let c := constantSheafAdj Z.smallEtaleTopology Ab.{u} (isTerminalEtale Z)
  let s := directImageSectionsIso i
  let d := (a.comp b).ofNatIsoRight s
  let t := AddCommGrpCat.of (ULift ℤ)
  let e := d.leftAdjointUniq c
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have h₀ : closedCohomologyEquiv i F 0 (Ext.mk₀ f) =
      Ext.mk₀ ((e.app t).inv ≫ (b.homEquiv _ _).symm f) := by
    change (Ext.mk₀ ((e.app t).inv)).comp (b.extEquiv.symm (Ext.mk₀ f)) (by decide) = _
    rw [b.extEquiv_symm_mk₀, Ext.mk₀_comp_mk₀]
  rw [h₀]
  have h₁ : c.homEquiv _ _ ((e.app t).inv ≫ (b.homEquiv _ _).symm f) =
      d.homEquiv _ _ ((b.homEquiv _ _).symm f) := by
    rw [Adjunction.homEquiv_naturality_right]
    have h := Adjunction.homEquiv_leftAdjointUniq_hom_app c d t
    change c.homEquiv _ _ (e.app t).inv = d.unit.app t at h
    rw [h, d.homEquiv_unit]
  have h₂ : d.homEquiv _ _ ((b.homEquiv _ _).symm f) =
      (a.homEquiv _ _ f) ≫ s.hom.app F := by
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    exact congrArg (fun g => (a.homEquiv t _) g ≫ s.hom.app F)
      ((b.homEquiv _ _).apply_symm_apply f)
  rw [h₂] at h₁
  change (c.homEquiv _ _ (Ext.addEquiv₀ (Ext.mk₀ ((e.app t).inv ≫ (b.homEquiv _ _).symm f)))) (ULift.up 1) =
    (s.hom.app F) ((a.homEquiv _ _ (Ext.addEquiv₀ (Ext.mk₀ f))) (ULift.up 1))
  simp only [← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]
  rw [h₁]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage

module

public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.MorphismProperty.CommaSites
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Inverse image on the small pro-étale site

Base change of weakly étale objects preserves finite limits and covering
sieves. The actual left adjoint to restriction along base change is exact
for abelian sheaves. The pointwise Kan extension argument uses exactness of
filtered colimits of abelian groups in the larger coefficient universe.

Reference: Stacks Project, Lemma 61.12.16 (2).
-/

@[expose] public section
open CategoryTheory Limits Opposite MorphismProperty
open _root_.AlgebraicGeometry
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Base change on actual weakly étale schemes over the base. -/
abbrev proBase {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.ProEt ⥤ X.ProEt :=
  MorphismProperty.Over.pullback (@WeaklyEtale : MorphismProperty Scheme.{u}) ⊤ f

private def forgetIso (f : X ⟶ Y) :
    proBase f ⋙ Scheme.ProEt.forget X ≅ Scheme.ProEt.forget Y ⋙ CategoryTheory.Over.pullback f :=
  MorphismProperty.Over.pullbackCompForgetIso (P := (@WeaklyEtale : MorphismProperty Scheme.{u})) (Q := ⊤) f

instance : PreservesFiniteLimits (proBase f) := by
  have : PreservesFiniteLimits (proBase f ⋙ Scheme.ProEt.forget X) :=
    preservesFiniteLimits_of_natIso (forgetIso f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (proBase f) (Scheme.ProEt.forget X)

instance : RepresentablyFlat (proBase f) := flat_of_preservesFiniteLimits _

private lemma topology_eq_restricted (X : Scheme.{u}) :
    Scheme.ProEt.topology X = (Scheme.ProEt.forget X).restrictedTopology (Scheme.proetaleTopology.over X) := by
  exact MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology
    _ Scheme.proetalePrecoverage_le_precoverage_weaklyEtale

instance : (proBase f).IsContinuous (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) := by
  rw [Functor.isContinuous_iff_coverPreserving]
  constructor
  intro U S h
  rw [topology_eq_restricted] at h ⊢
  rw [Functor.mem_restrictedTopology_iff] at h ⊢
  rw [← Sieve.functorPushforward_comp]
  change S.functorPushforward (Scheme.ProEt.forget Y ⋙ CategoryTheory.Over.pullback f) ∈ (Scheme.proetaleTopology.over X) ((Scheme.ProEt.forget Y ⋙ CategoryTheory.Over.pullback f).obj U)
  rw [Sieve.functorPushforward_comp]
  exact (GrothendieckTopology.coverPreserving_overPullback (J := Scheme.proetaleTopology) f).cover_preserve h

-- Pointwise Kan extension via the universal colimit maps.
private def lanAtColimitIso {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    (L : C ⥤ D) (d : D) :
    ((Functor.whiskeringLeft (CostructuredArrow L d) C Ab.{u+1}).obj
      (CostructuredArrow.proj L d) ⋙ colim) ≅
      L.lan ⋙ (evaluation D Ab.{u+1}).obj d := by
  let coc (F : C ⥤ Ab.{u+1}) := (Functor.LeftExtension.mk (L.leftKanExtension F)
    (L.leftKanExtensionUnit F)).coconeAt d
  let hc (F : C ⥤ Ab.{u+1}) : IsColimit (coc F) :=
    L.isPointwiseLeftKanExtensionLeftKanExtensionUnit F d
  let e (F : C ⥤ Ab.{u+1}) := (colimit.isColimit _).coconePointUniqueUpToIso (hc F)
  refine NatIso.ofComponents e ?_
  intro F G a
  apply colimit.hom_ext
  intro j
  have hF : colimit.ι (CostructuredArrow.proj L d ⋙ F) j ≫ (e F).hom =
      (L.lanUnit.app F).app j.left ≫ (L.lan.obj F).map j.hom :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ (hc F) j
  have hG : colimit.ι (CostructuredArrow.proj L d ⋙ G) j ≫ (e G).hom =
      (L.lanUnit.app G).app j.left ≫ (L.lan.obj G).map j.hom :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ (hc G) j
  change colimit.ι (CostructuredArrow.proj L d ⋙ F) j ≫
      colimMap (Functor.whiskerLeft (CostructuredArrow.proj L d) a) ≫ (e G).hom =
    colimit.ι (CostructuredArrow.proj L d ⋙ F) j ≫ (e F).hom ≫ (L.lan.map a).app d
  rw [ι_colimMap_assoc, hG, reassoc_of% hF]
  change a.app j.left ≫ (L.lanUnit.app G).app j.left ≫
      (L.lan.obj G).map j.hom =
    (L.lanUnit.app F).app j.left ≫ (L.lan.obj F).map j.hom ≫
      (L.lan.map a).app d
  rw [(L.lan.map a).naturality]
  have h := congr_app (L.lanUnit.naturality a) j.left
  change a.app j.left ≫ (L.lanUnit.app G).app j.left =
    (L.lanUnit.app F).app j.left ≫ (L.lan.map a).app (L.obj j.left) at h
  exact (reassoc_of% h) _

/-- Left Kan extension along the opposite of a representably flat functor
is left exact for abelian-group valued presheaves in the larger universe. -/
theorem flatLanPreservesFiniteLimits {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    (L : C ⥤ D) [RepresentablyFlat L] : PreservesFiniteLimits (L.op.lan :
      (Cᵒᵖ ⥤ Ab.{u+1}) ⥤ Dᵒᵖ ⥤ Ab.{u+1}) := by
  apply preservesFiniteLimits_of_evaluation
  intro d
  have : IsFiltered (CostructuredArrow L.op d) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence L d.unop)
  exact preservesFiniteLimits_of_natIso (lanAtColimitIso L.op d)

private instance lanExact : PreservesFiniteLimits ((proBase f).op.lan :
    (Y.ProEtᵒᵖ ⥤ Ab.{u+1}) ⥤ X.ProEtᵒᵖ ⥤ Ab.{u+1}) :=
  flatLanPreservesFiniteLimits (proBase f)

/-- The exact inverse-image functor on the native small pro-étale site. -/
abbrev invImage (f : X ⟶ Y) :
    Sheaf (Scheme.ProEt.topology Y) Ab.{u+1} ⥤ Sheaf (Scheme.ProEt.topology X) Ab.{u+1} :=
  (proBase f).sheafPullback Ab.{u+1} _ _

instance : PreservesFiniteLimits (invImage f) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _
instance : (invImage f).IsLeftAdjoint :=
  ((proBase f).sheafAdjunctionContinuous Ab.{u+1} _ _).isLeftAdjoint
instance : PreservesFiniteColimits (invImage f) := inferInstance
instance : (invImage f).Additive := Functor.additive_of_preserves_binary_products _
end TruthMines.Core.AlgebraicGeometry.EtaleMotives

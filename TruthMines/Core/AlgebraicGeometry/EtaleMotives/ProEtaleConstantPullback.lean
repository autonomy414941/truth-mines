module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleFunctoriality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# Pullback of the constant integral generator

The integral constant sheaf is the first argument of Mathlib's Ext-based
sheaf cohomology. Its inverse-image comparison is an actual isomorphism:
the adjoint comparison on constant sheaves is determined on the
sheafification of the constant presheaf. These comparisons obey the unit
and composition identities.
-/

@[expose] public section

open CategoryTheory Limits Opposite MorphismProperty
open _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : Scheme.{u}}

abbrev terminalProEt (X : Scheme.{u}) : X.ProEt := Scheme.ProEt.mk (𝟙 X)

def isTerminalProEt (X : Scheme.{u}) : IsTerminal (terminalProEt X) :=
  MorphismProperty.Over.mkIdTerminal (@WeaklyEtale : MorphismProperty Scheme.{u}) X

abbrev constantGenerator (X : Scheme.{u}) : proAb X :=
  (constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))

abbrev constantPres (X : Scheme.{u}) : X.ProEtᵒᵖ ⥤ Ab.{u+1} :=
  (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))

abbrev constUnit (X : Scheme.{u}) : constantPres X ⟶ (constantGenerator X).obj :=
  toSheafify (Scheme.ProEt.topology X) (constantPres X)

def constRaw (f : X ⟶ Y) :
    constantPres Y ⟶ ((pushImage f).obj (constantGenerator X)).obj where
  app U := (constUnit X).app ((proBase f).op.obj U)
  naturality U V h := by
    simpa using (constUnit X).naturality ((proBase f).op.map h)

/-- The constant presheaf generator maps to the pushforward of the constant sheaf
by the canonical sheafification map on every base-changed object. -/
def constToPush (f : X ⟶ Y) : constantGenerator Y ⟶ (pushImage f).obj (constantGenerator X) :=
  ⟨sheafifyLift (Scheme.ProEt.topology Y) (constRaw f)
    ((pushImage f).obj (constantGenerator X)).property⟩

@[reassoc]
lemma constToPush_unit (f : X ⟶ Y) (U : Y.ProEtᵒᵖ) :
    (constUnit Y).app U ≫ (constToPush f).hom.app U =
      (constUnit X).app ((proBase f).op.obj U) :=
  congr_app (toSheafify_sheafifyLift _ (constRaw f) _) U

private lemma constHom_ext {A : proAb X} (h k : constantGenerator X ⟶ A)
    (w : ∀ U, (constUnit X).app U ≫ h.hom.app U =
      (constUnit X).app U ≫ k.hom.app U) : h = k := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ A.property
  apply NatTrans.ext
  funext U
  exact w U

lemma constToPush_id (X : Scheme.{u}) :
    constToPush (𝟙 X) = (pushId X).inv.app (constantGenerator X) := by
  apply constHom_ext
  intro U
  rw [constToPush_unit]
  change _ = (constUnit X).app U ≫
    (constantGenerator X).obj.map ((proBaseId X).hom.app U.unop).op
  simpa using ((constUnit X).naturality ((proBaseId X).hom.app U.unop).op)

lemma constToPush_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    constToPush (f ≫ g) =
      constToPush g ≫ (pushImage g).map (constToPush f) ≫
        (pushComp f g).hom.app (constantGenerator X) := by
  apply constHom_ext
  intro U
  rw [constToPush_unit]
  change _ = (constUnit Z).app U ≫ (constToPush g).hom.app U ≫
    (constToPush f).hom.app ((proBase g).op.obj U) ≫
      (constantGenerator X).obj.map ((proBaseComp f g).hom.app U.unop).op
  rw [constToPush_unit_assoc, constToPush_unit_assoc]
  simpa using ((constUnit X).naturality ((proBaseComp f g).hom.app U.unop).op)

abbrev sectionsAt (X : Scheme.{u}) : proAb X ⥤ Ab.{u+1} :=
  (sheafSections (Scheme.ProEt.topology X) Ab.{u+1}).obj (op (terminalProEt X))

def termBaseIso (f : X ⟶ Y) : (proBase f).obj (terminalProEt Y) ≅ terminalProEt X :=
  ((isTerminalProEt Y).isTerminalObj (proBase f)).uniqueUpToIso (isTerminalProEt X)

def sectionsBaseIso (f : X ⟶ Y) : pushImage f ⋙ sectionsAt Y ≅ sectionsAt X :=
  NatIso.ofComponents (fun F => F.obj.mapIso (termBaseIso f).op.symm) (by
    intro F G h
    exact (h.hom.naturality (termBaseIso f).inv.op).symm)

abbrev constAdj (X : Scheme.{u}) :
    constantSheaf (Scheme.ProEt.topology X) Ab.{u+1} ⊣ sectionsAt X :=
  constantSheafAdj _ _ (isTerminalProEt X)

def constPullAdj (f : X ⟶ Y) :
    constantSheaf (Scheme.ProEt.topology Y) Ab.{u+1} ⋙ invImage f ⊣ sectionsAt X :=
  ((constAdj Y).comp (invAdj f)).ofNatIsoRight (sectionsBaseIso f)

def constPullIso (f : X ⟶ Y) :
    (invImage f).obj (constantGenerator Y) ≅ constantGenerator X :=
  ((constPullAdj f).leftAdjointUniq (constAdj X)).app (AddCommGrpCat.of (ULift.{u+1} ℤ))

/-- The canonical constant comparison, expressed as adjoint transposition. -/
def constantForward (f : X ⟶ Y) :
    (invImage f).obj (constantGenerator Y) ⟶ constantGenerator X :=
  transpose f (constToPush f)

private lemma constAdj_unit (X : Scheme.{u}) :
    (constAdj X).unit.app (AddCommGrpCat.of (ULift.{u+1} ℤ)) =
      (constUnit X).app (op (terminalProEt X)) := by
  rw [constAdj, constantSheafAdj, Adjunction.comp_unit_app]
  rfl

lemma constantForward_eq_iso (f : X ⟶ Y) :
    constantForward f = (constPullIso f).hom := by
  apply ((invAdj f).homEquiv _ _).injective
  rw [constantForward, transpose, Equiv.apply_symm_apply]
  apply ((constAdj Y).homEquiv _ _).injective
  apply (cancel_mono ((sectionsBaseIso f).hom.app (constantGenerator X))).mp
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (constPullAdj f) (constAdj X) (AddCommGrpCat.of (ULift.{u+1} ℤ))
  rw [constPullAdj, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at h
  change ((constAdj Y).homEquiv (AddCommGrpCat.of (ULift.{u+1} ℤ))
    ((pushImage f).obj (constantGenerator X)))
      (((invAdj f).homEquiv (constantGenerator Y) (constantGenerator X))
        (constPullIso f).hom) ≫ (sectionsBaseIso f).hom.app (constantGenerator X) =
          (constAdj X).unit.app (AddCommGrpCat.of (ULift.{u+1} ℤ)) at h
  rw [h, Adjunction.homEquiv_apply, constAdj_unit, constAdj_unit]
  change (constUnit Y).app _ ≫ (constToPush f).hom.app _ ≫
    (constantGenerator X).obj.map (termBaseIso f).inv.op = _
  rw [constToPush_unit_assoc]
  change (constUnit X).app (op ((proBase f).obj (terminalProEt Y))) ≫
    (constantGenerator X).obj.map (termBaseIso f).inv.op =
      (constUnit X).app (op (terminalProEt X))
  have hn := (constUnit X).naturality (termBaseIso f).inv.op
  change (𝟙 (AddCommGrpCat.of (ULift.{u+1} ℤ))) ≫
    (constUnit X).app (op (terminalProEt X)) = _ at hn
  exact hn.symm.trans (Category.id_comp _)

instance (f : X ⟶ Y) : IsIso (constantForward f) := by
  rw [constantForward_eq_iso]
  infer_instance

abbrev constantBack (f : X ⟶ Y) :
    constantGenerator X ⟶ (invImage f).obj (constantGenerator Y) :=
  inv (constantForward f)

lemma constantForward_id (X : Scheme.{u}) :
    constantForward (𝟙 X) = (invId X).hom.app (constantGenerator X) := by
  rw [constantForward, constToPush_id]
  simpa using transpose_id (X := X) (𝟙 (constantGenerator X))

lemma constantForward_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    constantForward (f ≫ g) =
      (invComp f g).hom.app (constantGenerator Z) ≫
        (invImage f).map (constantForward g) ≫ constantForward f := by
  rw [constantForward, constToPush_comp, transpose_comp]
  rfl

lemma constantBack_id (X : Scheme.{u}) :
    constantBack (𝟙 X) = (invId X).inv.app (constantGenerator X) := by
  apply (cancel_mono (constantForward (𝟙 X))).mp
  rw [IsIso.inv_hom_id, constantForward_id]
  simp

lemma constantBack_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    constantBack (f ≫ g) =
      constantBack f ≫ (invImage f).map (constantBack g) ≫
      (invComp f g).inv.app (constantGenerator Z) := by
  apply (cancel_mono (constantForward (f ≫ g))).mp
  rw [IsIso.inv_hom_id, constantForward_comp]
  simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

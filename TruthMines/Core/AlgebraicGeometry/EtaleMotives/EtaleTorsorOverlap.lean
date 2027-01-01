module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KummerSheaf
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SiteUnitCocycle

/-! # Transition units on all scheme spans of an étale torsor
The difference of actual torsor sections on a genuine étale double
intersection is a unit of its structure ring. Arbitrary test-scheme
spans obtain that unit by pullback. The triple intersection proves the
composition formula. -/
@[expose] public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

def etaleE (U : X.Etale) : Additive (Γ(U.left,⊤)ˣ) ≃+ (gmSheaf X).obj.obj (op U) :=
  AddEquiv.refl _

theorem etaleEN {U U' : X.Etale} (f : U ⟶ U') (t : Γ(U'.left,⊤)ˣ) :
    (gmSheaf X).obj.map f.op (etaleE U' (.ofMul t)) =
      etaleE U (.ofMul (Units.map f.left.appTop.hom.toMonoidHom t)) := rfl

variable {X A V W W' : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))

abbrev src : X.Etale :=
  SiteUnits.SObj (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

abbrev pair : X.Etale :=
  SiteUnits.PairObj (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

def pairFst : pair m a ⟶ src m a :=
  SiteUnits.pf (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

def pairSnd : pair m a ⟶ src m a :=
  SiteUnits.ps (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

variable (p : T.carrier.obj.obj (op (src m a)))

def overlapUnit : Γ(pullback a a,⊤)ˣ :=
  SiteUnits.overlap (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE T p

def spanUnit (g h : W ⟶ V) (e : g ≫ a = h ≫ a) : Γ(W,⊤)ˣ :=
  SiteUnits.span (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE T p g h e

theorem spanUnit_natural (g h : W ⟶ V) (e : g ≫ a = h ≫ a) (b : W' ⟶ W) :
    Units.map b.appTop.hom.toMonoidHom (spanUnit m a T p g h e) =
      spanUnit m a T p (b ≫ g) (b ≫ h) (by simp [e]) :=
  SiteUnits.span_natural (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE T p g h e b

section EtaleTest
variable (Q : X.Etale) (g h : Q ⟶ src m a)
variable (e : g.left ≫ a = h.left ≫ a)

def pairLift : Q ⟶ pair m a :=
  SiteUnits.liftPair (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance Q g h e

theorem pairLift_fst : pairLift m a Q g h e ≫ pairFst m a = g :=
  SiteUnits.liftPair_fst (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance Q g h e

theorem pairLift_snd : pairLift m a Q g h e ≫ pairSnd m a = h :=
  SiteUnits.liftPair_snd (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance Q g h e

theorem spanUnit_eq_delta :
    Additive.ofMul (spanUnit m a T p g.left h.left e) =
      T.delta (op Q) (T.carrier.obj.map h.op p) (T.carrier.obj.map g.op p) :=
  SiteUnits.span_eq_delta (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p Q g h e

end EtaleTest

theorem spanUnit_self (g : W ⟶ V) :
    spanUnit m a T p g g rfl = 1 :=
  SiteUnits.span_self (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p g

abbrev triple : X.Etale :=
  SiteUnits.TripleObj (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

def tripleFstEt : triple m a ⟶ src m a :=
  SiteUnits.tf (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

def tripleMidEt : triple m a ⟶ src m a :=
  SiteUnits.tm (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

def tripleLstEt : triple m a ⟶ src m a :=
  SiteUnits.tl (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

theorem spanUnit_triple :
    spanUnit m a T p (tripleFst a) (tripleMid a) (tripleFst_mid a) *
      spanUnit m a T p (tripleMid a) (tripleLst a) (tripleMid_lst a) =
      spanUnit m a T p (tripleFst a) (tripleLst a) (tripleFst_lst a) :=
  SiteUnits.span_triple (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p

theorem spanUnit_comp (g h k : W ⟶ V) (e : g ≫ a = h ≫ a) (e' : h ≫ a = k ≫ a) :
    spanUnit m a T p g h e * spanUnit m a T p h k e' =
      spanUnit m a T p g k (e.trans e') :=
  SiteUnits.span_comp (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p g h k e e'

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X A V A' V' W : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (p : T.carrier.obj.obj (op (src m a)))
variable (i : A' ⟶ A) [Etale i] (a' : V' ⟶ A') [Etale a'] (j : V' ⟶ V)
variable (w : j ≫ a = a' ≫ i)

def srcBaseChangeArrow : src (i ≫ m) a' ⟶ src m a :=
  SiteUnits.srcBaseArrow (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance i inferInstance a' inferInstance j w

abbrev baseChangedPoint : T.carrier.obj.obj (op (src (i ≫ m) a')) :=
  SiteUnits.basePoint (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance T p i inferInstance a' inferInstance j w

include w in
theorem baseChangeSpanEq (g h : W ⟶ V') (e : g ≫ a' = h ≫ a') :
    (g ≫ j) ≫ a = (h ≫ j) ≫ a :=
  UnitCocycle.rebasedEq i a' j w g h e

theorem overlapUnit_baseChange :
    overlapUnit (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) =
    spanUnit m a T p (pullback.fst a' a' ≫ j) (pullback.snd a' a' ≫ j)
      (baseChangeSpanEq a i a' j w _ _ pullback.condition) :=
  SiteUnits.overlap_rebase (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p i inferInstance a' inferInstance j w

theorem spanUnit_baseChange (g h : W ⟶ V') (e : g ≫ a' = h ≫ a') :
    spanUnit (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) g h e =
      spanUnit m a T p (g ≫ j) (h ≫ j) (baseChangeSpanEq a i a' j w g h e) :=
  SiteUnits.span_rebase (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p i inferInstance a' inferInstance j w g h e

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X A V : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X)) (p : T.carrier.obj.obj (op (src m a)))

/-- The unit cocycle of a genuine small étale torsor. -/
def etaleTorsorCocycle : UnitCocycle a :=
  SiteUnits.ofTorsor (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

module
public import TruthMines.Core.Geometry.EtaleMotives.KummerSheaf
public import TruthMines.Core.Geometry.EtaleMotives.SheafTorsorClassification

/-! # Transition units on all scheme spans of an étale torsor
The difference of actual torsor sections on a genuine étale double
intersection is a unit of its structure ring. Arbitrary test-scheme
spans obtain that unit by pullback. The triple intersection proves the
composition formula. -/
@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TruthMines.Core.Geometry.EtaleMotives
noncomputable section
universe u
namespace TruthMines.Core.Geometry.EtaleMotives.PicardDescent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X A V W W' : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))

abbrev src : X.Etale := Scheme.Etale.mk (a ≫ m)

abbrev pair : X.Etale := Scheme.Etale.mk (pullback.fst a a ≫ (a ≫ m))

def pairFst : pair m a ⟶ src m a :=
  MorphismProperty.Over.homMk (pullback.fst a a) rfl

def pairSnd : pair m a ⟶ src m a :=
  MorphismProperty.Over.homMk (pullback.snd a a) (by
    change pullback.snd a a ≫ a ≫ m = pullback.fst a a ≫ a ≫ m
    simp only [← Category.assoc, pullback.condition])

variable (p : T.carrier.obj.obj (op (src m a)))

def overlapUnit : Γ(pullback a a,⊤)ˣ :=
  Additive.toMul (T.delta (op (pair m a)) (T.carrier.obj.map (pairSnd m a).op p)
    (T.carrier.obj.map (pairFst m a).op p))

def spanUnit (g h : W ⟶ V) (e : g ≫ a = h ≫ a) : Γ(W,⊤)ˣ :=
  Units.map (pullback.lift g h e).appTop.hom.toMonoidHom (overlapUnit m a T p)

theorem spanUnit_natural (g h : W ⟶ V) (e : g ≫ a = h ≫ a) (b : W' ⟶ W) :
    Units.map b.appTop.hom.toMonoidHom (spanUnit m a T p g h e) =
      spanUnit m a T p (b ≫ g) (b ≫ h) (by simp [e]) := by
  apply Units.ext
  change b.appTop ((pullback.lift g h e).appTop _) =
    (pullback.lift (b ≫ g) (b ≫ h) _).appTop _
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
  have H : b ≫ pullback.lift g h e = pullback.lift (b ≫ g) (b ≫ h) (by simp [e]) := by
    apply pullback.hom_ext <;> simp
  rw [H]

section EtaleTest
variable (Q : X.Etale) (g h : Q ⟶ src m a)
variable (e : g.left ≫ a = h.left ≫ a)

def pairLift : Q ⟶ pair m a :=
  MorphismProperty.Over.homMk (pullback.lift g.left h.left e)
    (by
      change pullback.lift g.left h.left e ≫ pullback.fst a a ≫ a ≫ m = Q.hom
      rw [← Category.assoc (pullback.lift g.left h.left e) (pullback.fst a a), pullback.lift_fst]
      exact MorphismProperty.Over.w g)

theorem pairLift_fst : pairLift m a Q g h e ≫ pairFst m a = g := by
  apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
  exact pullback.lift_fst _ _ _

theorem pairLift_snd : pairLift m a Q g h e ≫ pairSnd m a = h := by
  apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
  exact pullback.lift_snd _ _ _

theorem spanUnit_eq_delta :
    Additive.ofMul (spanUnit m a T p g.left h.left e) =
      T.delta (op Q) (T.carrier.obj.map h.op p) (T.carrier.obj.map g.op p) := by
  have H := T.delta_map (pairLift m a Q g h e).op (T.carrier.obj.map (pairSnd m a).op p)
    (T.carrier.obj.map (pairFst m a).op p)
  change Additive.ofMul (spanUnit m a T p g.left h.left e) = _ at H
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, pairLift_snd,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, pairLift_fst] at H
  exact H

end EtaleTest

theorem spanUnit_self (g : W ⟶ V) :
    spanUnit m a T p g g rfl = 1 := by
  have h := spanUnit_eq_delta m a T p (src m a) (𝟙 _) (𝟙 _) (rfl : (𝟙 V) ≫ a = (𝟙 V) ≫ a)
  rw [T.delta_self] at h
  have hu : spanUnit m a T p (𝟙 V) (𝟙 V) rfl = 1 := h
  have H := spanUnit_natural m a T p (𝟙 V) (𝟙 V) rfl g
  rw [hu, map_one] at H
  simpa using H.symm

abbrev tripleScheme := pullback (pullback.fst a a ≫ a) a
abbrev tripleFst : tripleScheme a ⟶ V := pullback.fst (pullback.fst a a ≫ a) a ≫ pullback.fst a a
abbrev tripleMid : tripleScheme a ⟶ V := pullback.fst (pullback.fst a a ≫ a) a ≫ pullback.snd a a
abbrev tripleLst : tripleScheme a ⟶ V := pullback.snd (pullback.fst a a ≫ a) a

theorem tripleFst_mid : tripleFst a ≫ a = tripleMid a ≫ a := by
  simp only [tripleFst,tripleMid, Category.assoc, pullback.condition]
theorem tripleFst_lst : tripleFst a ≫ a = tripleLst a ≫ a := by
  change (pullback.fst (pullback.fst a a ≫ a) a ≫ pullback.fst a a) ≫ a =
    pullback.snd (pullback.fst a a ≫ a) a ≫ a
  rw [Category.assoc]
  exact pullback.condition
theorem tripleMid_lst : tripleMid a ≫ a = tripleLst a ≫ a :=
  (tripleFst_mid a).symm.trans (tripleFst_lst a)

abbrev triple : X.Etale := Scheme.Etale.mk (tripleFst a ≫ (a ≫ m))
def tripleFstEt : triple m a ⟶ src m a := MorphismProperty.Over.homMk (tripleFst a) rfl
def tripleMidEt : triple m a ⟶ src m a :=
  MorphismProperty.Over.homMk (tripleMid a) (by
    change tripleMid a ≫ a ≫ m = tripleFst a ≫ a ≫ m
    simp only [←Category.assoc, tripleFst_mid])
def tripleLstEt : triple m a ⟶ src m a :=
  MorphismProperty.Over.homMk (tripleLst a) (by
    change tripleLst a ≫ a ≫ m = tripleFst a ≫ a ≫ m
    simp only [←Category.assoc, tripleFst_lst])

theorem spanUnit_triple :
    spanUnit m a T p (tripleFst a) (tripleMid a) (tripleFst_mid a) *
      spanUnit m a T p (tripleMid a) (tripleLst a) (tripleMid_lst a) =
      spanUnit m a T p (tripleFst a) (tripleLst a) (tripleFst_lst a) := by
  let G := (gmSheaf X).obj.obj (op (triple m a))
  let E : Γ(tripleScheme a,⊤)ˣ ≃ G := Additive.ofMul
  apply E.injective
  have hmul (r s : Γ(tripleScheme a,⊤)ˣ) : E (r*s) = E r + E s := rfl
  rw [hmul]
  have h1 := spanUnit_eq_delta m a T p (triple m a) (tripleFstEt m a) (tripleMidEt m a) (tripleFst_mid a)
  have h2 := spanUnit_eq_delta m a T p (triple m a) (tripleMidEt m a) (tripleLstEt m a) (tripleMid_lst a)
  have h3 := spanUnit_eq_delta m a T p (triple m a) (tripleFstEt m a) (tripleLstEt m a) (tripleFst_lst a)
  change E (spanUnit m a T p (tripleFst a) (tripleMid a) _) = _ at h1
  change E (spanUnit m a T p (tripleMid a) (tripleLst a) _) = _ at h2
  change E (spanUnit m a T p (tripleFst a) (tripleLst a) _) = _ at h3
  rw [h1, h2, h3, add_comm, T.delta_add]

theorem spanUnit_comp (g h k : W ⟶ V) (e : g ≫ a = h ≫ a) (e' : h ≫ a = k ≫ a) :
    spanUnit m a T p g h e * spanUnit m a T p h k e' =
      spanUnit m a T p g k (e.trans e') := by
  let b : W ⟶ tripleScheme a := pullback.lift (pullback.lift g h e) k (by simp [e,e'])
  have hb1 : b ≫ tripleFst a = g := by simp [b,tripleFst]
  have hb2 : b ≫ tripleMid a = h := by simp [b,tripleMid]
  have hb3 : b ≫ tripleLst a = k := by simp [b,tripleLst]
  have E := congrArg (Units.map b.appTop.hom.toMonoidHom) (spanUnit_triple m a T p)
  rw [map_mul, spanUnit_natural, spanUnit_natural, spanUnit_natural] at E
  simpa [hb1,hb2,hb3] using E

end TruthMines.Core.Geometry.EtaleMotives.PicardDescent

namespace TruthMines.Core.Geometry.EtaleMotives.PicardDescent

variable {X A V A' V' W : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (p : T.carrier.obj.obj (op (src m a)))
variable (i : A' ⟶ A) [Etale i] (a' : V' ⟶ A') [Etale a'] (j : V' ⟶ V)
variable (w : j ≫ a = a' ≫ i)

def srcBaseChangeArrow : src (i ≫ m) a' ⟶ src m a :=
  MorphismProperty.Over.homMk j (by
    change j ≫ a ≫ m = a' ≫ i ≫ m
    rw [← Category.assoc, w, Category.assoc])

abbrev baseChangedPoint : T.carrier.obj.obj (op (src (i ≫ m) a')) :=
  T.carrier.obj.map (srcBaseChangeArrow m a i a' j w).op p

include w in
theorem baseChangeSpanEq (g h : W ⟶ V') (e : g ≫ a' = h ≫ a') :
    (g ≫ j) ≫ a = (h ≫ j) ≫ a := by
  rw [Category.assoc, Category.assoc, w, ← Category.assoc g a' i, ← Category.assoc h a' i, e]

theorem overlapUnit_baseChange :
    overlapUnit (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) =
    spanUnit m a T p (pullback.fst a' a' ≫ j) (pullback.snd a' a' ≫ j)
      (baseChangeSpanEq a i a' j w _ _ pullback.condition) := by
  let Q := pair (i ≫ m) a'
  let f : Q ⟶ src m a := pairFst (i ≫ m) a' ≫ srcBaseChangeArrow m a i a' j w
  let g : Q ⟶ src m a := pairSnd (i ≫ m) a' ≫ srcBaseChangeArrow m a i a' j w
  have h : f.left ≫ a = g.left ≫ a :=
    baseChangeSpanEq a i a' j w _ _ pullback.condition
  have H := spanUnit_eq_delta m a T p Q f g h
  change Additive.ofMul (spanUnit m a T p (pullback.fst a' a' ≫ j)
    (pullback.snd a' a' ≫ j) _) = _ at H
  let E : Γ(pullback a' a',⊤)ˣ ≃ (gmSheaf X).obj.obj (op Q) :=
    Additive.ofMul
  apply E.injective
  change E (overlapUnit (i ≫ m) a' T (baseChangedPoint m a T p i a' j w)) =
    E (spanUnit m a T p (pullback.fst a' a' ≫ j) (pullback.snd a' a' ≫ j) _)
  change E _ = _ at H
  rw [H]
  change T.delta (op Q) (T.carrier.obj.map (pairSnd (i ≫ m) a').op
      (T.carrier.obj.map (srcBaseChangeArrow m a i a' j w).op p))
    (T.carrier.obj.map (pairFst (i ≫ m) a').op
      (T.carrier.obj.map (srcBaseChangeArrow m a i a' j w).op p)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]

theorem spanUnit_baseChange (g h : W ⟶ V') (e : g ≫ a' = h ≫ a') :
    spanUnit (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) g h e =
      spanUnit m a T p (g ≫ j) (h ≫ j) (baseChangeSpanEq a i a' j w g h e) := by
  let b := pullback.lift g h e
  change Units.map b.appTop.hom.toMonoidHom
    (overlapUnit (i ≫ m) a' T (baseChangedPoint m a T p i a' j w)) = _
  rw [overlapUnit_baseChange]
  have H := spanUnit_natural m a T p (pullback.fst a' a' ≫ j) (pullback.snd a' a' ≫ j)
    (baseChangeSpanEq a i a' j w _ _ pullback.condition) b
  have hg : b ≫ (pullback.fst a' a' ≫ j) = g ≫ j := by
    rw [← Category.assoc, pullback.lift_fst]
  have hh : b ≫ (pullback.snd a' a' ≫ j) = h ≫ j := by
    rw [← Category.assoc, pullback.lift_snd]
  exact H.trans (by congr 1 <;> assumption)

end TruthMines.Core.Geometry.EtaleMotives.PicardDescent

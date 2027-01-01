module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.UnitCocycleDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SheafTorsorClassification
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-! # Torsors and multiplicative descent data
The native double-overlap, triple-overlap and sheaf gluing arguments work
for any morphism property stable under composition and base change, with
actual global-unit coefficients in any equivalent additive universe. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

namespace SiteUnits

universe v
open MorphismProperty
variable {X A V W W' : Scheme.{u}}
variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]
variable (m : A ⟶ X) (hm : P m) (a : V ⟶ A) (ha : P a)
variable {J : GrothendieckTopology (P.Over ⊤ X)} {B : Sheaf J Ab.{v}}

abbrev SObj : P.Over ⊤ X := MorphismProperty.Over.mk (P := P) ⊤ (a ≫ m) (P.comp_mem _ _ ha hm)

abbrev PairObj : P.Over ⊤ X :=
  MorphismProperty.Over.mk (P := P) ⊤ (pullback.fst a a ≫ a ≫ m)
    (P.comp_mem _ _ (P.pullback_fst a a ha) (P.comp_mem _ _ ha hm))

def pf : PairObj P m hm a ha ⟶ SObj P m hm a ha :=
  MorphismProperty.Over.homMk (pullback.fst a a) rfl

def ps : PairObj P m hm a ha ⟶ SObj P m hm a ha :=
  MorphismProperty.Over.homMk (pullback.snd a a) (by
    change pullback.snd a a ≫ a ≫ m = pullback.fst a a ≫ a ≫ m
    simp only [← Category.assoc,pullback.condition])

variable (E : ∀ U : P.Over ⊤ X, Additive (Γ(U.left,⊤)ˣ) ≃+ B.obj.obj (op U))
variable (EN : ∀ {U U' : P.Over ⊤ X} (f : U ⟶ U') (t : Γ(U'.left,⊤)ˣ),
  B.obj.map f.op (E U' (.ofMul t)) = E U (.ofMul (Units.map f.left.appTop.hom.toMonoidHom t)))
variable (T : AdditiveSheafTorsor J B) (p : T.carrier.obj.obj (op (SObj P m hm a ha)))

def overlap : Γ(pullback a a,⊤)ˣ :=
  Additive.toMul ((E (PairObj P m hm a ha)).symm
    (T.delta (op (PairObj P m hm a ha)) (T.carrier.obj.map (ps P m hm a ha).op p)
      (T.carrier.obj.map (pf P m hm a ha).op p)))

def span (g h : W ⟶ V) (e : g ≫ a = h ≫ a) : Γ(W,⊤)ˣ :=
  Units.map (pullback.lift g h e).appTop.hom.toMonoidHom (overlap P m hm a ha E T p)

theorem span_natural (g h : W ⟶ V) (e : g ≫ a = h ≫ a) (b : W' ⟶ W) :
    Units.map b.appTop.hom.toMonoidHom (span P m hm a ha E T p g h e) =
      span P m hm a ha E T p (b ≫ g) (b ≫ h) (by simp [e]) := by
  apply Units.ext
  change b.appTop ((pullback.lift g h e).appTop _) =
    (pullback.lift (b ≫ g) (b ≫ h) _).appTop _
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
  have H : b ≫ pullback.lift g h e = pullback.lift (b ≫ g) (b ≫ h) (by simp [e]) := by
    apply pullback.hom_ext <;> simp
  rw [H]

section Test
variable (Q : P.Over ⊤ X) (g h : Q ⟶ SObj P m hm a ha)
variable (e : g.left ≫ a = h.left ≫ a)

def liftPair : Q ⟶ PairObj P m hm a ha :=
  MorphismProperty.Over.homMk (pullback.lift g.left h.left e)
    (by
      change pullback.lift g.left h.left e ≫ pullback.fst a a ≫ a ≫ m = Q.hom
      rw [← Category.assoc (pullback.lift g.left h.left e) (pullback.fst a a),pullback.lift_fst]
      exact MorphismProperty.Over.w g)

theorem liftPair_fst : liftPair P m hm a ha Q g h e ≫ pf P m hm a ha = g := by
  apply (MorphismProperty.Over.forget P ⊤ X ⋙ CategoryTheory.Over.forget X).map_injective
  exact pullback.lift_fst _ _ _

theorem liftPair_snd : liftPair P m hm a ha Q g h e ≫ ps P m hm a ha = h := by
  apply (MorphismProperty.Over.forget P ⊤ X ⋙ CategoryTheory.Over.forget X).map_injective
  exact pullback.lift_snd _ _ _

include EN in
theorem span_eq_delta :
    E Q (.ofMul (span P m hm a ha E T p g.left h.left e)) =
      T.delta (op Q) (T.carrier.obj.map h.op p) (T.carrier.obj.map g.op p) := by
  have H := T.delta_map (liftPair P m hm a ha Q g h e).op
    (T.carrier.obj.map (ps P m hm a ha).op p) (T.carrier.obj.map (pf P m hm a ha).op p)
  have HV : E (PairObj P m hm a ha) (.ofMul (overlap P m hm a ha E T p)) = _ :=
    AddEquiv.apply_symm_apply _ _
  rw [← HV, EN] at H
  change E Q (.ofMul (span P m hm a ha E T p g.left h.left e)) = _ at H
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, liftPair_snd,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, liftPair_fst] at H
  exact H
end Test

include EN in
theorem span_self (g : W ⟶ V) : span P m hm a ha E T p g g rfl = 1 := by
  have h := span_eq_delta P m hm a ha E EN T p (SObj P m hm a ha) (𝟙 _) (𝟙 _) rfl
  rw [T.delta_self] at h
  have hu : span P m hm a ha E T p (𝟙 V) (𝟙 V) rfl = 1 := by
    apply (Additive.ofMul : Γ(V,⊤)ˣ ≃ Additive (Γ(V,⊤)ˣ)).injective
    apply (E (SObj P m hm a ha)).injective
    exact h.trans ((E (SObj P m hm a ha)).map_zero).symm
  have H := span_natural P m hm a ha E T p (𝟙 V) (𝟙 V) rfl g
  rw [hu,map_one] at H
  simpa using H.symm

abbrev TripleObj : P.Over ⊤ X :=
  MorphismProperty.Over.mk (P := P) ⊤ (tripleFst a ≫ a ≫ m)
    (P.comp_mem _ _ (P.comp_mem _ _ (P.pullback_fst _ _ ha) (P.pullback_fst _ _ ha))
      (P.comp_mem _ _ ha hm))

def tf : TripleObj P m hm a ha ⟶ SObj P m hm a ha :=
  MorphismProperty.Over.homMk (tripleFst a) rfl
def tm : TripleObj P m hm a ha ⟶ SObj P m hm a ha :=
  MorphismProperty.Over.homMk (tripleMid a) (by
    change tripleMid a ≫ a ≫ m = tripleFst a ≫ a ≫ m
    simp only [← Category.assoc,tripleFst_mid])
def tl : TripleObj P m hm a ha ⟶ SObj P m hm a ha :=
  MorphismProperty.Over.homMk (tripleLst a) (by
    change tripleLst a ≫ a ≫ m = tripleFst a ≫ a ≫ m
    simp only [← Category.assoc,tripleFst_lst])

include EN in
theorem span_triple :
    span P m hm a ha E T p (tripleFst a) (tripleMid a) (tripleFst_mid a) *
      span P m hm a ha E T p (tripleMid a) (tripleLst a) (tripleMid_lst a) =
      span P m hm a ha E T p (tripleFst a) (tripleLst a) (tripleFst_lst a) := by
  let G := B.obj.obj (op (TripleObj P m hm a ha))
  let D : Γ(tripleScheme a,⊤)ˣ ≃ G := Additive.ofMul.trans (E (TripleObj P m hm a ha)).toEquiv
  apply D.injective
  have Hmul (r s : Γ(tripleScheme a,⊤)ˣ) : D (r*s) = D r + D s :=
    (E (TripleObj P m hm a ha)).map_add _ _
  rw [Hmul]
  have h1 := span_eq_delta P m hm a ha E EN T p (TripleObj P m hm a ha)
    (tf P m hm a ha) (tm P m hm a ha) (tripleFst_mid a)
  have h2 := span_eq_delta P m hm a ha E EN T p (TripleObj P m hm a ha)
    (tm P m hm a ha) (tl P m hm a ha) (tripleMid_lst a)
  have h3 := span_eq_delta P m hm a ha E EN T p (TripleObj P m hm a ha)
    (tf P m hm a ha) (tl P m hm a ha) (tripleFst_lst a)
  change D (span P m hm a ha E T p (tripleFst a) (tripleMid a) _) = _ at h1
  change D (span P m hm a ha E T p (tripleMid a) (tripleLst a) _) = _ at h2
  change D (span P m hm a ha E T p (tripleFst a) (tripleLst a) _) = _ at h3
  rw [h1,h2,h3,add_comm,T.delta_add]

include EN in
theorem span_comp (g h k : W ⟶ V) (e : g ≫ a = h ≫ a) (e' : h ≫ a = k ≫ a) :
    span P m hm a ha E T p g h e * span P m hm a ha E T p h k e' =
      span P m hm a ha E T p g k (e.trans e') := by
  let b : W ⟶ tripleScheme a := pullback.lift (pullback.lift g h e) k (by simp [e,e'])
  have hb1 : b ≫ tripleFst a = g := by simp [b,tripleFst]
  have hb2 : b ≫ tripleMid a = h := by simp [b,tripleMid]
  have hb3 : b ≫ tripleLst a = k := by simp [b,tripleLst]
  have H := congrArg (Units.map b.appTop.hom.toMonoidHom) (span_triple P m hm a ha E EN T p)
  rw [map_mul,span_natural,span_natural,span_natural] at H
  simpa [hb1,hb2,hb3] using H

def ofTorsor : UnitCocycle a where
  val := span P m hm a ha E T p
  natural := span_natural P m hm a ha E T p
  self := span_self P m hm a ha E EN T p
  comp := span_comp P m hm a ha E EN T p

section Rebase
variable {A' V' : Scheme.{u}} (i : A' ⟶ A) (hi : P i) (a' : V' ⟶ A') (ha' : P a')
  (j : V' ⟶ V) (w : j ≫ a = a' ≫ i)

abbrev hm' : P (i ≫ m) := P.comp_mem _ _ hi hm

def srcBaseArrow : SObj P (i ≫ m) (hm' P m hm i hi) a' ha' ⟶ SObj P m hm a ha :=
  MorphismProperty.Over.homMk j (by
    change j ≫ a ≫ m = a' ≫ i ≫ m
    rw [← Category.assoc,w,Category.assoc])

abbrev basePoint :
    T.carrier.obj.obj (op (SObj P (i ≫ m) (hm' P m hm i hi) a' ha')) :=
  T.carrier.obj.map (srcBaseArrow P m hm a ha i hi a' ha' j w).op p

include EN in
theorem overlap_rebase :
    overlap P (i ≫ m) (hm' P m hm i hi) a' ha' E T
      (basePoint P m hm a ha T p i hi a' ha' j w) =
    span P m hm a ha E T p (pullback.fst a' a' ≫ j) (pullback.snd a' a' ≫ j)
      (UnitCocycle.rebasedEq i a' j w _ _ pullback.condition) := by
  let Q := PairObj P (i ≫ m) (hm' P m hm i hi) a' ha'
  let f : Q ⟶ SObj P m hm a ha := pf P (i ≫ m) (hm' P m hm i hi) a' ha' ≫
    srcBaseArrow P m hm a ha i hi a' ha' j w
  let g : Q ⟶ SObj P m hm a ha := ps P (i ≫ m) (hm' P m hm i hi) a' ha' ≫
    srcBaseArrow P m hm a ha i hi a' ha' j w
  have h : f.left ≫ a = g.left ≫ a := UnitCocycle.rebasedEq i a' j w _ _ pullback.condition
  have H := span_eq_delta P m hm a ha E EN T p Q f g h
  change E Q (.ofMul (span P m hm a ha E T p (pullback.fst a' a' ≫ j)
    (pullback.snd a' a' ≫ j) _)) = _ at H
  apply (Additive.ofMul : Γ(pullback a' a',⊤)ˣ ≃ Additive (Γ(pullback a' a',⊤)ˣ)).injective
  apply (E Q).injective
  have H0 : E Q (.ofMul (overlap P (i ≫ m) (hm' P m hm i hi) a' ha' E T
      (basePoint P m hm a ha T p i hi a' ha' j w))) = _ := AddEquiv.apply_symm_apply _ _
  refine H0.trans (Eq.trans ?_ H.symm)
  change T.delta (op Q) (T.carrier.obj.map (ps P (i ≫ m) (hm' P m hm i hi) a' ha').op
      (T.carrier.obj.map (srcBaseArrow P m hm a ha i hi a' ha' j w).op p))
    (T.carrier.obj.map (pf P (i ≫ m) (hm' P m hm i hi) a' ha').op
      (T.carrier.obj.map (srcBaseArrow P m hm a ha i hi a' ha' j w).op p)) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,
    ← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp]

include EN in
theorem span_rebase (g h : W ⟶ V') (e : g ≫ a' = h ≫ a') :
    span P (i ≫ m) (hm' P m hm i hi) a' ha' E T
      (basePoint P m hm a ha T p i hi a' ha' j w) g h e =
    span P m hm a ha E T p (g ≫ j) (h ≫ j) (UnitCocycle.rebasedEq i a' j w g h e) := by
  let b := pullback.lift g h e
  change Units.map b.appTop.hom.toMonoidHom (overlap P (i ≫ m) (hm' P m hm i hi) a' ha' E T
    (basePoint P m hm a ha T p i hi a' ha' j w)) = _
  rw [overlap_rebase P m hm a ha E EN T p i hi a' ha' j w]
  have H := span_natural P m hm a ha E T p
    (pullback.fst a' a' ≫ j) (pullback.snd a' a' ≫ j)
    (UnitCocycle.rebasedEq i a' j w _ _ pullback.condition) b
  have hg : b ≫ (pullback.fst a' a' ≫ j) = g ≫ j := by rw [← Category.assoc,pullback.lift_fst]
  have hh : b ≫ (pullback.snd a' a' ≫ j) = h ≫ j := by rw [← Category.assoc,pullback.lift_snd]
  exact H.trans (by congr 1 <;> assumption)

theorem cocycle_rebase :
    ofTorsor P (i ≫ m) (hm' P m hm i hi) a' ha' E EN T
      (basePoint P m hm a ha T p i hi a' ha' j w) =
      (ofTorsor P m hm a ha E EN T p).rebase i a' j w := by
  apply UnitCocycle.ext_val
  intro W g h e
  exact span_rebase P m hm a ha E EN T p i hi a' ha' j w g h e
end Rebase

section TrivialPoint

abbrev baseObj : P.Over ⊤ X := MorphismProperty.Over.mk (P := P) ⊤ m hm

def coverArrow : SObj P m hm a ha ⟶ baseObj P m hm :=
  MorphismProperty.Over.homMk a rfl

variable (d : (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a)).obj (unit A) ≅
  (ofTorsor P m hm a ha E EN T p).datum)
variable (hc : Sieve.generate (Presieve.singleton (coverArrow P m hm a ha)) ∈ J (baseObj P m hm))

include d hc in
theorem point_of_trivial :
    Nonempty (T.carrier.obj.obj (op (baseObj P m hm))) := by
  let f := coverArrow P m hm a ha
  let C := ofTorsor P m hm a ha E EN T p
  let r := frameUnit a (datumComponentIso a d)
  let y := T.act (op (SObj P m hm a ha)) (E (SObj P m hm a ha) (Additive.ofMul r)) p
  have hS : Presieve.IsSheafFor T.carrier.obj (Presieve.singleton f) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact (isSheaf_iff_isSheaf_of_type _ _).1 T.carrier.property _ hc
  obtain ⟨z,hz,_⟩ := (Presieve.isSheafFor_singleton (P := T.carrier.obj)).1 hS y (by
    intro Q g h eq
    have eq' : g.left ≫ a = h.left ≫ a :=
      (MorphismProperty.Over.forget P ⊤ X ⋙ CategoryTheory.Over.forget X).congr_map eq
    have H := C.frame_matching d g.left h.left eq'
    change Units.map g.left.appTop.hom.toMonoidHom r * span P m hm a ha E T p g.left h.left eq' =
      Units.map h.left.appTop.hom.toMonoidHom r at H
    have J' := span_eq_delta P m hm a ha E EN T p Q g h eq'
    have H' := congrArg (fun u : Γ(Q.left,⊤)ˣ => E Q (Additive.ofMul u)) H
    change E Q (Additive.ofMul (Units.map g.left.appTop.hom.toMonoidHom r) +
      Additive.ofMul (span P m hm a ha E T p g.left h.left eq')) = _ at H'
    rw [map_add,J'] at H'
    change T.carrier.obj.map g.op (T.act _ _ p) = T.carrier.obj.map h.op (T.act _ _ p)
    rw [T.map_act,T.map_act,EN,EN]
    have hh := T.delta_spec (op Q) (T.carrier.obj.map h.op p) (T.carrier.obj.map g.op p)
    rw [← hh,← T.act_add]
    exact congrArg (fun t => T.act (op Q) t (T.carrier.obj.map h.op p)) H')
  exact ⟨z⟩

end TrivialPoint
end SiteUnits


end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

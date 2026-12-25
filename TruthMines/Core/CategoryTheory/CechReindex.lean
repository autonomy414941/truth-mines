module

public import TruthMines.Core.CategoryTheory.RestrictedAdjunction
public import TruthMines.Core.CategoryTheory.DescentMates
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-!
# Restriction and reindexing of geometric Cech descent data
-/

@[expose] public section

noncomputable section

section
universe u v u' v' w z t
open CategoryTheory Bicategory Opposite Limits
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
namespace TruthMines.Core.CategoryTheory.ReindexCech
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type u} [Bicategory.{z,v} B] {C : Type u'} [Category.{v'} C]
  {D : Type t} [Bicategory D]
  (H : B ⥤ᵖ LocallyDiscrete C) (G : LocallyDiscrete C ⥤ᵖ D)

theorem comp_mapComp' {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (h : f ≫ g = k) :
    (H.comp G).mapComp' f g k h =
      G.mapComp' (H.map f) (H.map g) (H.map k)
        (IsDiscrete.eq_of_hom (H.mapComp' f g k h).inv) := by
  apply Iso.ext
  change G.map₂ (H.map₂ (eqToHom h.symm)) ≫
    (G.map₂ (H.mapComp f g).hom ≫ (G.mapComp (H.map f) (H.map g)).hom) =
      G.map₂ (eqToHom (IsDiscrete.eq_of_hom (H.mapComp' f g k h).hom)) ≫ (G.mapComp (H.map f) (H.map g)).hom
  rw [← Category.assoc, ← G.map₂_comp]
  congr 1
  apply congrArg G.map₂
  exact Subsingleton.elim _ _

section Restriction
variable {C : Type u} [Category.{v} C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,t})
variable (P : ∀ x : LocallyDiscrete Cᵒᵖ, ObjectProperty (F.obj x))
variable (h : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (M : F.obj a),
  P a M → P b ((F.map f).toFunctor.obj M))

theorem restricted_mapComp'_hom {a b c : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (hk : f ≫ g = k)
    (M : (P a).FullSubcategory) :
    (((restrictPseudofunctor F P @h).mapComp' f g k hk).hom.toNatTrans.app M).hom =
      (F.mapComp' f g k hk).hom.toNatTrans.app M.obj := by
  subst k
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem restricted_mapComp'_inv {a b c : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (hk : f ≫ g = k)
    (M : (P a).FullSubcategory) :
    (((restrictPseudofunctor F P @h).mapComp' f g k hk).inv.toNatTrans.app M).hom =
      (F.mapComp' f g k hk).inv.toNatTrans.app M.obj := by
  subst k
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem restricted_pullHom {X₁ X₂ Y Y' : C}
    {M₁ : (P (.mk (op X₁))).FullSubcategory} {M₂ : (P (.mk (op X₂))).FullSubcategory}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((restrictPseudofunctor F P @h).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((restrictPseudofunctor F P @h).map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    (pullHom (F := restrictPseudofunctor F P @h) φ g gf₁ gf₂ h₁ h₂).hom =
      pullHom (F := F) φ.hom g gf₁ gf₂ h₁ h₂ := by
  unfold pullHom
  change (((restrictPseudofunctor F P @h).mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
    (congrArg (fun z ↦ z.op.toLoc) h₁)).hom.toNatTrans.app M₁).hom ≫
      (F.map g.op.toLoc).toFunctor.map φ.hom ≫
      (((restrictPseudofunctor F P @h).mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
        (congrArg (fun z ↦ z.op.toLoc) h₂)).inv.toNatTrans.app M₂).hom = _
  erw [restricted_mapComp'_hom, restricted_mapComp'_inv]
  rfl

end Restriction


section Chosen
variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
  (J : C₁ ⥤ C₂)
variable (hJ : ∀ {S A B P : C₁} {a : A ⟶ S} {b : B ⟶ S} {p : P ⟶ A} {q : P ⟶ B},
  IsPullback p q a b → IsPullback (J.map p) (J.map q) (J.map a) (J.map b))

def mapChosen {S A B : C₁} {a : A ⟶ S} {b : B ⟶ S}
    (sq : ChosenPullback a b) : ChosenPullback (J.map a) (J.map b) where
  pullback := J.obj sq.pullback
  p₁ := J.map sq.p₁
  p₂ := J.map sq.p₂
  p := J.map sq.p
  condition := (hJ sq.isPullback).w
  isLimit := (hJ sq.isPullback).isLimit
  hp₁ := by rw [← J.map_comp, sq.hp₁]

def mapChosen₃ {S A B D : C₁} {a : A ⟶ S} {b : B ⟶ S} {d : D ⟶ S}
    {sq₁₂ : ChosenPullback a b} {sq₂₃ : ChosenPullback b d} {sq₁₃ : ChosenPullback a d}
    (sq : ChosenPullback₃ sq₁₂ sq₂₃ sq₁₃) :
    ChosenPullback₃ (mapChosen J @hJ sq₁₂) (mapChosen J @hJ sq₂₃) (mapChosen J @hJ sq₁₃) where
  chosenPullback := mapChosen J @hJ sq.chosenPullback
  p := J.map sq.p
  p₁ := J.map sq.p₁
  p₃ := J.map sq.p₃
  l :=
    { f := J.map sq.l.f
      f_p₁ := by change J.map _ ≫ J.map _ = J.map _; rw [← J.map_comp, sq.l.f_p₁]
      f_p₂ := by change J.map _ ≫ J.map _ = J.map _; rw [← J.map_comp, sq.l.f_p₂]
      f_p := by change J.map _ ≫ J.map _ = J.map _; rw [← J.map_comp, sq.l.f_p] }
  hp₁ := by change J.map _ ≫ J.map _ = J.map _; rw [← J.map_comp, sq.hp₁]
  hp₃ := by change J.map _ ≫ J.map _ = J.map _; rw [← J.map_comp, sq.hp₃]

end Chosen


section AdjReindex
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.AdjRightSquare
variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
  (J : C₁ ⥤ C₂) (A : LocallyDiscrete C₂ᵒᵖ ⥤ᵖ Adj Cat.{w,t})
abbrev adjReindex := leftF (J.op.toPseudofunctor.comp A)

theorem adjReindex_mapComp'_hom
    {a b c : LocallyDiscrete C₁ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (h : f ≫ g = k) :
    ((adjReindex J A).mapComp' f g k h).hom =
      ((leftF A).mapComp' (J.op.toPseudofunctor.map f) (J.op.toPseudofunctor.map g)
        (J.op.toPseudofunctor.map k)
        (IsDiscrete.eq_of_hom (J.op.toPseudofunctor.mapComp' f g k h).inv)).hom := by
  rw [mapComp'_left, comp_mapComp', mapComp'_left]

theorem adjReindex_mapComp'_inv
    {a b c : LocallyDiscrete C₁ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (h : f ≫ g = k) :
    ((adjReindex J A).mapComp' f g k h).inv =
      ((leftF A).mapComp' (J.op.toPseudofunctor.map f) (J.op.toPseudofunctor.map g)
        (J.op.toPseudofunctor.map k)
        (IsDiscrete.eq_of_hom (J.op.toPseudofunctor.mapComp' f g k h).inv)).inv := by
  rw [mapComp'_left_inv, comp_mapComp', mapComp'_left_inv]

theorem adjReindex_pullHom {X₁ X₂ Y Y' : C₁}
    {M₁ : (leftF A).obj (.mk (op (J.obj X₁)))} {M₂ : (leftF A).obj (.mk (op (J.obj X₂)))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((leftF A).map (J.map f₁).op.toLoc).toFunctor.obj M₁ ⟶
      ((leftF A).map (J.map f₂).op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    pullHom (F := adjReindex J A) φ g gf₁ gf₂ h₁ h₂ =
      pullHom (F := leftF A) φ (J.map g) (J.map gf₁) (J.map gf₂)
        (by rw [← J.map_comp, h₁]) (by rw [← J.map_comp, h₂]) := by
  unfold pullHom
  rw [adjReindex_mapComp'_hom, adjReindex_mapComp'_inv]
  rfl

end AdjReindex

end TruthMines.Core.CategoryTheory.ReindexCech
end


section
universe u v u' v' w t z
open CategoryTheory Bicategory Opposite Limits
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData'
open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.ReindexCech
namespace TruthMines.Core.CategoryTheory.ReindexCech
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

section Reindex
variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
  (J : C₁ ⥤ C₂) (A : LocallyDiscrete C₂ᵒᵖ ⥤ᵖ Adj Cat.{w,t})
variable (hJ : ∀ {S X Y T : C₁} {a : X ⟶ S} {b : Y ⟶ S} {p : T ⟶ X} {q : T ⟶ Y},
  IsPullback p q a b → IsPullback (J.map p) (J.map q) (J.map a) (J.map b))
variable {ι : Type z} {S : C₁} {X : ι → C₁} {f : ∀ i, X i ⟶ S}
variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable {obj obj' : ∀ i, (leftF A).obj (.mk (op (J.obj (X i))))}
variable (hom : ∀ i j,
  ((leftF A).map (J.map (sq i j).p₁).op.toLoc).toFunctor.obj (obj i) ⟶
  ((leftF A).map (J.map (sq i j).p₂).op.toLoc).toFunctor.obj (obj' j))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem reindex_pullHom' {Y : C₁} (q : Y ⟶ S) (i j : ι)
    (f₁ : Y ⟶ X i) (f₂ : Y ⟶ X j)
    (hf₁ : f₁ ≫ f i = q) (hf₂ : f₂ ≫ f j = q) :
    pullHom' (F := leftF A) (sq := fun i j ↦ mapChosen J @hJ (sq i j))
      (obj := obj) (obj' := obj') hom (J.map q) (i₁ := i) (i₂ := j) (J.map f₁) (J.map f₂)
      (by rw [← J.map_comp, hf₁]) (by rw [← J.map_comp, hf₂]) =
    pullHom' (F := adjReindex J A) (sq := sq) (obj := obj) (obj' := obj') hom q (i₁ := i) (i₂ := j) f₁ f₂ hf₁ hf₂ := by
  let p := (sq i j).isPullback.lift f₁ f₂ (hf₁.trans hf₂.symm)
  have hp₁ : p ≫ (sq i j).p₁ = f₁ := (sq i j).isPullback.lift_fst _ _ _
  have hp₂ : p ≫ (sq i j).p₂ = f₂ := (sq i j).isPullback.lift_snd _ _ _
  have jp₁ : J.map p ≫ J.map (sq i j).p₁ = J.map f₁ := by rw [← J.map_comp, hp₁]
  have jp₂ : J.map p ≫ J.map (sq i j).p₂ = J.map f₂ := by rw [← J.map_comp, hp₂]
  have h₁ := pullHom'_eq_pullHom (F := leftF A)
    (sq := fun i j ↦ mapChosen J @hJ (sq i j)) hom (J.map q) (i₁ := i) (i₂ := j)
    (J.map f₁) (J.map f₂) (J.map p) (by rw [← J.map_comp, hf₁])
    (by rw [← J.map_comp, hf₂]) jp₁ jp₂
  have h₂ := (adjReindex_pullHom J A (hom i j) p f₁ f₂ hp₁ hp₂).symm
  have h₃ := (pullHom'_eq_pullHom (F := adjReindex J A) (sq := sq)
    hom q (i₁ := i) (i₂ := j) f₁ f₂ p hf₁ hf₂ hp₁ hp₂).symm
  exact Eq.trans h₁ (Eq.trans h₂ h₃)

end Reindex

section Restriction
variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,t})
variable (P : ∀ x : LocallyDiscrete Cᵒᵖ, ObjectProperty (F.obj x))
variable (hP : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (M : F.obj a),
  P a M → P b ((F.map f).toFunctor.obj M))
variable {ι : Type z} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable {obj obj' : ∀ i, (P (.mk (op (X i)))).FullSubcategory}
variable (hom : ∀ i j,
  ((restrictPseudofunctor F P @hP).map (sq i j).p₁.op.toLoc).toFunctor.obj (obj i) ⟶
  ((restrictPseudofunctor F P @hP).map (sq i j).p₂.op.toLoc).toFunctor.obj (obj' j))

theorem restricted_pullHom' {Y : C} (q : Y ⟶ S) (i j : ι) (f₁ : Y ⟶ X i) (f₂ : Y ⟶ X j)
    (hf₁ : f₁ ≫ f i = q) (hf₂ : f₂ ≫ f j = q) :
    pullHom' (F := F) (obj := fun i ↦ (obj i).obj) (obj' := fun i ↦ (obj' i).obj)
      (fun i j ↦ (hom i j).hom) q (i₁ := i) (i₂ := j) f₁ f₂ hf₁ hf₂ =
    (pullHom' (F := restrictPseudofunctor F P @hP) hom q (i₁ := i) (i₂ := j) f₁ f₂ hf₁ hf₂).hom := by
  let p := (sq i j).isPullback.lift f₁ f₂ (hf₁.trans hf₂.symm)
  have hp₁ : p ≫ (sq i j).p₁ = f₁ := (sq i j).isPullback.lift_fst _ _ _
  have hp₂ : p ≫ (sq i j).p₂ = f₂ := (sq i j).isPullback.lift_snd _ _ _
  calc
    _ = pullHom (F := F) (hom i j).hom p f₁ f₂ hp₁ hp₂ :=
      pullHom'_eq_pullHom _ _ _ _ p _ _ hp₁ hp₂
    _ = (pullHom (F := restrictPseudofunctor F P @hP) (hom i j) p f₁ f₂ hp₁ hp₂).hom :=
      (restricted_pullHom F P @hP (hom i j) p f₁ f₂ hp₁ hp₂).symm
    _ = _ := congrArg (fun k ↦ k.hom) (pullHom'_eq_pullHom hom q f₁ f₂ p hf₁ hf₂ hp₁ hp₂).symm

end Restriction

end TruthMines.Core.CategoryTheory.ReindexCech
end


section
universe u v u' v' w t z
open CategoryTheory Bicategory Opposite Limits
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData'
open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.ReindexCech
namespace TruthMines.Core.CategoryTheory.ReindexCech
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

theorem pullHom'_self_id_of_eq {C : Type u} [Category.{v} C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,t})
    {ι : Type z} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
    (sq : ∀ i j, ChosenPullback (f i) (f j))
    {obj : ∀ i, F.obj (.mk (op (X i)))}
    (hom : ∀ i j, (F.map (sq i j).p₁.op.toLoc).toFunctor.obj (obj i) ⟶
      (F.map (sq i j).p₂.op.toLoc).toFunctor.obj (obj j))
    (i : ι) (g : X i ⟶ X i) (hg : g = 𝟙 _) (hgf : g ≫ f i = f i)
    (h : pullHom' hom (f i) (i₁ := i) (i₂ := i) g g hgf hgf = 𝟙 _) :
    pullHom' hom (f i) (i₁ := i) (i₂ := i) (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) = 𝟙 _ := by
  subst g
  exact h

section
variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
  (J : C₁ ⥤ C₂) (A : LocallyDiscrete C₂ᵒᵖ ⥤ᵖ Adj Cat.{w,t})
variable (P : ∀ x : LocallyDiscrete C₁ᵒᵖ, ObjectProperty ((adjReindex J A).obj x))
variable (hP : ∀ {a b : LocallyDiscrete C₁ᵒᵖ} (f : a ⟶ b) (M : (adjReindex J A).obj a),
  P a M → P b (((adjReindex J A).map f).toFunctor.obj M))
abbrev K := restrictPseudofunctor (adjReindex J A) P @hP

variable (hJ : ∀ {S X Y T : C₁} {a : X ⟶ S} {b : Y ⟶ S} {p : T ⟶ X} {q : T ⟶ Y},
  IsPullback p q a b → IsPullback (J.map p) (J.map q) (J.map a) (J.map b))
variable {ι : Type z} {S : C₁} {X : ι → C₁} {f : ∀ i, X i ⟶ S}
variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

abbrev mappedSq := fun i j ↦ mapChosen J @hJ (sq i j)
abbrev mappedSq₃ := fun i j k ↦ mapChosen₃ J @hJ (sq₃ i j k)
abbrev AffD := (K J A P @hP).DescentData' sq sq₃
abbrev GeoD := (leftF A).DescentData' (mappedSq J @hJ sq) (mappedSq₃ J @hJ sq sq₃)

def geoProperty : ObjectProperty (GeoD J A @hJ sq sq₃) :=
  fun D ↦ ∀ i, P (.mk (op (X i))) (D.obj i)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem mapped_pullHom' {obj obj' : ∀ i, (P (.mk (op (X i)))).FullSubcategory}
    (hom : ∀ i j,
      ((K J A P @hP).map (sq i j).p₁.op.toLoc).toFunctor.obj (obj i) ⟶
      ((K J A P @hP).map (sq i j).p₂.op.toLoc).toFunctor.obj (obj' j))
    {Y : C₁} (q : Y ⟶ S) (i j : ι) (f₁ : Y ⟶ X i) (f₂ : Y ⟶ X j)
    (hf₁ : f₁ ≫ f i = q) (hf₂ : f₂ ≫ f j = q) :
    pullHom' (F := leftF A) (sq := mappedSq J @hJ sq)
      (obj := fun i ↦ (obj i).obj) (obj' := fun i ↦ (obj' i).obj)
      (fun i j ↦ (hom i j).hom) (J.map q) (i₁ := i) (i₂ := j) (J.map f₁) (J.map f₂)
      (by rw [← J.map_comp, hf₁]) (by rw [← J.map_comp, hf₂]) =
      (pullHom' (F := K J A P @hP) (sq := sq) (obj := obj) (obj' := obj') hom q
        (i₁ := i) (i₂ := j) f₁ f₂ hf₁ hf₂).hom := by
  have h₁ := reindex_pullHom' J A @hJ sq (fun i j ↦ (hom i j).hom) q i j f₁ f₂ hf₁ hf₂
  have h₂ := restricted_pullHom' (adjReindex J A) P @hP sq hom q i j f₁ f₂ hf₁ hf₂
  exact Eq.trans h₁ h₂

def forwardObj (D : AffD J A P @hP sq sq₃) : GeoD J A @hJ sq sq₃ where
  obj i := (D.obj i).obj
  hom i j := (D.hom i j).hom
  pullHom'_hom_self i := by
    have h := mapped_pullHom' J A P @hP @hJ sq D.hom (f i) i i (𝟙 (X i)) (𝟙 (X i))
      (Category.id_comp _) (Category.id_comp _)
    have h' := h.trans (congrArg (fun k ↦ k.hom) (D.pullHom'_hom_self i))
    exact pullHom'_self_id_of_eq (leftF A) (mappedSq J @hJ sq)
      (fun i j ↦ (D.hom i j).hom) i (J.map (𝟙 (X i))) (J.map_id _)
      (by rw [← J.map_comp, Category.id_comp]) h'
  pullHom'_hom_comp i j k := by
    let s := sq₃ i j k
    have h₁ := mapped_pullHom' J A P @hP @hJ sq D.hom s.p i j s.p₁ s.p₂ s.w₁ s.w₂
    have h₂ := mapped_pullHom' J A P @hP @hJ sq D.hom s.p j k s.p₂ s.p₃ s.w₂ s.w₃
    have h₃ := mapped_pullHom' J A P @hP @hJ sq D.hom s.p i k s.p₁ s.p₃ s.w₁ s.w₃
    have hD := congrArg (fun k ↦ k.hom) (D.pullHom'_hom_comp i j k)
    exact (congrArg₂ (· ≫ ·) h₁ h₂).trans (hD.trans h₃.symm)

end
end TruthMines.Core.CategoryTheory.ReindexCech
end


section
universe u v u' v' w t z
open CategoryTheory Bicategory Opposite Limits
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData'
open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.ReindexCech
namespace TruthMines.Core.CategoryTheory.ReindexCech
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
  (J : C₁ ⥤ C₂) (A : LocallyDiscrete C₂ᵒᵖ ⥤ᵖ Adj Cat.{w,t})
variable (P : ∀ x : LocallyDiscrete C₁ᵒᵖ, ObjectProperty ((adjReindex J A).obj x))
variable (hP : ∀ {a b : LocallyDiscrete C₁ᵒᵖ} (f : a ⟶ b) (M : (adjReindex J A).obj a),
  P a M → P b (((adjReindex J A).map f).toFunctor.obj M))
variable (hJ : ∀ {S X Y T : C₁} {a : X ⟶ S} {b : Y ⟶ S} {p : T ⟶ X} {q : T ⟶ Y},
  IsPullback p q a b → IsPullback (J.map p) (J.map q) (J.map a) (J.map b))
variable {ι : Type z} {S : C₁} {X : ι → C₁} {f : ∀ i, X i ⟶ S}
variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

abbrev GeoSub := (geoProperty J A P @hJ sq sq₃).FullSubcategory

def backwardObj (D : GeoSub J A P @hJ sq sq₃) : AffD J A P @hP sq sq₃ where
  obj i := ⟨D.obj.obj i, D.property i⟩
  hom i j := ObjectProperty.homMk (D.obj.hom i j)
  pullHom'_hom_self i := by
    apply (P (.mk (op (X i)))).hom_ext
    let M (k : ι) : (P (.mk (op (X k)))).FullSubcategory := ⟨D.obj.obj k, D.property k⟩
    let hom (i j : ι) :
        ((K J A P @hP).map (sq i j).p₁.op.toLoc).toFunctor.obj (M i) ⟶
        ((K J A P @hP).map (sq i j).p₂.op.toLoc).toFunctor.obj (M j) := ObjectProperty.homMk (D.obj.hom i j)
    have h := mapped_pullHom' J A P @hP @hJ sq hom (f i) i i (𝟙 (X i)) (𝟙 (X i))
      (Category.id_comp _) (Category.id_comp _)
    exact h.symm.trans (D.obj.pullHom'_self (J.map (f i)) (i := i) (J.map (𝟙 (X i)))
      (by rw [← J.map_comp, Category.id_comp]))
  pullHom'_hom_comp i j k := by
    let s := sq₃ i j k
    apply (P (.mk (op s.pullback))).hom_ext
    let M (k : ι) : (P (.mk (op (X k)))).FullSubcategory := ⟨D.obj.obj k, D.property k⟩
    let hom (i j : ι) :
        ((K J A P @hP).map (sq i j).p₁.op.toLoc).toFunctor.obj (M i) ⟶
        ((K J A P @hP).map (sq i j).p₂.op.toLoc).toFunctor.obj (M j) := ObjectProperty.homMk (D.obj.hom i j)
    have h₁ := mapped_pullHom' J A P @hP @hJ sq hom s.p i j s.p₁ s.p₂ s.w₁ s.w₂
    have h₂ := mapped_pullHom' J A P @hP @hJ sq hom s.p j k s.p₂ s.p₃ s.w₂ s.w₃
    have h₃ := mapped_pullHom' J A P @hP @hJ sq hom s.p i k s.p₁ s.p₃ s.w₁ s.w₃
    exact (congrArg₂ (· ≫ ·) h₁.symm h₂.symm).trans ((D.obj.pullHom'_hom_comp i j k).trans h₃)

def forward : AffD J A P @hP sq sq₃ ⥤ GeoSub J A P @hJ sq sq₃ where
  obj D := ⟨forwardObj J A P @hP @hJ sq sq₃ D, fun i ↦ (D.obj i).property⟩
  map φ := ObjectProperty.homMk
    { hom i := (φ.hom i).hom
      comm i j := congrArg (fun k ↦ k.hom) (φ.comm i j) }
  map_id D := by
    apply (geoProperty J A P @hJ sq sq₃).hom_ext
    apply DescentData'.hom_ext
    intro i
    rfl
  map_comp φ ψ := by
    apply (geoProperty J A P @hJ sq sq₃).hom_ext
    apply DescentData'.hom_ext
    intro i
    rfl

def backward : GeoSub J A P @hJ sq sq₃ ⥤ AffD J A P @hP sq sq₃ where
  obj := backwardObj J A P @hP @hJ sq sq₃
  map φ :=
    { hom i := ObjectProperty.homMk (φ.hom.hom i)
      comm i j := (P (.mk (op (sq i j).pullback))).hom_ext (φ.hom.comm i j) }
  map_id D := by
    apply DescentData'.hom_ext
    intro i
    rfl
  map_comp φ ψ := by
    apply DescentData'.hom_ext
    intro i
    rfl

def geometricCechEquivalence : AffD J A P @hP sq sq₃ ≌ GeoSub J A P @hJ sq sq₃ where
  functor := forward J A P @hP @hJ sq sq₃
  inverse := backward J A P @hP @hJ sq sq₃
  unitIso := NatIso.ofComponents (fun D ↦ DescentData'.isoMk (fun i ↦ Iso.refl _)
    (fun i j ↦ by simp [forward, backward, forwardObj, backwardObj] <;> rfl))
    (fun φ ↦ by ext i; simp [forward, backward] <;> rfl)
  counitIso := NatIso.ofComponents (fun D ↦ (geoProperty J A P @hJ sq sq₃).isoMk
    (DescentData'.isoMk (fun i ↦ Iso.refl _)
      (fun i j ↦ by simp [forward, backward, forwardObj, backwardObj] <;> rfl)))
    (fun φ ↦ by
      apply (geoProperty J A P @hJ sq sq₃).hom_ext
      ext i
      simp [forward, backward])
  functor_unitIso_comp D := by
    apply (geoProperty J A P @hJ sq sq₃).hom_ext
    ext i
    simp [forward, backward] <;> rfl

end TruthMines.Core.CategoryTheory.ReindexCech
end


section
universe u v u' v' w t z
open CategoryTheory Bicategory Opposite Limits
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData'
open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.ReindexCech
namespace TruthMines.Core.CategoryTheory.ReindexCech
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
  (J : C₁ ⥤ C₂) (A : LocallyDiscrete C₂ᵒᵖ ⥤ᵖ Adj Cat.{w,t})
variable (P : ∀ x : LocallyDiscrete C₁ᵒᵖ, ObjectProperty ((adjReindex J A).obj x))
variable (hP : ∀ {a b : LocallyDiscrete C₁ᵒᵖ} (f : a ⟶ b) (M : (adjReindex J A).obj a),
  P a M → P b (((adjReindex J A).map f).toFunctor.obj M))
variable (hJ : ∀ {S X Y T : C₁} {a : X ⟶ S} {b : Y ⟶ S} {p : T ⟶ X} {q : T ⟶ Y},
  IsPullback p q a b → IsPullback (J.map p) (J.map q) (J.map a) (J.map b))
variable {ι : Type z} {S : C₁} {X : ι → C₁} {f : ∀ i, X i ⟶ S}
variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

/-- The actual geometric pullback comparison, with the specified property
on each local object. No affine-span restriction appears in its definition. -/
def geometricComparison : (P (.mk (op S))).FullSubcategory ⥤ GeoSub J A P @hJ sq sq₃ :=
  (geoProperty J A P @hJ sq sq₃).lift
    ((P (.mk (op S))).ι ⋙ (leftF A).toDescentData (fun i ↦ J.map (f i)) ⋙
      fromDescentDataFunctor (leftF A) (mappedSq J @hJ sq) (mappedSq₃ J @hJ sq sq₃))
    (fun M i ↦ hP (f i).op.toLoc M.obj M.property)

abbrev affineComparisonPrime :
    (P (.mk (op S))).FullSubcategory ⥤ AffD J A P @hP sq sq₃ :=
  (K J A P @hP).toDescentData f ⋙ fromDescentDataFunctor (K J A P @hP) sq sq₃

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem geometricComparison_hom
    (M : (P (.mk (op S))).FullSubcategory) (i j : ι) :
    ((geometricComparison J A P @hP @hJ sq sq₃).obj M).obj.hom i j =
      ((forward J A P @hP @hJ sq sq₃).obj ((affineComparisonPrime J A P @hP sq sq₃).obj M)).obj.hom i j := by
  let s := sq i j
  have h₁ := restricted_mapComp'_inv (adjReindex J A) P @hP
    (f i).op.toLoc s.p₁.op.toLoc s.p.op.toLoc (congrArg (fun z ↦ z.op.toLoc) s.hp₁) M
  have h₂ := restricted_mapComp'_hom (adjReindex J A) P @hP
    (f j).op.toLoc s.p₂.op.toLoc s.p.op.toLoc (congrArg (fun z ↦ z.op.toLoc) s.hp₂) M
  have h₃ := congrArg (fun k ↦ k.toNatTrans.app M.obj)
    (adjReindex_mapComp'_inv J A (f i).op.toLoc s.p₁.op.toLoc s.p.op.toLoc
      (congrArg (fun z ↦ z.op.toLoc) s.hp₁))
  have h₄ := congrArg (fun k ↦ k.toNatTrans.app M.obj)
    (adjReindex_mapComp'_hom J A (f j).op.toLoc s.p₂.op.toLoc s.p.op.toLoc
      (congrArg (fun z ↦ z.op.toLoc) s.hp₂))
  exact (congrArg₂ (· ≫ ·) (h₁.trans h₃) (h₂.trans h₄)).symm

def geometricComparisonIso :
    affineComparisonPrime J A P @hP sq sq₃ ⋙ forward J A P @hP @hJ sq sq₃ ≅
      geometricComparison J A P @hP @hJ sq sq₃ :=
  NatIso.ofComponents (fun M ↦ (geoProperty J A P @hJ sq sq₃).isoMk
    (DescentData'.isoMk (fun i ↦ Iso.refl _) (fun i j ↦ by
      change ((leftF A).map (mappedSq J @hJ sq i j).p₁.op.toLoc).toFunctor.map (𝟙 _) ≫ _ =
        _ ≫ ((leftF A).map (mappedSq J @hJ sq i j).p₂.op.toLoc).toFunctor.map (𝟙 _)
      erw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      exact geometricComparison_hom J A P @hP @hJ sq sq₃ M i j)))
    (fun φ ↦ by
      apply (geoProperty J A P @hJ sq sq₃).hom_ext
      apply DescentData'.hom_ext
      intro i
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
      rfl)

theorem effective_geometricDescent
    (hf : ((K J A P @hP).toDescentData f).IsEquivalence) :
    (geometricComparison J A P @hP @hJ sq sq₃).IsEquivalence := by
  letI := hf
  let E := descentDataEquivalence (K J A P @hP) sq sq₃
  letI : (fromDescentDataFunctor (K J A P @hP) sq sq₃).IsEquivalence :=
    inferInstanceAs E.inverse.IsEquivalence
  letI : (forward J A P @hP @hJ sq sq₃).IsEquivalence :=
    inferInstanceAs (geometricCechEquivalence J A P @hP @hJ sq sq₃).functor.IsEquivalence
  exact (Functor.isEquivalence_iff_of_iso (geometricComparisonIso J A P @hP @hJ sq sq₃)).1 inferInstance

end TruthMines.Core.CategoryTheory.ReindexCech
end


section
universe u v u' v' w t z
open CategoryTheory Bicategory Opposite Limits
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData'
open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.ReindexCech
namespace TruthMines.Core.CategoryTheory.ReindexCech
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
variable {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'} [Category.{v'} C₂]
  (J : C₁ ⥤ C₂) (A : LocallyDiscrete C₂ᵒᵖ ⥤ᵖ Adj Cat.{w,t})
variable (P : ∀ x : LocallyDiscrete C₁ᵒᵖ, ObjectProperty ((adjReindex J A).obj x))
variable (hP : ∀ {a b : LocallyDiscrete C₁ᵒᵖ} (f : a ⟶ b) (M : (adjReindex J A).obj a),
  P a M → P b (((adjReindex J A).map f).toFunctor.obj M))
variable (hJ : ∀ {S X Y T : C₁} {a : X ⟶ S} {b : Y ⟶ S} {p : T ⟶ X} {q : T ⟶ Y},
  IsPullback p q a b → IsPullback (J.map p) (J.map q) (J.map a) (J.map b))
variable {ι : Type z} {S : C₁} {X : ι → C₁} {f : ∀ i, X i ⟶ S}
variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

def geoSpanProperty : ObjectProperty ((leftF A).DescentData (fun i ↦ J.map (f i))) :=
  fun D ↦ ∀ i, P (.mk (op (X i))) (D.obj i)

abbrev GeoSpan := (geoSpanProperty J A P (f := f)).FullSubcategory

def spanToPrime : GeoSpan J A P (f := f) ⥤ GeoSub J A P @hJ sq sq₃ :=
  (geoProperty J A P @hJ sq sq₃).lift
    ((geoSpanProperty J A P (f := f)).ι ⋙ fromDescentDataFunctor (leftF A)
      (mappedSq J @hJ sq) (mappedSq₃ J @hJ sq sq₃))
    (fun D ↦ D.property)

def primeToSpan : GeoSub J A P @hJ sq sq₃ ⥤ GeoSpan J A P (f := f) :=
  (geoSpanProperty J A P (f := f)).lift
    ((geoProperty J A P @hJ sq sq₃).ι ⋙ toDescentDataFunctor (leftF A)
      (mappedSq J @hJ sq) (mappedSq₃ J @hJ sq sq₃))
    (fun D ↦ D.property)

def spanPrimeEquivalence : GeoSpan J A P (f := f) ≌ GeoSub J A P @hJ sq sq₃ where
  functor := spanToPrime J A P @hJ sq sq₃
  inverse := primeToSpan J A P @hJ sq sq₃
  unitIso := NatIso.ofComponents
    (fun D ↦ (geoSpanProperty J A P (f := f)).isoMk
      ((descentDataEquivalence (leftF A) (mappedSq J @hJ sq) (mappedSq₃ J @hJ sq sq₃)).counitIso.symm.app D.obj))
    (fun φ ↦ (geoSpanProperty J A P (f := f)).hom_ext
      ((descentDataEquivalence (leftF A) (mappedSq J @hJ sq) (mappedSq₃ J @hJ sq sq₃)).counitIso.inv.naturality φ.hom))
  counitIso := NatIso.ofComponents
    (fun D ↦ (geoProperty J A P @hJ sq sq₃).isoMk
      ((descentDataEquivalence (leftF A) (mappedSq J @hJ sq) (mappedSq₃ J @hJ sq sq₃)).unitIso.symm.app D.obj))
    (fun φ ↦ (geoProperty J A P @hJ sq sq₃).hom_ext
      ((descentDataEquivalence (leftF A) (mappedSq J @hJ sq) (mappedSq₃ J @hJ sq sq₃)).unitIso.inv.naturality φ.hom))
  functor_unitIso_comp D := by
    apply (geoProperty J A P @hJ sq sq₃).hom_ext
    apply DescentData'.hom_ext
    intro i
    change (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp

/-- The actual ordinary descent comparison on all geometric spans, with
only the required native local-object property imposed. -/
def geometricSpanComparison : (P (.mk (op S))).FullSubcategory ⥤ GeoSpan J A P (f := f) :=
  (geoSpanProperty J A P (f := f)).lift
    ((P (.mk (op S))).ι ⋙ (leftF A).toDescentData (fun i ↦ J.map (f i)))
    (fun M i ↦ hP (f i).op.toLoc M.obj M.property)

theorem geometricSpanComparison_toPrime :
    geometricSpanComparison J A P @hP (f := f) ⋙ spanToPrime J A P @hJ sq sq₃ =
      geometricComparison J A P @hP @hJ sq sq₃ := by
  rfl

include hJ sq sq₃ in
theorem effective_geometricSpanDescent
    (hf : ((K J A P @hP).toDescentData f).IsEquivalence) :
    (geometricSpanComparison J A P @hP (f := f)).IsEquivalence := by
  letI : (spanToPrime J A P @hJ sq sq₃).IsEquivalence :=
    inferInstanceAs (spanPrimeEquivalence J A P @hJ sq sq₃).functor.IsEquivalence
  haveI : (geometricSpanComparison J A P @hP (f := f) ⋙ spanToPrime J A P @hJ sq sq₃).IsEquivalence :=
    (geometricSpanComparison_toPrime J A P @hP @hJ sq sq₃).symm ▸
      effective_geometricDescent J A P @hP @hJ sq sq₃ hf
  exact Functor.isEquivalence_of_comp_right _ (spanToPrime J A P @hJ sq sq₃)

end TruthMines.Core.CategoryTheory.ReindexCech
end


section
universe u v
open CategoryTheory CategoryTheory.Limits
open TruthMines.Core.CategoryTheory.DescentComparison
namespace TruthMines.Core.CategoryTheory.ReindexCech
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
def canonicalTriple {C : Type u} [Category.{v} C] [HasPullbacks C]
    {S X Y Z : C} {a : X ⟶ S} {b : Y ⟶ S} {c : Z ⟶ S}
    (s₁₂ : ChosenPullback a b) (s₂₃ : ChosenPullback b c) (s₁₃ : ChosenPullback a c) :
    ChosenPullback₃ s₁₂ s₂₃ s₁₃ := by
  let q := canonicalPullback s₁₂.p₂ s₂₃.p₁
  refine { chosenPullback := q, l := ?_ }
  apply Classical.choice
  apply ChosenPullback.LiftStruct.nonempty
  · change (q.p₁ ≫ s₁₂.p₁) ≫ a = (q.p₂ ≫ s₂₃.p₂) ≫ c
    rw [Category.assoc, Category.assoc, s₁₂.condition, ← s₂₃.condition,
      ← Category.assoc, q.condition, Category.assoc]
  · change (q.p₁ ≫ s₁₂.p₁) ≫ a = q.p₁ ≫ s₁₂.p
    rw [Category.assoc, s₁₂.hp₁]


end TruthMines.Core.CategoryTheory.ReindexCech
end

end

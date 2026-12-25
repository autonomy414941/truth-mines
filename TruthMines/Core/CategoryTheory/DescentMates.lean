module

public import TruthMines.Core.CategoryTheory.DescentComparison

/-!
# Unit and right-coherence formulas for Beck--Chevalley mates
-/

@[expose] public section

noncomputable section

section
open CategoryTheory
open Category

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

namespace TruthMines.Core.CategoryTheory.MateSquare
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type u₁} {A : Type u₂} {B : Type u₃} {P : Type u₄}
variable [Category.{v₁} C] [Category.{v₂} A] [Category.{v₃} B] [Category.{v₄} P]
variable {La : C ⥤ A} {Ra : A ⥤ C} {Lb : C ⥤ B} {Rb : B ⥤ C}
variable {Lp : A ⥤ P} {Rp : P ⥤ A} {Lq : B ⥤ P} {Rq : P ⥤ B}
variable (a : La ⊣ Ra) (b : Lb ⊣ Rb) (p : Lp ⊣ Rp) (q : Lq ⊣ Rq)

theorem unit_baseChangeMate (α : La ⋙ Lp ⟶ Lb ⋙ Lq) (N : B) :
    a.unit.app (Rb.obj N) ≫ Ra.map ((mateEquiv b p α).app N) =
      Rb.map (q.unit.app N) ≫
        (conjugateEquiv (b.comp q) (a.comp p) α).app (Lq.obj N) := by
  simp only [mateEquiv, Equiv.coe_fn_mk, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.leftUnitor_hom_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, Functor.comp_map,
    Functor.map_id, Category.comp_id, Category.id_comp, Category.assoc,
    conjugateEquiv_apply_app, Adjunction.comp_unit_app, Adjunction.comp_counit_app,
    Functor.map_comp]
  erw [_root_.CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← a.unit_naturality_assoc]
  conv_rhs => rw [← Ra.map_comp_assoc, ← p.unit_naturality, Ra.map_comp_assoc]
  have ha := congrArg (fun k ↦ Ra.map (Rp.map k)) (α.naturality (Rb.map (q.unit.app N)))
  simp only [Functor.comp_map, Functor.map_comp] at ha
  erw [reassoc_of% ha]
  have hb := congrArg (fun k ↦ Ra.map (Rp.map (Lq.map k))) (b.counit_naturality (q.unit.app N))
  simp only [Functor.comp_map, Functor.map_comp] at hb
  erw [reassoc_of% hb]
  have hq := congrArg (fun k ↦ Ra.map (Rp.map k)) (q.left_triangle_components N)
  simp only [Functor.map_comp] at hq
  erw [hq, _root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end TruthMines.Core.CategoryTheory.MateSquare
end


section
universe u v u' v' w
open CategoryTheory Bicategory Opposite
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.MateSquare

namespace TruthMines.Core.CategoryTheory.AdjRightSquare
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type u} [Category.{v} C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'})

theorem mapComp'_left {A B D : LocallyDiscrete Cᵒᵖ} (f : A ⟶ B) (g : B ⟶ D)
    (k : A ⟶ D) (h : f ≫ g = k) :
    ((leftF F).mapComp' f g k h).hom = (F.mapComp' f g k h).hom.τl := by
  subst k
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  simp [Pseudofunctor.comp, Adj.forget₁, PrelaxFunctor.map₂Iso]

theorem mapComp'_left_inv {A B D : LocallyDiscrete Cᵒᵖ} (f : A ⟶ B) (g : B ⟶ D)
    (k : A ⟶ D) (h : f ≫ g = k) :
    ((leftF F).mapComp' f g k h).inv = (F.mapComp' f g k h).inv.τl := by
  subst k
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  simp [Pseudofunctor.comp, Adj.forget₁, PrelaxFunctor.map₂Iso]

variable {S A B P : C} (a : A ⟶ S) (b : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B)
variable (h : p ≫ a = q ≫ b)

def adjSquareIso : F.map a.op.toLoc ≫ F.map p.op.toLoc ≅ F.map b.op.toLoc ≫ F.map q.op.toLoc :=
  (F.mapComp' a.op.toLoc p.op.toLoc (p ≫ a).op.toLoc rfl).symm ≪≫
    F.mapComp' b.op.toLoc q.op.toLoc (p ≫ a).op.toLoc
      (congrArg (fun z ↦ z.op.toLoc) h.symm)

theorem adjSquare_left :
    (Adj.lIso (adjSquareIso F a b p q h)).hom.toNatTrans =
      (pullbackSquareIso a b p q h (F := F)).hom := by
  unfold adjSquareIso pullbackSquareIso
  simp only [Adj.lIso_hom, Iso.trans_hom, Iso.symm_hom, Adj.comp_τl,
    Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom]
  erw [mapComp'_left F, mapComp'_left_inv F]
  rfl

theorem conjugate_square :
    conjugateEquiv
      ((CategoryTheory.Adjunction.ofCat (F.map b.op.toLoc).adj).comp
        (CategoryTheory.Adjunction.ofCat (F.map q.op.toLoc).adj))
      ((CategoryTheory.Adjunction.ofCat (F.map a.op.toLoc).adj).comp
        (CategoryTheory.Adjunction.ofCat (F.map p.op.toLoc).adj))
      (pullbackSquareIso a b p q h (F := F)).hom =
      (Adj.rIso (adjSquareIso F a b p q h)).inv.toNatTrans := by
  rw [← adjSquare_left F a b p q h, ← Bicategory.Adjunction.ofCat_comp,
    ← Bicategory.Adjunction.ofCat_comp]
  erw [← Bicategory.toNatTrans_conjugateEquiv]
  exact congrArg Cat.Hom₂.toNatTrans (adjSquareIso F a b p q h).hom.conjugateEquiv_τl

end TruthMines.Core.CategoryTheory.AdjRightSquare

namespace TruthMines.Core.CategoryTheory.AdjRightSquare
open CategoryTheory Bicategory Opposite
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type u} [Category.{v} C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'})

theorem preservesElement_inv {D : Type u'} [Category.{v'} D]
    (Γ : D ⥤ Type w) {X Y : D} (e : X ≅ Y)
    (h : ∀ m : Γ.obj X, HEq (Γ.map e.hom m) m) (m : Γ.obj Y) :
    HEq (Γ.map e.inv m) m := by
  have hk : Γ.map e.hom (Γ.map e.inv m) = m := by
    change (Γ.map e.inv ≫ Γ.map e.hom) m = _
    rw [← Functor.map_comp, e.inv_hom_id, _root_.CategoryTheory.Functor.map_id]
    rfl
  exact (h (Γ.map e.inv m)).symm.trans (heq_of_eq hk)

theorem mapComp'_right_heq {a b c : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (hfg : f ≫ g = k)
    (Γ : (F.obj a).obj ⥤ Type w) (M : (F.obj c).obj)
    (m : Γ.obj ((F.map f ≫ F.map g).r.toFunctor.obj M))
    (hm : HEq (Γ.map ((F.mapComp f g).hom.τr.toNatTrans.app M) m) m) :
    HEq (Γ.map ((F.mapComp' f g k hfg).hom.τr.toNatTrans.app M) m) m := by
  subst k
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact hm

theorem mapComp'_right_inv_heq {a b c : LocallyDiscrete Cᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (hfg : f ≫ g = k)
    (Γ : (F.obj a).obj ⥤ Type w) (M : (F.obj c).obj)
    (hm : ∀ m : Γ.obj ((F.map f ≫ F.map g).r.toFunctor.obj M),
      HEq (Γ.map ((F.mapComp f g).hom.τr.toNatTrans.app M) m) m)
    (m : Γ.obj ((F.map k).r.toFunctor.obj M)) :
    HEq (Γ.map ((F.mapComp' f g k hfg).inv.τr.toNatTrans.app M) m) m :=
  preservesElement_inv Γ ((Cat.Hom.toNatIso (Adj.rIso (F.mapComp' f g k hfg))).symm.app M)
    (fun m ↦ mapComp'_right_heq F f g k hfg Γ M m (hm m)) m

variable {S A B P : C} (a : A ⟶ S) (b : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B)
variable (h : p ≫ a = q ≫ b)
variable (Γ : (F.obj (.mk (op S))).obj ⥤ Type w) (M : (F.obj (.mk (op P))).obj)

theorem adjRightSquare_heq
    (ha : ∀ m : Γ.obj ((F.map a.op.toLoc ≫ F.map p.op.toLoc).r.toFunctor.obj M),
      HEq (Γ.map ((F.mapComp a.op.toLoc p.op.toLoc).hom.τr.toNatTrans.app M) m) m)
    (hb : ∀ m : Γ.obj ((F.map b.op.toLoc ≫ F.map q.op.toLoc).r.toFunctor.obj M),
      HEq (Γ.map ((F.mapComp b.op.toLoc q.op.toLoc).hom.τr.toNatTrans.app M) m) m)
    (m : Γ.obj ((F.map b.op.toLoc ≫ F.map q.op.toLoc).r.toFunctor.obj M)) :
    HEq (Γ.map ((Adj.rIso (adjSquareIso F a b p q h)).inv.toNatTrans.app M) m) m := by
  simp only [adjSquareIso, Adj.rIso_inv, Iso.trans_hom, Iso.symm_hom,
    Adj.comp_τr, Cat.Hom₂.comp_app, Functor.map_comp]
  change HEq (Γ.map ((F.mapComp' a.op.toLoc p.op.toLoc (p ≫ a).op.toLoc rfl).inv.τr.toNatTrans.app M)
    (Γ.map ((F.mapComp' b.op.toLoc q.op.toLoc (p ≫ a).op.toLoc
      (congrArg (fun z ↦ z.op.toLoc) h.symm)).hom.τr.toNatTrans.app M) m)) m
  let m' := Γ.map ((F.mapComp' b.op.toLoc q.op.toLoc (p ≫ a).op.toLoc
    (congrArg (fun z ↦ z.op.toLoc) h.symm)).hom.τr.toNatTrans.app M) m
  exact (mapComp'_right_inv_heq F a.op.toLoc p.op.toLoc (p ≫ a).op.toLoc rfl Γ M ha m').trans
    (mapComp'_right_heq F b.op.toLoc q.op.toLoc (p ≫ a).op.toLoc
      (congrArg (fun z ↦ z.op.toLoc) h.symm) Γ M m (hb m))

end TruthMines.Core.CategoryTheory.AdjRightSquare
end

end

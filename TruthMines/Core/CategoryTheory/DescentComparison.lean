module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataAsCoalgebra
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Bénabou–Roubaud descent comparison

For a contravariant pseudofunctor with chosen adjunctions, the usual
spanwise Čech descent data agree with descent coalgebras when the actual
Beck–Chevalley mates for pullback squares are isomorphisms. We use Mathlib's
native two categories of descent data and its mate correspondence. The
equivalence identifies pullback comparison functors and, for a single
morphism, ordinary effective descent is equivalent to comonadicity.

This is the dual of Bénabou and Roubaud, *Monads and Descent*, §1.
-/

@[expose] public section

open CategoryTheory Bicategory Opposite Limits
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe t v' v u' u
noncomputable section
namespace TruthMines.Core.CategoryTheory.DescentComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Forward

section Composition

variable {A B₁ B₂ B₃ Y : Cat.{v',u'}}
variable {L₁ : A ⥤ B₁} {L₂ : A ⥤ B₂} {L₃ : A ⥤ B₃}
variable {R₂ : B₂ ⥤ A} {R₃ : B₃ ⥤ A} (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
variable {K₁ : B₁ ⥤ Y} {K₂ : B₂ ⥤ Y} {K₃ : B₃ ⥤ Y} {Q : A ⥤ Y}
variable (c₁ : Q ≅ L₁ ⋙ K₁) (c₂ : Q ≅ L₂ ⋙ K₂) (c₃ : Q ≅ L₃ ⋙ K₃)
variable {N₁ : B₁} {N₂ : B₂} {N₃ : B₃}
variable (h₁₂ : N₁ ⟶ L₁.obj (R₂.obj N₂)) (h₂₃ : N₂ ⟶ L₂.obj (R₃.obj N₃))
variable (h₁₃ : N₁ ⟶ L₁.obj (R₃.obj N₃))

private theorem spanComposition
    (h : h₁₂ ≫ L₁.map (R₂.map h₂₃) =
      h₁₃ ≫ L₁.map (adj₂.unit.app (R₃.obj N₃))) :
    (K₁.map h₁₂ ≫ c₁.inv.app _ ≫ c₂.hom.app _ ≫ K₂.map (adj₂.counit.app N₂)) ≫
      (K₂.map h₂₃ ≫ c₂.inv.app _ ≫ c₃.hom.app _ ≫ K₃.map (adj₃.counit.app N₃)) =
    K₁.map h₁₃ ≫ c₁.inv.app _ ≫ c₃.hom.app _ ≫ K₃.map (adj₃.counit.app N₃) := by
  simp only [Category.assoc]
  rw [← K₂.map_comp_assoc, ← adj₂.counit_naturality h₂₃, K₂.map_comp_assoc]
  change K₁.map h₁₂ ≫ c₁.inv.app _ ≫ c₂.hom.app _ ≫
    (L₂ ⋙ K₂).map (R₂.map h₂₃) ≫ _ = _
  rw [← c₂.hom.naturality_assoc, ← c₁.inv.naturality_assoc]
  dsimp only [Functor.comp_map]
  rw [← K₁.map_comp_assoc, h, K₁.map_comp_assoc]
  change K₁.map h₁₃ ≫ (L₁ ⋙ K₁).map (adj₂.unit.app (R₃.obj N₃)) ≫
    c₁.inv.app _ ≫ _ = _
  rw [c₁.inv.naturality_assoc]
  have hn : Q.map (adj₂.unit.app (R₃.obj N₃)) ≫
      c₂.hom.app (R₂.obj (L₂.obj (R₃.obj N₃))) =
      c₂.hom.app (R₃.obj N₃) ≫ K₂.map (L₂.map (adj₂.unit.app (R₃.obj N₃))) := by
    exact c₂.hom.naturality (adj₂.unit.app (R₃.obj N₃))
  rw [reassoc_of% hn]
  rw [← K₂.map_comp_assoc, adj₂.left_triangle_components]
  simp

end Composition

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'}}
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
/-- The underlying contravariant pseudofunctor of left adjoints. -/
abbrev leftF (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'}) := F.comp Adj.forget₁

section SpanArrow

variable {S A B P : C}
variable (a : A ⟶ S) (b : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B) (r : P ⟶ S)
variable (hp : p ≫ a = r) (hq : q ≫ b = r)
variable {M : (F.obj (.mk (op A))).obj} {N : (F.obj (.mk (op B))).obj}

/-- The pullback of a coalgebra-shaped morphism to any compatible span,
followed by the counit of the second adjunction. -/
def spanArrowAt (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj
    ((F.map b.op.toLoc).r.toFunctor.obj N)) :
    ((leftF F).map p.op.toLoc).toFunctor.obj M ⟶
      ((leftF F).map q.op.toLoc).toFunctor.obj N :=
  ((leftF F).map p.op.toLoc).toFunctor.map m ≫
    ((leftF F).mapComp' a.op.toLoc p.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hp)).inv.toNatTrans.app _ ≫
    ((leftF F).mapComp' b.op.toLoc q.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hq)).hom.toNatTrans.app _ ≫
    ((leftF F).map q.op.toLoc).toFunctor.map ((F.map b.op.toLoc).adj.counit.toNatTrans.app _)

theorem spanArrowAt_pull {P' : C}
    (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj ((F.map b.op.toLoc).r.toFunctor.obj N))
    (g : P' ⟶ P) (p' : P' ⟶ A) (q' : P' ⟶ B) (r' : P' ⟶ S)
    (hg : g ≫ r = r') (hp' : g ≫ p = p') (hq' : g ≫ q = q') :
    pullHom (spanArrowAt a b p q r hp hq m) g p' q' hp' hq' =
      spanArrowAt a b p' q' r'
        (by rw [← hp', Category.assoc, hp, hg])
        (by rw [← hq', Category.assoc, hq, hg]) m := by
  have h₁ : p' ≫ a = r' := by rw [← hp', Category.assoc, hp, hg]
  have h₂ : q' ≫ b = r' := by rw [← hq', Category.assoc, hq, hg]
  simp only [pullHom, spanArrowAt, Functor.map_comp, Category.assoc]
  rw [← (leftF F).mapComp'_hom_naturality_assoc p.op.toLoc g.op.toLoc p'.op.toLoc
    (congrArg (fun k => k.op.toLoc) hp') m]
  erw [← (leftF F).mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app_assoc
    a.op.toLoc p.op.toLoc g.op.toLoc r.op.toLoc p'.op.toLoc r'.op.toLoc
    (congrArg (fun k => k.op.toLoc) hp) (congrArg (fun k => k.op.toLoc) hp')
    (congrArg (fun k => k.op.toLoc) h₁) ((F.map b.op.toLoc).r.toFunctor.obj N)]
  erw [(leftF F).mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc
    b.op.toLoc q.op.toLoc g.op.toLoc r.op.toLoc q'.op.toLoc r'.op.toLoc
    (congrArg (fun k => k.op.toLoc) hq) (congrArg (fun k => k.op.toLoc) hq')
    (congrArg (fun k => k.op.toLoc) hg) ((F.map b.op.toLoc).r.toFunctor.obj N)]
  erw [(leftF F).mapComp'_naturality_2 q.op.toLoc g.op.toLoc q'.op.toLoc
    (congrArg (fun k => k.op.toLoc) hq') ((F.map b.op.toLoc).adj.counit.toNatTrans.app _)]

theorem spanArrowAt_precomp {M' : (F.obj (.mk (op A))).obj} (u₀ : M' ⟶ M)
    (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj ((F.map b.op.toLoc).r.toFunctor.obj N)) :
    spanArrowAt a b p q r hp hq (u₀ ≫ m) =
      ((leftF F).map p.op.toLoc).toFunctor.map u₀ ≫ spanArrowAt a b p q r hp hq m := by
  simp [spanArrowAt]

theorem spanArrowAt_postcomp {N' : (F.obj (.mk (op B))).obj} (v₀ : N ⟶ N')
    (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj ((F.map b.op.toLoc).r.toFunctor.obj N)) :
    spanArrowAt a b p q r hp hq (m ≫ (F.map a.op.toLoc).l.toFunctor.map
      ((F.map b.op.toLoc).r.toFunctor.map v₀)) =
      spanArrowAt a b p q r hp hq m ≫ ((leftF F).map q.op.toLoc).toFunctor.map v₀ := by
  simp only [spanArrowAt, Functor.map_comp, Category.assoc]
  erw [(leftF F).mapComp'_inv_naturality_assoc a.op.toLoc p.op.toLoc r.op.toLoc
    (congrArg (fun k => k.op.toLoc) hp) ((F.map b.op.toLoc).r.toFunctor.map v₀)]
  erw [(leftF F).mapComp'_hom_naturality_assoc b.op.toLoc q.op.toLoc r.op.toLoc
    (congrArg (fun k => k.op.toLoc) hq) ((F.map b.op.toLoc).r.toFunctor.map v₀)]
  rw [← Functor.map_comp]
  erw [Adj.counit_naturality (F.map b.op.toLoc) v₀]
  rw [Functor.map_comp]

end SpanArrow

variable (D : F.DescentDataAsCoalgebra f)

/-- Pull the coalgebra arrow to a span and contract with the counit. -/
def coalgebraSpanHom ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((leftF F).map a.op.toLoc).toFunctor.obj (D.obj i) ⟶
      ((leftF F).map b.op.toLoc).toFunctor.obj (D.obj j) :=
  spanArrowAt (f i) (f j) a b q ha hb (D.hom i j)

theorem coalgebraSpanHom_self ⦃Y : C⦄ (q : Y ⟶ S) ⦃i : ι⦄ (a : Y ⟶ X i)
    (ha : a ≫ f i = q) :
    coalgebraSpanHom D q a a ha ha = 𝟙 _ := by
  unfold coalgebraSpanHom spanArrowAt
  simp [← reassoc_of% Cat.Hom₂.comp_app, ← Functor.map_comp]

theorem coalgebraSpanHom_comp ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j k : ι⦄
    (a : Y ⟶ X i) (b : Y ⟶ X j) (c : Y ⟶ X k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q) :
    coalgebraSpanHom D q a b ha hb ≫ coalgebraSpanHom D q b c hb hc =
      coalgebraSpanHom D q a c ha hc := by
  exact spanComposition (Adjunction.ofCat (F.map (f j).op.toLoc).adj)
    (Adjunction.ofCat (F.map (f k).op.toLoc).adj)
    (Cat.Hom.toNatIso ((leftF F).mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
      (congrArg (fun g => g.op.toLoc) ha)))
    (Cat.Hom.toNatIso ((leftF F).mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc
      (congrArg (fun g => g.op.toLoc) hb)))
    (Cat.Hom.toNatIso ((leftF F).mapComp' (f k).op.toLoc c.op.toLoc q.op.toLoc
      (congrArg (fun g => g.op.toLoc) hc)))
    (D.hom i j) (D.hom j k) (D.hom i k) (D.coassoc i j k)

theorem coalgebraSpanHom_pull ⦃Y Y' : C⦄ (g : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S)
    (hq : g ≫ q = q') ⦃i j : ι⦄ (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (a' : Y' ⟶ X i) (b' : Y' ⟶ X j)
    (ha' : g ≫ a = a') (hb' : g ≫ b = b') :
    pullHom (coalgebraSpanHom D q a b ha hb) g a' b' ha' hb' =
      coalgebraSpanHom D q' a' b'
        (by rw [← ha', Category.assoc, ha, hq])
        (by rw [← hb', Category.assoc, hb, hq]) := by
  exact spanArrowAt_pull (f i) (f j) a b q ha hb (D.hom i j) g a' b' q' hq ha' hb'

def coalgebraToDescentObj : (leftF F).DescentData f where
  obj := D.obj
  hom Y q i j a b ha hb := coalgebraSpanHom D q a b ha hb
  hom_self Y q i a ha := coalgebraSpanHom_self D q a ha
  hom_comp Y q i j k a b c ha hb hc := coalgebraSpanHom_comp D q a b c ha hb hc
  pullHom_hom Y' Y g q q' hq i j a b ha hb a' b' ha' hb' :=
    coalgebraSpanHom_pull D g q q' hq a b ha hb a' b' ha' hb'

variable {D₁ D₂ : F.DescentDataAsCoalgebra f}

theorem coalgebraSpanHom_natural (φ : D₁ ⟶ D₂) ⦃Y : C⦄ (q : Y ⟶ S)
    ⦃i j : ι⦄ (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((leftF F).map a.op.toLoc).toFunctor.map (φ.hom i) ≫
      coalgebraSpanHom D₂ q a b ha hb =
    coalgebraSpanHom D₁ q a b ha hb ≫ ((leftF F).map b.op.toLoc).toFunctor.map (φ.hom j) := by
  unfold coalgebraSpanHom
  rw [← spanArrowAt_precomp, ← φ.comm i j, spanArrowAt_postcomp]

/-- Map descent coalgebras to actual spanwise descent data via the counits. -/
def coalgebraToDescent : F.DescentDataAsCoalgebra f ⥤ (leftF F).DescentData f where
  obj D := coalgebraToDescentObj D
  map φ :=
    { hom := φ.hom
      comm Y q i j a b ha hb := coalgebraSpanHom_natural φ q a b ha hb }
  map_id := by intros; ext i; rfl
  map_comp := by intros; ext i; rfl

end Forward

section Mates

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'}}
variable {S X Y P : C} (a : X ⟶ S) (b : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y)
variable (w : p ≫ a = q ≫ b)
variable {M : (F.obj (.mk (op X))).obj} {N : (F.obj (.mk (op Y))).obj}

def spanArrow (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj
    ((F.map b.op.toLoc).r.toFunctor.obj N)) :
    ((leftF F).map p.op.toLoc).toFunctor.obj M ⟶
      ((leftF F).map q.op.toLoc).toFunctor.obj N :=
  spanArrowAt a b p q (p ≫ a) rfl w.symm m

/-- The canonical base-change mate, with no prior assumption of invertibility. -/
def baseChangeMate (N : (F.obj (.mk (op Y))).obj) :
    (F.map a.op.toLoc).l.toFunctor.obj ((F.map b.op.toLoc).r.toFunctor.obj N) ⟶
      (F.map p.op.toLoc).r.toFunctor.obj ((F.map q.op.toLoc).l.toFunctor.obj N) :=
  (Adjunction.ofCat (F.map p.op.toLoc).adj).homEquiv _ _
    (spanArrow a b p q w (𝟙 ((F.map a.op.toLoc).l.toFunctor.obj
      ((F.map b.op.toLoc).r.toFunctor.obj N))))

theorem spanArrow_asMate (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj
    ((F.map b.op.toLoc).r.toFunctor.obj N)) :
    spanArrow a b p q w m =
      ((Adjunction.ofCat (F.map p.op.toLoc).adj).homEquiv _ _).symm
        (m ≫ baseChangeMate a b p q w N) := by
  rw [Adjunction.homEquiv_naturality_left_symm]
  unfold baseChangeMate
  rw [Equiv.symm_apply_apply]
  simp [spanArrow, spanArrowAt]

/-- The span adjunction induces a Hom equivalence precisely when the canonical
base-change mate is invertible. This is the local step of descent comparison. -/
def spanHomEquiv [IsIso (baseChangeMate a b p q w N)] :
    (M ⟶ (F.map a.op.toLoc).l.toFunctor.obj ((F.map b.op.toLoc).r.toFunctor.obj N)) ≃
      (((leftF F).map p.op.toLoc).toFunctor.obj M ⟶
        ((leftF F).map q.op.toLoc).toFunctor.obj N) where
  toFun := spanArrow a b p q w
  invFun m := (Adjunction.ofCat (F.map p.op.toLoc).adj).homEquiv _ _ m ≫
    inv (baseChangeMate a b p q w N)
  left_inv m := by
    rw [spanArrow_asMate]
    let e := (Adjunction.ofCat (F.map p.op.toLoc).adj).homEquiv M
      ((F.map q.op.toLoc).l.toFunctor.obj N)
    change e (e.symm (m ≫ baseChangeMate a b p q w N)) ≫ inv (baseChangeMate a b p q w N) = m
    rw [Equiv.apply_symm_apply, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  right_inv m := by
    erw [spanArrow_asMate, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Equiv.symm_apply_apply]

end Mates

section SpanCalculus

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'}}
variable {S A B P : C} (a : A ⟶ S) (b : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B) (r : P ⟶ S)
variable (hp : p ≫ a = r) (hq : q ≫ b = r)
variable {M : (F.obj (.mk (op A))).obj}

theorem spanArrowAt_unit (Z : (F.obj (.mk (op S))).obj)
    (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj Z) :
    spanArrowAt a b p q r hp hq
      (m ≫ (F.map a.op.toLoc).l.toFunctor.map ((F.map b.op.toLoc).adj.unit.toNatTrans.app Z)) =
      ((leftF F).map p.op.toLoc).toFunctor.map m ≫
        ((leftF F).mapComp' a.op.toLoc p.op.toLoc r.op.toLoc
          (congrArg (fun k => k.op.toLoc) hp)).inv.toNatTrans.app Z ≫
        ((leftF F).mapComp' b.op.toLoc q.op.toLoc r.op.toLoc
          (congrArg (fun k => k.op.toLoc) hq)).hom.toNatTrans.app Z := by
  simp only [spanArrowAt, Functor.map_comp, Category.assoc]
  erw [(leftF F).mapComp'_inv_naturality_assoc a.op.toLoc p.op.toLoc r.op.toLoc
    (congrArg (fun k => k.op.toLoc) hp) ((F.map b.op.toLoc).adj.unit.toNatTrans.app Z)]
  erw [(leftF F).mapComp'_hom_naturality_assoc b.op.toLoc q.op.toLoc r.op.toLoc
    (congrArg (fun k => k.op.toLoc) hq) ((F.map b.op.toLoc).adj.unit.toNatTrans.app Z)]
  erw [← Functor.map_comp, Adj.left_triangle_components (F.map b.op.toLoc) Z]
  simp

omit q hq in
theorem spanArrowAt_nested {T : C}
    {N : (F.obj (.mk (op B))).obj}
    (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj ((F.map b.op.toLoc).r.toFunctor.obj N))
    (g : T ⟶ P) (h : T ⟶ B) (p' : T ⟶ A) (t : T ⟶ S)
    (hg : g ≫ r = t) (hh : h ≫ b = t) (hp' : g ≫ p = p') :
    spanArrowAt r b g h t hg hh
      (((leftF F).map p.op.toLoc).toFunctor.map m ≫
        ((leftF F).mapComp' a.op.toLoc p.op.toLoc r.op.toLoc
          (congrArg (fun k => k.op.toLoc) hp)).inv.toNatTrans.app _) =
      ((leftF F).mapComp' p.op.toLoc g.op.toLoc p'.op.toLoc
        (congrArg (fun k => k.op.toLoc) hp')).inv.toNatTrans.app M ≫
      spanArrowAt a b p' h t (by rw [← hp', Category.assoc, hp, hg]) hh m := by
  have ht : p' ≫ a = t := by rw [← hp', Category.assoc, hp, hg]
  simp only [spanArrowAt, Functor.map_comp, Category.assoc]
  erw [(leftF F).mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app_assoc
    a.op.toLoc p.op.toLoc g.op.toLoc r.op.toLoc p'.op.toLoc t.op.toLoc
    (congrArg (fun k => k.op.toLoc) hp) (congrArg (fun k => k.op.toLoc) hp')
    (congrArg (fun k => k.op.toLoc) hg) ((F.map b.op.toLoc).r.toFunctor.obj N)]
  erw [(leftF F).mapComp'_inv_naturality_assoc p.op.toLoc g.op.toLoc p'.op.toLoc
    (congrArg (fun k => k.op.toLoc) hp') m]

end SpanCalculus

section Reconstruction

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'}}

theorem spanArrowAt_common {S A B P : C} (a : A ⟶ S) (b : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B)
    (r r' : P ⟶ S) (hp : p ≫ a = r) (hq : q ≫ b = r) (hp' : p ≫ a = r') (hq' : q ≫ b = r')
    {M : (F.obj (.mk (op A))).obj} {N : (F.obj (.mk (op B))).obj}
    (m : M ⟶ (F.map a.op.toLoc).l.toFunctor.obj ((F.map b.op.toLoc).r.toFunctor.obj N)) :
    spanArrowAt a b p q r hp hq m = spanArrowAt a b p q r' hp' hq' m := by
  obtain rfl : r = r' := hp.symm.trans hp'
  rfl

/-- The ordinary Beck-Chevalley condition on the canonical mates of pullback squares. -/
def HasInvertibleBaseChange (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'}) : Prop :=
  ∀ {S A B P : C} (a : A ⟶ S) (b : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B)
    (h : IsPullback p q a b) (N : (F.obj (.mk (op B))).obj),
    IsIso (baseChangeMate a b p q h.w N)

variable (hBC : HasInvertibleBaseChange F)
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (D : (leftF F).DescentData f)

/-- Recover the coalgebra-shaped arrow from the mate of the ordinary descent
isomorphism on the chosen pullback. -/
def reconstructedHom (i j : ι) :
    D.obj i ⟶ (F.map (f i).op.toLoc).l.toFunctor.obj
      ((F.map (f j).op.toLoc).r.toFunctor.obj (D.obj j)) := by
  let s := sq i j
  letI : IsIso (baseChangeMate (f i) (f j) s.p₁ s.p₂ s.condition (D.obj j)) :=
    hBC (f i) (f j) s.p₁ s.p₂ s.isPullback (D.obj j)
  exact (spanHomEquiv (f i) (f j) s.p₁ s.p₂ s.condition).symm
    (D.hom s.p s.p₁ s.p₂ s.hp₁ s.hp₂)

theorem reconstructedHom_pair (i j : ι) :
    spanArrowAt (f i) (f j) (sq i j).p₁ (sq i j).p₂ (sq i j).p
      (sq i j).hp₁ (sq i j).hp₂ (reconstructedHom hBC sq D i j) =
    D.hom (sq i j).p (sq i j).p₁ (sq i j).p₂ (sq i j).hp₁ (sq i j).hp₂ := by
  let s := sq i j
  letI : IsIso (baseChangeMate (f i) (f j) s.p₁ s.p₂ s.condition (D.obj j)) :=
    hBC (f i) (f j) s.p₁ s.p₂ s.isPullback (D.obj j)
  rw [spanArrowAt_common _ _ _ _ _ (s.p₁ ≫ f i) _ _ rfl s.condition.symm]
  exact (spanHomEquiv (f i) (f j) s.p₁ s.p₂ s.condition).apply_symm_apply _

theorem reconstructedHom_span ⦃Z : C⦄ (r : Z ⟶ S) ⦃i j : ι⦄
    (p : Z ⟶ X i) (q : Z ⟶ X j) (hp : p ≫ f i = r) (hq : q ≫ f j = r) :
    spanArrowAt (f i) (f j) p q r hp hq (reconstructedHom hBC sq D i j) =
      D.hom r p q hp hq := by
  obtain ⟨l⟩ := ChosenPullback.LiftStruct.nonempty (h := sq i j) (hp.trans hq.symm) hp
  rw [← spanArrowAt_pull (f i) (f j) (sq i j).p₁ (sq i j).p₂ (sq i j).p
    (sq i j).hp₁ (sq i j).hp₂ (reconstructedHom hBC sq D i j)
    l.f p q r l.f_p l.f_p₁ l.f_p₂]
  rw [reconstructedHom_pair hBC sq D]
  exact D.pullHom_hom l.f (sq i j).p r l.f_p (sq i j).p₁ (sq i j).p₂
    (sq i j).hp₁ (sq i j).hp₂ p q l.f_p₁ l.f_p₂

theorem reconstructedHom_counit (i : ι) :
    reconstructedHom hBC sq D i i ≫ (F.map (f i).op.toLoc).adj.counit.toNatTrans.app _ = 𝟙 _ := by
  have hh := reconstructedHom_span hBC sq D (f i) (𝟙 (X i)) (𝟙 (X i))
    (Category.id_comp _) (Category.id_comp _)
  rw [D.hom_self _ _ (Category.id_comp _)] at hh
  simp only [spanArrowAt, Category.assoc, ← reassoc_of% Cat.Hom₂.comp_app,
    Iso.inv_hom_id, Cat.Hom₂.id_app, Category.id_comp] at hh
  rw [← Functor.map_comp] at hh
  let L := ((leftF F).map (𝟙 (X i)).op.toLoc).toFunctor
  let A : Cat.{v', u'} := (leftF F).obj (.mk (op (X i)))
  letI : (Cat.Hom.toFunctor (𝟙 A)).Faithful := by
    change (𝟭 A).Faithful
    infer_instance
  letI : L.Faithful := Functor.Faithful.of_iso
    (Cat.Hom.toNatIso ((leftF F).mapId (.mk (op (X i))))).symm
  apply L.map_injective
  rw [L.map_id]
  exact hh

end Reconstruction

section Coassociativity

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'}}

theorem spanArrowAt_injective {S A B P : C} (a : A ⟶ S) (b : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B)
    (r : P ⟶ S) (hp : p ≫ a = r) (hq : q ≫ b = r)
    (h : IsPullback p q a b) (hBC : HasInvertibleBaseChange F)
    {M : (F.obj (.mk (op A))).obj} {N : (F.obj (.mk (op B))).obj} :
    Function.Injective (spanArrowAt a b p q r hp hq (M := M) (N := N)) := by
  letI : IsIso (baseChangeMate a b p q h.w N) := hBC a b p q h N
  intro m m' he
  apply (spanHomEquiv a b p q h.w (M := M) (N := N)).injective
  change spanArrowAt a b p q (p ≫ a) rfl h.w.symm m =
    spanArrowAt a b p q (p ≫ a) rfl h.w.symm m'
  rw [spanArrowAt_common a b p q (p ≫ a) r rfl h.w.symm hp hq,
    spanArrowAt_common a b p q (p ≫ a) r rfl h.w.symm hp hq]
  exact he

variable (hBC : HasInvertibleBaseChange F)
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (D : (leftF F).DescentData f)
variable [HasPullbacks C]

theorem reconstructedHom_coassoc (i j k : ι) :
    reconstructedHom hBC sq D i j ≫
      (F.map (f i).op.toLoc).l.toFunctor.map ((F.map (f j).op.toLoc).r.toFunctor.map
        (reconstructedHom hBC sq D j k)) =
    reconstructedHom hBC sq D i k ≫ (F.map (f i).op.toLoc).l.toFunctor.map
      ((F.map (f j).op.toLoc).adj.unit.toNatTrans.app _) := by
  let s := sq i j
  let p := s.p₁
  let q := s.p₂
  let r := s.p
  have hp : p ≫ f i = r := s.hp₁
  have hq : q ≫ f j = r := s.hp₂
  let g := pullback.fst r (f k)
  let h := pullback.snd r (f k)
  let t := g ≫ r
  let a' := g ≫ p
  let b' := g ≫ q
  have hh : h ≫ f k = t := pullback.condition.symm
  have ha' : a' ≫ f i = t := by rw [Category.assoc, hp]
  have hb' : b' ≫ f j = t := by rw [Category.assoc, hq]
  let Z := (F.map (f k).op.toLoc).r.toFunctor.obj (D.obj k)
  let c_j := ((leftF F).mapComp' (f j).op.toLoc q.op.toLoc r.op.toLoc
    (congrArg (fun z => z.op.toLoc) hq))
  let c_i := ((leftF F).mapComp' (f i).op.toLoc p.op.toLoc r.op.toLoc
    (congrArg (fun z => z.op.toLoc) hp))
  apply (spanArrowAt_injective (f i) (f j) p q r hp hq s.isPullback hBC)
  apply (cancel_mono (c_j.inv.toNatTrans.app Z)).1
  apply (spanArrowAt_injective r (f k) g h t rfl hh (IsPullback.of_hasPullback r (f k)) hBC)
  have h1 : spanArrowAt (f i) (f j) p q r hp hq
      (reconstructedHom hBC sq D i j ≫
        (F.map (f i).op.toLoc).l.toFunctor.map ((F.map (f j).op.toLoc).r.toFunctor.map
          (reconstructedHom hBC sq D j k))) =
      D.hom r p q hp hq ≫ ((leftF F).map q.op.toLoc).toFunctor.map
        (reconstructedHom hBC sq D j k) := by
    rw [spanArrowAt_postcomp, reconstructedHom_span hBC sq D]
  have h2 : spanArrowAt (f i) (f j) p q r hp hq
      (reconstructedHom hBC sq D i k ≫ (F.map (f i).op.toLoc).l.toFunctor.map
        ((F.map (f j).op.toLoc).adj.unit.toNatTrans.app Z)) ≫ c_j.inv.toNatTrans.app Z =
      ((leftF F).map p.op.toLoc).toFunctor.map (reconstructedHom hBC sq D i k) ≫
        c_i.inv.toNatTrans.app Z := by
    rw [spanArrowAt_unit]
    simp only [Category.assoc]
    change ((leftF F).map p.op.toLoc).toFunctor.map (reconstructedHom hBC sq D i k) ≫
      c_i.inv.toNatTrans.app Z ≫ c_j.hom.toNatTrans.app Z ≫ c_j.inv.toNatTrans.app Z = _
    rw [Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
  erw [h1, h2]
  rw [Category.assoc, spanArrowAt_precomp]
  erw [spanArrowAt_nested (f j) (f k) q r hq (reconstructedHom hBC sq D j k) g h b' t
    rfl hh rfl]
  erw [spanArrowAt_nested (f i) (f k) p r hp (reconstructedHom hBC sq D i k) g h a' t
    rfl hh rfl]
  let c := ((leftF F).mapComp' p.op.toLoc g.op.toLoc a'.op.toLoc rfl)
  apply (cancel_epi (c.hom.toNatTrans.app (D.obj i))).1
  erw [Cat.Hom.hom_inv_id_toNatTrans_app_assoc c (D.obj i)]
  suffices H : pullHom (D.hom r p q hp hq) g a' b' rfl rfl ≫
      spanArrowAt (f j) (f k) b' h t hb' hh (reconstructedHom hBC sq D j k) =
    spanArrowAt (f i) (f k) a' h t ha' hh (reconstructedHom hBC sq D i k) by
    simpa only [pullHom, Category.assoc] using H
  rw [D.pullHom_hom g r t rfl p q hp hq a' b' rfl rfl,
    reconstructedHom_span hBC sq D, reconstructedHom_span hBC sq D, D.hom_comp]

end Coassociativity

section Equivalence

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'}}
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
variable [HasPullbacks C] (hBC : HasInvertibleBaseChange F)
variable (sq : ∀ i j, ChosenPullback (f i) (f j))

/-- The ordinary span descent datum recovers a genuine descent coalgebra. -/
def descentToCoalgebraObj (D : (leftF F).DescentData f) : F.DescentDataAsCoalgebra f where
  obj := D.obj
  hom := reconstructedHom hBC sq D
  counit := reconstructedHom_counit hBC sq D
  coassoc := reconstructedHom_coassoc hBC sq D

theorem reconstructedHom_natural {D₁ D₂ : (leftF F).DescentData f} (φ : D₁ ⟶ D₂) (i j : ι) :
    reconstructedHom hBC sq D₁ i j ≫
      (F.map (f i).op.toLoc).l.toFunctor.map ((F.map (f j).op.toLoc).r.toFunctor.map (φ.hom j)) =
    φ.hom i ≫ reconstructedHom hBC sq D₂ i j := by
  let s := sq i j
  apply (spanArrowAt_injective (f i) (f j) s.p₁ s.p₂ s.p s.hp₁ s.hp₂ s.isPullback hBC)
  rw [spanArrowAt_postcomp, spanArrowAt_precomp, reconstructedHom_span hBC sq D₁,
    reconstructedHom_span hBC sq D₂]
  exact (φ.comm s.p s.p₁ s.p₂ s.hp₁ s.hp₂).symm

/-- Inverse comparison, using the adjunction mates on the pullbacks. -/
def descentToCoalgebra : (leftF F).DescentData f ⥤ F.DescentDataAsCoalgebra f where
  obj D := descentToCoalgebraObj hBC sq D
  map φ := { hom := φ.hom, comm := reconstructedHom_natural hBC sq φ }
  map_id := by intros; ext i; rfl
  map_comp := by intros; ext i; rfl

theorem reconstructedHom_coalgebraToDescentObj (D : F.DescentDataAsCoalgebra f) (i j : ι) :
    reconstructedHom hBC sq (coalgebraToDescentObj D) i j = D.hom i j := by
  let s := sq i j
  apply (spanArrowAt_injective (f i) (f j) s.p₁ s.p₂ s.p s.hp₁ s.hp₂ s.isPullback hBC)
  rw [reconstructedHom_span hBC sq]
  rfl

/-- Bénabou–Roubaud comparison for an arbitrary family of arrows:
the native span descent data and native descent coalgebras are canonically
equivalent under the Beck–Chevalley condition. -/
def coalgebraToDescentEquiv : F.DescentDataAsCoalgebra f ≌ (leftF F).DescentData f where
  functor := coalgebraToDescent
  inverse := descentToCoalgebra hBC sq
  unitIso := NatIso.ofComponents (fun D ↦ Pseudofunctor.DescentDataAsCoalgebra.isoMk
    (fun _ ↦ Iso.refl _) (fun i j ↦ by
      change D.hom i j ≫ (F.map (f i).op.toLoc).l.toFunctor.map
        ((F.map (f j).op.toLoc).r.toFunctor.map (𝟙 (D.obj j))) =
        𝟙 (D.obj i) ≫ reconstructedHom hBC sq (coalgebraToDescentObj D) i j
      erw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
        reconstructedHom_coalgebraToDescentObj hBC sq D i j]))
    (fun {D₁ D₂} φ ↦ by ext i; change φ.hom i ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom i; simp)
  counitIso := NatIso.ofComponents (fun D ↦ Pseudofunctor.DescentData.isoMk
    (fun _ ↦ Iso.refl _) (fun Y r i j p q hp hq ↦ by
      change ((leftF F).map p.op.toLoc).toFunctor.map (𝟙 (D.obj i)) ≫
        D.hom r p q hp hq = spanArrowAt (f i) (f j) p q r hp hq
          (reconstructedHom hBC sq D i j) ≫
            ((leftF F).map q.op.toLoc).toFunctor.map (𝟙 (D.obj j))
      erw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
        reconstructedHom_span hBC sq D]))
    (fun {D₁ D₂} φ ↦ by ext i; change φ.hom i ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom i; simp)
  functor_unitIso_comp D := by ext i; change 𝟙 (D.obj i) ≫ 𝟙 _ = 𝟙 _; simp

/-- The pullback comparison itself agrees with the usual descent functor.
In particular no choices of inverse mate affect the comparison with pullback. -/
def comparisonToDescentIso :
    F.toDescentDataAsCoalgebra f ⋙ coalgebraToDescent ≅ (leftF F).toDescentData f :=
  NatIso.ofComponents (fun M ↦ Pseudofunctor.DescentData.isoMk
    (fun _ ↦ Iso.refl _) (fun Y r i j p q hp hq ↦ by
      change ((leftF F).map p.op.toLoc).toFunctor.map (𝟙 _) ≫
        (((leftF F).mapComp' (f i).op.toLoc p.op.toLoc r.op.toLoc
          (congrArg (fun z => z.op.toLoc) hp)).inv.toNatTrans.app M ≫
          ((leftF F).mapComp' (f j).op.toLoc q.op.toLoc r.op.toLoc
            (congrArg (fun z => z.op.toLoc) hq)).hom.toNatTrans.app M) =
        spanArrowAt (f i) (f j) p q r hp hq
          ((F.map (f i).op.toLoc).l.toFunctor.map
            ((F.map (f j).op.toLoc).adj.unit.toNatTrans.app M)) ≫
          ((leftF F).map q.op.toLoc).toFunctor.map (𝟙 _)
      erw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      have h := spanArrowAt_unit (f i) (f j) p q r hp hq M
        (𝟙 ((F.map (f i).op.toLoc).l.toFunctor.obj M))
      simpa only [Category.id_comp, _root_.CategoryTheory.Functor.map_id] using h.symm))
    (fun {M N} φ ↦ by ext i; change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl)

end Equivalence

section EffectiveDescent

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'}}
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
variable [HasPullbacks C]

/-- The ordinary chosen pullback supplied by the ambient category. -/
def canonicalPullback {A B : C} (a : A ⟶ S) (b : B ⟶ S) : ChosenPullback a b where
  pullback := pullback a b
  p₁ := pullback.fst a b
  p₂ := pullback.snd a b
  condition := pullback.condition
  isLimit := (IsPullback.of_hasPullback a b).isLimit

/-- The Bénabou–Roubaud equivalence with inverse computed on ordinary
categorical pullbacks. -/
def descentCoalgebraEquivalence (hBC : HasInvertibleBaseChange F) :
    (leftF F).DescentData f ≌ F.DescentDataAsCoalgebra f :=
  (coalgebraToDescentEquiv hBC (fun i j ↦ canonicalPullback (f i) (f j))).symm

/-- Effective descent for a family agrees with effectiveness of its
coalgebra comparison. -/
theorem effectiveDescent_iff_coalgebraComparison (hBC : HasInvertibleBaseChange F) :
    ((leftF F).toDescentData f).IsEquivalence ↔
      (F.toDescentDataAsCoalgebra f).IsEquivalence := by
  let E := descentCoalgebraEquivalence (f := f) hBC
  letI : (coalgebraToDescent (F := F) (f := f)).IsEquivalence :=
    by change E.inverse.IsEquivalence; infer_instance
  rw [← Functor.isEquivalence_iff_of_iso (comparisonToDescentIso (F := F) (f := f))]
  constructor
  · intro h
    exact Functor.isEquivalence_of_comp_right (F.toDescentDataAsCoalgebra f)
      (coalgebraToDescent (F := F) (f := f))
  · intro h
    infer_instance

variable {A : C} (a : A ⟶ S)

/-- For a single morphism, classical Čech descent is the category of actual
coalgebras of the pullback/pushforward comonad. -/
def cechDescentComonadEquivalence (hBC : HasInvertibleBaseChange F) :
    (leftF F).DescentData (fun (_ : PUnit) ↦ a) ≌
      (Adjunction.ofCat (F.map a.op.toLoc).adj).toComonad.Coalgebra :=
  (descentCoalgebraEquivalence hBC).trans
    (Pseudofunctor.DescentDataAsCoalgebra.coalgebraEquivalence F PUnit a)

/-- Effective ordinary descent along a morphism is equivalent to comonadicity
of its pullback functor: the Bénabou–Roubaud theorem. -/
theorem effectiveCechDescent_iff_comonadic (hBC : HasInvertibleBaseChange F) :
    ((leftF F).toDescentData (fun (_ : PUnit) ↦ a)).IsEquivalence ↔
      (Comonad.comparison (Adjunction.ofCat (F.map a.op.toLoc).adj)).IsEquivalence :=
  (effectiveDescent_iff_coalgebraComparison hBC).trans
    (Pseudofunctor.isEquivalence_toDescentDataAsCoalgebra_iff_isEquivalence_comonadComparison (F := F) PUnit a)

end EffectiveDescent

section CanonicalComparison

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v',u'}}
variable {S A B P : C} (a : A ⟶ S) (b : B ⟶ S) (p : P ⟶ A) (q : P ⟶ B)
variable (w : p ≫ a = q ≫ b)

theorem baseChangeMate_natural {N N' : (F.obj (.mk (op B))).obj} (g : N ⟶ N') :
    (F.map a.op.toLoc).l.toFunctor.map ((F.map b.op.toLoc).r.toFunctor.map g) ≫
      baseChangeMate a b p q w N' =
    baseChangeMate a b p q w N ≫ (F.map p.op.toLoc).r.toFunctor.map
      ((F.map q.op.toLoc).l.toFunctor.map g) := by
  let adj := Adjunction.ofCat (F.map p.op.toLoc).adj
  apply (adj.homEquiv _ _).symm.injective
  rw [← spanArrow_asMate a b p q w, Adjunction.homEquiv_naturality_right_symm]
  change spanArrow a b p q w
    ((F.map a.op.toLoc).l.toFunctor.map ((F.map b.op.toLoc).r.toFunctor.map g)) =
    (adj.homEquiv _ _).symm (baseChangeMate a b p q w N) ≫
      ((F.map q.op.toLoc).l.toFunctor.map g)
  rw [← Category.id_comp ((F.map a.op.toLoc).l.toFunctor.map
    ((F.map b.op.toLoc).r.toFunctor.map g))]
  change spanArrowAt a b p q (p ≫ a) rfl w.symm (_ ≫ _) = _
  rw [spanArrowAt_postcomp]
  unfold baseChangeMate
  rw [Equiv.symm_apply_apply]
  rfl

/-- The ordinary mate of the pseudofunctor's commutative-square isomorphism. -/
def baseChangeTransformation :
    (F.map b.op.toLoc).r.toFunctor ⋙ (F.map a.op.toLoc).l.toFunctor ⟶
      (F.map q.op.toLoc).l.toFunctor ⋙ (F.map p.op.toLoc).r.toFunctor where
  app := baseChangeMate a b p q w
  naturality _ _ g := baseChangeMate_natural a b p q w g

/-- The commutative square of actual pullback functors. -/
def pullbackSquareIso :
    (F.map a.op.toLoc).l.toFunctor ⋙ (F.map p.op.toLoc).l.toFunctor ≅
      (F.map b.op.toLoc).l.toFunctor ⋙ (F.map q.op.toLoc).l.toFunctor :=
  (Cat.Hom.toNatIso ((leftF F).mapComp' a.op.toLoc p.op.toLoc (p ≫ a).op.toLoc rfl)).symm ≪≫
    Cat.Hom.toNatIso ((leftF F).mapComp' b.op.toLoc q.op.toLoc (p ≫ a).op.toLoc
      (congrArg (fun z => z.op.toLoc) w.symm))

/-- The base-change transformation is exactly Mathlib's mates correspondence
applied to the coherence isomorphism of the square of pullbacks. -/
theorem baseChangeTransformation_eq_mate :
    baseChangeTransformation a b p q w (F := F) =
      _root_.CategoryTheory.mateEquiv (Adjunction.ofCat (F.map b.op.toLoc).adj)
        (Adjunction.ofCat (F.map p.op.toLoc).adj) (pullbackSquareIso a b p q w (F := F)).hom := by
  ext N
  let adj := Adjunction.ofCat (F.map p.op.toLoc).adj
  apply (adj.homEquiv _ _).symm.injective
  change (adj.homEquiv _ _).symm (baseChangeMate a b p q w N) =
    (adj.homEquiv _ _).symm _
  unfold baseChangeMate
  rw [Equiv.symm_apply_apply]
  change _ = (F.map p.op.toLoc).l.toFunctor.map _ ≫
    (F.map p.op.toLoc).adj.counit.toNatTrans.app _
  erw [_root_.CategoryTheory.mateEquiv_counit]
  unfold spanArrow spanArrowAt pullbackSquareIso
  simp

/-- Beck–Chevalley is the invertibility of this actual natural transformation
on pullback squares, not a postulated descent comparison. -/
def pullbackBaseChangeIso (h : IsPullback p q a b) (hBC : HasInvertibleBaseChange F) :
    (F.map b.op.toLoc).r.toFunctor ⋙ (F.map a.op.toLoc).l.toFunctor ≅
      (F.map q.op.toLoc).l.toFunctor ⋙ (F.map p.op.toLoc).r.toFunctor := by
  letI : ∀ N, IsIso ((baseChangeTransformation a b p q w (F := F)).app N) :=
    fun N ↦ hBC a b p q h N
  letI : IsIso (baseChangeTransformation a b p q w (F := F)) :=
    (NatTrans.isIso_iff_isIso_app _).2 inferInstance
  exact asIso (baseChangeTransformation a b p q w)

variable [HasPullbacks C]
variable {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The inverse equivalence identifies ordinary pullback descent with the
coalgebra comparison. -/
def inverseComparisonToCoalgebraIso (hBC : HasInvertibleBaseChange F) :
    (leftF F).toDescentData f ⋙ (descentCoalgebraEquivalence hBC).functor ≅
      F.toDescentDataAsCoalgebra f := by
  let E := descentCoalgebraEquivalence (f := f) hBC
  let I := F.toDescentDataAsCoalgebra f
  exact _root_.CategoryTheory.Functor.isoWhiskerRight (comparisonToDescentIso (F := F) (f := f)).symm E.functor ≪≫
    Functor.associator I E.inverse E.functor ≪≫
    _root_.CategoryTheory.Functor.isoWhiskerLeft I E.counitIso ≪≫ Functor.rightUnitor I

/-- The singleton equivalence identifies ordinary pullback comparison with
the actual comonad comparison, compatibly with both constructions. -/
def cechDescentComonadComparisonIso (hBC : HasInvertibleBaseChange F) :
    (leftF F).toDescentData (fun (_ : PUnit) ↦ a) ⋙
      (cechDescentComonadEquivalence a hBC).functor ≅
      Comonad.comparison (Adjunction.ofCat (F.map a.op.toLoc).adj) := by
  let E := descentCoalgebraEquivalence (f := fun (_ : PUnit) ↦ a) hBC
  let E' := Pseudofunctor.DescentDataAsCoalgebra.coalgebraEquivalence F PUnit a
  let I := (leftF F).toDescentData (fun (_ : PUnit) ↦ a)
  exact (Functor.associator I E.functor E'.functor).symm ≪≫
    _root_.CategoryTheory.Functor.isoWhiskerRight (inverseComparisonToCoalgebraIso (f := fun (_ : PUnit) ↦ a) hBC) E'.functor ≪≫
    Pseudofunctor.toDescentDataAsCoalgebraCompCoalgebraEquivalenceFunctorIso (F := F) PUnit a

/-- The native chosen-double/triple-pullback Čech model has the same
coalgebra comparison. -/
def chosenCechDescentCoalgebraEquivalence (hBC : HasInvertibleBaseChange F)
    (sq : ∀ i j, ChosenPullback (f i) (f j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)) :
    (leftF F).DescentData' sq sq₃ ≌ F.DescentDataAsCoalgebra f :=
  (Pseudofunctor.DescentData'.descentDataEquivalence (leftF F) sq sq₃).trans
    (descentCoalgebraEquivalence hBC)

end CanonicalComparison

end TruthMines.Core.CategoryTheory.DescentComparison

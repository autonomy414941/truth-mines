module

public import TruthMines.Core.CategoryTheory.AdjointLift
public import TruthMines.Core.CategoryTheory.DescentComparison
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# Adjunction-valued pseudofunctors restricted to full subcategories
-/

@[expose] public section

noncomputable section

section
open CategoryTheory Bicategory Opposite

universe u v u' v' w
namespace TruthMines.Core.CategoryTheory.RestrictedPseudofunctor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {B : Type u} [Bicategory B] (F : B ⥤ᵖ Cat.{v',u'})
variable (P : ∀ x : B, ObjectProperty (F.obj x))
variable (h : ∀ {a b : B} (f : a ⟶ b) (M : F.obj a), P a M → P b ((F.map f).toFunctor.obj M))

/-- Supply a stability witness explicitly to Mathlib's native
`Pseudofunctor.ObjectProperty.fullsubcategory`. -/
abbrev restrictPseudofunctor : B ⥤ᵖ Cat.{v',u'} :=
  let Q : F.ObjectProperty := ⟨P⟩
  letI : Q.IsClosedUnderMapObj := ⟨fun hM f ↦ h f _ hM⟩
  Q.fullsubcategory

end TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
end


section
universe u₁ u₂ u₃ v₁ v₂ v₃
open CategoryTheory

namespace TruthMines.Core.CategoryTheory.RestrictedAdjunction
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable (P : ObjectProperty C) (Q : ObjectProperty D)

abbrev restrictedFunctor (F : C ⥤ D) (h : ∀ M : C, P M → Q (F.obj M)) :
    P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) (fun M ↦ h M.obj M.property)

def restrictedNatTrans {F G : C ⥤ D} (hF : ∀ M, P M → Q (F.obj M))
    (hG : ∀ M, P M → Q (G.obj M)) (α : F ⟶ G) :
    restrictedFunctor P Q F hF ⟶ restrictedFunctor P Q G hG :=
  ((Q.fullyFaithfulι.whiskeringRight _).preimage
    (Functor.whiskerLeft P.ι α))

variable {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
variable (hL : ∀ M, P M → Q (L.obj M)) (hR : ∀ N, Q N → P (R.obj N))

/-- Restrict both ends of an adjunction to full subcategories stable
under the respective functors. -/
def restrictedAdjunction : restrictedFunctor P Q L hL ⊣ restrictedFunctor Q P R hR :=
  a.restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι (Iso.refl _) (Iso.refl _)

theorem restrictedAdjunction_unit (M : P.FullSubcategory) :
    ((restrictedAdjunction P Q a hL hR).unit.app M).hom = a.unit.app M.obj := by
  change P.ι.map ((restrictedAdjunction P Q a hL hR).unit.app M) = _
  unfold restrictedAdjunction
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  simp

theorem restrictedAdjunction_counit (N : Q.FullSubcategory) :
    ((restrictedAdjunction P Q a hL hR).counit.app N).hom = a.counit.app N.obj := by
  change Q.ι.map ((restrictedAdjunction P Q a hL hR).counit.app N) = _
  unfold restrictedAdjunction
  rw [Adjunction.map_restrictFullyFaithful_counit_app]
  simp

variable {L' : C ⥤ D} {R' : D ⥤ C} (a' : L' ⊣ R')
variable (hL' : ∀ M, P M → Q (L'.obj M)) (hR' : ∀ N, Q N → P (R'.obj N))

theorem conjugateEquiv_restricted (α : L' ⟶ L) (N : Q.FullSubcategory) :
    ((conjugateEquiv (restrictedAdjunction P Q a hL hR)
      (restrictedAdjunction P Q a' hL' hR') (restrictedNatTrans P Q hL' hL α)).app N).hom =
      (conjugateEquiv a a' α).app N.obj := by
  simp only [conjugateEquiv_apply_app]
  change _ = _
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    restrictedAdjunction_unit]
  change a'.unit.app (R.obj N.obj) ≫ R'.map (α.app (R.obj N.obj)) ≫
    R'.map (((restrictedAdjunction P Q a hL hR).counit.app N).hom) = _
  rw [restrictedAdjunction_counit]

end TruthMines.Core.CategoryTheory.RestrictedAdjunction

namespace TruthMines.Core.CategoryTheory.RestrictedAdjunction
open CategoryTheory
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
variable (P : ObjectProperty C) (Q : ObjectProperty D) (T : ObjectProperty E)
variable {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
variable {K : D ⥤ E} {V : E ⥤ D} (b : K ⊣ V)
variable (hL : ∀ M, P M → Q (L.obj M)) (hR : ∀ N, Q N → P (R.obj N))
variable (hK : ∀ M, Q M → T (K.obj M)) (hV : ∀ N, T N → Q (V.obj N))

theorem restrictedAdjunction_comp :
    restrictedAdjunction P T (a.comp b)
      (fun M hm ↦ hK _ (hL M hm)) (fun N hn ↦ hR _ (hV N hn)) =
    (restrictedAdjunction P Q a hL hR).comp (restrictedAdjunction Q T b hK hV) := by
  apply Adjunction.ext
  ext M
  rw [restrictedAdjunction_unit, Adjunction.comp_unit_app, Adjunction.comp_unit_app]
  change a.unit.app M.obj ≫ R.map (b.unit.app (L.obj M.obj)) =
      ((restrictedAdjunction P Q a hL hR).unit.app M).hom ≫
        R.map (((restrictedAdjunction Q T b hK hV).unit.app
          ((restrictedFunctor P Q L hL).obj M)).hom)
  rw [restrictedAdjunction_unit, restrictedAdjunction_unit]
  rfl

end TruthMines.Core.CategoryTheory.RestrictedAdjunction
end


section
open CategoryTheory Bicategory

universe u v u' v' w
namespace TruthMines.Core.CategoryTheory.RestrictedAdjunction

open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
open TruthMines.Core.CategoryTheory.AdjointLift
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type u} [Bicategory B] (F : B ⥤ᵖ Adj Cat.{v',u'})
variable (P : ∀ x : B, ObjectProperty (F.obj x).obj)
variable (hL : ∀ {a b : B} (f : a ⟶ b) (M : (F.obj a).obj),
  P a M → P b ((F.map f).l.toFunctor.obj M))
variable (hR : ∀ {a b : B} (f : a ⟶ b) (N : (F.obj b).obj),
  P b N → P a ((F.map f).r.toFunctor.obj N))

abbrev restrictedLeftPseudo := restrictPseudofunctor (F.comp Adj.forget₁) P @hL

def restrictedRightMap {a b : B} (f : a ⟶ b) :
    (restrictedLeftPseudo F P @hL).obj b ⟶ (restrictedLeftPseudo F P @hL).obj a :=
  (restrictedFunctor (P b) (P a) (F.map f).r.toFunctor (hR f)).toCatHom

def restrictedAdjMap {a b : B} (f : a ⟶ b) :
    Bicategory.Adjunction ((restrictedLeftPseudo F P @hL).map f) (restrictedRightMap F P @hL @hR f) :=
  (restrictedAdjunction (P a) (P b) (CategoryTheory.Adjunction.ofCat (F.map f).adj)
    (hL f) (hR f)).toCat

def restrictedAdjPseudo : B ⥤ᵖ Adj Cat.{v',u'} :=
  liftAdjoints (restrictedLeftPseudo F P @hL) (@restrictedRightMap B _ F P @hL @hR)
    (@restrictedAdjMap B _ F P @hL @hR)

theorem restrictedAdjPseudo_mapComp_right_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (M : ((restrictedAdjPseudo F P @hL @hR).obj c).obj) :
    (((restrictedAdjPseudo F P @hL @hR).mapComp f g).hom.τr.toNatTrans.app M).hom =
      (F.mapComp f g).hom.τr.toNatTrans.app M.obj := by
  change ((Bicategory.conjugateEquiv _ _ ((restrictedLeftPseudo F P @hL).mapComp f g).hom).toNatTrans.app M).hom = _
  rw [Bicategory.toNatTrans_conjugateEquiv]
  change (((_root_.CategoryTheory.conjugateEquiv
      (CategoryTheory.Adjunction.ofCat ((restrictedAdjMap F P @hL @hR f).comp
        (restrictedAdjMap F P @hL @hR g)))
      (CategoryTheory.Adjunction.ofCat (restrictedAdjMap F P @hL @hR (f ≫ g))))
      ((restrictedLeftPseudo F P @hL).mapComp f g).hom.toNatTrans).app M).hom = _
  rw [Bicategory.Adjunction.ofCat_comp]
  change (((_root_.CategoryTheory.conjugateEquiv
      ((restrictedAdjunction (P a) (P b) (CategoryTheory.Adjunction.ofCat (F.map f).adj)
        (hL f) (hR f)).comp
      (restrictedAdjunction (P b) (P c) (CategoryTheory.Adjunction.ofCat (F.map g).adj)
        (hL g) (hR g)))
      (restrictedAdjunction (P a) (P c) (CategoryTheory.Adjunction.ofCat (F.map (f ≫ g)).adj)
        (hL (f ≫ g)) (hR (f ≫ g))))
      ((restrictedLeftPseudo F P @hL).mapComp f g).hom.toNatTrans).app M).hom = _
  rw [← restrictedAdjunction_comp]
  have h := conjugateEquiv_restricted (P a) (P c)
    ((CategoryTheory.Adjunction.ofCat (F.map f).adj).comp (CategoryTheory.Adjunction.ofCat (F.map g).adj))
    (fun M hm ↦ hL g _ (hL f M hm)) (fun N hn ↦ hR f _ (hR g N hn))
    (CategoryTheory.Adjunction.ofCat (F.map (f ≫ g)).adj)
    (hL (f ≫ g)) (hR (f ≫ g)) (F.mapComp f g).hom.τl.toNatTrans M
  -- The left parameter is the restricted left coherence, and its
  -- conjugate is the actual right coherence of the original Adj cell.
  have hLcomp : ((restrictedLeftPseudo F P @hL).mapComp f g).hom.toNatTrans =
      restrictedNatTrans (P a) (P c) (hL (f ≫ g)) (fun M hm ↦ hL g _ (hL f M hm))
        (F.mapComp f g).hom.τl.toNatTrans := by
    ext M
    simp [restrictedLeftPseudo, restrictPseudofunctor, restrictedNatTrans,
      Pseudofunctor.comp, Adj.forget₁, PrelaxFunctor.map₂Iso]
  rw [hLcomp]
  refine h.trans ?_
  erw [← Bicategory.Adjunction.ofCat_comp, ← Bicategory.toNatTrans_conjugateEquiv]
  exact congrArg (fun k ↦ k.toNatTrans.app M.obj) (F.mapComp f g).hom.conjugateEquiv_τl

end TruthMines.Core.CategoryTheory.RestrictedAdjunction

namespace TruthMines.Core.CategoryTheory.RestrictedAdjunction
open CategoryTheory Bicategory
open TruthMines.Core.CategoryTheory.RestrictedPseudofunctor
open TruthMines.Core.CategoryTheory.AdjointLift
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type u} [Bicategory B] (F : B ⥤ᵖ Adj Cat.{v',u'})
variable (P : ∀ x : B, ObjectProperty (F.obj x).obj)
variable (hL : ∀ {a b : B} (f : a ⟶ b) (M : (F.obj a).obj),
  P a M → P b ((F.map f).l.toFunctor.obj M))
variable (hR : ∀ {a b : B} (f : a ⟶ b) (N : (F.obj b).obj),
  P b N → P a ((F.map f).r.toFunctor.obj N))

theorem restrictedAdjPseudo_mapComp_right_heq {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (Γ : (F.obj a).obj ⥤ Type w) (M : (P c).FullSubcategory)
    (m : Γ.obj ((F.map f ≫ F.map g).r.toFunctor.obj M.obj))
    (hm : HEq (Γ.map ((F.mapComp f g).hom.τr.toNatTrans.app M.obj) m) m) :
    HEq (((P a).ι ⋙ Γ).map
      (((restrictedAdjPseudo F P @hL @hR).mapComp f g).hom.τr.toNatTrans.app M) m) m := by
  change HEq (Γ.map (((restrictedAdjPseudo F P @hL @hR).mapComp f g).hom.τr.toNatTrans.app M).hom m) m
  erw [restrictedAdjPseudo_mapComp_right_hom]
  exact hm

end TruthMines.Core.CategoryTheory.RestrictedAdjunction
end


section
universe u₁ u₂ u₃ v₁ v₂ v₃ w
open CategoryTheory Bicategory
namespace TruthMines.Core.CategoryTheory.RestrictedAdjunction
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- Reindexing by an equality of arrows of an ordinary category does not
change the elements obtained by applying a set-valued functor to the
right-adjoint coherence map. -/
theorem rightMapIsoComp_heq {C : Type u₁} [Category.{v₁} C]
    (J : LocallyDiscrete C ⥤ᵖ Adj Cat.{v₂,u₂})
    {X Y : LocallyDiscrete C} {f g : X ⟶ Y} (e : f ≅ g)
    {k : J.obj X ⟶ J.obj Y} (a : J.map g ⟶ k)
    (Γ : (J.obj X).obj ⥤ Type w) (M : (J.obj Y).obj)
    (m : Γ.obj (k.r.toFunctor.obj M))
    (hm : HEq (Γ.map (a.τr.toNatTrans.app M) m) m) :
    HEq (Γ.map (((J.map₂Iso e).hom ≫ a).τr.toNatTrans.app M) m) m := by
  obtain rfl : f = g := LocallyDiscrete.eq_of_hom e.hom
  have he : e = Iso.refl f := by ext; exact Subsingleton.elim _ _
  subst e
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id, Category.id_comp]
  exact hm

theorem compMapComp_right_heq {B : Type u₁} [Bicategory B]
    {C : Type u₂} [Category.{v₂} C]
    (H : B ⥤ᵖ LocallyDiscrete C) (J : LocallyDiscrete C ⥤ᵖ Adj Cat.{v₃,u₃})
    {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z)
    (Γ : (J.obj (H.obj X)).obj ⥤ Type w) (M : (J.obj (H.obj Z)).obj)
    (m : Γ.obj ((J.map (H.map f) ≫ J.map (H.map g)).r.toFunctor.obj M))
    (hm : HEq (Γ.map ((J.mapComp (H.map f) (H.map g)).hom.τr.toNatTrans.app M) m) m) :
    HEq (Γ.map (((H.comp J).mapComp f g).hom.τr.toNatTrans.app M) m) m := by
  exact rightMapIsoComp_heq J (H.mapComp f g) (J.mapComp (H.map f) (H.map g)).hom Γ M m hm


end TruthMines.Core.CategoryTheory.RestrictedAdjunction
end


section
universe u₁ u₂ u₃ v₂ v₃ w
open CategoryTheory Bicategory

namespace TruthMines.Core.CategoryTheory.RestrictedAdjunction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type u₁} [Bicategory B] {C : Type u₂} [Category.{v₂} C]
variable (H : B ⥤ᵖ LocallyDiscrete C) (J : LocallyDiscrete C ⥤ᵖ Adj Cat.{v₃,u₃})
variable (P : ∀ x : B, ObjectProperty (J.obj (H.obj x)).obj)
variable (hL : ∀ {a b : B} (f : a ⟶ b) (M : (J.obj (H.obj a)).obj),
  P a M → P b ((J.map (H.map f)).l.toFunctor.obj M))
variable (hR : ∀ {a b : B} (f : a ⟶ b) (N : (J.obj (H.obj b)).obj),
  P b N → P a ((J.map (H.map f)).r.toFunctor.obj N))

theorem restrictedReindex_mapComp_right_heq {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (Γ : (J.obj (H.obj a)).obj ⥤ Type w) (M : (P c).FullSubcategory)
    (m : Γ.obj ((J.map (H.map f) ≫ J.map (H.map g)).r.toFunctor.obj M.obj))
    (hm : HEq (Γ.map ((J.mapComp (H.map f) (H.map g)).hom.τr.toNatTrans.app M.obj) m) m) :
    HEq (((P a).ι ⋙ Γ).map
      (((restrictedAdjPseudo (H.comp J) P @hL @hR).mapComp f g).hom.τr.toNatTrans.app M) m) m :=
  restrictedAdjPseudo_mapComp_right_heq (H.comp J) P @hL @hR f g Γ M m
    (compMapComp_right_heq H J f g Γ M.obj m hm)

end TruthMines.Core.CategoryTheory.RestrictedAdjunction
end

end

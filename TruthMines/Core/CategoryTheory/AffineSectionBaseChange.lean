module

public import TruthMines.Core.Algebra.ModuleDescent
public import TruthMines.Core.CategoryTheory.DescentMates
public import TruthMines.Core.CategoryTheory.RestrictedAdjunction

/-!
# Beck--Chevalley from genuine affine section comparisons
-/

@[expose] public section

noncomputable section

section
universe u u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

open CategoryTheory CategoryTheory.Limits ModuleCat Category
open TruthMines.Core.Algebra.ModuleDescent
open TruthMines.Core.CategoryTheory.MateSquare
open scoped TensorProduct ChangeOfRings

namespace TruthMines.Core.CategoryTheory.SectionBaseChange

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R A B P : CommRingCat.{u}} (a : R ⟶ A) (b : R ⟶ B) (p : A ⟶ P) (q : B ⟶ P)
variable (w : a ≫ p = b ≫ q)
variable {CR : Type u₁} {CA : Type u₂} {CB : Type u₃} {CP : Type u₄}
variable [Category.{v₁} CR] [Category.{v₂} CA] [Category.{v₃} CB] [Category.{v₄} CP]
variable {La : CR ⥤ CA} {Ra : CA ⥤ CR} {Lb : CR ⥤ CB} {Rb : CB ⥤ CR}
variable {Lp : CA ⥤ CP} {Rp : CP ⥤ CA} {Lq : CB ⥤ CP} {Rq : CP ⥤ CB}
variable (adjA : La ⊣ Ra) (adjB : Lb ⊣ Rb) (adjP : Lp ⊣ Rp) (adjQ : Lq ⊣ Rq)
variable (ΓR : CR ⥤ ModuleCat.{u} R) (ΓA : CA ⥤ ModuleCat.{u} A)
variable (ΓB : CB ⥤ ModuleCat.{u} B) (ΓP : CP ⥤ ModuleCat.{u} P)

variable (γa : Ra ⋙ ΓR ≅ ΓA ⋙ restrictScalars a.hom)
variable (γb : Rb ⋙ ΓR ≅ ΓB ⋙ restrictScalars b.hom)
variable (γp : Rp ⋙ ΓA ≅ ΓP ⋙ restrictScalars p.hom)
variable (γq : Rq ⋙ ΓB ≅ ΓP ⋙ restrictScalars q.hom)

variable (extA : ∀ M : CR, (extendScalars a.hom).obj (ΓR.obj M) ≅ ΓA.obj (La.obj M))
variable (extQ : ∀ M : CB, (extendScalars q.hom).obj (ΓB.obj M) ≅ ΓP.obj (Lq.obj M))
variable (α : La ⋙ Lp ⟶ Lb ⋙ Lq)

abbrev β := mateEquiv adjB adjP α

/-- The actual mate in section coordinates, using the canonical maps on
extension of scalars at both ends. -/
def sectionBaseChange (N : CB) :
    (extendScalars a.hom).obj ((restrictScalars b.hom).obj (ΓB.obj N)) ⟶
      (restrictScalars p.hom).obj ((extendScalars q.hom).obj (ΓB.obj N)) :=
  (extendScalars a.hom).map (γb.inv.app N) ≫
    (extA (Rb.obj N)).hom ≫ ΓA.map ((β adjB adjP α).app N) ≫
      γp.hom.app (Lq.obj N) ≫ (restrictScalars p.hom).map (extQ N).inv

private theorem iso_inv_HEq {R : Type u} [Ring R] {M N : ModuleCat.{u} R} (e : M ≅ N)
    (h : ∀ m : M, HEq (e.hom m) m) (n : N) : HEq (e.inv n) n := by
  have h' : e.hom (e.inv n) = n := by
    change (e.inv ≫ e.hom) n = n
    rw [e.inv_hom_id]
    rfl
  exact (h (e.inv n)).symm.trans (heq_of_eq h')

variable (ha : ∀ (N : CA) (m : ΓR.obj (Ra.obj N)), HEq (γa.hom.app N m) m)
variable (hb : ∀ (N : CB) (m : ΓR.obj (Rb.obj N)), HEq (γb.hom.app N m) m)
variable (hp : ∀ (N : CP) (m : ΓA.obj (Rp.obj N)), HEq (γp.hom.app N m) m)
variable (hq : ∀ (N : CP) (m : ΓB.obj (Rq.obj N)), HEq (γq.hom.app N m) m)
variable (hExtA : ∀ (M : CR) (m : ΓR.obj M),
  HEq ((extA M).hom ((1 : A) ⊗ₜ[R,a.hom] m))
    (ΓR.map (adjA.unit.app M) m))
variable (hExtQ : ∀ (M : CB) (m : ΓB.obj M),
  HEq ((extQ M).hom ((1 : P) ⊗ₜ[B,q.hom] m))
    (ΓB.map (adjQ.unit.app M) m))
variable (hRightSquare : ∀ (M : CP) (m : ΓR.obj (Rb.obj (Rq.obj M))),
  HEq (ΓR.map ((conjugateEquiv (adjB.comp adjQ) (adjA.comp adjP) α).app M) m) m)

include ha hb hp hExtA hExtQ hRightSquare in
theorem sectionBaseChange_one (N : CB) (m : ΓB.obj N) :
    sectionBaseChange a b p q adjB adjP ΓR ΓA ΓB ΓP γb γp extA extQ α N
      ((1 : A) ⊗ₜ[R,a.hom] (m : (restrictScalars b.hom).obj (ΓB.obj N))) =
      ((1 : P) ⊗ₜ[B,q.hom] m) := by
  let m₀ := γb.inv.app N m
  let x := (extA (Rb.obj N)).hom ((1 : A) ⊗ₜ[R,a.hom] m₀)
  let y := ΓA.map ((β adjB adjP α).app N) x
  let z := ΓR.map (adjA.unit.app (Rb.obj N)) m₀
  have hx : HEq x z := hExtA (Rb.obj N) m₀
  have hx' : x = γa.hom.app (La.obj (Rb.obj N)) z :=
    eq_of_heq (hx.trans (ha _ z).symm)
  have hn := γa.hom.naturality ((β adjB adjP α).app N)
  change ΓR.map (Ra.map ((β adjB adjP α).app N)) ≫
      γa.hom.app (Rp.obj (Lq.obj N)) =
    γa.hom.app (La.obj (Rb.obj N)) ≫
      (restrictScalars a.hom).map (ΓA.map ((β adjB adjP α).app N)) at hn
  have hy : HEq y (ΓR.map (Ra.map ((β adjB adjP α).app N)) z) := by
    have he := congrArg (fun k ↦ k z) hn
    change HEq (ΓA.map ((β adjB adjP α).app N) x) _
    rw [hx']
    change γa.hom.app (Rp.obj (Lq.obj N))
      (ΓR.map (Ra.map ((β adjB adjP α).app N)) z) =
        ΓA.map ((β adjB adjP α).app N) (γa.hom.app (La.obj (Rb.obj N)) z) at he
    exact (heq_of_eq he.symm).trans (ha _ _)
  have hu := congrArg (fun k ↦ ΓR.map k m₀) (unit_baseChangeMate adjA adjB adjP adjQ α N)
  change ΓR.map (adjA.unit.app (Rb.obj N) ≫ Ra.map ((β adjB adjP α).app N)) m₀ =
    ΓR.map (Rb.map (adjQ.unit.app N) ≫
      (conjugateEquiv (adjB.comp adjQ) (adjA.comp adjP) α).app (Lq.obj N)) m₀ at hu
  rw [ΓR.map_comp, ΓR.map_comp] at hu
  change ΓR.map (Ra.map ((β adjB adjP α).app N)) z =
    ΓR.map ((conjugateEquiv (adjB.comp adjQ) (adjA.comp adjP) α).app (Lq.obj N))
      (ΓR.map (Rb.map (adjQ.unit.app N)) m₀) at hu
  have hu' : HEq (ΓR.map (Ra.map ((β adjB adjP α).app N)) z)
      (ΓR.map (Rb.map (adjQ.unit.app N)) m₀) :=
    (heq_of_eq hu).trans (hRightSquare _ _)
  have hγ := γb.hom.naturality (adjQ.unit.app N)
  change ΓR.map (Rb.map (adjQ.unit.app N)) ≫ γb.hom.app (Rq.obj (Lq.obj N)) =
    γb.hom.app N ≫ (restrictScalars b.hom).map (ΓB.map (adjQ.unit.app N)) at hγ
  have he := congrArg (fun k ↦ k m₀) hγ
  change γb.hom.app (Rq.obj (Lq.obj N)) (ΓR.map (Rb.map (adjQ.unit.app N)) m₀) =
    ΓB.map (adjQ.unit.app N) (γb.hom.app N m₀) at he
  have hm₀ : γb.hom.app N m₀ = m := by
    change (γb.inv.app N ≫ γb.hom.app N) m = m
    rw [γb.inv_hom_id_app]
    rfl
  rw [hm₀] at he
  have hv : HEq (ΓR.map (Rb.map (adjQ.unit.app N)) m₀)
      (ΓB.map (adjQ.unit.app N) m) :=
    (hb _ _).symm.trans (heq_of_eq he)
  have hz : γp.hom.app (Lq.obj N) y = (extQ N).hom ((1 : P) ⊗ₜ[B,q.hom] m) :=
    eq_of_heq ((hp _ _).trans (hy.trans (hu'.trans (hv.trans (hExtQ N m).symm))))
  unfold sectionBaseChange
  simp only [ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul]
  change (restrictScalars p.hom).map (extQ N).inv (γp.hom.app (Lq.obj N) y) = _
  rw [ModuleCat.restrictScalars.map_apply, hz]
  change ((extQ N).hom ≫ (extQ N).inv) _ = _
  rw [(extQ N).hom_inv_id]
  rfl

include ha hb hp hExtA hExtQ hRightSquare in
theorem sectionBaseChange_eq (N : CB) :
    sectionBaseChange a b p q adjB adjP ΓR ΓA ΓB ΓP γb γp extA extQ α N =
      moduleBaseChangeMap a b p q w (ΓB.obj N) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    have h₁ := sectionBaseChange_one a b p q adjA adjB adjP adjQ ΓR ΓA ΓB ΓP
      γa γb γp extA extQ α ha hb hp hExtA hExtQ hRightSquare N m
    have h₂ := moduleBaseChangeMap_tmul a b p q w (ΓB.obj N) (1 : A) m
    rw [map_one] at h₂
    change sectionBaseChange a b p q adjB adjP ΓR ΓA ΓB ΓP γb γp extA extQ α N
      (s ⊗ₜ[R,a.hom] m) = moduleBaseChangeMap a b p q w (ΓB.obj N) (s ⊗ₜ[R,a.hom] m)
    let s' : A := s
    have hsmul : s' • (((1 : A) ⊗ₜ[R,a.hom] m) :
        (extendScalars a.hom).obj ((restrictScalars b.hom).obj (ΓB.obj N))) =
          (s ⊗ₜ[R,a.hom] m) := by
      change (s' * 1 : A) ⊗ₜ[R,a.hom] m = s ⊗ₜ[R,a.hom] m
      rw [mul_one]
    erw [← hsmul, map_smul, map_smul, h₁, h₂]

include ha hb hp hExtA hExtQ hRightSquare in
theorem mate_isIso_of_section_baseChange (hpush : IsPushout a b p q)
    [ΓA.ReflectsIsomorphisms] (N : CB) :
    IsIso ((β adjB adjP α).app N) := by
  haveI : IsIso (moduleBaseChangeMap a b p q hpush.w (ΓB.obj N)) :=
    moduleBaseChangeMap_isIso a b p q hpush (ΓB.obj N)
  haveI : IsIso (sectionBaseChange a b p q adjB adjP ΓR ΓA ΓB ΓP γb γp extA extQ α N) :=
    (sectionBaseChange_eq a b p q hpush.w adjA adjB adjP adjQ ΓR ΓA ΓB ΓP γa γb γp
      extA extQ α ha hb hp hExtA hExtQ hRightSquare N).symm ▸ inferInstance
  let l := (extendScalars a.hom).map (γb.inv.app N) ≫ (extA (Rb.obj N)).hom
  let r := γp.hom.app (Lq.obj N) ≫ (restrictScalars p.hom).map (extQ N).inv
  let k := ΓA.map ((β adjB adjP α).app N)
  haveI : IsIso l := by dsimp [l]; infer_instance
  haveI : IsIso r := by dsimp [r]; infer_instance
  haveI : IsIso (l ≫ (k ≫ r)) := by
    change IsIso ((_ ≫ _) ≫ _ ≫ _ ≫ _)
    rw [Category.assoc]
    exact inferInstanceAs (IsIso (sectionBaseChange a b p q adjB adjP ΓR ΓA ΓB ΓP γb γp extA extQ α N))
  haveI : IsIso (k ≫ r) := IsIso.of_isIso_comp_left l (k ≫ r)
  haveI : IsIso k := IsIso.of_isIso_comp_right k r
  exact isIso_of_reflects_iso _ ΓA

end TruthMines.Core.CategoryTheory.SectionBaseChange
end


section
universe u v w
open CategoryTheory CategoryTheory.Limits Opposite Bicategory ModuleCat Category
open scoped TensorProduct ChangeOfRings
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.AdjRightSquare
open TruthMines.Core.CategoryTheory.SectionBaseChange
namespace TruthMines.Core.CategoryTheory.SectionBaseChange
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev RingIndex := LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ

variable (F : RingIndex.{u} ⥤ᵖ Adj Cat.{v,w})
abbrev LG {R S : RingIndex.{u}} (f : R ⟶ S) := (F.map f).l.toFunctor
abbrev RG {R S : RingIndex.{u}} (f : R ⟶ S) := (F.map f).r.toFunctor
abbrev AG {R S : RingIndex.{u}} (f : R ⟶ S) := CategoryTheory.Adjunction.ofCat (F.map f).adj

variable (Γ : ∀ R : RingIndex.{u}, (F.obj R).obj ⥤ ModuleCat.{u} R.as.unop.unop)
variable (γ : ∀ {R S : RingIndex.{u}} (f : R ⟶ S),
  RG F f ⋙ Γ R ≅ Γ S ⋙ restrictScalars f.as.unop.unop.hom)
variable (extΓ : ∀ {R S : RingIndex.{u}} (f : R ⟶ S) (M : (F.obj R).obj),
  (extendScalars f.as.unop.unop.hom).obj ((Γ R).obj M) ≅ (Γ S).obj ((LG F f).obj M))
variable (hγ : ∀ {R S : RingIndex.{u}} (f : R ⟶ S) (M : (F.obj S).obj)
  (m : (Γ R).obj ((RG F f).obj M)), HEq ((γ f).hom.app M m) m)
variable (hExt : ∀ {R S : RingIndex.{u}} (f : R ⟶ S) (M : (F.obj R).obj)
  (m : (Γ R).obj M),
  HEq ((extΓ f M).hom ((1 : S.as.unop.unop) ⊗ₜ[R.as.unop.unop,f.as.unop.unop.hom] m))
    ((Γ R).map ((AG F f).unit.app M) m))
variable (hComp : ∀ {R S T : RingIndex.{u}} (f : R ⟶ S) (g : S ⟶ T)
  (M : (F.obj T).obj)
  (m : (Γ R).obj ((RG F f).obj ((RG F g).obj M))),
  HEq ((Γ R).map ((F.mapComp f g).hom.τr.toNatTrans.app M) m) m)
variable (hReflect : ∀ R : RingIndex.{u}, (Γ R).ReflectsIsomorphisms)

include hγ hExt hComp hReflect in
theorem baseChange_of_section_comparisons : HasInvertibleBaseChange F := by
  intro R A B P a b p q h N
  let a' := a.op.toLoc
  let b' := b.op.toLoc
  let p' := p.op.toLoc
  let q' := q.op.toLoc
  let α := (pullbackSquareIso a b p q h.w (F := F)).hom
  have hRight : ∀ (M : (F.obj (.mk (op P))).obj)
      (m : (Γ (.mk (op R))).obj ((RG F b').obj ((RG F q').obj M))),
      HEq ((Γ (.mk (op R))).map ((conjugateEquiv ((AG F b').comp (AG F q'))
        ((AG F a').comp (AG F p')) α).app M) m) m := by
    intro M m
    dsimp [α, a', b', p', q', AG]
    rw [conjugate_square F]
    exact adjRightSquare_heq F a b p q h.w (Γ (.mk (op R)) ⋙ forget _) M
      (hComp _ _ M) (hComp _ _ M) m
  letI := hReflect (.mk (op A))
  have hIso := mate_isIso_of_section_baseChange a.unop b.unop p.unop q.unop
    (AG F a') (AG F b') (AG F p') (AG F q')
    (Γ _) (Γ _) (Γ _) (Γ _) (γ a') (γ b') (γ p')
    (extΓ a') (extΓ q') α (hγ a') (hγ b') (hγ p')
    (hExt a') (hExt q') hRight h.unop.flip N
  have hβ := congrArg (fun η ↦ η.app N)
    (baseChangeTransformation_eq_mate a b p q h.w (F := F))
  change baseChangeMate a b p q h.w N = _ at hβ
  rw [hβ]
  exact hIso

end TruthMines.Core.CategoryTheory.SectionBaseChange
end


section
universe u v w z z'
open CategoryTheory Bicategory Opposite ModuleCat Category
open scoped TensorProduct ChangeOfRings
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.CategoryTheory.SectionBaseChange
open TruthMines.Core.CategoryTheory.RestrictedAdjunction
namespace TruthMines.Core.CategoryTheory.RestrictedAdjunction
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type z} [Category.{z'} C]
variable (H : RingIndex.{u} ⥤ᵖ LocallyDiscrete C) (J : LocallyDiscrete C ⥤ᵖ Adj Cat.{v,w})
variable (P : ∀ R : RingIndex.{u}, ObjectProperty (J.obj (H.obj R)).obj)
variable (hL : ∀ {R S : RingIndex.{u}} (f : R ⟶ S) (M : (J.obj (H.obj R)).obj),
  P R M → P S ((J.map (H.map f)).l.toFunctor.obj M))
variable (hR : ∀ {R S : RingIndex.{u}} (f : R ⟶ S) (M : (J.obj (H.obj S)).obj),
  P S M → P R ((J.map (H.map f)).r.toFunctor.obj M))
abbrev RL {R S : RingIndex.{u}} (f : R ⟶ S) :=
  restrictedFunctor (P R) (P S) (J.map (H.map f)).l.toFunctor (hL f)
abbrev RR {R S : RingIndex.{u}} (f : R ⟶ S) :=
  restrictedFunctor (P S) (P R) (J.map (H.map f)).r.toFunctor (hR f)
abbrev RA {R S : RingIndex.{u}} (f : R ⟶ S) :=
  restrictedAdjunction (P R) (P S) (CategoryTheory.Adjunction.ofCat (J.map (H.map f)).adj) (hL f) (hR f)

variable (Γ : ∀ R : RingIndex.{u}, (P R).FullSubcategory ⥤ ModuleCat.{u} R.as.unop.unop)
variable (γ : ∀ {R S : RingIndex.{u}} (f : R ⟶ S),
  RR H J P @hR f ⋙ Γ R ≅ Γ S ⋙ restrictScalars f.as.unop.unop.hom)
variable (extΓ : ∀ {R S : RingIndex.{u}} (f : R ⟶ S) (M : (P R).FullSubcategory),
  (extendScalars f.as.unop.unop.hom).obj ((Γ R).obj M) ≅ (Γ S).obj ((RL H J P @hL f).obj M))
variable (hγ : ∀ {R S : RingIndex.{u}} (f : R ⟶ S) (M : (P S).FullSubcategory)
  (m : (Γ R).obj ((RR H J P @hR f).obj M)), HEq ((γ f).hom.app M m) m)
variable (hExt : ∀ {R S : RingIndex.{u}} (f : R ⟶ S) (M : (P R).FullSubcategory)
  (m : (Γ R).obj M),
  HEq ((extΓ f M).hom ((1 : S.as.unop.unop) ⊗ₜ[R.as.unop.unop,f.as.unop.unop.hom] m))
    ((Γ R).map ((RA H J P @hL @hR f).unit.app M) m))
variable (Γ0 : ∀ R : RingIndex.{u}, (J.obj (H.obj R)).obj ⥤ Type u)
variable (hΓ0 : ∀ R : RingIndex.{u}, Γ R ⋙ forget _ = (P R).ι ⋙ Γ0 R)
variable (hComp : ∀ {R S T : RingIndex.{u}} (f : R ⟶ S) (g : S ⟶ T)
  (M : (J.obj (H.obj T)).obj)
  (m : (Γ0 R).obj ((J.map (H.map f) ≫ J.map (H.map g)).r.toFunctor.obj M)),
  HEq ((Γ0 R).map ((J.mapComp (H.map f) (H.map g)).hom.τr.toNatTrans.app M) m) m)
variable (hReflect : ∀ R : RingIndex.{u}, (Γ R).ReflectsIsomorphisms)

theorem map_heq_of_functor_eq {D : Type w} [Category.{v} D] {E F : D ⥤ Type u}
    (h : E = F) {X Y : D} (f : X ⟶ Y)
    (hm : ∀ m : F.obj X, HEq (F.map f m) m) (m : E.obj X) :
    HEq (E.map f m) m := by subst F; exact hm m

include hγ hExt hΓ0 hComp hReflect in
theorem restrictedReindex_baseChange_of_sections :
    HasInvertibleBaseChange (restrictedAdjPseudo (H.comp J) P @hL @hR) := by
  refine baseChange_of_section_comparisons (restrictedAdjPseudo (H.comp J) P @hL @hR)
    Γ @γ @extΓ @hγ @hExt ?_ hReflect
  intro R S T f g M m
  exact map_heq_of_functor_eq (hΓ0 R)
    (((restrictedAdjPseudo (H.comp J) P @hL @hR).mapComp f g).hom.τr.toNatTrans.app M)
    (fun n ↦ restrictedReindex_mapComp_right_heq H J P @hL @hR f g (Γ0 R) M n
      (hComp f g M.obj n)) m

end TruthMines.Core.CategoryTheory.RestrictedAdjunction
end

end

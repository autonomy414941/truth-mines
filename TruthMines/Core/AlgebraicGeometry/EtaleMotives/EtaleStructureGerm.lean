module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Algebra.Polynomial.Lifts
/-!
# Henselian geometric stalks of the small étale structure sheaf

The actual point colimit of global section rings is local: a
section with nonzero value at the geometric point becomes a unit
on its basic open. A finite polynomial admits a lift on a common
pointed étale neighborhood. Adjoining a simple root and inverting
its derivative is an actual standard étale base change, proving
the Henselian property of this germ ring.

This gives the root-lifting part of the strict henselization
construction in Stacks, Algebra, Lemma 10.155.2 (04GP).
-/
@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open GrothendieckTopology
noncomputable section
universe u
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
abbrev Φ := Scheme.pointSmallEtale s
/-- The actual geometric stalk of the small étale structure sheaf, written as its point colimit. -/
abbrev germRing : CommRingCat.{u} := (Φ s).presheafFiber.obj (structurePresheaf X)

theorem germRing_eq_structureStalk : germRing s = (Φ s).sheafFiber.obj (structureSheaf X) := rfl
abbrev evalNeighborhood {V : X.Etale} (v : (Φ s).fiber.obj V) :
    (structurePresheaf X).obj (op V) ⟶ CommRingCat.of Ω :=
  v.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom

def evaluation : germRing s ⟶ CommRingCat.of Ω :=
  (Φ s).presheafFiberDesc (fun _ v => evalNeighborhood s v) (by
    intro V W g v
    change g.left.appTop ≫ (v.left.appTop ≫ (Scheme.ΓSpecIso _).hom) =
      (v.left ≫ g.left).appTop ≫ (Scheme.ΓSpecIso _).hom
    rw [Scheme.Hom.comp_appTop,Category.assoc])

@[reassoc] theorem evaluation_germ {V : X.Etale} (v : (Φ s).fiber.obj V) :
    (Φ s).toPresheafFiber V v (structurePresheaf X) ≫ evaluation s = evalNeighborhood s v :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

theorem evalNeighborhood_nonzero_unit {V : X.Etale} (v : (Φ s).fiber.obj V)
    (r : Γ(V.left,⊤)) (hr : evalNeighborhood s v r ≠ 0) :
    IsUnit ((Φ s).toPresheafFiber V v (structurePresheaf X) r) := by
  let U := V.left.basicOpen r
  let W : X.Etale := Scheme.Etale.mk (U.ι ≫ V.hom)
  let g : W ⟶ V := MorphismProperty.Over.homMk U.ι rfl
  have hv : IsUnit (v.left.appTop r) := by
    have hu : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of Ω)).hom (v.left.appTop r)) :=
      isUnit_iff_ne_zero.mpr hr
    have h' := hu.map (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom
    change IsUnit (((Scheme.ΓSpecIso (CommRingCat.of Ω)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv) (v.left.appTop r)) at h'
    rw [Iso.hom_inv_id] at h'
    exact h'
  have hrange : Set.range v.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p,rfl⟩
    change p ∈ v.left ⁻¹ᵁ U
    have hpre : v.left ⁻¹ᵁ U = (Spec (.of Ω)).basicOpen (v.left.appTop r) := Scheme.preimage_basicOpen v.left r
    rw [hpre]
    have htop : (Spec (.of Ω)).basicOpen (v.left.appTop r) = ⊤ := Scheme.basicOpen_of_isUnit _ hv
    rw [htop]
    trivial
  let l := IsOpenImmersion.lift U.ι v.left hrange
  have hl : l ≫ U.ι = v.left := IsOpenImmersion.lift_fac _ _ _
  let w : (Φ s).fiber.obj W := Over.homMk l (by
    change l ≫ U.ι ≫ V.hom = s
    rw [← Category.assoc,hl]
    exact Over.w v)
  have hgw : (Φ s).fiber.map g w = v := by
    apply Over.OverMorphism.ext
    exact hl
  have hu : IsUnit ((structurePresheaf X).map g.op r) := by
    change IsUnit (U.ι.appTop r)
    have h := (V.left.toRingedSpace.isUnit_res_basicOpen r).map U.topIso.inv.hom
    change IsUnit ((V.left.presheaf.map (homOfLE (x := U) le_top).op ≫ U.topIso.inv) r) at h
    have hcomp : V.left.presheaf.map (homOfLE (x := U) le_top).op ≫ U.topIso.inv = U.ι.appTop := by
      rw [Scheme.Opens.ι_appTop]
      change _ ≫ V.left.presheaf.map (eqToHom U.ι_image_top).op = _
      rw [← Functor.map_comp,← op_comp]
      congr 1
    rwa [hcomp] at h
  have h' := hu.map ((Φ s).toPresheafFiber W w (structurePresheaf X)).hom
  change IsUnit (((structurePresheaf X).map g.op ≫ (Φ s).toPresheafFiber W w (structurePresheaf X)) r) at h'
  rw [Point.toPresheafFiber_w,hgw] at h'
  exact h'

theorem evaluation_nonzero_unit (r : germRing s) (hr : evaluation s r ≠ 0) : IsUnit r := by
  obtain ⟨V,v,r',rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective r
  apply evalNeighborhood_nonzero_unit s v r'
  change ((Φ s).toPresheafFiber V v (structurePresheaf X) ≫ evaluation s) r' ≠ 0 at hr
  rw [evaluation_germ] at hr
  exact hr

instance germRingLocal : IsLocalRing (germRing s) := by
  letI : Nontrivial (germRing s) := (evaluation s).hom.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases h : evaluation s a = 0
  · right
    apply evaluation_nonzero_unit s
    simp [map_sub,h]
  · exact Or.inl (evaluation_nonzero_unit s a h)

theorem evaluation_ker_eq_maximalIdeal :
    RingHom.ker (evaluation s).hom = IsLocalRing.maximalIdeal (germRing s) := by
  ext a
  rw [RingHom.mem_ker,IsLocalRing.mem_maximalIdeal]
  constructor
  · intro h hu
    exact (hu.map (evaluation s).hom).ne_zero h
  · intro h
    by_contra hh
    exact h (evaluation_nonzero_unit s a hh)

open Polynomial
/-- A simple residual root of a polynomial on a pointed neighborhood becomes an actual root in the étale germ ring. -/
theorem liftSimpleRoot {V : X.Etale} (v : (Φ s).fiber.obj V) (f : Γ(V.left,⊤)[X])
    (hf : f.Monic) (a : Ω)
    (ha : f.eval₂ (evalNeighborhood s v).hom a = 0)
    (hd : f.derivative.eval₂ (evalNeighborhood s v).hom a ≠ 0) :
    ∃ z : germRing s, f.eval₂ ((Φ s).toPresheafFiber V v (structurePresheaf X)).hom z = 0 ∧
      evaluation s z = a := by
  let A := Γ(V.left,⊤)
  let P : StandardEtalePair A := ⟨f,hf,f.derivative,⟨1,0,1,by simp; rfl⟩⟩
  letI : Algebra A Ω := (evalNeighborhood s v).hom.toAlgebra
  have hPa : P.HasMap a := by
    constructor
    · exact ha
    · exact isUnit_iff_ne_zero.mpr hd
  let p := Spec.map (CommRingCat.ofHom (algebraMap A P.Ring))
  letI : Etale p := (HasRingHomProperty.Spec_iff (P := @Etale)).2
    (RingHom.etale_algebraMap.mpr inferInstance)
  let b := Spec.map (CommRingCat.ofHom (P.lift a hPa).toRingHom)
  have hb : v.left ≫ V.left.toSpecΓ = b ≫ p := by
    have hnat := Scheme.toSpecΓ_naturality (show Spec (.of Ω) ⟶ V.left from v.left)
    rw [hnat,← SpecMap_ΓSpecIso_hom]
    dsimp [b,p]
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    exact (P.lift a hPa).commutes x |>.symm
  let W : X.Etale := Scheme.Etale.mk (pullback.fst V.left.toSpecΓ p ≫ V.hom)
  let g : W ⟶ V := MorphismProperty.Over.homMk (pullback.fst _ _) rfl
  let w : (Φ s).fiber.obj W := Over.homMk (pullback.lift v.left b hb) (by
    change pullback.lift v.left b hb ≫ pullback.fst V.left.toSpecΓ p ≫ V.hom = s
    rw [pullback.lift_fst_assoc]
    exact Over.w v)
  have hw : (Φ s).fiber.map g w = v := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  let k : CommRingCat.of P.Ring ⟶ germRing s := (Scheme.ΓSpecIso (CommRingCat.of P.Ring)).inv ≫
    (pullback.snd V.left.toSpecΓ p).appTop ≫ (Φ s).toPresheafFiber W w (structurePresheaf X)
  have hk : CommRingCat.ofHom (algebraMap A P.Ring) ≫ k =
      (Φ s).toPresheafFiber V v (structurePresheaf X) := by
    have hpb := congrArg (fun q : W.left ⟶ Spec (.of A) => q.appTop) (pullback.condition (f := V.left.toSpecΓ) (g := p))
    change V.left.toSpecΓ.appTop ≫ (pullback.fst V.left.toSpecΓ p).appTop =
        p.appTop ≫ (pullback.snd V.left.toSpecΓ p).appTop at hpb
    have hγ : V.left.toSpecΓ.appTop = (Scheme.ΓSpecIso (CommRingCat.of A)).hom :=
      Scheme.toSpecΓ_appTop V.left
    rw [hγ] at hpb
    change CommRingCat.ofHom (algebraMap A P.Ring) ≫ (Scheme.ΓSpecIso (CommRingCat.of P.Ring)).inv ≫
        (pullback.snd V.left.toSpecΓ p).appTop ≫ (Φ s).toPresheafFiber W w (structurePresheaf X) = _
    rw [← Category.assoc (CommRingCat.ofHom (algebraMap A P.Ring)),Scheme.ΓSpecIso_inv_naturality]
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop) ≫
        (pullback.snd V.left.toSpecΓ p).appTop ≫ (Φ s).toPresheafFiber W w (structurePresheaf X) = _
    rw [Category.assoc,← reassoc_of% hpb,Iso.inv_hom_id_assoc]
    change (structurePresheaf X).map g.op ≫ (Φ s).toPresheafFiber W w (structurePresheaf X) = _
    rw [Point.toPresheafFiber_w,hw]
  have hke : k ≫ evaluation s = CommRingCat.ofHom (P.lift a hPa).toRingHom := by
    dsimp [k]
    rw [Category.assoc,Category.assoc,evaluation_germ]
    unfold evalNeighborhood
    rw [← Category.assoc (pullback.snd V.left.toSpecΓ p).appTop,← Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso (CommRingCat.of P.Ring)).inv ≫
      (pullback.lift v.left b hb ≫ pullback.snd V.left.toSpecΓ p).appTop ≫ _ = _
    rw [pullback.lift_snd,Scheme.ΓSpecIso_naturality,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
    rfl
  refine ⟨k P.X,?_,?_⟩
  · have hroot := P.hasMap_X.1
    change f.eval₂ (algebraMap A P.Ring) P.X = 0 at hroot
    have hmap := congrArg k hroot
    rw [map_zero,Polynomial.hom_eval₂] at hmap
    have hcomp : k.hom.comp (algebraMap A P.Ring) =
        ((Φ s).toPresheafFiber V v (structurePresheaf X)).hom :=
      congrArg CommRingCat.Hom.hom hk
    rwa [hcomp] at hmap
  · change (k ≫ evaluation s) P.X = a
    rw [hke]
    exact P.lift_X a hPa

theorem finiteGermLift (t : Finset (germRing s)) :
    ∃ (V : X.Etale) (v : (Φ s).fiber.obj V), ∀ a ∈ t,
      ∃ b : (structurePresheaf X).obj (op V), (Φ s).toPresheafFiber V v (structurePresheaf X) b = a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    let V := terminalEtale X
    let v : (Φ s).fiber.obj V := Over.homMk s (by simp [V])
    exact ⟨V,v,by simp⟩
  | @insert a t hn ih =>
    obtain ⟨V,v,hV⟩ := ih
    obtain ⟨U,u,b,hb⟩ := (Φ s).toPresheafFiber_jointly_surjective a
    obtain ⟨W,g,h,-⟩ := IsCofilteredOrEmpty.cone_objs
      ((Φ s).fiber.elementsMk V v) ((Φ s).fiber.elementsMk U u)
    refine ⟨W.obj,W.val,?_⟩
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | ht
    · refine ⟨(structurePresheaf X).map h.hom.op b,?_⟩
      change ((structurePresheaf X).map h.hom.op ≫
        (Φ s).toPresheafFiber W.obj W.val (structurePresheaf X)) b = r
      rw [Point.toPresheafFiber_w,h.map_val,hb]
    · obtain ⟨c,hc⟩ := hV r ht
      refine ⟨(structurePresheaf X).map g.hom.op c,?_⟩
      change ((structurePresheaf X).map g.hom.op ≫
        (Φ s).toPresheafFiber W.obj W.val (structurePresheaf X)) c = r
      rw [Point.toPresheafFiber_w,g.map_val,hc]

theorem liftMonicPolynomial (p : (germRing s)[X]) (hp : p.Monic) :
    ∃ (V : X.Etale) (v : (Φ s).fiber.obj V) (q : Γ(V.left,⊤)[X]),
      q.Monic ∧ q.map ((Φ s).toPresheafFiber V v (structurePresheaf X)).hom = p := by
  obtain ⟨V,v,h⟩ := finiteGermLift s p.coeffs
  let j := ((Φ s).toPresheafFiber V v (structurePresheaf X)).hom
  have hL : p ∈ Polynomial.lifts j := (lifts_iff_coeffs_subset_range p).2 (fun r hr => h r hr)
  obtain ⟨q,hq,-,hm⟩ := lifts_and_natDegree_eq_and_monic hL hp
  exact ⟨V,v,q,hm,hq⟩

instance germRingHenselian : HenselianLocalRing (germRing s) where
  is_henselian p hp a₀ ha₀ hd₀ := by
    obtain ⟨V,v,q,hq,hmap⟩ := liftMonicPolynomial s p hp
    let j := ((Φ s).toPresheafFiber V v (structurePresheaf X)).hom
    let e := (evaluation s).hom
    have hcomp : e.comp j = (evalNeighborhood s v).hom :=
      congrArg CommRingCat.Hom.hom (evaluation_germ s v)
    have ha : p.eval₂ e (e a₀) = 0 := by
      rw [Polynomial.eval₂_hom]
      rw [← evaluation_ker_eq_maximalIdeal] at ha₀
      exact ha₀
    have hd : p.derivative.eval₂ e (e a₀) ≠ 0 := by
      rw [Polynomial.eval₂_hom]
      exact (hd₀.map e).ne_zero
    rw [← hmap,Polynomial.eval₂_map,hcomp] at ha
    rw [← hmap,Polynomial.derivative_map,Polynomial.eval₂_map,hcomp] at hd
    obtain ⟨z,hz,he⟩ := liftSimpleRoot s v q hq (e a₀) ha hd
    refine ⟨z,?_,?_⟩
    · change p.eval z = 0
      rw [← hmap]
      simpa only [Polynomial.eval₂_eq_eval_map] using hz
    · rw [← evaluation_ker_eq_maximalIdeal,RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm

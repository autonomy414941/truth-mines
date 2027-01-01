module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHilbert90
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCocycleRestriction

/-! # Picard group and first étale cohomology
Stacks Project, Theorem 59.24.1 (étale identification), also known as
geometric Hilbert 90. The group on the left is the existing group of
genuine rank-one scheme module sheaves, with the actual sheaf tensor
product. The coefficient on the right is the existing multiplicative
group sheaf on the genuine small étale site. The canonical map of
frame cocycles is well-defined and additive. Its kernel vanishes by
restriction of the coboundary, and surjectivity uses the full
Zariski-local triviality theorem for genuine étale multiplicative torsors. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

theorem extendedClass_equivariant {T S : AdditiveSheafTorsor
    (Opens.grothendieckTopology X) (Zgm X)} (e : T.EquivariantIso S) :
    extendedClass T.cocycle T.locallyInhabited = extendedClass S.cocycle S.locallyInhabited := by
  have h : S.cocycle.refine e.iso.hom.hom = T.cocycle := by
    apply Cocycle.ext
    funext U p q
    change S.delta U (e.iso.hom.hom.app U p) (e.iso.hom.hom.app U q) = T.delta U p q
    symm
    apply S.delta_unique
    rw [← e.equivariant,T.delta_spec]
  rw [← h]
  exact extendedClass_refine S.cocycle e.iso.hom.hom S.locallyInhabited T.locallyInhabited

/-- The canonical étale class of a genuine Zariski line bundle. -/
def lineBundleEtaleClass (M : SiteLineBundle X.sheaf) : (gmSheaf X).H 1 :=
  extendedClass (frameTorsor X.sheaf M.1 M.2).cocycle M.2

theorem lineBundleEtaleClass_iso (M N : SiteLineBundle X.sheaf) (e : M.1 ≅ N.1) :
    lineBundleEtaleClass M = lineBundleEtaleClass N := by
  obtain ⟨i⟩ := (AdditiveSheafTorsor.equivariantIso_iff_class
    (frameTorsor X.sheaf M.1 M.2) (frameTorsor X.sheaf N.1 N.2)).2
      (lineBundleClass_iso X.sheaf e M.2 N.2).symm
  exact extendedClass_equivariant i

theorem lineBundleEtaleClass_tensor (M N : SiteLineBundle X.sheaf) :
    lineBundleEtaleClass ⟨_, productFrame_locallyInhabited X.sheaf M.1 N.1 M.2 N.2⟩ =
      lineBundleEtaleClass M + lineBundleEtaleClass N := by
  let S := X.sheaf
  let T := frameTorsor S M.1 M.2
  let T' := frameTorsor S N.1 N.2
  let Q := frameTorsor S _ (productFrame_locallyInhabited S M.1 N.1 M.2 N.2)
  let P := AdditiveSheafTorsor.choicePair T T'
  let hP := AdditiveSheafTorsor.choicePair_locallyInhabited T T'
  let f := pairProductFrameMap S M.1 N.1 M.2 N.2
  let p1 := AdditiveSheafTorsor.choiceFst T T'
  let p2 := AdditiveSheafTorsor.choiceSnd T T'
  have he : Q.cocycle.refine f = (T.cocycle.refine p1).add (T'.cocycle.refine p2) := by
    apply Cocycle.ext
    funext U p q
    change Q.delta U (productModuleFrame S M.1 N.1 U p.1 p.2)
      (productModuleFrame S M.1 N.1 U q.1 q.2) = T.delta U p.1 q.1 + T'.delta U p.2 q.2
    exact productFrame_delta S M.1 N.1 M.2 N.2 U p.1 q.1 p.2 q.2
  have h := extendedClass_refine Q.cocycle f Q.locallyInhabited hP
  rw [he, extendedClass_add, extendedClass_refine T.cocycle p1 T.locallyInhabited hP,
    extendedClass_refine T'.cocycle p2 T'.locallyInhabited hP] at h
  exact h.symm

variable (X)

def picardEtaleFun : SitePicardClasses X.sheaf → (gmSheaf X).H 1 :=
  Quotient.lift lineBundleEtaleClass (fun M N ⟨e⟩ => lineBundleEtaleClass_iso M N e)

theorem picardEtaleFun_mk (M : SiteLineBundle X.sheaf) :
    picardEtaleFun X (sitePicardGroupMk X.sheaf M) = lineBundleEtaleClass M := rfl

theorem picardEtaleFun_add (a b : sitePicardGroup X.sheaf) :
    picardEtaleFun X (a+b) = picardEtaleFun X a + picardEtaleFun X b := by
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf a
  obtain ⟨N,rfl⟩ := sitePicardMk_surjective X.sheaf b
  exact (congrArg (picardEtaleFun X) (sitePicard_add_mk X.sheaf M N)).trans
    (lineBundleEtaleClass_tensor M N)

/-- The standard line-bundle-to-étale-cohomology homomorphism. -/
def picardEtaleHom : (sitePicardGroup X.sheaf : Type _) →+ (gmSheaf X).H 1 where
  toFun := picardEtaleFun X
  map_zero' := by
    let y := picardEtaleFun X (0 : sitePicardGroup X.sheaf)
    change y = 0
    have h := picardEtaleFun_add X 0 0
    rw [zero_add] at h
    have hh : y + y = 0 + y := h.symm.trans (zero_add y).symm
    exact add_right_cancel hh
  map_add' := picardEtaleFun_add X

theorem picardEtaleHom_injective : Function.Injective (picardEtaleHom X) := by
  apply (injective_iff_map_eq_zero (picardEtaleHom X)).2
  intro a ha
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf a
  apply (sitePicardAddEquivH1 X.sheaf).injective
  rw [map_zero]
  change extendedClass (frameTorsor X.sheaf M.1 M.2).cocycle M.2 = 0 at ha
  exact extendedClass_reflects_zero (frameTorsor X.sheaf M.1 M.2).cocycle M.2 ha

theorem picardEtaleHom_surjective : Function.Surjective (picardEtaleHom X) := by
  intro c
  obtain ⟨T,hT⟩ := AdditiveSheafTorsor.classH_surjective (gmSheaf X) c
  let h := torsorZariskiLocallyInhabited T
  let S := restrictedTorsor T h
  let M : SiteLineBundle X.sheaf :=
    ⟨associatedModule X.sheaf S, associatedFrame_locallyInhabited X.sheaf S⟩
  refine ⟨sitePicardGroupMk X.sheaf M,?_⟩
  change lineBundleEtaleClass M = c
  exact (extendedClass_equivariant (associatedFrameIso X.sheaf S)).symm.trans
    ((restrictedTorsor_extendedClass T h).trans hT)

/-- Geometric Hilbert 90 (Stacks Project, Theorem 59.24.1): for every
scheme, the canonical Picard group homomorphism to native degree-one
cohomology of the small étale multiplicative-group sheaf is an isomorphism. -/
def picardAddEquivEtaleH1 : (sitePicardGroup X.sheaf : Type _) ≃+ (gmSheaf X).H 1 :=
  AddEquiv.ofBijective (picardEtaleHom X) ⟨picardEtaleHom_injective X,picardEtaleHom_surjective X⟩

@[simp] theorem picardAddEquivEtaleH1_mk (M : SiteLineBundle X.sheaf) :
    picardAddEquivEtaleH1 X (sitePicardGroupMk X.sheaf M) = lineBundleEtaleClass M := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

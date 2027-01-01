module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtalePicardDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleFrameCocycleRestriction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtalePicardH1

/-! # Geometric Hilbert 90 on the small pro-étale site

The genuine Picard group of an arbitrary scheme, with the native tensor
product of its actual rank-one module sheaves, is the first cohomology
of the actual multiplicative-group sheaf on the small pro-étale site.
The arbitrary pro-étale torsor descends along a finite affine faithfully
flat refinement to Zariski-local frames. The canonical map used here is
exactly the existing pro-étale frame class (with the same orientation).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u})

/-- The existing actual pro-étale frame class on line bundle isomorphism classes. -/
def picardProEtaleFun : SitePicardClasses X.sheaf → (gmProEtaleSheaf X).H 1 :=
  Quotient.lift
    (fun M => lineBundleProEtaleClass M.1 ((locallyInhabited_frame_iff_scheme M.1).1 M.2))
    (fun M N ⟨e⟩ => lineBundleProEtaleClass_iso e
      ((locallyInhabited_frame_iff_scheme M.1).1 M.2)
      ((locallyInhabited_frame_iff_scheme N.1).1 N.2))

theorem picardProEtaleFun_add (a b : sitePicardGroup X.sheaf) :
    picardProEtaleFun X (a+b) = picardProEtaleFun X a + picardProEtaleFun X b := by
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf a
  obtain ⟨N,rfl⟩ := sitePicardMk_surjective X.sheaf b
  change picardProEtaleFun X (sitePicardGroupMk X.sheaf M + sitePicardGroupMk X.sheaf N) = _
  rw [sitePicard_add_mk]
  exact lineBundleProEtaleClass_tensor_add M.1 N.1
    ((locallyInhabited_frame_iff_scheme M.1).1 M.2)
    ((locallyInhabited_frame_iff_scheme N.1).1 N.2)

/-- The canonical line-bundle-to-pro-étale-cohomology homomorphism. -/
def picardProEtaleHom : (sitePicardGroup X.sheaf : Type _) →+ (gmProEtaleSheaf X).H 1 where
  toFun := picardProEtaleFun X
  map_add' := picardProEtaleFun_add X
  map_zero' := by
    have h := picardProEtaleFun_add X 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem picardProEtaleHom_injective : Function.Injective (picardProEtaleHom X) := by
  apply (injective_iff_map_eq_zero (picardProEtaleHom X)).2
  intro a ha
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective X.sheaf a
  apply (sitePicardAddEquivH1 X.sheaf).injective
  rw [map_zero]
  exact proClass_reflects_zero M.1 ((locallyInhabited_frame_iff_scheme M.1).1 M.2) ha

theorem picardProEtaleHom_surjective : Function.Surjective (picardProEtaleHom X) := by
  intro c
  obtain ⟨T,hT⟩ := AdditiveSheafTorsor.classH_surjective (gmProEtaleSheaf X) c
  let h := proTorsorZariskiLocallyInhabited T
  let S := smallRestrictedTorsor T h
  let M : SiteLineBundle X.sheaf :=
    ⟨associatedModule X.sheaf S, associatedFrame_locallyInhabited X.sheaf S⟩
  let hM := (locallyInhabited_frame_iff_scheme M.1).1 M.2
  refine ⟨sitePicardGroupMk X.sheaf M,?_⟩
  change lineBundleProEtaleClass M.1 hM = c
  exact (proClass_of_torsor M.1 hM T h (associatedFrameIso X.sheaf S)).trans hT

/-- The geometric Hilbert 90 identification on the genuine small pro-étale
site, using actual Picard classes and native sheaf cohomology. -/
def picardAddEquivProEtaleH1 : (sitePicardGroup X.sheaf : Type _) ≃+ (gmProEtaleSheaf X).H 1 :=
  AddEquiv.ofBijective (picardProEtaleHom X)
    ⟨picardProEtaleHom_injective X,picardProEtaleHom_surjective X⟩

@[simp] theorem picardAddEquivProEtaleH1_mk (M : SiteLineBundle X.sheaf) :
    picardAddEquivProEtaleH1 X (sitePicardGroupMk X.sheaf M) =
      lineBundleProEtaleClass M.1 ((locallyInhabited_frame_iff_scheme M.1).1 M.2) := rfl

/-- Comparison of the two degree-one multiplicative cohomology groups
through their common, genuine Picard group. -/
def etaleProEtalePicardComparison : (gmSheaf X).H 1 ≃+ (gmProEtaleSheaf X).H 1 :=
  (picardAddEquivEtaleH1 X).symm.trans (picardAddEquivProEtaleH1 X)

@[simp] theorem etaleProEtalePicardComparison_lineBundle (M : SiteLineBundle X.sheaf) :
    etaleProEtalePicardComparison X (lineBundleEtaleClass M) =
      lineBundleProEtaleClass M.1 ((locallyInhabited_frame_iff_scheme M.1).1 M.2) :=
  congrArg (picardAddEquivProEtaleH1 X)
    ((picardAddEquivEtaleH1 X).symm_apply_apply (sitePicardGroupMk X.sheaf M))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

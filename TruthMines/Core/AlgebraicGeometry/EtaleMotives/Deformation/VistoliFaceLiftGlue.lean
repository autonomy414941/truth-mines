/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliComparisonLifts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliStripLifts

/-! # Gluing lifts from the two genuine normal deformations -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame Vistoli ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "iA" => globalConeInclusion A
local notation "iB" => globalConeInclusion B
local notation "qB" => (iB) ≫ (pB)
local notation "sB" => (qB) ≫ s
local notation "K" => A.comap (qB)
local notation "pK" => globalToOriginal (K)
local notation "sK" => (pK) ≫ (sB)
local notation "jK" => productInclusion (K) (sB)
local notation "f" => vistoliFaceComparison A B
local notation "e" => vistoliPuncturedFaceIso s A B
local notation "jA" => productInclusion A s
local notation "p" => (jA) ≫ (pA)
local notation "S" => pullback (p) (pB)
local notation "P" => pullback (p) (qB)
local notation "F" => pullback (pA) (qB)
local notation "jS" => fromLeft (pA) (pB) (jA)
local notation "jF" => fromLeft (pA) (qB) (jA)
local notation "π" => pullback.fst (sB) (torusBase k)
local notation "r" => pullback.snd (p) (qB)
local notation "m" => fromRight (pA) (pB) (iB)
local notation "d" => fromRight (p) (pB) (iB)
local notation "b" => (pullback.snd (pA) (pB)).appTop (timeSection B)
local notation "w" => pullback.fst (pA) (pB) ≫ (pA) ≫ s
local notation "Δ" => CycleDimensionFunction.ofField (w)
local notation "δ" => (Δ).onClosed (m)
local notation "ε" => ((Δ).onOpen (jS)).onClosed (d)
local notation "η" => (CycleDimensionFunction.ofField (sK)).onOpen (jK)
local instance vistoliFaceLiftGlueInst46 : _root_.AlgebraicGeometry.IsNoetherian F := noetherian_of_immersion (m)
local instance vistoliFaceLiftGlueInst47 : _root_.AlgebraicGeometry.IsNoetherian S := noetherian_of_immersion (jS)
local instance vistoliFaceLiftGlueInst48 : _root_.AlgebraicGeometry.IsNoetherian P := noetherian_of_immersion (d)
attribute [local instance] vistoliStrip_flat

theorem openClosedSquareDim {W₀ F₀ S₀ P₀ : Scheme.{u}} (dd : CycleDimensionFunction W₀)
    (ii : F₀ ⟶ W₀) [IsClosedImmersion ii] (jj : S₀ ⟶ W₀) [IsOpenImmersion jj]
    (ii' : P₀ ⟶ S₀) [IsClosedImmersion ii'] (jj' : P₀ ⟶ F₀) [IsOpenImmersion jj']
    (hw : jj' ≫ ii = ii' ≫ jj) (x : P₀) :
    (dd.onClosed ii).dim (jj' x) = ((dd.onOpen jj).onClosed ii').dim x :=
  congrArg (fun mm : P₀ ⟶ W₀ ↦ dd.dim (mm x)) hw

def vistoliRestrictFace (n : ℤ) : ChowGroup δ n →+ ChowGroup ε n :=
  openChowRestrictCompatible (jF) δ ε n (openClosedSquareDim Δ (m) (jS) (d) (jF)
    (vistoliStrip_face_over s A B))

theorem vistoliRestrictFace_cut (n : ℤ) (z : ChowGroup Δ (n+1)) :
    vistoliRestrictFace s A B n (vistoliAmbientToFace s A B Δ n z) =
      vistoliCutOnStrip s A B n (openChowRestrict (jS) Δ (n+1) z) :=
  presentedPrincipalCap_open (w) (b) (m) (scalarPresentationFromKernel _ _ (vistoliFaceKer A B))
    (scalarPresentationFromKernel_over ..) (jS) (jF) (d) (vistoliStrip_face_over s A B)
    (scalarPresentationFromKernel _ _ (vistoliStrip_faceKer s A B)) (scalarPresentationFromKernel_over ..) Δ n z

theorem vistoliTorusIso_dim : (ε).onClosed (e).hom = η := by
  rw [vistoliStripFaceDim,ofField_onClosed,productOpenGrading]
  apply ofField_congr
  rw [vistoliPuncturedFaceIso_snd_assoc]
  rfl

/-- The actual isomorphism of punctured faces, on integral Chow groups. -/
def vistoliTorusConeTransport (n : ℤ) : ChowGroup η n →+ ChowGroup ε n :=
  closedChowPushCompatible (e).hom η ε n (fun y ↦ congrArg (fun dd : CycleDimensionFunction _ ↦ dd.dim y)
    (vistoliTorusIso_dim s A B))

theorem iso_extend_pull {Y T X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Y]
    [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian X]
    (E : T ≅ Y) (rightMap : Y ⟶ X) [LocallyOfFiniteType rightMap] [QuasiCompact rightMap]
    (v : T ⟶ X) [LocallyOfFiniteType v] [QuasiCompact v] (H : E.hom ≫ rightMap = v) (a : AlgebraicCycle X ℤ) :
    cycleExtend ⟨E.hom,E.hom.injective⟩ (fiberPullCycle v a) = fiberPullCycle rightMap a := by
  let I : T ↪ Y := ⟨E.hom,E.hom.injective⟩
  ext y
  obtain ⟨x,rfl⟩ := E.hom.surjective y
  change cycleExtend I _ (I x) = _
  rw [cycleExtend_apply_image]
  have hh : fiberPullCycle E.hom (fiberPullCycle rightMap a) = fiberPullCycle v a := by
    subst v
    exact (fiberPullCycle_comp E.hom rightMap a).symm
  exact (congrArg (fun c : AlgebraicCycle T ℤ ↦ c x) hh.symm).trans (fiberPullCycle_apply_open E.hom (fiberPullCycle rightMap a) x)

theorem vistoliTorusTransport_pull (n : ℤ) (x : ChowGroup (.ofField (sB)) n) :
    vistoliTorusConeTransport s A B (n+1) (pullToPunctured (sB) (K) n x) =
      vistoliStripConePull s A B n x := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    obtain ⟨_,hx⟩ := pullToPunctured_mk_fiberCycle (sB) (K) n a
    obtain ⟨_,hy⟩ := ChangeAmbient.flatPresentation_mk (r) ((iB) ≫ (pB) ≫ s) rfl
      (vistoliStripFaceDim s A B) (vistoliStrip_pure s A (qB)) n (n+1) rfl a
    unfold vistoliStripConePull
    rw [hx]
    refine Eq.trans ?_ hy.symm
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences ε (n+1)))
    apply Subtype.ext
    exact iso_extend_pull (e) (r) (π) (vistoliPuncturedFaceIso_snd s A B) a.val

theorem vistoliRestrictFace_closedLift (n : ℤ) (y : ChowGroup (.ofField (sK)) n) :
    vistoliRestrictFace s A B n (vistoliPushIteratedLift s A B n y) =
      vistoliTorusConeTransport s A B n (openChowRestrict (jK) (.ofField (sK)) n y) := by
  induction y using QuotientAddGroup.induction_on with
  | _ a =>
    let h := (vistoliIteratedDim s A B).symm
    let a' : degreeCycles ((δ).onClosed (f)) n := ⟨a.val,h ▸ a.property⟩
    have ha : specializationChowRegrade h n (QuotientAddGroup.mk a) = QuotientAddGroup.mk a' :=
      specializationChowRegrade_mk h n a.val a.property _
    unfold vistoliPushIteratedLift
    simp only [AddMonoidHom.comp_apply,ha]
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences ε n))
    apply Subtype.ext
    exact cycleRestrict_extend_injective_square (vistoliFaceComparison_torus_cartesian s A B).flip
      (f).isClosedEmbedding.injective (jF).isOpenEmbedding.injective (jK).isOpenEmbedding.injective (e).hom.injective a.val

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

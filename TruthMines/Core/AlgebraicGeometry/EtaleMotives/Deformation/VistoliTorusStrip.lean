/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliFaceCuts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FlatSpecialization

/-! # A single punctured strip in the two-parameter family
Over the first torus this is an honest flat base change of the deformation
for the second centre. The two vertical boundary immersions are the actual
base changes, regardless of the behaviour of either associated graded ring. -/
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
local notation "iB" => globalConeInclusion B
local notation "qB" => (iB) ≫ (pB)
local notation "jA" => productInclusion A s
local notation "jB" => productInclusion B s
local notation "p" => (jA) ≫ (pA)
local notation "fA" => pullback.fst (pA) (pB)
local notation "fB" => pullback.snd (pA) (pB)
local notation "w" => (fA) ≫ (pA) ≫ s
local notation "b" => (fB).appTop (timeSection B)
local notation "S" => pullback (p) (pB)
local notation "P" => pullback (p) (qB)
local notation "F" => pullback (pA) (qB)
local notation "jS" => fromLeft (pA) (pB) (jA)
local notation "g" => fromLeft (pA) (qB) (jA)
local notation "m" => fromRight (pA) (pB) (iB)
local notation "d" => fromRight (p) (pB) (iB)
local notation "t" => (jS).appTop (b)
local notation "zS" => pullback.snd (p) (pB)
local notation "zP" => pullback.snd (p) (qB)
local notation "Δ" => CycleDimensionFunction.ofField (w)
local notation "δ" => (Δ).onOpen (jS)
local notation "ε" => (δ).onClosed (d)
local instance vistoliTorusStripInst44 : _root_.AlgebraicGeometry.IsNoetherian F := noetherian_of_immersion (m)
local instance vistoliTorusStripInst45 : _root_.AlgebraicGeometry.IsNoetherian S := noetherian_of_immersion (jS)
local instance vistoliTorusStripInst46 : _root_.AlgebraicGeometry.IsNoetherian P := noetherian_of_immersion (d)

theorem vistoliStrip_flat {T : Scheme.{u}} (h : T ⟶ Z) : Flat (pullback.snd (p) h) := by
  have : Flat (p) := by rw [productInclusion_toOriginal]; infer_instance
  infer_instance
attribute [local instance] vistoliStrip_flat

theorem vistoliStrip_pure {T : Scheme.{u}} (h : T ⟶ Z) : FibersOfPureDimension (pullback.snd (p) h) 1 := by
  apply ChowPush.pureDimension_of_cartesian (IsPullback.of_hasPullback (p) h)
  have tr {e f : pullback s (torusBase k) ⟶ Z} [LocallyOfFiniteType e] [LocallyOfFiniteType f]
      (h : e = f) (he : FibersOfPureDimension e 1) : FibersOfPureDimension f 1 := by subst f; exact he
  exact tr (productInclusion_toOriginal s A).symm (productProjection_pureOne k s)

theorem vistoliStrip_over : (jS) ≫ (w) = (zS) ≫ (pB) ≫ s := by
  rw [fromLeft_fst_assoc,←Category.assoc (jA),pullback.condition_assoc]

theorem vistoliStrip_face_over : (g) ≫ (m) = (d) ≫ (jS) := by
  apply pullback.hom_ext <;> simp [Category.assoc]

theorem vistoliStrip_time : (t) = (zS).appTop (timeSection B) := by
  change ((jS) ≫ (fB)).appTop (timeSection B) = _
  rw [fromLeft_snd]

theorem vistoliStrip_faceKer : (d).ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {(t)}) := by
  rw [vistoliStrip_time]
  exact scalarKernel_cartesian (timeSection B) (iB) (globalConeInclusion_kernel B) (zS) (d) (zP)
    (rightSquare (p) (pB) (iB))

theorem vistoliStripDim : δ = CycleDimensionFunction.ofField ((zS) ≫ (pB) ≫ s) :=
  (ofField_onOpen (jS) (w)).trans (ofField_congr (vistoliStrip_over s A B))

theorem vistoliStripFaceDim : ε = CycleDimensionFunction.ofField ((zP) ≫ (iB) ≫ (pB) ≫ s) := by
  rw [vistoliStripDim,ofField_onClosed]
  exact ofField_congr (by rw [fromRight_snd_assoc])

/-- Flat pullbacks to the one-time open strip and its special fibre. -/
def vistoliStripPull (n : ℤ) : ChowGroup (.ofField ((pB) ≫ s)) n →+ ChowGroup δ (n+1) :=
  ChangeAmbient.flatPresentation (zS) ((pB) ≫ s) rfl (vistoliStripDim s A B) (vistoliStrip_pure s A (pB)) n (n+1) rfl

def vistoliStripConePull (n : ℤ) :
    ChowGroup (.ofField ((iB) ≫ (pB) ≫ s)) n →+ ChowGroup ε (n+1) :=
  ChangeAmbient.flatPresentation (zP) ((iB) ≫ (pB) ≫ s) rfl (vistoliStripFaceDim s A B)
    (vistoliStrip_pure s A (qB)) n (n+1) rfl

def vistoliCutOnStrip (n : ℤ) : ChowGroup δ (n+1) →+ ChowGroup ε n :=
  presentedPrincipalCap ((jS) ≫ (w)) (t) (d) (scalarPresentationFromKernel _ _ (vistoliStrip_faceKer s A B))
    (scalarPresentationFromKernel_over ..) δ n

theorem vistoliCutOnStrip_flat (n : ℤ) (x : ChowGroup (.ofField ((pB) ≫ s)) (n+1)) :
    vistoliCutOnStrip s A B (n+1) (vistoliStripPull s A B (n+1) x) =
      vistoliStripConePull s A B n (specializeAmbientClass s B n x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    obtain ⟨ha,ea⟩ := specializeAmbientClass_mk_cycle s B n a
    obtain ⟨_,hb⟩ := ChangeAmbient.flatPresentation_mk (zS) ((pB) ≫ s) rfl (vistoliStripDim s A B)
      (vistoliStrip_pure s A (pB)) (n+1) (n+1+1) rfl a
    obtain ⟨_,hc⟩ := ChangeAmbient.flatPresentation_mk (zP) ((iB) ≫ (pB) ≫ s) rfl (vistoliStripFaceDim s A B)
      (vistoliStrip_pure s A (qB)) n (n+1) rfl ⟨_,ha⟩
    unfold vistoliStripPull vistoliStripConePull vistoliCutOnStrip
    rw [ea,hb,hc,presentedPrincipalCap_mk]
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences ε (n+1)))
    apply Subtype.ext
    change cycleRestrict ⟨(d),(d).isClosedEmbedding.injective⟩ (scalarCut (t) (fiberPullCycle (zS) a.val)) =
      fiberPullCycle (zP) (cycleRestrict ⟨(iB),(iB).isClosedEmbedding.injective⟩ (scalarCut (timeSection B) a.val))
    rw [vistoliStrip_time,←scalarCut_flat (zS) ((pB) ≫ s) (vistoliStrip_pure s A (pB))]
    exact fiberPullCycle_restrict_injective_square (rightSquare (p) (pB) (iB))
      (d).isClosedEmbedding.injective (iB).isClosedEmbedding.injective _

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

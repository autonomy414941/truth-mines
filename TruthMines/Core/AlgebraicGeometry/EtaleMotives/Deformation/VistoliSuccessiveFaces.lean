/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliFaceCuts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalizedFacePair

/-! # Comparing the common specialization with cuts on the two actual faces -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame Vistoli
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
local notation "wA" => pullback.fst (pA) (pB)
local notation "wB" => pullback.snd (pA) (pB)
local notation "w" => (wA) ≫ (pA) ≫ s
local notation "a" => (wA).appTop (timeSection A)
local notation "b" => (wB).appTop (timeSection B)
local notation "m" => fromRight (pA) (pB) (iB)
local notation "l" => fromLeft (pA) (qB) (iA)
local notation "c" => vistoliCornerInclusion A B
local notation "jU" => fromBoth (pA) (pB) (productInclusion A s) (productInclusion B s)
local notation "Δ" => CycleDimensionFunction.ofField (w)
local notation "J" => (jointZeroIdeal (a) (b)).subschemeι
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback (pA) (qB)) := noetherian_of_immersion (m)
local instance : _root_.AlgebraicGeometry.IsNoetherian (jointZeroIdeal (a) (b)).subscheme := noetherian_of_immersion (J)
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback (productInclusion A s ≫ (pA)) (productInclusion B s ≫ (pB))) := noetherian_of_immersion (jU)

theorem vistoliFaceTowerDim : ((Δ).onClosed (m)).onClosed (l) = CycleDimensionFunction.ofField ((c) ≫ (w)) := by
  rw [ofField_onClosed,ofField_onClosed]
  apply ofField_congr
  rw [←Category.assoc,vistoliFaceTower_over]

def vistoliNormalizeCorner (n : ℤ) :
    ChowGroup (((Δ).onClosed (m)).onClosed (l)) n →+ ChowGroup (.ofField ((c) ≫ (w))) n :=
  specializationChowRegrade (vistoliFaceTowerDim s A B) n

/-- One grading change after the two actual supported cap maps. -/
def vistoliSuccessiveFaceCuts (n : ℤ) : ChowGroup Δ (n+1+1) →+ ChowGroup (.ofField ((c) ≫ (w))) n :=
  normalizedFacePair (w) (b) (m) (scalarPresentationFromKernel (b) (m) (vistoliFaceKer A B))
    (scalarPresentationFromKernel_over ..) (a) (l) (scalarPresentationFromKernel _ (l) (vistoliInnerFaceKer_restricted A B))
    (scalarPresentationFromKernel_over ..) Δ _ (vistoliFaceTowerDim s A B) n

set_option maxHeartbeats 900000 in
private theorem successive_mk (n : ℤ) (v : degreeCycles Δ (n+1+1)) :
    vistoliSuccessiveFaceCuts s A B n (QuotientAddGroup.mk v) =
      normalizedDoubleCut (c) Δ _ (vistoliCornerDimension s A B) (a) (b) n v :=
  normalizedFacePair_mk (w) (b) (m) (scalarPresentationFromKernel (b) (m) (vistoliFaceKer A B))
    (scalarPresentationFromKernel_over ..) (a) (l) (scalarPresentationFromKernel _ (l) (vistoliInnerFaceKer_restricted A B))
    (scalarPresentationFromKernel_over ..) Δ _ (vistoliFaceTowerDim s A B) (c) (vistoliCornerDimension s A B)
    (vistoliFaceTower_over A B) n v

private theorem transport_joint_mk (n : ℤ) (v : degreeCycles Δ (n+1+1)) :
    vistoliCornerTransport s A B n (supportedDoubleCut (J) (a) (b) Δ n v) =
      normalizedDoubleCut (c) Δ _ (vistoliCornerDimension s A B) (a) (b) n v :=
  normalizedClosedTransport_cut (c) Δ _ (vistoliCornerDimension s A B) (J) (vistoliCornerIso A B).symm
    (by rw [←vistoliCornerIso_over A B]; exact Iso.inv_hom_id_assoc ..) (a) (b) n v

private theorem transport_ordered (n : ℤ) (z : ChowGroup Δ (n+1+1)) :
    vistoliCornerTransport s A B n (orderedPrincipalChowCap (w) (a) (b) (J) (orderedScalarZeroIso (a) (b))
      (orderedScalarZeroIso_over (a) (b)) Δ n z) = vistoliSuccessiveFaceCuts s A B n z := by
  induction z using QuotientAddGroup.induction_on with
  | _ v =>
    have h := congrArg (vistoliCornerTransport s A B n) (orderedPrincipalChowCap_mk (w) (a) (b) (J)
      (orderedScalarZeroIso (a) (b)) (orderedScalarZeroIso_over (a) (b)) Δ n v)
    exact h.trans ((transport_joint_mk s A B n v).trans (successive_mk s A B n v).symm)

theorem vistoliCommonSpecialization_byFaces (n : ℤ) (x : ChowGroup (.ofField s) n)
    (z : ChowGroup Δ (n+1+1))
    (hz : openChowRestrict (jU) Δ _ z = vistoliPullToTwoTori s A B n x) :
    vistoliCommonSpecialization s A B n x = vistoliSuccessiveFaceCuts s A B n z :=
  (vistoliCommonSpecialization_onLift s A B n x z hz).trans (transport_ordered s A B n z)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

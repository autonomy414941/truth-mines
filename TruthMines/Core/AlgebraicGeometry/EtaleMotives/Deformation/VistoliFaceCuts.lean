/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliIteratedCone
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ScalarKernelPresentation

/-! # The two actual supported Cartier maps across a Vistoli face
Includes the Cartesian comparison with the deformation of the induced centre
inside the other normal cone, including nonflat ambient changes. -/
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
local notation "K" => A.comap (qB)
local notation "W" => vistoliFamily A B
local notation "C" => vistoliCorner A B
local notation "F" => pullback (pA) (qB)
local notation "wA" => pullback.fst (pA) (pB)
local notation "wB" => pullback.snd (pA) (pB)
local notation "w" => (wA) ≫ (pA) ≫ s
local notation "a" => (wA).appTop (timeSection A)
local notation "b" => (wB).appTop (timeSection B)
local notation "π" => pullback.fst (pA) (qB)
local notation "m" => fromRight (pA) (pB) (iB)
local notation "l" => fromLeft (pA) (qB) (iA)
local notation "t" => (π).appTop (timeSection A)
local notation "f" => vistoliFaceComparison A B
local notation "v" => vistoliIteratedConeInclusion A B
local instance : _root_.AlgebraicGeometry.IsNoetherian (F) := noetherian_of_immersion (m)

theorem vistoliFaceKer : (m).ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {(b)}) :=
  scalarKernel_cartesian (timeSection B) (iB) (globalConeInclusion_kernel B) (wB) (m)
    (pullback.snd _ _) (rightSquare (pA) (pB) (iB))

theorem vistoliInnerFaceKer : (l).ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {(t)}) :=
  scalarKernel_cartesian (timeSection A) (iA) (globalConeInclusion_kernel A) (π) (l)
    (pullback.fst _ _) (leftSquare (pA) (qB) (iA))

theorem vistoliFace_oldTime : (m).appTop (a) = (t) := by
  change ((m) ≫ (wA)).appTop (timeSection A) = _
  rw [fromRight_fst]

theorem vistoliInnerFaceKer_restricted : (l).ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {(m).appTop (a)}) := by
  rw [vistoliFace_oldTime,vistoliInnerFaceKer]

theorem vistoliComparison_time : (f).appTop (t) = timeSection (K) := by
  change ((f) ≫ (π)).appTop (timeSection A) = _
  rw [vistoliFaceComparison_fst,morphism_timeSection]

theorem vistoliFaceTower_over : (l) ≫ (m) = vistoliCornerInclusion A B := by
  apply pullback.hom_ext <;> simp [Category.assoc]

theorem vistoliInnerComparison_over : (v) ≫ (l) = globalConeInclusion (K) ≫ (f) := by
  apply (cancel_mono (m)).mp
  rw [Category.assoc,vistoliFaceTower_over,Category.assoc,vistoliIteratedConeInclusion_over]

theorem vistoliInnerComparison_cartesian : IsPullback (v) (globalConeInclusion (K)) (l) (f) := by
  apply IsPullback.of_right _ (vistoliInnerComparison_over A B) (leftSquare (pA) (qB) (iA)).flip
  rw [vistoliIteratedConeInclusion_fst,vistoliFaceComparison_fst]
  exact coneMapCartesian (qB) A

/-- Inner cut on the actual face, not on the generally smaller iterated
deformation. -/
def vistoliFaceToCorner (δ : CycleDimensionFunction F) (n : ℤ) :
    ChowGroup δ (n+1) →+ ChowGroup (δ.onClosed (l)) n :=
  presentedPrincipalCap ((m) ≫ (w)) ((m).appTop (a)) (l) (scalarPresentationFromKernel _ (l) (vistoliInnerFaceKer_restricted A B))
    (scalarPresentationFromKernel_over ..) δ n

/-- First cut into the actual product of the first deformation and the
second normal cone. -/
def vistoliAmbientToFace (δ : CycleDimensionFunction W) (n : ℤ) :
    ChowGroup δ (n+1) →+ ChowGroup (δ.onClosed (m)) n :=
  presentedPrincipalCap (w) (b) (m) (scalarPresentationFromKernel (b) (m) (vistoliFaceKer A B))
    (scalarPresentationFromKernel_over ..) δ n

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
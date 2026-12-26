/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.VistoliProperPush
/-! # The two-cone identity expressed in ordinary, field-graded proper pushforwards -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChowPush ChangeAmbient Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "iA" => globalConeInclusion A
local notation "iB" => globalConeInclusion B
local notation "qB" => (iB) ≫ (pB)
local notation "qA" => (iA) ≫ (pA)
local notation "K" => A.comap (qB)
local notation "v" => vistoliIteratedConeInclusion A B
local notation "c" => vistoliCornerInclusion A B
local notation "w" => pullback.fst (pA) (pB) ≫ (pA) ≫ s
local notation "sT" => globalConeInclusion (K) ≫ globalToOriginal (K) ≫ (qB) ≫ s
local notation "sP" => (c) ≫ (w)
theorem vistoliIteration_over :
    (v) ≫ (sP) = (sT) := by
  rw [←Category.assoc,vistoliIteratedConeInclusion_over,Category.assoc,Category.assoc,
    vistoliFace_base,vistoliFaceComparison_snd_assoc]
theorem vistoliNormalize_push_eq_proper (n : ℤ) :
    (vistoliNormalizeCorner s A B n).comp (vistoliPushIteratedCone s A B n) =
      properChowPushOver (v) (sP) (sT) (vistoliIteration_over s A B) n :=
  field_closed_regraded (v) (sP) (sT) (vistoliIteration_over s A B) n _
    (vistoliFaceTowerDim s A B) (vistoliIteratedCornerDim s A B)
theorem vistoliCornerSwap_over :
   (pullbackSymmetry (qA) (qB)).hom ≫ vistoliCornerInclusion B A ≫
     pullback.fst (pB) (pA) ≫ (pB) ≫ s = (sP) := by
  rw [←vistoliSwap_corner_over_assoc,vistoliSwap_base]
theorem vistoliSwap_eq_proper (n : ℤ) :
    vistoliSwapCornerChow s A B n =
      properChowPushOver (pullbackSymmetry (qA) (qB)).hom
        (vistoliCornerInclusion B A ≫ pullback.fst (pB) (pA) ≫ (pB) ≫ s) (sP)
        (vistoliCornerSwap_over s A B) n :=
  closedCompatible_eq_properOver _ _ _ _ _ (vistoliSwap_corner_dim s A B)
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

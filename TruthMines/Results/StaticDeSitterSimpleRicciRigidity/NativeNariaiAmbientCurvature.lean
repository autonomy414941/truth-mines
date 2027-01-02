/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiAmbientMetricDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Actual cylindrical curvature in shell coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

theorem nariaiAmbientGamma_directional {x : Euc3} (hx : x≠0) (u v w : Euc3) :
    let q := nariaiInvNormSq x
    let d := -2*q^2*inner ℝ x w
    fderiv ℝ (fun y => nariaiAmbientGamma y u v) x w =
      d • (inner ℝ u v • x-inner ℝ x u • v-inner ℝ x v • u+(q*inner ℝ x u*inner ℝ x v) • x) +
        q • (inner ℝ u v • w-inner ℝ w u • v-inner ℝ w v • u+
          (d*inner ℝ x u*inner ℝ x v+q*inner ℝ w u*inner ℝ x v+q*inner ℝ x u*inner ℝ w v) • x+
          (q*inner ℝ x u*inner ℝ x v) • w) := by
  have hu : HasFDerivAt (fun y : Euc3 => inner ℝ y u) (innerSL ℝ u) x := by
    convert (innerSL ℝ u).hasFDerivAt using 1
    funext y
    exact (real_inner_comm y u).symm
  have hv : HasFDerivAt (fun y : Euc3 => inner ℝ y v) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt using 1
    funext y
    exact (real_inner_comm y v).symm
  have hq := nariaiInvNormSq_hasFDerivAt hx
  have hid : HasFDerivAt (fun z : Euc3 => z) (ContinuousLinearMap.id ℝ Euc3) x :=
    hasFDerivAt_id x
  have h := hq.smul (((((hasFDerivAt_const (𝕜:=ℝ) (inner ℝ u v) x).smul hid).sub
    (hu.smul (hasFDerivAt_const (𝕜:=ℝ) v x))).sub (hv.smul (hasFDerivAt_const (𝕜:=ℝ) u x))).add
    (((hq.mul hu).mul hv).smul hid))
  have h' : HasFDerivAt (fun y : Euc3 => nariaiInvNormSq y •
    (inner ℝ u v • y-inner ℝ y u • v-inner ℝ y v • u+
      (nariaiInvNormSq y*inner ℝ y u*inner ℝ y v) • y)) _ x := h
  rw [show (fun y => nariaiAmbientGamma y u v) =
    (fun y : Euc3 => nariaiInvNormSq y •
      (inner ℝ u v • y-inner ℝ y u • v-inner ℝ y v • u+
        (nariaiInvNormSq y*inner ℝ y u*inner ℝ y v) • y)) from
      funext fun y => nariaiAmbientGamma_apply y u v,h'.fderiv]
  apply ext_inner_right ℝ
  intro z
  simp only [smul_apply,smul_eq_mul,add_apply,sub_apply,Pi.mul_apply,Pi.smul_apply',
    Pi.add_apply,Pi.sub_apply,smulRight_apply,id_apply,zero_apply,smul_zero,zero_smul,add_zero,
    zero_add,innerSL_apply_apply,real_inner_comm u w,real_inner_comm v w,
    real_inner_smul_left,inner_sub_left,inner_add_left]
  ring

/-- Tangential projection in the real ambient Euclidean space. -/
def nariaiAngularProjection (x u : Euc3) : Euc3 :=
  u-(nariaiInvNormSq x*inner ℝ x u) • x

/-- Literal equality of connection curvature with the round unit sphere
curvature in the angular plane. Radial curvature vanishes. -/
theorem nariaiAmbientCurvature_eq {x : Euc3} (hx : x≠0) (a b c : Euc3) :
    fderiv ℝ (fun y=>nariaiAmbientGamma y c b) x a -
      fderiv ℝ (fun y=>nariaiAmbientGamma y c a) x b +
      nariaiAmbientGamma x (nariaiAmbientGamma x c b) a -
      nariaiAmbientGamma x (nariaiAmbientGamma x c a) b =
      nariaiInvNormSq x •
        (inner ℝ (nariaiAngularProjection x b) (nariaiAngularProjection x c) • nariaiAngularProjection x a -
         inner ℝ (nariaiAngularProjection x a) (nariaiAngularProjection x c) • nariaiAngularProjection x b) := by
  rw [nariaiAmbientGamma_directional hx,nariaiAmbientGamma_directional hx]
  simp only [nariaiAmbientGamma_apply,nariaiAngularProjection]
  apply ext_inner_right ℝ
  intro z
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,nariaiInvNormSq,
    real_inner_comm a x,real_inner_comm b x,real_inner_comm c x,
    real_inner_comm b a,real_inner_comm c a,real_inner_comm c b]
  field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)]
  ring

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity

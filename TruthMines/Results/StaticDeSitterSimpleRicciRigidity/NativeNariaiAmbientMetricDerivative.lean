/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiAmbientConnection
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Metric compatibility in actual ambient cylinder coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

def nariaiInvNormSq (x : Euc3) : ℝ := (‖x‖^2)⁻¹

theorem nariaiInvNormSq_hasFDerivAt {x : Euc3} (hx : x≠0) :
    HasFDerivAt nariaiInvNormSq ((-2*(nariaiInvNormSq x)^2) • innerSL ℝ x) x := by
  have hh := (hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).hasFDerivAt.comp x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hh' : HasFDerivAt nariaiInvNormSq
      ((toSpanSingleton ℝ (-((‖x‖^2)^2)⁻¹)).comp (2 • innerSL ℝ x)) x := hh
  have hEq : (toSpanSingleton ℝ (-((‖x‖^2)^2)⁻¹)).comp (2 • innerSL ℝ x) =
      (-2*(nariaiInvNormSq x)^2) • innerSL ℝ x := by
    ext v
    simp only [comp_apply,toSpanSingleton_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
      nariaiInvNormSq,inv_pow]
    ring
  exact hEq ▸ hh' 

theorem nariaiAmbientBilin_scalar (x u v : Euc3) :
    nariaiAmbientBilin x u v = nariaiInvNormSq x * inner ℝ u v +
      (nariaiInvNormSq x-(nariaiInvNormSq x)^2)*inner ℝ x u*inner ℝ x v := by
  simp only [nariaiAmbientBilin,nariaiInvNormSq,add_apply,smul_apply,smulRight_apply,
    realEuclideanBilin_apply,innerSL_apply_apply,smul_eq_mul]
  ring

theorem nariaiAmbientBilin_directional {x : Euc3} (hx : x≠0) (u v w : Euc3) :
    let q := nariaiInvNormSq x
    let d := -2*q^2*inner ℝ x w
    fderiv ℝ (fun y => nariaiAmbientBilin y u v) x w =
      d*inner ℝ u v + (d-2*q*d)*inner ℝ x u*inner ℝ x v +
        (q-q^2)*(inner ℝ w u*inner ℝ x v+inner ℝ x u*inner ℝ w v) := by
  have hu : HasFDerivAt (fun y : Euc3 => inner ℝ y u) (innerSL ℝ u) x := by
    convert (innerSL ℝ u).hasFDerivAt using 1
    funext y
    exact (real_inner_comm y u).symm
  have hv : HasFDerivAt (fun y : Euc3 => inner ℝ y v) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt using 1
    funext y
    exact (real_inner_comm y v).symm
  have hq := nariaiInvNormSq_hasFDerivAt hx
  have h := (hq.mul_const (inner ℝ u v)).add (((hq.sub (hq.pow 2)).mul hu).mul hv)
  have h' : HasFDerivAt (fun y : Euc3 => nariaiInvNormSq y * inner ℝ u v +
    (nariaiInvNormSq y-(nariaiInvNormSq y)^2)*inner ℝ y u*inner ℝ y v) _ x := h
  rw [show (fun y => nariaiAmbientBilin y u v) =
    (fun y => nariaiInvNormSq y * inner ℝ u v +
      (nariaiInvNormSq y-(nariaiInvNormSq y)^2)*inner ℝ y u*inner ℝ y v) from
        funext fun y => nariaiAmbientBilin_scalar y u v,h'.fderiv]
  simp only [smul_apply,smul_eq_mul,add_apply,sub_apply,Pi.mul_apply,Pi.sub_apply,innerSL_apply_apply,
    real_inner_comm u w,real_inner_comm v w]
  ring

/-- The exact ordinary derivative of the cylindrical metric equals the sum
of the two Christoffel terms. No compatibility is postulated. -/
theorem nariaiAmbientGamma_metric {x : Euc3} (hx : x≠0) (u v w : Euc3) :
    fderiv ℝ (fun y => nariaiAmbientBilin y u v) x w =
      nariaiAmbientBilin x (nariaiAmbientGamma x u w) v +
        nariaiAmbientBilin x (nariaiAmbientGamma x v w) u := by
  rw [nariaiAmbientBilin_directional hx,nariaiAmbientBilin_scalar,nariaiAmbientBilin_scalar,
    nariaiAmbientGamma_apply,nariaiAmbientGamma_apply]
  simp only [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,RCLike.conj_to_real,real_inner_comm v u,
    real_inner_comm u x,real_inner_comm v x,real_inner_comm w x,
    real_inner_comm u w,real_inner_comm v w,real_inner_self_eq_norm_sq,nariaiInvNormSq]
  field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)]
  ring

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity

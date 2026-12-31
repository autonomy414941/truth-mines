/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFamilyAreaRates
public import TruthMines.Results.KerrDeSitterUniqueness.RegularBoundaryRecovery
import Mathlib.Tactic

/-! # The actual scalar axis-defect rows

The regular constraint on an axis equals a nonzero multiple of
the axial derivative of the elementary-flatness defect. Its vanishing
first variation makes the first variation of that defect constant.
A single scalar evaluation per axis therefore recovers the full
linearized axis conditions used in the native gauge kernel.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

theorem constraint_im_axis_eq (F:RegularTrialFields)(μ J:ℝ){x y:ℝ}(hy:Real.sin y=0):
    (F.regularConstraint μ J (x,y)).im=
      -(μ⁻¹/2)*(F.H (x,y)*Real.cos y)*(orbD 0 F.a (x,y)-orbD 0 F.b (x,y)):=by
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  have r0:F.rho (x,y)=0:=by simp [rho,hy]
  have rx:orbD 0 F.rho (x,y)=0:=by
    unfold rho
    rw [orbD_mul si F.H_smooth,show orbD 0 (fun q:OrbitPlane=>Real.sin q.2) (x,y)=0 from sineCoord_first 1 0 (x,y)]
    simp [hy]
  have ry:orbD 1 F.rho (x,y)=Real.cos y*F.H (x,y):=by
    unfold rho
    rw [orbD_mul si F.H_smooth,show orbD 1 (fun q:OrbitPlane=>Real.sin q.2) (x,y)=Real.cos y from sineCoord_first 1 1 (x,y)]
    simp [hy]
  simp only [regularConstraint,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]
  rw [constraintIm4,r0,rx,ry]
  simp only [hy,zero_mul,sub_zero,zero_sub]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

variable (F:JointRegularFamily)

def rawTrial (hrefl:F.ReflectedFamily)(t:ℝ):RegularTrialFields where
  r:=fun p=>F.r (t,p)
  a:=fun p=>F.a (t,p)
  b:=fun p=>F.b (t,p)
  W:=fun p=>F.W (t,p)
  r_smooth:=F.r_smooth.comp (contDiff_const.prodMk contDiff_id)
  a_smooth:=F.a_smooth.comp (contDiff_const.prodMk contDiff_id)
  b_smooth:=F.b_smooth.comp (contDiff_const.prodMk contDiff_id)
  W_smooth:=F.W_smooth.comp (contDiff_const.prodMk contDiff_id)
  r_reflected:=hrefl.r t
  a_reflected:=hrefl.a t
  b_reflected:=hrefl.b t
  W_reflected:=hrefl.W t

def rawAxisDefect (x y t:ℝ):ℝ:=F.a (t,(x,y))-F.b (t,(x,y))

theorem rawAxisDefect_rate (x y t:ℝ):
    HasDerivAt (F.rawAxisDefect x y) (parameterRate F.a t (x,y)-parameterRate F.b t (x,y)) t:=
  (jointSlice_time_rate (F.a_smooth.differentiable (by simp) (t,(x,y)))).sub
    (jointSlice_time_rate (F.b_smooth.differentiable (by simp) (t,(x,y))))

theorem native_axis_tangent_eq (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    {x y:ℝ}(hx:x∈Ioo (0:ℝ) Real.pi)(hy:y=0∨y=Real.pi):
    orbD 0 (fun q=>F.a (t,q)) (x,y)=orbD 0 (fun q=>F.b (t,q)) (x,y):=by
  rw [funext h.a_eq,funext h.b_eq]
  let T:=nativeRegularFields S Q
  have H:=native_axis_translationS_eq S Q hx hy
  change d S.μ 0 (fun q=>T.a q+T.b q) (x,y)=2*d S.μ 0 T.a (x,y) at H
  rw [d_sumTwo S.μ 0 (T.a_smooth.differentiable (by simp) (x,y))
    (T.b_smooth.differentiable (by simp) (x,y)),d0,d0] at H
  change S.μ⁻¹*orbD 0 T.a (x,y)+S.μ⁻¹*orbD 0 T.b (x,y)=2*(S.μ⁻¹*orbD 0 T.a (x,y)) at H
  have E:S.μ⁻¹*(orbD 0 T.a (x,y)-orbD 0 T.b (x,y))=0:=by linear_combination -H
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (inv_ne_zero S.μ_pos.ne'))

theorem rawAxis_tangent_rate_zero (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    (hrefl:F.ReflectedFamily){x y:ℝ}(hx:x∈Ioo (0:ℝ) Real.pi)(hy:y=0∨y=Real.pi)
    (hC:HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) Q.J (x,y)).im) 0 t):
    orbD 0 (parameterRate F.a t) (x,y)=orbD 0 (parameterRate F.b t) (x,y):=by
  let c:=fun s=> -(F.scale s*S.μ⁻¹/2)*(Real.sin x*Real.exp (F.r (s,(x,y)))*Real.cos y)
  let W:=fun s=>orbD 0 (fun q=>F.a (s,q)) (x,y)-orbD 0 (fun q=>F.b (s,q)) (x,y)
  have cs:ContDiff ℝ ∞ c:=by
    unfold c
    exact (((F.scale_smooth.mul contDiff_const).div_const 2).neg).mul
      ((contDiff_const.mul (Real.contDiff_exp.comp (F.r_smooth.comp
        (contDiff_id.prodMk contDiff_const)))).mul contDiff_const)
  have H0:W t=0:=sub_eq_zero.mpr (F.native_axis_tangent_eq S Q h hx hy)
  have WD:HasDerivAt W
      (orbD 0 (parameterRate F.a t) (x,y)-orbD 0 (parameterRate F.b t) (x,y)) t:=by
    have A:=parameter_space_rate 1 0 isOpen_univ F.a_smooth.contDiffOn (mem_univ (t,(x,y)))
    have B:=parameter_space_rate 1 0 isOpen_univ F.b_smooth.contDiffOn (mem_univ (t,(x,y)))
    simp only [d0,inv_one,one_mul] at A B
    change HasDerivAt (fun s=>orbD 0 (fun q=>F.a (s,q)) (x,y)) (orbD 0 (parameterRate F.a t) (x,y)) t at A
    change HasDerivAt (fun s=>orbD 0 (fun q=>F.b (s,q)) (x,y)) (orbD 0 (parameterRate F.b t) (x,y)) t at B
    exact A.sub B
  have E:(fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) Q.J (x,y)).im)=fun s=>c s*W s:=by
    funext s
    have sy:Real.sin y=0:=by rcases hy with rfl|rfl <;> simp
    rw [RegularTrialFields.constraint_im_axis_eq _ _ _ sy]
    unfold c W
    change -((S.μ/F.scale s)⁻¹/2)*(Real.sin x*Real.exp (F.r (s,(x,y)))*Real.cos y)*
        (orbD 0 (fun q=>F.a (s,q)) (x,y)-orbD 0 (fun q=>F.b (s,q)) (x,y))=_
    have E:(S.μ/F.scale s)⁻¹=F.scale s*S.μ⁻¹:=by simp [div_eq_mul_inv,mul_comm]
    rw [E]
  rw [E] at hC
  have R:=hC.unique (((cs.differentiable (by simp) t).hasDerivAt).mul WD)
  rw [H0,mul_zero,zero_add] at R
  have cn:c t≠0:=by
    unfold c
    rw [h.scale_one,one_mul]
    have cos0:Real.cos y≠0:=by rcases hy with rfl|rfl <;> simp
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (inv_ne_zero S.μ_pos.ne') (by norm_num)))
      (mul_ne_zero (mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne' (Real.exp_ne_zero _)) cos0)
  exact sub_eq_zero.mp ((mul_eq_zero.mp R.symm).resolve_left cn)

theorem nativeAxis_rate_from_scalar_rows (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    (hrefl:F.ReflectedFamily){x₀:ℝ}(hx₀:x₀∈Icc (0:ℝ) Real.pi)
    (hC:∀x∈Ioo (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) Q.J (x,y)).im) 0 t)
    (hAxis:∀y,y=0∨y=Real.pi→HasDerivAt (F.rawAxisDefect x₀ y) 0 t):
    ∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y):=by
  intro x hx y hy
  let A:=parameterRate F.a t
  let B:=parameterRate F.b t
  have As:=parameterRate_globalSmooth F.a_smooth t
  have Bs:=parameterRate_globalSmooth F.b_smooth t
  have ds:ContDiff ℝ ∞ (fun q=>A q-B q):=As.sub Bs
  have dx:∀z∈Ioo (0:ℝ) Real.pi,deriv (fun z=>A (z,y)-B (z,y)) z=0:=by
    intro z hz
    have E:=F.rawAxis_tangent_rate_zero S Q h hrefl hz hy (hC z hz y hy)
    rw [(sliceX_hasDeriv ds z y).deriv,orbD_sub As Bs,E,sub_self]
  have fs:ContDiff ℝ ∞ (fun z=>A (z,y)-B (z,y)):=ds.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected (fs.differentiable (by simp)).differentiableOn dx
  have Eq:EqOn (fun z=>A (z,y)-B (z,y)) (fun _=>c) (Ioo (0:ℝ) Real.pi):=hc
  have Cl:=Eq.closure fs.continuous continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at Cl
  have A0:= (F.rawAxisDefect_rate x₀ y t).unique (hAxis y hy)
  change A (x₀,y)-B (x₀,y)=0 at A0
  have c0:c=0:=(Cl hx₀).symm.trans A0
  have X0:A (x,y)-B (x,y)=0:=(Cl hx).trans c0
  have E:EqOn (fun z=>orbD 0 (fun q=>F.a (t,q)) (z,y))
      (fun z=>orbD 0 (fun q=>F.b (t,q)) (z,y)) (Ioo (0:ℝ) Real.pi):=
    fun z hz=>F.native_axis_tangent_eq S Q h hz hy
  have aS:ContDiff ℝ ∞ (fun q=>F.a (t,q)):=F.a_smooth.comp (contDiff_const.prodMk contDiff_id)
  have bS:ContDiff ℝ ∞ (fun q=>F.b (t,q)):=F.b_smooth.comp (contDiff_const.prodMk contDiff_id)
  have ec:=E.closure ((orbD_smooth aS 0).continuous.comp (continuous_id.prodMk continuous_const))
      ((orbD_smooth bS 0).continuous.comp (continuous_id.prodMk continuous_const))
  rw [closure_Ioo Real.pi_pos.ne] at ec
  change parameterRate F.A t (x,y)+parameterRate F.C t (x,y)=2*parameterRate F.A t (x,y)
  change parameterRate (F.a∘F.movingCoordinate) t (x,y)+parameterRate (F.b∘F.movingCoordinate) t (x,y)=
    2*parameterRate (F.a∘F.movingCoordinate) t (x,y)
  rw [F.movingRate_eq S.μ S.μ_pos.ne' F.a_smooth h.scale_one,
    F.movingRate_eq S.μ S.μ_pos.ne' F.b_smooth h.scale_one,d0,d0]
  have EE:=ec hx
  change orbD 0 (fun q=>F.a (t,q)) (x,y)=orbD 0 (fun q=>F.b (t,q)) (x,y) at EE
  change A (x,y)+F.movingShift S.μ t x*(S.μ⁻¹*orbD 0 (fun q=>F.a (t,q)) (x,y))+
    (B (x,y)+F.movingShift S.μ t x*(S.μ⁻¹*orbD 0 (fun q=>F.b (t,q)) (x,y)))=
    2*(A (x,y)+F.movingShift S.μ t x*(S.μ⁻¹*orbD 0 (fun q=>F.a (t,q)) (x,y)))
  rw [EE]
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

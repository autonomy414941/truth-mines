/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannGlobalMaximum
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonLogAxial3
import Mathlib.Tactic

/-! The exact pointwise axial gradient consequence of the already
proved Busemann bound. Both summands of the regular denominator are
at most one, so the physical gradient of the actual axial radius is
controlled by the conformal area density. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

theorem nativeBusemannSideDenom_le_two (S:Space)(T:GlobalTwist S)(north:Bool)
    {p:OrbitPlane}(hv:0<S.V p):nativeBusemannSideDenom S T north p≤2:=by
  unfold nativeBusemannSideDenom
  have h1:1≤Real.sqrt (1+(nativeAxisNormalizedTwist S T north p)^2):=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (nativeAxisNormalizedTwist S T north p)])
  have h2:(S.V p)^2≤Real.sqrt ((S.V p)^4+(T.Y p-relativeAxisTwistValue T (!north))^2):=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (T.Y p-relativeAxisTwistValue T (!north))])
  have hp:0<Real.sqrt ((S.V p)^4+(T.Y p-relativeAxisTwistValue T (!north))^2):=
    (sq_pos_of_pos hv).trans_le h2
  exact (add_le_add (inv_le_one_of_one_le₀ h1) ((div_le_one hp).2 h2)).trans (by norm_num)

/-- The actual Busemann inequality implies a gradient and twist bound
with no additional hypothesis on the size of the axial radius. -/
theorem nativeBusemann_axial_gradient_energy (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0){p:OrbitPlane}(hx:p.1∈Icc 0 Real.pi)(hy:p.2∈Ioo 0 Real.pi):
    conformalDot S.μ S.V S.V p+
      (S.V p)^2*(∑i:Fin 2,(nativeCurrentTwist S T i p)^2)≤16*Real.exp (2*S.a p):=by
  have hv:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  let D:=nativeBusemannSideDenom S T true p
  have hD:0<D:=by unfold D nativeBusemannSideDenom;positivity
  have hD2:D≤2:=nativeBusemannSideDenom_le_two S T true hv
  have hd4:D^4≤(2:ℝ)^4:=pow_le_pow_left₀ hD.le hD2 _
  have H:=nativeBusemannF_le_four S T hJ p ⟨hx,Ioo_subset_Icc_self hy⟩
  rw [nativeBusemannF_eq_raw S T hy,nativeBusemannRawF_eq_regular S T true hv] at H
  change 4*Real.exp (-2*S.a p)*(conformalDot S.μ S.V S.V p+
      (S.V p)^2*(∑i:Fin 2,(nativeCurrentTwist S T i p)^2))/D^4≤4 at H
  have hE:Real.exp (-2*S.a p)*(conformalDot S.μ S.V S.V p+
      (S.V p)^2*(∑i:Fin 2,(nativeCurrentTwist S T i p)^2))≤16:=by
    have h:=(div_le_iff₀ (pow_pos hD 4)).1 H
    norm_num at hd4
    linarith
  rw [show -2*S.a p=-(2*S.a p) by ring,Real.exp_neg,←div_eq_inv_mul] at hE
  exact (div_le_iff₀ (Real.exp_pos _)).1 hE

theorem nativeBusemann_axial_gradient_le (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0){p:OrbitPlane}(hx:p.1∈Icc 0 Real.pi)(hy:p.2∈Ioo 0 Real.pi):
    conformalDot S.μ S.V S.V p≤16*Real.exp (2*S.a p):=by
  have hn:0≤(S.V p)^2*(∑i:Fin 2,(nativeCurrentTwist S T i p)^2):=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  exact (le_add_of_nonneg_right hn).trans (nativeBusemann_axial_gradient_energy S T hJ hx hy)

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

open BusemannTarget

theorem physicalAxialRadius_gradSq (S:Space)(z:E₂):
    gradSq (physicalTargetScalar S S.V) z=
      conformalDot S.μ S.V S.V (physicalTargetPoint S z):=by
  unfold gradSq conformalDot
  have hd: DifferentiableAt ℝ S.V (physicalTargetPoint S z):=
    (V_smooth S).differentiable (by simp) _
  rw [Fin.sum_univ_two,physicalTargetScalar_partial S hd 0,physicalTargetScalar_partial S hd 1]
  simp only [d0,d1,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
  ring

theorem physicalAxialRadius_gradient_le (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {z:E₂}(hz:z∈interiorDomain2 S):
    gradSq (physicalTargetScalar S S.V) z≤16*Real.exp (2*physicalTargetScalar S S.a z):=by
  rw [physicalAxialRadius_gradSq]
  have h:=physicalTargetPoint_mem_exterior S hz
  exact nativeBusemann_axial_gradient_le S T hJ (Ioo_subset_Icc_self h.1) h.2

theorem nativeOpenHorizonAxialRadius_gradSq (S:Space)(right:Bool)(c:ℝ)(z:E₂):
    gradSq (nativeOpenHorizonPull S right c S.V) z=
      conformalDot S.μ S.V S.V (horizonOrbit S right (z 0,c+z 1)):=by
  rw [nativeOpenHorizonPull_eq S right c S.V]
  change gradSq (physicalTargetScalar S S.V∘horizonAffine
    (if right then S.μ*Real.pi else 0) c right) z=_
  have hd:DifferentiableAt ℝ (physicalTargetScalar S S.V)
      (horizonAffine (if right then S.μ*Real.pi else 0) c right z):=
    ((V_smooth S).comp (physicalTargetPoint_smooth S)).differentiable (by simp) _
  rw [horizonAffine_gradSq _ _ right hd,physicalAxialRadius_gradSq]
  have H:=congrFun (nativeOpenHorizonPull_eq S right c (fun p:OrbitPlane=>
    conformalDot S.μ S.V S.V p)) z
  exact H.symm

theorem nativeOpenHorizonAxialRadius_even (S:Space)(right:Bool)(c:ℝ):
    nativeOpenHorizonPull S right c S.V∘horizonAffine 0 0 true=
      nativeOpenHorizonPull S right c S.V:=by
  funext z
  have h:=horizonAffine_coords 0 0 true z
  simp only [ite_true,zero_add] at h
  simp only [Function.comp_apply,nativeOpenHorizonPull,h.1,h.2]
  exact horizonAxialProfile_even S right (z 0) (c+z 1)

theorem nativeOpenHorizonSigma_even (S:Space)(right:Bool)(c:ℝ):
    nativeOpenHorizonPull S right c S.a∘horizonAffine 0 0 true=
      nativeOpenHorizonPull S right c S.a:=by
  funext z
  have h:=horizonAffine_coords 0 0 true z
  simp only [ite_true,zero_add] at h
  simp only [Function.comp_apply,nativeOpenHorizonPull,h.1,h.2]
  exact horizonOrbit_even S right S.a_reflected (z 0) (c+z 1)

/-- The true reflected open-horizon field has the same gradient
bound, throughout the actual physical angular-band chart. -/
theorem nativeOpenHorizonAxialRadius_gradient_le (S:Space)(T:GlobalTwist S)(right:Bool)
    (hJ:T.J≠0)(c:ℝ){z:E₂}(hx:|z 0|≤S.μ*Real.pi)
    (hy:c+z 1∈Ioo 0 Real.pi):
    gradSq (nativeOpenHorizonPull S right c S.V) z≤
      16*Real.exp (2*nativeOpenHorizonPull S right c S.a z):=by
  let f:=nativeOpenHorizonPull S right c S.V
  let a:=nativeOpenHorizonPull S right c S.a
  have hs:ContDiff ℝ ∞ f:=by
    rw [show f=physicalTargetScalar S S.V∘nativeOpenHorizonPoint S right c from
      nativeOpenHorizonPull_eq S right c S.V]
    exact ((V_smooth S).comp (physicalTargetPoint_smooth S)).comp (horizonAffine_smooth _ _ right)
  have hpos(w:E₂)(hw0:0≤w 0)(hw1:w 0≤S.μ*Real.pi)(hwY:c+w 1∈Ioo 0 Real.pi):
      gradSq f w≤16*Real.exp (2*a w):=by
    rw [show f=nativeOpenHorizonPull S right c S.V from rfl,nativeOpenHorizonAxialRadius_gradSq]
    let p:=horizonOrbit S right (w 0,c+w 1)
    have hp:p.1∈Icc 0 Real.pi:=by
      have h₀:0≤w 0/S.μ:=div_nonneg hw0 S.μ_pos.le
      have h₁:w 0/S.μ≤Real.pi:=(div_le_iff₀ S.μ_pos).2 (by linarith)
      cases right <;> simp [p,horizonOrbit] <;> constructor <;> linarith
    exact nativeBusemann_axial_gradient_le S T hJ hp hwY
  by_cases h0:0≤z 0
  · exact hpos z h0 (by simpa [abs_of_nonneg h0] using hx) hy
  · let N:=horizonAffine 0 0 true
    have h:=horizonAffine_coords 0 0 true z
    simp only [ite_true,zero_add] at h
    have hN0:0≤N z 0:=by rw [show N z 0= -z 0 from h.1];linarith
    have hN1:N z 0≤S.μ*Real.pi:=by rw [show N z 0= -z 0 from h.1]; exact (neg_le_abs _).trans hx
    have hNY:c+N z 1∈Ioo 0 Real.pi:=by rwa [show N z 1=z 1 from h.2]
    have hgrad:=horizonAffine_gradSq 0 0 true (hs.differentiable (by simp) (N z))
    change gradSq (f∘N) z=gradSq f (N z) at hgrad
    rw [show f∘N=f from nativeOpenHorizonAxialRadius_even S right c] at hgrad
    change gradSq f z≤16*Real.exp (2*a z)
    rw [←show a (N z)=a z from congrFun (nativeOpenHorizonSigma_even S right c) z,hgrad]
    exact hpos (N z) hN0 hN1 hNY

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

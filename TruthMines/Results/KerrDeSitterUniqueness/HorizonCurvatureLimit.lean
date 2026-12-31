/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonScalarLimit
import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonGraphVariation
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonEquations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The horizon value of the reduced area curvature equation

The quotient curvature identity, obtained from the actual Einstein
equations, is nonsingular at every open horizon point since the axial
radius is positive there. Reflection removes the longitudinal rates,
leaving the exact polar potential of the horizon quadratic form. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

open Routhian

def meridianLogResidual (S:Space) (T:GlobalTwist S) (p:OrbitPlane) : ℝ :=
  2*conformalLaplacian S.μ (logArea S.V S.a) p +
    2*S.Λ*Real.exp (2*logArea S.V S.a p-logAxial S.V p) +
    (1/2:ℝ)*(conformalDot S.μ (logAxial S.V) (logAxial S.V) p +
      Real.exp (-(2*logAxial S.V p))*conformalDot S.μ T.Y T.Y p)

theorem meridianLogResidual_zero (S:Space) (T:GlobalTwist S)
    {p:OrbitPlane} (hp:p∈closedOrbitRect2) (hv:0<S.V p) :
    meridianLogResidual S T p=0 := by
  let W:=S.V ⁻¹' Ioi (0:ℝ)
  have hO:IsOpen W:=isOpen_Ioi.preimage (V_smooth S).continuous
  have hV:ContDiffOn ℝ 3 S.V W := ((V_smooth S).of_le (by norm_num)).contDiffOn
  have hlog:ContDiffOn ℝ 3 (fun q=>Real.log (S.V q)) W :=
    hV.log (fun q hq=>(show 0<S.V q from hq).ne')
  have hk:ContDiffOn ℝ 3 (logArea S.V S.a) W :=
    ((S.a_smooth.of_le (by norm_num)).contDiffOn).add hlog
  have hu:ContDiffOn ℝ 3 (logAxial S.V) W := contDiffOn_const.mul hlog
  have hY:ContDiffOn ℝ 3 T.Y W := ((T.smooth.of_le (by norm_num)).contDiffOn)
  have hLap:ContinuousOn (conformalLaplacian S.μ (logArea S.V S.a)) W := by
    have hx := (contDiffOn_dxConformal (k:=0) hO
      (contDiffOn_dxConformal (k:=1) hO (hk.of_le (by norm_num)))).continuousOn
    have hy := (contDiffOn_dyConformal (k:=0) hO
      (contDiffOn_dyConformal (k:=1) hO (hk.of_le (by norm_num)))).continuousOn
    exact (continuousOn_const.mul hx).add hy
  have dotC {f:OrbitPlane→ℝ} (hf:ContDiffOn ℝ 3 f W) :
      ContinuousOn (conformalDot S.μ f f) W := by
    have h1 := (contDiffOn_dxConformal (k:=0) hO (hf.of_le (by norm_num))).continuousOn
    have h2 := (contDiffOn_dyConformal (k:=0) hO (hf.of_le (by norm_num))).continuousOn
    exact (continuousOn_const.mul (h1.mul h1)).add (h2.mul h2)
  have cR:ContinuousOn (meridianLogResidual S T) W := by
    unfold meridianLogResidual
    exact ((continuousOn_const.mul hLap).add
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hk.continuousOn).sub hu.continuousOn)))).add
      (continuousOn_const.mul ((dotC hu).add
        ((Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hu.continuousOn).neg).mul (dotC hY))))
  have interiorZero(q:OrbitPlane)(hq:q∈Exterior):meridianLogResidual S T q=0:=by
    have E:=conformal_routhian_u_free_pde S.μ S.Λ (U:=S.U) (Y:=T.Y)
      (p:=q) ((V_smooth S).contDiffAt.of_le (by norm_num))
      (S.a_smooth.contDiffAt.of_le (by norm_num))
      (U_pos S hq).ne' (V_pos S hq)
    dsimp only at E
    rw [scalar_A S T hq,scalar_V S T hq,mul_zero,mul_zero,add_zero] at E
    exact E
  have hc:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have E:EqOn (meridianLogResidual S T) (fun _=>0) Exterior:=interiorZero
  have E':EqOn (meridianLogResidual S T) (fun _=>0) (W∩closedOrbitRect2):=
    E.of_subset_closure (cR.mono inter_subset_left) continuousOn_const
      (fun q hq=>⟨V_pos S hq,hc ▸ subset_closure hq⟩)
      (fun q hq=>hc ▸ hq.2)
  exact E' ⟨hv,hp⟩

private theorem logAxial_rate (S:Space) {p:OrbitPlane} (hv:0<S.V p) (i:OrbitSlot) :
    orbD i (logAxial S.V) p=2*(orbD i S.V p/S.V p):=by
  have h:=((Real.hasDerivAt_log hv.ne').comp_hasFDerivAt p
    ((V_smooth S).differentiable (by simp) p).hasFDerivAt).const_mul 2
  have hd : HasFDerivAt (logAxial S.V) _ p := h
  unfold orbD
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring

theorem horizon_meridianLog_potential (S:Space) (T:GlobalTwist S)
    {x y:ℝ} (hx:x=0∨x=Real.pi) (hy:y∈Ioo 0 Real.pi) :
    let p:OrbitPlane:=(x,y)
    S.μ⁻¹^2*orbD 0 (orbD 0 (logArea S.V S.a)) p =
      -(orbD 1 (orbD 1 (logArea S.V S.a)) p) -
      S.Λ*Real.exp (2*S.a p) - (orbD 1 S.V p/S.V p)^2 -
      (orbD 1 T.Y p/(S.V p)^2)^2/4 := by
  dsimp only
  let p:OrbitPlane:=(x,y)
  have hp:p∈closedOrbitRect2:=
    ⟨by change x∈Icc 0 Real.pi; rcases hx with h|h <;> simp [h,Real.pi_pos.le],Ioo_subset_Icc_self hy⟩
  have hv:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S p)
  have H:=meridianLogResidual_zero S T hp hv
  have sx:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  obtain ⟨B⟩:=TypeD.axial_sine_derivative S
  obtain ⟨C⟩:=TypeD.twist_sine_derivative S T
  have Vx:orbD 0 S.V p=0:=by rw [B.factor];change Real.sin x*_=0;rw [sx,zero_mul]
  have Yx:orbD 0 T.Y p=0:=by rw [C.factor];change Real.sin x*_=0;rw [sx,zero_mul]
  have hU0:=logAxial_rate S hv 0
  have hU1:=logAxial_rate S hv 1
  have e1:2*logArea S.V S.a p-logAxial S.V p=2*S.a p:=by unfold logArea logAxial;ring
  have e2:Real.exp (-(2*logAxial S.V p))=1/(S.V p)^4 := by
    rw [show -(2*logAxial S.V p)= -(4*Real.log (S.V p)) by unfold logAxial;ring,
      Real.exp_neg,← show Real.log ((S.V p)^4)=4*Real.log (S.V p) by simp,
      Real.exp_log (pow_pos hv 4)]
    simp
  unfold meridianLogResidual conformalLaplacian conformalDot at H
  change 2*(S.μ⁻¹^2*orbD 0 (orbD 0 (logArea S.V S.a)) p +
        orbD 1 (orbD 1 (logArea S.V S.a)) p) +
      2*S.Λ*Real.exp (2*logArea S.V S.a p-logAxial S.V p) +
      (1/2:ℝ)*(S.μ⁻¹^2*(orbD 0 (logAxial S.V) p*orbD 0 (logAxial S.V) p) +
        orbD 1 (logAxial S.V) p*orbD 1 (logAxial S.V) p +
        Real.exp (-(2*logAxial S.V p)) *
          (S.μ⁻¹^2*(orbD 0 T.Y p*orbD 0 T.Y p) + orbD 1 T.Y p*orbD 1 T.Y p))=0 at H
  rw [e1,e2,hU0,hU1,Vx,Yx] at H
  change S.μ⁻¹^2*orbD 0 (orbD 0 (logArea S.V S.a)) p =
      -(orbD 1 (orbD 1 (logArea S.V S.a)) p) -
      S.Λ*Real.exp (2*S.a p) - (orbD 1 S.V p/S.V p)^2 -
      (orbD 1 T.Y p/(S.V p)^2)^2/4
  simp only [div_eq_mul_inv, inv_pow,mul_pow,zero_mul,mul_zero,zero_add,add_zero,one_mul] at H ⊢
  linear_combination H/2
end TruthMines.Results.KerrDeSitterUniqueness

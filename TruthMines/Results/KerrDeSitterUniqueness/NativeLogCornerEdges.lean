/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapse
import Mathlib.Tactic

/-! # The normalized actual edge data of the logarithmic cylinder

The two boundary logarithms have precisely the same density and
surface-gravity normalization. All four choices of corner are
handled by the genuine inward signs, without assigning any value
at the vertex r=0.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem side_cos (b:Bool):Real.cos (logCornerSide b)=logCornerSign b:=by cases b <;> simp [logCornerSide,logCornerSign]
private theorem side_sin (b:Bool):Real.sin (logCornerSide b)=0:=by cases b <;> simp [logCornerSide]

private theorem axis_density_rate (S:Space)(T:GlobalTwist S)(north:Bool)(x:ℝ):
    let z:OrbitPlane:=(x,logCornerSide north)
    d S.μ 1 (actualTargetBackground S T).ρ z=logCornerSign north*S.U z*S.v₀ z:=by
  let z:OrbitPlane:=(x,logCornerSide north)
  change d S.μ 1 (nativeRegularFields S T).rho z=_
  rw [nativeRegularFields_rho,d1]
  change orbD 1 (fun w=>S.U w*S.V w) z=_
  have V0:S.V z=0:=by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    change Real.sin (logCornerSide north)*S.v₀ z=0
    rw [side_sin,zero_mul]
  rw [orbD_mul (U_smooth S) (V_smooth S),V0,V_dy]
  change orbD 1 S.U z*0+S.U z*(Real.cos (logCornerSide north)*S.v₀ z+
    Real.sin (logCornerSide north)*orbD 1 S.v₀ z)=_
  rw [side_cos,side_sin]
  ring

private theorem radius_theta_zero {r0:ℝ}(hr:0<r0)(z:OrbitPlane):
    orbD 1 (fun w=>Real.log (logCornerRadius r0 w)) z=0:=by
  rw [show (fun w=>Real.log (logCornerRadius r0 w))=(fun w:OrbitPlane=>Real.log r0-w.1) from
    funext (logCorner_logRadius_eq hr)]
  exact (sliceY_hasDeriv (contDiff_const.sub contDiff_fst) z.1 z.2).unique
    (hasDerivAt_const z.2 (Real.log r0-z.1))

private theorem logCornerR_theta (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)(z:OrbitPlane):
    let m:=logCornerMap S.μ left north r0
    let A:=actualTargetBackground S T
    orbD 1 (logCornerR S T left north r0) z=
      (logCornerKappa S left)⁻¹*(-(logCornerSign left*logCornerY r0 z)*d S.μ 0 A.ρ (m z)+
        logCornerSign north*logCornerX r0 z*d S.μ 1 A.ρ (m z)):=by
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  have ρs:ContDiff ℝ ∞ A.ρ:=(nativeRegularFields S T).rho_smooth
  have G:=(logCornerPull_gradient S.μ r0 left north (ρs.differentiable (by simp) (m z))).2
  have E:logCornerR S T left north r0=fun w=>(logCornerKappa S left)⁻¹*(A.ρ∘m) w:=by
    funext w
    change A.ρ (m w)/logCornerKappa S left=(logCornerKappa S left)⁻¹*A.ρ (m w)
    ring
  rw [E,corner_orbD_scale ((ρs.comp (logCornerMap_smooth S.μ left north r0)).differentiable (by simp) z),G]

theorem logCorner_axis_trace (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(η:ℝ){t:ℝ}(ht:0≤t):
    let z:OrbitPlane:=(t,0)
    let W:=logCornerW S T left north r0 η
    let R:=logCornerR S T left north r0
    ContDiffAt ℝ ∞ W z ∧ orbD 1 W z=0 ∧ 0<orbD 1 R z ∧ W z=Real.log (orbD 1 R z):=by
  let z:OrbitPlane:=(t,0)
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  let W:=logCornerW S T left north r0 η
  let R:=logCornerR S T left north r0
  let V:=nativeAxisSquarePotential S T north η
  let κ:=logCornerKappa S left
  let r:=logCornerRadius r0 z
  have rp:0<r:=logCornerRadius_pos hr z
  have κp:0<κ:=logCornerKappa_pos S left
  obtain ⟨hx,hy⟩:=logCornerMap_axis_edge S.μ_pos hr hrx left north ht
  have M:m z=((m z).1,logCornerSide north):=Prod.ext rfl hy
  have B:=nativeAxisSquarePotential_axis_trace S T north η hx
  change ContDiffAt ℝ ∞ V ((m z).1,logCornerSide north) ∧
    orbD 1 V ((m z).1,logCornerSide north)=0 ∧ V ((m z).1,logCornerSide north)=
      Real.log |d S.μ 1 A.ρ ((m z).1,logCornerSide north)| at B
  rw [←M] at B
  obtain ⟨Vs,V1,Vv⟩:=B
  have ms:=logCornerMap_smooth S.μ left north r0
  have rs:=logCorner_logRadius_smooth hr
  have Ws:ContDiffAt ℝ ∞ W z:=((Vs.comp z ms.contDiffAt).add rs.contDiffAt).sub contDiffAt_const
  have X:logCornerX r0 z=r:=by simp [logCornerX,z,r]
  have Y:logCornerY r0 z=0:=by simp [logCornerY,z]
  have G:=(logCornerPull_gradient S.μ r0 left north (Vs.differentiableAt (by simp))).2
  change orbD 1 (V∘m) z= _ at G
  rw [X,Y,d1,show dyConformal=orbD 1 from rfl,V1] at G
  have wy:orbD 1 W z=0:=by
    change orbD 1 (fun w=>(V∘m) w+Real.log (logCornerRadius r0 w)-Real.log κ) z=0
    have L:orbD 1 (fun w=>(V∘m) w+Real.log (logCornerRadius r0 w)-Real.log κ) z=
        orbD 1 (fun w=>(V∘m) w+Real.log (logCornerRadius r0 w)) z-
          orbD 1 (fun _=>Real.log κ) z:=
      directional_sub_real _ (((Vs.comp z ms.contDiffAt).add rs.contDiffAt).differentiableAt (by simp))
        (differentiableAt_const _)
    rw [L,orbD_add_at ((Vs.comp z ms.contDiffAt).differentiableAt (by simp))
      (rs.differentiable (by simp) z) 1,radius_theta_zero hr,G]
    simp [orbD]
  have rate:d S.μ 1 A.ρ (m z)=logCornerSign north*S.U (m z)*S.v₀ (m z):=by
    rw [M]
    exact axis_density_rate S T north (m z).1
  have up:0<S.U (m z):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (uProfile_pos S _)
  have vp:0<S.v₀ (m z):=vProfile_pos S _
  have Rθ:orbD 1 R z=r*(S.U (m z)*S.v₀ (m z))/κ:=by
    have G:=logCornerR_theta S T left north r0 z
    change orbD 1 R z=_ at G
    rw [G,X,Y,rate]
    have E:(logCornerSign north)^2=1:=logCornerSign_sq north
    calc _=r*(S.U (m z)*S.v₀ (m z))*(logCornerSign north)^2/κ:=by ring
         _=_:=by rw [E,mul_one]
  have Rθp:0<orbD 1 R z:=by rw [Rθ];positivity
  have Abs:|d S.μ 1 A.ρ (m z)|=S.U (m z)*S.v₀ (m z):=by
    rw [rate,abs_mul,abs_mul,abs_of_pos up,abs_of_pos vp]
    cases north <;> simp [logCornerSign]
  refine ⟨Ws,wy,Rθp,?_⟩
  change V (m z)+Real.log r-Real.log κ=Real.log (orbD 1 R z)
  rw [Vv,Abs,Rθ,Real.log_div (mul_pos rp (mul_pos up vp)).ne' κp.ne',
    Real.log_mul rp.ne' (mul_pos up vp).ne']
  ring

theorem logCorner_horizon_trace (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hry:r0<Real.pi){t:ℝ}(ht:0≤t):
    let z:OrbitPlane:=(t,Real.pi/2)
    let w:=logCornerw S T left north r0
    let R:=logCornerR S T left north r0
    ContDiffAt ℝ ∞ w z ∧ orbD 1 w z=0 ∧ orbD 1 R z<0 ∧ w z=Real.log (-orbD 1 R z):=by
  let z:OrbitPlane:=(t,Real.pi/2)
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  let w:=logCornerw S T left north r0
  let R:=logCornerR S T left north r0
  let κ:=logCornerKappa S left
  let r:=logCornerRadius r0 z
  have rp:0<r:=logCornerRadius_pos hr z
  have κp:0<κ:=logCornerKappa_pos S left
  obtain ⟨hx,hy⟩:=logCornerMap_horizon_edge hr hry S.μ left north ht
  have M:m z=(logCornerSide left,(m z).2):=Prod.ext hx rfl
  have hside:logCornerSide left=0∨logCornerSide left=Real.pi:=by cases left <;> simp [logCornerSide]
  have H:=nativeHorizonSquarePotential_trace S T hside hy
  change ContDiffAt ℝ ∞ A.q (logCornerSide left,(m z).2) ∧
    orbD 0 A.q (logCornerSide left,(m z).2)=0 ∧ _ at H
  rw [←M] at H
  obtain ⟨qs,Q0,_⟩:=H
  have ms:=logCornerMap_smooth S.μ left north r0
  have rs:=logCorner_logRadius_smooth hr
  have ws:ContDiffAt ℝ ∞ w z:=(qs.comp z ms.contDiffAt).add rs.contDiffAt
  have X:logCornerX r0 z=0:=by simp [logCornerX,z,Real.cos_pi_div_two]
  have Y:logCornerY r0 z=r:=by simp [logCornerY,z,r,Real.sin_pi_div_two]
  have G:=(logCornerPull_gradient S.μ r0 left north (qs.differentiableAt (by simp))).2
  change orbD 1 (A.q∘m) z=_ at G
  rw [X,Y,d0,show dxConformal=orbD 0 from rfl,Q0] at G
  have wy:orbD 1 w z=0:=by
    change orbD 1 (fun u=>(A.q∘m) u+Real.log (logCornerRadius r0 u)) z=0
    rw [orbD_add_at ((qs.comp z ms.contDiffAt).differentiableAt (by simp))
      (rs.differentiable (by simp) z) 1,radius_theta_zero hr,G]
    ring
  have rate:d S.μ 0 A.ρ (m z)=logCornerSign left*κ*Real.exp (A.q (m z)):=by
    rw [M]
    have H:=RadialLift.targetRho_horizon_rate S T hside hy
    rwa [side_cos] at H
  have Rθ:orbD 1 R z= -(r*Real.exp (A.q (m z))):=by
    have G:=logCornerR_theta S T left north r0 z
    change orbD 1 R z=_ at G
    rw [G,X,Y,rate]
    have E:(logCornerSign left)^2=1:=logCornerSign_sq left
    calc _= -(r*Real.exp (A.q (m z)))*(logCornerSign left)^2*(κ⁻¹*κ):=by ring
         _=_:=by rw [E,mul_one,inv_mul_cancel₀ κp.ne',mul_one]
  have Rθn:orbD 1 R z<0:=by rw [Rθ];exact neg_lt_zero.mpr (mul_pos rp (Real.exp_pos _))
  refine ⟨ws,wy,Rθn,?_⟩
  change A.q (m z)+Real.log r=Real.log (-orbD 1 R z)
  rw [Rθ,neg_neg,Real.log_mul rp.ne' (Real.exp_ne_zero _),Real.log_exp]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

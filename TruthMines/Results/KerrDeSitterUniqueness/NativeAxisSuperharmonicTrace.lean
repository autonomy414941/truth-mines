/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintJets
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapse
import Mathlib.Tactic

/-! # Actual regular traces of the two superharmonic potentials

Only an open side is asserted: the nonsingular potential W across its
chosen polar axis and w=qtarget across either open horizon. Logarithms
of vanishing fields at the corners are not assigned finite traces.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeAxisSquarePotential_even (S:Space)(T:GlobalTwist S)(north:Bool)(η x y:ℝ):
    nativeAxisSquarePotential S T north η (x,-y)=nativeAxisSquarePotential S T north η (x,y) ∧
    nativeAxisSquarePotential S T north η (x,2*Real.pi-y)=nativeAxisSquarePotential S T north η (x,y):=by
  have A:=S.a_reflected x y
  have U:=S.u₀_reflected x y
  have B:=nativeAxisNormalizedTwist_reflected S T north x y
  unfold nativeAxisSquarePotential nativeAxisBasePotential nativeAxisLogLapse
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  exact ⟨by rw [A.2.2.1,U.2.2.1,B.2.2.1],by rw [A.2.2.2,U.2.2.2,B.2.2.2]⟩

theorem nativeAxisSquarePotential_axis_trace (S:Space)(T:GlobalTwist S)(north:Bool)(η:ℝ)
    {x:ℝ}(hx:x∈Ioo 0 Real.pi):
    let y:=if north then 0 else Real.pi
    let z:OrbitPlane:=(x,y)
    let A:=actualTargetBackground S T
    ContDiffAt ℝ ∞ (nativeAxisSquarePotential S T north η) z ∧
      orbD 1 (nativeAxisSquarePotential S T north η) z=0 ∧
      nativeAxisSquarePotential S T north η z=Real.log |d S.μ 1 A.ρ z|:=by
  let y:ℝ:=if north then 0 else Real.pi
  let z:OrbitPlane:=(x,y)
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  have hs:Real.sin y=0:=by cases north <;> simp [y]
  have hc:|Real.cos y|=1:=by cases north <;> simp [y]
  have hd:1+relativeAxisSign north*Real.cos y≠0:=by cases north <;> norm_num [relativeAxisSign,y]
  have bz:b z=0:=nativeAxisNormalizedTwist_axis S T north x
  have up:0<S.U z:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (uProfile_pos S z)
  have vp: S.V z=0:=by unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V;change Real.sin y*S.v₀ z=0;rw [hs,zero_mul]
  have ve:S.v₀ z=Real.exp (S.a z):=by
    cases north
    · exact (S.strut_free_axes x (Ioo_subset_Icc_self hx)).2
    · exact (S.strut_free_axes x (Ioo_subset_Icc_self hx)).1
  have bs:ContDiffAt ℝ ∞ b z:=nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S z).ne' hd
  have as:ContDiffAt ℝ ∞ (nativeAxisBasePotential S) z:=S.a_smooth.contDiffAt.add ((U_smooth S).contDiffAt.log up.ne')
  have Ws:ContDiffAt ℝ ∞ (nativeAxisSquarePotential S T north η) z:=
    (as.sub ((contDiffAt_const.add (bs.pow 2)).log (by positivity))).sub (contDiffAt_const.mul (bs.pow 2))
  have Wz:nativeAxisSquarePotential S T north η z=nativeAxisBasePotential S z:=by
    unfold nativeAxisSquarePotential
    change nativeAxisBasePotential S z-Real.log (1+(b z)^2)-η*(b z)^2=_
    simp [bz]
  have hNormal:orbD 1 (nativeAxisSquarePotential S T north η) z=0:=by
    let f:=nativeAxisSquarePotential S T north η
    have H:HasDerivAt (fun t=>f (x,t)) (orbD 1 f z) y:=
      (Ws.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    let R:=fun t:ℝ=>2*y-t
    have E:(fun t=>f (x,R t))=(fun t=>f (x,t)):=by
      funext t
      cases north
      · simpa [R,y,f] using (nativeAxisSquarePotential_even S T false η x t).2
      · simpa [R,y,f] using (nativeAxisSquarePotential_even S T true η x t).1
    have Ry:R y=y:=by dsimp [R];ring
    have Hr:HasDerivAt R (-1) y:=by
      convert (hasDerivAt_const y (2*y)).sub (hasDerivAt_id y) using 1
      · rfl
      · norm_num
    rw [←Ry] at H
    have H':HasDerivAt (fun t=>f (x,R t)) (orbD 1 f z*(-1)) y:=H.comp y Hr
    rw [E] at H'
    rw [Ry] at H
    linarith only [H'.unique H]
  have Rrate:d S.μ 1 A.ρ z=S.U z*(Real.cos y*S.v₀ z):=by
    change d S.μ 1 (nativeRegularFields S T).rho z=_
    rw [nativeRegularFields_rho,d1]
    change orbD 1 (fun w=>S.U w*S.V w) z=_
    rw [orbD_mul (U_smooth S) (V_smooth S),vp,V_dy]
    change orbD 1 S.U z*0+S.U z*(Real.cos y*S.v₀ z+Real.sin y*orbD 1 S.v₀ z)=_
    rw [hs]
    ring
  change ContDiffAt ℝ ∞ (nativeAxisSquarePotential S T north η) z ∧
    orbD 1 (nativeAxisSquarePotential S T north η) z=0 ∧ _
  refine ⟨Ws,hNormal,?_⟩
  rw [Wz,Rrate,abs_mul,abs_mul,abs_of_pos up,hc,one_mul,ve,abs_of_pos (Real.exp_pos _),
    Real.log_mul up.ne' (Real.exp_ne_zero _),Real.log_exp]
  unfold nativeAxisBasePotential nativeAxisLogLapse
  ring

theorem nativeHorizonSquarePotential_even (S:Space)(T:GlobalTwist S)(x y:ℝ):
    let A:=actualTargetBackground S T
    A.q (-x,y)=A.q (x,y) ∧ A.q (2*Real.pi-x,y)=A.q (x,y):=by
  change (actualTargetBackground S T).q (-x,y)=(actualTargetBackground S T).q (x,y) ∧
    (actualTargetBackground S T).q (2*Real.pi-x,y)=(actualTargetBackground S T).q (x,y)
  have QE:(actualTargetBackground S T).q=fun p=>S.a p+Real.log (S.V p):=
    nativeRegularFields_conformalLogField S T
  rw [QE]
  simp only [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  exact ⟨by rw [(S.a_reflected x y).1,(S.v₀_reflected x y).1],
    by rw [(S.a_reflected x y).2.1,(S.v₀_reflected x y).2.1]⟩

theorem nativeHorizonSquarePotential_trace (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    let z:OrbitPlane:=(x,y)
    let A:=actualTargetBackground S T
    ContDiffAt ℝ ∞ A.q z ∧ orbD 0 A.q z=0 ∧
      A.q z=Real.log |d S.μ 0 A.ρ z|-Real.log (surfaceGravityProfile S (x,0)):=by
  let z:OrbitPlane:=(x,y)
  let A:=actualTargetBackground S T
  have vp:0<S.V z:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S z)
  have hs:Real.sin x=0:=by rcases hx with rfl|rfl <;> simp
  have hc:|Real.cos x|=1:=by rcases hx with rfl|rfl <;> simp
  have QE:A.q=fun p=>S.a p+Real.log (S.V p):=nativeRegularFields_conformalLogField S T
  have qs:ContDiffAt ℝ ∞ A.q z:=by rw [QE];exact S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log vp.ne')
  have Qx:orbD 0 A.q z=0:=by
    rw [QE,orbD_add_at (S.a_smooth.differentiable (by simp) z)
      (((V_smooth S).contDiffAt.log vp.ne').differentiableAt (by simp)) 0,
      reflected_derivativeX_zero S.a_smooth S.a_reflected hs,
      orbD_log_at ((V_smooth S).differentiable (by simp) z) vp.ne',V_dx,
      reflected_derivativeX_zero S.v₀_smooth S.v₀_reflected hs]
    simp
  change ContDiffAt ℝ ∞ A.q z ∧ orbD 0 A.q z=0 ∧ _
  refine ⟨qs,Qx,?_⟩
  have R:=RadialLift.targetRho_horizon_rate S T hx hy
  change d S.μ 0 A.ρ z=Real.cos x*surfaceGravityProfile S (x,0)*Real.exp (A.q z) at R
  rw [R,abs_mul,abs_mul,hc,one_mul,abs_of_pos (surfaceGravityProfile_pos S _),
    abs_of_pos (Real.exp_pos _),Real.log_mul (surfaceGravityProfile_pos S _).ne' (Real.exp_ne_zero _),Real.log_exp]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

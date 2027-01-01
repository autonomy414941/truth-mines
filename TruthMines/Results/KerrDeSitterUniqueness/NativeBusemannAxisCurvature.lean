/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxisExpansion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannGlobalMaximum
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalMinimumSecond
import Mathlib.Tactic

/-! # The actual longitudinal lapse curvature bound on a polar rod

The true one-sided maximum along the inward scalar normal gives
the sign of the second derivative. The regular axis jet identity
then converts the Busemann coefficient into the physical arclength
curvature of the lapse. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

/-- The one-sided version of the second derivative test with
the (actual) stationary first derivative supplied. -/
private theorem rightMinimum_second_nonneg {f:ℝ→ℝ}{c:ℝ}
    (minim:∀ᶠ t in 𝓝[>] (0:ℝ),f 0≤f t)
    (diff:∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ f t) (d0:deriv f 0=0)
    (d₂:HasDerivAt (deriv f) c 0):0≤c:=by
  by_contra! neg
  have H:∀ᶠ t in 𝓝[>] (0:ℝ),deriv f t<0:=by
    filter_upwards [d₂.tendsto_slope_zero_right.eventually (eventually_lt_nhds neg),self_mem_nhdsWithin] with t ht t0
    have tp:0<t:=t0
    simp only [zero_add,d0,sub_zero,smul_eq_mul] at ht
    by_contra! hn
    exact (not_lt.mpr (mul_nonneg (inv_nonneg.mpr tp.le) hn)) ht
  obtain ⟨b,hb,bb⟩:=(mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ)<1 by norm_num)).1 (H.and minim)
  obtain ⟨r,r0,rB⟩:=Metric.mem_nhds_iff.mp diff
  let u:=min b r/2
  have u0:0<u:=div_pos (lt_min hb r0) (by norm_num)
  have ub:u<b:=by dsimp [u];exact (half_lt_self (lt_min hb r0)).trans_le (min_le_left _ _)
  have ur:u<r:=by dsimp [u];exact (half_lt_self (lt_min hb r0)).trans_le (min_le_right _ _)
  have inB(t:ℝ)(ht:t∈Icc 0 u):DifferentiableAt ℝ f t:=by
    apply rB
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt ur
  obtain ⟨z,hz,E⟩:=exists_deriv_eq_slope f u0
    (fun x hx=>(inB x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(inB x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  have nx:deriv f z<0:=(bb ⟨hz.1,hz.2.trans ub⟩).1
  have nn:0≤(f u-f 0)/(u-0):=div_nonneg (sub_nonneg.mpr (bb ⟨u0,ub⟩).2)
    (sub_nonneg.mpr u0.le)
  linarith only [E,nx,nn]

theorem nativeBusemannRegularF_axis_second_nonpos (S:Space)(T:GlobalTwist S)(north:Bool)
    (hJ:T.J≠0){x:ℝ}(hx:x∈Icc 0 Real.pi):
    iteratedDeriv 2 (axisSlice (nativeBusemannRegularF S T north) x)
      (if north then 0 else Real.pi)≤0:=by
  let y:=if north then 0 else Real.pi
  let f:=axisSlice (nativeBusemannRegularF S T north) x
  let c:=Real.cos y
  let line:=fun t:ℝ=>y+c*t
  let g:=fun t=>-f (line t)
  have hy:y=0∨y=Real.pi:=by cases north <;> simp [y]
  have hc:c^2=1:=by cases north <;> simp [c,y]
  have hy0:Real.sin y=0:=by cases north <;>simp [y]
  obtain ⟨hv,hf1,hf2⟩:=nativeBusemannRegularF_axis_slice_jets S T north hJ hx
  have hd:1+BulkVariation.relativeAxisSign north*Real.cos y≠0:=by cases north <;> norm_num [BulkVariation.relativeAxisSign,y]
  have hJ2:(8*T.J)^2>0:=sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hJ)
  have hop:0<(S.V (x,y))^4+(T.Y (x,y)-BulkVariation.relativeAxisTwistValue T (!north))^2:=by
    have H:(S.V (x,y))^4+(T.Y (x,y)-BulkVariation.relativeAxisTwistValue T (!north))^2=(8*T.J)^2:=by
      cases north
      · simp [y,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,T.axisRight,
          BulkVariation.relativeAxisTwistValue,BulkVariation.relativeAxisSign];ring
      · simp [y,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,T.axisLeft,
          BulkVariation.relativeAxisTwistValue,BulkVariation.relativeAxisSign];ring
    rwa [H]
  have sf:ContDiffAt ℝ 2 f y:=((nativeBusemannRegularF_smoothAt S T north hd hop).of_le (by simp)).comp y
    (contDiffAt_const.prodMk contDiffAt_id)
  have l0:line 0=y:=by simp [line]
  have lineD(t:ℝ):HasDerivAt line c t:=by
    simpa [line] using ((hasDerivAt_id t).const_mul c).const_add y
  have lineS:ContDiff ℝ ∞ line:=contDiff_const.add (contDiff_const.mul contDiff_id)
  have line2:ContDiffAt ℝ 2 line 0:=lineS.contDiffAt.of_le (by simp)
  have sf':ContDiffAt ℝ 2 f (line 0):=l0.symm ▸ sf
  have sg:ContDiffAt ℝ 2 g 0:=(sf'.comp 0 line2).neg
  have g0:g 0= -4:=by rw [show g 0= -f (line 0) from rfl,l0];exact congrArg Neg.neg hv
  have gd0:deriv g 0=0:=by
    have H:HasDerivAt f (0:ℝ) (line 0):=by
      rw [l0,←hf1]
      exact (sf.differentiableAt (by norm_num)).hasDerivAt
    have E:=((H.comp 0 (lineD 0)).neg).deriv
    have eqg : -(f ∘ line) = g := by
      funext t
      simp only [Pi.neg_apply,Function.comp_apply,g]
    rw [eqg,zero_mul,neg_zero] at E
    exact E
  have lineDD:iteratedDeriv 2 line 0=0:=by
    rw [iteratedDeriv_succ (n:=1),iteratedDeriv_one,show deriv line=fun _=>c from funext fun t=>(lineD t).deriv]
    simp
  have g2:iteratedDeriv 2 g 0= -iteratedDeriv 2 f y:=by
    change iteratedDeriv 2 (fun t=>-(f∘line) t) 0=_
    rw [iteratedDeriv_fun_neg,iteratedDeriv_comp_two sf' line2,l0,(lineD 0).deriv,lineDD,hc]
    ring
  have hmin:∀ᶠ t in 𝓝[>] (0:ℝ),g 0≤g t:=by
    have htpi:∀ᶠ t in 𝓝[>] (0:ℝ),t<Real.pi:=
      (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,htpi] with t ht0 htpi'
    have hly:line t∈Ioo 0 Real.pi:=by
      have htp:0<t:=ht0
      cases north
      · simp [line,c,y];exact ⟨by linarith,by linarith⟩
      · simp [line,c,y];exact ⟨htp,htpi'⟩
    have hV:0<S.V (x,line t):=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi hly.1 hly.2) (vProfile_pos S _)
    have M:=nativeBusemannF_le_four S T hJ (x,line t) ⟨hx,Ioo_subset_Icc_self hly⟩
    rw [nativeBusemannF_eq_raw S T hly,nativeBusemannRawF_eq_regular S T north hV] at M
    rw [g0]
    exact neg_le_neg M
  have Gd:∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ g t:=
    (sg.eventually (by norm_num)).mono fun _ h=>h.differentiableAt (by norm_num)
  have gd:ContDiffAt ℝ 1 (deriv g) 0:=by
    change ContDiffAt ℝ 1 (fun t=>fderiv ℝ g t (1:ℝ)) 0
    exact (sg.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have gd2:HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0:=by
    rw [iteratedDeriv_succ (n:=1),iteratedDeriv_one]
    exact (gd.differentiableAt (by norm_num)).hasDerivAt
  have H:=rightMinimum_second_nonneg hmin Gd gd0 gd2
  rw [g2] at H
  exact neg_nonneg.mp H

/-- Physical arclength lapse curvature U_ss/U on the actual open
polar rods is at most the reciprocal of twice the absolute spin. -/
theorem nativeAxis_lapse_curvature_bound (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0){x y:ℝ}(hx:x∈Ioo 0 Real.pi)(hy:y=0∨y=Real.pi):
    S.μ⁻¹^2*(orbD 0 (orbD 0 S.U) (x,y)-orbD 0 S.a (x,y)*orbD 0 S.U (x,y))/
      S.U (x,y)/Real.exp (2*S.a (x,y))≤(2*|T.J|)⁻¹:=by
  let north:=decide (y=0)
  have ey:y=if north then 0 else Real.pi:=by
    rcases hy with rfl|rfl
    · simp [north]
    · simp [north,Real.pi_pos.ne']
  have hx':x∈Icc 0 Real.pi:=Ioo_subset_Icc_self hx
  obtain ⟨_,_,H⟩:=nativeBusemannRegularF_axis_slice_jets S T north hJ hx'
  have hn:=nativeBusemannRegularF_axis_second_nonpos S T north hJ hx'
  rw [H,←ey] at hn
  have Tng:=nativeAxis_log_tangent S T hx hy
  have E:=nativeAxis_jet_relation S T hx hy
  dsimp only at E
  rw [Tng,E] at hn
  change 8*(S.μ⁻¹^2*(orbD 0 (orbD 0 S.U) (x,y)-orbD 0 S.a (x,y)*orbD 0 S.U (x,y))/
    S.U (x,y)-Real.exp (2*S.a (x,y))/(2*|T.J|))≤0 at hn
  rw [div_le_iff₀ (Real.exp_pos _)]
  have H0:S.μ⁻¹^2*(orbD 0 (orbD 0 S.U) (x,y)-orbD 0 S.a (x,y)*orbD 0 S.U (x,y))/
    S.U (x,y)≤Real.exp (2*S.a (x,y))/(2*|T.J|):=by linarith only [hn]
  convert H0 using 1
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end

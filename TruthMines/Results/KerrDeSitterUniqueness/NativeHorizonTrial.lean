/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonActionAngle
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonGraphStability
public import TruthMines.Results.KerrDeSitterUniqueness.StableHorizonAreaTest
import Mathlib.Tactic

/-! # Native horizon area test without a singular coordinate inverse

The normalized area coordinate is represented by its forward integral
on the polar meridian. The optimized square-root test and its
primitive are therefore smooth even at the collapsed axes.
The exact native Jacobi density, the original twist jump, and the
strut-free polar derivatives give the sharp area-spin inequality.
A separate strict stability theorem is needed to make the final
inequality strict. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

open StableAreaTest

def horizonAreaScale (S:Space) (x:ℝ):ℝ :=
  (∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y))/2

def forwardAreaCoordinate (S:Space) (x:ℝ) (y:ℝ):ℝ :=
  -1+(∫t in (0:ℝ)..y,meridianDensity S (x,t))/horizonAreaScale S x

def forwardAxialSquare (S:Space) (x:ℝ) (y:ℝ):ℝ :=
  (S.V (x,y))^2/horizonAreaScale S x

def nativeAreaTrial (S:Space) (x c:ℝ) (y:ℝ):ℝ :=
  Real.exp (-S.a (x,y))*trial c (forwardAreaCoordinate S x y)

private theorem meridian_slice_smooth (S:Space) (x:ℝ):
    ContDiff ℝ ∞ (fun y=>meridianDensity S (x,y)):=
  (meridianDensity_smooth S).comp (contDiff_const.prodMk contDiff_id)

theorem horizonAreaScale_pos (S:Space) (x:ℝ):0<horizonAreaScale S x:=by
  unfold horizonAreaScale
  apply div_pos _ (by norm_num)
  apply intervalIntegral.integral_pos Real.pi_pos (meridian_slice_smooth S x).continuous.continuousOn
  · intro y hy
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2)
      (vProfile_pos S (x,y)).le) (Real.exp_pos _).le
  · refine ⟨Real.pi/2,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,?_⟩
    unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    rw [Real.sin_pi_div_two,one_mul]
    exact mul_pos (vProfile_pos S (x,Real.pi/2)) (Real.exp_pos _)

theorem forwardAreaCoordinate_rate (S:Space) (x y:ℝ):
    HasDerivAt (forwardAreaCoordinate S x)
      (meridianDensity S (x,y)/horizonAreaScale S x) y:=by
  have C:Continuous (fun y=>meridianDensity S (x,y)):=(meridian_slice_smooth S x).continuous
  exact ((intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 y)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).div_const
      (horizonAreaScale S x)).const_add (-1)

theorem forwardAreaCoordinate_smooth (S:Space) (x:ℝ):
    ContDiff ℝ ∞ (forwardAreaCoordinate S x):=by
  have H:deriv (forwardAreaCoordinate S x)=fun t=>meridianDensity S (x,t)/horizonAreaScale S x:=
    funext fun t=>(forwardAreaCoordinate_rate S x t).deriv
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun t=>(forwardAreaCoordinate_rate S x t).differentiableAt,?_⟩
  rw [H]
  exact (meridian_slice_smooth S x).div_const _

theorem forwardAreaCoordinate_endpoints (S:Space) (x:ℝ):
    forwardAreaCoordinate S x 0=(-1) ∧ forwardAreaCoordinate S x Real.pi=1:=by
  constructor
  · simp [forwardAreaCoordinate]
  · unfold forwardAreaCoordinate horizonAreaScale
    have h:(∫ y in (0:ℝ)..Real.pi,meridianDensity S (x,y))≠0:=by
      have h:=horizonAreaScale_pos S x
      unfold horizonAreaScale at h
      linarith
    field_simp [h]
    ring

theorem forwardAxialSquare_rate (S:Space) (x y:ℝ):
    HasDerivAt (forwardAxialSquare S x)
      (horizonAxialSlope S x y*(meridianDensity S (x,y)/horizonAreaScale S x)) y:=by
  have H:=((sliceY_hasDeriv (V_smooth S) x y).pow 2).div_const (horizonAreaScale S x)
  convert H using 1
  · rfl
  · unfold horizonAxialSlope meridianDensity
    rw [Real.exp_neg]
    norm_num
    field_simp [Real.exp_ne_zero _,(horizonAreaScale_pos S x).ne']

theorem horizonAxialSlope_endpoints (S:Space) {x:ℝ}(hx:x∈Icc 0 Real.pi):
    horizonAxialSlope S x 0=2∧horizonAxialSlope S x Real.pi=(-2):=by
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=Real.contDiff_sin.comp contDiff_snd
  have d(y:ℝ):orbD 1 S.V (x,y)=Real.cos y*S.v₀ (x,y)+Real.sin y*orbD 1 S.v₀ (x,y):=by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    rw [orbD_mul si S.v₀_smooth]
    have E:= (sliceY_hasDeriv si x y).unique (Real.hasDerivAt_sin y)
    rw [E]
  constructor
  · unfold horizonAxialSlope
    rw [d,(S.strut_free_axes x hx).1,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero,
      Real.exp_neg]
    field_simp [Real.exp_ne_zero _]
  · unfold horizonAxialSlope
    rw [d,(S.strut_free_axes x hx).2,Real.cos_pi,Real.sin_pi,zero_mul,add_zero,Real.exp_neg]
    field_simp [Real.exp_ne_zero _]

theorem forwardAxialSquare_endpoints (S:Space) (x:ℝ):
    forwardAxialSquare S x 0=0∧forwardAxialSquare S x Real.pi=0:=by
  simp [forwardAxialSquare,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]

theorem nativeAreaTrial_smooth (S:Space) (x:ℝ) {c:ℝ}(hc:0≤c):
    ContDiff ℝ ∞ (nativeAreaTrial S x c):=
  (Real.contDiff_exp.comp ((S.a_smooth.comp (contDiff_const.prodMk contDiff_id)).neg)).mul
    ((trial_smooth hc).comp (forwardAreaCoordinate_smooth S x))

theorem nativeAreaTrial_displacement (S:Space) (x c:ℝ):
    horizonNormalDisplacement S x (nativeAreaTrial S x c)=
      fun t=>trial c (forwardAreaCoordinate S x t):=by
  funext t
  unfold horizonNormalDisplacement nativeAreaTrial
  rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

private theorem nativeJacobiDensity_continuous (S:Space) (x:ℝ) {d:ℝ→ℝ}
    (ds:ContDiff ℝ ∞ d):Continuous (nativeHorizonJacobiDensity S x d):=by
  have a:ContDiff ℝ ∞ (fun y=>S.a (x,y)):=S.a_smooth.comp (contDiff_const.prodMk contDiff_id)
  have v:= (V_smooth S).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun y:ℝ=>(x,y)))
  have f:ContDiff ℝ ∞ (horizonNormalDisplacement S x d):=
    (Real.contDiff_exp.comp a).mul ds
  have fp:Continuous (deriv (horizonNormalDisplacement S x d)):=(contDiff_infty_iff_deriv.mp f).2.continuous
  have Gp:Continuous (deriv (horizonAxialSlope S x)):=
    (contDiff_infty_iff_deriv.mp (horizonAxialSlope_smooth S x)).2.continuous
  unfold nativeHorizonJacobiDensity
  exact (((v.continuous.mul (Real.continuous_exp.comp a.continuous.neg)).mul (fp.pow 2)).sub
    ((continuous_const.mul Gp).mul (f.continuous.pow 2))).sub
      ((continuous_const.mul (meridian_slice_smooth S x).continuous).mul (f.continuous.pow 2)) |>.sub
    ((horizonTwistDensity_smooth S x).continuous.mul (f.continuous.pow 2))

theorem horizonGraphIndex_eq_nativeJacobi (S:Space) (T:GlobalTwist S) {x:ℝ}
    (hx:x=0∨x=Real.pi) {d:ℝ→ℝ}(ds:ContDiff ℝ ∞ d):
    horizonGraphIndex S x d = ∫ y in (0:ℝ)..Real.pi,nativeHorizonJacobiDensity S x d y:=by
  let F:=fun y=>meridianDensity S (x,y)*(deriv d y)^2+
    S.μ⁻¹^2*orbD 0 (orbD 0 (meridianDensity S)) (x,y)*(d y)^2
  let B:=fun y=>meridianDensity S (x,y)*orbD 1 S.a (x,y)*(d y)^2
  have Bs:ContDiff ℝ ∞ B:=((meridian_slice_smooth S x).mul
    ((orbD_smooth S.a_smooth 1).comp (contDiff_const.prodMk contDiff_id))).mul (ds.pow 2)
  have Bc:Continuous (deriv B):=(contDiff_infty_iff_deriv.mp Bs).2.continuous
  have Fc:Continuous F:=((meridian_slice_smooth S x).continuous.mul
    ((contDiff_infty_iff_deriv.mp ds).2.continuous.pow 2)).add
    ((continuous_const.mul ((orbD_smooth (orbD_smooth (meridianDensity_smooth S) 0) 0).continuous.comp
      (continuous_const.prodMk continuous_id))).mul (ds.continuous.pow 2))
  have Jc:=nativeJacobiDensity_continuous S x ds
  have E:EqOn F (fun y=>nativeHorizonJacobiDensity S x d y-deriv B y) (Ioo 0 Real.pi):=
    fun y hy=>native_horizon_action_angle S T hx hy ds
  have E':EqOn F (fun y=>nativeHorizonJacobiDensity S x d y-deriv B y) (Icc 0 Real.pi):=by
    have H:=E.closure Fc (Jc.sub Bc)
    rwa [closure_Ioo Real.pi_pos.ne] at H
  have B0:B 0=0:=by simp [B,meridianDensity,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  have Bπ:B Real.pi=0:=by simp [B,meridianDensity,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le Bs.continuous.continuousOn
    (fun y _=>(Bs.differentiable (by simp) y).hasDerivAt) (Bc.intervalIntegrable _ _)
  unfold horizonGraphIndex
  change (∫ y in (0:ℝ)..Real.pi,F y)=_
  rw [intervalIntegral.integral_congr (f:=F) (g:=fun y=>nativeHorizonJacobiDensity S x d y-deriv B y)
      (fun y hy=>E' (by simpa [uIcc_of_le Real.pi_pos.le] using hy)),
    intervalIntegral.integral_sub (Jc.intervalIntegrable _ _) (Bc.intervalIntegrable _ _),
    FTC,B0,Bπ,sub_self,sub_zero]


def nativeTrialCost (S:Space) (x c:ℝ) (y:ℝ):ℝ :=
  (meridianDensity S (x,y)/horizonAreaScale S x)*
    c*forwardAxialSquare S x y/shape c (forwardAreaCoordinate S x y)+
    shape c (forwardAreaCoordinate S x y)*horizonTwistDensity S x y

def nativeTrialPrimitive (S:Space) (x c:ℝ) (y:ℝ):ℝ :=
  -(1/2:ℝ)*horizonAxialSlope S x y*shape c (forwardAreaCoordinate S x y)+
    c*forwardAreaCoordinate S x y*forwardAxialSquare S x y-
    S.Λ*horizonAreaScale S x*(forwardAreaCoordinate S x y+c*(forwardAreaCoordinate S x y)^3/3)

theorem nativeTrialPrimitive_rate (S:Space) (x c y:ℝ):
    HasDerivAt (nativeTrialPrimitive S x c)
      (-(1/2:ℝ)*deriv (horizonAxialSlope S x) y*shape c (forwardAreaCoordinate S x y)+
        c*(meridianDensity S (x,y)/horizonAreaScale S x)*forwardAxialSquare S x y-
        S.Λ*horizonAreaScale S x*shape c (forwardAreaCoordinate S x y)*
          (meridianDensity S (x,y)/horizonAreaScale S x)) y:=by
  have z:=forwardAreaCoordinate_rate S x y
  have f:=forwardAxialSquare_rate S x y
  have g:=((horizonAxialSlope_smooth S x).differentiable (by simp) y).hasDerivAt
  have sh:HasDerivAt (fun t=>shape c (forwardAreaCoordinate S x t))
      ((2*c*forwardAreaCoordinate S x y)*(meridianDensity S (x,y)/horizonAreaScale S x)) y:=
    (shape_derivative c (forwardAreaCoordinate S x y)).comp y z
  have D:=((g.const_mul (-(1/2:ℝ))).mul sh).add ((z.const_mul c).mul f)
  have K:= (z.add (((z.pow 3).const_mul c).div_const 3)).const_mul (S.Λ*horizonAreaScale S x)
  convert D.sub K using 1
  · funext t
    simp [nativeTrialPrimitive,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  · simp [StableAreaTest.shape]
    ring

private theorem nativeTrialCost_continuous (S:Space) (x:ℝ) {c:ℝ}(hc:0≤c):
    Continuous (nativeTrialCost S x c):=by
  have z:Continuous (forwardAreaCoordinate S x):=(forwardAreaCoordinate_smooth S x).continuous
  have a:Continuous (fun y=>shape c (forwardAreaCoordinate S x y)):=(shape_smooth c).continuous.comp z
  have f:Continuous (forwardAxialSquare S x):=(((V_smooth S).continuous.comp
    (continuous_const.prodMk continuous_id)).pow 2).div_const _
  unfold nativeTrialCost
  exact ((((meridian_slice_smooth S x).continuous.div_const _).mul continuous_const).mul f |>.div
    a (fun y=>(shape_pos hc _).ne')).add (a.mul (horizonTwistDensity_smooth S x).continuous)

theorem nativeAreaTrial_density (S:Space) (x:ℝ) {c:ℝ}(hc:0≤c)(y:ℝ):
    nativeHorizonJacobiDensity S x (nativeAreaTrial S x c) y=
      deriv (nativeTrialPrimitive S x c) y-nativeTrialCost S x c y:=by
  let z:=forwardAreaCoordinate S x y
  let R:=horizonAreaScale S x
  have hR:=horizonAreaScale_pos S x
  have H:HasDerivAt (fun t=>trial c (forwardAreaCoordinate S x t))
      (c*z/trial c z*(meridianDensity S (x,y)/R)) y:=
    by
      have zD:=forwardAreaCoordinate_rate S x y
      have tD:=trial_derivative hc (forwardAreaCoordinate S x y)
      exact tD.comp y zD
  have D:(deriv (fun t=>trial c (forwardAreaCoordinate S x t)) y)^2=
      c^2*z^2*(meridianDensity S (x,y)/R)^2/shape c z:=by
    rw [H.deriv,mul_pow,div_pow,trial_sq hc]
    ring
  unfold nativeHorizonJacobiDensity
  rw [nativeAreaTrial_displacement,D,trial_sq hc,(nativeTrialPrimitive_rate S x c y).deriv]
  unfold nativeTrialCost forwardAxialSquare
  change _=_
  have hA:shape c z≠0:=(shape_pos hc z).ne'
  unfold meridianDensity
  rw [Real.exp_neg]
  dsimp only [R,z] at hA D ⊢
  field_simp [hR.ne',hA,Real.exp_ne_zero _]
  unfold StableAreaTest.shape
  ring

theorem nativeAreaTrial_integral_identity (S:Space) (T:GlobalTwist S)
    {x:ℝ}(hx:x=0∨x=Real.pi) {c:ℝ}(hc:0≤c):
    horizonGraphIndex S x (nativeAreaTrial S x c)=
      2*(1-S.Λ*horizonAreaScale S x+c*(1-S.Λ*horizonAreaScale S x/3))-
      ∫ y in (0:ℝ)..Real.pi,nativeTrialCost S x c y:=by
  have hxc:x∈Icc 0 Real.pi:=by rcases hx with h|h <;> simp [h,Real.pi_pos.le]
  rw [horizonGraphIndex_eq_nativeJacobi S T hx (nativeAreaTrial_smooth S x hc)]
  have E:=nativeAreaTrial_density S x hc
  have Hc:=nativeJacobiDensity_continuous S x (nativeAreaTrial_smooth S x hc)
  have Cc:=nativeTrialCost_continuous S x hc
  have PC:Continuous (nativeTrialPrimitive S x c):=
    continuous_iff_continuousAt.mpr (fun y=>(nativeTrialPrimitive_rate S x c y).continuousAt)
  have Pd:Continuous (deriv (nativeTrialPrimitive S x c)):=by
    rw [show deriv (nativeTrialPrimitive S x c)=fun y=>
        nativeHorizonJacobiDensity S x (nativeAreaTrial S x c) y+nativeTrialCost S x c y from
      funext fun y=>by linarith only [E y] ]
    exact Hc.add Cc
  have FTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    PC.continuousOn (fun y _=>(nativeTrialPrimitive_rate S x c y).differentiableAt.hasDerivAt)
    (Pd.intervalIntegrable _ _)
  simp only [E]
  rw [intervalIntegral.integral_sub (Pd.intervalIntegrable _ _) (Cc.intervalIntegrable _ _),FTC]
  unfold nativeTrialPrimitive
  rw [(forwardAreaCoordinate_endpoints S x).1,(forwardAreaCoordinate_endpoints S x).2,
    (horizonAxialSlope_endpoints S hxc).1,(horizonAxialSlope_endpoints S hxc).2,
    (forwardAxialSquare_endpoints S x).1,(forwardAxialSquare_endpoints S x).2]
  simp [StableAreaTest.shape]
  ring

private theorem nativeTrialCost_lower (S:Space) (T:GlobalTwist S) (x:ℝ)
    {c:ℝ}(hc:0≤c){y:ℝ}(hy:y∈Ioo 0 Real.pi):
    Real.sqrt c/horizonAreaScale S x*|orbD 1 T.Y (x,y)| ≤nativeTrialCost S x c y:=by
  let R:=horizonAreaScale S x
  let a:=shape c (forwardAreaCoordinate S x y)
  let V:=S.V (x,y)
  let W:=meridianDensity S (x,y)
  let Yd:=orbD 1 T.Y (x,y)
  have hR:0<R:=horizonAreaScale_pos S x
  have hV:0<V:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S (x,y))
  have hW:0<W:=mul_pos hV (Real.exp_pos _)
  have ha:0<a:=shape_pos hc _
  have hy0:Real.sin y≠0:=(Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  let A:=W/R*c*(V^2/R)/a
  let B:=a*horizonTwistDensity S x y
  have eqT:horizonTwistDensity S x y=W*(Yd/V^2)^2/(4*Real.exp (2*S.a (x,y))):=
    horizonTwistDensity_actual S T x y hy0
  have A0:0≤A:=by dsimp [A];positivity
  have B0:0≤B:=by rw [show B=a*horizonTwistDensity S x y from rfl,eqT]; positivity
  have P:4*A*B=(Real.sqrt c/R*|Yd|)^2:=by
    unfold A B
    rw [eqT,show Real.exp (2*S.a (x,y))=Real.exp (S.a (x,y))^2 by rw [two_mul,Real.exp_add,pow_two] ]
    simp only [mul_pow,div_pow,Real.sq_sqrt hc,sq_abs]
    have hw:W=V*Real.exp (S.a (x,y)):=rfl
    rw [hw]
    field_simp [hR.ne',ha.ne',hV.ne',Real.exp_ne_zero _]
  have l:0≤Real.sqrt c/R*|Yd|:=by positivity
  have G:(Real.sqrt c/R*|Yd|)^2≤(A+B)^2:=by
    nlinarith only [P,sq_nonneg (A-B)]
  have H:Real.sqrt c/R*|Yd|≤A+B:=(sq_le_sq₀ l (add_nonneg A0 B0)).1 G
  exact H

theorem nativeTrialCost_integral_lower (S:Space) (T:GlobalTwist S) (x:ℝ) {c:ℝ}(hc:0≤c):
    Real.sqrt c/horizonAreaScale S x*(8*|T.J|)≤
      ∫y in (0:ℝ)..Real.pi,nativeTrialCost S x c y:=by
  let f:=fun y=>Real.sqrt c/horizonAreaScale S x*|orbD 1 T.Y (x,y)|
  have Yc:Continuous (fun y=>orbD 1 T.Y (x,y)):=(orbD_smooth T.smooth 1).continuous.comp
    (continuous_const.prodMk continuous_id)
  have fc:Continuous f:=continuous_const.mul Yc.abs
  have gc:=nativeTrialCost_continuous S x hc
  have H:Ioo (0:ℝ) Real.pi⊆{y|f y≤nativeTrialCost S x c y}:=
    fun y hy=>nativeTrialCost_lower S T x hc hy
  have E:=closure_minimal H (isClosed_le fc gc)
  rw [closure_Ioo Real.pi_pos.ne] at E
  have I:=intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le (fc.intervalIntegrable _ _)
    (gc.intervalIntegrable _ _) (fun y hy=>E hy)
  change (∫ y in (0:ℝ)..Real.pi,Real.sqrt c/horizonAreaScale S x*|orbD 1 T.Y (x,y)|)≤_ at I
  rw [intervalIntegral.integral_const_mul] at I
  have FTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    (T.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun y _=>sliceY_hasDeriv T.smooth x y) (Yc.intervalIntegrable _ _)
  dsimp only [Function.comp_apply,id_eq] at FTC
  rw [T.axisRight,T.axisLeft] at FTC
  have Habs:=intervalIntegral.abs_integral_le_integral_abs (μ:=volume)
    (f:=fun y=>orbD 1 T.Y (x,y)) Real.pi_pos.le
  rw [FTC,show 4*T.J- -4*T.J=8*T.J by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤8)] at Habs
  exact (mul_le_mul_of_nonneg_left Habs (by positivity [horizonAreaScale_pos S x])).trans I


private theorem optimized_cost_root {R L J:ℝ}(hR:0<R)(hL:L<1)
    (H:∀c≥0,Real.sqrt c/R*(8*|J|)≤2*(1-L+c*(1-L/3))):
    |J|≤R/2*Real.sqrt ((1-L)*(1-L/3)):=by
  let c:=(1-L)/(1-L/3)
  have hd:0<1-L/3:=by linarith
  have hc:0<c:=div_pos (sub_pos.mpr hL) hd
  have heq:c*(1-L/3)=1-L:=div_mul_cancel₀ _ hd.ne'
  have hs:0<Real.sqrt c:=Real.sqrt_pos.2 hc
  have hsq:=Real.sq_sqrt hc.le
  have hprod:c*(1-L/3)^2=(1-L)*(1-L/3):=by
    calc _=(c*(1-L/3))*(1-L/3):=by ring
      _=_:=by rw [heq]
  have hroot:Real.sqrt ((1-L)*(1-L/3))=Real.sqrt c*(1-L/3):=by
    rw [←hprod,Real.sqrt_mul hc.le,Real.sqrt_sq_eq_abs,abs_of_pos hd]
  have hcost:=H c hc.le
  rw [heq] at hcost
  have hp:Real.sqrt c*(8*|J|)≤2*(1-L+(1-L))*R:=
    (div_le_iff₀ hR).1 (by convert hcost using 1;ring)
  have E:1-L=Real.sqrt c^2*(1-L/3):=by rw [hsq,heq]
  rw [E] at hp
  rw [hroot]
  by_contra! hn
  have h':=mul_lt_mul_of_pos_left hn hs
  nlinarith only [hp,h']

/-- The exact sharp area-spin bound on the smaller horizon. This uses
the fully native graph-area minimality, not a putative stability
assumption on a proxy metric. -/
theorem nativeMinimumHorizon_area_spin (S:Space) (T:GlobalTwist S) {x:ℝ}
    (hx:minimumHorizon S x)(hJ:T.J≠0):
    let R:=horizonAreaScale S x
    let L:=S.Λ*R
    L<1∧|T.J|≤R/2*Real.sqrt ((1-L)*(1-L/3)):=by
  dsimp only
  let R:=horizonAreaScale S x
  let L:=S.Λ*R
  have hR:0<R:=horizonAreaScale_pos S x
  have C (c:ℝ)(hc:0≤c):Real.sqrt c/R*(8*|T.J|)≤2*(1-L+c*(1-L/3)):=by
    have H:=horizonGraphIndex_nonneg S hx (nativeAreaTrial_smooth S x hc)
    rw [nativeAreaTrial_integral_identity S T hx.1 hc] at H
    have K:=nativeTrialCost_integral_lower S T x hc
    linarith only [H,K]
  have hL:L≤1:=by
    have hz:=C 0 le_rfl
    simp at hz
    linarith
  have hLt:L<1:=by
    by_contra! hn
    have eqL:L=1:=le_antisymm hL hn
    let u:=|T.J|/R
    have hu:0<u:=div_pos (abs_pos.mpr hJ) hR
    have he:|T.J|=u*R:=by dsimp [u];rw [div_mul_cancel₀ _ hR.ne']
    have K:=C (u^2) (sq_nonneg u)
    rw [Real.sqrt_sq hu.le,eqL,he] at K
    have A:u/R*(8*(u*R))=8*u^2:=by field_simp [hR.ne']
    rw [A] at K
    nlinarith only [K,sq_pos_of_pos hu]
  exact ⟨hLt,optimized_cost_root hR hLt C⟩

/-- The strict version needed for the cold-area gap. The precise strict
test assumption is the remaining input from the lapse-flow splitting
argument; ordinary minimality alone has not been substituted for it. -/
theorem nativeStrictHorizon_area_spin (S:Space) (T:GlobalTwist S) {x:ℝ}
    (hx:x=0∨x=Real.pi)
    (hstrict:∀c≥0,0<horizonGraphIndex S x (nativeAreaTrial S x c)):
    let R:=horizonAreaScale S x
    let L:=S.Λ*R
    L<1∧|T.J|<R/2*Real.sqrt ((1-L)*(1-L/3)):=by
  dsimp only
  let R:=horizonAreaScale S x
  let L:=S.Λ*R
  have hR:0<R:=horizonAreaScale_pos S x
  have C (c:ℝ)(hc:0≤c):Real.sqrt c/R*(8*|T.J|)<2*(1-L+c*(1-L/3)):=by
    have H:=hstrict c hc
    rw [nativeAreaTrial_integral_identity S T hx hc] at H
    have K:=nativeTrialCost_integral_lower S T x hc
    linarith only [H,K]
  have hL:L<1:=by
    have hz:=C 0 le_rfl
    simp at hz
    linarith
  refine ⟨hL,?_⟩
  let c:=(1-L)/(1-L/3)
  have hd:0<1-L/3:=by linarith
  have hc:0<c:=div_pos (sub_pos.mpr hL) hd
  have heq:c*(1-L/3)=1-L:=div_mul_cancel₀ _ hd.ne'
  have hs:0<Real.sqrt c:=Real.sqrt_pos.2 hc
  have hsq:=Real.sq_sqrt hc.le
  have hprod:c*(1-L/3)^2=(1-L)*(1-L/3):=by
    calc _=(c*(1-L/3))*(1-L/3):=by ring
      _=_:=by rw [heq]
  have hroot:Real.sqrt ((1-L)*(1-L/3))=Real.sqrt c*(1-L/3):=by
    rw [←hprod,Real.sqrt_mul hc.le,Real.sqrt_sq_eq_abs,abs_of_pos hd]
  have hcost:=C c hc.le
  rw [heq] at hcost
  have hp:Real.sqrt c*(8*|T.J|)<2*(1-L+(1-L))*R:=
    (div_lt_iff₀ hR).1 (by convert hcost using 1;ring)
  have E:1-L=Real.sqrt c^2*(1-L/3):=by rw [hsq,heq]
  rw [E] at hp
  change |T.J|<R/2*Real.sqrt ((1-L)*(1-L/3))
  rw [hroot]
  by_contra! hn
  have h':=mul_le_mul_of_nonneg_left hn hs.le
  nlinarith only [hp,h']

end TruthMines.Results.KerrDeSitterUniqueness

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingBoundaryJets
public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeBulkIdentity
import Mathlib.Tactic

/-! # Actual normal Jacobi trace after the two-ended conformal gauge

The differentiated moving-horizon condition combines with the
physical Cauchy–Riemann equations. Multiplication by the true
meridian density eliminates the polar logarithm, yielding the
full native Jacobi residual, including the regular endpoint values.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem native_meridian_y_rate (S:Space)(Q:GlobalTwist S)(x y:ℝ):
    HasDerivAt (fun t=>meridianDensity S (x,t))
      (Real.cos y*Real.exp ((nativeRegularFields S Q).a (x,y)+(nativeRegularFields S Q).b (x,y))+
        meridianDensity S (x,y)*(d S.μ 1 (nativeRegularFields S Q).a (x,y)+
          d S.μ 1 (nativeRegularFields S Q).b (x,y))) y:=by
  let F:=nativeRegularFields S Q
  have da:HasDerivAt (fun t=>F.a (x,t)) (d S.μ 1 F.a (x,y)) y:=sliceY_hasDeriv F.a_smooth x y
  have db:HasDerivAt (fun t=>F.b (x,t)) (d S.μ 1 F.b (x,y)) y:=sliceY_hasDeriv F.b_smooth x y
  have H:=(Real.hasDerivAt_sin y).mul ((da.add db).exp)
  rw [show (fun t=>meridianDensity S (x,t))=fun t=>Real.sin t*Real.exp (F.a (x,t)+F.b (x,t)) by
    funext t;exact native_meridian_sine_exp S Q (x,t)]
  convert H using 1
  rw [native_meridian_sine_exp S Q (x,y)]
  simp only [Pi.add_apply]
  dsimp [F]
  ring

theorem nativeGaugeS_normal_weighted (S:Space)(Q:GlobalTwist S)(G:ConformalGauge)(P:PolarGaugeFactor G)
    (hcr:GaugeCR S.μ G closedOrbitRect2){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo (0:ℝ) Real.pi):
    meridianDensity S (x,y)*d S.μ 0 (regularGaugeS S.μ (nativeRegularFields S Q) G P) (x,y)=
      graphJacobiResidual S x (fun t=>G.u (x,t)) y:=by
  let F:=nativeRegularFields S Q
  let μ:=S.μ
  let q0:=fun q=>F.a q+F.b q
  let W:=fun t=>meridianDensity S (x,t)
  let U:=fun t=>G.u (x,t)
  have q0s:ContDiff ℝ ∞ q0:=F.a_smooth.add F.b_smooth
  have p0:(x,y)∈closedOrbitRect2:=⟨by rcases hx with H|H <;> simp [H,Real.pi_pos.le],Ioo_subset_Icc_self hy⟩
  have GCRext:GaugeCR μ G Exterior:=fun p hp=>hcr p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have lap0:laplacian μ G.u (x,y)=0:=by
    have C (i:Fin 2):Continuous (d μ i (d μ i G.u)):=
      (regularVariation_d_smooth μ i (regularVariation_d_smooth μ i G.us)).continuous
    have dc:Continuous (laplacian μ G.u):=by
      unfold laplacian divergence
      simp only [Fin.sum_univ_two]
      exact (C 0).add (C 1)
    exact continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos dc.continuousOn
      continuous_const.continuousOn (fun q hq=>(gauge_harmonic μ G (isOpen_Ioo.prod isOpen_Ioo) GCRext hq).1)
      (x,y) p0
  have zx:∀t,d μ 0 q0 (x,t)=0:=by
    intro t
    obtain ⟨a0,b0,_⟩:=native_horizon_regular_x_zero S Q (x:=x) (y:=t) hx
    unfold q0
    rw [d_sumTwo μ 0 (F.a_smooth.differentiable (by simp) (x,t)) (F.b_smooth.differentiable (by simp) (x,t))]
    rw [a0,b0,add_zero]
  have zxy:d μ 1 (d μ 0 q0) (x,y)=0:=by
    have D:=sliceY_hasDeriv (regularVariation_d_smooth μ 0 q0s) x y
    rw [show (fun t=>d μ 0 q0 (x,t))=fun _=>0 from funext zx] at D
    exact D.unique (hasDerivAt_const y (0:ℝ))
  have EE:regularGaugeS μ F G P=fun q=>gaugeDrift μ G q0 q+Real.cos q.2*P.h q+gaugeDilation μ G q:=by
    funext q
    unfold regularGaugeS regularGaugeP gaugeDrift q0
    rw [d_sumTwo μ 0 (F.a_smooth.differentiable (by simp) q) (F.b_smooth.differentiable (by simp) q),
      d_sumTwo μ 1 (F.a_smooth.differentiable (by simp) q) (F.b_smooth.differentiable (by simp) q)]
    ring
  have cs:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.cos q.2):=Real.contDiff_cos.comp contDiff_snd
  have dcos:d μ 0 (fun q:OrbitPlane=>Real.cos q.2) (x,y)=0:=by
    rw [d0]
    change μ⁻¹*orbD 0 (fun q:OrbitPlane=>Real.cos q.2) (x,y)=0
    rw [show orbD 0 (fun q:OrbitPlane=>Real.cos q.2) (x,y)=0 from cosineCoord_first 1 0 (x,y),mul_zero]
  have deta:d μ 0 G.η (x,y)=Real.sin y*d μ 0 P.h (x,y):=by
    have si:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2):=Real.contDiff_sin.comp contDiff_snd
    rw [show G.η=fun q=>Real.sin q.2*P.h q from funext P.factor,
      d_product μ 0 (f:=fun q=>Real.sin q.2) (g:=P.h)
        (si.differentiable (by simp) (x,y)) (P.smooth.differentiable (by simp) (x,y)),d0]
    have D:dxConformal (fun p:OrbitPlane=>Real.sin p.2) (x,y)=0:=sineCoord_first 1 0 (x,y)
    rw [D,mul_zero,zero_mul,zero_add]
  have Dα: d μ 0 (gaugeDilation μ G) (x,y)= -d μ 1 (d μ 1 G.u) (x,y):=by
    unfold laplacian divergence at lap0
    simp only [Fin.sum_univ_two] at lap0
    unfold gaugeDilation
    linarith
  have cr:d μ 0 G.η (x,y)= -d μ 1 G.u (x,y):=by
    have H:=(hcr (x,y) p0).2
    linarith
  have DS:d μ 0 (regularGaugeS μ F G P) (x,y)=
      G.u (x,y)*d μ 0 (d μ 0 q0) (x,y)+
      d μ 0 G.η (x,y)*d μ 1 q0 (x,y)+Real.cos y*d μ 0 P.h (x,y)-
      d μ 1 (d μ 1 G.u) (x,y):=by
    rw [EE,d_sumTwo μ 0 (f:=fun q=>gaugeDrift μ G q0 q+Real.cos q.2*P.h q)
      (g:=gaugeDilation μ G) (((gaugeDrift_smoothAt μ G q0s.contDiffAt).differentiableAt (by simp)).add
        ((cs.mul P.smooth).differentiable (by simp) (x,y)))
      ((regularVariation_d_smooth μ 0 G.us).differentiable (by simp) (x,y)),
      d_sumTwo μ 0 (f:=gaugeDrift μ G q0) (g:=fun q=>Real.cos q.2*P.h q)
        ((gaugeDrift_smoothAt μ G q0s.contDiffAt).differentiableAt (by simp))
        ((cs.mul P.smooth).differentiable (by simp) (x,y)),
      gaugeDrift_d_commute μ G 0 q0s.contDiffAt,d_product μ 0 (f:=fun q=>Real.cos q.2) (g:=P.h)
        (cs.differentiable (by simp) (x,y)) (P.smooth.differentiable (by simp) (x,y)),Dα,dcos]
    unfold gaugeDrift
    rw [zx y,zxy]
    ring
  have hdens:W y*d μ 0 (d μ 0 q0) (x,y)=graphJacobiPotential S x y:=
    nativeTranslationS_jacobi S Q hx hy
  have dw:deriv W y=Real.cos y*Real.exp (q0 (x,y))+W y*d μ 1 q0 (x,y):=by
    have H:=(native_meridian_y_rate S Q x y).deriv
    change deriv W y=_ at H
    rw [H]
    unfold q0
    rw [d_sumTwo μ 1 (F.a_smooth.differentiable (by simp) (x,y)) (F.b_smooth.differentiable (by simp) (x,y))]
  have sinfact:W y=Real.sin y*Real.exp (q0 (x,y)):=native_meridian_sine_exp S Q (x,y)
  have WU: W y*(d μ 0 G.η (x,y)*d μ 1 q0 (x,y)+Real.cos y*d μ 0 P.h (x,y))=
      d μ 0 G.η (x,y)*deriv W y:=by
    rw [dw,deta,sinfact]
    ring
  have Us:ContDiff ℝ ∞ U:=G.us.comp (contDiff_const.prodMk contDiff_id)
  have Ws:ContDiff ℝ ∞ W:=(meridianDensity_smooth S).comp (contDiff_const.prodMk contDiff_id)
  have U1(t:ℝ):deriv U t=d μ 1 G.u (x,t):=(sliceY_hasDeriv G.us x t).deriv
  have U2:deriv (deriv U) y=d μ 1 (d μ 1 G.u) (x,y):=by
    rw [funext U1]
    exact (sliceY_hasDeriv (regularVariation_d_smooth μ 1 G.us) x y).deriv
  have DJ:deriv (fun t=>W t*deriv U t) y=deriv W y*deriv U y+W y*deriv (deriv U) y:=
    (((Ws.differentiable (by simp) y).hasDerivAt).mul
      (((contDiff_infty_iff_deriv.mp Us).2.differentiable (by simp) y).hasDerivAt)).deriv
  change W y*d μ 0 (regularGaugeS μ F G P) (x,y)=
    graphJacobiPotential S x y*U y-deriv (fun t=>W t*deriv U t) y
  rw [DS,DJ,U1,U2]
  calc _=G.u (x,y)*(W y*d μ 0 (d μ 0 q0) (x,y))+
      W y*(d μ 0 G.η (x,y)*d μ 1 q0 (x,y)+Real.cos y*d μ 0 P.h (x,y))-
      W y*d μ 1 (d μ 1 G.u) (x,y):=by ring
    _=_:=by rw [hdens,WU,cr];unfold U;ring

theorem graphJacobiResidual_shift_scale (S:Space)(x c a:ℝ){U:ℝ→ℝ}(Us:ContDiff ℝ ∞ U)(y:ℝ):
    graphJacobiResidual S x (fun t=>a*(U t+c)) y=
      a*(graphJacobiResidual S x U y+c*graphJacobiPotential S x y):=by
  have D(t:ℝ):deriv (fun q=>a*(U q+c)) t=a*deriv U t:=
    (((Us.differentiable (by simp) t).hasDerivAt.add_const c).const_mul a).deriv
  unfold graphJacobiResidual
  simp_rw [D]
  have H:(fun t=>graphJacobiWeight S x t*(a*deriv U t))=fun t=>a*(graphJacobiWeight S x t*deriv U t):=by
    funext t
    ring
  rw [H]
  have dh:=(((graphJacobiWeight_smooth S x).mul (contDiff_infty_iff_deriv.mp Us).2).differentiable
      (by simp) y).hasDerivAt.const_mul a
  rw [dh.deriv]
  ring

def gaugeHorizonDisplacement (S:Space)(F:JointRegularFamily)(G:ConformalGauge)(t x y:ℝ):ℝ:=
  Real.cos x*(G.u (x,y)+F.movingShift S.μ t x)

theorem nativeGauge_trace (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily)(G:ConformalGauge)
    (P:PolarGaugeFactor G){t:ℝ}(hn:F.AtNative S Q t)(hrefl:F.ReflectedFamily)
    (hcr:GaugeCR S.μ G closedOrbitRect2){x:ℝ}(hx:x=0∨x=Real.pi)
    (hη:∀y,HasDerivAt (fun z=>meridianDensity S (x,z)*G.η (x,z))
      (-(meridianDensity S (x,y)*(F.regularVariation t).s (x,y))) y):
    HorizonGaugeTrace S ((F.regularVariation t).add (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J))
      x (gaugeHorizonDisplacement S F G t x):=by
  let L:=F.regularVariation t
  let Lg:=regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J
  let R:=L.add Lg
  let D:=gaugeHorizonDisplacement S F G t x
  have Ds:ContDiff ℝ ∞ D:=contDiff_const.mul ((G.us.comp (contDiff_const.prodMk contDiff_id)).add contDiff_const)
  refine ⟨Ds,nativeGauge_horizon_s_zero S Q G P L hcr hx hη,?_,?_⟩
  · intro y hy
    change R.v (x,y)=surfaceGravityProfile S (x,0)*meridianDensity S (x,y)*D y
    rw [RegularVariation.add_v]
    change (F.regularVariation t).v (x,y)+(regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J).v (x,y)=_
    rw [F.moving_radius_horizon_value S Q hn hx hy,
      nativeGauge_radius_value S Q G P hx hy]
    unfold D gaugeHorizonDisplacement
    ring
  · have C:EqOn (fun y=>meridianDensity S (x,y)*d S.μ 0 R.s (x,y))
      (fun y=>Real.cos x*graphJacobiResidual S x D y) (Ioo (0:ℝ) Real.pi):=by
      intro y hy
      change meridianDensity S (x,y)*d S.μ 0 (fun q=>L.s q+Lg.s q) (x,y)=_
      rw [d_sumTwo S.μ 0 (L.s_smooth.differentiable (by simp) (x,y)) (Lg.s_smooth.differentiable (by simp) (x,y)),mul_add]
      change meridianDensity S (x,y)*d S.μ 0 (F.regularVariation t).s (x,y)+
        meridianDensity S (x,y)*d S.μ 0 (regularGaugeS S.μ (nativeRegularFields S Q) G P) (x,y)=_
      rw [F.moving_s_normal_weighted S Q hn hrefl hx hy,nativeGaugeS_normal_weighted S Q G P hcr hx hy]
      unfold D gaugeHorizonDisplacement
      dsimp only
      rw [graphJacobiResidual_shift_scale S x (F.movingShift S.μ t x) (Real.cos x)
        (U:=fun z=>G.u (x,z)) (G.us.comp (contDiff_const.prodMk contDiff_id)) y]
      rcases hx with H|H <;> simp [H] <;> ring
    have fc:Continuous (fun y=>meridianDensity S (x,y)*d S.μ 0 R.s (x,y)):=
      ((meridianDensity_smooth S).mul (regularVariation_d_smooth S.μ 0 R.s_smooth) |>.comp
        (contDiff_const.prodMk contDiff_id)).continuous
    have gc:Continuous (fun y=>Real.cos x*graphJacobiResidual S x D y):=
      continuous_const.mul (graphJacobiResidual_smooth S x Ds).continuous
    have H:=C.closure fc gc
    rw [closure_Ioo Real.pi_pos.ne] at H
    exact H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

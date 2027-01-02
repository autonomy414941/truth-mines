/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeConformalGaugeVariation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeBoundaryData
public import TruthMines.Results.KerrDeSitterUniqueness.RegularVariationLinearity
import Mathlib.Tactic

/-! # Actual conformal variation of the axes and horizon values

The polar sine factor cancels the infinitesimal dilation on a
strut-free axis. At a horizon the variation of the true area
density is exactly the derivative of the weighted tangential
displacement. The normal value of the Einstein radius is the
physical inward displacement times surface gravity and density.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeGauge_axis_preserves (S:Space)(Q:GlobalTwist S)(G:ConformalGauge)(P:PolarGaugeFactor G)
    (hcr:GaugeCR S.μ G closedOrbitRect2){x y:ℝ}(hx:x∈Icc (0:ℝ) Real.pi)
    (hy:y=0∨y=Real.pi):
    let L:=regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J
    L.s (x,y)=2*L.P (x,y):=by
  let F:=nativeRegularFields S Q
  have sine0:Real.sin y=0:=by rcases hy with h|h <;> simp [h]
  have eta0:G.η (x,y)=0:=by rw [P.factor (x,y),sine0,zero_mul]
  have de:d S.μ 1 G.η (x,y)=Real.cos y*P.h (x,y):=by
    rw [show G.η=fun q=>Real.sin q.2*P.h q from funext P.factor]
    have SI:ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2):=Real.contDiff_sin.comp contDiff_snd
    rw [d_product S.μ 1 (f:=fun p=>Real.sin p.2) (g:=P.h)
      (SI.differentiable (by simp) (x,y)) (P.smooth.differentiable (by simp) (x,y)),d1]
    rw [show dyConformal (fun p:OrbitPlane=>Real.sin p.2) (x,y)=Real.cos y from sineCoord_first 1 1 (x,y),
      sine0,zero_mul,add_zero]
  have da:∀t∈Ioo (0:ℝ) Real.pi,d S.μ 0 F.b (t,y)=d S.μ 0 F.a (t,y):=by
    intro t ht
    have H:=native_axis_translationS_eq S Q ht hy
    change d S.μ 0 (fun q=>F.a q+F.b q) (t,y)=2*d S.μ 0 F.a (t,y) at H
    rw [d_sumTwo S.μ 0 (F.a_smooth.differentiable (by simp) (t,y)) (F.b_smooth.differentiable (by simp) (t,y))] at H
    linarith
  have EE:EqOn (fun t=>d S.μ 0 F.b (t,y)) (fun t=>d S.μ 0 F.a (t,y)) (Ioo (0:ℝ) Real.pi):=da
  have EC:=EE.closure ((regularVariation_d_smooth S.μ 0 F.b_smooth).continuous.comp (continuous_id.prodMk continuous_const))
    ((regularVariation_d_smooth S.μ 0 F.a_smooth).continuous.comp (continuous_id.prodMk continuous_const))
  rw [closure_Ioo Real.pi_pos.ne] at EC
  have hy':y∈Icc (0:ℝ) Real.pi:=by rcases hy with H|H <;> simp [H,Real.pi_pos.le]
  have Hcr: d S.μ 0 G.u (x,y)=d S.μ 1 G.η (x,y):=(hcr (x,y) ⟨hx,hy'⟩).1
  change regularGaugeS S.μ F G P (x,y)=2*regularGaugeP S.μ F G P (x,y)
  unfold regularGaugeS regularGaugeP gaugeDrift gaugeDilation
  have E:d S.μ 0 F.b (x,y)=d S.μ 0 F.a (x,y):=EC hx
  rw [eta0,Hcr,de,E]
  ring

theorem native_horizon_regular_x_zero (S:Space)(Q:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi):
    let F:=nativeRegularFields S Q
    d S.μ 0 F.a (x,y)=0∧d S.μ 0 F.b (x,y)=0∧d S.μ 0 F.W (x,y)=0:=by
  let F:=nativeRegularFields S Q
  have z:Real.sin x=0:=by rcases hx with h|h <;> simp [h]
  refine ⟨?_,?_,?_⟩
  · rw [d0];change S.μ⁻¹*orbD 0 F.a (x,y)=0
    rw [reflected_derivativeX_zero F.a_smooth F.a_reflected z,mul_zero]
  · rw [d0];change S.μ⁻¹*orbD 0 F.b (x,y)=0
    rw [reflected_derivativeX_zero F.b_smooth F.b_reflected z,mul_zero]
  · rw [d0];change S.μ⁻¹*orbD 0 F.W (x,y)=0
    rw [reflected_derivativeX_zero F.W_smooth F.W_reflected z,mul_zero]

theorem native_meridian_sine_exp (S:Space)(Q:GlobalTwist S)(p:OrbitPlane):
    meridianDensity S p=Real.sin p.2*Real.exp ((nativeRegularFields S Q).a p+(nativeRegularFields S Q).b p):=by
  have E:Real.exp ((nativeRegularFields S Q).a p)=S.v₀ p:=Real.exp_log (vProfile_pos S p)
  unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [Real.exp_add,E]
  change Real.sin p.2*S.v₀ p*Real.exp (S.a p)=Real.sin p.2*(S.v₀ p*Real.exp (S.a p))
  ring

theorem nativeGauge_area_density_derivative (S:Space)(Q:GlobalTwist S)(G:ConformalGauge)(P:PolarGaugeFactor G)
    (hcr:GaugeCR S.μ G closedOrbitRect2){x y:ℝ}(hx:x=0∨x=Real.pi)
    (hy:y∈Icc (0:ℝ) Real.pi):
    HasDerivAt (fun t=>meridianDensity S (x,t)*G.η (x,t))
      (meridianDensity S (x,y)*regularGaugeS S.μ (nativeRegularFields S Q) G P (x,y)) y:=by
  let F:=nativeRegularFields S Q
  have hx':x∈Icc (0:ℝ) Real.pi:=by rcases hx with H|H <;> simp [H,Real.pi_pos.le]
  have hc: d S.μ 0 G.u (x,y)=d S.μ 1 G.η (x,y):=(hcr (x,y) ⟨hx',hy⟩).1
  obtain ⟨a0,b0,_⟩:=native_horizon_regular_x_zero S Q (x:=x) (y:=y) hx
  have da:HasDerivAt (fun t=>F.a (x,t)) (d S.μ 1 F.a (x,y)) y:=sliceY_hasDeriv F.a_smooth x y
  have db:HasDerivAt (fun t=>F.b (x,t)) (d S.μ 1 F.b (x,y)) y:=sliceY_hasDeriv F.b_smooth x y
  have E:=((Real.hasDerivAt_sin y).mul ((da.add db).exp)).mul (sliceY_hasDeriv G.ηs x y)
  have K:(fun t=>meridianDensity S (x,t)*G.η (x,t))=
      (fun t=>Real.sin t*Real.exp (F.a (x,t)+F.b (x,t))*G.η (x,t)):=by
    funext t
    rw [native_meridian_sine_exp S Q (x,t)]
  rw [K]
  convert E using 1
  change meridianDensity S (x,y)*regularGaugeS S.μ F G P (x,y)=_
  rw [native_meridian_sine_exp S Q (x,y)]
  unfold regularGaugeS regularGaugeP gaugeDrift gaugeDilation
  change Real.sin y*Real.exp (F.a (x,y)+F.b (x,y))*_=
    (Real.cos y*Real.exp (F.a (x,y)+F.b (x,y))+
      Real.sin y*(Real.exp (F.a (x,y)+F.b (x,y))*(d S.μ 1 F.a (x,y)+d S.μ 1 F.b (x,y))))*
      G.η (x,y)+Real.sin y*Real.exp (F.a (x,y)+F.b (x,y))*d S.μ 1 G.η (x,y)
  rw [a0,b0,hc,P.factor (x,y)]
  ring

theorem nativeGauge_horizon_s_zero (S:Space)(Q:GlobalTwist S)(G:ConformalGauge)(P:PolarGaugeFactor G)
    (L:RegularVariation)(hcr:GaugeCR S.μ G closedOrbitRect2){x:ℝ}(hx:x=0∨x=Real.pi)
    (hη:∀y,HasDerivAt (fun t=>meridianDensity S (x,t)*G.η (x,t))
      (-(meridianDensity S (x,y)*L.s (x,y))) y):
    ∀y∈Icc (0:ℝ) Real.pi,(L.add (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J)).s (x,y)=0:=by
  let F:=nativeRegularFields S Q
  let Lg:=regularGaugeVariation S.μ F G P Q.J
  let R:=L.add Lg
  have E:EqOn (fun y=>R.s (x,y)) (fun _=>0) (Ioo (0:ℝ) Real.pi):=by
    intro y hy
    have H:meridianDensity S (x,y)*Lg.s (x,y)= -(meridianDensity S (x,y)*L.s (x,y)):=
      (nativeGauge_area_density_derivative S Q G P hcr hx (Ioo_subset_Icc_self hy)).unique (hη y)
    have pos:0<meridianDensity S (x,y):=by
      unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
      exact mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)) (Real.exp_pos _)
    change L.s (x,y)+Lg.s (x,y)=0
    apply (mul_eq_zero.mp (show meridianDensity S (x,y)*(L.s (x,y)+Lg.s (x,y))=0 by
      rw [mul_add,H];ring)).resolve_left pos.ne'
  have C:=E.closure (R.s_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at C
  exact C

theorem nativeGauge_radius_value (S:Space)(Q:GlobalTwist S)(G:ConformalGauge)(P:PolarGaugeFactor G)
    {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Icc (0:ℝ) Real.pi):
    (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J).v (x,y)=
      G.u (x,y)*Real.cos x*surfaceGravityProfile S (x,0)*meridianDensity S (x,y):=by
  let F:=nativeRegularFields S Q
  have sine0:Real.sin x=0:=by rcases hx with H|H <;> simp [H]
  have dρ1:d S.μ 1 F.rho (x,y)=0:=by
    have E:(fun t=>F.rho (x,t))=fun _=>0:=by funext t;simp [RegularTrialFields.rho,RegularTrialFields.H,sine0]
    have H:=sliceY_hasDeriv F.rho_smooth x y
    rw [E] at H
    exact H.unique (hasDerivAt_const y (0:ℝ))
  have dρ0:=nativeTranslationV_horizon S Q hx hy
  change d S.μ 0 F.rho (x,y)=_ at dρ0
  rw [regularGaugeV_eq S.μ F G P S.Λ Q.J]
  change G.u (x,y)*d S.μ 0 F.rho (x,y)+G.η (x,y)*d S.μ 1 F.rho (x,y)=_
  rw [dρ1,mul_zero,add_zero,dρ0]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicGaugeTrivial
import Mathlib.Tactic

/-! # Infinitesimal injectivity modulo time rescaling

The actual raw regular fields have zero rates except for an additive
constant in the logarithmic radius. This is then removed by the
unweighted rectangle integral normalization of that field.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem regularGauge_zero_values (S:Space)(Q:GlobalTwist S)(G:ConformalGauge)(P:PolarGaugeFactor G)
    (hzero:∀p∈closedOrbitRect2,G.u p=0∧G.η p=0):
    let M:=regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J
    (∀p∈Exterior,M.P p=0∧M.Z p=0∧M.s p=0)∧(∀p∈closedOrbitRect2,M.v p=0):=by
  let F:=nativeRegularFields S Q
  let M:=regularGaugeVariation S.μ F G P Q.J
  refine ⟨?_,?_⟩
  · intro p hp
    have H:=hzero p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    have E:G.u=ᶠ[𝓝 p] fun _=>0:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
      exact (hzero q ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩).1
    have D:d S.μ 0 G.u p=0:=by
      rw [d_local_eq S.μ 0 E]
      simp [d,TruthMines.Core.Geometry.Lorentzian.Ernst.directional_const]
    change regularGaugeP S.μ F G P p=0∧regularGaugeZ S.μ F G Q.J p=0∧regularGaugeS S.μ F G P p=0
    rw [regularGaugeP_eq S.μ F G P S.Λ Q.J hp,regularGaugeZ_eq S.μ F G S.Λ Q.J hp,
      regularGaugeS_eq S.μ F G P S.Λ Q.J hp]
    simp [gaugeP,gaugeZ,gaugeS,gaugeDrift,gaugeDilation,H.1,H.2,D]
  · intro p hp
    have H:=hzero p hp
    change M.v p=0
    rw [regularGaugeV_eq S.μ F G P S.Λ Q.J p]
    simp [gaugeV,gaugeDrift,H.1,H.2]

theorem JointRegularFamily.rawRates_of_gaugeZero (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily){t:ℝ}
    (h:F.AtNative S Q t)(hscale:deriv F.scale t=0)
    (hv:∃c:ℝ,∀p∈closedOrbitRect2,(F.regularVariation t).v p=c*(nativeRegularFields S Q).rho p)
    (hV:∀p∈Exterior,(F.regularVariation t).P p=0∧(F.regularVariation t).Z p=0∧(F.regularVariation t).s p=0):
    ∃c:ℝ,∀p∈closedOrbitRect2,parameterRate F.r t p=c∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  obtain ⟨c,hc⟩:=hv
  have rates {f:JointPoint→ℝ}(fs:ContDiff ℝ ∞ f)(p:OrbitPlane):
      parameterRate (f∘F.movingCoordinate) t p=parameterRate f t p:=by
    rw [F.movingRate_eq S.μ S.μ_pos.ne' fs h.scale_one]
    simp [JointRegularFamily.movingShift,hscale]
  have O:∀p∈Exterior,parameterRate F.r t p=c∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
    intro p hp
    have hsx:=Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
    have hsy:=Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
    have H:=hV p hp
    change parameterRate F.A t p=0∧
      (1/2:ℝ)*Real.exp (-2*F.A (t,p))*(Real.sin p.2)^2*parameterRate F.Wm t p=0∧
      parameterRate F.A t p+parameterRate F.C t p=0 at H
    have a0:parameterRate F.a t p=0:=(rates F.a_smooth p).symm.trans H.1
    have w0:parameterRate F.Wm t p=0:=(mul_eq_zero.mp H.2.1).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) (pow_ne_zero 2 hsy.ne'))
    have c0:parameterRate F.C t p=0:=by linarith [H.1,H.2.2]
    have b0:parameterRate F.b t p=0:=(rates F.b_smooth p).symm.trans c0
    have w1:parameterRate F.W t p=0:=(rates F.W_smooth p).symm.trans w0
    have S0:HasDerivAt (fun s=>F.scale s*p.1) 0 t:=by
      simpa [hscale] using ((F.scale_smooth.differentiable (by simp) t).hasDerivAt.mul_const p.1)
    have H0:= ((Real.hasDerivAt_sin (F.scale t*p.1)).comp t S0).mul
      ((jointSlice_time_rate (F.R_smooth.differentiable (by simp) (t,p))).exp)
    have H1:=jointSlice_time_rate (F.radialFactor_smooth.differentiable (by simp) (t,p))
    change HasDerivAt (fun s=>Real.sin (F.scale s*p.1)*Real.exp (F.R (s,p))) _ t at H1
    have rate:=H1.unique H0
    simp only [Function.comp_apply] at rate
    rw [h.scale_one,one_mul,(F.atNative_scaled S Q h p).1] at rate
    have V:=hc p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    change Real.sin p.2*parameterRate F.radialFactor t p=
      c*(Real.sin p.2*(Real.sin p.1*Real.exp ((nativeRegularFields S Q).r p))) at V
    rw [rate] at V
    have rr:parameterRate F.R t p=c:=by
      have E:Real.sin p.2*Real.sin p.1*Real.exp ((nativeRegularFields S Q).r p)*
          (parameterRate F.R t p-c)=0:=by linear_combination V
      exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
        (mul_ne_zero (mul_ne_zero hsy.ne' hsx.ne') (Real.exp_ne_zero _)))
    exact ⟨(rates F.r_smooth p).symm.trans rr,a0,b0,w1⟩
  refine ⟨c,fun p hp=>⟨?_,?_,?_,?_⟩⟩
  · exact continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      (JointRegularFamily.parameterRate_globalSmooth F.r_smooth t).continuous.continuousOn
      continuous_const.continuousOn (fun q hq=>(O q hq).1) p hp
  · exact continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      (JointRegularFamily.parameterRate_globalSmooth F.a_smooth t).continuous.continuousOn
      continuous_const.continuousOn (fun q hq=>(O q hq).2.1) p hp
  · exact continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      (JointRegularFamily.parameterRate_globalSmooth F.b_smooth t).continuous.continuousOn
      continuous_const.continuousOn (fun q hq=>(O q hq).2.2.1) p hp
  · exact continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      (JointRegularFamily.parameterRate_globalSmooth F.W_smooth t).continuous.continuousOn
      continuous_const.continuousOn (fun q hq=>(O q hq).2.2.2) p hp

theorem nativeHarmonicGauge_raw_kernel_all (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily){t:ℝ}
    (hbase:F.AtNative S Q t)(hrefl:F.ReflectedFamily)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hEq:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y))
    (hArea:horizonAreaDifferential S (F.regularVariation t) 0=0):
    deriv F.scale t=0∧∃c:ℝ,∀p∈closedOrbitRect2,parameterRate F.r t p=c∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  obtain ⟨G,P,hCR,hη,hu,H,V⟩:=nativeHarmonicGauge_kernel_all S Q F hbase hrefl hidx hy0 hyπ hEq hAxis hArea
  obtain ⟨c0,hzero⟩:=harmonicGauge_trivial S.μ S.μ_pos G hCR hη hu
  have S0:deriv F.scale t=0:=by
    unfold JointRegularFamily.movingShift at c0
    have E:S.μ*Real.pi*deriv F.scale t=0:=neg_eq_zero.mp c0
    exact (mul_eq_zero.mp E).resolve_left (mul_ne_zero S.μ_pos.ne' Real.pi_ne_zero)
  obtain ⟨A,B⟩:=regularGauge_zero_values S Q G P hzero
  refine ⟨S0,F.rawRates_of_gaugeZero S Q hbase S0 ?_ ?_⟩
  · obtain ⟨c,hc⟩:=V
    refine ⟨c,fun p hp=>?_⟩
    have E:=hc p hp
    rw [RegularVariation.add_v] at E
    change (F.regularVariation t).v p+
      (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J).v p=_ at E
    rwa [B p hp,add_zero] at E
  · intro p hp
    have E:=H p hp
    have Z:=A p hp
    change (F.regularVariation t).P p+(regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J).P p=0∧
      (F.regularVariation t).Z p+(regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J).Z p=0∧
      (F.regularVariation t).s p+(regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J).s p=0 at E
    rwa [Z.1,Z.2.1,Z.2.2,add_zero,add_zero,add_zero] at E

theorem nativeHarmonicGauge_raw_kernel (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily){t:ℝ}
    (hbase:F.AtNative S Q t)(hrefl:F.ReflectedFamily)(hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hEq:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y))
    (hArea:horizonAreaDifferential S (F.regularVariation t) 0=0):
    deriv F.scale t=0∧∃c:ℝ,∀p∈closedOrbitRect2,parameterRate F.r t p=c∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  by_cases hm:IsModel S
  · exact (hn hm).elim
  · exact nativeHarmonicGauge_raw_kernel_all S Q F hbase hrefl hidx hy0 hyπ hEq hAxis hArea

theorem nativeHarmonicGauge_normalized_kernel_all (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily){t:ℝ}
    (hbase:F.AtNative S Q t)(hrefl:F.ReflectedFamily)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hEq:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y))
    (hArea:horizonAreaDifferential S (F.regularVariation t) 0=0)
    (hNorm:(∫p in closedOrbitRect2,parameterRate F.r t p)=0):
    deriv F.scale t=0∧∀p∈closedOrbitRect2,parameterRate F.r t p=0∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  obtain ⟨hs,c,h⟩:=nativeHarmonicGauge_raw_kernel_all S Q F hbase hrefl hidx hy0 hyπ hEq hAxis hArea
  have C:Continuous (parameterRate F.r t):=(JointRegularFamily.parameterRate_globalSmooth F.r_smooth t).continuous
  have z:(0,0)∈closedOrbitRect2:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have c0:c=0:=by
    by_cases H:0≤c
    · have E:=nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero Real.pi_pos Real.pi_pos C.continuousOn
        (fun p hp=>by rw [(h p hp).1];exact H) hNorm
      exact ((h _ z).1).symm.trans (E _ z)
    · have I:(∫p in closedOrbitRect2,-parameterRate F.r t p)=0:=by
        rw [integral_neg,hNorm,neg_zero]
      have E:=nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero Real.pi_pos Real.pi_pos C.neg.continuousOn
        (fun p hp=>by change 0≤ -parameterRate F.r t p;rw [(h p hp).1];linarith) I
      have Z:=E (0,0) z
      change -parameterRate F.r t (0,0)=0 at Z
      rw [(h _ z).1] at Z
      exact neg_eq_zero.mp Z
  exact ⟨hs,fun p hp=>by simpa only [c0] using h p hp⟩

theorem nativeHarmonicGauge_normalized_kernel (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily){t:ℝ}
    (hbase:F.AtNative S Q t)(hrefl:F.ReflectedFamily)(hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hEq:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y))
    (hArea:horizonAreaDifferential S (F.regularVariation t) 0=0)
    (hNorm:(∫p in closedOrbitRect2,parameterRate F.r t p)=0):
    deriv F.scale t=0∧∀p∈closedOrbitRect2,parameterRate F.r t p=0∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  by_cases hm:IsModel S
  · exact (hn hm).elim
  · exact nativeHarmonicGauge_normalized_kernel_all S Q F hbase hrefl hidx hy0 hyπ hEq hAxis hArea hNorm

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityMoment
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerReferenceTimeShift
import Mathlib.Tactic

/-! # Fixed-solution sine moment decay and nearby-time comparisons -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem logCornerMap_distance_to_corner (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0)(t θ:ℝ):
    dist (logCornerMap S.μ left north r0 (t,θ)) (logCornerSide left,logCornerSide north)≤
      (r0*Real.exp (-t))*(1/S.μ+1):=by
  let r:=r0*Real.exp (-t)
  have hR:0≤r:=mul_nonneg hr.le (Real.exp_nonneg _)
  have hls:|logCornerSign left|=1:=by cases left <;> simp [logCornerSign]
  have hns:|logCornerSign north|=1:=by cases north <;> simp [logCornerSign]
  rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  change max |logCornerSide left+logCornerSign left*(r*Real.cos θ)/S.μ-logCornerSide left|
      |logCornerSide north+logCornerSign north*(r*Real.sin θ)-logCornerSide north|≤_
  rw [add_sub_cancel_left,add_sub_cancel_left]
  simp only [abs_div,abs_mul,hls,hns,abs_of_nonneg hR,abs_of_pos S.μ_pos,one_mul]
  change max (r*|Real.cos θ|/S.μ) (r*|Real.sin θ|)≤r*(1/S.μ+1)
  apply max_le
  · have H:=mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hR
    have J:=div_le_div_of_nonneg_right H S.μ_pos.le
    change _≤r*(1/S.μ+1)
    calc
      _≤r/S.μ:=by simpa using J
      _≤r/S.μ+r:=le_add_of_nonneg_right hR
      _=_:=by ring
  · calc
      _≤r:=by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hR
      _≤r*(1/S.μ+1):=by
        have h:=div_nonneg zero_le_one S.μ_pos.le
        nlinarith [mul_nonneg hR h]

/-- For each fixed solution, the true native cylinder density tends
uniformly to zero in the angular variable at its actual corner.
This does not assert a bound uniform over solutions. -/
theorem logCornerR_eventually_uniform_small (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){ε:ℝ}(hε:0<ε):
    ∀ᶠ t in atTop,∀θ:ℝ,|logCornerR S T left north r0 (t,θ)|<ε:=by
  let p:OrbitPlane:=(logCornerSide left,logCornerSide north)
  let A:=actualTargetBackground S T
  let G:=fun z:OrbitPlane=>A.ρ z/logCornerKappa S left
  have hg:Continuous G:=(nativeRegularFields S T).rho_smooth.continuous.div_const _
  have hp:G p=0:=by
    change A.ρ p/logCornerKappa S left=0
    rw [show A.ρ=(fun z=>S.U z*S.V z) from nativeRegularFields_rho S T]
    have hV:S.V p=0:=by
      unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
      change Real.sin (logCornerSide north)*S.v₀ p=0
      cases north <;> simp [logCornerSide]
    change S.U p*S.V p/logCornerKappa S left=0
    rw [hV,mul_zero,zero_div]
  obtain ⟨δ,hδ,H⟩:=
    Metric.continuousAt_iff.mp (hg.continuousAt (x:=p)) ε hε
  have ht:Tendsto (fun t:ℝ=>(r0*Real.exp (-t))*(1/S.μ+1)) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul r0).mul_const (1/S.μ+1)
  filter_upwards [(tendsto_order.1 ht).2 δ hδ] with t hsmall θ
  have hd:= (logCornerMap_distance_to_corner S left north hr t θ).trans_lt hsmall
  have H':=H hd
  change dist (logCornerR S T left north r0 (t,θ)) (G p)<ε at H'
  rwa [hp,Real.dist_eq,sub_zero] at H'

/-- Fixed-solution limit of its actual first sine moment at the corner. -/
theorem nativeCornerDensityMoment_tendsto_zero (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0):
    Tendsto (nativeCornerDensityMoment S T left north r0) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [logCornerR_eventually_uniform_small S T left north hr
    (show 0<ε/4 by positivity)] with t ht
  let F:=fun θ:ℝ=>logCornerR S T left north r0 (t,θ)*Real.sin (2*θ)
  have hFc:Continuous F:=((logCornerR_smooth S T left north r0).continuous.comp
    (continuous_const.prodMk continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hF(θ:ℝ):|F θ|≤ε/4:=by
    unfold F
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      (by rw [mul_one];exact (ht θ).le)
  have hL:=intervalIntegral.integral_mono_on (μ:=volume) (by positivity:0≤Real.pi/2)
    (intervalIntegrable_const (c:= -(ε/4))) (hFc.intervalIntegrable 0 _)
    (fun θ _=>(abs_le.mp (hF θ)).1)
  have hU:=intervalIntegral.integral_mono_on (μ:=volume) (by positivity:0≤Real.pi/2)
    (hFc.intervalIntegrable 0 _) (intervalIntegrable_const (c:=ε/4))
    (fun θ _=>(abs_le.mp (hF θ)).2)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hL hU
  have hL': (4/Real.pi)*((Real.pi/2)*(-(ε/4)))≤nativeCornerDensityMoment S T left north r0 t:=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have hU':nativeCornerDensityMoment S T left north r0 t≤(4/Real.pi)*((Real.pi/2)*(ε/4)):=
    mul_le_mul_of_nonneg_left hU (by positivity)
  have h1:(4/Real.pi)*(Real.pi/2*(-(ε/4)))= -(ε/2):=by field_simp [Real.pi_pos.ne']
  have h2:(4/Real.pi)*(Real.pi/2*(ε/4))=ε/2:=by field_simp [Real.pi_pos.ne']
  rw [h1] at hL'
  rw [h2] at hU'
  rw [Real.dist_eq,sub_zero]
  exact (abs_le.mpr ⟨hL',hU'⟩).trans_lt (by linarith)

 /-- True positive first moments at boundedly separated late times
remain uniformly comparable in the original fixed class. This follows
from the actual shared reference comparison, not any tail regime. -/
theorem nativeCornerDensityMoment_uniform_nearby_compare {Λ r0 δ B d Mmax L:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hL:0≤L)(left north:Bool):
    ∃tmin≥2,∃c>0,∃C>0,
      ∀(S:Space)(T:GlobalTwist S)(t u:ℝ),
      tmin≤t → tmin≤u → |t-u|≤L→S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      let Dt:=nativeCornerDensityMoment S T left north r0 t
      let Du:=nativeCornerDensityMoment S T left north r0 u
      0<Dt∧0<Du∧c≤Dt/Du∧Dt/Du≤C:=by
  obtain ⟨tmin,htmin,c,hc,C,hC,_,_,H⟩:=nativeCornerDensityMoment_uniform_compare hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨K,hK,HK⟩:=nativeCornerRetainedReference_shift_bound hL
  let C₀:=C+1
  have hC₀:0<C₀:=by dsimp [C₀];linarith
  refine ⟨tmin,htmin,c*Real.exp (-K)/C₀,by positivity,C₀*Real.exp K/c,by positivity,?_⟩
  intro S T t u ht hu htu hS hrx hb hM Dt Du
  let mt:=nativeCornerRetainedReference S T left north r0 t
  let mu:=nativeCornerRetainedReference S T left north r0 u
  obtain ⟨hlt,hut,_⟩:=H S T t ht hS hrx hb hM
  obtain ⟨hlu,huu,_⟩:=H S T u hu hS hrx hb hM
  have hut':Dt≤C₀*Real.exp mt:=hut.trans (mul_le_mul_of_nonneg_right
    (by dsimp [C₀];linarith) (Real.exp_nonneg _))
  have huu':Du≤C₀*Real.exp mu:=huu.trans (mul_le_mul_of_nonneg_right
    (by dsimp [C₀];linarith) (Real.exp_nonneg _))
  have hDt:0<Dt:=(mul_pos hc (Real.exp_pos _)).trans_le hlt
  have hDu:0<Du:=(mul_pos hc (Real.exp_pos _)).trans_le hlu
  obtain ⟨_,hml,hmu⟩:=HK S T left north hr
    (by linarith [mul_pos S.μ_pos Real.pi_pos]) (by linarith [Real.pi_pos]) t u
    (by linarith [htmin.trans ht,Real.pi_lt_four]) (by linarith [htmin.trans hu,Real.pi_lt_four]) htu
  refine ⟨hDt,hDu,?_,?_⟩
  · apply (le_div_iff₀ hDu).2
    calc
      _≤(c*Real.exp (-K)/C₀)*(C₀*Real.exp mu):=mul_le_mul_of_nonneg_left huu' (by positivity)
      _=c*(Real.exp (-K)*Real.exp mu):=by field_simp [hC₀.ne']
      _≤c*Real.exp mt:=mul_le_mul_of_nonneg_left hml hc.le
      _≤Dt:=hlt
  · apply (div_le_iff₀ hDu).2
    calc
      Dt≤C₀*Real.exp mt:=hut'
      _≤C₀*(Real.exp K*Real.exp mu):=mul_le_mul_of_nonneg_left hmu hC₀.le
      _=(C₀*Real.exp K/c)*(c*Real.exp mu):=by field_simp [hc.ne']
      _≤_:=mul_le_mul_of_nonneg_left hlu (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end

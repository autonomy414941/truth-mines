/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawTwistEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleReferenceSqBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleReferenceSqBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedRegular
import Mathlib.Tactic

/-! # The true vanishing-trace thin-strip estimate (6.4) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped ContDiff Topology ENNReal NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- Direct line FTC and Cauchy–Schwarz, with the actual product
Lebesgue measure. The trace is the lower edge, not an averaged trace. -/
theorem zero_lower_trace_thin_sq {u:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    {a b s:ℝ}(_hab:a≤b)(hs:0≤s)(hzero:∀x∈Icc a b,u (x,0)=0):
    (∫p in rect a b s,(u p)^2)≤s^2/2*(∫p in rect a b s,(orbD 1 u p)^2):=by
  let D:=orbD 1 u
  let J:=fun x:ℝ=>∫y in Icc 0 s,(D (x,y))^2
  have hDc:Continuous D:=(orbD_smooth hu 1).continuous
  have hJ:Continuous J:=continuous_parametric_integral_of_continuous
    (f:=fun x y=>(D (x,y))^2) (show Continuous (fun p:OrbitPlane=>D p^2) from hDc.pow 2) isCompact_Icc
  have hpt(x:ℝ)(hx:x∈Icc a b)(y:ℝ)(hy:y∈Icc 0 s):
      (u (x,y))^2≤y*J x:=by
    have hDy:Continuous (fun v:ℝ=>D (x,v)):=hDc.comp (continuous_const.prodMk continuous_id)
    have hosc:=line_oscillation hDy (fun v=>sliceY_hasDeriv hu x v)
      (show y∈Icc (0:ℝ) y from ⟨hy.1,le_rfl⟩)
      (show (0:ℝ)∈Icc 0 y from ⟨le_rfl,hy.1⟩)
    rw [hzero x hx,sub_zero] at hosc
    have hsquare:=pow_le_pow_left₀ (abs_nonneg (u (x,y))) hosc 2
    rw [sq_abs] at hsquare
    have H:=line_sq_le hDy.abs (fun _=>abs_nonneg _) hy.1
    simp only [sq_abs,sub_zero] at H
    have hmono:(∫v in Icc 0 y,(D (x,v))^2)≤J x:=
      setIntegral_mono_set (intI (hDy.pow 2) 0 s)
        (Eventually.of_forall fun _=>sq_nonneg _) (Icc_subset_Icc_right hy.2).eventuallySubset
    exact (hsquare.trans H).trans (mul_le_mul_of_nonneg_left hmono hy.1)
  have hline(x:ℝ)(hx:x∈Icc a b):
      (∫y in Icc 0 s,(u (x,y))^2)≤s^2/2*J x:=by
    have huc:Continuous (fun y:ℝ=>u (x,y)):=hu.continuous.comp (continuous_const.prodMk continuous_id)
    have H:=setIntegral_mono_on (intI (huc.pow 2) 0 s)
      (intI (continuous_id.mul continuous_const) 0 s) measurableSet_Icc (hpt x hx)
    have E:(∫y in Icc (0:ℝ) s,y*J x)=s^2/2*J x:=by
      rw [integral_mul_const,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hs,integral_id]
      ring
    change (∫y in Icc 0 s,(u (x,y))^2)≤∫y in Icc 0 s,y*J x at H
    rw [E] at H
    exact H
  have hU:Continuous (fun x:ℝ=>∫y in Icc 0 s,(u (x,y))^2):=
    continuous_parametric_integral_of_continuous (f:=fun x y=>(u (x,y))^2)
      (show Continuous (fun p:OrbitPlane=>u p^2) from hu.continuous.pow 2) isCompact_Icc
  rw [fubiniR (f:=fun p=>u p^2) (hu.continuous.pow 2),fubiniR (f:=fun p=>D p^2) (hDc.pow 2)]
  change (∫x in Icc a b,∫y in Icc 0 s,(u (x,y))^2)≤s^2/2*(∫x in Icc a b,J x)
  rw [←integral_const_mul]
  exact setIntegral_mono_on (intI hU a b) (intI (continuous_const.mul hJ) a b) measurableSet_Icc hline

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Uniform (6.4) for the literal relative twist on the actual packed
corner strip; its zero axis value and quadratic gradient bound are
both supplied by the original geometry and energy estimate. -/
theorem nativeCorner_thin_twist_strip_uniform {r0 δ B d Mmax:ℝ}
    (hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax→
      ∀ε∈Icc 0 (Real.pi/3),
      let u:=fun z=>logCornerB S T left north r0 (cornerShiftEquiv t z)
      let K:=cornerPackedRect (-1) 1 0 ε
      IntegrableOn (fun z=>(u z)^2) K ∧
      (∫z in K,(u z)^2)≤(ε^2/2)*N:=by
  obtain ⟨t0,ht0,N,hN,H⟩:=nativeCorner_raw_rectangle_twist_energy_bound
    hr hry hrδ hδ hδπ hB hd hMmax (show (-1:ℝ)≤1 by norm_num)
  refine ⟨max t0 2,le_max_right _ _,N,hN,?_⟩
  intro S T left north t ht hrx hb hM ε hε
  let q:=fun z:E₂=>logCornerB S T left north r0 (cornerShiftEquiv t z)
  let K0:=cornerPackedRect (-1) 1 0 (Real.pi/3)
  let K:=cornerPackedRect (-1) 1 0 ε
  let U: Set E₂:=nativeCornerStrip (-(Real.pi/2)) (Real.pi/2)∩{z:E₂|0<t+z 0}
  have hU:IsOpen U:=(nativeCornerStrip_open _ _).inter
    (isOpen_lt continuous_const (continuous_const.add (EuclideanSpace.proj (0:Fin 2)).continuous))
  have hK0:IsCompact K0:=cornerPackedRect_compact _ _ _ _
  have hKU:K0⊆U:=by
    intro z hz
    have ht':2≤t:=(le_max_right _ _).trans ht
    refine ⟨⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩,?_⟩
    change 0<t+z 0
    linarith [hz.1.1]
  have hrx':r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hry':r0<Real.pi:=by linarith [Real.pi_pos]
  have hqs:∀z∈U,ContDiffAt ℝ ∞ q z:=by
    intro z hz
    have h0:0≤(cornerShiftEquiv t z).1:=by
      rw [cornerShiftEquiv_apply]
      exact hz.2.le
    have hθ:(cornerShiftEquiv t z).2∈Ioo (-(Real.pi/2)) (Real.pi/2):=by
      rw [cornerShiftEquiv_apply]
      exact hz.1
    have h:=cornerNormalizedPull_smoothAt 1 t
      (logCornerB_reflected_smoothAt S T left north hr hrx' hry' h0 hθ)
    have Eq:cornerNormalizedPull 1 t (logCornerB S T left north r0)=q:=by
      funext z
      change logCornerB S T left north r0 (cornerShiftEquiv t z)/1=q z
      rw [div_one]
    rw [←Eq]
    exact h
  obtain ⟨v,hv,_,hvg⟩:=exists_compact_smooth_extension hK0 hU hKU hqs
  let P:=cornerProductChart 0
  let u:=v∘P
  have hu:ContDiff ℝ ∞ u:=hv.comp (cornerProductChart_smooth 0)
  have hKsub:K⊆K0:=fun z hz=>⟨hz.1,⟨hz.2.1,hz.2.2.trans hε.2⟩⟩
  have hEq(z:E₂)(hz:z∈K0):v z=q z:=(hvg z hz).eq_of_nhds
  have hder(z:E₂)(hz:z∈K0):partialDeriv 1 v z=partialDeriv 1 q z:=by
    unfold partialDeriv
    rw [(hvg z hz).fderiv_eq]
  have hu0:∀x∈Icc (-1:ℝ) 1,u (x,0)=0:=by
    intro x hx
    have hC:=cornerProductChart_coords 0 (x,0)
    have hz:P (x,0)∈K0:=by
      change (cornerProductChart 0 (x,0)) 0∈Icc (-1:ℝ) 1 ∧
        (cornerProductChart 0 (x,0)) 1∈Icc 0 (Real.pi/3)
      rw [hC.1,hC.2,add_zero]
      exact ⟨hx,⟨le_rfl,by positivity⟩⟩
    change v (P (x,0))=0
    rw [hEq _ hz]
    unfold q
    rw [cornerShiftEquiv_apply,hC.1,hC.2,add_zero]
    exact logCornerB_axis_zero S T left north hr hrx' (t:=t+x) (by
      have ht':2≤t:=(le_max_right _ _).trans ht
      linarith [hx.1])
  have H0:=H S T left north t ((le_max_left _ _).trans ht) hrx hb hM
  have hI:IntegrableOn (fun z=>q z^2) K:=H0.1.1.mono_set hKsub
  have hGI:IntegrableOn (fun z=>‖planarGradient q z‖^2) K:=H0.2.1.1.mono_set hKsub
  have hGM:(∫z in K,‖planarGradient q z‖^2)≤N:=
    (setIntegral_mono_set H0.2.1.1 (Eventually.of_forall fun _=>sq_nonneg _) hKsub.eventuallySubset).trans H0.2.1.2
  have hK:IsCompact K:=cornerPackedRect_compact _ _ _ _
  have hVdI:IntegrableOn (fun z=>(partialDeriv 1 v z)^2) K:=
    ((partialDeriv_smooth hv 1).continuous.pow 2).continuousOn.integrableOn_compact hK
  have hPbound:∀z∈K,(partialDeriv 1 v z)^2≤‖planarGradient q z‖^2:=by
    intro z hz
    rw [hder z (hKsub hz)]
    have H0:|partialDeriv 1 q z|≤‖planarGradient q z‖:=by
      simpa [planarGradient] using microscopic_coordinate_abs_le (planarGradient q z) 1
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H0 2
  have hUgrad:(∫p in NativeStrip.rect (-1) 1 ε,(orbD 1 u p)^2)≤N:=by
    calc
      _=∫p in NativeStrip.rect (-1) 1 ε,(partialDeriv 1 v (P p))^2:=by
        apply setIntegral_congr_fun (isCompact_Icc.prod isCompact_Icc).measurableSet
        intro p _
        change (orbD 1 (v∘cornerProductChart 0) p)^2=_
        rw [cornerProductChart_orbD 0 ((hv.differentiable (by simp)) _) 1]
      _=∫z in K,(partialDeriv 1 v z)^2:=by
        simpa only [zero_add] using (cornerPackedRect_integral (fun z=>(partialDeriv 1 v z)^2) (-1) 1 0 ε).symm
      _≤N:=(setIntegral_mono_on hVdI hGI hK.measurableSet hPbound).trans hGM
  have hQeq:(∫z in K,q z^2)=(∫p in NativeStrip.rect (-1) 1 ε,(u p)^2):=by
    calc
      _=∫z in K,v z^2:=setIntegral_congr_fun hK.measurableSet
        (fun z hz=>by rw [hEq z (hKsub hz)])
      _=_:=by simpa only [zero_add,K,u,P,Function.comp_apply] using
        cornerPackedRect_integral (fun z=>v z^2) (-1) 1 0 ε
  refine ⟨hI,?_⟩
  rw [hQeq]
  exact (NativeStrip.zero_lower_trace_thin_sq hu (by norm_num) hε.1 hu0).trans
    (mul_le_mul_of_nonneg_left hUgrad (by positivity))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end

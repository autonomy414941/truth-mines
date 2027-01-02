/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripPolarBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripPolarBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! # Uniform coordinate calibration in the positive polar band

The bounded saturated horizontal test is independent of the center
and of the longitudinal size of the window. Its actual differential
is dominated by the conformal area line element, including at both
collapsed polar axes. Inverting it and the cosine test on a positive
band gives uniform Euclidean control for small intrinsic distances.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

def areaCosineBand (κ:ℝ)(p:OrbitPlane):Prop:=
  p.2∈Icc 0 Real.pi∧κ≤1-Real.cos p.2∧κ≤1+Real.cos p.2

private theorem sine_ge_of_cosineBand {κ y:ℝ}(hκ:0<κ)
    (hy:y∈Icc 0 Real.pi)(hm:κ≤1-Real.cos y)(hp:κ≤1+Real.cos y):
    κ≤Real.sin y:=by
  have sn:=Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
  have H:=mul_le_mul hm hp hκ.le (show 0≤1-Real.cos y by linarith)
  nlinarith only [H,Real.sin_sq_add_cos_sq y,sn,hκ]

private theorem cosineBand_interval {κ x y:ℝ}(_hxy:x≤y)
    (hx:areaCosineBand κ (0,x))(hy:areaCosineBand κ (0,y))
    {z:ℝ}(hz:z∈Icc x y):areaCosineBand κ (0,z):=by
  have hZ:z∈Icc 0 Real.pi:=⟨hx.1.1.trans hz.1,hz.2.trans hy.1.2⟩
  have Hx:=Real.strictAntiOn_cos.antitoneOn hx.1 hZ hz.1
  have Hy:=Real.strictAntiOn_cos.antitoneOn hZ hy.1 hz.2
  exact ⟨hZ,by linarith [hx.2.1],by linarith [hy.2.2]⟩

private theorem cos_diff_lower_of_band {κ x y:ℝ}(hκ:0<κ)
    (hx:areaCosineBand κ (0,x))(hy:areaCosineBand κ (0,y)):
    κ*|y-x|≤|Real.cos y-Real.cos x|:=by
  suffices H:∀a b:ℝ,a<b→areaCosineBand κ (0,a)→areaCosineBand κ (0,b)→
      κ*(b-a)≤Real.cos a-Real.cos b by
    rcases lt_trichotomy x y with h|h|h
    · have E:=H x y h hx hy
      rw [abs_of_nonneg (sub_nonneg.mpr h.le),abs_of_nonpos
        (sub_nonpos.mpr (Real.strictAntiOn_cos.antitoneOn hx.1 hy.1 h.le)),neg_sub]
      exact E
    · rw [h,sub_self,abs_zero,sub_self,abs_zero,mul_zero]
    · have E:=H y x h hy hx
      rw [abs_of_nonpos (sub_nonpos.mpr h.le),neg_sub,abs_of_nonneg
        (sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn hy.1 hx.1 h.le))]
      exact E
  intro a b hab ha hb
  obtain ⟨z,hz,E⟩:=exists_deriv_eq_slope Real.cos hab
    Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
  rw [Real.deriv_cos] at E
  have H:Real.cos b-Real.cos a= -Real.sin z*(b-a):=
    ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp E).symm
  have hZ:=cosineBand_interval hab.le ha hb (Ioo_subset_Icc_self hz)
  have hs:=sine_ge_of_cosineBand hκ hZ.1 hZ.2.1 hZ.2.2
  nlinarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab.le),H]

private theorem arctan_abs_value (x:ℝ):|Real.arctan x|=Real.arctan |x|:=by
  by_cases hx:0≤x
  · have h:0≤Real.arctan x:=by simpa using Real.arctan_mono hx
    rw [abs_of_nonneg hx,abs_of_nonneg h]
  · have h:Real.arctan x≤0:=by simpa using Real.arctan_mono (le_of_not_ge hx)
    rw [abs_of_neg (lt_of_not_ge hx),abs_of_nonpos h,Real.arctan_neg]

private theorem arctan_small_inverse {x:ℝ}(hx:|Real.arctan x|≤Real.pi/4):
    |x|≤2*|Real.arctan x|:=by
  rw [arctan_abs_value] at hx ⊢
  have h1:|x|≤1:=Real.arctan_le_arctan_iff.mp (by rwa [Real.arctan_one])
  rcases eq_or_lt_of_le (abs_nonneg x) with h|h
  · rw [←h,Real.arctan_zero,mul_zero]
  · obtain ⟨z,hz,E⟩:=exists_deriv_eq_slope Real.arctan h
      Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
    rw [(Real.hasDerivAt_arctan z).deriv,Real.arctan_zero,sub_zero,sub_zero] at E
    have E':Real.arctan |x|=(1/(1+z^2))*|x|:=((eq_div_iff h.ne').mp E).symm
    have H:1/2≤1/(1+z^2):=(le_div_iff₀ (by positivity)).2 (by nlinarith [hz.1,hz.2,h1])
    nlinarith only [mul_le_mul_of_nonneg_right H (abs_nonneg x),E']

private def horizontalSaturatedTest (p:OrbitPlane)(z:OrbitPlane):ℝ:=
  Real.arctan (z.1-p.1)*(Real.sin z.2)^2

private theorem horizontalSaturated_bound {F:Fields}{R c:ℝ}(hc:0<c)
    (hF:ContinuousOn (completionDensity F) (finiteAreaStrip R))
    (hlo:∀p∈finiteAreaStrip R,c*Real.sin p.2≤completionDensity F p)
    {p q:OrbitPlane}(hp:p∈finiteAreaStrip R)(hq:q∈finiteAreaStrip R):
    |Real.arctan (q.1-p.1)| * (Real.sin q.2)^2≤
      ((1+Real.pi)/c)*finiteAreaDistance 1 F (finiteAreaStrip R) p q:=by
  let u:=horizontalSaturatedTest p
  let K:ℝ:=(1+Real.pi)/c
  have K0:0≤K:=by unfold K;positivity
  have hs:ContDiff ℝ 1 u:=
    (Real.contDiff_arctan.comp (contDiff_fst.sub contDiff_const)).mul
      ((Real.contDiff_sin.comp contDiff_snd).pow 2)
  have bound(z:OrbitPlane)(hz:z∈finiteAreaStrip R)(v:OrbitPlane):
      |fderiv ℝ u z v|≤K*areaSpeed 1 F z v:=by
    have dX:HasFDerivAt (fun z:OrbitPlane=>z.1-p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z:=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const p.1
    have da:HasFDerivAt (fun z:OrbitPlane=>Real.arctan (z.1-p.1))
        ((1/(1+(z.1-p.1)^2))•ContinuousLinearMap.fst ℝ ℝ ℝ) z:=
      (Real.hasDerivAt_arctan (z.1-p.1)).comp_hasFDerivAt z dX
    have ds:HasFDerivAt (fun z:OrbitPlane=>Real.sin z.2)
        (Real.cos z.2•ContinuousLinearMap.snd ℝ ℝ ℝ) z:=
      (Real.hasDerivAt_sin z.2).comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have D:HasFDerivAt u
        (((Real.sin z.2)^2/(1+(z.1-p.1)^2))•ContinuousLinearMap.fst ℝ ℝ ℝ+
          (2*Real.arctan (z.1-p.1)*Real.sin z.2*Real.cos z.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) z:=by
      convert da.mul (ds.pow 2) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        simp only [add_apply,smul_apply,smul_eq_mul]
        norm_num [nsmul_eq_mul] <;> ring
    rw [D.fderiv]
    change |Real.sin z.2^2/(1+(z.1-p.1)^2)*v.1+
      2*Real.arctan (z.1-p.1)*Real.sin z.2*Real.cos z.2*v.2|≤_
    let r:=Real.sqrt ((1*v.1)^2+v.2^2)
    have r0:0≤r:=Real.sqrt_nonneg _
    have X:|v.1|≤r:=by unfold r;rw [one_mul,←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have Y:|v.2|≤r:=by unfold r;rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have sn:0≤Real.sin z.2:=Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2
    have s1:=Real.sin_le_one z.2
    have atn:|Real.arctan (z.1-p.1)|≤Real.pi/2:=abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
    have frac0:0≤Real.sin z.2^2/(1+(z.1-p.1)^2):=by positivity
    have frac:Real.sin z.2^2/(1+(z.1-p.1)^2)≤Real.sin z.2:=by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [mul_nonneg sn (sq_nonneg (z.1-p.1)),mul_nonneg sn (sub_nonneg.mpr s1)]
    have A:|Real.sin z.2^2/(1+(z.1-p.1)^2)*v.1|≤Real.sin z.2*r:=by
      rw [abs_mul,abs_of_nonneg frac0]
      exact mul_le_mul frac X (abs_nonneg _) sn
    have B:|2*Real.arctan (z.1-p.1)*Real.sin z.2*Real.cos z.2*v.2|≤
        Real.pi*Real.sin z.2*r:=by
      simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_nonneg sn]
      have a:=mul_le_mul_of_nonneg_left atn (by norm_num:0≤(2:ℝ))
      have b:=mul_le_mul_of_nonneg_right a sn
      have h:=mul_le_mul b (Real.abs_cos_le_one z.2) (abs_nonneg _) (by positivity)
      have j:=mul_le_mul h Y (abs_nonneg _) (by positivity)
      nlinarith only [j]
    have wpos:0≤completionDensity F z:=(mul_nonneg hc.le sn).trans (hlo z hz)
    have W:(1+Real.pi)*Real.sin z.2≤K*|completionDensity F z|:=by
      rw [abs_of_nonneg wpos]
      unfold K
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).2
      nlinarith only [mul_le_mul_of_nonneg_left (hlo z hz) (show 0≤1+Real.pi by positivity)]
    calc
      _≤|Real.sin z.2^2/(1+(z.1-p.1)^2)*v.1| + |2*Real.arctan (z.1-p.1)*Real.sin z.2*Real.cos z.2*v.2|:=abs_add_le _ _
      _≤Real.sin z.2*r+Real.pi*Real.sin z.2*r:=add_le_add A B
      _=(1+Real.pi)*Real.sin z.2*r:=by ring
      _≤_:=by unfold areaSpeed;rw [←mul_assoc];exact mul_le_mul_of_nonneg_right W r0
  have H:=areaDistance_test_bound (μ:=1) hF (u:=u) (fun _ _=>hs.contDiffAt)
    K0 bound (window_distance_finite hF hp hq)
  change |horizontalSaturatedTest p q-horizontalSaturatedTest p p|≤_ at H
  simp only [horizontalSaturatedTest,sub_self,Real.arctan_zero,zero_mul,sub_zero,abs_mul,
    abs_of_nonneg (sq_nonneg (Real.sin q.2))] at H
  exact H

/-- Uniform local inverse estimate of the true finite-strip collapsed
distance on a prescribed positive cosine band. The constants depend
only on c and the band margin, not on the longitudinal range or the
actual density. -/
theorem finiteAreaStrip_band_coordinate_bound {c κ:ℝ}(hc:0<c)(hκ:0<κ):
    ∃δ>0,∃K>0,∀(F:Fields)(R:ℝ),
      ContinuousOn (completionDensity F) (finiteAreaStrip R)→
      (∀p∈finiteAreaStrip R,c*Real.sin p.2≤completionDensity F p)→
      ∀p q:OrbitPlane,p∈finiteAreaStrip R→q∈finiteAreaStrip R→
      areaCosineBand κ p→areaCosineBand κ q→
      finiteAreaDistance 1 F (finiteAreaStrip R) p q≤δ→
      dist p q≤K*finiteAreaDistance 1 F (finiteAreaStrip R) p q:=by
  let H:ℝ:=(1+Real.pi)/c
  have hH:0<H:=by unfold H;positivity
  let δ:=κ^2*(Real.pi/4)/H
  let K:=2*H/κ^2+1/(c*κ)
  refine ⟨δ,by unfold δ;positivity,K,by unfold K;positivity,?_⟩
  intro F R hF hlo p q hp hq bp bq hd
  let d:=finiteAreaDistance 1 F (finiteAreaStrip R) p q
  have d0:0≤d:=ENNReal.toReal_nonneg
  have sn:=sine_ge_of_cosineBand hκ bq.1 bq.2.1 bq.2.2
  have Hx:=horizontalSaturated_bound hc hF hlo hp hq
  have Hx':|Real.arctan (q.1-p.1)|≤H*d/κ^2:=by
    apply (le_div_iff₀ (by positivity)).2
    have P:=mul_le_mul_of_nonneg_left ((sq_le_sq₀ hκ.le (hκ.le.trans sn)).2 sn)
      (abs_nonneg (Real.arctan (q.1-p.1)))
    exact P.trans Hx
  have small:|Real.arctan (q.1-p.1)|≤Real.pi/4:=by
    calc
      _≤H*d/κ^2:=Hx'
      _≤H*δ/κ^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hH.le) (sq_nonneg κ)
      _=_:=by unfold δ;field_simp [hH.ne',hκ.ne']
  have dx:|q.1-p.1|≤(2*H/κ^2)*d:=by
    have A:=arctan_small_inverse small
    calc
      _≤2*|Real.arctan (q.1-p.1)|:=A
      _≤2*(H*d/κ^2):=mul_le_mul_of_nonneg_left Hx' (by norm_num)
      _=_:=by ring
  have Hy:=window_height_lower hc hF hlo hp hq
  have Y:=cos_diff_lower_of_band hκ (x:=p.2) (y:=q.2) bp bq
  have dy:|q.2-p.2|≤(1/(c*κ))*d:=by
    rw [one_div,inv_mul_eq_div]
    apply (le_div_iff₀ (mul_pos hc hκ)).2
    have A:=mul_le_mul_of_nonneg_left Y hc.le
    nlinarith only [A,Hy]
  rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_sub_comm p.1 q.1,abs_sub_comm p.2 q.2]
  exact max_le (dx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) d0))
    (dy.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) d0))

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end

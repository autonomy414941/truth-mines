/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserLocalBound3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! A smooth nonnegative convex decreasing function of a genuine scalar
conductivity supersolution is a subsolution. The logistic smoothing of
the negative part preserves the local quadratic moment up to a uniform
constant and allows the verified smooth Moser estimate to be applied
without a nonsmooth truncation. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

def negativeSmoothing (t:ℝ):ℝ:=Real.log (1+Real.exp (-t))
def negativeSmoothingRate (t:ℝ):ℝ:= -Real.exp (-t)/(1+Real.exp (-t))
def negativeSmoothingSecond (t:ℝ):ℝ:=Real.exp (-t)/(1+Real.exp (-t))^2

theorem negativeSmoothing_smooth:ContDiff ℝ ∞ negativeSmoothing:=
  (contDiff_const.add (Real.contDiff_exp.comp contDiff_id.neg)).log
    (fun t=>by change 1+Real.exp (-t)≠0; positivity)

theorem negativeSmoothingRate_smooth:ContDiff ℝ ∞ negativeSmoothingRate:=
  (Real.contDiff_exp.comp contDiff_id.neg).neg.div
    (contDiff_const.add (Real.contDiff_exp.comp contDiff_id.neg)) (fun _=>by positivity)

theorem negativeSmoothing_hasDerivAt (t:ℝ):
    HasDerivAt negativeSmoothing (negativeSmoothingRate t) t:=by
  have E:=((hasDerivAt_id t).neg.exp).const_add 1
  have h:1+Real.exp (-t)≠0:=by positivity
  convert E.log h using 1
  · rfl
  · unfold negativeSmoothingRate
    change _=_
    simp only [Pi.neg_apply,id_eq]
    ring

theorem negativeSmoothingRate_hasDerivAt (t:ℝ):
    HasDerivAt negativeSmoothingRate (negativeSmoothingSecond t) t:=by
  have E:HasDerivAt (fun z:ℝ=>Real.exp (-z)) (-Real.exp (-t)) t:=by
    simpa only [Pi.neg_apply,id_eq,mul_neg,mul_one] using (hasDerivAt_id t).neg.exp
  have h:1+Real.exp (-t)≠0:=by positivity
  convert E.neg.div (E.const_add 1) h using 1
  · rfl
  · unfold negativeSmoothingSecond
    simp only [Pi.neg_apply]
    field_simp [h]
    ring

theorem negativeSmoothingRate_nonpos (t:ℝ):negativeSmoothingRate t≤0:=by
  unfold negativeSmoothingRate
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (by positivity)

theorem negativeSmoothingSecond_nonneg (t:ℝ):0≤negativeSmoothingSecond t:=by
  unfold negativeSmoothingSecond
  positivity

theorem negativeSmoothing_nonneg (t:ℝ):0≤negativeSmoothing t:=by
  unfold negativeSmoothing
  exact Real.log_nonneg (by linarith [Real.exp_pos (-t)])

theorem neg_le_negativeSmoothing (t:ℝ):-t≤negativeSmoothing t:=by
  unfold negativeSmoothing
  calc -t=Real.log (Real.exp (-t)):=(Real.log_exp _).symm
    _≤_:=Real.log_le_log (Real.exp_pos _) (by linarith)

theorem negativeSmoothing_le_abs_add (t:ℝ):
    negativeSmoothing t≤|t|+Real.log 2:=by
  have E:Real.exp (-t)≤Real.exp |t|:=Real.exp_le_exp.mpr (neg_le_abs _)
  have h:1≤Real.exp |t|:=by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (abs_nonneg _)
  unfold negativeSmoothing
  calc Real.log (1+Real.exp (-t))≤Real.log (2*Real.exp |t|):=
        Real.log_le_log (by positivity) (by linarith)
    _=_:=by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp];ring

theorem negativeSmoothing_sq_bound (t:ℝ):
    negativeSmoothing t^2≤2*t^2+2*(Real.log 2)^2:=by
  have H:=pow_le_pow_left₀ (negativeSmoothing_nonneg t) (negativeSmoothing_le_abs_add t) 2
  nlinarith only [H,sq_nonneg (|t|-Real.log 2),sq_abs t]

private theorem partial_smooth_chain {f f':ℝ→ℝ}(h:∀t,HasDerivAt f (f' t) t)
    (p:E→ℝ)(hp:ContDiff ℝ ∞ p)(i:Fin 3)(x:E):
    partialDeriv i (f∘p) x=f' (p x)*partialDeriv i p x:=by
  have H:=((h (p x)).comp_hasFDerivAt x (hp.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold partialDeriv
  rw [H]
  rfl

/-- Exact chain rule for the actual smooth Euclidean conductivity
divergence, with no approximation to the gradient or the weight. -/
theorem negativeSmoothing_conductivityDiv (a p:E→ℝ)(ha:ContDiff ℝ ∞ a)
    (hp:ContDiff ℝ ∞ p)(x:E):
    conductivityDiv a (negativeSmoothing∘p) x=
      negativeSmoothingRate (p x)*conductivityDiv a p x+
        a x*negativeSmoothingSecond (p x)*gradSq p x:=by
  have h(i:Fin 3):partialDeriv i (fun y=>a y*partialDeriv i (negativeSmoothing∘p) y) x=
      negativeSmoothingRate (p x)*partialDeriv i (fun y=>a y*partialDeriv i p y) x+
        a x*negativeSmoothingSecond (p x)*(partialDeriv i p x)^2:=by
    have E:(fun y=>a y*partialDeriv i (negativeSmoothing∘p) y)=
        fun y=>(negativeSmoothingRate∘p) y*(a y*partialDeriv i p y):=by
      funext y
      rw [partial_smooth_chain negativeSmoothing_hasDerivAt p hp]
      simp only [Function.comp_apply]
      ring
    rw [E,partialDeriv_mul ((negativeSmoothingRate_smooth.comp hp).differentiable (by simp) x)
      ((ha.mul (partialDeriv_smooth hp i)).differentiable (by simp) x),
      partial_smooth_chain negativeSmoothingRate_hasDerivAt p hp]
    simp only [Function.comp_apply]
    ring
  unfold conductivityDiv gradSq
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]

theorem negativeSmoothing_conductivityDiv_on {U:Set E}(hU:IsOpen U)
    (a p:E→ℝ)(ha:ContDiffOn ℝ ∞ a U)(hp:ContDiffOn ℝ ∞ p U){x:E}(hx:x∈U):
    conductivityDiv a (negativeSmoothing∘p) x=
      negativeSmoothingRate (p x)*conductivityDiv a p x+
        a x*negativeSmoothingSecond (p x)*gradSq p x:=by
  obtain ⟨a',ha',haeq⟩:=smooth_local_extension hU hx ha
  obtain ⟨p',hp',hpeq⟩:=smooth_local_extension hU hx hp
  have ψeq:negativeSmoothing∘p'=ᶠ[𝓝 x] negativeSmoothing∘p:=
    hpeq.mono fun _ h=>congrArg negativeSmoothing h
  have geq:gradSq p' x=gradSq p x:=by
    unfold gradSq partialDeriv
    rw [hpeq.fderiv_eq]
  have H:=negativeSmoothing_conductivityDiv a' p' ha' hp' x
  rw [conductivityDiv_congr_of_eventuallyEq haeq ψeq,
    conductivityDiv_congr_of_eventuallyEq haeq hpeq,hpeq.self_of_nhds,haeq.self_of_nhds,geq] at H
  exact H

theorem negativeSmoothing_subsolution {U:Set E}(hU:IsOpen U)
    (a p:E→ℝ)(ha:ContDiffOn ℝ ∞ a U)(hp:ContDiffOn ℝ ∞ p U)
    {x:E}(hx:x∈U)(ha0:0≤a x)(hdiv:conductivityDiv a p x≤0):
    0≤conductivityDiv a (negativeSmoothing∘p) x:=by
  rw [negativeSmoothing_conductivityDiv_on hU a p ha hp hx]
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (negativeSmoothingRate_nonpos _) hdiv)
    (mul_nonneg (mul_nonneg ha0 (negativeSmoothingSecond_nonneg _))
      (Finset.sum_nonneg fun i _=>sq_nonneg _))

/-- The actual square of the smoothed negative part is integrable,
with an ordinary integral estimate on the actual Euclidean ball. -/
theorem negativeSmoothing_moment (c:E)(r:ℝ)(p:E→ℝ)
    (hp:ContinuousOn p (ball c r))(hi:IntegrableOn (fun x=>p x^2) (ball c r)):
    IntegrableOn (fun x=>negativeSmoothing (p x)^2) (ball c r)∧
      (∫ x in ball c r,negativeSmoothing (p x)^2)≤
        2*(∫ x in ball c r,p x^2)+2*(Real.log 2)^2*volume.real (ball (0:E) r):=by
  have hconst:IntegrableOn (fun _ :E=>2*(Real.log 2)^2) (ball c r):=
    integrableOn_const measure_ball_lt_top.ne
  have hmajor:IntegrableOn (fun x=>2*p x^2+2*(Real.log 2)^2) (ball c r):=
    (hi.const_mul _).add hconst
  have hc:ContinuousOn (fun x=>negativeSmoothing (p x)^2) (ball c r):=
    ((negativeSmoothing_smooth.continuous.comp_continuousOn hp).pow 2)
  have hI:IntegrableOn (fun x=>negativeSmoothing (p x)^2) (ball c r):=by
    apply hmajor.mono' (hc.aestronglyMeasurable measurableSet_ball)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact negativeSmoothing_sq_bound (p x)
  refine ⟨hI,?_⟩
  calc _≤∫ x in ball c r,2*p x^2+2*(Real.log 2)^2:=
        setIntegral_mono_on hI hmajor measurableSet_ball (fun x _=>negativeSmoothing_sq_bound (p x))
    _=_:=by
      rw [integral_add (hi.const_mul _) hconst,integral_const_mul,setIntegral_const]
      rw [measureReal_def,Measure.addHaar_ball_center volume c]
      simp [measureReal_def,smul_eq_mul,mul_comm]

/-- Genuine uniform local lower bound for a smooth scalar
conductivity supersolution with an actual outer L² bound.
The constant depends only on R, κ and M, not on the coefficient,
its derivatives, the center, or the individual supersolution. -/
theorem weighted_superharmonic_local_lower_bound {R κ M:ℝ}
    (hR:0<R)(hκ:1≤κ)(hM:0≤M):
    ∃C≥0,∀(c:E)(a p:E→ℝ),
      ContDiffOn ℝ ∞ a (ball c (2*R))→ContDiffOn ℝ ∞ p (ball c (2*R))→
      IntegrableOn (fun x=>p x^2) (ball c (2*R))→
      (∫ x in ball c (2*R),p x^2)≤M→
      (∀x∈ball c (2*R),1/κ≤a x ∧ a x≤κ ∧ conductivityDiv a p x≤0)→
      ∀x∈closedBall c R,-C≤p x:=by
  obtain ⟨A,hA,H⟩:=weighted_positive_subsolution_local_bound hR hκ
  let B:=2*M+2*(Real.log 2)^2*volume.real (ball (0:E) (2*R))
  let C:=A*Real.sqrt B
  have hB:0≤B:=add_nonneg (mul_nonneg (by norm_num) hM) (by positivity)
  have hC:0≤C:=mul_nonneg hA (by rw [←Real.sqrt_zero];exact Real.sqrt_le_sqrt hB)
  refine ⟨C,hC,?_⟩
  intro c a p ha hp hi hm hpos x hx
  have hs:ContDiffOn ℝ ∞ (negativeSmoothing∘p) (ball c (2*R)):=
    negativeSmoothing_smooth.comp_contDiffOn hp
  obtain ⟨hI,hMom⟩:=negativeSmoothing_moment c (2*R) p hp.continuousOn hi
  have hsub:∀z∈ball c (2*R),1/κ≤a z ∧ a z≤κ ∧
      0≤(negativeSmoothing∘p) z ∧ 0≤conductivityDiv a (negativeSmoothing∘p) z:=by
    intro z hz
    have g:=hpos z hz
    exact ⟨g.1,g.2.1,negativeSmoothing_nonneg _,
      negativeSmoothing_subsolution isOpen_ball a p ha hp hz
        ((div_nonneg zero_le_one (by linarith : 0≤κ)).trans g.1) g.2.2⟩
  have Hx:=H c a (negativeSmoothing∘p) ha hs hI hsub x hx
  have HB:(∫ y in ball c (2*R),negativeSmoothing (p y)^2)≤B:=
    hMom.trans (by unfold B; linarith)
  have Hc:negativeSmoothing (p x)≤C:=Hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt HB) hA)
  linarith [neg_le_negativeSmoothing (p x)]

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LowerLapseSine
import Mathlib.Tactic

/-! # Weighted surface index comparison
The dimension-four weighted Ricci along a true minimizing geodesic
contains the second derivative of the density and the negative half-square
of its first derivative. The exact integration by parts and completion
of the square yield the sharp dimension-four sine index length bound. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem weighted_four_sine_bound {r lam:ℝ}(r0:0<r)(lam0:0<lam){σ K:ℝ→ℝ}
    (σs:∀ t∈Icc 0 r,ContDiffAt ℝ 2 σ t)(KC:ContinuousOn K (Icc 0 r))
    (Ric:∀ t∈Icc 0 r,lam≤K t+deriv (deriv σ) t-(deriv σ t)^2/2)
    (idx:0≤∫t in (0:ℝ)..r,(deriv (fun s:ℝ=>Real.sin (Real.pi/r*s)) t)^2-
      K t*(Real.sin (Real.pi/r*t))^2):r^2≤3*Real.pi^2/lam:=by
  let k:=Real.pi/r
  let f:=fun t:ℝ=>Real.sin (k*t)
  let P:=fun t:ℝ=>f t^2*deriv σ t
  have fs:ContDiff ℝ ∞ f:=Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have f0:f 0=0:=by simp [f]
  have fr:f r=0:=by
    have E:k*r=Real.pi:=by unfold k;field_simp [r0.ne']
    simp [f,E]
  have sd(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ 1 (deriv σ) t:=(σs t ht).derivWithin (m:=1) (by norm_num)
  have s1:ContinuousOn (deriv σ) (Icc 0 r):=fun t ht=>(sd t ht).continuousAt.continuousWithinAt
  have s2:ContinuousOn (deriv (deriv σ)) (Icc 0 r):=fun t ht=>
    ((sd t ht).derivWithin (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  have fc:=fs.continuous.continuousOn (s:=Icc 0 r)
  have f1:ContinuousOn (deriv f) (Icc 0 r):=fun t _=>
    ((fs.contDiffAt.derivWithin (m:=∞) (by simp)).continuousAt).continuousWithinAt
  have dP(t:ℝ)(ht:t∈Icc 0 r):
      HasDerivAt P (2*f t*deriv f t*deriv σ t+f t^2*deriv (deriv σ) t) t:=by
    have H:=(((fs.contDiffAt.differentiableAt (by simp)).hasDerivAt : HasDerivAt f (deriv f t) t).pow 2).mul
      ((sd t ht).differentiableAt (by simp)).hasDerivAt
    convert H using 1
    simp only [Pi.pow_apply]
    ring
  let A:=fun t:ℝ=>(deriv f t)^2-K t*f t^2
  let B:=fun t:ℝ=>3*(deriv f t)^2-lam*f t^2
  have AC:ContinuousOn A (Icc 0 r):=(f1.pow 2).sub (KC.mul (fc.pow 2))
  have BC:ContinuousOn B (Icc 0 r):=((f1.pow 2).const_mul 3).sub ((fc.pow 2).const_mul lam)
  have PC:ContinuousOn (deriv P) (Icc 0 r):=by
    apply ContinuousOn.congr (((((fc.const_mul 2).mul f1).mul s1).add ((fc.pow 2).mul s2)))
    intro t ht
    exact (dP t ht).deriv
  have zero:∫t in (0:ℝ)..r,deriv P t=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>(dP t (uIcc_of_le r0.le ▸ ht)).differentiableAt.hasDerivAt) (PC.intervalIntegrable_of_Icc r0.le)]
    simp [P,f0,fr]
  have point(t:ℝ)(ht:t∈Icc 0 r):A t-deriv P t≤B t:=by
    have G:=mul_le_mul_of_nonneg_right (Ric t ht) (sq_nonneg (f t))
    have sq:=sq_nonneg (f t*deriv σ t+2*deriv f t)
    dsimp [A,B]
    rw [(dP t ht).deriv]
    nlinarith only [G,sq]
  have I:=intervalIntegral.integral_mono_on (μ:=volume) r0.le
    ((AC.sub PC).intervalIntegrable_of_Icc r0.le) (BC.intervalIntegrable_of_Icc r0.le) point
  change (∫t in (0:ℝ)..r,A t-deriv P t)≤∫t in (0:ℝ)..r,B t at I
  rw [intervalIntegral.integral_sub (AC.intervalIntegrable_of_Icc (μ:=volume) r0.le) (PC.intervalIntegrable_of_Icc r0.le),zero,sub_zero] at I
  have posB:0≤∫t in (0:ℝ)..r,B t:=le_trans idx I
  have df(t:ℝ):deriv f t=k*Real.cos (k*t):=by
    have d:HasDerivAt (fun t:ℝ=>k*t) k t:=by simpa using (hasDerivAt_id t).const_mul k
    have E:= (Real.hasDerivAt_sin (k*t)).comp t d
    change HasDerivAt f _ t at E
    rw [E.deriv,mul_comm]
  have S:=sine_index_integrals r0
  unfold B at posB
  have B1:IntervalIntegrable (fun t:ℝ=>3*(deriv f t)^2) volume 0 r:=(f1.pow 2 |>.const_mul 3).intervalIntegrable_of_Icc r0.le
  have B2:IntervalIntegrable (fun t:ℝ=>lam*(f t)^2) volume 0 r:=(fc.pow 2 |>.const_mul lam).intervalIntegrable_of_Icc r0.le
  rw [intervalIntegral.integral_sub B1 B2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at posB
  simp_rw [df] at posB
  change 0≤3*(∫t in (0:ℝ)..r,(Real.pi/r*Real.cos (Real.pi/r*t))^2)-
    lam*(∫t in (0:ℝ)..r,Real.sin (Real.pi/r*t)^2) at posB
  rw [S.1,S.2] at posB
  apply (le_div_iff₀ lam0).mpr
  have E:=mul_nonneg posB (show 0≤2*r by positivity)
  field_simp [r0.ne'] at E
  nlinarith only [E]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogJacobiCutoff
import Mathlib.Tactic

/-! # Two-ended vanishing logarithmic Jacobi cutoff cost -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

def logJacobiCutoff (a b r t:ℝ):ℝ:=logJacobiRamp a b t*logJacobiRamp a b (r-t)

theorem logJacobiCutoff_smooth {a b:ℝ}(ha:0<a)(hab:a<b)(r:ℝ):
    ContDiff ℝ ∞ (logJacobiCutoff a b r):=
  (logJacobiRamp_smooth ha hab).mul
    ((logJacobiRamp_smooth ha hab).comp (contDiff_const.sub contDiff_id))

theorem logJacobiCutoff_deriv {a b:ℝ}(ha:0<a)(hab:a<b)(r t:ℝ):
    deriv (logJacobiCutoff a b r) t=
      deriv (logJacobiRamp a b) t*logJacobiRamp a b (r-t)-
        logJacobiRamp a b t*deriv (logJacobiRamp a b) (r-t):=by
  have D:∀u:ℝ,HasDerivAt (logJacobiRamp a b) (deriv (logJacobiRamp a b) u) u:=
    fun u=>((logJacobiRamp_smooth ha hab).differentiable (by simp) u).hasDerivAt
  have H:HasDerivAt (fun u:ℝ=>r-u) (-1) t:=((hasDerivAt_id t).const_sub r)
  have E:HasDerivAt (logJacobiCutoff a b r) _ t:=(D t).mul ((D (r-t)).comp t H)
  rw [E.deriv]
  ring

theorem logJacobiCutoff_bounds (a b r t:ℝ):
    0≤logJacobiCutoff a b r t∧logJacobiCutoff a b r t≤1:=
  ⟨mul_nonneg (logJacobiRamp_nonneg _ _ _) (logJacobiRamp_nonneg _ _ _),
    by
      have h:=mul_le_mul (logJacobiRamp_le_one a b t) (logJacobiRamp_le_one a b (r-t))
        (logJacobiRamp_nonneg a b (r-t)) zero_le_one
      simpa [logJacobiCutoff] using h⟩

theorem logJacobiCutoff_zero {a b:ℝ}(ha:0<a)(hab:a<b){r t:ℝ}(ht:t≤a∨r-a≤t):
    logJacobiCutoff a b r t=0:=by
  unfold logJacobiCutoff
  rcases ht with h|h
  · rw [logJacobiRamp_zero ha hab h,zero_mul]
  · have H:r-t≤a:=by linarith
    rw [logJacobiRamp_zero ha hab H,mul_zero]

theorem logJacobiCutoff_one {a b:ℝ}(ha:0<a)(hab:a<b){r t:ℝ}(ht:t∈Icc b (r-b)):
    logJacobiCutoff a b r t=1:=by
  unfold logJacobiCutoff
  rw [logJacobiRamp_one ha hab ht.1,logJacobiRamp_one ha hab (by linarith [ht.2]),one_mul]

theorem logJacobiCutoff_deriv_bound {a b r:ℝ}(ha:0<a)(hab:a<b){t:ℝ}(ht:t∈Icc 0 r):
    min t (r-t)*(deriv (logJacobiCutoff a b r) t)^2≤
      2*(t*(deriv (logJacobiRamp a b) t)^2+(r-t)*(deriv (logJacobiRamp a b) (r-t))^2):=by
  let u:=deriv (logJacobiRamp a b) t
  let v:=deriv (logJacobiRamp a b) (r-t)
  let A:=logJacobiRamp a b t
  let B:=logJacobiRamp a b (r-t)
  have A0:0≤A:=logJacobiRamp_nonneg _ _ _
  have A1:A≤1:=logJacobiRamp_le_one _ _ _
  have B0:0≤B:=logJacobiRamp_nonneg _ _ _
  have B1:B≤1:=logJacobiRamp_le_one _ _ _
  have D:(u*B-A*v)^2≤2*(u^2+v^2):=by
    have h1:(u*B)^2≤u^2:=by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
    have h2:(A*v)^2≤v^2:=by
      rw [mul_pow,mul_comm]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
    nlinarith [sq_nonneg (u*B+A*v)]
  rw [logJacobiCutoff_deriv ha hab]
  change min t (r-t)*(u*B-A*v)^2≤2*(t*u^2+(r-t)*v^2)
  have hm:0≤ min t (r-t):=le_min ht.1 (sub_nonneg.mpr ht.2)
  calc
    _ ≤ min t (r-t)*(2*(u^2+v^2)):=mul_le_mul_of_nonneg_left D hm
    _ ≤ _:=by
      have h1:=mul_le_mul_of_nonneg_right (min_le_left t (r-t)) (sq_nonneg u)
      have h2:=mul_le_mul_of_nonneg_right (min_le_right t (r-t)) (sq_nonneg v)
      linarith only [h1,h2]

theorem logJacobiCutoff_energy {a b r M:ℝ}(ha:0<a)(hab:a<b)(hbr:b≤r)(hM:0<M)
    (hbound:∀t:ℝ,|deriv Real.smoothTransition t|≤M):
    (∫t in (0:ℝ)..r,min t (r-t)*(deriv (logJacobiCutoff a b r) t)^2)≤
      4*M^2/(Real.log b-Real.log a):=by
  have hr:0≤r:=(ha.trans hab).le.trans hbr
  let f:=fun t=>t*(deriv (logJacobiRamp a b) t)^2
  have cf:Continuous f:=continuous_id.mul (((logJacobiRamp_smooth ha hab).continuous_deriv (by simp)).pow 2)
  have cg:Continuous (fun t=>f (r-t)):=cf.comp (continuous_const.sub continuous_id)
  have ch:Continuous (fun t=>min t (r-t)*(deriv (logJacobiCutoff a b r) t)^2):=
    (continuous_id.min (continuous_const.sub continuous_id)).mul
      (((logJacobiCutoff_smooth ha hab r).continuous_deriv (by simp)).pow 2)
  have E: (∫t in (0:ℝ)..r,min t (r-t)*(deriv (logJacobiCutoff a b r) t)^2)≤
       ∫t in (0:ℝ)..r,2*(f t+f (r-t)):=by
     apply intervalIntegral.integral_mono_on hr (ch.intervalIntegrable 0 r)
       (((cf.add cg).const_mul 2).intervalIntegrable 0 r)
     intro t ht
     exact logJacobiCutoff_deriv_bound ha hab ht
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (cf.intervalIntegrable 0 r)
    (cg.intervalIntegrable 0 r),intervalIntegral.integral_comp_sub_left f r,sub_self,sub_zero] at E
  have H:=logJacobiRamp_energy_full ha hab hbr hM hbound
  change (∫t in (0:ℝ)..r,f t)≤_ at H
  calc
    _ ≤ 4*(∫t in (0:ℝ)..r,f t):=by linarith only [E]
    _ ≤ 4*(M^2/(Real.log b-Real.log a)):=mul_le_mul_of_nonneg_left H (by norm_num)
    _ = _:=by ring

theorem exists_logJacobiCutoff_small {r δ ε C:ℝ}(hr:0<r)(hδ:0<δ)(hε:0<ε)(hC:0≤C):
    ∃a b:ℝ,0<a∧a<b∧b≤δ∧2*b<r∧
      (∫t in (0:ℝ)..r,C*min t (r-t)*(deriv (logJacobiCutoff a b r) t)^2)<ε:=by
  obtain ⟨M,Mp,Mb⟩:=exists_bound_deriv_smoothTransition
  let b:=min δ (r/4)
  have bp:0<b:=lt_min hδ (by positivity)
  have bδ:b≤δ:=min_le_left _ _
  have br:2*b<r:=by linarith [min_le_right δ (r/4)]
  let N:=1+4*C*M^2/ε
  have Np:0<N:=by dsimp [N];positivity
  let a:=b*Real.exp (-N)
  have ap:0<a:=mul_pos bp (Real.exp_pos _)
  have ab:a<b:=by
    have he:Real.exp (-N)<1:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos Np)
    exact (mul_lt_mul_of_pos_left he bp).trans_eq (mul_one _)
  have H:=logJacobiCutoff_energy (r:=r) ap ab (by linarith [br,bp]) Mp Mb
  have E:Real.log b-Real.log a=N:=by
    dsimp [a]
    rw [Real.log_mul bp.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  rw [E] at H
  refine ⟨a,b,ap,ab,bδ,br,?_⟩
  have F: (fun t:ℝ=>C*min t (r-t)*(deriv (logJacobiCutoff a b r) t)^2)=
      fun t=>C*(min t (r-t)*(deriv (logJacobiCutoff a b r) t)^2):=by funext t;ring
  rw [F,intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left H hC).trans_lt ?_
  rw [show C*(4*M^2/N)=(4*C*M^2)/N by ring]
  apply (div_lt_iff₀ Np).mpr
  dsimp [N]
  rw [mul_add,mul_one, show ε*(4*C*M^2/ε)=4*C*M^2 by field_simp]
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

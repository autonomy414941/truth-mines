/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! # Logarithmic cutoffs at the collapsed polar endpoints

The genuine weighted cutoff cost with weight t tends to zero. The
smooth ramp is identically zero on a neighborhood of the endpoint;
there is no differentiation of log at zero and no pointwise assumption
about the derivative at the seam.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

def logJacobiRamp (a b t:ℝ):ℝ:=
  if 0<t then Real.smoothTransition ((Real.log t-Real.log a)/(Real.log b-Real.log a)) else 0

theorem logJacobiRamp_nonneg (a b t:ℝ):0≤logJacobiRamp a b t:=by
  unfold logJacobiRamp
  split <;> simp [Real.smoothTransition.nonneg]

theorem logJacobiRamp_le_one (a b t:ℝ):logJacobiRamp a b t≤1:=by
  unfold logJacobiRamp
  split <;> simp [Real.smoothTransition.le_one]

theorem logJacobiRamp_zero {a b t:ℝ}(ha:0<a)(hab:a<b)(ht:t≤a):
    logJacobiRamp a b t=0:=by
  unfold logJacobiRamp
  split_ifs with h
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log h ht))
        (sub_pos.mpr (Real.log_lt_log ha hab)).le)
  · rfl

theorem logJacobiRamp_one {a b t:ℝ}(ha:0<a)(hab:a<b)(ht:b≤t):
    logJacobiRamp a b t=1:=by
  rw [logJacobiRamp,ite_eq_left (ha.trans (hab.trans_le ht))]
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr (Real.log_lt_log ha hab))).mpr
  linarith [Real.log_le_log (ha.trans hab) ht]

theorem logJacobiRamp_smooth {a b:ℝ}(ha:0<a)(hab:a<b):ContDiff ℝ ∞ (logJacobiRamp a b):=by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht:0<t
  · have H:logJacobiRamp a b=ᶠ[𝓝 t] fun u=>Real.smoothTransition ((Real.log u-Real.log a)/(Real.log b-Real.log a)):=by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact ite_eq_left hu
    exact (Real.smoothTransition.contDiff.comp_contDiffAt t
      (((Real.contDiffAt_log (n:=∞)).mpr ht.ne').sub contDiffAt_const |>.div_const _)).congr_of_eventuallyEq H
  · have H:logJacobiRamp a b=ᶠ[𝓝 t] fun _=>0:=by
      filter_upwards [gt_mem_nhds (lt_of_le_of_lt (le_of_not_gt ht) ha)] with u hu
      exact logJacobiRamp_zero ha hab hu.le
    exact contDiffAt_const.congr_of_eventuallyEq H

theorem logJacobiRamp_deriv {a b t:ℝ}(ht:0<t):
    deriv (logJacobiRamp a b) t=
      deriv Real.smoothTransition ((Real.log t-Real.log a)/(Real.log b-Real.log a))*
        (t⁻¹/(Real.log b-Real.log a)):=by
  have D:HasDerivAt (fun u:ℝ=>(Real.log u-Real.log a)/(Real.log b-Real.log a))
      (t⁻¹/(Real.log b-Real.log a)) t:=
    ((Real.hasDerivAt_log ht.ne').sub_const _).div_const _
  have H:logJacobiRamp a b=ᶠ[𝓝 t] fun u=>Real.smoothTransition ((Real.log u-Real.log a)/(Real.log b-Real.log a)):=by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact ite_eq_left hu
  rw [H.deriv_eq]
  exact ((((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt).comp t D).deriv

theorem logJacobiRamp_deriv_zero_left {a b t:ℝ}(ha:0<a)(hab:a<b)(ht:t≤a):
    deriv (logJacobiRamp a b) t=0:=by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with u
  rw [logJacobiRamp_zero ha hab ht]
  exact logJacobiRamp_nonneg a b u

theorem logJacobiRamp_deriv_zero_right {a b t:ℝ}(ha:0<a)(hab:a<b)(ht:b≤t):
    deriv (logJacobiRamp a b) t=0:=by
  apply IsLocalMax.deriv_eq_zero
  filter_upwards with u
  rw [logJacobiRamp_one ha hab ht]
  exact logJacobiRamp_le_one a b u

theorem logJacobiRamp_energy {a b M:ℝ}(ha:0<a)(hab:a<b)(hM:0<M)
    (hbound:∀t:ℝ,|deriv Real.smoothTransition t|≤M):
    (∫t in a..b,t*(deriv (logJacobiRamp a b) t)^2)≤
      M^2/(Real.log b-Real.log a):=by
  let L:=Real.log b-Real.log a
  have Lp:0<L:=sub_pos.mpr (Real.log_lt_log ha hab)
  have hC:Continuous (fun t=>t*(deriv (logJacobiRamp a b) t)^2):=
    continuous_id.mul (((logJacobiRamp_smooth ha hab).continuous_deriv (by simp)).pow 2)
  have hD:ContinuousOn (fun t=>M^2/L^2*t⁻¹) (Icc a b):=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht=>(ha.trans_le ht.1).ne'))
  have hI:=intervalIntegral.integral_mono_on hab.le
    (hC.continuousOn.intervalIntegrable_of_Icc (μ:=volume) hab.le)
    (hD.intervalIntegrable_of_Icc (μ:=volume) hab.le)
  have E:∀t∈Icc a b,t*(deriv (logJacobiRamp a b) t)^2≤M^2/L^2*t⁻¹:=by
    intro t ht
    have tp:0<t:=ha.trans_le ht.1
    rw [logJacobiRamp_deriv tp]
    have he:t⁻¹/L≥0:=div_nonneg (inv_nonneg.mpr tp.le) Lp.le
    have G:|deriv Real.smoothTransition ((Real.log t-Real.log a)/L)*(t⁻¹/L)|≤M*(t⁻¹/L):=by
      rw [abs_mul,abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_right (hbound _) he
    calc
      _ ≤ t*(M*(t⁻¹/L))^2:=by
        have H:(deriv Real.smoothTransition ((Real.log t-Real.log a)/L)*(t⁻¹/L))^2≤(M*(t⁻¹/L))^2:=
          sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hM.le he)];exact G)
        exact mul_le_mul_of_nonneg_left H tp.le
      _ = _:=by field_simp [tp.ne',Lp.ne']
  have H:=hI E
  rw [intervalIntegral.integral_const_mul,integral_inv (by rw [uIcc_of_le hab.le];exact fun ht=>not_le_of_gt ha ht.1),
    Real.log_div (ha.trans hab).ne' ha.ne'] at H
  change _≤M^2/L^2*L at H
  change _≤M^2/L
  exact H.trans_eq (by field_simp [Lp.ne'])

theorem logJacobiRamp_energy_full {a b r M:ℝ}(ha:0<a)(hab:a<b)(hbr:b≤r)(hM:0<M)
    (hbound:∀t:ℝ,|deriv Real.smoothTransition t|≤M):
    (∫t in (0:ℝ)..r,t*(deriv (logJacobiRamp a b) t)^2)≤
      M^2/(Real.log b-Real.log a):=by
  let f:=fun t=>t*(deriv (logJacobiRamp a b) t)^2
  have hc:Continuous f:=continuous_id.mul (((logJacobiRamp_smooth ha hab).continuous_deriv (by simp)).pow 2)
  have h0:∫t in (0:ℝ)..a,f t=0:=by
    calc
      _=(∫t in (0:ℝ)..a,(0:ℝ)):=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le ha.le] at ht
        simp [f,logJacobiRamp_deriv_zero_left ha hab ht.2]
      _=0:=by simp
  have h1:∫t in b..r,f t=0:=by
    calc
      _=(∫t in b..r,(0:ℝ)):=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hbr] at ht
        simp [f,logJacobiRamp_deriv_zero_right ha hab ht.1]
      _=0:=by simp
  change (∫t in (0:ℝ)..r,f t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b r),
    ←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b),h0,h1,zero_add,add_zero]
  exact logJacobiRamp_energy ha hab hM hbound

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

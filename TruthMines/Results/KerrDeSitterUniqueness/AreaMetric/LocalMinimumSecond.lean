module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ScalarIntervalDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Second derivative test for the actual minimizing energy

Only local differentiability and the derivative of the first
derivative are needed. No convexity of the ambient energy or
smoothness of a distance function is assumed. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem localMinimum_second_nonneg {f:ℝ→ℝ}{c:ℝ}
    (minim:IsLocalMin f 0)
    (diff:∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ f t)
    (d₂:HasDerivAt (deriv f) c 0):0≤c := by
  by_contra! neg
  have d0:=minim.deriv_eq_zero
  have H:∀ᶠ t in 𝓝[>] (0:ℝ),deriv f t<0 :=by
    filter_upwards [d₂.tendsto_slope_zero_right.eventually (eventually_lt_nhds neg),self_mem_nhdsWithin] with t ht t0
    have tp:0<t:=t0
    simp only [zero_add,d0,sub_zero,smul_eq_mul] at ht
    by_contra! hn
    exact (not_lt.mpr (mul_nonneg (inv_nonneg.mpr tp.le) hn)) ht
  obtain ⟨b,hb,bb⟩:= (mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ)<1 by norm_num)).1 H
  have A:∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ f t ∧ f 0≤f t:=diff.and minim
  obtain ⟨r,r0,rB⟩:=Metric.mem_nhds_iff.mp A
  have bp:0<b:=hb
  let u:=min b r/2
  have u0:0<u:=by dsimp [u];positivity
  have ub:u<b:=by dsimp [u];exact (half_lt_self (lt_min bp r0)).trans_le (min_le_left _ _)
  have ur:u<r:=by dsimp [u];exact (half_lt_self (lt_min bp r0)).trans_le (min_le_right _ _)
  have inB(t:ℝ)(ht:t∈Icc 0 u):DifferentiableAt ℝ f t ∧ f 0≤f t:=by
    apply rB
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt ur
  obtain ⟨x,hx,E⟩:=exists_deriv_eq_slope f u0
    (fun x hx=>(inB x hx).1.continuousAt.continuousWithinAt)
    (fun x hx=>(inB x (Ioo_subset_Icc_self hx)).1.differentiableWithinAt)
  have nx:deriv f x<0:=bb ⟨hx.1,hx.2.trans ub⟩
  have nn:0≤(f u-f 0)/(u-0):=div_nonneg (sub_nonneg.mpr (inB u ⟨u0.le,le_rfl⟩).2)
    (sub_nonneg.mpr u0.le)
  linarith only [E,nx,nn]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # A smooth clipped radial potential

The clipping function is the primitive of an actual smooth bump equal
to one on the inner interval. Its derivative lies in [0,1], so
composing with it preserves the sharp speed bound and makes the
potential constant outside a larger radius. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Interval ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

def radiusBump (R : ℝ) (hR : 0<R) : ContDiffBump (0:ℝ) :=
  ⟨R,2*R,hR,by linarith⟩

def clippedRadius (R : ℝ) (hR : 0<R) (t : ℝ) :=
  ∫ s in (0:ℝ)..t,radiusBump R hR s

theorem clippedRadius_deriv (R : ℝ) (hR : 0<R) (t : ℝ) :
    HasDerivAt (clippedRadius R hR) (radiusBump R hR t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((radiusBump R hR).continuous.intervalIntegrable _ _)
    ((radiusBump R hR).continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
    (radiusBump R hR).continuous.continuousAt

theorem clippedRadius_contDiff (R : ℝ) (hR : 0<R) :
    ContDiff ℝ 1 (clippedRadius R hR) := by
  rw [show (1:ℕ∞ω)=0+1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun t=>(clippedRadius_deriv R hR t).differentiableAt,by simp,?_⟩
  rw [show deriv (clippedRadius R hR)=radiusBump R hR by
    funext t;exact (clippedRadius_deriv R hR t).deriv]
  exact (radiusBump R hR).contDiff

theorem clippedRadius_eq_self (R : ℝ) (hR : 0<R) {t : ℝ} (h0 : 0≤t) (ht : t≤R) :
    clippedRadius R hR t=t := by
  have E (s:ℝ) (hs:s∈uIcc (0:ℝ) t) : radiusBump R hR s=1 := by
    rw [uIcc_of_le h0] at hs
    apply (radiusBump R hR).one_of_mem_closedBall
    change dist s (0:ℝ)≤R
    simpa [Real.dist_eq,abs_of_nonneg hs.1] using hs.2.trans ht
  rw [clippedRadius,intervalIntegral.integral_congr E,intervalIntegral.integral_const]
  simp

theorem clippedRadius_saturated (R : ℝ) (hR : 0<R) {t : ℝ} (ht : 2*R≤t) :
    clippedRadius R hR t=clippedRadius R hR (2*R) := by
  let b:=radiusBump R hR
  have E (s:ℝ) (hs:s∈uIcc (2*R) t) : b s=0 := by
    rw [uIcc_of_le ht] at hs
    apply b.zero_of_le_dist
    change 2*R≤dist s (0:ℝ)
    have h0:0≤s:=le_trans (by positivity) hs.1
    simpa [Real.dist_eq,abs_of_nonneg h0] using hs.1
  have Z:(∫ s in 2*R..t,b s)=0 := by rw [intervalIntegral.integral_congr E];simp
  have A:=intervalIntegral.integral_add_adjacent_intervals (b.continuous.intervalIntegrable (μ:=volume) (0:ℝ) (2*R))
    (b.continuous.intervalIntegrable (μ:=volume) (2*R) t)
  change clippedRadius R hR (2*R)+(∫ s in 2*R..t,b s)=clippedRadius R hR t at A
  rw [Z,add_zero] at A
  exact A.symm

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

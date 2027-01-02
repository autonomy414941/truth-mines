module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ReflectedTangentTrap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Exact length of a distance-parametrized horizon meridian

If a globally minimizing regular bridge has been trapped on a
horizon, its vertical coordinate tends to the two axes. The
conformal area-energy equation then forces its full length to be the
horizon area integral. The mean-value argument needs neither a
global orientation choice nor differentiability at the collapsed
endpoints. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem vertical_horizon_length {d h:ℝ}(d0:0<d)(h0:0≤h)
    {W y:ℝ→ℝ}(Wc:Continuous W)(W0:∀s∈Icc 0 h,0≤W s)
    (yc:ContinuousOn y (Icc 0 d))(y0:y 0=0)(yd:y d=h)
    (dy:∀t∈Ioo 0 d,DifferentiableAt ℝ y t)
    (energy:∀t∈Ioo 0 d,W (y t)^2*(deriv y t)^2=1):
    d=∫s in (0:ℝ)..h,W s := by
  let P:=fun z:ℝ=>∫s in (0:ℝ)..z,W s
  have dP(t:ℝ):HasDerivAt P (W t) t:=
    intervalIntegral.integral_hasDerivAt_right (Wc.intervalIntegrable 0 t)
      Wc.aestronglyMeasurable.stronglyMeasurableAtFilter Wc.continuousAt
  let f:=fun t=>P (y t)
  have df(t:ℝ)(ht:t∈Ioo 0 d):HasDerivAt f (W (y t)*deriv y t) t:=
    (dP (y t)).comp t (dy t ht).hasDerivAt
  have pc:Continuous P:=continuous_iff_continuousAt.mpr fun s=>(dP s).continuousAt
  have fc:ContinuousOn f (Icc 0 d):=pc.comp_continuousOn yc
  have f0:f 0=0:=by simp [f,P,y0]
  have fh:f d=∫s in (0:ℝ)..h,W s:=by simp [f,P,yd]
  obtain ⟨t,ht,E⟩:=exists_deriv_eq_slope f d0 fc (fun t ht=>(df t ht).differentiableAt.differentiableWithinAt)
  rw [(df t ht).deriv,fh,f0,sub_zero,sub_zero] at E
  have L0:0≤∫s in (0:ℝ)..h,W s:=intervalIntegral.integral_nonneg h0 W0
  have S:((∫s in (0:ℝ)..h,W s)/d)^2=1:=by
    rw [←E,mul_pow]
    exact energy t ht
  have Ld:(∫s in (0:ℝ)..h,W s)/d=1:=by nlinarith only [S,div_nonneg L0 d0.le]
  exact (by simpa only [one_mul] using ((div_eq_iff d0.ne').mp Ld).symm)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

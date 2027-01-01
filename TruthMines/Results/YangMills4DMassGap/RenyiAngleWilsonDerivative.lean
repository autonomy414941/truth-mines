module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleTraceRates
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCouplingDerivative

/-! # Actual finite Wilson partition differentiation

The compact finite-volume exponential integral supplies the two coupling
derivatives without a trace-norm calculus assumption. To identify them
with the width-one insertion, the slab trace realization is still needed.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open _root_.MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-- Derivative of the actual Wilson partition function, with the canonical
Wilson action (the harmless additive plaquette-count normalization is kept). -/
theorem wilsonPartition_derivative (N : ℕ) (L : Fin 4→ℕ) [∀ μ,NeZero (L μ)]
    (b : ℝ) :
    HasDerivAt (partitionFunction N L)
      ((∫ U, -wilsonAction 1 U ∂wilsonMeasure N L b)*partitionFunction N L b) b := by
  have hbw (t : ℝ) (U : GaugeConfig N L) :
      boltzmannWeight t U = Real.exp (t * (-wilsonAction 1 U)) := by
    unfold boltzmannWeight wilsonAction
    simp only [one_mul,mul_neg]
  have h := TruthMines.Core.Probability.StatMech.hasDerivAt_compact_exp_integral
    (μ:=configHaar N L) (A:=fun U=>-wilsonAction 1 U)
    (F:=fun _ : GaugeConfig N L => (1:ℝ)) continuous_const
    (continuous_wilsonAction 1).neg b
  simp only [one_mul, ← hbw] at h
  change HasDerivAt (partitionFunction N L) _ b at h
  rw [integral_wilsonMeasure,wilsonExpectation,div_mul_cancel₀ _ (partitionFunction_pos N L b).ne']
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The derivative bound specialized to genuine finite Wilson boxes.
Only the actual trace and energy insertion realization are inputs; no
coupling derivative equality is assumed here. In applications the same
spatial periods are used at p and 2p. -/
theorem wilson_partition_angle_of_insertions (T : ThermalTransfer H)
    {p n : ℕ} (hp : 2+n<p) (A : H→L[ℂ]H)
    (L L' : Fin 4→ℕ) [∀ μ,NeZero (L μ)] [∀ μ,NeZero (L' μ)]
    (b : ℝ) (hP : partitionFunction 2 L b=T.Z p)
    (hQ : partitionFunction 2 L' b=T.Z (2*p))
    (hM : (∫ U, -wilsonAction 1 U ∂wilsonMeasure 2 L b)=(p:ℝ)*(T.mean p 1 A).re)
    (hM' : (∫ U, -wilsonAction 1 U ∂wilsonMeasure 2 L' b)=2*(p:ℝ)*(T.mean (2*p) 1 A).re)
    (hpos : 0<logPurity T p) :
    HasDerivAt (fun x=>angle (2*Real.log (partitionFunction 2 L x)-
      Real.log (partitionFunction 2 L' x)))
      (insertionContrast T p A/(2*Real.sqrt (Real.exp (logPurity T p/2)-1))) b ∧
    |insertionContrast T p A/(2*Real.sqrt (Real.exp (logPurity T p/2)-1))|≤
      (p:ℝ)*Real.sqrt (T.covariance p 1 n A).re := by
  have dP := wilsonPartition_derivative 2 L b
  have dQ := wilsonPartition_derivative 2 L' b
  rw [hM,hP] at dP
  rw [hM',hQ] at dQ
  exact partition_angle_covariance_of_trace_rates T hp A
    (partitionFunction 2 L) (partitionFunction 2 L') b hP hQ dP dQ hpos

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle

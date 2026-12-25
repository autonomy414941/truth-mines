module
public import TruthMines.Core.Analysis.LaplaceAnalytic
/-! # Analyticity of an absolutely exponentially dominated complex Laplace integral

The power series is taken in the original normed parameter space; no
separate-holomorphy-to-joint-holomorphy principle is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {E X:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace X]

/-- Absolute exponential moments on the *operator norm* give joint
analyticity in the complete parameter, with a multilinear power series. -/
theorem analyticOnNhd_laplace {μ:Measure X}(w:X→ℂ)(L:X→(E →L[ℂ] ℂ))
    (hw:StronglyMeasurable w)(hL:StronglyMeasurable L)
    (mom:∀R:ℝ,0≤R→Integrable (fun x=>‖w x‖*Real.exp (R*‖L x‖)) μ):
    AnalyticOnNhd ℂ (fun z:E=>∫x,w x*Complex.exp (L x z) ∂μ) univ:=by
  intro a _
  let c:=fun x=>w x*Complex.exp (L x a)
  have he (z:E):StronglyMeasurable (fun x=>L x z):=
    (ContinuousLinearMap.apply ℂ ℂ z).continuous.comp_stronglyMeasurable hL
  have hc:StronglyMeasurable c:=hw.mul (Complex.continuous_exp.comp_stronglyMeasurable (he a))
  let B:=fun x=>‖c x‖*Real.exp ‖L x‖
  have hB:Integrable B μ:=by
    apply (mom (‖a‖+1) (by positivity)).mono'
      (hc.norm.mul (Real.continuous_exp.comp_stronglyMeasurable hL.norm)).aestronglyMeasurable
    filter_upwards with x
    change ‖‖w x*Complex.exp (L x a)‖*Real.exp ‖L x‖‖≤_
    rw [Real.norm_of_nonneg (by positivity),norm_mul,Complex.norm_exp,mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h₁:=Complex.re_le_norm (L x a)
    have h₂:=(L x).le_opNorm a
    nlinarith
  apply TruthMines.Core.Analysis.LaplaceAnalytic.analyticAt_laplace_of_integrable_exp_margin
    μ L hL.aestronglyMeasurable w hw.aestronglyMeasurable a (r:=1) (by norm_num)
  simpa only [NNReal.coe_one,one_mul] using hB

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end

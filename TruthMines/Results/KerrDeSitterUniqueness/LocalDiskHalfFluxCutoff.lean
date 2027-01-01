/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenIdentity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Smooth cutoff for the upper half-disk divergence formula

The ordinary smooth transition multiplies the actual Euclidean field.
The extra divergence term is its true normal component times the
one-dimensional cutoff derivative. At the equator the cutoff is zero,
so the volume and sphere convergence require no equator-null assertion.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Topology.BrouwerDegree
open TruthMines.Core.MeasureTheory.SphereMeasure

def halfCutScale (n:ℕ):ℝ := (n:ℝ)+1

theorem halfCutScale_pos (n:ℕ):0<halfCutScale n:=by unfold halfCutScale; positivity

theorem halfCutScale_tendsto : Tendsto halfCutScale atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

def halfCutoff (n:ℕ)(z:Plane):ℝ:=Real.smoothTransition (halfCutScale n*z 1)

def halfCutoffRate (n:ℕ)(z:Plane):ℝ:=
  halfCutScale n*deriv Real.smoothTransition (halfCutScale n*z 1)

theorem halfCutoff_smooth (n:ℕ):ContDiff ℝ ∞ (halfCutoff n):=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff)

theorem halfCutoffRate_continuous (n:ℕ):Continuous (halfCutoffRate n):=
  continuous_const.mul (((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv
    (by simp)).comp (continuous_const.mul (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous))

theorem halfCutoff_nonneg (n:ℕ)(z:Plane):0≤halfCutoff n z:=Real.smoothTransition.nonneg _

theorem halfCutoff_le_one (n:ℕ)(z:Plane):halfCutoff n z≤1:=Real.smoothTransition.le_one _

theorem halfCutoff_tendsto (z:Plane):
    Tendsto (fun n=>halfCutoff n z) atTop (𝓝 (if 0<z 1 then (1:ℝ) else 0)):=by
  by_cases hz:0<z 1
  · simp only [hz,ite_true]
    apply tendsto_const_nhds.congr'
    have h:=halfCutScale_tendsto.eventually (eventually_ge_atTop ((z 1)⁻¹))
    filter_upwards [h] with n hn
    symm
    apply Real.smoothTransition.one_of_one_le
    calc
      1=(z 1)⁻¹*z 1:=by field_simp [hz.ne']
      _≤_:=mul_le_mul_of_nonneg_right hn hz.le
  · simp only [hz,ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    symm
    exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (halfCutScale_pos n).le (le_of_not_gt hz))

theorem halfCutoff_partial (n:ℕ)(z:Plane)(i:Fin 2):
    partialDeriv i (halfCutoff n) z=if i=1 then halfCutoffRate n z else 0:=by
  have hinner : HasFDerivAt (fun z:Plane=>halfCutScale n*z 1)
      (halfCutScale n • EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)) z:=
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).hasFDerivAt.const_mul _
  have h:HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (halfCutScale n*z 1))
      (halfCutScale n*z 1):=
    ((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt
  change fderiv ℝ (Real.smoothTransition ∘ fun w:Plane=>halfCutScale n*w 1) z (stdBasis i)=_
  rw [(h.comp_hasFDerivAt z hinner).fderiv]
  fin_cases i <;> simp [halfCutoffRate,stdBasis,mul_comm]

/-- Exact product divergence for the smoothed half-plane. -/
theorem halfCutoff_divergence (F:Plane→Plane)(hF:ContDiff ℝ ∞ F)(n:ℕ)(z:Plane):
    divergence (fun w=>halfCutoff n w • F w) z=
      halfCutoff n z*divergence F z+halfCutoffRate n z*F z 1:=by
  have hχ:=halfCutoff_smooth n
  have hS:ContDiff ℝ ∞ (fun w=>halfCutoff n w • F w):=hχ.smul hF
  rw [divergence_eq_sum_fderiv_coord (hS.differentiable (by simp) z),
    divergence_eq_sum_fderiv_coord (hF.differentiable (by simp) z)]
  change (∑ i:Fin 2,partialDeriv i (fun w=>(halfCutoff n w • F w) i) z)=
      halfCutoff n z*(∑ i:Fin 2,partialDeriv i (fun w=>F w i) z)+halfCutoffRate n z*F z 1
  have h (i:Fin 2):
      partialDeriv i (fun w=>(halfCutoff n w • F w) i) z=
        (if i=1 then halfCutoffRate n z else 0)*F z i+
          halfCutoff n z*partialDeriv i (fun w=>F w i) z:=by
    change partialDeriv i (fun w=>halfCutoff n w*F w i) z=_
    have hd:DifferentiableAt ℝ (fun w=>F w i) z:=
      ((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hF).differentiable (by simp) z
    rw [partialDeriv_mul (hχ.differentiable (by simp) z) hd,
      halfCutoff_partial]
  simp only [Fin.sum_univ_two,h,Fin.zero_ne_one,ite_false,ite_true,zero_mul,zero_add]
  ring

theorem halfFlux_continuous_divergence {F:Plane→Plane}(hF:ContDiff ℝ ∞ F):
    Continuous (divergence F):=by
  rw [show divergence F=(fun z=>∑ i:Fin 2,partialDeriv i (fun w=>F w i) z) from
    funext fun z=>divergence_eq_sum_fderiv_coord (hF.differentiable (by simp) z)]
  exact continuous_finsetSum _ fun i _=>
    ((((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hF).continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Dominated convergence of the bounded smooth half-plane cutoff,
for the actual given integration measure. -/
theorem tendsto_halfCutoff_integral {α:Type*}[MeasurableSpace α]
    (μ:Measure α)(v:α→Plane)(hv:Measurable v)(g:α→ℝ)(hg:Integrable g μ):
    Tendsto (fun n=>∫ x,halfCutoff n (v x)*g x ∂μ) atTop
      (𝓝 (∫ x in {x|0<v x 1},g x ∂μ)):=by
  have hm:MeasurableSet {x|0<v x 1}:=
    measurableSet_lt measurable_const ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable.comp hv)
  rw [←integral_indicator hm]
  apply tendsto_integral_of_dominated_convergence (fun x=>‖g x‖)
  · intro n
    exact (((halfCutoff_smooth n).continuous.measurable.comp hv).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact hg.norm
  · intro n
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (halfCutoff_nonneg n _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (halfCutoff_le_one n _)
  · filter_upwards with x
    have h: Tendsto (fun n=>halfCutoff n (v x)*g x) atTop (𝓝 ((if 0<v x 1 then (1:ℝ) else 0)*g x)) :=
      (halfCutoff_tendsto (v x)).mul tendsto_const_nhds
    convert h using 1
    by_cases hx:0<v x 1 <;> simp [indicator,hx]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalInterpolation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Exact path integration of the terminal partition response

The logarithmic modulus, rather than a global complex logarithm,
is used along an arbitrary differentiable path avoiding zeros.
This does not require the real interpolation segment to be
zero-free. No positive-measure interpretation is assigned to
the complex interpolation parameter. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.TerminalSignedGas

theorem logNorm_hasDerivAt {g:ℝ→ℂ}{v:ℂ}{t:ℝ}
    (hg:HasDerivAt g v t)(hn:g t≠0):
    HasDerivAt (fun s=>Real.log ‖g s‖) (v/g t).re t:=by
  let f:=fun s:ℝ=>g s/g t
  have hf:HasDerivAt f (v/g t) t:=hg.div_const _
  have hft:f t=1:=div_self hn
  have hs:f t∈Complex.slitPlane:=by rw [hft];simp [Complex.slitPlane]
  have hl:=((Complex.hasDerivAt_log hs).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hf
  have hL:HasDerivAt (fun s:ℝ=>Complex.log (f s)) (v/g t) t:=by
    convert hl using 1
    · rfl
    · simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,hft]
  have hR:HasDerivAt (fun s:ℝ=>(Complex.log (f s)).re+Real.log ‖g t‖) (v/g t).re t:=by
    simpa using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hL).add_const (Real.log ‖g t‖)
  apply hR.congr_of_eventuallyEq
  have hn' : ∀ᶠ s in 𝓝 t,g s≠0:=
    hg.continuousAt.eventually (isOpen_ne.mem_nhds hn)
  filter_upwards [hn'] with s h
  simp only [Complex.log_re,f,norm_div]
  rw [Real.log_div (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr hn)]
  ring

variable {A Ω:Type*}[DecidableEq A][Fintype A][MeasurableSpace Ω]

omit [DecidableEq A] in
theorem terminalPartitionRate_continuous (μ:Measure Ω)[IsFiniteMeasure μ]
    (G:SimpleGraph A)(Λ:Finset A)(u:Ω→InterpolationParams A)
    (hu:Measurable u){M:ℝ}(hb:∀ᵐ x ∂μ,‖u x‖≤M):
    Continuous (terminalPartitionRate μ G Λ u):=by
  have hd:Differentiable ℂ (terminalPartition μ G Λ u):=
    fun t=>(terminalPartition_hasDerivAt μ G Λ u hu hb t).differentiableAt
  have he:terminalPartitionRate μ G Λ u=deriv (terminalPartition μ G Λ u):=
    funext fun t=>(terminalPartition_hasDerivAt μ G Λ u hu hb t).deriv.symm
  rw [he]
  exact (hd.contDiff (n:=2)).continuous_deriv (by norm_num)

omit [DecidableEq A] in
theorem terminalPartition_path_log (μ:Measure Ω)[IsFiniteMeasure μ]
    (G:SimpleGraph A)(Λ:Finset A)(u:Ω→InterpolationParams A)
    (hu:Measurable u){M:ℝ}(hb:∀ᵐ x ∂μ,‖u x‖≤M)
    (γ v:ℝ→ℂ)(hγ:∀ t,HasDerivAt γ (v t) t)(hv:ContinuousOn v (Icc (0:ℝ) 1))
    (hn:∀ t∈Icc (0:ℝ) 1,terminalPartition μ G Λ u (γ t)≠0):
    (∫ t in 0..1,((terminalPartitionRate μ G Λ u (γ t)/
      terminalPartition μ G Λ u (γ t))*v t).re)=
      Real.log ‖terminalPartition μ G Λ u (γ 1)‖-Real.log ‖terminalPartition μ G Λ u (γ 0)‖:=by
  let Z:=terminalPartition μ G Λ u
  let D:=terminalPartitionRate μ G Λ u
  have hZ(t:ℂ):HasDerivAt Z (D t) t:=terminalPartition_hasDerivAt μ G Λ u hu hb t
  have hD:Continuous D:=terminalPartitionRate_continuous μ G Λ u hu hb
  have hZC:Continuous Z:=continuous_iff_continuousAt.mpr fun t=>(hZ t).continuousAt
  have hγC:Continuous γ:=continuous_iff_continuousAt.mpr fun t=>(hγ t).continuousAt
  have hlin(t:ℝ):HasDerivAt (fun s=>Z (γ s)) (D (γ t)*v t) t:=by
    have H:=((hZ (γ t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ t)
    convert H using 1
    · rfl
    · simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
  have hderiv(t:ℝ)(ht:t∈uIcc (0:ℝ) 1):
      HasDerivAt (fun s=>Real.log ‖Z (γ s)‖)
        ((D (γ t)/Z (γ t))*v t).re t:=by
    have H:=logNorm_hasDerivAt (hlin t) (hn t (by simpa [uIcc_of_le (by norm_num: (0:ℝ)≤1)] using ht))
    convert H using 1
    rw [div_mul_eq_mul_div]
  have hC:ContinuousOn (fun t=>((D (γ t)/Z (γ t))*v t).re) (Icc (0:ℝ) 1):=
    Complex.continuous_re.continuousOn.comp
      (((hD.comp hγC).continuousOn.div (hZC.comp hγC).continuousOn hn).mul hv)
      (mapsTo_univ _ _)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hC.intervalIntegrable_of_Icc (by norm_num))

end TruthMines.Results.YangMills4DMassGap.TerminalSignedGas
end

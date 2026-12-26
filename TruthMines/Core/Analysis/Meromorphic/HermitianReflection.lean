/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public noncomputable section
set_option autoImplicit false
open Complex Filter Set Topology
open scoped Classical ComplexConjugate
namespace TruthMines.Core.Analysis.Meromorphic

/-- Complex conjugation of both the value and the argument preserves
meromorphy and takes actual zeros on the real axis to actual zeros. -/
def hermitianReflect (f : ℂ→ℂ) (z : ℂ) : ℂ := conj (f (conj z))

theorem hermitianReflect_analyticAt {f : ℂ→ℂ} {z : ℂ}
    (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (hermitianReflect f) (conj z) := by
  obtain ⟨r,hr,hball⟩ := h.exists_ball_analyticOnNhd
  let U : Set ℂ := conj ⁻¹' Metric.ball z r
  have hU : U∈𝓝 (conj z) := by
    apply Complex.continuous_conj.continuousAt.preimage_mem_nhds
    simpa using Metric.ball_mem_nhds z hr
  apply DifferentiableOn.analyticAt _ hU
  intro w hw
  have h' := (hball (conj w) hw).differentiableAt.conj_conj
  exact (by simpa [hermitianReflect,Function.comp_def] using! h' :
    DifferentiableAt ℂ (hermitianReflect f) w).differentiableWithinAt

theorem hermitianReflect_meromorphicAt {f : ℂ→ℂ} {z : ℂ}
    (h : MeromorphicAt f z) : MeromorphicAt (hermitianReflect f) (conj z) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  convert hermitianReflect_analyticAt hn using 1
  funext w
  simp [hermitianReflect,smul_eq_mul,map_mul,map_pow,map_sub]

theorem hermitianReflect_meromorphicOn {f : ℂ→ℂ} (h : MeromorphicOn f univ) :
    MeromorphicOn (hermitianReflect f) univ := by
  intro z _
  simpa using hermitianReflect_meromorphicAt (h (conj z) (mem_univ _))

theorem hermitianReflect_analyticAt_real {f : ℂ→ℂ} (r : ℝ)
    (h : AnalyticAt ℂ f (r:ℂ)) : AnalyticAt ℂ (hermitianReflect f) (r:ℂ) := by
  simpa using hermitianReflect_analyticAt h

@[simp] theorem hermitianReflect_real {f : ℂ→ℂ} (r : ℝ) :
    hermitianReflect f (r:ℂ)=conj (f (r:ℂ)) := by simp [hermitianReflect]

end TruthMines.Core.Analysis.Meromorphic
end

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

/-- Hermitian reflection transports punctured-neighbourhood identities
at every real center. -/
private theorem eventually_real_conj {P : ℂ→Prop} (r : ℝ)
    (h : ∀ᶠ z in 𝓝[≠] (r:ℂ), P z) :
    ∀ᶠ z in 𝓝[≠] (r:ℂ), P (conj z) := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  have ht : Tendsto conj (𝓝 (r:ℂ)) (𝓝 (r:ℂ)) := by
    simpa using Complex.continuous_conj.tendsto (r:ℂ)
  filter_upwards [ht.eventually h] with z hz hzr
  apply hz
  change conj z ≠ (r:ℂ)
  intro he
  apply hzr
  simpa using congrArg conj he

/-- Hermitian reflection preserves the exact order (including
infinite order) of a meromorphic germ at every real point. -/
theorem hermitianReflect_meromorphicOrderAt_real {f : ℂ→ℂ} (r : ℝ)
    (hf : MeromorphicAt f (r:ℂ)) :
    meromorphicOrderAt (hermitianReflect f) (r:ℂ)=meromorphicOrderAt f (r:ℂ) := by
  have hrf : MeromorphicAt (hermitianReflect f) (r:ℂ) := by
    simpa using hermitianReflect_meromorphicAt hf
  by_cases htop : meromorphicOrderAt f (r:ℂ)=⊤
  · rw [htop,meromorphicOrderAt_eq_top_iff]
    have h := eventually_real_conj r (meromorphicOrderAt_eq_top_iff.mp htop)
    filter_upwards [h] with z hz
    simp [hermitianReflect,hz]
  · obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hn]
    obtain ⟨g,hga,hgn,hge⟩ :=
      (meromorphicOrderAt_eq_int_iff hf).mp hn.symm
    apply (meromorphicOrderAt_eq_int_iff hrf).mpr
    refine ⟨hermitianReflect g,hermitianReflect_analyticAt_real r hga,?_,?_⟩
    · simpa [hermitianReflect_real] using hgn
    · have hh := eventually_real_conj r hge
      filter_upwards [hh] with z hz
      simp only [hermitianReflect,hz,smul_eq_mul,map_mul,map_zpow₀,map_sub,
        Complex.conj_conj,Complex.conj_ofReal]


end TruthMines.Core.Analysis.Meromorphic
end

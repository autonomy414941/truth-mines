module

public import TruthMines.Results.RingSpinHolonomy.Statement.Jet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Isolation of zeros of a twice differentiable coefficient along the positive scales. -/
@[expose] public noncomputable section
open Matrix Complex Set Filter
open scoped Matrix.Norms.Operator Topology
namespace TruthMines.Results.RingSpinHolonomy

private lemma off_of_deriv {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f t ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0 := by
  by_cases he : f 0 = 0
  · obtain ⟨b, hb, hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    intro hz
    obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_zero ht.1 hf.continuousOn (he.trans hz.symm)
    exact (hm ⟨hx.1, hx.2.trans ht.2⟩) hx'
  · exact (hf.continuousAt.eventually_ne he).filter_mono nhdsWithin_le_nhds

private lemma real_isolated {f : ℝ → ℝ} (h : ContDiff ℝ 2 f)
    (h₂ : deriv (deriv f) 0 ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0 := by
  have h' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) h
  have h'' : ContDiff ℝ 0 (deriv (deriv f)) := ContDiff.deriv' (n := 0) h'
  exact off_of_deriv h.continuous (off_of_deriv h'.continuous
    ((h''.continuous.continuousAt.eventually_ne h₂).filter_mono nhdsWithin_le_nhds))

private lemma project_deriv (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ} (h : Differentiable ℝ f) :
    deriv (L ∘ f) = L ∘ deriv f := by
  funext t
  exact (L.hasFDerivAt.comp_hasDerivAt t (h t).hasDerivAt).deriv

/-- A complex coefficient with nonzero second derivative cannot have
positive zeros accumulating at zero. No analyticity is needed. -/
theorem isolated {f : ℝ → ℂ} (h : ContDiff ℝ 2 f)
    (h₂ : deriv (deriv f) 0 ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0 := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L (deriv (deriv f) 0) ≠ 0 := by
    by_contra! he
    exact h₂ (Complex.ext (he reCLM) (he imCLM))
  have h' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) h
  have hP : deriv (deriv (L ∘ f)) 0 ≠ 0 := by
    rw [project_deriv L (h.differentiable (by decide)),
      project_deriv L (h'.differentiable (by decide))]
    exact hL
  filter_upwards [real_isolated (L.contDiff.comp h) hP] with t ht
  exact fun he => ht (by simp [he])

end TruthMines.Results.RingSpinHolonomy

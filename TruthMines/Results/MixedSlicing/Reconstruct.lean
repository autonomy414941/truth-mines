module

public import TruthMines.Results.MixedSlicing.Observe

/-!
# Reconstructing a smoothed test from its projected tests
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}
variable {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def filterRay (d : ℕ) := 𝓕 (kernel (bell d))

lemma smooth_spectrum (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, smooth (bell d) f x ∂μ) =
      ∫ ξ, spectrum μ (filterRay d) (pack hs hf) ξ := by
  let u := fun x => (smooth (bell d) f x:ℂ)
  have hc := (smooth_diff (bell d) hf.continuous).continuous
  have hj : Continuous u := by unfold u; fun_prop
  have ht := hj.integrable_of_hasCompactSupport (μ := volume)
    ((smooth_compact (bell d) hs).comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  have hu : 𝓕 u = fun ξ => filterRay d ξ * 𝓕 (pack hs hf) ξ :=
    funext (smooth_fourier _ hs hf)
  have hi : Integrable (𝓕 u) := by
    rw [hu]
    exact ((filterRay d).memLp 2).integrable_mul ((𝓕 (pack hs hf)).memLp 2)
  have he := phase_pairing μ 1 hj ht hi
  have h1 (x : Space d) : back (1:Orth d) x = x := orthApply_one x
  have h2 (x : Space d) : turn (1:Orth d) x = x := by rw [turn,inv_one]; exact h1 _
  have hx := (Complex.reCLM.integral_comp_comm (phase_int μ 1 hi)).trans
    (congrArg Complex.reCLM he.symm)
  simp only [h1,h2,hu] at hx
  unfold u at hx
  rw [integral_complex_ofReal] at hx
  exact hx.symm

lemma reconstruction [NeZero d] (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, smooth (bell d) f x ∂μ) =
      surface d * ∫ g, observed μ (filterRay d) (pack hs hf) (axis g) ∂orthHaar d :=
  (smooth_spectrum μ hf hs).trans (polar_observation μ _ _).2

def dilation (μ : Measure (Space d)) (a : ℝ) := μ.map (a • ·)

instance dilation_prob (μ : Measure (Space d)) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (dilation μ a) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma observed_dilation (μ : Measure (Space d)) (a : ℝ) (F G : 𝓢(Space d,ℂ))
    (he : ‖e‖ = 1) :
    observed (dilation μ a) F G e = ∫ x, (beam F G e (a*⟪x,e⟫)).re ∂μ := by
  obtain ⟨B,hB,h⟩ := density_bound F G
  have hc : Continuous (beam F G e) := (h e he).osc_cont
  rw [observed,dilation,integral_map (by fun_prop) (by fun_prop)]
  simp only [real_inner_smul_left]

end TruthMines.MixedSlicing

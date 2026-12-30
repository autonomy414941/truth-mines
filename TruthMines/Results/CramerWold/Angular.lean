module

public import TruthMines.Results.CramerWold.Frequency

/-!
# Choosing a rotation by averaging the squared Fourier error
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} (μ ν : Measure (Space d))

/-- The spherical root-mean-square defect is at most D at each frequency radius. -/
structure Spectral (D : ℝ) : Prop where
  nn : 0 ≤ D
  bound : ∃ C : ℝ, ∀ ξ, defect μ ν ξ ≤ C
  rms : ∀ ξ : Space d, (∫ g, defect μ ν (turn g ξ)^2 ∂orthHaar d) ≤ D^2

def weight (K : 𝓢(Space d, ℂ)) (g : Orth d) (ξ : Space d) :=
  ‖𝓕 K ξ‖ * defect μ ν (turn g ξ)

lemma weight_nonneg (K : 𝓢(Space d, ℂ)) (g : Orth d) (ξ : Space d) :
    0 ≤ weight μ ν K g ξ := mul_nonneg (norm_nonneg _) (defect_nonneg ..)

variable {μ ν} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ} (h : Spectral μ ν D) (K : 𝓢(Space d, ℂ))

include h

lemma Spectral.square (g : Orth d) : Integrable (fun ξ => weight μ ν K g ξ^2) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ((square_int (𝓕 K)).mul_const (C^2)).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · unfold weight
    exact (((𝓕 K).continuous.measurable.norm.mul ((defect_measurable μ ν).comp
      (show Measurable (fun ξ => turn g ξ) by fun_prop))).pow_const 2).aestronglyMeasurable
  rw [Real.norm_of_nonneg (sq_nonneg _),weight,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (defect_nonneg ..) (hC _) _) (sq_nonneg _)

theorem Spectral.choose :
    ∃ g : Orth d, (∫ ξ, weight μ ν K g ξ^2) ≤ (∫ x, ‖K x‖^2) * D^2 := by
  let F (g : Orth d) (ξ : Space d) := weight μ ν K g ξ^2
  obtain ⟨C,hC⟩ := h.bound
  have hi : Integrable (Function.uncurry F) ((orthHaar d).prod volume) := by
    refine (((square_int (𝓕 K)).mul_const (C^2)).comp_snd (orthHaar d)).mono' ?_
      (ae_of_all _ fun z => ?_)
    · unfold Function.uncurry F weight
      apply Measurable.aestronglyMeasurable
      exact (((𝓕 K).continuous.measurable.comp measurable_snd).norm.mul
        ((defect_measurable μ ν).comp ((turn_cont continuous_fst continuous_snd).measurable))).pow_const 2
    dsimp only [Function.uncurry,F]
    rw [Real.norm_of_nonneg (sq_nonneg _),weight,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (defect_nonneg ..) (hC _) _) (sq_nonneg _)
  obtain ⟨g,hg⟩ := exists_le_integral hi.integral_prod_left
  refine ⟨g,hg.trans ?_⟩
  change (∫ g, ∫ ξ, F g ξ ∂volume ∂orthHaar d) ≤ _
  rw [integral_integral_swap hi,← SchwartzMap.integral_norm_sq_fourier,
    ← integral_mul_const]
  refine integral_mono hi.integral_prod_right ((square_int _).mul_const _) fun ξ => ?_
  simp only [F,weight,mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.rms ξ) (sq_nonneg _)

end TruthMines.CramerWold

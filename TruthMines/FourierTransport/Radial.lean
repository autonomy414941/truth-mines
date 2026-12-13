module

public import TruthMines.FourierTransport.Decay

/-!
# From spherical mean squares to weighted Fourier energy
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

variable {d : ℕ} {p D : ℝ} (μ ν : Measure (Space d))

def residual (ξ : Space d) := error μ ν ((2*π) • ξ)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

@[fun_prop] lemma residual_cont : Continuous (residual μ ν) := by
  unfold residual
  fun_prop

variable {μ ν}

def volumeFactor (d : ℕ) (p : ℝ) :=
  ((2*π)^p)^2 * ∫ ξ : Space d, decay 0 ξ

lemma volumeFactor_nn (d : ℕ) (p : ℝ) : 0 ≤ volumeFactor d p :=
  mul_nonneg (sq_nonneg _) (integral_nonneg (decay_nn _))

theorem radial_of_majorant (hp : 0 ≤ p) (h : ∀ ξ,
    decay p ξ * (∫ g, residual μ ν (turn g ξ)^2 ∂orthHaar d) ≤
      ((2*π)^p)^2 * decay 0 ξ * D^2) :
    (∫ ξ, decay p ξ * residual μ ν ξ ^ 2) ≤ volumeFactor d p * D^2 := by
  let F (g : Orth d) (ξ : Space d) := decay p ξ * residual μ ν (turn g ξ)^2
  have hi : Integrable (Function.uncurry F) ((orthHaar d).prod volume) := by
    refine (((decay_int hp).mul_const (2^2)).comp_snd (orthHaar d)).mono' ?_
      (ae_of_all _ fun z => ?_)
    · unfold Function.uncurry F
      fun_prop
    simp only [Function.uncurry,F,Real.norm_of_nonneg (mul_nonneg (decay_nn ..) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (error_le ..) _) (decay_nn ..)
  have he (g : Orth d) : (∫ ξ, F g ξ) = ∫ ξ, decay p ξ * residual μ ν ξ^2 := by
    rw [← (turn g).measurePreserving.integral_comp (turn g).toHomeomorph.measurableEmbedding
      (fun ξ => decay p ξ * residual μ ν ξ^2)]
    simp only [F,decay,LinearIsometryEquiv.norm_map]
  calc
    _ = ∫ g, ∫ ξ, F g ξ ∂volume ∂orthHaar d := by simp_rw [he]; simp
    _ = ∫ ξ, ∫ g, F g ξ ∂orthHaar d ∂volume := integral_integral_swap hi
    _ ≤ ∫ ξ : Space d, ((2*π)^p)^2 * decay 0 ξ * D^2 := by
      apply integral_mono hi.integral_prod_right (((decay_int le_rfl).const_mul _).mul_const _)
      intro ξ
      simp only [Function.uncurry,F,integral_const_mul]
      exact h ξ
    _ = _ := by rw [integral_mul_const,integral_const_mul,volumeFactor]

theorem Angular.radial (h : Angular μ ν p D) (hp : 0 ≤ p) :
    (∫ ξ, decay p ξ * residual μ ν ξ ^ 2) ≤ volumeFactor d p * D^2 := by
  refine radial_of_majorant hp (fun ξ => ?_)
  unfold residual
  have hv := h.bound ((2*π) • ξ)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow] at hv
  simp only [map_smul] at hv
  refine (mul_le_mul_of_nonneg_left hv (decay_nn p ξ)).trans ?_
  rw [mul_comm (D^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (decay_absorb hp ξ) (sq_nonneg _)

end TruthMines.FourierTransport

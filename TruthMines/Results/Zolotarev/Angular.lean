module

public import TruthMines.Results.Zolotarev.Average
public import TruthMines.Results.FourierTransport.Bump

/-!
# One rotation for an entire finite family of smoothing radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierTransport (bell)
open Finset
open scoped ContDiff

variable {d p : ℕ} {D : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def channel (μ ν : Measure (Space d)) (p : ℕ) (g : Orth d) (ξ : Space d) :=
  ‖𝓕 (kernel (bell d)) ξ‖ / freq ξ ^ p * ‖phase μ (turn g ξ) - phase ν (turn g ξ)‖

lemma channel_nn (μ ν : Measure (Space d)) (p : ℕ) (g : Orth d) (ξ : Space d) :
    0 ≤ channel μ ν p g ξ :=
  mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (freq_nonneg _) _)) (norm_nonneg _)

lemma channel_eq (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℕ) (g : Orth d) (ξ : Space d) (f : 𝓢(Space d,ℂ)) :
    ‖phase μ (turn g ξ) - phase ν (turn g ξ)‖ *
      (‖𝓕 (kernel (bell d)) ξ‖ * ‖𝓕 f ξ‖) = powerEnergy f p ξ * channel μ ν p g ξ := by
  by_cases hx : ξ = 0
  · simp [hx,phase,channel]
  have h : 0 < freq ξ := by unfold freq; positivity
  unfold channel powerEnergy
  field_simp

lemma channel_average (h : Angular μ ν p D) (ξ : Space d) :
    (∫ g, channel μ ν p g ξ ^ 2 ∂orthHaar d) ≤ ‖𝓕 (kernel (bell d)) ξ‖^2 * D^2 := by
  by_cases hx : ξ = 0
  · simp [hx,phase,channel]; positivity
  have hp : 0 < freq ξ := by unfold freq; positivity
  have he := h.bound ((2*π) • ξ)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),Real.rpow_natCast] at he
  simp only [map_smul,error] at he
  simp only [channel,mul_pow,integral_const_mul,phase]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  unfold freq
  field_simp

lemma channel_integrable (h : Angular μ ν p D) :
    Integrable (fun z : Space d × Orth d => channel μ ν p z.2 z.1 ^ 2)
      (volume.prod (orthHaar d)) ∧
    (∫ g, ∫ ξ, channel μ ν p g ξ ^ 2 ∂volume ∂orthHaar d) ≤
      (∫ x, ‖kernel (bell d) x‖^2) * D^2 := by
  let F (ξ : Space d) (g : Orth d) := channel μ ν p g ξ ^ 2
  have hi : Integrable (Function.uncurry F) (volume.prod (orthHaar d)) := by
    refine integrable_sections ?_ (fun _ _ => sq_nonneg _) ?_
      ((square_int (𝓕 (kernel (bell d)))).mul_const (D^2)) (ae_of_all _ (channel_average h))
    · unfold Function.uncurry F channel phase freq
      apply Measurable.aestronglyMeasurable
      fun_prop
    intro ξ
    unfold F channel phase
    exact compact_int (by fun_prop)
  refine ⟨hi,?_⟩
  rw [← SchwartzMap.integral_norm_sq_fourier,← integral_mul_const,← integral_integral_swap hi]
  exact integral_mono hi.integral_prod_left ((square_int _).mul_const _) (channel_average h)

end TruthMines.Zolotarev

module

public import TruthMines.Results.WeightedFourier.Compact
public import TruthMines.Results.WeightedFourier.Restore

/-!
# A transport modulus uniform over all nondecreasing moment weights
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical

variable {p : ℝ}

theorem Stop.transfer {d k : ℕ} [NeZero d] {W : Profile} {F K : ℝ} (C : Stop W F k)
    {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : 0 < p) (hμ : W.Fits p μ) (hν : W.Fits p ν)
    (h : ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧
      γ.fst = trunc μ (radius k) ∧ γ.snd = trunc ν (radius k) ∧
      radius k ^ p * (∫ z, dist z.1 z.2 ^ p ∂γ) ≤ K * F) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ p) η ∧
      ∫ z, dist z.1 z.2 ^ p ∂η ≤ (K + (2:ℝ)^p * 4) * F := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := h
  obtain ⟨hi,hc⟩ := C.restore hp hμ hν hl hr
  refine ⟨_,lift_prob ..,lift_left μ ν _ _ hl,lift_right μ ν _ _ hr,hi,hc.trans ?_⟩
  rw [add_mul,mul_assoc ((2:ℝ)^p)]
  exact add_le_add he le_rfl

/-- The constant is independent of the weight, even for discontinuous or
bounded weights. The data are only constrained in mean square on spheres. -/
theorem upper (d : ℕ) [NeZero d] (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Profile) {D : ℝ}, 0 < D →
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      W.Fits p μ → W.Fits p ν → Angular μ ν p D →
      ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        ∫ z, dist z.1 z.2 ^ p ∂η ≤ C * W.modulus (loss d / p) D := by
  obtain ⟨B,hB,hK⟩ := decay_bound (𝓕 (kernel (bell d))) p
  have hp' := zero_lt_one.trans_le hp
  have hm := half_pos d
  refine ⟨powerFactor p * estimate p (loss d) (cost d p B) + (2:ℝ)^p * 4,
    add_pos (mul_pos (powerFactor_pos _) (estimate_pos hp' hm (cost_pos _ _ hB)))
      (by positivity),?_⟩
  intro W D hD μ ν _ _ hμ hν h
  obtain ⟨k,hk⟩ := W.cut (div_pos hm hp') hD
  exact hk.transfer hp' hμ hν (hk.compact hp hD hμ hν h hB hK)

end TruthMines.WeightedFourier

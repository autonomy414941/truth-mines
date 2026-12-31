module

public import TruthMines.Results.CriticalFourierDisk.Ambient

/-!
# The critical Lorentz coupling and its logarithmic moment estimate
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical

/-- At every Fourier radius we only need the root-mean-square bound in angle.
One coupling pays the square sum for every lacunary family of thresholds. -/
theorem upper (d : ℕ) [NeZero d] {h : ℝ} (hh : 0 < h) (hp : 1 < h + loss d) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : ℝ),
      Inside μ 1 → Inside ν 1 → Angular μ ν h D →
      ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
        TailSquare γ (h + loss d) (K*D) ∧ Integrable (fun z => dist z.1 z.2 ^ (h + loss d)) γ ∧
        (0 < D → 1 ≤ depth D →
          (∫ z, dist z.1 z.2 ^ (h + loss d) ∂γ) ≤ C * D * √(depth D)) := by
  obtain ⟨B,hB,hk⟩ := decay_bound (𝓕 (kernel (bell d))) h
  let p := h + loss d
  let K := spectralCost d h B * multiplier d p * amplification p
  have hK : 0 < K :=
    mul_pos (mul_pos (spectral_pos d h hB) (multiplier_pos d p)) (amplification_pos hp)
  refine ⟨K,strongFactor p K,hK,by unfold strongFactor; positivity,?_⟩
  intro μ ν _ _ D hμ hν hA
  obtain ⟨α,hα,rfl⟩ := restrict_disk hμ
  obtain ⟨β,hβ,rfl⟩ := restrict_disk hν
  obtain ⟨γ,hγ,hl,hr,he⟩ := plan hp (estimate hA hh.le hB hk)
  refine ambient hp hK (congrArg realize hl) (congrArg realize hr) ?_
  have hT := he.tails hp
  rwa [show K * D = spectralCost d h B * D * multiplier d p * amplification p by
    unfold K; ring]

end TruthMines.CriticalFourierDisk

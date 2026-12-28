module

public import TruthMines.Results.FiveBody.Convergence

/-!
# Occupation estimate for second-order systems

The force can be singular off the paths. Neither a differentiable flow
nor a common lower bound on each path's radius of regularity is needed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [SFinite (volume : Measure E)] [Measure.IsAddLeftInvariant (volume : Measure E)]
    [Measure.OuterRegular (volume : Measure (E × E))]

theorem occupation {F : E → E} (hF : Measurable F) {G : E × E → ENNReal}
    (hG : Measurable G) {T : ℝ} {c : ENNReal} {s : Set (E × E)}
    (hs : ∀ z ∈ s, ∃ (τ A r : ℝ) (x u : ℝ → E), τ ≤ T ∧ (x 0,u 0) = z ∧
      Segment F x u τ A r ∧ c ≤ ∫⁻ t in Icc 0 τ, G (x t,u t)) :
    c * volume s ≤ (∫⁻ y, G y) * ENNReal.ofReal T := by
  apply LimitVolume.occupation (approx_measurable hF) (approx_preserving hF) hG
  intro z hz
  obtain ⟨τ,A,r,x,u,ht,rfl,hseg,hc⟩ := hs z hz
  exact ⟨τ,fun t => (x t,u t),ht,fun _ h => hseg.converges h,hc⟩

end Splitting
end TruthMines.FiveBody

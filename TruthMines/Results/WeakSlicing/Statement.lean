module

public import TruthMines.Core.Analysis.TransportDual.Sliced

/-!
# Statement: One coupling at the weak endpoint for sliced transport

Specification for `endpoint` and the rate constants shared with `MomentSlicing`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace TruthMines.WeakSlicing

def inflation : ℝ := 16 * 256 * 256

def surcharge : ℝ := 272 * inflation

def rateConstant : ℝ := 816 * surcharge

end TruthMines.WeakSlicing

namespace TruthMines.Results.WeakSlicing

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport

def Claim.endpoint : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d m : ℕ), 0 < m → m < d →
    ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = m →
    ∀ (μ ν : Measure (Disk d)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      (∀ t : ℝ, 0 < t → t^(m+1) * γ.real {z | t ≤ dist z.1 z.2} ≤
        C^(m+1) * sliced μ ν V) ∧
      (Even m → (∫ z, dist z.1 z.2 ^ (m+1) ∂γ) ≤ C^(m+1) * sliced μ ν V)

end TruthMines.Results.WeakSlicing

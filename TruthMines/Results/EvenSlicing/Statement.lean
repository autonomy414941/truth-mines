module

public import TruthMines.Core.Analysis.TransportDual.Sliced

/-! # Statement: A dimension-free sliced transport endpoint in even codimension. -/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.EvenSlicing

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport

def Claim.endpoint : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d m : ℕ), 0 < m → m < d → Even m →
    ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = m →
    ∀ (μ ν : Measure (Disk d)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      full μ ν (m+1) ≤ C^(m+1) * sliced μ ν V

end TruthMines.Results.EvenSlicing

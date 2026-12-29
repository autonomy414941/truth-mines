module

public import TruthMines.Results.EvenSlicing.Comparison

/-!
# A simultaneous endpoint with an absolute constant
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

/-- No dimension or codimension enters the choice of C. The two quantities
use the continuous dual on the Euclidean unit ball. The Haar average keeps
the orthogonal complement of V in randomly rotated coordinates. -/
theorem endpoint : ∃ C : ℝ, 0 < C ∧
    ∀ (d m : ℕ), 0 < m → m < d → Even m →
    ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = m →
    ∀ (μ ν : Measure (Disk d)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      full μ ν (m+1) ≤ C^(m+1) * sliced μ ν V := by
  refine ⟨Slice.comparisonConstant, Slice.comparisonConstant_pos, ?_⟩
  rintro d m hm hd ⟨j,hj⟩ V hv μ ν hμ hν
  have : NeZero d := ⟨by omega⟩
  have h : m = 2*j := by omega
  let A : Slice d j := ⟨V,by omega,hv.trans h,by omega⟩
  rw [h]
  exact A.comparison μ ν

end TruthMines.EvenSlicing

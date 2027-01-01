module

public import TruthMines.Core.NumberTheory.Arith.Scale.Natural
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-! # Exponential scale of the existing free natural-number sampling -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.ExpScale

open TruthMines.Core.Combinatorics.Words (Sampling along_le)

/-- Use the chosen free ultrafilter, with the natural index as real scale. -/
def samplingScale [Sampling] : TruthMines.Core.NumberTheory.Transcendence.ExpScale ℕ :=
  Arith.natScale Sampling.filter (h := id) (Filter.tendsto_id.mono_left along_le)

end TruthMines.Core.NumberTheory.Transcendence.ExpScale

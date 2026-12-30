module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.ExpScale
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-! # Exponential scale of the existing free natural-number sampling -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.ExpScale

open TruthMines.Core.Combinatorics.Words (Sampling along_le)

/-- Use the chosen free ultrafilter, with the natural index as real scale. -/
def samplingScale [Sampling] : TruthMines.Core.NumberTheory.Transcendence.ExpScale ℕ :=
  ⟨Sampling.filter, fun n => n, tendsto_natCast_atTop_atTop.mono_left along_le⟩

end TruthMines.Core.NumberTheory.Transcendence.ExpScale

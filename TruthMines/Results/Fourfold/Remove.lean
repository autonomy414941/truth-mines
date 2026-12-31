module

public import TruthMines.Results.Fourfold.Primitive

/-! Compatibility import for the shared Euler-boundary estimates. -/

@[expose] public section
namespace TruthMines.Results.Fourfold
export TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk (log_estimate zero_estimate)
end TruthMines.Results.Fourfold

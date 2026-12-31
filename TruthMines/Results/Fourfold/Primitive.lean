module

public import TruthMines.Results.Fourfold.Statement
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk

/-! Compatibility import for the shared zero-free disk estimate. -/

@[expose] public section
namespace TruthMines.Results.Fourfold
export TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk (small_log_derivative)
end TruthMines.Results.Fourfold

module

public import TruthMines.Results.Fourfold.Remove

/-! Compatibility import for the shared convergent weighted bounds. -/

@[expose] public section
namespace TruthMines.Results.Fourfold
export TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk (Bound companion_bound target_bound)
namespace Bound
export TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk.Bound (add scale constant reject)
end Bound
end TruthMines.Results.Fourfold

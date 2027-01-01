module

public import TruthMines.Results.AvramovComplexityCodepth.Statement
public import TruthMines.Core.RingTheory.LocalHomological.Codepth.ComplexityBound

@[expose] public section

namespace TruthMines.Results.AvramovComplexityCodepth

/-- The adopted proof is the identical general native Core theorem. -/
theorem complexity_le_codepth_proof : Claim.complexity_le_codepth :=
  TruthMines.Core.RingTheory.LocalHomological.Codepth.complexity_le_codepth

end TruthMines.Results.AvramovComplexityCodepth

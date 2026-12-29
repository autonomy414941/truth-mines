module

public import TruthMines.Results.AvramovComplexityCodepth.Statement
public import TruthMines.Results.AvramovComplexityCodepth.Proof

namespace TruthMines.Results.AvramovComplexityCodepth

/-- Avramov's complexity–codepth problem, without extra hypotheses on the
Noetherian local ring or the finite module. -/
public theorem complexity_le_codepth : Claim.complexity_le_codepth :=
  complexity_le_codepth_proof

end TruthMines.Results.AvramovComplexityCodepth

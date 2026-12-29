module

public import TruthMines.Results.LocalBettiGrowth.Statement
public import TruthMines.Core.RingTheory.LocalHomological.GrowthBound

@[expose] public section

namespace TruthMines.Results.LocalBettiGrowth

/-- The adopted result now follows from the identical native Core theorem. -/
theorem uniformPolynomialMultiplicityProof : Claim.uniformPolynomialMultiplicity :=
  TruthMines.Core.RingTheory.LocalHomological.uniformPolynomialMultiplicity

end TruthMines.Results.LocalBettiGrowth

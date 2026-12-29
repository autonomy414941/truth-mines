module

public import TruthMines.Results.LocalBettiGrowth.Statement
public import TruthMines.Results.LocalBettiGrowth.GrowthBound

namespace TruthMines.Results.LocalBettiGrowth

/-- Universal polynomial multiplicity at every exponential upper growth
rate for native local Betti numbers. -/
public theorem uniformPolynomialMultiplicity : Claim.uniformPolynomialMultiplicity :=
  uniformPolynomialMultiplicityProof

end TruthMines.Results.LocalBettiGrowth

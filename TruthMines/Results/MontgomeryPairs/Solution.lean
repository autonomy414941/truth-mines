module

public import TruthMines.Results.MontgomeryPairs.Statement
import TruthMines.Results.MontgomeryPairs.Averages
import TruthMines.Results.MontgomeryPairs.Application

/-!
# Proofs for Montgomery Pair-Correlation Long Averages
-/

namespace TruthMines.Results.MontgomeryPairs

public theorem long_averages : Claim.long_averages :=
  fun h => long_averages_proof h

public theorem zeta_long_averages : Claim.zeta_long_averages :=
  fun hz hw hd hf hc => Xu.zeta_long_averages hz hw hd hf hc

end TruthMines.Results.MontgomeryPairs

module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.Statement
import TruthMines.Results.ABN24SuperpolynomialBarrier.UniformCircuitBarrier

/-!
# The ABN24 circuit-independent output-soundness barrier
-/

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

/-- For any allowed schedules, one family separates full output marginals at every inverse-power
parent energy-density threshold, including the averaged bulk penalty in the stated regime. -/
public theorem abn24_superpolynomial_soundness_barrier :
    Claim.abn24_superpolynomial_soundness_barrier :=
  uniformCircuitBarrier

end TruthMines.Results.ABN24SuperpolynomialBarrier

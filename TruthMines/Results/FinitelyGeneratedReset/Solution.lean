module

public import TruthMines.Results.FinitelyGeneratedReset.Statement
import TruthMines.Results.FinitelyGeneratedReset.Necessity

/-!
# Counterexamples to the proposed `n - 1` bound for finitely generated automata
-/

namespace TruthMines.Results.FinitelyGeneratedReset

public theorem finitely_generated_reset : Claim.finitely_generated_reset :=
  finitely_generated_reset_aux

end TruthMines.Results.FinitelyGeneratedReset

module

public import TruthMines.Probability.EwensOscillation.Statement
import TruthMines.Probability.EwensOscillation.Proof.Transform

/-!
# Proofs of Oscillation for the Ewens Invariant-Set Problem
-/

namespace TruthMines.Probability.EwensOscillation

public theorem exceptional_finite : Claim.exceptional_finite :=
  exceptional_finite_proof

public theorem exceptional_countable : Claim.exceptional_countable :=
  exceptional_countable_proof

end TruthMines.Probability.EwensOscillation

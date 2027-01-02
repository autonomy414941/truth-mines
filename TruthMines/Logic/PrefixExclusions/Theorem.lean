module

public import TruthMines.Logic.PrefixExclusions.Statement
import TruthMines.Logic.PrefixExclusions.Proof.Diagonal

/-!
# Proofs for Krajíček's Prefix-Exclusion Question (Problem 2.4)
-/

namespace TruthMines.Logic.PrefixExclusions

public theorem negative_answer : Claim.negative_answer :=
  negative_answer_proof

public theorem problem_2_4 : Claim.problem_2_4 :=
  problem_2_4_proof

end TruthMines.Logic.PrefixExclusions

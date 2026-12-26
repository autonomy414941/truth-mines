module

public import TruthMines.Results.ExponentialSubspace.Statement
import TruthMines.Results.ExponentialSubspace.Main

/-!
# Solution: The Subspace Theorem for values of rational Taylor exponential sums
-/

noncomputable section

namespace TruthMines.Results.ExponentialSubspace

public theorem subspace_theorem : Claim.subspace_theorem :=
  TruthMines.ExponentialSubspace.subspace_theorem

public theorem integerProduct : Claim.integerProduct :=
  TruthMines.ExponentialSubspace.integerProduct

public theorem exp_rat_mem : Claim.exp_rat_mem :=
  TruthMines.ExponentialSubspace.exp_rat_mem

public theorem symmetric_pair_mem : Claim.symmetric_pair_mem :=
  fun hz => TruthMines.ExponentialSubspace.symmetric_pair_mem hz

end TruthMines.Results.ExponentialSubspace

module

public import TruthMines.Results.IrvingNumbers.Statement
import TruthMines.Results.IrvingNumbers.FactorialBound

namespace TruthMines.Results.IrvingNumbers

public theorem constant_le : Claim.constant_le :=
  fun ha => constant_le_proof ha

public theorem irving_bound : Claim.irving_bound :=
  fun hr χ av => irving_bound_proof hr χ av

public theorem irving_fixed_arity : Claim.irving_fixed_arity :=
  fun r hr => irving_fixed_arity_proof r hr

end TruthMines.Results.IrvingNumbers

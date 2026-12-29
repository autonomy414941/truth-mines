module

public import TruthMines.Results.FlatMarginal.Statement
import TruthMines.Results.FlatMarginal.TraceStep

namespace TruthMines.Results.FlatMarginal

/-- An extra direction in the union of the ranges cannot disappear
on deleting a register smaller than the ensemble bound. -/
public theorem firstRegister : Claim.firstRegister := by
  intro I S J E _ _ _ _ _ _ _ _ v B η c he he' hc hv hb hp hf hne
  exact first_bound hv hb hp hc he he' hf hne

end TruthMines.Results.FlatMarginal

module

public import TruthMines.Results.HybridDensity.Statement
import TruthMines.Results.HybridDensity.Count

/-! # Hybrid density for entire admissible Euler products -/

@[expose] public section

namespace TruthMines.Results.HybridDensity

theorem hybridDensity : Claim.hybridDensity :=
  fun _ hd _ hf _ _ h₀ hε => all_heights hd hf h₀ hε

end TruthMines.Results.HybridDensity

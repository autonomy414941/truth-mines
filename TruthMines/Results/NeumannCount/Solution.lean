module

public import TruthMines.Results.NeumannCount.Statement
import TruthMines.Results.NeumannCount.Counting

/-!
# Solution for Dimension-Free Neumann Counting Bound
-/

namespace TruthMines.Results.NeumannCount

public theorem neumann_quarter : Claim.neumann_quarter := by
  intro d k _ Ω hΩ hv Λ hΛ hk
  exact neumann_quarter_proof hΩ hv hΛ hk

end TruthMines.Results.NeumannCount

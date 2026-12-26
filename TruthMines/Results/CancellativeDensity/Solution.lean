module

public import TruthMines.Results.CancellativeDensity.Statement
import TruthMines.Results.CancellativeDensity.Growth

/-!
# Growth rate of uniform cancellative pairs
-/

noncomputable section

namespace TruthMines.Results.CancellativeDensity

public theorem finite_bounds : Claim.finite_bounds :=
  fun hn hk ↦ TruthMines.Cancellative.Density.finite_bounds hn hk

/-- Sharp exponential rate of the maximum product. -/
public theorem uniform_rate : Claim.uniform_rate :=
  by intro k p hk hp; exact TruthMines.Cancellative.Density.uniform_rate k hk hp

end TruthMines.Results.CancellativeDensity

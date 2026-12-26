module

public import TruthMines.Results.LogFreeDensity.Statement
import TruthMines.Results.LogFreeDensity.Combined

/-! # Log-free hybrid zero density from a prime-power second moment -/

@[expose] public section

namespace TruthMines.Results.LogFreeDensity

theorem logFreeDensity : Claim.logFreeDensity := combined

end TruthMines.Results.LogFreeDensity

module

public import TruthMines.Results.HybridDensity.Statement
import TruthMines.Results.HybridDensity.Combined

/-! # Log-free hybrid zero density from a prime-power second moment -/

namespace TruthMines.Results.HybridDensity

public theorem logFreeDensity : Claim.logFreeDensity := LogFree.combined

end TruthMines.Results.HybridDensity

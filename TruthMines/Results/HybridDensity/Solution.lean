module

public import TruthMines.Results.HybridDensity.Statement
import TruthMines.Results.HybridDensity.Combined
-- The independent model check in papers/hybrid-density/Witness.lean uses
-- Core's normalized completion. Paper files are checked from source after
-- the package build, so include that dependency in the build closure.
import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Completion

/-! # Log-free hybrid zero density from a prime-power second moment -/

namespace TruthMines.Results.HybridDensity

public theorem logFreeDensity : Claim.logFreeDensity := LogFree.combined

end TruthMines.Results.HybridDensity

module

public import TruthMines.Results.CuspidalDensity.Statement
import TruthMines.Results.CuspidalDensity.Lengths
-- The scoped CI build only builds the import closure of the Results
-- targets. The separate source audit of papers/cuspidal-density/Witness.lean
-- then needs these three object files. These imports are private. The
-- analytic proof in Lengths does not use the Dirichlet example.
import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.CompletedContour
import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Weight
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth

/-! # Uniform zero density for families with positive semidefinite Euler logarithms -/

namespace TruthMines.Results.CuspidalDensity

public theorem cuspidalDensity : Claim.cuspidalDensity := uniform_density

end TruthMines.Results.CuspidalDensity

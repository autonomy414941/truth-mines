module

public import TruthMines.Results.IntegralOrbits.Statement
import TruthMines.Results.IntegralOrbits.Results

/-!
# Proofs for Two Integral Orbits in Every Genus at Least Two
-/

namespace TruthMines.Results.IntegralOrbits

/-- Every genus at least two occurs. The two orbits are separated
even with projective substitutions over the algebraic closure. -/
public theorem integral_orbits : Claim.integral_orbits :=
  fun g hg => _root_.IntegralOrbits.integral_orbits g hg

end TruthMines.Results.IntegralOrbits

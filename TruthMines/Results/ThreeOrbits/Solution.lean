module

public import TruthMines.Results.ThreeOrbits.Statement
import TruthMines.Results.ThreeOrbits.Results

/-!
# Proofs for Counterexamples to Granville's Three-Orbit Prediction
-/

namespace TruthMines.Results.ThreeOrbits

/-- The models cover every genus at least two. The separation test
even allows projective symmetries over the algebraic closure. -/
public theorem three_orbits : Claim.three_orbits :=
  fun g hg => _root_.ThreeOrbits.three_orbits g hg

end TruthMines.Results.ThreeOrbits

module

public import TruthMines.Results.SquarefreeBoxes.Statement
import TruthMines.Results.SquarefreeBoxes.Results

/-!
# Proofs for Squarefree Values in Arbitrary Rectangles
-/

namespace TruthMines.Results.SquarefreeBoxes

/-- The error in the count is bounded by the sum of absolute discrepancies.
The latter compares the count at each squarefree modulus, excluding zeros,
with the prediction from complete residue classes. -/
public theorem results : Claim.results :=
  fun {_} [_] [_] {_} hF {_} he => _root_.SquarefreeBoxes.results hF he

/-- For **every** rectangle with sides at least S the relative error
is bounded in terms of S alone. The implied constant depends on F
and ε. There is no upper bound on the other side lengths. -/
public theorem rectangles : Claim.rectangles :=
  fun {_} [_] [_] {_} hF {_} he => _root_.SquarefreeBoxes.rectangles hF he

/-- Strong density, with all side lengths tending to infinity independently. -/
public theorem strong_density : Claim.strong_density :=
  fun {_} [_] [_] {_} hF => _root_.SquarefreeBoxes.strong_density hF

end TruthMines.Results.SquarefreeBoxes

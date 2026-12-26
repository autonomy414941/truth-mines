module

public import TruthMines.Results.CMLehmer.Statement
import TruthMines.Results.CMLehmer.Bound

/-!
# Solutions for the Quantitative Relative Height Bound over the Maximal CM Field
-/

namespace TruthMines.Results.CMLehmer

public theorem totally_real_relative_lehmer : Claim.totally_real_relative_lehmer :=
  fun {_} hx ho => totally_real_relative_lehmer_proof hx ho

end TruthMines.Results.CMLehmer

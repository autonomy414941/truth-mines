module

public import TruthMines.Results.RelativeLehmer.Statement
import TruthMines.Results.RelativeLehmer.Exponent

/-!
# Solutions for the Near-Linear Relative Lehmer Exponent over Totally p-adic Fields
-/

namespace TruthMines.Results.RelativeLehmer

public theorem relative_lehmer_bound : Claim.relative_lehmer_bound :=
  fun p {_} hx => relative_lehmer_bound_proof p hx

public theorem relative_lehmer_exponent : Claim.relative_lehmer_exponent :=
  fun p {_} he => relative_lehmer_exponent_proof p he

end TruthMines.Results.RelativeLehmer

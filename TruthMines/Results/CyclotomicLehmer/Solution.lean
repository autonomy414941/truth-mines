module

public import TruthMines.Results.CyclotomicLehmer.Statement
import TruthMines.Results.CyclotomicLehmer.Exponent

/-!
# Solutions for the Near-Linear Lehmer Exponent over the Cyclotomic Compositum
-/

namespace TruthMines.Results.CyclotomicLehmer

public theorem cyclotomic_lehmer_bound : Claim.cyclotomic_lehmer_bound :=
  fun p {_} hx => cyclotomic_lehmer_bound_proof p hx

public theorem cyclotomic_lehmer_exponent : Claim.cyclotomic_lehmer_exponent :=
  fun p {_} he => cyclotomic_lehmer_exponent_proof p he

end TruthMines.Results.CyclotomicLehmer

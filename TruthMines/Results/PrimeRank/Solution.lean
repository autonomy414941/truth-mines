module

public import TruthMines.Results.PrimeRank.Statement
import TruthMines.Results.PrimeRank.Gap

/-!
# Solutions for Non-Convergence of Analytic Rank Modulo Primes
-/

namespace TruthMines.Results.PrimeRank

public theorem lower_limit : Claim.lower_limit :=
  fun r => lower_limit_proof r

public theorem upper_limit : Claim.upper_limit :=
  fun r => upper_limit_proof r

public theorem gap : Claim.gap :=
  fun r => gap_proof r

public theorem no_limit : Claim.no_limit :=
  fun a => no_limit_proof a

end TruthMines.Results.PrimeRank

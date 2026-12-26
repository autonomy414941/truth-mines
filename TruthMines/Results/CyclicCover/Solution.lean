module

public import TruthMines.Results.CyclicCover.Statement
import TruthMines.Results.CyclicCover.Oscillation
import TruthMines.Results.CyclicCover.Comparison

/-!
# Solutions for Oscillation of Analytic Rank along Finite-Field Extensions
-/

namespace TruthMines.Results.CyclicCover

public theorem family : Claim.family :=
  fun F _ _ {_ _ _} hp hs hn => family_proof F hp hs hn

public theorem oscillation : Claim.oscillation :=
  fun F _ _ {_ _} hs hn => oscillation_proof F hs hn

public theorem linear_lower : Claim.linear_lower :=
  fun F _ _ {_ _} hs hc h => linear_lower_proof F hs hc h

public theorem unbounded : Claim.unbounded :=
  fun F _ _ {_} hc => unbounded_proof F hc

end TruthMines.Results.CyclicCover

module

public import TruthMines.Results.AnalyticSpread.Statement
import TruthMines.Results.AnalyticSpread.Fakhari

/-!
# Solutions for Stanley Depth and Analytic Spread (Seyed Fakhari's Conjecture 2.6)
-/

namespace TruthMines.Results.AnalyticSpread

public theorem fakhari : Claim.fakhari :=
  fun G hG => fakhari_proof G hG

end TruthMines.Results.AnalyticSpread

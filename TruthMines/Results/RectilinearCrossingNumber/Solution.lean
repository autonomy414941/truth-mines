module

public import TruthMines.Results.RectilinearCrossingNumber.Statement
import TruthMines.Results.RectilinearCrossingNumber.WitnessK70
import TruthMines.Results.RectilinearCrossingNumber.WitnessK74
import TruthMines.Results.RectilinearCrossingNumber.WitnessK78
import TruthMines.Results.RectilinearCrossingNumber.WitnessK85
import TruthMines.Results.RectilinearCrossingNumber.WitnessK94
import TruthMines.Results.RectilinearCrossingNumber.WitnessK96
import TruthMines.Results.RectilinearCrossingNumber.WitnessK98

/-!
# Solution for the Rectilinear Crossing Number `cr_bar(K_n)`
-/

namespace TruthMines.Results.RectilinearCrossingNumber

public theorem rectilinearCrossingBound70 : Claim.rectilinearCrossingBound70 :=
  rectilinearCrossing_K70_le_339235

public theorem rectilinearCrossingBound74 : Claim.rectilinearCrossingBound74 :=
  rectilinearCrossing_K74_le_426372

public theorem rectilinearCrossingBound78 : Claim.rectilinearCrossingBound78 :=
  rectilinearCrossing_K78_le_529257

public theorem rectilinearCrossingBound85 : Claim.rectilinearCrossingBound85 :=
  rectilinearCrossing_K85_le_752963

public theorem rectilinearCrossingBound94 : Claim.rectilinearCrossingBound94 :=
  rectilinearCrossing_K94_le_1136549

public theorem rectilinearCrossingBound96 : Claim.rectilinearCrossingBound96 :=
  rectilinearCrossing_K96_le_1238547

public theorem rectilinearCrossingBound98 : Claim.rectilinearCrossingBound98 :=
  rectilinearCrossing_K98_le_1347486

end TruthMines.Results.RectilinearCrossingNumber

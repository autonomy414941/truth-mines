module

public import TruthMines.Results.RingSpinMoments.Statement
import TruthMines.Results.RingSpinMoments.Obstruction

namespace TruthMines.Results.RingSpinMoments

public theorem no_parallel_line : Claim.no_parallel_line :=
  fun _ _ _ _ _ _ h ha => h.no_line ha

end TruthMines.Results.RingSpinMoments

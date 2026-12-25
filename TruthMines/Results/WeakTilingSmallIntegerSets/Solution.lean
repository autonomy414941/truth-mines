module

public import TruthMines.Results.WeakTilingSmallIntegerSets.Statement
import TruthMines.Results.WeakTilingSmallIntegerSets.SevenPointTiles

set_option autoImplicit false

namespace TruthMines.Results.WeakTilingSmallIntegerSets

public theorem cyclicWeakTilesAtMostSeven : Claim.cyclicWeakTilesAtMostSeven :=
  cyclicWeakTilesAtMostSeven_aux

public theorem anchoredWeakTilesCovenMeyerowitz : Claim.anchoredWeakTilesCovenMeyerowitz :=
  anchoredWeakTilesCovenMeyerowitz_aux

public theorem primePowerModulusWeakTiles : Claim.primePowerModulusWeakTiles :=
  primePowerModulusWeakTiles_aux

end TruthMines.Results.WeakTilingSmallIntegerSets

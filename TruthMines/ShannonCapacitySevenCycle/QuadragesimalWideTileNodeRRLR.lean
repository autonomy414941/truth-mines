import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideMetaCert
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileRLLLL
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileRLLLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_tileNode_RRLR_ok
    (hRows : ProductRowsBound 386 107 818 quadragesimalWideRowsPacked) :
    ∀ rect ∈ quadragesimalWideRectNode_RRLR,
      TileRectOK midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalWideRowsPacked quadragesimalWideSepByA 818 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_RLLLL_ok) (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_RLLLR_ok))

end TruthMines.ShannonCapacitySevenCycle

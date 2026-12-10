import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideMetaCert
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileRLLRR
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileRLRLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_tileNode_RRRR_ok
    (hRows : ProductRowsBound 386 107 818 quadragesimalWideRowsPacked) :
    ∀ rect ∈ quadragesimalWideRectNode_RRRR,
      TileRectOK midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalWideRowsPacked quadragesimalWideSepByA 818 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_RLLRR_ok) (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_RLRLL_ok))

end TruthMines.ShannonCapacitySevenCycle

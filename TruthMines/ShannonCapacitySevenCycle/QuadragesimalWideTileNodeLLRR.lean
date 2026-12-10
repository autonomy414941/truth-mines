import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideMetaCert
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileLLLRR
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileLLRLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_tileNode_LLRR_ok
    (hRows : ProductRowsBound 386 107 818 quadragesimalWideRowsPacked) :
    ∀ rect ∈ quadragesimalWideRectNode_LLRR,
      TileRectOK midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalWideRowsPacked quadragesimalWideSepByA 818 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_LLLRR_ok) (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_LLRLL_ok))

end TruthMines.ShannonCapacitySevenCycle

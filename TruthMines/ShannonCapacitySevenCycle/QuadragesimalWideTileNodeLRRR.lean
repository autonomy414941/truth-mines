import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideMetaCert
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileLRLLL
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileLRLLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_tileNode_LRRR_ok
    (hRows : ProductRowsBound 386 107 818 quadragesimalWideRowsPacked) :
    ∀ rect ∈ quadragesimalWideRectNode_LRRR,
      TileRectOK midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalWideRowsPacked quadragesimalWideSepByA 818 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_LRLLL_ok) (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_LRLLR_ok))

end TruthMines.ShannonCapacitySevenCycle

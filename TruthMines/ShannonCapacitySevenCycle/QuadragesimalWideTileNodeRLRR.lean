import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideMetaCert
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileLRRLR
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideTileLRRRL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_tileNode_RLRR_ok
    (hRows : ProductRowsBound 386 107 818 quadragesimalWideRowsPacked) :
    ∀ rect ∈ quadragesimalWideRectNode_RLRR,
      TileRectOK midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalWideRowsPacked quadragesimalWideSepByA 818 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_LRRLR_ok) (tileRectOK_of_localShard hRows rfl quadragesimalWide_tiles_LRRRL_ok))

end TruthMines.ShannonCapacitySevenCycle

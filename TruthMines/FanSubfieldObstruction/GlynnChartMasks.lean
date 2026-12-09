import TruthMines.FanSubfieldObstruction.GlynnCoverMasks
import TruthMines.FanSubfieldObstruction.GlynnChartCover

namespace TruthMines.FanSubfieldObstruction.GlynnChartCover

def planeGroup (p : Fin 3) (dir : Bool) : Nat :=
  p.val * 2 + (if dir then 1 else 0)

def zeros (p : Fin 3) (dir : Bool) (s : Fin 210) : BitVec 729 :=
  BitVec.ofNat 729 (GlynnCoverMasks.zeroPlane (210 * planeGroup p dir + s.val))

end TruthMines.FanSubfieldObstruction.GlynnChartCover

import TruthMines.FanSubfieldObstruction.GlynnPackedBasisData
import TruthMines.FanSubfieldObstruction.GlynnPackedField
import TruthMines.FanSubfieldObstruction.GlynnIndexedPencil

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Matrix GlynnPacked

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def packedBasis (d : Fin 252) : Row 77 :=
  ((BitVec.ofNat 77 (GlynnPackedBasisData.rowOne d.val),
    BitVec.ofNat 77 (GlynnPackedBasisData.rowTwo d.val)), (0,0))

def packedMixed (h : Fin 10 → F9) (s : Fin 210) : Row 77 :=
  product (fun j : Fin 6 => residualHeight (.id F9) (extn s j) (pivotLabel s) h)
    (fun j => packedBasis (extn s j))

def packedUnit (j : Fin 77) : Row 77 := ((BitVec.twoPow 77 j.val,0),(0,0))

end TruthMines.FanSubfieldObstruction.GlynnBoundary

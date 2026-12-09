import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10016
import TruthMines.FanSubfieldObstruction.NrcSplit.Height012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height016
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10016x01235 : NrcQuadDropCert 40096 35163 row10016 row01235 basis10016x01235 combine10016x01235 inverse10016x01235 left10016x01235 right10016x01235 splitRank10016x01235 bezout10016x01235 bezoutProd10016x01235 poly10016x01235 quadLinear10016x01235 quadConst10016x01235 augBezout10016x01235 augBezoutProd10016x01235 augPoly10016x01235 secondPairLabel10016x01235 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem repRigid10016x01235 : NrcRepRigid 40096 35163 :=
  nrc_quadDrop_rigidity heightCheck10016 heightCheck01235 cert10016x01235

theorem cert10016x01246 : NrcQuadDropCert 40096 42453 row10016 row01246 basis10016x01246 combine10016x01246 inverse10016x01246 left10016x01246 right10016x01246 splitRank10016x01246 bezout10016x01246 bezoutProd10016x01246 poly10016x01246 quadLinear10016x01246 quadConst10016x01246 augBezout10016x01246 augBezoutProd10016x01246 augPoly10016x01246 secondPairLabel10016x01246 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem repRigid10016x01246 : NrcRepRigid 40096 42453 :=
  nrc_quadDrop_rigidity heightCheck10016 heightCheck01246 cert10016x01246

theorem cert10016x01623 : NrcFullRankCert row10016 row01623 basis10016x01623 combine10016x01623 inverse10016x01623 left10016x01623 right10016x01623 splitRank10016x01623 bezout10016x01623 bezoutProd10016x01623 poly10016x01623 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10016x01623 : NrcRepRigid 40096 21636 :=
  nrc_fullRank_rigidity heightCheck10016 heightCheck01623 cert10016x01623

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

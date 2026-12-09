import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10017
import TruthMines.FanSubfieldObstruction.NrcSplit.Height012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height016
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10017x01241 : NrcQuadDropCert 46657 9648 row10017 row01241 basis10017x01241 combine10017x01241 inverse10017x01241 left10017x01241 right10017x01241 splitRank10017x01241 bezout10017x01241 bezoutProd10017x01241 poly10017x01241 quadLinear10017x01241 quadConst10017x01241 augBezout10017x01241 augBezoutProd10017x01241 augPoly10017x01241 secondPairLabel10017x01241 := by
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

theorem repRigid10017x01241 : NrcRepRigid 46657 9648 :=
  nrc_quadDrop_rigidity heightCheck10017 heightCheck01241 cert10017x01241

theorem cert10017x01626 : NrcFullRankCert row10017 row01626 basis10017x01626 combine10017x01626 inverse10017x01626 left10017x01626 right10017x01626 splitRank10017x01626 bezout10017x01626 bezoutProd10017x01626 poly10017x01626 := by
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

theorem repRigid10017x01626 : NrcRepRigid 46657 41319 :=
  nrc_fullRank_rigidity heightCheck10017 heightCheck01626 cert10017x01626

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

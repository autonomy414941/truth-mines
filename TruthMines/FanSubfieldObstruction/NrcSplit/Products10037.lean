import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10037
import TruthMines.FanSubfieldObstruction.NrcSplit.Height013
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10037x01311 : NrcFullRankCert row10037 row01311 basis10037x01311 combine10037x01311 inverse10037x01311 left10037x01311 right10037x01311 splitRank10037x01311 bezout10037x01311 bezoutProd10037x01311 poly10037x01311 := by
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

theorem repRigid10037x01311 : NrcRepRigid 48115 7542 :=
  nrc_fullRank_rigidity heightCheck10037 heightCheck01311 cert10037x01311

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10024
import TruthMines.FanSubfieldObstruction.NrcSplit.Height012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10024x01240 : NrcFullRankCert row10024 row01240 basis10024x01240 combine10024x01240 inverse10024x01240 left10024x01240 right10024x01240 splitRank10024x01240 bezout10024x01240 bezoutProd10024x01240 poly10024x01240 := by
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

theorem repRigid10024x01240 : NrcRepRigid 27703 3087 :=
  nrc_fullRank_rigidity heightCheck10024 heightCheck01240 cert10024x01240

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

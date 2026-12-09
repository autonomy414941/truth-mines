import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10018
import TruthMines.FanSubfieldObstruction.NrcSplit.Height016
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10018x01644 : NrcFullRankCert row10018 row01644 basis10018x01644 combine10018x01644 inverse10018x01644 left10018x01644 right10018x01644 splitRank10018x01644 bezout10018x01644 bezoutProd10018x01644 poly10018x01644 := by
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

theorem repRigid10018x01644 : NrcRepRigid 53218 29655 :=
  nrc_fullRank_rigidity heightCheck10018 heightCheck01644 cert10018x01644

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10035
import TruthMines.FanSubfieldObstruction.NrcSplit.Height012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height013
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10035x01234 : NrcFullRankCert row10035 row01234 basis10035x01234 combine10035x01234 inverse10035x01234 left10035x01234 right10035x01234 splitRank10035x01234 bezout10035x01234 bezoutProd10035x01234 poly10035x01234 := by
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

theorem repRigid10035x01234 : NrcRepRigid 34993 28602 :=
  nrc_fullRank_rigidity heightCheck10035 heightCheck01234 cert10035x01234

theorem cert10035x01332 : NrcFullRankCert row10035 row01332 basis10035x01332 combine10035x01332 inverse10035x01332 left10035x01332 right10035x01332 splitRank10035x01332 bezout10035x01332 bezoutProd10035x01332 poly10035x01332 := by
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

theorem repRigid10035x01332 : NrcRepRigid 34993 15561 :=
  nrc_fullRank_rigidity heightCheck10035 heightCheck01332 cert10035x01332

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

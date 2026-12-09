import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10011
import TruthMines.FanSubfieldObstruction.NrcSplit.Height012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10011x01236 : NrcFullRankCert row10011 row01236 basis10011x01236 combine10011x01236 inverse10011x01236 left10011x01236 right10011x01236 splitRank10011x01236 bezout10011x01236 bezoutProd10011x01236 poly10011x01236 := by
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

theorem repRigid10011x01236 : NrcRepRigid 7291 41724 :=
  nrc_fullRank_rigidity heightCheck10011 heightCheck01236 cert10011x01236

theorem cert10011x01248 : NrcFullRankCert row10011 row01248 basis10011x01248 combine10011x01248 inverse10011x01248 left10011x01248 right10011x01248 splitRank10011x01248 bezout10011x01248 bezoutProd10011x01248 poly10011x01248 := by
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

theorem repRigid10011x01248 : NrcRepRigid 7291 55575 :=
  nrc_fullRank_rigidity heightCheck10011 heightCheck01248 cert10011x01248

theorem cert10011x01257 : NrcFullRankCert row10011 row01257 basis10011x01257 combine10011x01257 inverse10011x01257 left10011x01257 right10011x01257 splitRank10011x01257 bezout10011x01257 bezoutProd10011x01257 poly10011x01257 := by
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

theorem repRigid10011x01257 : NrcRepRigid 7291 49743 :=
  nrc_fullRank_rigidity heightCheck10011 heightCheck01257 cert10011x01257

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

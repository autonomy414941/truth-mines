import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10012x01243 : NrcFullRankCert row10012 row01243 basis10012x01243 combine10012x01243 inverse10012x01243 left10012x01243 right10012x01243 splitRank10012x01243 bezout10012x01243 bezoutProd10012x01243 poly10012x01243 := by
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

theorem repRigid10012x01243 : NrcRepRigid 13852 22770 :=
  nrc_fullRank_rigidity heightCheck10012 heightCheck01243 cert10012x01243

theorem cert10012x01248 : NrcFullRankCert row10012 row01248 basis10012x01248 combine10012x01248 inverse10012x01248 left10012x01248 right10012x01248 splitRank10012x01248 bezout10012x01248 bezoutProd10012x01248 poly10012x01248 := by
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

theorem repRigid10012x01248 : NrcRepRigid 13852 55575 :=
  nrc_fullRank_rigidity heightCheck10012 heightCheck01248 cert10012x01248

theorem cert10012x01263 : NrcFullRankCert row10012 row01263 basis10012x01263 combine10012x01263 inverse10012x01263 left10012x01263 right10012x01263 splitRank10012x01263 bezout10012x01263 bezoutProd10012x01263 poly10012x01263 := by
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

theorem repRigid10012x01263 : NrcRepRigid 13852 24228 :=
  nrc_fullRank_rigidity heightCheck10012 heightCheck01263 cert10012x01263

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

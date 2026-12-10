import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10004
import TruthMines.FanSubfieldObstruction.NrcSplit.Height012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height016
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10004x01232 : NrcFullRankCert row10004 row01232 basis10004x01232 combine10004x01232 inverse10004x01232 left10004x01232 right10004x01232 splitRank10004x01232 bezout10004x01232 bezoutProd10004x01232 poly10004x01232 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10004x01232
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10004x01232 : NrcRepRigid 26245 15480 :=
  nrc_fullRank_rigidity heightCheck10004 heightCheck01232 cert10004x01232

theorem cert10004x01233 : NrcFullRankCert row10004 row01233 basis10004x01233 combine10004x01233 inverse10004x01233 left10004x01233 right10004x01233 splitRank10004x01233 bezout10004x01233 bezoutProd10004x01233 poly10004x01233 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10004x01233
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10004x01233 : NrcRepRigid 26245 22041 :=
  nrc_fullRank_rigidity heightCheck10004 heightCheck01233 cert10004x01233

theorem cert10004x01670 : NrcFullRankCert row10004 row01670 basis10004x01670 combine10004x01670 inverse10004x01670 left10004x01670 right10004x01670 splitRank10004x01670 bezout10004x01670 bezoutProd10004x01670 poly10004x01670 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10004x01670
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10004x01670 : NrcRepRigid 26245 5598 :=
  nrc_fullRank_rigidity heightCheck10004 heightCheck01670 cert10004x01670

theorem cert10004x01671 : NrcFullRankCert row10004 row01671 basis10004x01671 combine10004x01671 inverse10004x01671 left10004x01671 right10004x01671 splitRank10004x01671 bezout10004x01671 bezoutProd10004x01671 poly10004x01671 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10004x01671
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10004x01671 : NrcRepRigid 26245 12159 :=
  nrc_fullRank_rigidity heightCheck10004 heightCheck01671 cert10004x01671

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem heightCheck01311 : NrcHeightCheck 7542 row01311 := by
  constructor <;> check_rows

theorem heightCheck01332 : NrcHeightCheck 15561 row01332 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

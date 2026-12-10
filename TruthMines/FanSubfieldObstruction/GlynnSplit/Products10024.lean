import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0123
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0125
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0128
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0175
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height1002
import TruthMines.FanSubfieldObstruction.GlynnSplit.Data10024

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem products10024x01234 : Products row10024 row01234 basis10024x01234
    combine10024x01234 inverse10024x01234 left10024x01234 right10024x01234 := by
  constructor <;> check_rows

theorem products10024x01253 : Products row10024 row01253 basis10024x01253
    combine10024x01253 inverse10024x01253 left10024x01253 right10024x01253 := by
  constructor <;> check_rows

theorem products10024x01285 : Products row10024 row01285 basis10024x01285
    combine10024x01285 inverse10024x01285 left10024x01285 right10024x01285 := by
  constructor <;> check_rows

theorem products10024x01753 : Products row10024 row01753 basis10024x01753
    combine10024x01753 inverse10024x01753 left10024x01753 right10024x01753 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

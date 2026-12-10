import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0124
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0125
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height1001
import TruthMines.FanSubfieldObstruction.GlynnSplit.Data10011

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem products10011x01248 : Products row10011 row01248 basis10011x01248
    combine10011x01248 inverse10011x01248 left10011x01248 right10011x01248 := by
  constructor <;> check_rows

theorem products10011x01257 : Products row10011 row01257 basis10011x01257
    combine10011x01257 inverse10011x01257 left10011x01257 right10011x01257 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

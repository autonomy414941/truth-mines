import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0126
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height014
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height101
import TruthMines.FanSubfieldObstruction.GlynnSplit.Data10105

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem products10105x01266 : Products row10105 row01266 basis10105x01266
    combine10105x01266 inverse10105x01266 left10105x01266 right10105x01266 := by
  constructor <;> check_rows

theorem products10105x01463 : Products row10105 row01463 basis10105x01463
    combine10105x01463 inverse10105x01463 left10105x01463 right10105x01463 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

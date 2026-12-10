import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0128
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height018
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height101
import TruthMines.FanSubfieldObstruction.GlynnSplit.Data10103

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem products10103x01288 : Products row10103 row01288 basis10103x01288
    combine10103x01288 inverse10103x01288 left10103x01288 right10103x01288 := by
  constructor <;> check_rows

theorem products10103x01862 : Products row10103 row01862 basis10103x01862
    combine10103x01862 inverse10103x01862 left10103x01862 right10103x01862 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

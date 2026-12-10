import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height018
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height1003
import TruthMines.FanSubfieldObstruction.GlynnSplit.Data10034

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem products10034x01805 : Products row10034 row01805 basis10034x01805
    combine10034x01805 inverse10034x01805 left10034x01805 right10034x01805 := by
  constructor <;> check_rows

theorem products10034x01864 : Products row10034 row01864 basis10034x01864
    combine10034x01864 inverse10034x01864 left10034x01864 right10034x01864 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

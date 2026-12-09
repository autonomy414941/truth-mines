import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height10034 : HeightCheck 28432 row10034 := by
  constructor <;> check_rows

theorem height10035 : HeightCheck 34993 row10035 := by
  constructor <;> check_rows

theorem height10037 : HeightCheck 48115 row10037 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

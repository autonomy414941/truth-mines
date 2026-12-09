import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01265 : HeightCheck 37350 row01265 := by
  constructor <;> check_rows

theorem height01266 : HeightCheck 43911 row01266 := by
  constructor <;> check_rows

theorem height01267 : HeightCheck 50472 row01267 := by
  constructor <;> check_rows

theorem height01268 : HeightCheck 57033 row01268 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

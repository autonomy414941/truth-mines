import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01720 : HeightCheck 2034 row01720 := by
  constructor <;> check_rows

theorem height01725 : HeightCheck 34839 row01725 := by
  constructor <;> check_rows

theorem height01728 : HeightCheck 54522 row01728 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

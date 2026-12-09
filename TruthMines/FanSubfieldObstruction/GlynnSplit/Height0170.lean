import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01701 : HeightCheck 7137 row01701 := by
  constructor <;> check_rows

theorem height01705 : HeightCheck 33381 row01705 := by
  constructor <;> check_rows

theorem height01707 : HeightCheck 46503 row01707 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

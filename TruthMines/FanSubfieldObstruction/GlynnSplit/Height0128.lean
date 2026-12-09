import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01281 : HeightCheck 12564 row01281 := by
  constructor <;> check_rows

theorem height01285 : HeightCheck 38808 row01285 := by
  constructor <;> check_rows

theorem height01286 : HeightCheck 45369 row01286 := by
  constructor <;> check_rows

theorem height01287 : HeightCheck 51930 row01287 := by
  constructor <;> check_rows

theorem height01288 : HeightCheck 58491 row01288 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

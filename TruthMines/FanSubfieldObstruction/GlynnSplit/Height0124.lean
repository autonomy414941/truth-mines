import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01241 : HeightCheck 9648 row01241 := by
  constructor <;> check_rows

theorem height01244 : HeightCheck 29331 row01244 := by
  constructor <;> check_rows

theorem height01245 : HeightCheck 35892 row01245 := by
  constructor <;> check_rows

theorem height01246 : HeightCheck 42453 row01246 := by
  constructor <;> check_rows

theorem height01247 : HeightCheck 49014 row01247 := by
  constructor <;> check_rows

theorem height01248 : HeightCheck 55575 row01248 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

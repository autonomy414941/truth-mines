import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01251 : HeightCheck 10377 row01251 := by
  constructor <;> check_rows

theorem height01253 : HeightCheck 23499 row01253 := by
  constructor <;> check_rows

theorem height01255 : HeightCheck 36621 row01255 := by
  constructor <;> check_rows

theorem height01256 : HeightCheck 43182 row01256 := by
  constructor <;> check_rows

theorem height01257 : HeightCheck 49743 row01257 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

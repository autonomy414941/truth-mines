import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01230 : HeightCheck 2358 row01230 := by
  constructor <;> check_rows

theorem height01231 : HeightCheck 8919 row01231 := by
  constructor <;> check_rows

theorem height01233 : HeightCheck 22041 row01233 := by
  constructor <;> check_rows

theorem height01234 : HeightCheck 28602 row01234 := by
  constructor <;> check_rows

theorem height01235 : HeightCheck 35163 row01235 := by
  constructor <;> check_rows

theorem height01236 : HeightCheck 41724 row01236 := by
  constructor <;> check_rows

theorem height01238 : HeightCheck 54846 row01238 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01805 : HeightCheck 33462 row01805 := by
  constructor <;> check_rows

theorem height01806 : HeightCheck 40023 row01806 := by
  constructor <;> check_rows

theorem height01858 : HeightCheck 56790 row01858 := by
  constructor <;> check_rows

theorem height01861 : HeightCheck 11592 row01861 := by
  constructor <;> check_rows

theorem height01862 : HeightCheck 18153 row01862 := by
  constructor <;> check_rows

theorem height01864 : HeightCheck 31275 row01864 := by
  constructor <;> check_rows

theorem height01865 : HeightCheck 37836 row01865 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

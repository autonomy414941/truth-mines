import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01730 : HeightCheck 2763 row01730 := by
  constructor <;> check_rows

theorem height01731 : HeightCheck 9324 row01731 := by
  constructor <;> check_rows

theorem height01733 : HeightCheck 22446 row01733 := by
  constructor <;> check_rows

theorem height01735 : HeightCheck 35568 row01735 := by
  constructor <;> check_rows

theorem height01736 : HeightCheck 42129 row01736 := by
  constructor <;> check_rows

theorem height01737 : HeightCheck 48690 row01737 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height10102 : HeightCheck 13204 row10102 := by
  constructor <;> check_rows

theorem height10103 : HeightCheck 19765 row10103 := by
  constructor <;> check_rows

theorem height10105 : HeightCheck 32887 row10105 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

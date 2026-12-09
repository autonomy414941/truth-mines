import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01781 : HeightCheck 12969 row01781 := by
  constructor <;> check_rows

theorem height01782 : HeightCheck 19530 row01782 := by
  constructor <;> check_rows

theorem height01787 : HeightCheck 52335 row01787 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

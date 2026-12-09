import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightCheck
import TruthMines.FanSubfieldObstruction.GlynnSplit.HeightWords

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem height01740 : HeightCheck 3492 row01740 := by
  constructor <;> check_rows

theorem height01742 : HeightCheck 16614 row01742 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

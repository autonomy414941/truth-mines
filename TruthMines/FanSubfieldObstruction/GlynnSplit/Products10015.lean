import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0125
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0170
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height0173
import TruthMines.FanSubfieldObstruction.GlynnSplit.Height1001
import TruthMines.FanSubfieldObstruction.GlynnSplit.Data10015

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem products10015x01255 : Products row10015 row01255 basis10015x01255
    combine10015x01255 inverse10015x01255 left10015x01255 right10015x01255 := by
  constructor <;> check_rows

theorem products10015x01705 : Products row10015 row01705 basis10015x01705
    combine10015x01705 inverse10015x01705 left10015x01705 right10015x01705 := by
  constructor <;> check_rows

theorem products10015x01736 : Products row10015 row01736 basis10015x01736
    combine10015x01736 inverse10015x01736 left10015x01736 right10015x01736 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs

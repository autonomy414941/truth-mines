import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem heightCheck10004 : NrcHeightCheck 26245 row10004 := by
  constructor <;> check_rows

theorem heightCheck10011 : NrcHeightCheck 7291 row10011 := by
  constructor <;> check_rows

theorem heightCheck10012 : NrcHeightCheck 13852 row10012 := by
  constructor <;> check_rows

theorem heightCheck10013 : NrcHeightCheck 20413 row10013 := by
  constructor <;> check_rows

theorem heightCheck10014 : NrcHeightCheck 26974 row10014 := by
  constructor <;> check_rows

theorem heightCheck10015 : NrcHeightCheck 33535 row10015 := by
  constructor <;> check_rows

theorem heightCheck10016 : NrcHeightCheck 40096 row10016 := by
  constructor <;> check_rows

theorem heightCheck10017 : NrcHeightCheck 46657 row10017 := by
  constructor <;> check_rows

theorem heightCheck10018 : NrcHeightCheck 53218 row10018 := by
  constructor <;> check_rows

theorem heightCheck10024 : NrcHeightCheck 27703 row10024 := by
  constructor <;> check_rows

theorem heightCheck10035 : NrcHeightCheck 34993 row10035 := by
  constructor <;> check_rows

theorem heightCheck10037 : NrcHeightCheck 48115 row10037 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem heightCheck01601 : NrcHeightCheck 7056 row01601 := by
  constructor <;> check_rows

theorem heightCheck01622 : NrcHeightCheck 15075 row01622 := by
  constructor <;> check_rows

theorem heightCheck01623 : NrcHeightCheck 21636 row01623 := by
  constructor <;> check_rows

theorem heightCheck01626 : NrcHeightCheck 41319 row01626 := by
  constructor <;> check_rows

theorem heightCheck01631 : NrcHeightCheck 9243 row01631 := by
  constructor <;> check_rows

theorem heightCheck01632 : NrcHeightCheck 15804 row01632 := by
  constructor <;> check_rows

theorem heightCheck01634 : NrcHeightCheck 28926 row01634 := by
  constructor <;> check_rows

theorem heightCheck01635 : NrcHeightCheck 35487 row01635 := by
  constructor <;> check_rows

theorem heightCheck01642 : NrcHeightCheck 16533 row01642 := by
  constructor <;> check_rows

theorem heightCheck01644 : NrcHeightCheck 29655 row01644 := by
  constructor <;> check_rows

theorem heightCheck01670 : NrcHeightCheck 5598 row01670 := by
  constructor <;> check_rows

theorem heightCheck01671 : NrcHeightCheck 12159 row01671 := by
  constructor <;> check_rows

theorem heightCheck01681 : NrcHeightCheck 12888 row01681 := by
  constructor <;> check_rows

theorem heightCheck01687 : NrcHeightCheck 52254 row01687 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

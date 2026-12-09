import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.HeightWords

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem heightCheck01232 : NrcHeightCheck 15480 row01232 := by
  constructor <;> check_rows

theorem heightCheck01233 : NrcHeightCheck 22041 row01233 := by
  constructor <;> check_rows

theorem heightCheck01234 : NrcHeightCheck 28602 row01234 := by
  constructor <;> check_rows

theorem heightCheck01235 : NrcHeightCheck 35163 row01235 := by
  constructor <;> check_rows

theorem heightCheck01236 : NrcHeightCheck 41724 row01236 := by
  constructor <;> check_rows

theorem heightCheck01240 : NrcHeightCheck 3087 row01240 := by
  constructor <;> check_rows

theorem heightCheck01241 : NrcHeightCheck 9648 row01241 := by
  constructor <;> check_rows

theorem heightCheck01243 : NrcHeightCheck 22770 row01243 := by
  constructor <;> check_rows

theorem heightCheck01246 : NrcHeightCheck 42453 row01246 := by
  constructor <;> check_rows

theorem heightCheck01248 : NrcHeightCheck 55575 row01248 := by
  constructor <;> check_rows

theorem heightCheck01252 : NrcHeightCheck 16938 row01252 := by
  constructor <;> check_rows

theorem heightCheck01253 : NrcHeightCheck 23499 row01253 := by
  constructor <;> check_rows

theorem heightCheck01256 : NrcHeightCheck 43182 row01256 := by
  constructor <;> check_rows

theorem heightCheck01257 : NrcHeightCheck 49743 row01257 := by
  constructor <;> check_rows

theorem heightCheck01258 : NrcHeightCheck 56304 row01258 := by
  constructor <;> check_rows

theorem heightCheck01262 : NrcHeightCheck 17667 row01262 := by
  constructor <;> check_rows

theorem heightCheck01263 : NrcHeightCheck 24228 row01263 := by
  constructor <;> check_rows

theorem heightCheck01265 : NrcHeightCheck 37350 row01265 := by
  constructor <;> check_rows

end TruthMines.FanSubfieldObstruction.NrcSplitInputs

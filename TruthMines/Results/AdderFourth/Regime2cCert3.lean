module

public import TruthMines.Results.AdderFourth.Regime2cBase

/-!
# Certificate shard 3 for `AdderFourth.Regime2c`
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime2c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_260 : checkRange 260 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_265 : checkRange 265 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_270 : checkRange 270 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_275 : checkRange 275 5 = true := by decide

end TruthMines.Results.AdderFourth.Regime2c

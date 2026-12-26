module

public import TruthMines.Results.AdderFourth.Regime2cBase

/-!
# Certificate shard 1 for `AdderFourth.Regime2c`
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime2c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_220 : checkRange 220 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_225 : checkRange 225 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_230 : checkRange 230 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_235 : checkRange 235 5 = true := by decide

end TruthMines.Results.AdderFourth.Regime2c

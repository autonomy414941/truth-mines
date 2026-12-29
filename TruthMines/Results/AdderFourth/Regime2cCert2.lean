module

public import TruthMines.Results.AdderFourth.Regime2cBase

/-!
# Certificate shard 2 for `AdderFourth.Regime2c`
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime2c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_240 : checkRange 240 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_245 : checkRange 245 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_250 : checkRange 250 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_255 : checkRange 255 5 = true := by decide

end TruthMines.Results.AdderFourth.Regime2c

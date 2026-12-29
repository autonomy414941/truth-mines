module

public import TruthMines.Results.AdderFourth.Regime2cBase

/-!
# Certificate shard 0 for `AdderFourth.Regime2c`
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime2c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_200 : checkRange 200 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_205 : checkRange 205 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_210 : checkRange 210 5 = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem regime2c_cert_215 : checkRange 215 5 = true := by decide

end TruthMines.Results.AdderFourth.Regime2c

import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
far-asymptotic envelope region `[38374800 / 16384, 51380224 / 16384]` (`412` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certFarAsymptoticBandStart : Nat := 38374800

def certFarAsymptoticBandEnd : Nat := 51380224

private def certFarAsymptoticBandEntrySteps : List Nat := [
  16579, 18426, 9510, 9652, 23042, 12728, 11305, 13834, 21596, 9595, 9534, 19592, 15534, 10061, 10639, 26326,
  9987, 9694, 17179, 17849, 9645, 9869, 24931, 11487, 10593, 14765, 20513, 9634, 9653, 21127, 14266, 11149,
  12409, 23578, 9869, 9728, 19422, 15887, 10326, 10993, 26049, 10047, 9812, 18505, 16752, 10099, 10586, 26862,
  10147, 9875, 18270
]

private def certFarAsymptoticBandInitialSteps : List Nat := [
  16993, 10094, 10556, 26970, 10184, 9909, 18364, 16919, 10165, 10659, 26803, 10194, 9931, 18587, 16723, 10274,
  10829, 26510, 10192, 9949, 18878, 16467, 10416, 11055, 26122, 10185, 9966, 19232, 16157, 10604, 11358, 25618,
  10171, 9983, 19672, 15776, 10873, 11800, 25045, 10176, 10058, 21159, 14663, 12457, 14721, 21094, 10092, 10225,
  25392, 11674, 10834, 16528
]

private def certFarAsymptoticBandLowerSteps : List Nat := [
  19043, 10237, 10579, 27571, 10427, 10183, 19984, 15697, 11482, 12790, 23701, 10211, 10188, 22944, 13340, 11796,
  15476, 20263, 10241, 10481, 27597, 10637, 10314, 19515, 16153, 11331, 12481, 24222, 10303, 10264, 22968, 13363,
  11829, 15668, 20086, 10344, 10630, 27741, 10568, 10333, 20625, 15284, 12827, 15378, 20611, 10459, 10763, 27771,
  10611, 10422, 21874
]

private def certFarAsymptoticBandLowerMidSteps : List Nat := [
  14368, 12388, 15781, 20169, 10552, 10925, 27439, 10626, 10462, 22360, 14018, 12221, 16045, 19894, 10641, 11070,
  27170, 10646, 10506, 22815, 13702, 12070, 16324, 19607, 10741, 11234, 26872, 10666, 10551, 23305, 13374, 11908,
  16649, 19275, 10861, 11433, 26516, 10685, 10599, 23864, 13012, 11727, 17052, 18866, 11114, 11844, 26006, 10738,
  10739, 26002, 11863, 11137
]

private def certFarAsymptoticBandCentralSteps : List Nat := [
  19227, 16880, 12321, 14091, 22575, 10778, 11050, 27866, 10874, 10766, 24617, 12706, 11607, 18139, 17954, 11723,
  12916, 24303, 10808, 10952, 28350, 10953, 10823, 24520, 12799, 11676, 18240, 17884, 11885, 13186, 23941, 10868,
  11058, 28129, 10989, 10883, 25038, 12512, 11543, 18840, 17331, 12398, 14141, 22627, 10970, 11299, 27525, 11065,
  11022, 26856, 11705
]

private def certFarAsymptoticBandUpperMidSteps : List Nat := [
  11183, 21742, 14975, 12837, 17432, 18920, 11884, 13078, 24406, 11070, 11319, 27926, 11120, 11104, 27448, 11506,
  11142, 23303, 13846, 12299, 18345, 18027, 12546, 14331, 22644, 11235, 11692, 27059, 11156, 11217, 28579, 11222,
  11175, 27258, 11639, 11239, 23277, 13908, 12357, 18559, 17859, 12898, 15000, 21822, 11426, 12038, 26416, 11224,
  11354, 28264, 11342, 11348
]

private def certFarAsymptoticBandUpperSteps : List Nat := [
  28803, 11352, 11366, 28766, 11363, 11382, 28736, 11374, 11399, 28707, 11386, 11415, 28679, 11397, 11431, 28652,
  11409, 11448, 28624, 11420, 11464, 28596, 11432, 11481, 28567, 11443, 11497, 28540, 11454, 11514, 28513, 11466,
  11531, 28483, 11477, 11547, 28457, 11489, 11564, 28427, 11500, 11581, 28400, 11512, 11598, 28370, 11523, 11614,
  28344, 11535, 11702
]

private def certFarAsymptoticBandFinalSteps : List Nat := [
  28411, 11605, 11769, 28175, 11616, 11805, 28081, 11629, 11829, 28030, 11642, 11850, 27992, 11654, 11870, 27958,
  11667, 11889, 27926, 11680, 11909, 27893, 11693, 11928, 27860, 11706, 11947, 27829, 11718, 11967, 27797, 11731,
  11987, 27764, 11744, 12006, 27732, 11757, 12026, 27699, 11770, 12046, 27666, 11783, 12066, 27633, 11796, 12086,
  27600, 11810, 12107, 11839
]
def certFarAsymptoticBandSteps : List Nat :=
  certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps ++ certFarAsymptoticBandFinalSteps

private theorem certFarAsymptoticBand_entry_valid :
    checkBandChain14D cert14DGlobal 38374800 39853820 certFarAsymptoticBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_initial_valid :
    checkBandChain14D cert14DGlobal 39853820 41392332 certFarAsymptoticBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lower_valid :
    checkBandChain14D cert14DGlobal 41392332 42951544 certFarAsymptoticBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 42951544 44552408 certFarAsymptoticBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_central_valid :
    checkBandChain14D cert14DGlobal 44552408 46178826 certFarAsymptoticBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 46178826 47852818 certFarAsymptoticBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_upper_valid :
    checkBandChain14D cert14DGlobal 47852818 49604278 certFarAsymptoticBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_final_valid :
    checkBandChain14D cert14DGlobal 49604278 51380224 certFarAsymptoticBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certFarAsymptoticBand_valid :
    checkBandChain14D cert14DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 38374800 49604278 51380224
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps) certFarAsymptoticBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 38374800 47852818 49604278
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps) certFarAsymptoticBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 38374800 46178826 47852818
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps) certFarAsymptoticBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 38374800 44552408 46178826
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps) certFarAsymptoticBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 38374800 42951544 44552408
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps) certFarAsymptoticBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 38374800 41392332 42951544
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps) certFarAsymptoticBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 38374800 39853820 41392332
    (certFarAsymptoticBandEntrySteps) certFarAsymptoticBandInitialSteps
    certFarAsymptoticBand_entry_valid certFarAsymptoticBand_initial_valid) certFarAsymptoticBand_lower_valid) certFarAsymptoticBand_lowermid_valid) certFarAsymptoticBand_central_valid) certFarAsymptoticBand_uppermid_valid) certFarAsymptoticBand_upper_valid) certFarAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity14D

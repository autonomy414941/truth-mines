import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateSecondaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
secondary spectral trough `[250884 / 16384, 670190 / 16384]` (`412` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certSecondaryTroughBandStart : Nat := 250884

def certSecondaryTroughBandEnd : Nat := 670190

private def certSecondaryTroughBandEntrySteps : List Nat := [
  30, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33,
  33, 33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 36, 36,
  37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 40, 40, 40, 40,
  40, 41, 41
]

private def certSecondaryTroughBandInitialSteps : List Nat := [
  41, 41, 42, 42, 42, 42, 43, 43, 43, 43, 44, 44, 44, 44, 45, 45,
  45, 45, 46, 46, 46, 46, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49,
  49, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 52, 52, 52, 52,
  53, 53, 53, 53
]

private def certSecondaryTroughBandLowerSteps : List Nat := [
  54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 57,
  57, 57, 57, 57, 58, 58, 58, 58, 58, 423, 433, 443, 452, 460, 467, 473,
  478, 482, 484, 484, 483, 481, 477, 472, 467, 460, 452, 443, 434, 424, 413, 402,
  390, 378, 366
]

private def certSecondaryTroughBandLowerMidSteps : List Nat := [
  353, 341, 329, 316, 304, 292, 280, 269, 257, 246, 236, 226, 216, 206, 198, 189,
  181, 173, 166, 159, 153, 146, 141, 136, 131, 127, 123, 119, 116, 113, 111, 109,
  107, 106, 105, 105, 105, 105, 106, 107, 108, 110, 112, 115, 118, 122, 126, 131,
  137, 143, 150, 157
]

private def certSecondaryTroughBandCentralSteps : List Nat := [
  165, 174, 184, 195, 206, 219, 233, 247, 264, 281, 300, 321, 343, 368, 394, 422,
  453, 487, 523, 562, 604, 649, 697, 749, 804, 863, 925, 990, 1058, 1128, 1198, 1269,
  1337, 1403, 1463, 1516, 1559, 1590, 1596, 1585, 1559, 1521, 1471, 1412, 1345, 1274, 1199, 1123,
  1048, 973, 901
]

private def certSecondaryTroughBandUpperMidSteps : List Nat := [
  832, 766, 704, 646, 592, 542, 495, 453, 413, 377, 344, 313, 285, 260, 237, 216,
  197, 180, 164, 149, 136, 125, 114, 104, 96, 88, 81, 75, 69, 64, 60, 56,
  53, 50, 48, 46, 45, 44, 43, 43, 43, 43, 44, 45, 47, 49, 51, 54,
  58, 62, 67, 72
]

private def certSecondaryTroughBandUpperSteps : List Nat := [
  78, 85, 92, 100, 109, 120, 131, 143, 157, 172, 189, 208, 228, 251, 275, 303,
  332, 365, 401, 440, 483, 530, 580, 635, 695, 758, 827, 899, 976, 1056, 1139, 1224,
  1309, 1392, 1473, 1548, 1615, 1672, 1717, 1749, 1756, 1747, 1725, 1695, 1658, 1616, 1572, 1528,
  1485, 1445, 1410
]

private def certSecondaryTroughBandFinalSteps : List Nat := [
  1380, 1356, 1338, 1326, 1321, 1322, 1329, 1336, 1349, 1366, 1388, 1412, 1439, 1467, 1495, 1522,
  1548, 1572, 1593, 1611, 1627, 1640, 1651, 1662, 1673, 1685, 1700, 1718, 1741, 1768, 1800, 1843,
  1884, 1928, 1973, 2015, 2054, 2084, 2095, 2085, 2059, 2019, 1966, 1903, 1834, 1763, 1694, 1630,
  1574, 1531, 1501, 1487
]
def certSecondaryTroughBandSteps : List Nat :=
  certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps ++ certSecondaryTroughBandFinalSteps

private theorem certSecondaryTroughBand_entry_valid :
    checkBandChain14D cert14DGlobal 250884 254474 certSecondaryTroughBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_initial_valid :
    checkBandChain14D cert14DGlobal 254474 259394 certSecondaryTroughBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lower_valid :
    checkBandChain14D cert14DGlobal 259394 285436 certSecondaryTroughBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 285436 303110 certSecondaryTroughBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_central_valid :
    checkBandChain14D cert14DGlobal 303110 389410 certSecondaryTroughBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 389410 409890 certSecondaryTroughBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_upper_valid :
    checkBandChain14D cert14DGlobal 409890 498076 certSecondaryTroughBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_final_valid :
    checkBandChain14D cert14DGlobal 498076 670190 certSecondaryTroughBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certSecondaryTroughBand_valid :
    checkBandChain14D cert14DGlobal certSecondaryTroughBandStart certSecondaryTroughBandEnd certSecondaryTroughBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 250884 498076 670190
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps) certSecondaryTroughBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 250884 409890 498076
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps) certSecondaryTroughBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 250884 389410 409890
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps) certSecondaryTroughBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 250884 303110 389410
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps) certSecondaryTroughBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 250884 285436 303110
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps) certSecondaryTroughBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 250884 259394 285436
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps) certSecondaryTroughBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 250884 254474 259394
    (certSecondaryTroughBandEntrySteps) certSecondaryTroughBandInitialSteps
    certSecondaryTroughBand_entry_valid certSecondaryTroughBand_initial_valid) certSecondaryTroughBand_lower_valid) certSecondaryTroughBand_lowermid_valid) certSecondaryTroughBand_central_valid) certSecondaryTroughBand_uppermid_valid) certSecondaryTroughBand_upper_valid) certSecondaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity14D

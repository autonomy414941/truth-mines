import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateCentralResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
central hypermetric resonance region `[10156888 / 16384, 13778900 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certCentralResonanceBandStart : Nat := 10156888

def certCentralResonanceBandEnd : Nat := 13778900

private def certCentralResonanceBandEntrySteps : List Nat := [
  5216, 2889, 1710, 1245, 1245, 1526, 2494, 4454, 8272, 14769, 8799, 4719, 2630, 1595, 1275, 1275,
  1728, 2917, 5288, 9921, 13920, 7594, 4102, 2319, 1468, 1375, 1376, 2072, 3613, 6647, 12436, 11558,
  6167, 3375, 1960, 1360, 1359, 1563, 2524, 4505, 8398, 15039, 8615
]

private def certCentralResonanceBandInitialSteps : List Nat := [
  4624, 2590, 1602, 1382, 1384, 1992, 3427, 6277, 11791, 12242, 6543, 3569, 2068, 1422, 1422, 1622,
  2612, 4666, 8716, 14980, 8354, 4490, 2530, 1599, 1493, 1493, 2253, 3938, 7278, 13516, 10492, 5589,
  3088, 1850, 1434, 1435, 1902, 3200, 5816, 10949, 13104, 7036, 3823, 2206
]

private def certCentralResonanceBandLowerSteps : List Nat := [
  1511, 1510, 1713, 2759, 4938, 9251, 14611, 8035, 4342, 2464, 1609, 1608, 1680, 2657, 4737, 8884,
  15016, 8279, 4441, 2516, 1638, 1636, 1705, 2694, 4805, 9019, 14928, 8200, 4401, 2499, 1644, 1643,
  1750, 2780, 4973, 9354, 14673, 8000, 4300, 2454, 1642, 1641, 1803
]

private def certCentralResonanceBandLowerMidSteps : List Nat := [
  2896, 5199, 9803, 14311, 7737, 4169, 2395, 1635, 1633, 1866, 3029, 5461, 10320, 13872, 7443, 4023,
  2328, 1632, 1630, 1942, 3187, 5777, 10938, 13322, 7099, 3852, 2251, 1633, 1632, 2032, 3382, 6165,
  11682, 12629, 6694, 3651, 2160, 1643, 1643, 2155, 3641, 6683, 12639, 11689
]

private def certCentralResonanceBandCentralSteps : List Nat := [
  6179, 3395, 2049, 1672, 1673, 2340, 4029, 7505, 14097, 10249, 5412, 3011, 1894, 1817, 1821, 2817,
  5020, 9486, 14763, 7961, 4272, 2461, 1725, 1725, 2069, 3423, 6253, 11911, 12554, 6610, 3604, 2156,
  1724, 1724, 2383, 4105, 7635, 14324, 10042, 5304, 2964, 1892, 1890
]

private def certCentralResonanceBandUpperMidSteps : List Nat := [
  1923, 3045, 5476, 10404, 14002, 7443, 4017, 2349, 1741, 1740, 2244, 3789, 6990, 13274, 11211, 5893,
  3253, 2016, 1843, 1846, 2794, 4954, 9359, 14936, 8052, 4316, 2494, 1776, 1776, 2184, 3645, 6697,
  12761, 11767, 6176, 3395, 2081, 1832, 1835, 2722, 4799, 9047, 15215, 8244
]

private def certCentralResonanceBandUpperSteps : List Nat := [
  4410, 2547, 1803, 1802, 2209, 3696, 6816, 13045, 11591, 6057, 3330, 2056, 1889, 1892, 2885, 5146,
  9789, 14707, 7819, 4189, 2435, 1793, 1793, 2312, 3921, 7281, 13875, 10737, 5621, 3117, 1975, 1971,
  1997, 3176, 5750, 11014, 13619, 7141, 3856, 2283, 1797, 1798, 2474
]

private def certCentralResonanceBandFinalSteps : List Nat := [
  4281, 8025, 15059, 9426, 4969, 2799, 1866, 1864, 2090, 3419, 6254, 12017, 12672, 6609, 3593, 2164,
  1815, 1814, 2626, 4610, 8708, 15645, 8465, 4496, 2570, 1800, 1794, 2176, 3632, 6701, 12875, 11825,
  6158, 3369, 2060, 1833, 1836, 2759, 4902, 9317, 15164, 8095, 4310, 2477
]
def certCentralResonanceBandSteps : List Nat :=
  certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps ++ certCentralResonanceBandFinalSteps

private theorem certCentralResonanceBand_entry_valid :
    checkBandChain12D cert12DGlobal 10156888 10571512 certCentralResonanceBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_initial_valid :
    checkBandChain12D cert12DGlobal 10571512 10999110 certCentralResonanceBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lower_valid :
    checkBandChain12D cert12DGlobal 10999110 11420596 certCentralResonanceBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 11420596 11903602 certCentralResonanceBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_central_valid :
    checkBandChain12D cert12DGlobal 11903602 12343482 certCentralResonanceBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 12343482 12838194 certCentralResonanceBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_upper_valid :
    checkBandChain12D cert12DGlobal 12838194 13277022 certCentralResonanceBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_final_valid :
    checkBandChain12D cert12DGlobal 13277022 13778900 certCentralResonanceBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certCentralResonanceBand_valid :
    checkBandChain12D cert12DGlobal certCentralResonanceBandStart certCentralResonanceBandEnd certCentralResonanceBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 10156888 13277022 13778900
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps) certCentralResonanceBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 10156888 12838194 13277022
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps) certCentralResonanceBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 10156888 12343482 12838194
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps) certCentralResonanceBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 10156888 11903602 12343482
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps) certCentralResonanceBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 10156888 11420596 11903602
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps) certCentralResonanceBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 10156888 10999110 11420596
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps) certCentralResonanceBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 10156888 10571512 10999110
    (certCentralResonanceBandEntrySteps) certCentralResonanceBandInitialSteps
    certCentralResonanceBand_entry_valid certCentralResonanceBand_initial_valid) certCentralResonanceBand_lower_valid) certCentralResonanceBand_lowermid_valid) certCentralResonanceBand_central_valid) certCentralResonanceBand_uppermid_valid) certCentralResonanceBand_upper_valid) certCentralResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity12D

import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateLowerResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower hypermetric resonance region `[1737606 / 16384, 3214098 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certLowerResonanceBandStart : Nat := 1737606

def certLowerResonanceBandEnd : Nat := 3214098

private def certLowerResonanceBandEntrySteps : List Nat := [
  676, 734, 804, 888, 986, 1098, 1224, 1364, 1516, 1678, 1845, 2010, 2165, 2299, 2400, 2458,
  2415, 2326, 2201, 2050, 1887, 1718, 1553, 1396, 1251, 1118, 1000, 896, 807, 730, 666, 614,
  574, 544, 526, 519, 519, 523, 538, 564, 602, 651, 712, 785, 872, 974, 1090, 1221,
  1366, 1524, 1692, 1865, 2037, 2197, 2336, 2439, 2494, 2444, 2346, 2212, 2054, 1883, 1708, 1538,
  1376, 1227, 1093, 972, 867, 775, 697, 631, 577, 535, 503, 481, 470, 469, 469, 478,
  498
]

private def certLowerResonanceBandInitialSteps : List Nat := [
  528, 569, 621, 685, 762, 852, 956, 1075, 1210, 1359, 1522, 1696, 1875, 2053, 2220, 2364,
  2472, 2528, 2474, 2371, 2230, 2065, 1887, 1706, 1530, 1364, 1212, 1074, 951, 843, 749, 668,
  601, 544, 499, 463, 437, 421, 414, 414, 416, 429, 450, 482, 523, 575, 638, 713,
  802, 905, 1022, 1156, 1304, 1468, 1644, 1828, 2013, 2191, 2349, 2474, 2552, 2526, 2432, 2295,
  2129, 1947, 1760, 1578, 1404, 1244, 1098, 968, 854, 754, 667, 594, 531, 480, 438, 405,
  382, 367
]

private def certLowerResonanceBandLowerSteps : List Nat := [
  360, 360, 362, 373, 392, 420, 456, 502, 559, 626, 706, 800, 907, 1030, 1170, 1325,
  1495, 1677, 1867, 2058, 2240, 2399, 2520, 2591, 2542, 2435, 2286, 2110, 1920, 1728, 1542, 1367,
  1206, 1060, 931, 817, 718, 632, 558, 496, 445, 402, 367, 341, 323, 313, 310, 310,
  314, 326, 346, 374, 409, 453, 507, 572, 648, 737, 840, 958, 1092, 1242, 1409, 1590,
  1782, 1980, 2173, 2350, 2496, 2595, 2604, 2518, 2382, 2211, 2020, 1822, 1628, 1443, 1271, 1116,
  977, 854
]

private def certLowerResonanceBandLowerMidSteps : List Nat := [
  747, 654, 573, 505, 446, 398, 358, 326, 301, 283, 272, 268, 268, 270, 279, 295,
  318, 348, 385, 431, 486, 552, 629, 719, 823, 942, 1078, 1231, 1400, 1585, 1782, 1984,
  2184, 2367, 2520, 2624, 2638, 2549, 2409, 2233, 2037, 1833, 1634, 1445, 1270, 1112, 971, 846,
  737, 643, 561, 491, 432, 382, 341, 307, 281, 261, 245, 238, 236, 236, 240, 250,
  267, 289, 319, 356, 401, 455, 518, 593, 680, 780, 897, 1029, 1179, 1346, 1530, 1728,
  1934, 2141
]

private def certLowerResonanceBandCentralSteps : List Nat := [
  2337, 2505, 2629, 2683, 2609, 2477, 2305, 2107, 1899, 1693, 1497, 1315, 1150, 1002, 872, 758,
  658, 573, 499, 437, 385, 340, 304, 275, 253, 236, 225, 220, 220, 221, 227, 240,
  258, 283, 314, 353, 399, 454, 520, 597, 687, 791, 911, 1047, 1202, 1375, 1565, 1769,
  1981, 2192, 2389, 2556, 2675, 2706, 2618, 2473, 2289, 2084, 1871, 1662, 1464, 1283, 1119, 973,
  844, 732, 636, 552, 481, 421, 370, 328, 294, 266, 245, 231, 222, 219, 218, 221,
  230
]

private def certLowerResonanceBandUpperMidSteps : List Nat := [
  245, 266, 293, 327, 369, 420, 480, 551, 634, 731, 844, 973, 1120, 1286, 1470, 1670,
  1884, 2101, 2313, 2502, 2652, 2743, 2699, 2576, 2404, 2202, 1986, 1769, 1562, 1369, 1194, 1038,
  901, 781, 677, 587, 511, 446, 392, 347, 310, 281, 259, 244, 235, 232, 231, 235,
  245, 262, 285, 315, 353, 399, 455, 521, 599, 690, 797, 921, 1062, 1223, 1403, 1601,
  1814, 2036, 2256, 2461, 2632, 2749, 2759, 2654, 2493, 2294, 2076, 1853, 1638, 1437, 1254, 1089,
  944, 818
]

private def certLowerResonanceBandUpperSteps : List Nat := [
  709, 615, 535, 468, 412, 365, 328, 298, 277, 263, 253, 254, 253, 260, 274, 296,
  325, 363, 409, 464, 531, 611, 704, 813, 939, 1084, 1249, 1434, 1637, 1856, 2082, 2307,
  2512, 2681, 2791, 2776, 2658, 2485, 2277, 2052, 1826, 1610, 1409, 1226, 1064, 922, 799, 691,
  601, 525, 461, 408, 365, 332, 307, 289, 281, 280, 281, 288, 304, 328, 360, 401,
  453, 515, 590, 679, 783, 905, 1046, 1206, 1388, 1590, 1808, 2038, 2268, 2486, 2670, 2800,
  2824, 2720
]

private def certLowerResonanceBandFinalSteps : List Nat := [
  2553, 2347, 2119, 1888, 1665, 1458, 1269, 1101, 953, 826, 716, 623, 544, 479, 426, 383,
  350, 326, 313, 307, 307, 311, 324, 346, 377, 418, 469, 534, 611, 702, 809, 935,
  1080, 1247, 1434, 1643, 1868, 2103, 2337, 2553, 2731, 2849, 2835, 2711, 2529, 2311, 2076, 1842,
  1619, 1414, 1228, 1064, 921, 798, 693, 605, 531, 471, 422, 386, 358, 342, 334, 335,
  338, 351, 375, 408, 452, 508, 577, 660, 759, 876, 1013, 1170, 1350, 1551, 1772, 2007,
  2248, 2479
]
def certLowerResonanceBandSteps : List Nat :=
  certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps ++ certLowerResonanceBandFinalSteps

private theorem certLowerResonanceBand_entry_valid :
    checkBandChain16D cert16DGlobal 1737606 1942086 certLowerResonanceBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_initial_valid :
    checkBandChain16D cert16DGlobal 1942086 2144188 certLowerResonanceBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lower_valid :
    checkBandChain16D cert16DGlobal 2144188 2340974 certLowerResonanceBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 2340974 2488836 certLowerResonanceBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_central_valid :
    checkBandChain16D cert16DGlobal 2488836 2661878 certLowerResonanceBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 2661878 2857338 certLowerResonanceBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_upper_valid :
    checkBandChain16D cert16DGlobal 2857338 3031392 certLowerResonanceBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_final_valid :
    checkBandChain16D cert16DGlobal 3031392 3214098 certLowerResonanceBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certLowerResonanceBand_valid :
    checkBandChain16D cert16DGlobal certLowerResonanceBandStart certLowerResonanceBandEnd certLowerResonanceBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 1737606 3031392 3214098
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps) certLowerResonanceBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 1737606 2857338 3031392
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps) certLowerResonanceBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 1737606 2661878 2857338
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps) certLowerResonanceBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 1737606 2488836 2661878
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps) certLowerResonanceBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 1737606 2340974 2488836
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps) certLowerResonanceBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 1737606 2144188 2340974
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps) certLowerResonanceBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 1737606 1942086 2144188
    (certLowerResonanceBandEntrySteps) certLowerResonanceBandInitialSteps
    certLowerResonanceBand_entry_valid certLowerResonanceBand_initial_valid) certLowerResonanceBand_lower_valid) certLowerResonanceBand_lowermid_valid) certLowerResonanceBand_central_valid) certLowerResonanceBand_uppermid_valid) certLowerResonanceBand_upper_valid) certLowerResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity16D

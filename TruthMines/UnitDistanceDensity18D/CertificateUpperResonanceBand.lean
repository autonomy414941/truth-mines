import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateUpperResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper hypermetric resonance region `[27494440 / 65536, 36021562 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certUpperResonanceBandStart : Nat := 27494440

def certUpperResonanceBandEnd : Nat := 36021562

private def certUpperResonanceBandEntrySteps : List Nat := [
  7705, 9301, 11067, 12887, 14548, 15741, 15596, 14318, 12617, 10792, 9042, 7471, 6117, 4980, 4038, 3269,
  2643, 2138, 1732, 1407, 1148, 944, 785, 664, 575, 516, 483, 478, 478, 501, 551, 629,
  739, 884, 1071, 1310, 1611, 1988, 2458, 3041, 3761, 4646, 5722, 7013, 8530, 10253, 12105, 13918,
  15415, 16127, 15130, 13540, 11698, 9861, 8173, 6700, 5453, 4419, 3571, 2882, 2326, 1879, 1521, 1236,
  1011, 835, 700, 600, 530, 488, 474, 474, 489, 531, 601, 701, 837, 1013, 1239, 1525,
  1884, 2334, 2894, 3588, 4443, 5488, 6750, 8244, 9960, 11833, 13713, 15334, 16339, 15507, 13952, 12089
]

private def certUpperResonanceBandInitialSteps : List Nat := [
  10200, 8454, 6923, 5627, 4552, 3672, 2957, 2381, 1919, 1550, 1257, 1026, 846, 708, 605, 534,
  492, 479, 479, 494, 538, 611, 716, 857, 1040, 1275, 1574, 1949, 2420, 3006, 3735, 4633,
  5732, 7058, 8624, 10411, 12341, 14233, 15787, 16441, 15338, 13646, 11711, 9808, 8081, 6587, 5333, 4300,
  3459, 2780, 2234, 1798, 1451, 1177, 963, 797, 671, 581, 522, 492, 493, 493, 525, 586,
  678, 806, 975, 1193, 1472, 1825, 2268, 2824, 3516, 4374, 5428, 6709, 8237, 10004, 11949, 13918,
  15630, 16699, 15813, 14168, 12215, 10252, 8451, 6886, 5569, 4484, 3601, 2888, 2316, 1861, 1499, 1213,
  990
]

private def certUpperResonanceBandLowerSteps : List Nat := [
  818, 689, 596, 536, 507, 507, 510, 545, 611, 711, 848, 1029, 1263, 1563, 1942, 2420,
  3018, 3765, 4691, 5828, 7205, 8838, 10707, 12722, 14685, 16259, 16701, 15431, 13591, 11565, 9613, 7869,
  6377, 5136, 4122, 3301, 2642, 2117, 1700, 1370, 1112, 913, 761, 650, 575, 534, 526, 526,
  552, 611, 704, 836, 1012, 1242, 1536, 1911, 2384, 2979, 3723, 4648, 5788, 7174, 8822, 10716,
  12768, 14777, 16400, 16877, 15579, 13697, 11630, 9644, 7875, 6368, 5117, 4098, 3276, 2618, 2094, 1679,
  1353, 1099, 904, 757, 652, 584, 552, 552, 555, 594, 669, 782, 937, 1143, 1410, 1752,
  2187
]

private def certUpperResonanceBandLowerMidSteps : List Nat := [
  2736, 3426, 4288, 5356, 6665, 8241, 10082, 12131, 14229, 16072, 17226, 16232, 14447, 12359, 10291, 8418,
  6809, 5469, 4375, 3492, 2785, 2224, 1780, 1431, 1160, 951, 796, 684, 612, 578, 578, 582,
  625, 706, 827, 994, 1216, 1504, 1873, 2343, 2937, 3684, 4617, 5774, 7187, 8878, 10832, 12962,
  15056, 16746, 17183, 15786, 13800, 11649, 9606, 7803, 6279, 5024, 4006, 3190, 2541, 2028, 1625, 1310,
  1068, 885, 752, 662, 614, 606, 606, 640, 714, 830, 993, 1212, 1499, 1868, 2339, 2936,
  3689, 4632, 5804, 7238, 8959, 10950, 13122, 15253, 16958, 17304, 15833, 13786, 11594, 9530, 7718, 6195,
  4945
]

private def certUpperResonanceBandCentralSteps : List Nat := [
  3935, 3128, 2488, 1984, 1589, 1283, 1049, 874, 751, 672, 636, 636, 645, 697, 793, 935,
  1132, 1392, 1731, 2166, 2721, 3424, 4309, 5414, 6778, 8430, 10372, 12542, 14761, 16682, 17729, 16471,
  14487, 12255, 10101, 8188, 6570, 5238, 4163, 3304, 2623, 2087, 1668, 1344, 1097, 914, 784, 703,
  667, 667, 679, 738, 843, 999, 1214, 1498, 1868, 2344, 2951, 3720, 4689, 5898, 7384, 9173,
  11249, 13510, 15712, 17426, 17514, 15867, 13688, 11418, 9319, 7502, 5989, 4758, 3771, 2988, 2371, 1888,
  1514, 1228, 1013, 859, 757, 705, 703, 703, 752, 850, 1000, 1210, 1491, 1859, 2334, 2943
]

private def certUpperResonanceBandUpperMidSteps : List Nat := [
  3716, 4692, 5912, 7417, 9233, 11343, 13646, 15887, 17621, 17634, 15921, 13687, 11380, 9261, 7436, 5922,
  4695, 3714, 2939, 2329, 1855, 1488, 1210, 1004, 859, 769, 731, 730, 746, 815, 937, 1117,
  1364, 1692, 2120, 2671, 3376, 4271, 5398, 6799, 8511, 10541, 12826, 15176, 17209, 18189, 16771, 14619,
  12257, 10018, 8059, 6420, 5087, 4019, 3174, 2510, 1994, 1595, 1292, 1067, 909, 808, 763, 763,
  776, 844, 969, 1155, 1411, 1753, 2200, 2777, 3515, 4454, 5637, 7108, 8902, 11017, 13374, 15743,
  17689, 18149, 16494, 14215, 11817, 9598, 7685, 6101, 4821, 3801, 2998, 2371, 1884, 1512, 1232, 1029,
  891
]

private def certUpperResonanceBandUpperSteps : List Nat := [
  812, 793, 793, 835, 935, 1097, 1328, 1641, 2054, 2591, 3283, 4166, 5285, 6685, 8408, 10467,
  12810, 15252, 17405, 18557, 17113, 14887, 12440, 10128, 8115, 6439, 5082, 4002, 3151, 2486, 1972, 1580,
  1284, 1070, 925, 843, 824, 824, 868, 975, 1147, 1392, 1724, 2163, 2734, 3471, 4412, 5604,
  7095, 8923, 11092, 13523, 15981, 18007, 18447, 16695, 14316, 11839, 9569, 7626, 6028, 4745, 3729, 2933,
  2315, 1840, 1480, 1214, 1027, 908, 855, 855, 869, 949, 1096, 1315, 1618, 2023, 2555, 3244,
  4129, 5256, 6675, 8429, 10538, 12952, 15481, 17716, 18867, 17326, 15003, 12467, 10097, 8050, 6359, 4998,
  3921
]

private def certUpperResonanceBandFinalSteps : List Nat := [
  3078, 2425, 1923, 1543, 1263, 1065, 940, 884, 884, 899, 984, 1138, 1369, 1688, 2116, 2678,
  3408, 4346, 5541, 7045, 8900, 11117, 13622, 16178, 18304, 18780, 16944, 14466, 11906, 9577, 7598, 5981,
  4689, 3672, 2881, 2270, 1805, 1457, 1204, 1032, 934, 909, 909, 958, 1079, 1276, 1558, 1942,
  2451, 3118, 3980, 5084, 6484, 8230, 10349, 12806, 15428, 17814, 19285, 17769, 15378, 12755, 10300, 8184,
  6442, 5046, 3945, 3088, 2427, 1923, 1545, 1270, 1081, 970, 934, 934, 976, 1094, 1289, 1573,
  1961, 2478, 3156, 4034, 5163, 6595, 8383, 10553, 13065, 15730, 18118, 19373, 17720, 15240, 12577, 10117,
  8013
]
def certUpperResonanceBandSteps : List Nat :=
  certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps ++ certUpperResonanceBandFinalSteps

private theorem certUpperResonanceBand_entry_valid :
    checkBandChain18D cert18DGlobal 27494440 28555524 certUpperResonanceBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_initial_valid :
    checkBandChain18D cert18DGlobal 28555524 29480870 certUpperResonanceBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lower_valid :
    checkBandChain18D cert18DGlobal 29480870 30331994 certUpperResonanceBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 30331994 31509654 certUpperResonanceBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_central_valid :
    checkBandChain18D cert18DGlobal 31509654 32397450 certUpperResonanceBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 32397450 33603122 certUpperResonanceBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_upper_valid :
    checkBandChain18D cert18DGlobal 33603122 34814776 certUpperResonanceBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_final_valid :
    checkBandChain18D cert18DGlobal 34814776 36021562 certUpperResonanceBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certUpperResonanceBand_valid :
    checkBandChain18D cert18DGlobal certUpperResonanceBandStart certUpperResonanceBandEnd certUpperResonanceBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 27494440 34814776 36021562
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps) certUpperResonanceBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 27494440 33603122 34814776
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps) certUpperResonanceBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 27494440 32397450 33603122
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps) certUpperResonanceBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 27494440 31509654 32397450
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps) certUpperResonanceBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 27494440 30331994 31509654
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps) certUpperResonanceBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 27494440 29480870 30331994
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps) certUpperResonanceBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 27494440 28555524 29480870
    (certUpperResonanceBandEntrySteps) certUpperResonanceBandInitialSteps
    certUpperResonanceBand_entry_valid certUpperResonanceBand_initial_valid) certUpperResonanceBand_lower_valid) certUpperResonanceBand_lowermid_valid) certUpperResonanceBand_central_valid) certUpperResonanceBand_uppermid_valid) certUpperResonanceBand_upper_valid) certUpperResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity18D

import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateUpperMidResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper-middle hypermetric resonance region `[20023660 / 65536, 27494440 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certUpperMidResonanceBandStart : Nat := 20023660

def certUpperMidResonanceBandEnd : Nat := 27494440

private def certUpperMidResonanceBandEntrySteps : List Nat := [
  1517, 1706, 1947, 2246, 2611, 3051, 3576, 4196, 4920, 5755, 6702, 7751, 8872, 10012, 11087, 11980,
  12561, 12403, 11710, 10745, 9636, 8491, 7384, 6362, 5446, 4644, 3951, 3361, 2864, 2448, 2105, 1825,
  1601, 1427, 1300, 1215, 1173, 1173, 1174, 1217, 1303, 1432, 1607, 1834, 2116, 2464, 2884, 3389,
  3988, 4692, 5510, 6445, 7491, 8627, 9804, 10944, 11933, 12634, 12707, 12076, 11130, 10006, 8826, 7674,
  6605, 5645, 4802, 4075, 3455, 2933, 2497, 2137, 1842, 1606, 1421, 1283, 1189, 1137, 1126, 1126,
  1159, 1233, 1350, 1512, 1723, 1990, 2319, 2720, 3203, 3780, 4461, 5258, 6177, 7216, 8358, 9564
]

private def certUpperMidResonanceBandInitialSteps : List Nat := [
  10762, 11842, 12664, 12992, 12439, 11525, 10395, 9182, 7985, 6867, 5859, 4974, 4210, 3559, 3011, 2553,
  2174, 1864, 1616, 1419, 1270, 1165, 1102, 1080, 1080, 1101, 1163, 1267, 1415, 1610, 1859, 2169,
  2548, 3007, 3558, 4213, 4984, 5880, 6904, 8044, 9270, 10518, 11686, 12635, 13209, 12820, 11958, 10833,
  9592, 8349, 7177, 6116, 5183, 4376, 3688, 3109, 2626, 2226, 1898, 1633, 1423, 1262, 1145, 1070,
  1036, 1036, 1043, 1091, 1181, 1313, 1490, 1719, 2006, 2359, 2789, 3308, 3928, 4664, 5525, 6519,
  7642, 8871, 10156, 11407, 12490, 13242, 13213, 12451, 11362, 10107, 8819, 7588, 6465, 5471, 4610, 3875,
  3256
]

private def certUpperMidResonanceBandLowerSteps : List Nat := [
  2739, 2311, 1959, 1674, 1446, 1269, 1137, 1047, 997, 987, 987, 1018, 1089, 1201, 1357, 1560,
  1818, 2139, 2531, 3008, 3581, 4266, 5075, 6019, 7101, 8309, 9609, 10928, 12149, 13112, 13597, 13019,
  12023, 10785, 9461, 8164, 6963, 5890, 4957, 4159, 3484, 2920, 2452, 2066, 1752, 1500, 1301, 1148,
  1039, 969, 939, 939, 948, 997, 1085, 1214, 1388, 1611, 1892, 2239, 2664, 3178, 3797, 4535,
  5406, 6418, 7573, 8851, 10203, 11540, 12719, 13562, 13609, 12816, 11663, 10334, 8975, 7682, 6509, 5478,
  4589, 3836, 3204, 2678, 2244, 1889, 1601, 1372, 1192, 1057, 963, 907, 889, 889, 910, 969,
  1067
]

private def certUpperMidResonanceBandLowerMidSteps : List Nat := [
  1206, 1390, 1625, 1919, 2282, 2726, 3263, 3911, 4683, 5594, 6654, 7859, 9188, 10582, 11938, 13098,
  13868, 13644, 12719, 11470, 10083, 8699, 7404, 6244, 5233, 4369, 3640, 3031, 2527, 2113, 1774, 1501,
  1284, 1116, 990, 903, 853, 841, 841, 866, 928, 1028, 1168, 1353, 1589, 1884, 2248, 2694,
  3235, 3888, 4669, 5593, 6671, 7901, 9260, 10691, 12085, 13277, 14063, 13796, 12824, 11528, 10100, 8684,
  7368, 6194, 5178, 4310, 3580, 2972, 2470, 2059, 1723, 1453, 1238, 1071, 945, 859, 808, 793,
  793, 815, 873, 967, 1100, 1276, 1502, 1785, 2136, 2566, 3091, 3725, 4488, 5395, 6459, 7684,
  9052
]

private def certUpperMidResonanceBandCentralSteps : List Nat := [
  10513, 11966, 13248, 14151, 14096, 13166, 11868, 10409, 8948, 7583, 6364, 5307, 4407, 3651, 3022, 2504,
  2078, 1732, 1453, 1230, 1056, 924, 830, 771, 747, 747, 758, 804, 885, 1002, 1160, 1364,
  1622, 1943, 2339, 2823, 3412, 4124, 4977, 5987, 7163, 8500, 9963, 11474, 12891, 14011, 14499, 13751,
  12533, 11074, 9562, 8121, 6820, 5684, 4713, 3897, 3217, 2656, 2196, 1821, 1518, 1274, 1083, 935,
  825, 751, 710, 703, 703, 730, 790, 884, 1016, 1189, 1410, 1688, 2033, 2458, 2977, 3609,
  4373, 5286, 6366, 7619, 9032, 10558, 12095, 13474, 14468, 14477, 13503, 12133, 10596, 9065, 7643, 6381
]

private def certUpperMidResonanceBandUpperMidSteps : List Nat := [
  5292, 4371, 3602, 2965, 2441, 2014, 1667, 1388, 1165, 990, 856, 758, 695, 662, 663, 663,
  697, 762, 861, 996, 1174, 1399, 1682, 2033, 2466, 2997, 3643, 4425, 5362, 6472, 7761, 9214,
  10781, 12352, 13744, 14715, 14569, 13506, 12066, 10483, 8926, 7496, 6235, 5155, 4245, 3487, 2863, 2351,
  1934, 1597, 1325, 1109, 940, 810, 716, 654, 623, 623, 623, 654, 717, 811, 941, 1111,
  1328, 1601, 1941, 2360, 2875, 3505, 4269, 5190, 6285, 7565, 9022, 10611, 12231, 13704, 14785, 14846,
  13822, 12377, 10760, 9159, 7683, 6381, 5264, 4325, 3545, 2903, 2377, 1949, 1603, 1325, 1103, 929,
  795
]

private def certUpperMidResonanceBandUpperSteps : List Nat := [
  696, 628, 591, 583, 583, 606, 659, 742, 858, 1012, 1209, 1459, 1771, 2158, 2635, 3220,
  3934, 4799, 5837, 7063, 8478, 10056, 11719, 13315, 14611, 15241, 14407, 13041, 11418, 9759, 8202, 6814,
  5619, 4610, 3771, 3081, 2516, 2056, 1684, 1385, 1146, 956, 810, 699, 621, 571, 551, 551,
  560, 597, 664, 762, 893, 1065, 1283, 1558, 1900, 2324, 2849, 3491, 4275, 5223, 6356, 7688,
  9210, 10875, 12574, 14110, 15211, 15120, 13970, 12408, 10704, 9045, 7536, 6220, 5102, 4168, 3398, 2768,
  2254, 1839, 1504, 1236, 1023, 856, 728, 634, 569, 532, 524, 524, 544, 592, 669, 777,
  921
]

private def certUpperMidResonanceBandFinalSteps : List Nat := [
  1106, 1341, 1636, 2004, 2459, 3021, 3711, 4553, 5570, 6784, 8203, 9810, 11539, 13250, 14710, 15617,
  14933, 13561, 11878, 10136, 8493, 7031, 5773, 4715, 3839, 3121, 2536, 2061, 1678, 1371, 1126, 933,
  782, 668, 585, 531, 504, 504, 506, 535, 591, 676, 794, 948, 1146, 1396, 1710, 2101,
  2586, 3185, 3921, 4819, 5903, 7194, 8696, 10381, 12162, 13868, 15228, 15712, 14701, 13157, 11391, 9632,
  8014, 6598, 5393, 4390, 3563, 2889, 2341, 1900, 1544, 1261, 1035, 858, 722, 619, 548, 503,
  486, 486, 497, 534, 599, 694, 822, 989, 1202, 1471, 1809, 2229, 2751, 3396, 4189, 5156,
  6322
]
def certUpperMidResonanceBandSteps : List Nat :=
  certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps ++ certUpperMidResonanceBandUpperMidSteps ++ certUpperMidResonanceBandUpperSteps ++ certUpperMidResonanceBandFinalSteps

private theorem certUpperMidResonanceBand_entry_valid :
    checkBandChain18D cert18DGlobal 20023660 20964786 certUpperMidResonanceBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_initial_valid :
    checkBandChain18D cert18DGlobal 20964786 22043076 certUpperMidResonanceBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_lower_valid :
    checkBandChain18D cert18DGlobal 22043076 22905260 certUpperMidResonanceBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 22905260 23828892 certUpperMidResonanceBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_central_valid :
    checkBandChain18D cert18DGlobal 23828892 24898636 certUpperMidResonanceBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 24898636 25776068 certUpperMidResonanceBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_upper_valid :
    checkBandChain18D cert18DGlobal 25776068 26612796 certUpperMidResonanceBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_final_valid :
    checkBandChain18D cert18DGlobal 26612796 27494440 certUpperMidResonanceBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certUpperMidResonanceBand_valid :
    checkBandChain18D cert18DGlobal certUpperMidResonanceBandStart certUpperMidResonanceBandEnd certUpperMidResonanceBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 20023660 26612796 27494440
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps ++ certUpperMidResonanceBandUpperMidSteps ++ certUpperMidResonanceBandUpperSteps) certUpperMidResonanceBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 20023660 25776068 26612796
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps ++ certUpperMidResonanceBandUpperMidSteps) certUpperMidResonanceBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 20023660 24898636 25776068
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps) certUpperMidResonanceBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 20023660 23828892 24898636
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps) certUpperMidResonanceBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 20023660 22905260 23828892
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandLowerSteps) certUpperMidResonanceBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 20023660 22043076 22905260
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandInitialSteps) certUpperMidResonanceBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 20023660 20964786 22043076
    (certUpperMidResonanceBandEntrySteps) certUpperMidResonanceBandInitialSteps
    certUpperMidResonanceBand_entry_valid certUpperMidResonanceBand_initial_valid) certUpperMidResonanceBand_lower_valid) certUpperMidResonanceBand_lowermid_valid) certUpperMidResonanceBand_central_valid) certUpperMidResonanceBand_uppermid_valid) certUpperMidResonanceBand_upper_valid) certUpperMidResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity18D

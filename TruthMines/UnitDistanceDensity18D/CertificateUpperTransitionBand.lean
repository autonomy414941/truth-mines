import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateUpperTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper Hankel asymptotic transition region `[58727862 / 65536, 75150638 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certUpperTransitionBandStart : Nat := 58727862

def certUpperTransitionBandEnd : Nat := 75150638

private def certUpperTransitionBandEntrySteps : List Nat := [
  1275, 1486, 1893, 2536, 3485, 4850, 6780, 9468, 13117, 17820, 23179, 27540, 24224, 18901, 13992, 10120,
  7248, 5179, 3715, 2695, 2003, 1561, 1327, 1300, 1300, 1485, 1872, 2496, 3426, 4768, 6674, 9335,
  12963, 17666, 23082, 27597, 24532, 19134, 14159, 10230, 7319, 5225, 3745, 2718, 2024, 1585, 1360, 1354,
  1354, 1568, 1995, 2674, 3683, 5138, 7200, 10074, 13967, 18933, 24400, 27836, 23378, 17908, 13131, 9444,
  6741, 4810, 3455, 2522, 1904, 1531, 1378, 1378, 1456, 1756, 2288, 3108, 4311, 6036, 8467, 11824,
  16277, 21671, 26818, 26145, 20824, 15533, 11245, 8039, 5728, 4095, 2962, 2196, 1712, 1462, 1449, 1450
]

private def certUpperTransitionBandInitialSteps : List Nat := [
  1677, 2136, 2870, 3962, 5541, 7780, 10898, 15097, 20352, 25817, 27292, 22240, 16753, 12172, 8709, 6200,
  4424, 3189, 2353, 1819, 1532, 1490, 1490, 1700, 2151, 2882, 3976, 5561, 7816, 10960, 15199, 20509,
  26015, 27335, 22193, 16672, 12089, 8636, 6143, 4382, 3163, 2342, 1826, 1565, 1565, 1565, 1826, 2342,
  3163, 4384, 6147, 8648, 12115, 16727, 22297, 27495, 26070, 20510, 15169, 10917, 7773, 5525, 3952, 2874,
  2165, 1745, 1586, 1586, 1705, 2085, 2748, 3765, 5257, 7397, 10403, 14503, 19746, 25448, 28124, 23139,
  17458, 12664, 9036, 6416, 4570, 3297, 2446, 1919, 1667, 1667, 1703, 2020, 2619, 3562, 4960, 6976,
  9827
]

private def certUpperTransitionBandLowerSteps : List Nat := [
  13749, 18850, 24636, 28755, 24087, 18315, 13318, 9506, 6745, 4799, 3455, 2558, 2000, 1732, 1732, 1763,
  2089, 2710, 3689, 5142, 7240, 10205, 14276, 19532, 25357, 28541, 23548, 17756, 12856, 9155, 6490, 4620,
  3339, 2492, 1984, 1774, 1774, 1880, 2288, 3014, 4137, 5792, 8171, 11513, 16036, 21671, 27346, 27234,
  21567, 15936, 11429, 8105, 5744, 4105, 3000, 2294, 1915, 1856, 1856, 2127, 2714, 3669, 5105, 7195,
  10165, 14264, 19589, 25538, 28842, 23727, 17825, 12862, 9134, 6463, 4601, 3335, 2514, 2046, 1906, 1906,
  2113, 2647, 3548, 4920, 6928, 9797, 13781, 19017, 25024, 29294, 24371, 18387, 13281, 9429, 6667, 4742,
  3435
]

private def certUpperTransitionBandLowerMidSteps : List Nat := [
  2590, 2112, 1977, 1977, 2204, 2773, 3728, 5180, 7305, 10337, 14531, 19982, 26026, 28900, 23551, 17581,
  12634, 8948, 6325, 4509, 3289, 2517, 2114, 2079, 2079, 2419, 3120, 4252, 5949, 8414, 11902, 16645,
  22542, 28285, 27116, 21118, 15435, 10992, 7763, 5498, 3953, 2941, 2343, 2118, 2118, 2288, 2831, 3778,
  5239, 7390, 10473, 14751, 20316, 26455, 28979, 23426, 17390, 12451, 8798, 6215, 4440, 3263, 2543, 2212,
  2212, 2292, 2768, 3650, 5034, 7091, 10055, 14198, 19658, 25874, 29527, 24161, 18018, 12913, 9123, 6439,
  4595, 3374, 2627, 2287, 2287, 2375, 2875, 3799, 5249, 7403, 10506, 14829, 20476, 26720, 29163, 23467,
  17352
]

private def certUpperTransitionBandCentralSteps : List Nat := [
  12386, 8736, 6169, 4418, 3273, 2598, 2344, 2344, 2538, 3154, 4229, 5888, 8333, 11830, 16634, 22684,
  28680, 27587, 21370, 15532, 11009, 7753, 5493, 3976, 3018, 2513, 2460, 2460, 2869, 3722, 5104, 7184,
  10205, 14449, 20061, 26432, 29718, 24064, 17811, 12700, 8945, 6312, 4525, 3368, 2707, 2502, 2503, 2784,
  3521, 4770, 6682, 9487, 13468, 18835, 25229, 30537, 25367, 18954, 13552, 9542, 6720, 4801, 3554, 2832,
  2585, 2585, 2845, 3581, 4845, 6788, 9646, 13708, 19182, 25659, 30550, 25137, 18694, 13332, 9376, 6605,
  4731, 3526, 2851, 2675, 2675, 3024, 3868, 5279, 7430, 10576, 15012, 20868, 27397, 29662, 23592, 17272
]

private def certUpperTransitionBandUpperMidSteps : List Nat := [
  12239, 8594, 6071, 4388, 3340, 2816, 2816, 2832, 3383, 4463, 6187, 8769, 12496, 17636, 24053, 30074,
  27089, 20496, 14692, 10334, 7263, 5179, 3834, 3068, 2836, 2836, 3172, 4040, 5510, 7762, 11063, 15712,
  21802, 28372, 29251, 22856, 16582, 11699, 8206, 5814, 4246, 3310, 2926, 2926, 3130, 3891, 5247, 7359,
  10482, 14924, 20848, 27548, 30107, 23895, 17432, 12313, 8631, 6103, 4441, 3443, 3017, 3017, 3201, 3964,
  5338, 7487, 10670, 15200, 21225, 27965, 29980, 23615, 17159, 12097, 8476, 6003, 4391, 3445, 3091, 3092,
  3370, 4243, 5767, 8126, 11600, 16499, 22864, 29475, 28792, 22074, 15855, 11133, 7807, 5564, 4137, 3358,
  3203
]

private def certUpperTransitionBandUpperSteps : List Nat := [
  3203, 3701, 4816, 6656, 9448, 13503, 19085, 25888, 31596, 25902, 19102, 13516, 9459, 6669, 4837, 3740,
  3278, 3278, 3493, 4349, 5887, 8290, 11845, 16868, 23381, 30029, 28613, 21740, 15538, 10885, 7635, 5468,
  4119, 3443, 3442, 3457, 4159, 5537, 7744, 11051, 15784, 22081, 28994, 29888, 23131, 16653, 11672, 8169,
  5822, 4348, 3579, 3517, 3517, 4175, 5526, 7716, 11014, 15753, 22086, 29083, 30077, 23247, 16691, 11688,
  8179, 5837, 4378, 3640, 3640, 3642, 4384, 5849, 8201, 11728, 16762, 23371, 30258, 29104, 22052, 15704,
  10972, 7693, 5534, 4230, 3654, 3654, 3852, 4788, 6496, 9181, 13159, 18742, 25746, 32012, 26859, 19753,
  13914
]

private def certUpperTransitionBandFinalSteps : List Nat := [
  9707, 6851, 5022, 3999, 3731, 3731, 4264, 5547, 7697, 10982, 15745, 22165, 29339, 30439, 23438, 16763,
  11709, 8193, 5875, 4471, 3843, 3843, 4038, 5020, 6821, 9658, 13861, 19728, 26932, 32293, 25954, 18854,
  13215, 9217, 6543, 4875, 4026, 4012, 4013, 4839, 6482, 9128, 13094, 18710, 25836, 32326, 27202, 19940,
  14004, 9757, 6901, 5106, 4164, 4070, 4070, 4846, 6455, 9073, 13015, 18621, 25775, 32374, 27415, 20092,
  14102, 9821, 6950, 5155, 4231, 4190, 4191, 5042, 6757, 9528, 13685, 19554, 26878, 32815, 26400, 19135,
  13379, 9324, 6637, 4998, 4235, 4236, 4398, 5451, 7419, 10536, 15154, 21538, 29026, 31641, 24506, 17496,
  12184
]
def certUpperTransitionBandSteps : List Nat :=
  certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps ++ certUpperTransitionBandFinalSteps

private theorem certUpperTransitionBand_entry_valid :
    checkBandChain18D cert18DGlobal 58727862 60377856 certUpperTransitionBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_initial_valid :
    checkBandChain18D cert18DGlobal 60377856 62086218 certUpperTransitionBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lower_valid :
    checkBandChain18D cert18DGlobal 62086218 64066950 certUpperTransitionBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 64066950 66058562 certUpperTransitionBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_central_valid :
    checkBandChain18D cert18DGlobal 66058562 68120124 certUpperTransitionBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 68120124 70258378 certUpperTransitionBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_upper_valid :
    checkBandChain18D cert18DGlobal 70258378 72670036 certUpperTransitionBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_final_valid :
    checkBandChain18D cert18DGlobal 72670036 75150638 certUpperTransitionBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certUpperTransitionBand_valid :
    checkBandChain18D cert18DGlobal certUpperTransitionBandStart certUpperTransitionBandEnd certUpperTransitionBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 58727862 72670036 75150638
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps) certUpperTransitionBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 58727862 70258378 72670036
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps) certUpperTransitionBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 58727862 68120124 70258378
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps) certUpperTransitionBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 58727862 66058562 68120124
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps) certUpperTransitionBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 58727862 64066950 66058562
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps) certUpperTransitionBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 58727862 62086218 64066950
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps) certUpperTransitionBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 58727862 60377856 62086218
    (certUpperTransitionBandEntrySteps) certUpperTransitionBandInitialSteps
    certUpperTransitionBand_entry_valid certUpperTransitionBand_initial_valid) certUpperTransitionBand_lower_valid) certUpperTransitionBand_lowermid_valid) certUpperTransitionBand_central_valid) certUpperTransitionBand_uppermid_valid) certUpperTransitionBand_upper_valid) certUpperTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity18D

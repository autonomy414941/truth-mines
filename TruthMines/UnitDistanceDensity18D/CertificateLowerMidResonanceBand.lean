import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateLowerMidResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower-middle hypermetric resonance region `[8490838 / 65536, 12986196 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certLowerMidResonanceBandStart : Nat := 8490838

def certLowerMidResonanceBandEnd : Nat := 12986196

private def certLowerMidResonanceBandEntrySteps : List Nat := [
  852, 927, 1009, 1099, 1196, 1302, 1416, 1541, 1676, 1822, 1980, 2150, 2332, 2528, 2737, 2959,
  3193, 3440, 3697, 3962, 4233, 4506, 4777, 5041, 5291, 5520, 5721, 5888, 6013, 6091, 6084, 6007,
  5883, 5717, 5515, 5285, 5033, 4767, 4493, 4216, 3941, 3672, 3411, 3161, 2923, 2698, 2487, 2289,
  2105, 1933, 1775, 1628, 1493, 1369, 1255, 1150, 1054, 966, 885, 812, 744, 683, 628, 577,
  531, 489, 451, 417, 387, 359, 335, 313, 294, 277, 263, 251, 241, 233, 227, 223,
  221, 221, 221, 223, 227, 233, 241, 251, 263, 277, 294, 313, 335, 359, 387, 418
]

private def certLowerMidResonanceBandInitialSteps : List Nat := [
  452, 490, 532, 578, 629, 685, 747, 815, 889, 971, 1060, 1158, 1265, 1382, 1509, 1648,
  1799, 1962, 2139, 2331, 2537, 2758, 2995, 3246, 3511, 3789, 4077, 4373, 4672, 4969, 5259, 5534,
  5785, 6004, 6183, 6313, 6388, 6352, 6251, 6097, 5898, 5661, 5396, 5111, 4814, 4511, 4210, 3913,
  3626, 3351, 3089, 2843, 2611, 2396, 2195, 2010, 1839, 1682, 1538, 1405, 1284, 1174, 1074, 982,
  899, 824, 756, 694, 638, 588, 544, 504, 468, 437, 410, 386, 366, 350, 336, 326,
  319, 315, 313, 313, 315, 321, 329, 340, 354, 372, 393, 418, 447, 479, 516, 558,
  604
]

private def certLowerMidResonanceBandLowerSteps : List Nat := [
  656, 714, 778, 849, 928, 1015, 1110, 1215, 1331, 1458, 1597, 1749, 1915, 2095, 2292, 2504,
  2734, 2981, 3245, 3525, 3821, 4130, 4449, 4774, 5099, 5417, 5721, 6001, 6245, 6445, 6590, 6673,
  6627, 6509, 6333, 6107, 5841, 5545, 5230, 4903, 4574, 4248, 3931, 3626, 3335, 3061, 2805, 2566,
  2345, 2141, 1953, 1781, 1624, 1481, 1351, 1233, 1126, 1029, 942, 864, 794, 731, 675, 626,
  583, 546, 514, 487, 464, 447, 434, 425, 421, 421, 422, 427, 436, 450, 469, 492,
  520, 554, 593, 637, 688, 745, 810, 883, 964, 1054, 1154, 1265, 1388, 1523, 1672, 1836,
  2016
]

private def certLowerMidResonanceBandLowerMidSteps : List Nat := [
  2213, 2427, 2660, 2913, 3184, 3475, 3785, 4110, 4450, 4799, 5152, 5501, 5837, 6151, 6430, 6661,
  6835, 6940, 6913, 6791, 6604, 6359, 6070, 5748, 5405, 5051, 4696, 4345, 4005, 3680, 3373, 3084,
  2816, 2567, 2338, 2128, 1936, 1761, 1603, 1459, 1330, 1213, 1109, 1015, 932, 858, 793, 736,
  687, 646, 610, 582, 560, 544, 534, 530, 530, 533, 541, 556, 576, 603, 637, 677,
  724, 780, 843, 915, 997, 1089, 1192, 1307, 1435, 1577, 1735, 1909, 2102, 2313, 2544, 2796,
  3070, 3365, 3682, 4020, 4375, 4744, 5122, 5502, 5874, 6227, 6548, 6823, 7038, 7181, 7207, 7097,
  6911
]

private def certLowerMidResonanceBandCentralSteps : List Nat := [
  6659, 6354, 6011, 5643, 5262, 4879, 4502, 4138, 3790, 3462, 3156, 2872, 2610, 2371, 2152, 1953,
  1774, 1612, 1466, 1336, 1220, 1117, 1025, 946, 876, 816, 766, 724, 691, 665, 648, 638,
  637, 637, 643, 657, 679, 709, 747, 794, 850, 915, 991, 1078, 1177, 1288, 1414, 1555,
  1712, 1887, 2081, 2296, 2532, 2792, 3075, 3383, 3715, 4070, 4446, 4838, 5243, 5650, 6051, 6432,
  6779, 7076, 7306, 7455, 7464, 7333, 7117, 6832, 6492, 6115, 5714, 5304, 4895, 4496, 4114, 3752,
  3414, 3100, 2812, 2548, 2307, 2090, 1894, 1718, 1561, 1421, 1297, 1188, 1092, 1010, 940, 880
]

private def certLowerMidResonanceBandUpperMidSteps : List Nat := [
  832, 794, 766, 747, 738, 738, 739, 750, 771, 801, 842, 893, 954, 1028, 1113, 1212,
  1325, 1454, 1599, 1763, 1946, 2150, 2377, 2629, 2905, 3209, 3539, 3896, 4278, 4683, 5106, 5540,
  5975, 6399, 6798, 7151, 7440, 7650, 7760, 7663, 7467, 7188, 6843, 6449, 6026, 5589, 5151, 4722,
  4311, 3923, 3560, 3224, 2916, 2636, 2382, 2153, 1948, 1764, 1602, 1458, 1333, 1223, 1129, 1049,
  982, 928, 887, 857, 839, 833, 833, 839, 856, 885, 926, 980, 1046, 1126, 1220, 1330,
  1456, 1600, 1764, 1949, 2157, 2389, 2648, 2934, 3250, 3595, 3970, 4373, 4802, 5251, 5713, 6177,
  6629
]

private def certLowerMidResonanceBandUpperSteps : List Nat := [
  7050, 7422, 7722, 7932, 8007, 7877, 7642, 7321, 6933, 6500, 6042, 5574, 5112, 4664, 4239, 3841,
  3472, 3134, 2826, 2547, 2297, 2074, 1875, 1700, 1546, 1412, 1296, 1198, 1115, 1048, 996, 957,
  933, 922, 922, 925, 942, 973, 1018, 1077, 1151, 1241, 1348, 1473, 1617, 1783, 1971, 2184,
  2423, 2691, 2990, 3320, 3683, 4078, 4505, 4960, 5437, 5928, 6420, 6897, 7339, 7723, 8024, 8222,
  8233, 8056, 7772, 7400, 6966, 6491, 5997, 5502, 5019, 4557, 4122, 3720, 3350, 3014, 2711, 2439,
  2197, 1983, 1794, 1630, 1487, 1365, 1263, 1178, 1111, 1060, 1025, 1006, 1004, 1004, 1017, 1046,
  1091
]

private def certLowerMidResonanceBandFinalSteps : List Nat := [
  1153, 1232, 1328, 1444, 1580, 1738, 1920, 2128, 2364, 2630, 2928, 3260, 3627, 4031, 4469, 4940,
  5438, 5954, 6477, 6989, 7468, 7889, 8225, 8452, 8491, 8311, 8012, 7618, 7155, 6651, 6127, 5604,
  5095, 4611, 4158, 3740, 3359, 3014, 2705, 2429, 2185, 1971, 1784, 1622, 1484, 1368, 1273, 1197,
  1140, 1101, 1081, 1078, 1078, 1094, 1128, 1180, 1250, 1341, 1451, 1584, 1740, 1921, 2130, 2369,
  2640, 2946, 3288, 3668, 4088, 4546, 5039, 5563, 6108, 6660, 7201, 7706, 8147, 8493, 8718, 8713,
  8495, 8153, 7718, 7213, 6671, 6116, 5567, 5039, 4541, 4079, 3656, 3274, 2930, 2624, 2354, 2117,
  1910
]
def certLowerMidResonanceBandSteps : List Nat :=
  certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps ++ certLowerMidResonanceBandUpperMidSteps ++ certLowerMidResonanceBandUpperSteps ++ certLowerMidResonanceBandFinalSteps

private theorem certLowerMidResonanceBand_entry_valid :
    checkBandChain18D cert18DGlobal 8490838 8893464 certLowerMidResonanceBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_initial_valid :
    checkBandChain18D cert18DGlobal 8893464 9309422 certLowerMidResonanceBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_lower_valid :
    checkBandChain18D cert18DGlobal 9309422 9752888 certLowerMidResonanceBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 9752888 10370150 certLowerMidResonanceBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_central_valid :
    checkBandChain18D cert18DGlobal 10370150 10939398 certLowerMidResonanceBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 10939398 11501444 certLowerMidResonanceBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_upper_valid :
    checkBandChain18D cert18DGlobal 11501444 12193646 certLowerMidResonanceBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_final_valid :
    checkBandChain18D cert18DGlobal 12193646 12986196 certLowerMidResonanceBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certLowerMidResonanceBand_valid :
    checkBandChain18D cert18DGlobal certLowerMidResonanceBandStart certLowerMidResonanceBandEnd certLowerMidResonanceBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 8490838 12193646 12986196
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps ++ certLowerMidResonanceBandUpperMidSteps ++ certLowerMidResonanceBandUpperSteps) certLowerMidResonanceBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 8490838 11501444 12193646
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps ++ certLowerMidResonanceBandUpperMidSteps) certLowerMidResonanceBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 8490838 10939398 11501444
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps) certLowerMidResonanceBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 8490838 10370150 10939398
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps) certLowerMidResonanceBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 8490838 9752888 10370150
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandLowerSteps) certLowerMidResonanceBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 8490838 9309422 9752888
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandInitialSteps) certLowerMidResonanceBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 8490838 8893464 9309422
    (certLowerMidResonanceBandEntrySteps) certLowerMidResonanceBandInitialSteps
    certLowerMidResonanceBand_entry_valid certLowerMidResonanceBand_initial_valid) certLowerMidResonanceBand_lower_valid) certLowerMidResonanceBand_lowermid_valid) certLowerMidResonanceBand_central_valid) certLowerMidResonanceBand_uppermid_valid) certLowerMidResonanceBand_upper_valid) certLowerMidResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity18D

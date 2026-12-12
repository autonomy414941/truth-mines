import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateCentralResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
central hypermetric resonance region `[3214098 / 16384, 4930542 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certCentralResonanceBandStart : Nat := 3214098

def certCentralResonanceBandEnd : Nat := 4930542

private def certCentralResonanceBandEntrySteps : List Nat := [
  2682, 2833, 2896, 2801, 2637, 2427, 2193, 1953, 1720, 1504, 1307, 1133, 980, 849, 737, 642,
  564, 500, 449, 410, 381, 364, 358, 358, 362, 378, 405, 443, 492, 554, 631, 723,
  833, 963, 1113, 1286, 1482, 1699, 1933, 2177, 2418, 2638, 2813, 2921, 2868, 2722, 2521, 2288,
  2044, 1804, 1579, 1373, 1190, 1030, 891, 772, 673, 591, 523, 470, 428, 400, 383, 377,
  378, 384, 402, 432, 473, 528, 596, 680, 781, 901, 1043, 1206, 1392, 1602, 1832, 2076,
  2325
]

private def certCentralResonanceBandInitialSteps : List Nat := [
  2561, 2764, 2908, 2936, 2819, 2635, 2409, 2163, 1916, 1680, 1463, 1269, 1097, 949, 822, 715,
  627, 553, 496, 450, 419, 400, 392, 392, 398, 416, 446, 489, 546, 617, 704, 809,
  934, 1081, 1251, 1444, 1662, 1899, 2149, 2400, 2635, 2829, 2957, 2937, 2798, 2597, 2359, 2107,
  1859, 1624, 1411, 1221, 1055, 912, 791, 689, 605, 538, 485, 446, 420, 407, 407, 407,
  419, 445, 484, 536, 603, 687, 788, 909, 1052, 1218, 1409, 1624, 1861, 2113, 2369, 2612,
  2819, 2964
]

private def certCentralResonanceBandLowerSteps : List Nat := [
  2977, 2848, 2651, 2413, 2159, 1905, 1665, 1445, 1250, 1079, 932, 807, 703, 616, 547, 493,
  453, 426, 412, 412, 412, 426, 453, 493, 547, 616, 702, 807, 932, 1080, 1252, 1449,
  1671, 1914, 2172, 2431, 2673, 2874, 3006, 2980, 2833, 2622, 2374, 2114, 1859, 1620, 1403, 1211,
  1044, 901, 781, 680, 598, 532, 481, 445, 422, 413, 413, 417, 435, 466, 512, 572,
  647, 741, 855, 990, 1148, 1332, 1542, 1775, 2029, 2293, 2552, 2783, 2961, 3048, 2945, 2763,
  2528, 2269
]

private def certCentralResonanceBandLowerMidSteps : List Nat := [
  2005, 1753, 1521, 1314, 1132, 975, 841, 729, 637, 563, 504, 460, 430, 413, 410, 410,
  422, 447, 485, 538, 606, 691, 795, 920, 1068, 1241, 1440, 1665, 1913, 2177, 2444, 2695,
  2905, 3044, 3024, 2872, 2654, 2399, 2132, 1870, 1625, 1404, 1208, 1039, 895, 773, 672, 589,
  523, 472, 436, 414, 404, 404, 409, 428, 460, 506, 566, 643, 739, 854, 992, 1154,
  1342, 1557, 1797, 2057, 2328, 2594, 2830, 3009, 3084, 2969, 2774, 2529, 2261, 1991, 1735, 1500,
  1291, 1109
]

private def certCentralResonanceBandCentralSteps : List Nat := [
  953, 820, 710, 618, 544, 487, 444, 415, 398, 396, 396, 408, 433, 471, 525, 593,
  678, 782, 908, 1057, 1232, 1433, 1661, 1914, 2184, 2459, 2718, 2936, 3081, 3062, 2905, 2680,
  2417, 2142, 1874, 1624, 1399, 1201, 1030, 884, 761, 659, 575, 509, 458, 421, 396, 386,
  385, 388, 405, 435, 477, 536, 609, 700, 811, 944, 1102, 1285, 1496, 1734, 1996, 2272,
  2549, 2803, 3006, 3126, 3041, 2857, 2614, 2341, 2062, 1796, 1551, 1333, 1141, 977, 838, 721,
  624
]

private def certCentralResonanceBandUpperMidSteps : List Nat := [
  546, 483, 436, 402, 381, 373, 373, 379, 398, 430, 475, 535, 610, 705, 818, 954,
  1115, 1303, 1519, 1762, 2028, 2308, 2587, 2841, 3039, 3149, 3041, 2845, 2593, 2315, 2035, 1767,
  1524, 1306, 1117, 955, 818, 702, 608, 531, 470, 423, 390, 370, 361, 362, 368, 387,
  418, 463, 522, 597, 689, 801, 936, 1095, 1282, 1496, 1739, 2006, 2289, 2572, 2833, 3041,
  3163, 3070, 2878, 2626, 2345, 2061, 1790, 1542, 1320, 1128, 963, 823, 706, 608, 530, 468,
  418, 384
]

private def certCentralResonanceBandUpperSteps : List Nat := [
  363, 352, 352, 356, 372, 402, 443, 498, 569, 657, 765, 894, 1048, 1228, 1436, 1674,
  1937, 2220, 2509, 2782, 3010, 3159, 3122, 2948, 2705, 2425, 2137, 1858, 1601, 1372, 1171, 998,
  851, 729, 626, 543, 475, 424, 386, 361, 346, 346, 346, 359, 384, 421, 473, 537,
  620, 720, 842, 987, 1159, 1359, 1588, 1845, 2125, 2417, 2702, 2953, 3135, 3178, 3032, 2806,
  2531, 2240, 1953, 1686, 1445, 1233, 1050, 895, 764, 654, 565, 492, 436, 394, 364, 345,
  341, 342
]

private def certCentralResonanceBandFinalSteps : List Nat := [
  350, 371, 404, 450, 510, 587, 682, 797, 935, 1098, 1290, 1511, 1762, 2038, 2331, 2624,
  2893, 3104, 3221, 3105, 2896, 2629, 2337, 2044, 1767, 1515, 1293, 1101, 936, 798, 682, 588,
  510, 449, 403, 369, 349, 342, 342, 348, 366, 397, 441, 499, 573, 665, 776, 911,
  1072, 1260, 1478, 1726, 2002, 2296, 2594, 2871, 3096, 3231, 3143, 2943, 2678, 2384, 2087, 1805,
  1548, 1320, 1123, 955, 813, 695, 597, 518, 457, 410, 375, 354, 347, 347, 354, 372,
  404, 449
]
def certCentralResonanceBandSteps : List Nat :=
  certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps ++ certCentralResonanceBandFinalSteps

private theorem certCentralResonanceBand_entry_valid :
    checkBandChain16D cert16DGlobal 3214098 3415898 certCentralResonanceBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_initial_valid :
    checkBandChain16D cert16DGlobal 3415898 3638874 certCentralResonanceBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lower_valid :
    checkBandChain16D cert16DGlobal 3638874 3869738 certCentralResonanceBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 3869738 4091558 certCentralResonanceBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_central_valid :
    checkBandChain16D cert16DGlobal 4091558 4303542 certCentralResonanceBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 4303542 4513220 certCentralResonanceBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_upper_valid :
    checkBandChain16D cert16DGlobal 4513220 4721556 certCentralResonanceBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_final_valid :
    checkBandChain16D cert16DGlobal 4721556 4930542 certCentralResonanceBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certCentralResonanceBand_valid :
    checkBandChain16D cert16DGlobal certCentralResonanceBandStart certCentralResonanceBandEnd certCentralResonanceBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 3214098 4721556 4930542
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps) certCentralResonanceBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 3214098 4513220 4721556
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps) certCentralResonanceBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 3214098 4303542 4513220
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps) certCentralResonanceBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 3214098 4091558 4303542
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps) certCentralResonanceBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 3214098 3869738 4091558
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps) certCentralResonanceBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 3214098 3638874 3869738
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps) certCentralResonanceBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 3214098 3415898 3638874
    (certCentralResonanceBandEntrySteps) certCentralResonanceBandInitialSteps
    certCentralResonanceBand_entry_valid certCentralResonanceBand_initial_valid) certCentralResonanceBand_lower_valid) certCentralResonanceBand_lowermid_valid) certCentralResonanceBand_central_valid) certCentralResonanceBand_uppermid_valid) certCentralResonanceBand_upper_valid) certCentralResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity16D

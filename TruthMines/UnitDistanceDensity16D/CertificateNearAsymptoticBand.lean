import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-asymptotic oscillatory decay region `[11928034 / 16384, 15720970 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certNearAsymptoticBandStart : Nat := 11928034

def certNearAsymptoticBandEnd : Nat := 15720970

private def certNearAsymptoticBandEntrySteps : List Nat := [
  1264, 1306, 1420, 1604, 1861, 2191, 2590, 3043, 3512, 3933, 4215, 4071, 3697, 3239, 2775, 2353,
  1996, 1712, 1502, 1365, 1300, 1300, 1312, 1400, 1560, 1793, 2102, 2482, 2923, 3395, 3841, 4173,
  4164, 3828, 3382, 2912, 2474, 2099, 1796, 1568, 1414, 1336, 1336, 1336, 1415, 1568, 1796, 2100,
  2477, 2917, 3391, 3842, 4182, 4189, 3856, 3410, 2937, 2497, 2119, 1816, 1589, 1438, 1365, 1365,
  1372, 1458, 1623, 1863, 2181, 2572, 3024, 3501, 3939, 4247, 4152, 3785, 3324, 2852, 2423, 2061,
  1775
]

private def certNearAsymptoticBandInitialSteps : List Nat := [
  1568, 1438, 1389, 1390, 1423, 1538, 1731, 2003, 2353, 2773, 3243, 3716, 4112, 4297, 4024, 3601,
  3125, 2666, 2265, 1937, 1689, 1521, 1433, 1430, 1430, 1512, 1675, 1919, 2242, 2640, 3099, 3580,
  4014, 4305, 4151, 3763, 3292, 2820, 2397, 2046, 1775, 1584, 1478, 1455, 1456, 1522, 1671, 1903,
  2216, 2608, 3062, 3546, 3991, 4303, 4199, 3822, 3354, 2878, 2448, 2090, 1813, 1619, 1510, 1488,
  1488, 1557, 1711, 1949, 2271, 2670, 3132, 3617, 4055, 4345, 4178, 3782, 3306, 2832, 2410, 2064,
  1800, 1621
]

private def certNearAsymptoticBandLowerSteps : List Nat := [
  1530, 1529, 1530, 1621, 1801, 2065, 2414, 2838, 3315, 3796, 4197, 4362, 4071, 3632, 3148, 2687,
  2291, 1974, 1744, 1602, 1551, 1551, 1594, 1729, 1952, 2262, 2655, 3114, 3604, 4055, 4368, 4243,
  3853, 3375, 2895, 2467, 2115, 1851, 1675, 1590, 1590, 1603, 1711, 1910, 2198, 2572, 3019, 3509,
  3979, 4335, 4326, 3968, 3498, 3011, 2568, 2200, 1918, 1727, 1629, 1629, 1630, 1730, 1923, 2207,
  2579, 3026, 3517, 3991, 4351, 4347, 3988, 3516, 3028, 2584, 2216, 1937, 1750, 1658, 1658, 1669,
  1780, 1986
]

private def certNearAsymptoticBandLowerMidSteps : List Nat := [
  2285, 2671, 3130, 3625, 4088, 4416, 4311, 3919, 3435, 2949, 2519, 2169, 1911, 1748, 1684, 1684,
  1725, 1867, 2106, 2436, 2853, 3334, 3829, 4256, 4477, 4193, 3749, 3254, 2784, 2384, 2072, 1855,
  1738, 1725, 1725, 1818, 2013, 2304, 2687, 3145, 3645, 4115, 4451, 4355, 3960, 3472, 2983, 2551,
  2204, 1951, 1798, 1751, 1751, 1812, 1979, 2245, 2606, 3050, 3547, 4034, 4413, 4438, 4078, 3599,
  3102, 2654, 2288, 2017, 1847, 1783, 1785, 1833, 1990, 2249, 2605, 3046, 3543, 4035, 4423, 4467,
  4110, 3631
]

private def certNearAsymptoticBandCentralSteps : List Nat := [
  3132, 2681, 2314, 2043, 1876, 1817, 1817, 1875, 2042, 2312, 2680, 3132, 3635, 4121, 4485, 4445,
  4059, 3568, 3072, 2633, 2282, 2031, 1886, 1855, 1856, 1943, 2139, 2440, 2839, 3314, 3823, 4284,
  4582, 4352, 3913, 3408, 2925, 2515, 2200, 1991, 1892, 1893, 1915, 2054, 2302, 2654, 3096, 3598,
  4097, 4490, 4524, 4155, 3665, 3162, 2713, 2353, 2096, 1952, 1925, 1926, 2023, 2233, 2552, 2968,
  3458, 3969, 4410, 4612, 4301, 3832, 3322, 2852, 2465, 2181, 2008, 1955, 1955, 2028, 2218, 2520,
  2924
]

private def certNearAsymptoticBandUpperMidSteps : List Nat := [
  3407, 3922, 4381, 4655, 4370, 3911, 3399, 2920, 2523, 2229, 2047, 1989, 1989, 2058, 2248, 2551,
  2958, 3445, 3961, 4418, 4669, 4372, 3905, 3391, 2915, 2523, 2238, 2068, 2025, 2025, 2111, 2321,
  2644, 3069, 3569, 4084, 4515, 4649, 4304, 3816, 3302, 2840, 2472, 2214, 2077, 2071, 2071, 2198,
  2446, 2807, 3264, 3780, 4281, 4650, 4566, 4149, 3637, 3134, 2706, 2380, 2172, 2091, 2092, 2148,
  2334, 2639, 3053, 3548, 4070, 4521, 4714, 4383, 3898, 3379, 2910, 2536, 2276, 2142, 2142, 2145,
  2285, 2551
]

private def certNearAsymptoticBandUpperSteps : List Nat := [
  2931, 3406, 3930, 4418, 4745, 4526, 4070, 3549, 3059, 2654, 2363, 2196, 2165, 2166, 2278, 2519,
  2880, 3343, 3865, 4369, 4734, 4606, 4169, 3647, 3146, 2728, 2420, 2240, 2198, 2199, 2302, 2537,
  2896, 3358, 3882, 4389, 4755, 4627, 4188, 3664, 3161, 2745, 2441, 2267, 2235, 2236, 2351, 2601,
  2974, 3448, 3978, 4476, 4811, 4592, 4129, 3600, 3108, 2708, 2427, 2282, 2282, 2285, 2435, 2719,
  3124, 3622, 4156, 4622, 4827, 4487, 3987, 3459, 2991, 2628, 2393, 2299, 2299, 2359, 2563, 2899,
  3348, 3873
]

private def certNearAsymptoticBandFinalSteps : List Nat := [
  4395, 4792, 4729, 4299, 3772, 3260, 2836, 2530, 2362, 2344, 2345, 2482, 2761, 3164, 3663, 4201,
  4671, 4868, 4519, 4012, 3482, 3016, 2661, 2439, 2367, 2367, 2453, 2687, 3054, 3530, 4067, 4572,
  4909, 4661, 4181, 3644, 3154, 2767, 2511, 2404, 2404, 2457, 2664, 3010, 3471, 4006, 4526, 4899,
  4740, 4277, 3739, 3237, 2834, 2563, 2441, 2441, 2482, 2681, 3021, 3480, 4016, 4539, 4918, 4767,
  4303, 3763, 3260, 2858, 2589, 2472, 2474, 2523, 2734, 3085, 3556, 4096, 4614, 4968, 4742, 4259,
  3717, 3223
]
def certNearAsymptoticBandSteps : List Nat :=
  certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps ++ certNearAsymptoticBandFinalSteps

private theorem certNearAsymptoticBand_entry_valid :
    checkBandChain16D cert16DGlobal 11928034 12330626 certNearAsymptoticBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_initial_valid :
    checkBandChain16D cert16DGlobal 12330626 12746884 certNearAsymptoticBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lower_valid :
    checkBandChain16D cert16DGlobal 12746884 13176118 certNearAsymptoticBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 13176118 13650256 certNearAsymptoticBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_central_valid :
    checkBandChain16D cert16DGlobal 13650256 14113386 certNearAsymptoticBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 14113386 14620722 certNearAsymptoticBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_upper_valid :
    checkBandChain16D cert16DGlobal 14620722 15153410 certNearAsymptoticBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_final_valid :
    checkBandChain16D cert16DGlobal 15153410 15720970 certNearAsymptoticBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certNearAsymptoticBand_valid :
    checkBandChain16D cert16DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 11928034 15153410 15720970
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps) certNearAsymptoticBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 11928034 14620722 15153410
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps) certNearAsymptoticBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 11928034 14113386 14620722
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps) certNearAsymptoticBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 11928034 13650256 14113386
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps) certNearAsymptoticBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 11928034 13176118 13650256
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps) certNearAsymptoticBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 11928034 12746884 13176118
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps) certNearAsymptoticBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 11928034 12330626 12746884
    (certNearAsymptoticBandEntrySteps) certNearAsymptoticBandInitialSteps
    certNearAsymptoticBand_entry_valid certNearAsymptoticBand_initial_valid) certNearAsymptoticBand_lower_valid) certNearAsymptoticBand_lowermid_valid) certNearAsymptoticBand_central_valid) certNearAsymptoticBand_uppermid_valid) certNearAsymptoticBand_upper_valid) certNearAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity16D

import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateUpperResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper hypermetric resonance region `[13778900 / 16384, 17516974 / 16384]` (`349` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certUpperResonanceBandStart : Nat := 13778900

def certUpperResonanceBandEnd : Nat := 17516974

private def certUpperResonanceBandEntrySteps : List Nat := [
  1760, 1767, 2196, 3700, 6868, 13253, 11539, 5983, 3272, 2008, 1835, 1838, 2810, 5035, 9631, 14999,
  7917, 4207, 2417, 1729, 1729, 2172, 3673, 6824, 13187, 11616, 6015, 3278, 1996, 1766, 1769, 2657,
  4732, 9020, 15520, 8270, 4372, 2483, 1709, 1707, 2034, 3395, 6268
]

private def certUpperResonanceBandInitialSteps : List Nat := [
  12141, 12677, 6554, 3533, 2090, 1660, 1661, 2316, 4035, 7595, 14548, 10171, 5288, 2912, 1821, 1786,
  1786, 2828, 5117, 9836, 14838, 7786, 4127, 2347, 1624, 1623, 1953, 3266, 6028, 11690, 13125, 6782,
  3632, 2110, 1571, 1570, 2067, 3537, 6594, 12798, 12029, 6203, 3346, 1972
]

private def certUpperResonanceBandLowerSteps : List Nat := [
  1548, 1550, 2145, 3723, 6983, 13525, 11320, 5821, 3149, 1877, 1550, 1551, 2241, 3948, 7472, 14452,
  10388, 5362, 2920, 1771, 1564, 1566, 2363, 4215, 8031, 15343, 9385, 4871, 2677, 1664, 1623, 1626,
  2575, 4663, 8968, 15682, 8281, 4335, 2413, 1560, 1558, 1682, 2739
]

private def certUpperResonanceBandLowerMidSteps : List Nat := [
  5011, 9693, 15073, 7858, 4128, 2310, 1518, 1516, 1690, 2774, 5089, 9859, 14931, 7764, 4081, 2284,
  1503, 1502, 1678, 2758, 5060, 9804, 14985, 7794, 4093, 2289, 1500, 1499, 1663, 2728, 5003, 9689,
  15091, 7858, 4124, 2302, 1503, 1502, 1648, 2703, 4954, 9591, 15182, 7915
]

private def certUpperResonanceBandCentralSteps : List Nat := [
  4150, 2313, 1509, 1507, 1647, 2700, 4947, 9577, 15201, 7923, 4155, 2316, 1509, 1507, 1655, 2713,
  4997, 9715, 15180, 7856, 4112, 2294, 1512, 1510, 1705, 2822, 5204, 10146, 14806, 7621, 4000, 2245,
  1510, 1509, 1764, 2948, 5458, 10675, 14333, 7341, 3866, 2187, 1514, 1512
]

private def certUpperResonanceBandUpperMidSteps : List Nat := [
  1847, 3120, 5805, 11393, 13668, 6970, 3691, 2112, 1527, 1526, 1970, 3379, 6332, 12460, 12639, 6434,
  3434, 2006, 1563, 1565, 2178, 3813, 7228, 14165, 10902, 5578, 3027, 1847, 1709, 1712, 2665, 4829,
  9348, 15567, 8091, 4238, 2398, 1670, 1668, 2060, 3495, 6545, 12878
]

private def certUpperResonanceBandUpperSteps : List Nat := [
  12263, 6248, 3362, 2020, 1767, 1770, 2677, 4813, 9300, 15640, 8134, 4270, 2438, 1763, 1763, 2285,
  3932, 7433, 14533, 10576, 5434, 2994, 1933, 1930, 2115, 3487, 6515, 12867, 12420, 6307, 3412, 2112,
  2107, 2125, 3443, 6381, 12592, 12715, 6457, 3493, 2173, 2168, 2215, 3606
]

private def certUpperResonanceBandFinalSteps : List Nat := [
  6704, 13232, 12094, 6155, 3365, 2164, 2160, 2374, 3938, 7391, 14527, 10770, 5530, 3092, 2140, 2138,
  2647, 4538, 8657, 16395, 8589, 4521, 2669, 2248, 2252, 3354, 6073, 11923, 13470, 6849, 3729, 2405,
  2400, 2661, 4442, 8404, 16177, 9008, 4737, 2814, 2450, 2451, 3738, 6842
]
def certUpperResonanceBandSteps : List Nat :=
  certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps ++ certUpperResonanceBandFinalSteps

private theorem certUpperResonanceBand_entry_valid :
    checkBandChain12D cert12DGlobal 13778900 14220812 certUpperResonanceBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_initial_valid :
    checkBandChain12D cert12DGlobal 14220812 14706758 certUpperResonanceBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lower_valid :
    checkBandChain12D cert12DGlobal 14706758 15132118 certUpperResonanceBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 15132118 15619118 certUpperResonanceBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_central_valid :
    checkBandChain12D cert12DGlobal 15619118 16050460 certUpperResonanceBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 16050460 16512564 certUpperResonanceBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_upper_valid :
    checkBandChain12D cert12DGlobal 16512564 16988540 certUpperResonanceBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_final_valid :
    checkBandChain12D cert12DGlobal 16988540 17516974 certUpperResonanceBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certUpperResonanceBand_valid :
    checkBandChain12D cert12DGlobal certUpperResonanceBandStart certUpperResonanceBandEnd certUpperResonanceBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 13778900 16988540 17516974
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps) certUpperResonanceBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 13778900 16512564 16988540
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps) certUpperResonanceBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 13778900 16050460 16512564
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps) certUpperResonanceBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 13778900 15619118 16050460
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps) certUpperResonanceBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 13778900 15132118 15619118
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps) certUpperResonanceBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 13778900 14706758 15132118
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps) certUpperResonanceBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 13778900 14220812 14706758
    (certUpperResonanceBandEntrySteps) certUpperResonanceBandInitialSteps
    certUpperResonanceBand_entry_valid certUpperResonanceBand_initial_valid) certUpperResonanceBand_lower_valid) certUpperResonanceBand_lowermid_valid) certUpperResonanceBand_central_valid) certUpperResonanceBand_uppermid_valid) certUpperResonanceBand_upper_valid) certUpperResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity12D

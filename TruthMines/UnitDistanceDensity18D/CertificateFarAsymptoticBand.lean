import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
far-asymptotic envelope region `[100703988 / 65536, 138674176 / 65536]` (`775` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certFarAsymptoticBandStart : Nat := 100703988

def certFarAsymptoticBandEnd : Nat := 138674176

private def certFarAsymptoticBandEntrySteps : List Nat := [
  10303, 10299, 11328, 15372, 22655, 33336, 39668, 28491, 19151, 13326, 10561, 10552, 11080, 14735, 21591, 31966,
  40752, 29740, 20002, 13822, 10773, 10761, 11034, 14525, 21223, 31493, 41192, 30232, 20332, 14023, 10893, 10880,
  11112, 14615, 21362, 31710, 41214, 30149, 20259, 13994, 10934, 10921, 11278, 14923, 21870, 32431, 40914, 29649,
  19897, 13803, 10928, 10918, 11520, 15409, 22676, 33535, 40310, 28827, 19326, 13501, 10910, 10903, 11849, 16075,
  23771, 34976, 39359, 27714, 18580, 13118, 10910, 10907, 12296, 16964, 25211, 36759, 37951, 26287, 17654, 12664,
  10973, 10976, 12932, 18188, 27147, 38931, 35871, 24442, 16505, 12146, 11189, 11201, 13922, 20014, 29924, 41529
]

private def certFarAsymptoticBandInitialSteps : List Nat := [
  32675, 21955, 15035, 11588, 11572, 11829, 15662, 23056, 34235, 40681, 28795, 19248, 13551, 11290, 11288, 12834,
  17839, 26630, 38600, 36914, 25166, 16946, 12449, 11509, 11523, 14421, 20840, 31213, 42786, 31521, 21065, 14566,
  11620, 11610, 12547, 17094, 25425, 37329, 38543, 26497, 17768, 12889, 11617, 11627, 14300, 20559, 30838, 42680,
  32205, 21511, 14841, 11812, 11801, 12750, 17399, 25918, 38002, 38230, 26130, 17543, 12850, 11893, 11909, 14982,
  21753, 32614, 42709, 30696, 20454, 14304, 11846, 11843, 13482, 18839, 28240, 40624, 35719, 24015, 16293, 12421,
  12399, 12609, 16795, 24891, 36893, 39771, 27377, 18311, 13293, 12121, 12135, 15147, 21974, 32999, 42910, 30658,
  20400
]

private def certFarAsymptoticBandLowerSteps : List Nat := [
  14337, 12094, 12094, 14100, 19940, 29986, 42446, 33931, 22626, 15540, 12352, 12340, 13429, 18475, 27668, 40267,
  36884, 24804, 16781, 12781, 12757, 13038, 17470, 25999, 38423, 38998, 26501, 17784, 13205, 12816, 12844, 16798,
  24848, 37073, 40533, 27782, 18550, 13568, 12742, 12764, 16379, 24091, 36114, 41503, 28658, 19086, 13837, 12750,
  12770, 16186, 23723, 35645, 42032, 29129, 19376, 13999, 12819, 12837, 16215, 23752, 35716, 42130, 29165, 19396,
  14040, 12940, 12960, 16466, 24185, 36338, 41785, 28757, 19145, 13963, 13128, 13154, 16965, 25060, 37536, 40920,
  27886, 18620, 13782, 13438, 13473, 17799, 26509, 39398, 39326, 26465, 17791, 13517, 13489, 13938, 18916, 28401,
  41606
]

private def certFarAsymptoticBandLowerMidSteps : List Nat := [
  37114, 24702, 16808, 13285, 13270, 14563, 20289, 30648, 43862, 34409, 22756, 15789, 13205, 13205, 15512, 22219,
  33653, 44506, 31346, 20737, 14830, 13429, 13449, 16976, 24979, 37605, 41642, 28299, 18880, 14085, 14047, 14161,
  19084, 28667, 42116, 37241, 24699, 16860, 13556, 13546, 15282, 21598, 32749, 45502, 32324, 21340, 15193, 13687,
  13707, 17291, 25542, 38501, 41437, 27928, 18669, 14157, 14126, 14742, 20236, 30606, 44302, 35194, 23181, 16126,
  13772, 13779, 16666, 24259, 36803, 43202, 29442, 19558, 14558, 14516, 14727, 20009, 30229, 44075, 35894, 23627,
  16390, 13949, 13955, 16866, 24577, 37309, 43087, 29223, 19437, 14603, 14566, 15070, 20683, 31352, 45253, 34677,
  22789
]

private def certFarAsymptoticBandCentralSteps : List Nat := [
  16031, 14212, 14231, 17864, 26416, 39872, 41100, 27404, 18422, 14411, 14391, 15874, 22398, 34124, 45899, 31961,
  21065, 15336, 14873, 14920, 19964, 30135, 44294, 36564, 24006, 16685, 14418, 14431, 17791, 26200, 39699, 41735,
  27813, 18678, 14652, 14632, 16272, 23089, 35240, 45563, 31337, 20690, 15310, 15260, 15535, 21290, 32370, 46556,
  34011, 22314, 15991, 15047, 15089, 19900, 29995, 44387, 37184, 24365, 16950, 14801, 14819, 18520, 27475, 41511,
  40585, 26812, 18190, 14876, 14872, 17504, 25472, 38901, 43356, 28929, 19331, 15121, 15099, 16876, 24109, 36923,
  45150, 30515, 20220, 15403, 15368, 16574, 23373, 35803, 46141, 31451, 20758, 15615, 15572, 16497, 23119, 35414,
  46563
]

private def certFarAsymptoticBandUpperMidSteps : List Nat := [
  31829, 20979, 15733, 15688, 16565, 23204, 35561, 46600, 31796, 20963, 15776, 15733, 16732, 23526, 36084, 46362,
  31477, 20784, 15773, 15734, 16979, 24028, 36886, 45899, 30948, 20493, 15748, 15716, 17298, 24687, 37917, 45222,
  30254, 20117, 15720, 15697, 17698, 25508, 39167, 44310, 29403, 19669, 15709, 15696, 18203, 26528, 40660, 43106,
  28376, 19148, 15737, 15737, 18860, 27825, 42458, 41497, 27124, 18539, 15849, 15866, 19767, 29562, 44669, 39265,
  25542, 17820, 16154, 16196, 21158, 32114, 47453, 35956, 23416, 16968, 16892, 17055, 23651, 36375, 47271, 31932,
  21073, 16309, 16280, 18311, 26517, 40840, 43823, 28728, 19401, 16200, 16208, 19883, 29696, 45088, 39607, 25682,
  17995
]

private def certFarAsymptoticBandUpperSteps : List Nat := [
  16688, 16744, 22336, 34195, 49315, 33832, 22147, 16742, 16697, 18253, 26220, 40485, 44589, 29232, 19701, 16459,
  16469, 20286, 30402, 46070, 38965, 25226, 17895, 17255, 17335, 23749, 36616, 48061, 32220, 21274, 16725, 16704,
  19327, 28405, 43666, 41947, 27182, 18790, 16984, 17033, 22448, 34371, 49882, 34068, 22297, 17051, 17013, 19050,
  27716, 42791, 43136, 27981, 19200, 17077, 17121, 22351, 34184, 50151, 34402, 22491, 17209, 17171, 19299, 28160,
  43476, 42748, 27658, 19103, 17377, 17435, 23176, 35645, 49575, 33390, 21950, 17227, 17205, 20031, 29635, 45517,
  40894, 26372, 18615, 18036, 18132, 25102, 38924, 47354, 31177, 20822, 17346, 17360, 21616, 32762, 49275, 36846,
  23866
]

private def certFarAsymptoticBandFinalSteps : List Nat := [
  17844, 17786, 19525, 28392, 44025, 43089, 27755, 19281, 18074, 18156, 24764, 38425, 48315, 31769, 21160, 17598,
  17613, 21975, 33394, 50091, 36283, 23551, 17924, 17880, 20222, 29788, 46032, 41421, 26606, 18916, 18803, 19073,
  27025, 42122, 45522, 29393, 20095, 18180, 18247, 24425, 37861, 49302, 32463, 21562, 17934, 17951, 22506, 34343,
  51244, 35392, 23081, 18083, 18060, 21304, 31925, 48841, 38797, 24980, 18546, 18480, 20325, 29765, 46201, 41998,
  26912, 19208, 19097, 19694, 28200, 44021, 44402, 28477, 19839, 19129, 19246, 26918, 42073, 46404, 29878, 20452,
  18824, 18910, 25759, 40183, 48216, 31249, 21085, 18656, 18717, 24849, 38613, 49646, 32418, 21648, 18606, 18649,
  9160
]
def certFarAsymptoticBandSteps : List Nat :=
  certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps ++ certFarAsymptoticBandFinalSteps

private theorem certFarAsymptoticBand_entry_valid :
    checkBandChain18D cert18DGlobal 100703988 104673636 certFarAsymptoticBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_initial_valid :
    checkBandChain18D cert18DGlobal 104673636 108910708 certFarAsymptoticBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lower_valid :
    checkBandChain18D cert18DGlobal 108910708 113303452 certFarAsymptoticBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 113303452 117968154 certFarAsymptoticBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_central_valid :
    checkBandChain18D cert18DGlobal 117968154 122815882 certFarAsymptoticBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 122815882 127883958 certFarAsymptoticBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_upper_valid :
    checkBandChain18D cert18DGlobal 127883958 133212934 certFarAsymptoticBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_final_valid :
    checkBandChain18D cert18DGlobal 133212934 138674176 certFarAsymptoticBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certFarAsymptoticBand_valid :
    checkBandChain18D cert18DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 100703988 133212934 138674176
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps) certFarAsymptoticBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 100703988 127883958 133212934
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps) certFarAsymptoticBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 100703988 122815882 127883958
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps) certFarAsymptoticBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 100703988 117968154 122815882
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps) certFarAsymptoticBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 100703988 113303452 117968154
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps) certFarAsymptoticBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 100703988 108910708 113303452
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps) certFarAsymptoticBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 100703988 104673636 108910708
    (certFarAsymptoticBandEntrySteps) certFarAsymptoticBandInitialSteps
    certFarAsymptoticBand_entry_valid certFarAsymptoticBand_initial_valid) certFarAsymptoticBand_lower_valid) certFarAsymptoticBand_lowermid_valid) certFarAsymptoticBand_central_valid) certFarAsymptoticBand_uppermid_valid) certFarAsymptoticBand_upper_valid) certFarAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity18D

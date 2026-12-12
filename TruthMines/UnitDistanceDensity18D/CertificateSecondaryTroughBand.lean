import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateSecondaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
secondary spectral trough `[1311048 / 65536, 1726700 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certSecondaryTroughBandStart : Nat := 1311048

def certSecondaryTroughBandEnd : Nat := 1726700

private def certSecondaryTroughBandEntrySteps : List Nat := [
  263, 261, 259, 257, 255, 252, 250, 248, 246, 244, 242, 240, 238, 235, 233, 231,
  229, 227, 225, 223, 221, 219, 217, 215, 213, 211, 209, 207, 205, 204, 202, 200,
  198, 196, 194, 192, 191, 189, 187, 185, 183, 182, 180, 178, 177, 175, 173, 172,
  170, 168, 167, 165, 163, 162, 160, 159, 157, 155, 154, 152, 151, 149, 148, 147,
  145, 144, 142, 141, 139, 138, 137, 135, 134, 133, 131, 130, 129, 127, 126, 125,
  124, 122, 121, 120, 119, 117, 116, 115, 114, 113, 112, 111, 109, 108, 107, 106
]

private def certSecondaryTroughBandInitialSteps : List Nat := [
  105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90,
  89, 88, 88, 87, 86, 85, 84, 83, 82, 82, 81, 80, 79, 78, 78, 77,
  76, 75, 75, 74, 73, 72, 72, 71, 70, 70, 69, 68, 68, 67, 66, 66,
  65, 64, 64, 63, 62, 62, 61, 61, 60, 60, 59, 58, 58, 57, 57, 56,
  56, 55, 55, 54, 54, 53, 53, 52, 52, 51, 51, 50, 50, 49, 49, 49,
  48, 48, 47, 47, 47, 46, 46, 45, 45, 45, 44, 44, 43, 43, 43, 42,
  42
]

private def certSecondaryTroughBandLowerSteps : List Nat := [
  42, 41, 41, 41, 40, 40, 40, 40, 39, 39, 39, 38, 38, 38, 38, 37,
  37, 37, 37, 36, 36, 36, 36, 35, 35, 35, 35, 34, 34, 34, 34, 34,
  33, 33, 33, 33, 33, 33, 32, 32, 32, 32, 32, 32, 31, 31, 31, 31,
  31, 31, 31, 31, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29,
  29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29,
  29
]

private def certSecondaryTroughBandLowerMidSteps : List Nat := [
  29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32,
  32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35,
  36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 40,
  40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 44, 44, 44, 45, 45, 45,
  46, 46, 47, 47, 48, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53,
  53
]

private def certSecondaryTroughBandCentralSteps : List Nat := [
  54, 54, 55, 55, 56, 56, 57, 57, 58, 59, 59, 60, 60, 61, 62, 62,
  63, 63, 64, 65, 65, 66, 67, 67, 68, 69, 70, 70, 71, 72, 72, 73,
  74, 75, 76, 76, 77, 78, 79, 80, 81, 81, 82, 83, 84, 85, 86, 87,
  88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103,
  104, 106, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 119, 121, 122, 123,
  125, 126, 128, 129, 130, 132, 133, 135, 136, 138, 139, 141, 143, 144, 146, 147
]

private def certSecondaryTroughBandUpperMidSteps : List Nat := [
  149, 151, 153, 154, 156, 158, 160, 161, 163, 165, 167, 169, 171, 173, 175, 177,
  179, 181, 183, 185, 187, 189, 191, 193, 195, 198, 200, 202, 204, 207, 209, 211,
  214, 216, 219, 221, 223, 226, 229, 231, 234, 236, 239, 242, 244, 247, 250, 253,
  255, 258, 261, 264, 267, 270, 273, 276, 279, 282, 285, 288, 291, 295, 298, 301,
  304, 308, 311, 314, 318, 321, 325, 328, 332, 335, 339, 343, 346, 350, 354, 357,
  361, 365, 369, 372, 376, 380, 384, 388, 392, 396, 400, 404, 408, 412, 417, 421,
  425
]

private def certSecondaryTroughBandUpperSteps : List Nat := [
  429, 433, 438, 442, 446, 450, 455, 459, 464, 468, 472, 477, 481, 486, 490, 495,
  499, 504, 508, 513, 517, 522, 526, 531, 535, 540, 544, 549, 553, 558, 562, 567,
  571, 576, 580, 585, 589, 594, 598, 603, 607, 611, 616, 620, 624, 628, 633, 637,
  641, 645, 649, 653, 657, 661, 665, 669, 673, 677, 681, 684, 688, 692, 695, 699,
  702, 706, 709, 712, 715, 719, 722, 725, 728, 731, 734, 736, 739, 742, 744, 747,
  749, 752, 754, 756, 759, 761, 763, 765, 767, 769, 771, 772, 774, 776, 777, 779,
  780
]

private def certSecondaryTroughBandFinalSteps : List Nat := [
  782, 783, 785, 786, 787, 788, 790, 791, 792, 793, 794, 795, 796, 797, 797, 798,
  799, 800, 801, 801, 802, 803, 803, 804, 805, 805, 806, 807, 808, 808, 809, 810,
  810, 811, 812, 813, 814, 815, 815, 816, 817, 818, 819, 820, 821, 823, 824, 825,
  826, 828, 829, 831, 832, 834, 836, 837, 839, 841, 843, 845, 847, 849, 851, 854,
  856, 859, 861, 864, 866, 869, 872, 875, 878, 881, 884, 888, 891, 894, 898, 902,
  905, 909, 913, 917, 921, 925, 929, 933, 937, 942, 946, 951, 955, 960, 964, 969,
  974
]
def certSecondaryTroughBandSteps : List Nat :=
  certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps ++ certSecondaryTroughBandFinalSteps

private theorem certSecondaryTroughBand_entry_valid :
    checkBandChain18D cert18DGlobal 1311048 1344748 certSecondaryTroughBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_initial_valid :
    checkBandChain18D cert18DGlobal 1344748 1357916 certSecondaryTroughBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lower_valid :
    checkBandChain18D cert18DGlobal 1357916 1364214 certSecondaryTroughBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 1364214 1371486 certSecondaryTroughBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_central_valid :
    checkBandChain18D cert18DGlobal 1371486 1389110 certSecondaryTroughBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 1389110 1440786 certSecondaryTroughBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_upper_valid :
    checkBandChain18D cert18DGlobal 1440786 1562684 certSecondaryTroughBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_final_valid :
    checkBandChain18D cert18DGlobal 1562684 1726700 certSecondaryTroughBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certSecondaryTroughBand_valid :
    checkBandChain18D cert18DGlobal certSecondaryTroughBandStart certSecondaryTroughBandEnd certSecondaryTroughBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 1311048 1562684 1726700
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps) certSecondaryTroughBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 1311048 1440786 1562684
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps) certSecondaryTroughBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 1311048 1389110 1440786
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps) certSecondaryTroughBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 1311048 1371486 1389110
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps) certSecondaryTroughBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 1311048 1364214 1371486
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps) certSecondaryTroughBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 1311048 1357916 1364214
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps) certSecondaryTroughBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 1311048 1344748 1357916
    (certSecondaryTroughBandEntrySteps) certSecondaryTroughBandInitialSteps
    certSecondaryTroughBand_entry_valid certSecondaryTroughBand_initial_valid) certSecondaryTroughBand_lower_valid) certSecondaryTroughBand_lowermid_valid) certSecondaryTroughBand_central_valid) certSecondaryTroughBand_uppermid_valid) certSecondaryTroughBand_upper_valid) certSecondaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity18D

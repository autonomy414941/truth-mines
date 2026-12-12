import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-origin primary Bessel dip `[65536 / 65536, 994118 / 65536]` (`2392` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certOriginBandStart : Nat := 65536

def certOriginBandEnd : Nat := 994118

private def certOriginBandEntrySteps : List Nat := [
  27490, 25858, 23952, 21947, 19972, 18104, 16387, 14834, 13447, 12214, 11124, 10159, 9306, 8551, 7881, 7285,
  6753, 6277, 5850, 5465, 5118, 4804, 4519, 4259, 4022, 3805, 3606, 3422, 3253, 3097, 2952, 2818,
  2694, 2577, 2469, 2368, 2273, 2184, 2101, 2022, 1948, 1879, 1813, 1751, 1692, 1636, 1584, 1533,
  1486, 1440, 1397, 1356, 1317, 1280, 1244, 1210, 1177, 1146, 1116, 1087, 1059, 1033, 1007, 983,
  959, 936, 915, 894, 873, 854, 835, 817, 799, 782, 766, 750, 734, 719, 705, 691,
  677, 664, 651, 639, 627, 615, 604, 593, 582, 572, 562, 552, 543, 533, 524, 515,
  507, 498, 490, 482, 474, 467, 459, 452, 445, 438, 432, 425, 419, 412, 406, 400,
  394, 389, 383, 378, 372, 367, 362, 357, 352, 347, 342, 338, 333, 329, 324, 320,
  316, 312, 308, 304, 300, 296, 292, 289, 285, 282, 278, 275, 271, 268, 265, 262,
  259, 256, 253, 250, 247, 244, 241, 238, 236, 233, 230, 228, 225, 223, 220, 218,
  215, 213, 211, 208, 206, 204, 202, 200, 198, 196, 194, 191, 190, 188, 186, 184,
  182, 180, 178, 176, 175, 173, 171, 169, 168, 166, 165, 163, 161, 160, 158, 157,
  155, 154, 152, 151, 149, 148, 147
]

private def certOriginBandEntryMidSteps : List Nat := [
  145, 144, 143, 141, 140, 139, 137, 136, 135, 134, 132, 131, 130, 129, 128, 127,
  126, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110,
  109, 108, 108, 107, 106, 105, 104, 103, 102, 101, 101, 100, 99, 98, 97, 97,
  96, 95, 94, 93, 93, 92, 91, 91, 90, 89, 88, 88, 87, 86, 86, 85,
  84, 84, 83, 82, 82, 81, 80, 80, 79, 79, 78, 77, 77, 76, 76, 75,
  75, 74, 73, 73, 72, 72, 71, 71, 70, 70, 69, 69, 68, 68, 67, 67,
  66, 66, 65, 65, 64, 64, 63, 63, 62, 62, 62, 61, 61, 60, 60, 59,
  59, 59, 58, 58, 57, 57, 57, 56, 56, 55, 55, 55, 54, 54, 53, 53,
  53, 52, 52, 52, 51, 51, 51, 50, 50, 50, 49, 49, 49, 48, 48, 48,
  47, 47, 47, 46, 46, 46, 45, 45, 45, 44, 44, 44, 44, 43, 43, 43,
  42, 42, 42, 42, 41, 41, 41, 40, 40, 40, 40, 39, 39, 39, 39, 38,
  38, 38, 38, 37, 37, 37, 37, 36, 36, 36, 36, 36, 35, 35, 35, 35,
  34, 34, 34, 34, 34, 33, 33
]

private def certOriginBandInitialSteps : List Nat := [
  33, 33, 32, 32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 30, 30, 30,
  30, 30, 29, 29, 29, 29, 29, 28, 28, 28, 28, 28, 28, 27, 27, 27,
  27, 27, 27, 26, 26, 26, 26, 26, 26, 25, 25, 25, 25, 25, 25, 25,
  24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23, 23, 23, 22, 22,
  22, 22, 22, 22, 22, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 20,
  20, 20, 20, 20, 20, 20, 19, 19, 19, 19, 19, 19, 19, 19, 19, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 17, 17, 17,
  17, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 10, 10, 10, 10, 10, 10, 10
]

private def certOriginBandInitialMidSteps : List Nat := [
  10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 3, 3
]

private def certOriginBandLowerSteps : List Nat := [
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1
]

private def certOriginBandLowerMidSteps : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1
]

private def certOriginBandCentralSteps : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1
]

private def certOriginBandCentralMidSteps : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3
]

private def certOriginBandUpperMidSteps : List Nat := [
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7
]

private def certOriginBandUpperSteps : List Nat := [
  7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
  9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19,
  19, 19, 19, 19, 19, 20, 20
]

private def certOriginBandOuterSteps : List Nat := [
  20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23,
  23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24,
  25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28,
  28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30,
  30, 30, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32,
  32, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 35,
  35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37,
  37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39,
  39, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 42, 42, 42,
  42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44,
  45, 45, 45, 45, 45, 45, 46
]

private def certOriginBandFinalSteps : List Nat := [
  46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48,
  49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51,
  51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 54, 54, 54, 54,
  54, 54, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 57,
  57, 57, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 60, 60, 60,
  60, 60, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 63, 63, 63,
  63, 63, 64, 64, 64, 64, 64, 65, 65, 65, 65, 65, 65, 66, 66, 66,
  66, 66, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 69, 69, 69,
  69, 69, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 72, 72, 72,
  72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 75, 75, 75,
  75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 78, 78,
  78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80,
  81, 81, 81, 81, 81, 81, 82, 82
]
def certOriginBandSteps : List Nat :=
  certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandCentralMidSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps ++ certOriginBandOuterSteps ++ certOriginBandFinalSteps

private theorem certOriginBand_entry_valid :
    checkBandChain20D cert20DGlobal 65536 907768 certOriginBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 907768 936622 certOriginBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_initial_valid :
    checkBandChain20D cert20DGlobal 936622 944262 certOriginBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 944262 946710 certOriginBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_lower_valid :
    checkBandChain20D cert20DGlobal 946710 947618 certOriginBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 947618 948018 certOriginBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_central_valid :
    checkBandChain20D cert20DGlobal 948018 948416 certOriginBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 948416 949160 certOriginBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 949160 951044 certOriginBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_upper_valid :
    checkBandChain20D cert20DGlobal 951044 956086 certOriginBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_outer_valid :
    checkBandChain20D cert20DGlobal 956086 968576 certOriginBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certOriginBand_final_valid :
    checkBandChain20D cert20DGlobal 968576 994118 certOriginBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certOriginBand_valid :
    checkBandChain20D cert20DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 65536 968576 994118
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandCentralMidSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps ++ certOriginBandOuterSteps) certOriginBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 65536 956086 968576
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandCentralMidSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps) certOriginBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 65536 951044 956086
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandCentralMidSteps ++ certOriginBandUpperMidSteps) certOriginBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 65536 949160 951044
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandCentralMidSteps) certOriginBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 65536 948416 949160
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps) certOriginBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 65536 948018 948416
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps) certOriginBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 65536 947618 948018
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps ++ certOriginBandLowerSteps) certOriginBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 65536 946710 947618
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps ++ certOriginBandInitialMidSteps) certOriginBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 65536 944262 946710
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps ++ certOriginBandInitialSteps) certOriginBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 65536 936622 944262
    (certOriginBandEntrySteps ++ certOriginBandEntryMidSteps) certOriginBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 65536 907768 936622
    (certOriginBandEntrySteps) certOriginBandEntryMidSteps
    certOriginBand_entry_valid certOriginBand_entrymid_valid) certOriginBand_initial_valid) certOriginBand_initialmid_valid) certOriginBand_lower_valid) certOriginBand_lowermid_valid) certOriginBand_central_valid) certOriginBand_centralmid_valid) certOriginBand_uppermid_valid) certOriginBand_upper_valid) certOriginBand_outer_valid) certOriginBand_final_valid)

end TruthMines.UnitDistanceDensity20D

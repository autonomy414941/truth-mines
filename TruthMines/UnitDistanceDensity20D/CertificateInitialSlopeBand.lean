import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateInitialSlopeBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
initial descending Bessel slope `[994118 / 65536, 1445552 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certInitialSlopeBandStart : Nat := 994118

def certInitialSlopeBandEnd : Nat := 1445552

private def certInitialSlopeBandEntrySteps : List Nat := [
  82, 82, 82, 82, 83, 83, 83, 83, 83, 83, 84, 84, 84, 84, 84, 84,
  85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87,
  87, 87, 87, 87, 88, 88, 88, 88, 88, 88, 88, 89, 89, 89, 89, 89,
  89, 89, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91,
  91, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 93, 93, 93,
  93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95,
  95, 95, 95, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 97, 97, 97,
  97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 98, 98, 98, 98, 98, 98,
  98, 98, 98, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
  99, 99, 99, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
  100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101,
  101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102,
  102, 102, 102, 102, 102, 102, 102
]

private def certInitialSlopeBandEntryMidSteps : List Nat := [
  102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
  102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
  102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
  102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
  102, 102, 102, 102, 102, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101,
  101, 101, 101, 101, 603, 602, 601, 600, 599, 597, 596, 595, 593, 591, 589, 587,
  585, 583, 581, 579, 576, 574, 571, 568, 566, 563, 560, 557, 554, 551, 548, 545,
  542, 538, 535, 532, 528, 525, 521, 518, 514, 511, 507, 504, 500, 497, 493, 489,
  486, 482, 478, 475, 471, 467, 464, 460, 456, 452, 449, 445, 441, 438, 434, 430,
  427, 423, 420, 416, 412, 409, 405, 402, 398, 395, 391, 388, 384, 381, 377, 374,
  370, 367, 364, 360, 357, 354, 351, 347, 344, 341, 338, 335, 331, 328, 325, 322,
  319, 316, 313, 310, 307, 305, 302, 299, 296, 293, 290, 288, 285, 282, 280, 277,
  274, 272, 269, 267, 264, 262, 259
]

private def certInitialSlopeBandInitialSteps : List Nat := [
  257, 254, 252, 249, 247, 245, 242, 240, 238, 236, 233, 231, 229, 227, 225, 222,
  220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 199, 197, 195, 193, 191,
  189, 188, 186, 184, 182, 181, 179, 177, 176, 174, 173, 171, 169, 168, 166, 165,
  163, 162, 160, 159, 157, 156, 154, 153, 151, 150, 149, 147, 146, 145, 143, 142,
  141, 139, 138, 137, 136, 134, 133, 132, 131, 130, 128, 127, 126, 125, 124, 123,
  122, 121, 120, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106,
  105, 105, 104, 103, 102, 101, 100, 99, 98, 97, 97, 96, 95, 94, 93, 92,
  92, 91, 90, 89, 88, 88, 87, 86, 85, 85, 84, 83, 82, 82, 81, 80,
  80, 79, 78, 78, 77, 76, 76, 75, 74, 74, 73, 72, 72, 71, 71, 70,
  69, 69, 68, 68, 67, 67, 66, 65, 65, 64, 64, 63, 63, 62, 62, 61,
  61, 60, 60, 59, 59, 58, 58, 57, 57, 56, 56, 55, 55, 54, 54, 54,
  53, 53, 52, 52, 51, 51, 51, 50, 50, 49, 49, 49, 48, 48, 47, 47,
  47, 46, 46, 45, 45, 45, 44, 44
]

private def certInitialSlopeBandInitialMidSteps : List Nat := [
  44, 43, 43, 43, 42, 42, 42, 41, 41, 41, 40, 40, 40, 39, 39, 39,
  38, 38, 38, 37, 37, 37, 37, 36, 36, 36, 35, 35, 35, 35, 34, 34,
  34, 34, 33, 33, 33, 33, 32, 32, 32, 32, 31, 31, 31, 31, 30, 30,
  30, 30, 29, 29, 29, 29, 29, 28, 28, 28, 28, 28, 27, 27, 27, 27,
  27, 26, 26, 26, 26, 26, 25, 25, 25, 25, 25, 24, 24, 24, 24, 24,
  24, 23, 23, 23, 23, 23, 23, 22, 22, 22, 22, 22, 22, 21, 21, 21,
  21, 21, 21, 21, 20, 20, 20, 20, 20, 20, 20, 20, 19, 19, 19, 19,
  19, 19, 19, 19, 18, 18, 18, 18, 18, 18, 18, 18, 17, 17, 17, 17,
  17, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12
]

private def certInitialSlopeBandLowerSteps : List Nat := [
  12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15
]

private def certInitialSlopeBandLowerMidSteps : List Nat := [
  15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17,
  17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19,
  19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21,
  21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23,
  23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25,
  26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28,
  29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 32,
  32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35, 35,
  36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39,
  40, 40, 40, 41, 41, 41, 41, 42, 42, 42, 43, 43, 43, 43, 44, 44,
  44, 45, 45, 45, 46, 46, 46, 47, 47, 47, 48, 48, 48, 49, 49, 49,
  50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 54, 54, 54, 55,
  55, 56, 56, 56, 57, 57, 57
]

private def certInitialSlopeBandCentralSteps : List Nat := [
  58, 58, 59, 59, 59, 60, 60, 61, 61, 61, 62, 62, 63, 63, 64, 64,
  64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71,
  71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79,
  79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87,
  87, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93, 94, 94, 95, 95, 96,
  96, 97, 98, 98, 99, 99, 100, 100, 101, 102, 102, 103, 103, 104, 105, 105,
  106, 106, 107, 108, 108, 109, 109, 110, 111, 111, 112, 113, 113, 114, 114, 115,
  116, 116, 117, 118, 118, 119, 120, 120, 121, 122, 122, 123, 123, 124, 125, 125,
  126, 127, 127, 128, 129, 129, 130, 131, 131, 132, 133, 133, 134, 135, 135, 136,
  137, 137, 138, 139, 139, 140, 141, 141, 142, 143, 143, 144, 145, 145, 146, 147,
  147, 148, 149, 149, 150, 151, 151, 152, 153, 153, 154, 155, 155, 156, 157, 157,
  158, 159, 159, 160, 161, 161, 162, 163, 163, 164, 165, 165, 166, 167, 167, 168,
  168, 169, 170, 170, 171, 172, 172
]

private def certInitialSlopeBandCentralMidSteps : List Nat := [
  173, 174, 174, 175, 175, 176, 177, 177, 178, 178, 179, 180, 180, 181, 181, 182,
  183, 183, 184, 184, 185, 185, 186, 186, 187, 188, 188, 189, 189, 190, 190, 191,
  191, 192, 192, 193, 193, 194, 194, 195, 195, 196, 196, 197, 197, 198, 198, 198,
  199, 199, 200, 200, 201, 201, 201, 202, 202, 203, 203, 203, 204, 204, 205, 205,
  205, 206, 206, 206, 207, 207, 207, 208, 208, 208, 208, 209, 209, 209, 210, 210,
  210, 210, 211, 211, 211, 211, 212, 212, 212, 212, 212, 213, 213, 213, 213, 213,
  213, 213, 214, 214, 214, 214, 214, 214, 214, 214, 215, 215, 215, 215, 215, 215,
  215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215,
  215, 215, 214, 214, 214, 214, 214, 214, 214, 214, 214, 213, 213, 213, 213, 213,
  213, 213, 212, 212, 212, 212, 212, 211, 211, 211, 211, 211, 210, 210, 210, 210,
  209, 209, 209, 209, 208, 208, 208, 207, 207, 207, 207, 206, 206, 206, 205, 205,
  205, 204, 204, 204, 203, 203, 202, 202, 202, 201, 201, 201, 200, 200, 199, 199,
  199, 198, 198, 197, 197, 197, 196, 196
]

private def certInitialSlopeBandUpperMidSteps : List Nat := [
  195, 195, 194, 194, 194, 193, 193, 192, 192, 191, 191, 190, 190, 189, 189, 189,
  188, 188, 187, 187, 186, 186, 185, 185, 184, 184, 183, 183, 182, 182, 181, 181,
  180, 180, 179, 179, 178, 177, 177, 176, 176, 175, 175, 174, 174, 173, 173, 172,
  172, 171, 171, 170, 170, 169, 168, 168, 167, 167, 166, 166, 165, 165, 164, 164,
  163, 162, 162, 161, 161, 160, 160, 159, 159, 158, 157, 157, 156, 156, 155, 155,
  154, 154, 153, 153, 152, 151, 151, 150, 150, 149, 149, 148, 148, 147, 146, 146,
  145, 145, 144, 144, 143, 143, 142, 142, 141, 140, 140, 139, 139, 138, 138, 137,
  137, 136, 136, 135, 135, 134, 133, 133, 132, 132, 131, 131, 130, 130, 129, 129,
  128, 128, 127, 127, 126, 126, 125, 125, 124, 124, 123, 122, 122, 121, 121, 120,
  120, 119, 119, 118, 118, 117, 117, 116, 116, 115, 115, 114, 114, 114, 113, 113,
  112, 112, 111, 111, 110, 110, 109, 109, 108, 108, 107, 107, 106, 106, 105, 105,
  105, 104, 104, 103, 103, 102, 102, 101, 101, 100, 100, 100, 99, 99, 98, 98,
  97, 97, 97, 96, 96, 95, 95
]

private def certInitialSlopeBandUpperSteps : List Nat := [
  94, 94, 94, 93, 93, 92, 92, 91, 91, 91, 90, 90, 89, 89, 89, 88,
  88, 87, 87, 87, 86, 86, 85, 85, 85, 84, 84, 83, 83, 83, 82, 82,
  82, 81, 81, 80, 80, 80, 79, 79, 79, 78, 78, 78, 77, 77, 76, 76,
  76, 75, 75, 75, 74, 74, 74, 73, 73, 73, 72, 72, 72, 71, 71, 71,
  70, 70, 70, 69, 69, 69, 68, 68, 68, 67, 67, 67, 66, 66, 66, 66,
  65, 65, 65, 64, 64, 64, 63, 63, 63, 63, 62, 62, 62, 61, 61, 61,
  60, 60, 60, 60, 59, 59, 59, 59, 58, 58, 58, 57, 57, 57, 57, 56,
  56, 56, 56, 55, 55, 55, 55, 54, 54, 54, 54, 53, 53, 53, 53, 52,
  52, 52, 52, 51, 51, 51, 51, 50, 50, 50, 50, 49, 49, 49, 49, 48,
  48, 48, 48, 48, 47, 47, 47, 47, 46, 46, 46, 46, 46, 45, 45, 45,
  45, 45, 44, 44, 44, 44, 43, 43, 43, 43, 43, 42, 42, 42, 42, 42,
  41, 41, 41, 41, 41, 41, 40, 40, 40, 40, 40, 39, 39, 39, 39, 39,
  39, 38, 38, 38, 38, 38, 37, 37
]

private def certInitialSlopeBandOuterSteps : List Nat := [
  37, 37, 37, 37, 36, 36, 36, 36, 36, 36, 35, 35, 35, 35, 35, 35,
  34, 34, 34, 34, 34, 34, 34, 33, 33, 33, 33, 33, 33, 33, 32, 32,
  32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 30,
  30, 30, 30, 29, 29, 29, 29, 29, 29, 29, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 27, 27, 27, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 25, 25, 25, 25, 25, 25, 25, 25, 25, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23, 23,
  23, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 20, 20, 20, 20, 20,
  20, 20, 20, 20, 20, 20, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19,
  19, 19, 19, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17,
  17, 17, 17, 17, 16, 16, 16
]

private def certInitialSlopeBandFinalSteps : List Nat := [
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 12, 13, 13, 13, 12, 12, 12, 12, 12, 12, 13, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 13, 12, 13, 12, 13, 13, 12, 13,
  13, 13, 13, 13, 13, 13, 13, 13
]
def certInitialSlopeBandSteps : List Nat :=
  certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandCentralMidSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps ++ certInitialSlopeBandOuterSteps ++ certInitialSlopeBandFinalSteps

private theorem certInitialSlopeBand_entry_valid :
    checkBandChain20D cert20DGlobal 994118 1031640 certInitialSlopeBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 1031640 1149468 certInitialSlopeBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_initial_valid :
    checkBandChain20D cert20DGlobal 1149468 1196604 certInitialSlopeBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 1196604 1205742 certInitialSlopeBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lower_valid :
    checkBandChain20D cert20DGlobal 1205742 1210332 certInitialSlopeBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 1210332 1222912 certInitialSlopeBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_central_valid :
    checkBandChain20D cert20DGlobal 1222912 1266828 certInitialSlopeBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 1266828 1348198 certInitialSlopeBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 1348198 1405646 certInitialSlopeBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_upper_valid :
    checkBandChain20D cert20DGlobal 1405646 1430304 certInitialSlopeBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_outer_valid :
    checkBandChain20D cert20DGlobal 1430304 1440188 certInitialSlopeBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_final_valid :
    checkBandChain20D cert20DGlobal 1440188 1445552 certInitialSlopeBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certInitialSlopeBand_valid :
    checkBandChain20D cert20DGlobal certInitialSlopeBandStart certInitialSlopeBandEnd certInitialSlopeBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 994118 1440188 1445552
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandCentralMidSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps ++ certInitialSlopeBandOuterSteps) certInitialSlopeBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 994118 1430304 1440188
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandCentralMidSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps) certInitialSlopeBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 994118 1405646 1430304
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandCentralMidSteps ++ certInitialSlopeBandUpperMidSteps) certInitialSlopeBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 994118 1348198 1405646
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandCentralMidSteps) certInitialSlopeBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 994118 1266828 1348198
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps) certInitialSlopeBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 994118 1222912 1266828
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps) certInitialSlopeBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 994118 1210332 1222912
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps ++ certInitialSlopeBandLowerSteps) certInitialSlopeBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 994118 1205742 1210332
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandInitialMidSteps) certInitialSlopeBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 994118 1196604 1205742
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps ++ certInitialSlopeBandInitialSteps) certInitialSlopeBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 994118 1149468 1196604
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandEntryMidSteps) certInitialSlopeBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 994118 1031640 1149468
    (certInitialSlopeBandEntrySteps) certInitialSlopeBandEntryMidSteps
    certInitialSlopeBand_entry_valid certInitialSlopeBand_entrymid_valid) certInitialSlopeBand_initial_valid) certInitialSlopeBand_initialmid_valid) certInitialSlopeBand_lower_valid) certInitialSlopeBand_lowermid_valid) certInitialSlopeBand_central_valid) certInitialSlopeBand_centralmid_valid) certInitialSlopeBand_uppermid_valid) certInitialSlopeBand_upper_valid) certInitialSlopeBand_outer_valid) certInitialSlopeBand_final_valid)

end TruthMines.UnitDistanceDensity20D

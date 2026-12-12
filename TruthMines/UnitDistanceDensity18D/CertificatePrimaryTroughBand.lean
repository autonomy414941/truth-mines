import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
primary spectral trough `[1026912 / 65536, 1311048 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certPrimaryTroughBandStart : Nat := 1026912

def certPrimaryTroughBandEnd : Nat := 1311048

private def certPrimaryTroughBandEntrySteps : List Nat := [
  134, 134, 134, 133, 133, 133, 132, 132, 132, 131, 131, 131, 130, 130, 130, 129,
  129, 129, 128, 128, 128, 127, 127, 127, 126, 126, 126, 125, 125, 125, 124, 124,
  124, 124, 123, 123, 123, 122, 122, 122, 121, 121, 121, 120, 120, 120, 119, 119,
  119, 119, 118, 118, 118, 117, 117, 117, 116, 116, 116, 115, 115, 115, 115, 114,
  114, 114, 113, 113, 113, 112, 112, 112, 111, 111, 111, 111, 110, 110, 110, 109,
  109, 109, 109, 108, 108, 108, 107, 107, 107, 106, 106, 653, 643, 633, 623, 613
]

private def certPrimaryTroughBandInitialSteps : List Nat := [
  603, 594, 584, 575, 565, 556, 547, 538, 529, 521, 512, 504, 495, 487, 479, 471,
  463, 455, 448, 440, 433, 426, 419, 412, 405, 398, 391, 385, 378, 372, 366, 360,
  354, 348, 342, 336, 331, 325, 320, 315, 309, 304, 299, 294, 289, 285, 280, 275,
  271, 266, 262, 258, 253, 249, 245, 241, 237, 233, 230, 226, 222, 219, 215, 212,
  208, 205, 201, 198, 195, 192, 189, 186, 183, 180, 177, 174, 171, 169, 166, 163,
  161, 158, 156, 153, 151, 149, 146, 144, 142, 140, 137, 135, 133, 131, 129, 127,
  125
]

private def certPrimaryTroughBandLowerSteps : List Nat := [
  123, 121, 119, 118, 116, 114, 112, 111, 109, 107, 106, 104, 102, 101, 99, 98,
  96, 95, 94, 92, 91, 90, 88, 87, 86, 84, 83, 82, 81, 79, 78, 77,
  76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61,
  61, 60, 59, 58, 57, 56, 56, 55, 54, 53, 53, 52, 51, 51, 50, 49,
  49, 48, 47, 47, 46, 46, 45, 45, 44, 43, 43, 42, 42, 41, 41, 40,
  40, 39, 39, 38, 38, 38, 37, 37, 36, 36, 36, 35, 35, 34, 34, 34,
  33
]

private def certPrimaryTroughBandLowerMidSteps : List Nat := [
  33, 33, 32, 32, 32, 31, 31, 31, 30, 30, 30, 30, 29, 29, 29, 29,
  28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 26,
  26, 25, 25, 25, 25, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25,
  25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27,
  27
]

private def certPrimaryTroughBandCentralSteps : List Nat := [
  27, 28, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 31, 31,
  31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36,
  37, 37, 37, 38, 38, 39, 39, 40, 40, 40, 41, 41, 42, 42, 43, 43,
  44, 44, 45, 45, 46, 47, 47, 48, 48, 49, 49, 50, 51, 51, 52, 53,
  53, 54, 55, 55, 56, 57, 57, 58, 59, 60, 60, 61, 62, 63, 64, 64,
  65, 66, 67, 68, 69, 70, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79
]

private def certPrimaryTroughBandUpperMidSteps : List Nat := [
  80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97,
  98, 100, 101, 102, 104, 105, 106, 108, 109, 110, 112, 113, 115, 116, 118, 119,
  121, 122, 124, 125, 127, 128, 130, 132, 133, 135, 137, 138, 140, 142, 144, 145,
  147, 149, 151, 153, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176,
  178, 180, 182, 184, 186, 189, 191, 193, 195, 197, 200, 202, 204, 206, 209, 211,
  213, 216, 218, 220, 223, 225, 227, 230, 232, 235, 237, 240, 242, 245, 247, 250,
  252
]

private def certPrimaryTroughBandUpperSteps : List Nat := [
  255, 257, 260, 262, 265, 267, 270, 272, 275, 277, 280, 283, 285, 288, 290, 293,
  295, 298, 301, 303, 306, 308, 311, 313, 316, 319, 321, 324, 326, 329, 331, 334,
  336, 338, 341, 343, 346, 348, 350, 353, 355, 357, 360, 362, 364, 366, 369, 371,
  373, 375, 377, 379, 381, 383, 385, 387, 389, 391, 392, 394, 396, 398, 399, 401,
  402, 404, 405, 407, 408, 410, 411, 412, 413, 415, 416, 417, 418, 419, 420, 421,
  421, 422, 423, 424, 424, 425, 425, 426, 426, 427, 427, 427, 427, 427, 427, 427,
  427
]

private def certPrimaryTroughBandFinalSteps : List Nat := [
  427, 427, 427, 427, 426, 426, 426, 425, 425, 424, 423, 423, 422, 421, 421, 420,
  419, 418, 417, 416, 415, 414, 413, 412, 410, 409, 408, 406, 405, 404, 402, 401,
  399, 398, 396, 394, 393, 391, 389, 388, 386, 384, 382, 381, 379, 377, 375, 373,
  371, 369, 367, 365, 363, 361, 359, 357, 355, 353, 350, 348, 346, 344, 342, 340,
  337, 335, 333, 331, 329, 326, 324, 322, 320, 317, 315, 313, 310, 308, 306, 304,
  301, 299, 297, 295, 292, 290, 288, 286, 283, 281, 279, 277, 274, 272, 270, 268,
  266
]
def certPrimaryTroughBandSteps : List Nat :=
  certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps ++ certPrimaryTroughBandFinalSteps

private theorem certPrimaryTroughBand_entry_valid :
    checkBandChain18D cert18DGlobal 1026912 1055066 certPrimaryTroughBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_initial_valid :
    checkBandChain18D cert18DGlobal 1055066 1113726 certPrimaryTroughBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lower_valid :
    checkBandChain18D cert18DGlobal 1113726 1126610 certPrimaryTroughBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 1126610 1131664 certPrimaryTroughBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_central_valid :
    checkBandChain18D cert18DGlobal 1131664 1140654 certPrimaryTroughBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 1140654 1170478 certPrimaryTroughBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_upper_valid :
    checkBandChain18D cert18DGlobal 1170478 1240684 certPrimaryTroughBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_final_valid :
    checkBandChain18D cert18DGlobal 1240684 1311048 certPrimaryTroughBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certPrimaryTroughBand_valid :
    checkBandChain18D cert18DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 1026912 1240684 1311048
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps) certPrimaryTroughBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 1026912 1170478 1240684
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps) certPrimaryTroughBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 1026912 1140654 1170478
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps) certPrimaryTroughBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 1026912 1131664 1140654
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps) certPrimaryTroughBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 1026912 1126610 1131664
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps) certPrimaryTroughBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 1026912 1113726 1126610
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps) certPrimaryTroughBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 1026912 1055066 1113726
    (certPrimaryTroughBandEntrySteps) certPrimaryTroughBandInitialSteps
    certPrimaryTroughBand_entry_valid certPrimaryTroughBand_initial_valid) certPrimaryTroughBand_lower_valid) certPrimaryTroughBand_lowermid_valid) certPrimaryTroughBand_central_valid) certPrimaryTroughBand_uppermid_valid) certPrimaryTroughBand_upper_valid) certPrimaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity18D

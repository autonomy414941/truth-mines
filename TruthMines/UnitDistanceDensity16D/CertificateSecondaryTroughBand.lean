import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateSecondaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
secondary spectral trough `[262132 / 16384, 581946 / 16384]` (`655` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certSecondaryTroughBandStart : Nat := 262132

def certSecondaryTroughBandEnd : Nat := 581946

private def certSecondaryTroughBandEntrySteps : List Nat := [
  1, 1, 1, 1, 1, 1, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 10, 10,
  10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14,
  14, 15, 15, 16, 16, 16, 17, 17, 18, 18, 19, 20, 20, 21, 21, 22,
  22, 23, 24, 24, 25, 26, 27, 27, 28, 29, 30, 31, 32, 33, 34, 35,
  36
]

private def certSecondaryTroughBandInitialSteps : List Nat := [
  37, 38, 39, 40, 41, 43, 44, 45, 47, 48, 49, 51, 52, 54, 55, 57,
  59, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 83, 85, 87, 90,
  92, 95, 97, 100, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135,
  139, 142, 145, 149, 152, 156, 159, 163, 166, 170, 173, 177, 180, 184, 187, 191,
  195, 198, 201, 205, 208, 212, 215, 218, 221, 224, 227, 230, 233, 236, 238, 241,
  243, 245
]

private def certSecondaryTroughBandLowerSteps : List Nat := [
  247, 249, 251, 253, 254, 255, 257, 257, 258, 259, 259, 259, 259, 259, 258, 258,
  257, 256, 255, 254, 252, 251, 249, 247, 245, 243, 240, 238, 236, 233, 230, 227,
  225, 222, 219, 215, 212, 209, 206, 203, 199, 196, 193, 189, 186, 182, 179, 176,
  172, 169, 165, 162, 159, 155, 152, 149, 146, 142, 139, 136, 133, 130, 127, 124,
  121, 118, 115, 113, 110, 107, 105, 102, 99, 97, 95, 92, 90, 88, 85, 83,
  81, 79
]

private def certSecondaryTroughBandLowerMidSteps : List Nat := [
  77, 75, 73, 71, 69, 68, 66, 64, 62, 61, 59, 58, 56, 55, 53, 52,
  50, 49, 48, 46, 45, 44, 43, 42, 41, 39, 39, 37, 36, 36, 35, 34,
  33, 32, 31, 30, 30, 29, 28, 28, 27, 26, 26, 25, 24, 24, 23, 23,
  22, 21, 21, 21, 20, 20, 19, 19, 19, 18, 18, 18, 17, 17, 17, 17,
  16, 16, 16, 15, 16, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14,
  14, 14
]

private def certSecondaryTroughBandCentralSteps : List Nat := [
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
  14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18,
  19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 26, 26, 27,
  28, 28, 29, 30, 31, 32, 33, 33, 35, 36, 36, 37, 39, 40, 41, 42,
  43, 45, 46, 47, 49, 50, 52, 53, 55, 57, 58, 60, 62, 64, 66, 68,
  70, 72
]

private def certSecondaryTroughBandUpperMidSteps : List Nat := [
  75, 77, 79, 82, 84, 87, 90, 93, 96, 99, 102, 105, 109, 112, 116, 120,
  123, 127, 132, 136, 140, 145, 150, 155, 160, 165, 170, 176, 182, 188, 194, 200,
  207, 213, 220, 228, 235, 243, 251, 259, 267, 276, 285, 294, 303, 313, 323, 333,
  343, 353, 364, 375, 386, 397, 409, 421, 432, 444, 456, 468, 480, 492, 504, 516,
  528, 539, 551, 562, 572, 583, 593, 602, 611, 620, 627, 635, 641, 647, 652, 656,
  660, 663
]

private def certSecondaryTroughBandUpperSteps : List Nat := [
  664, 665, 664, 664, 662, 660, 657, 654, 650, 646, 642, 637, 632, 626, 621, 615,
  609, 604, 598, 592, 586, 581, 575, 570, 565, 560, 556, 552, 548, 544, 540, 537,
  535, 532, 530, 528, 526, 525, 524, 524, 523, 523, 523, 524, 524, 525, 526, 527,
  528, 530, 531, 533, 534, 536, 537, 539, 541, 542, 544, 545, 547, 548, 549, 549,
  550, 551, 551, 551, 551, 551, 550, 550, 549, 548, 547, 546, 545, 544, 542, 541,
  540, 539
]

private def certSecondaryTroughBandFinalSteps : List Nat := [
  538, 537, 536, 535, 535, 534, 534, 535, 535, 537, 538, 539, 541, 543, 546, 550,
  554, 558, 563, 569, 575, 582, 590, 599, 608, 617, 628, 639, 651, 664, 677, 690,
  705, 719, 735, 750, 766, 782, 798, 813, 829, 844, 859, 872, 885, 897, 907, 916,
  923, 928, 929, 927, 924, 918, 910, 900, 888, 874, 858, 841, 822, 802, 781, 759,
  737, 714, 691, 668, 645, 622, 600, 578, 557, 536, 517, 498, 480, 463, 447, 432,
  418, 406
]
def certSecondaryTroughBandSteps : List Nat :=
  certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps ++ certSecondaryTroughBandFinalSteps

private theorem certSecondaryTroughBand_entry_valid :
    checkBandChain16D cert16DGlobal 262132 264500 certSecondaryTroughBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_initial_valid :
    checkBandChain16D cert16DGlobal 264500 285186 certSecondaryTroughBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lower_valid :
    checkBandChain16D cert16DGlobal 285186 315898 certSecondaryTroughBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 315898 321280 certSecondaryTroughBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_central_valid :
    checkBandChain16D cert16DGlobal 321280 326102 certSecondaryTroughBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 326102 378304 certSecondaryTroughBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_upper_valid :
    checkBandChain16D cert16DGlobal 378304 471052 certSecondaryTroughBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_final_valid :
    checkBandChain16D cert16DGlobal 471052 581946 certSecondaryTroughBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certSecondaryTroughBand_valid :
    checkBandChain16D cert16DGlobal certSecondaryTroughBandStart certSecondaryTroughBandEnd certSecondaryTroughBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 262132 471052 581946
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps) certSecondaryTroughBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 262132 378304 471052
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps) certSecondaryTroughBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 262132 326102 378304
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps) certSecondaryTroughBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 262132 321280 326102
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps) certSecondaryTroughBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 262132 315898 321280
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps) certSecondaryTroughBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 262132 285186 315898
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps) certSecondaryTroughBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 262132 264500 285186
    (certSecondaryTroughBandEntrySteps) certSecondaryTroughBandInitialSteps
    certSecondaryTroughBand_entry_valid certSecondaryTroughBand_initial_valid) certSecondaryTroughBand_lower_valid) certSecondaryTroughBand_lowermid_valid) certSecondaryTroughBand_central_valid) certSecondaryTroughBand_uppermid_valid) certSecondaryTroughBand_upper_valid) certSecondaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity16D

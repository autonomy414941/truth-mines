import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-origin primary Bessel dip `[16384 / 16384, 219722 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certOriginBandStart : Nat := 16384

def certOriginBandEnd : Nat := 219722

private def certOriginBandEntrySteps : List Nat := [
  13149, 10312, 7961, 6185, 4887, 3923, 3201, 2650, 2223, 1887, 1619, 1402, 1224, 1076, 952, 847,
  758, 681, 614, 557, 506, 461, 421, 386, 354, 326, 300, 277, 257, 238, 220, 205,
  190, 177, 165, 154, 144, 135, 126, 118, 110, 103, 97
]

private def certOriginBandInitialSteps : List Nat := [
  91, 85, 80, 75, 71, 67, 63, 59, 55, 52, 49, 46, 44, 41, 39, 37,
  35, 33, 31, 29, 27, 26, 24, 23, 22, 21, 20, 18, 17, 17, 16, 15,
  14, 13, 13, 12, 11, 11, 10, 10, 9, 9, 8, 8
]

private def certOriginBandLowerSteps : List Nat := [
  7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5
]

private def certOriginBandLowerMidSteps : List Nat := [
  5, 5, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 10, 10,
  11, 11, 12, 12, 13, 14, 15, 15, 16, 17, 18, 19, 20, 21, 22, 23,
  24, 26, 27, 29, 30, 32, 33, 35, 37, 39, 41, 43
]

private def certOriginBandCentralSteps : List Nat := [
  45, 48, 50, 53, 55, 58, 61, 64, 67, 70, 74, 77, 81, 85, 89, 93,
  97, 101, 106, 111, 115, 120, 125, 131, 136, 141, 147, 153, 159, 164, 170, 176,
  182, 188, 195, 201, 207, 213, 219, 225, 231, 237, 243
]

private def certOriginBandUpperMidSteps : List Nat := [
  248, 254, 259, 264, 269, 273, 278, 282, 286, 289, 293, 296, 298, 301, 303, 304,
  306, 307, 307, 308, 308, 307, 306, 305, 304, 302, 300, 298, 296, 293, 291, 288,
  285, 281, 278, 274, 271, 267, 263, 259, 256, 252, 247, 243
]

private def certOriginBandUpperSteps : List Nat := [
  239, 235, 231, 227, 223, 219, 215, 210, 206, 202, 198, 194, 190, 187, 183, 179,
  175, 172, 168, 164, 161, 157, 154, 151, 147, 144, 141, 138, 135, 132, 129, 126,
  123, 120, 117, 115, 112, 110, 107, 105, 102, 100, 98
]

private def certOriginBandFinalSteps : List Nat := [
  96, 93, 91, 89, 87, 85, 83, 81, 79, 78, 76, 74, 72, 71, 69, 67,
  66, 64, 63, 61, 60, 59, 57, 56, 55, 53, 52, 51, 50, 49, 48, 46,
  45, 44, 43, 42, 41, 40, 40, 39, 38, 37, 36, 35
]
def certOriginBandSteps : List Nat :=
  certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps ++ certOriginBandFinalSteps

private theorem certOriginBand_entry_valid :
    checkBandChain12D cert12DGlobal 16384 159540 certOriginBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certOriginBand_initial_valid :
    checkBandChain12D cert12DGlobal 159540 162452 certOriginBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certOriginBand_lower_valid :
    checkBandChain12D cert12DGlobal 162452 162850 certOriginBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certOriginBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 162850 164394 certOriginBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certOriginBand_central_valid :
    checkBandChain12D cert12DGlobal 164394 175520 certOriginBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certOriginBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 175520 200518 certOriginBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certOriginBand_upper_valid :
    checkBandChain12D cert12DGlobal 200518 214400 certOriginBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certOriginBand_final_valid :
    checkBandChain12D cert12DGlobal 214400 219722 certOriginBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certOriginBand_valid :
    checkBandChain12D cert12DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 16384 214400 219722
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps) certOriginBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 16384 200518 214400
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps) certOriginBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 16384 175520 200518
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps) certOriginBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 16384 164394 175520
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps) certOriginBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 16384 162850 164394
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps) certOriginBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 16384 162452 162850
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps) certOriginBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 16384 159540 162452
    (certOriginBandEntrySteps) certOriginBandInitialSteps
    certOriginBand_entry_valid certOriginBand_initial_valid) certOriginBand_lower_valid) certOriginBand_lowermid_valid) certOriginBand_central_valid) certOriginBand_uppermid_valid) certOriginBand_upper_valid) certOriginBand_final_valid)

end TruthMines.UnitDistanceDensity12D

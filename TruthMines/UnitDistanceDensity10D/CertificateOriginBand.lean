import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-origin primary Bessel dip `[16384 / 16384, 243776 / 16384]` (`342` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certOriginBandStart : Nat := 16384

def certOriginBandEnd : Nat := 243776

private def certOriginBandEntrySteps : List Nat := [
  14604, 10544, 7623, 5656, 4294, 3333, 2640, 2128, 1741, 1444, 1211, 1025, 875, 752, 651, 566,
  495, 434, 382, 338, 300, 266, 237, 212, 189, 169, 152, 136, 123, 110, 100, 90,
  81, 73, 66, 60, 54, 49, 45, 41, 37, 34
]

private def certOriginBandInitialSteps : List Nat := [
  31, 28, 26, 23, 21, 20, 18, 17, 16, 15, 14, 13, 12, 12, 12, 11,
  11, 11, 11, 11, 11, 11, 12, 12, 13, 13, 14, 15, 16, 17, 18, 20,
  22, 23, 26, 28, 30, 33, 36, 39, 43, 47, 51
]

private def certOriginBandLowerSteps : List Nat := [
  56, 61, 67, 73, 80, 87, 95, 104, 113, 123, 134, 145, 157, 171, 185, 200,
  215, 232, 249, 267, 286, 305, 325, 345, 365, 386, 406, 426, 446, 465, 483, 499,
  515, 529, 541, 551, 560, 566, 570, 573, 571, 567, 562
]

private def certOriginBandLowerMidSteps : List Nat := [
  555, 546, 536, 525, 514, 501, 487, 473, 459, 444, 430, 415, 400, 385, 371, 356,
  342, 328, 315, 302, 289, 277, 265, 253, 242, 231, 221, 211, 201, 192, 183, 175,
  167, 159, 152, 145, 138, 132, 125, 120, 114, 109, 104
]

private def certOriginBandCentralSteps : List Nat := [
  99, 94, 90, 85, 81, 78, 74, 70, 67, 64, 61, 58, 55, 53, 50, 48,
  46, 44, 42, 40, 38, 36, 35, 33, 32, 30, 29, 27, 26, 25, 24, 23,
  22, 21, 20, 20, 19, 18, 17, 17, 16, 16
]

private def certOriginBandUpperMidSteps : List Nat := [
  15, 15, 14, 14, 13, 13, 13, 12, 12, 12, 12, 12, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13,
  14, 14, 15, 15, 16, 16, 17, 17, 18, 19, 20
]

private def certOriginBandUpperSteps : List Nat := [
  20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 38, 40,
  42, 44, 46, 48, 50, 53, 55, 58, 61, 64, 67, 70, 74, 77, 81, 85,
  89, 94, 99, 103, 108, 114, 119, 125, 131, 138, 145
]

private def certOriginBandFinalSteps : List Nat := [
  152, 159, 167, 175, 184, 192, 202, 211, 221, 232, 243, 254, 266, 278, 291, 304,
  318, 332, 347, 362, 377, 393, 409, 426, 443, 460, 477, 495, 513, 530, 548, 566,
  583, 600, 617, 634, 649, 665, 679, 693, 705, 717, 728
]

def certOriginBandSteps : List Nat :=
  certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps ++ certOriginBandFinalSteps

private theorem certOriginBand_entry_valid :
    checkBandChain10D cert10DGlobal 16384 143104 certOriginBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certOriginBand_initial_valid :
    checkBandChain10D cert10DGlobal 143104 144870 certOriginBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certOriginBand_lower_valid :
    checkBandChain10D cert10DGlobal 144870 172182 certOriginBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certOriginBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 172182 197960 certOriginBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certOriginBand_central_valid :
    checkBandChain10D cert10DGlobal 197960 201646 certOriginBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certOriginBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 201646 202784 certOriginBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certOriginBand_upper_valid :
    checkBandChain10D cert10DGlobal 202784 208182 certOriginBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certOriginBand_final_valid :
    checkBandChain10D cert10DGlobal 208182 243776 certOriginBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certOriginBand_valid :
    checkBandChain10D cert10DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 16384 208182 243776
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps) certOriginBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 16384 202784 208182
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps) certOriginBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 16384 201646 202784
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps) certOriginBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 16384 197960 201646
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps) certOriginBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 16384 172182 197960
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps) certOriginBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 16384 144870 172182
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps) certOriginBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 16384 143104 144870
    (certOriginBandEntrySteps) certOriginBandInitialSteps
    certOriginBand_entry_valid certOriginBand_initial_valid) certOriginBand_lower_valid) certOriginBand_lowermid_valid) certOriginBand_central_valid) certOriginBand_uppermid_valid) certOriginBand_upper_valid) certOriginBand_final_valid)

end TruthMines.UnitDistanceDensity10D

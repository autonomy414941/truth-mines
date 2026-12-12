import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateUpperTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper intermediate-to-asymptotic WKB transition `[28891898 / 16384, 39780432 / 16384]` (`343` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certUpperTransitionBandStart : Nat := 28891898

def certUpperTransitionBandEnd : Nat := 39780432

private def certUpperTransitionBandEntrySteps : List Nat := [
  9634, 28100, 9924, 9531, 16328, 19084, 9287, 9402, 23449, 12750, 11231, 13880, 21957, 9371, 9330, 20360,
  15209, 10083, 10793, 26483, 9665, 9439, 18003, 17391, 9530, 9832, 28282, 9930, 9593, 17161, 18250, 9497,
  9721, 26478, 10844, 10146, 15515, 20047, 9480, 9573, 23472, 12796
]

private def certUpperTransitionBandInitialSteps : List Nat := [
  11306, 14284, 21523, 9537, 9549, 21933, 13968, 12035, 14312, 21710, 9642, 9692, 23627, 12875, 11378, 14808,
  21118, 9681, 9776, 24727, 12137, 10973, 15302, 20546, 9731, 9874, 25937, 11399, 10554, 16049, 19709, 9806,
  10027, 27798, 10446, 10018, 17948, 17726, 10090, 10564, 27561, 10061, 9858
]

private def certUpperTransitionBandLowerSteps : List Nat := [
  20109, 15722, 10991, 12102, 24865, 9946, 9871, 22028, 14145, 12114, 14856, 21146, 9993, 10159, 27840, 10648,
  10212, 18921, 17005, 10757, 11617, 25975, 10119, 10049, 23277, 13400, 11759, 15747, 20330, 10163, 10467, 28407,
  10297, 10118, 21837, 14513, 12346, 15463, 20684, 10210, 10499, 28425, 10350
]

private def certUpperTransitionBandLowerMidSteps : List Nat := [
  10176, 22108, 14321, 12268, 15656, 20482, 10295, 10625, 28187, 10387, 10231, 22556, 13998, 12122, 15912, 20211,
  10486, 10905, 27910, 10448, 10365, 24787, 12615, 11417, 17394, 18799, 10886, 11634, 26459, 10450, 10452, 26469,
  11648, 10909, 18948, 17274, 11665, 13034, 24200, 10479, 10627, 28994, 10622
]

private def certUpperTransitionBandCentralSteps : List Nat := [
  10498, 24593, 12797, 11558, 17657, 18578, 11182, 12093, 25754, 10563, 10629, 28014, 11008, 10653, 21988, 14695,
  12555, 16690, 19635, 11009, 11717, 26666, 10712, 10800, 29240, 10798, 10739, 27167, 11560, 10982, 21262, 15474,
  12955, 17070, 19441, 11428, 12406, 25607, 10802, 10980, 28791, 10867, 10847
]

private def certUpperTransitionBandUpperMidSteps : List Nat := [
  28092, 11229, 10890, 23680, 13673, 12113, 18263, 18240, 12169, 13775, 23548, 10958, 11330, 27914, 10928, 10977,
  29187, 10983, 10954, 28241, 11250, 10969, 24730, 13023, 11815, 19591, 17176, 13760, 17523, 19225, 12220, 13766,
  23855, 11211, 11694, 27526, 11113, 11286, 28732, 11138, 11232, 29015, 11160
]

private def certUpperTransitionBandUpperSteps : List Nat := [
  11238, 29057, 11178, 11256, 29038, 11194, 11276, 29006, 11210, 11298, 28970, 11226, 11319, 28933, 11242, 11341,
  28895, 11258, 11363, 28857, 11274, 11385, 28819, 11290, 11406, 28782, 11305, 11428, 28925, 11396, 11597, 28573,
  11414, 11647, 28443, 11432, 11679, 28375, 11450, 11706, 28326, 11467, 11731
]

private def certUpperTransitionBandFinalSteps : List Nat := [
  28282, 11485, 11756, 28239, 11502, 11781, 28197, 11519, 11806, 28155, 11537, 11832, 28111, 11554, 11857, 28069,
  11571, 11882, 28027, 11588, 11907, 27985, 11606, 11932, 27942, 11623, 11957, 27901, 11640, 11983, 27857, 11744,
  12131, 27815, 11790, 12261, 27503, 11822, 12330, 27357, 11847, 12376, 27270
]

def certUpperTransitionBandSteps : List Nat :=
  certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps ++ certUpperTransitionBandFinalSteps

private theorem certUpperTransitionBand_entry_valid :
    checkBandChain10D cert10DGlobal 28891898 30113560 certUpperTransitionBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_initial_valid :
    checkBandChain10D cert10DGlobal 30113560 31376750 certUpperTransitionBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lower_valid :
    checkBandChain10D cert10DGlobal 31376750 32695714 certUpperTransitionBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 32695714 34034536 certUpperTransitionBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_central_valid :
    checkBandChain10D cert10DGlobal 34034536 35395456 certUpperTransitionBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 35395456 36815764 certUpperTransitionBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_upper_valid :
    checkBandChain10D cert10DGlobal 36815764 38281774 certUpperTransitionBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_final_valid :
    checkBandChain10D cert10DGlobal 38281774 39780432 certUpperTransitionBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certUpperTransitionBand_valid :
    checkBandChain10D cert10DGlobal certUpperTransitionBandStart certUpperTransitionBandEnd certUpperTransitionBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 28891898 38281774 39780432
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps) certUpperTransitionBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 28891898 36815764 38281774
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps) certUpperTransitionBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 28891898 35395456 36815764
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps) certUpperTransitionBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 28891898 34034536 35395456
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps) certUpperTransitionBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 28891898 32695714 34034536
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps) certUpperTransitionBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 28891898 31376750 32695714
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps) certUpperTransitionBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 28891898 30113560 31376750
    (certUpperTransitionBandEntrySteps) certUpperTransitionBandInitialSteps
    certUpperTransitionBand_entry_valid certUpperTransitionBand_initial_valid) certUpperTransitionBand_lower_valid) certUpperTransitionBand_lowermid_valid) certUpperTransitionBand_central_valid) certUpperTransitionBand_uppermid_valid) certUpperTransitionBand_upper_valid) certUpperTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity10D

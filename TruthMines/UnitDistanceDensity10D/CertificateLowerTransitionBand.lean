import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateLowerTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower intermediate-to-asymptotic WKB transition `[20038478 / 16384, 28891898 / 16384]` (`342` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certLowerTransitionBandStart : Nat := 20038478

def certLowerTransitionBandEnd : Nat := 28891898

private def certLowerTransitionBandEntrySteps : List Nat := [
  6041, 13142, 20302, 7217, 6909, 7775, 24309, 10030, 5779, 5790, 10541, 23629, 7727, 7329, 7830, 24347,
  10027, 5897, 5921, 11068, 22977, 7687, 7308, 8035, 25447, 9258, 6179, 6275, 13338, 20237, 7356, 7057,
  8364, 26764, 8301, 7394, 7776, 23065, 11060, 6159, 6160, 11092
]

private def certLowerTransitionBandInitialSteps : List Nat := [
  23025, 7816, 7438, 8486, 26653, 8360, 7863, 8415, 26784, 8449, 7939, 8663, 26728, 8319, 7846, 8791,
  26558, 8320, 7853, 8883, 26442, 8329, 7866, 8974, 26329, 8338, 7879, 9064, 26217, 8347, 7892, 9154,
  26105, 8356, 7905, 9243, 25994, 8365, 7918, 9333, 25883, 8374, 7930
]

private def certLowerTransitionBandLowerSteps : List Nat := [
  9422, 25773, 8382, 7944, 9512, 25661, 8391, 7956, 9601, 25551, 8400, 7969, 9691, 25638, 8364, 7953,
  10035, 25229, 8337, 7940, 10151, 25081, 8343, 7951, 10249, 24958, 8352, 7964, 10344, 24841, 8361, 7978,
  10440, 24723, 8370, 7991, 10536, 24604, 8379, 8005, 10631, 24487, 8388
]

private def certLowerTransitionBandLowerMidSteps : List Nat := [
  8018, 10727, 24370, 8396, 8032, 10824, 24250, 8405, 8045, 10920, 24133, 8414, 8058, 11017, 24015, 8422,
  8071, 11114, 24066, 8410, 8080, 11539, 23577, 8380, 8066, 11691, 23387, 8383, 8075, 11808, 23245, 8390,
  8088, 11918, 23112, 8398, 8103, 12028, 22980, 8407, 8116, 12139, 22848
]

private def certLowerTransitionBandCentralSteps : List Nat := [
  8415, 8130, 12251, 22714, 8423, 8144, 12364, 22580, 8431, 8158, 12479, 22444, 8438, 8172, 12594, 22308,
  8446, 8186, 12711, 22170, 8454, 8199, 12828, 22033, 8512, 8264, 13279, 21701, 8445, 8230, 13602, 21315,
  8433, 8232, 13809, 21074, 8434, 8243, 13981, 20878, 8439, 8258
]

private def certLowerTransitionBandUpperMidSteps : List Nat := [
  14148, 20689, 8445, 8273, 14314, 20503, 8451, 8289, 14486, 20311, 8458, 8305, 14665, 20113, 8464, 8321,
  14851, 19909, 8471, 8338, 15051, 19691, 8476, 8356, 15263, 19462, 8482, 8374, 15492, 19216, 8488, 8393,
  15991, 18877, 8527, 8474, 16869, 17960, 8515, 8511, 17782, 17051, 8528
]

private def certLowerTransitionBandUpperSteps : List Nat := [
  8581, 18998, 15903, 8598, 8742, 21240, 13959, 9036, 9454, 27889, 9364, 8986, 14216, 20941, 8783, 8660,
  16368, 18526, 8679, 8670, 18143, 16741, 8700, 8807, 20643, 14491, 9064, 9441, 27857, 9546, 9140, 14396,
  20766, 8876, 8774, 17009, 17893, 8787, 8907, 20238, 15037, 9228, 9625
]

private def certLowerTransitionBandFinalSteps : List Nat := [
  28084, 9513, 9168, 15405, 19829, 8956, 8938, 19150, 16026, 9113, 9390, 26307, 10619, 9885, 14064, 21430,
  9088, 9005, 18303, 16839, 9101, 9311, 24606, 11721, 10583, 13552, 22095, 9183, 9080, 18226, 16932, 9178,
  9399, 25050, 11450, 10436, 13851, 21741, 9223, 9143, 18776, 16428, 9331
]

def certLowerTransitionBandSteps : List Nat :=
  certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps ++ certLowerTransitionBandFinalSteps

private theorem certLowerTransitionBand_entry_valid :
    checkBandChain10D cert10DGlobal 20038478 20996276 certLowerTransitionBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_initial_valid :
    checkBandChain10D cert10DGlobal 20996276 22103128 certLowerTransitionBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lower_valid :
    checkBandChain10D cert10DGlobal 22103128 23220880 certLowerTransitionBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 23220880 24337810 certLowerTransitionBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_central_valid :
    checkBandChain10D cert10DGlobal 24337810 25402212 certLowerTransitionBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 25402212 26521478 certLowerTransitionBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_upper_valid :
    checkBandChain10D cert10DGlobal 26521478 27676882 certLowerTransitionBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_final_valid :
    checkBandChain10D cert10DGlobal 27676882 28891898 certLowerTransitionBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certLowerTransitionBand_valid :
    checkBandChain10D cert10DGlobal certLowerTransitionBandStart certLowerTransitionBandEnd certLowerTransitionBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 20038478 27676882 28891898
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps) certLowerTransitionBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 20038478 26521478 27676882
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps) certLowerTransitionBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 20038478 25402212 26521478
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps) certLowerTransitionBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 20038478 24337810 25402212
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps) certLowerTransitionBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 20038478 23220880 24337810
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps) certLowerTransitionBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 20038478 22103128 23220880
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps) certLowerTransitionBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 20038478 20996276 22103128
    (certLowerTransitionBandEntrySteps) certLowerTransitionBandInitialSteps
    certLowerTransitionBand_entry_valid certLowerTransitionBand_initial_valid) certLowerTransitionBand_lower_valid) certLowerTransitionBand_lowermid_valid) certLowerTransitionBand_central_valid) certLowerTransitionBand_uppermid_valid) certLowerTransitionBand_upper_valid) certLowerTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity10D

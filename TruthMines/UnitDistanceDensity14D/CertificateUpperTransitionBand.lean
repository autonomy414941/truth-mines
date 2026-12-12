import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateUpperTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper Hankel asymptotic transition region `[19619204 / 16384, 27558840 / 16384]` (`411` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certUpperTransitionBandStart : Nat := 19619204

def certUpperTransitionBandEnd : Nat := 27558840

private def certUpperTransitionBandEntrySteps : List Nat := [
  3024, 3039, 5584, 13651, 16976, 6479, 3333, 3308, 3618, 7355, 20482, 10456, 4652, 2929, 2928, 4443,
  9806, 21227, 7566, 3724, 3504, 3537, 6990, 18962, 11841, 5101, 3067, 3062, 4416, 9640, 21446, 7671,
  3789, 3747, 3879, 7955, 23023, 8483, 4065, 3580, 3611, 7029, 19287, 11749, 5087, 3225, 3225, 5021,
  11528, 19541, 7111
]

private def certUpperTransitionBandInitialSteps : List Nat := [
  3682, 3651, 4246, 8952, 22512, 7854, 3925, 3883, 4214, 8794, 22714, 7916, 3965, 3921, 4297, 9005,
  22483, 7864, 3971, 3928, 4397, 9276, 22183, 7795, 3973, 3932, 4505, 9573, 21853, 7720, 3974, 3936,
  4616, 9887, 21504, 7642, 3977, 3941, 4733, 10224, 21130, 7560, 3980, 3946, 4856, 10586, 20730, 7504,
  3996, 3965, 5074
]

private def certUpperTransitionBandLowerSteps : List Nat := [
  11339, 20075, 7257, 3967, 3943, 5272, 11992, 19355, 7104, 3967, 3946, 5457, 12615, 18681, 6961, 3975,
  3959, 5656, 13309, 17944, 6803, 3989, 3978, 5888, 14152, 17064, 6612, 4011, 4006, 6179, 15262, 15938,
  6357, 4053, 4056, 6595, 16949, 14293, 5966, 4170, 4190, 7384, 20358, 11200, 5168, 5059, 5209, 11353,
  20192, 7371, 4260, 4245
]

private def certUpperTransitionBandLowerMidSteps : List Nat := [
  6245, 15317, 15941, 6409, 4280, 4294, 7333, 19983, 11572, 5321, 5204, 5420, 11949, 19685, 7233, 4393,
  4390, 6965, 18457, 13128, 5741, 5115, 5215, 11063, 20800, 7498, 4498, 4491, 7062, 18789, 12856, 5706,
  5557, 5723, 12927, 18722, 7075, 4600, 4613, 7881, 22428, 9749, 4982, 4923, 6370, 15496, 16046, 6511,
  4922, 4978, 9616
]

private def certUpperTransitionBandCentralSteps : List Nat := [
  22616, 7961, 4741, 4733, 7468, 20384, 11520, 5468, 5364, 6290, 14956, 16641, 6688, 5091, 5156, 10080,
  22113, 7883, 4869, 4872, 8033, 22783, 9555, 5102, 5056, 7080, 18675, 13251, 5945, 5795, 6515, 15792,
  16017, 6580, 5841, 5995, 13394, 18546, 7127, 5367, 5443, 10827, 21505, 7745, 5196, 5231, 9519, 23123,
  8101, 5197, 5218
]

private def certUpperTransitionBandUpperMidSteps : List Nat := [
  9150, 23607, 8221, 5237, 5256, 9179, 23592, 8229, 5287, 5310, 9365, 23379, 8194, 5345, 5374, 9629,
  23068, 8138, 5410, 5448, 9946, 22694, 8070, 5485, 5533, 10317, 22255, 7990, 5572, 5632, 10753, 21743,
  7897, 5679, 5754, 11292, 21115, 7815, 5909, 6017, 12509, 19894, 7506, 6316, 6496, 14774, 17424, 7044,
  6777, 7328, 18896, 13429
]

private def certUpperTransitionBandUpperSteps : List Nat := [
  6262, 6130, 7887, 21737, 11002, 5850, 5800, 8753, 24601, 8504, 5930, 6008, 11837, 20762, 7741, 6616,
  6832, 16024, 16216, 6887, 6667, 7796, 20981, 11688, 6059, 5994, 8881, 24521, 8537, 6188, 6296, 12951,
  19539, 7567, 7232, 7726, 20392, 12230, 6218, 6140, 8971, 24467, 8563, 6394, 6579, 14159, 18415, 7374,
  7090, 8160, 22766
]

private def certUpperTransitionBandFinalSteps : List Nat := [
  10480, 6155, 6162, 10754, 22428, 8124, 7436, 7798, 20626, 12255, 6361, 6299, 9716, 23800, 8411, 7188,
  7476, 18648, 14018, 6676, 6553, 9250, 24464, 8569, 7189, 7467, 18424, 14250, 6755, 6627, 9362, 24355,
  8573, 7412, 7737, 19792, 13053, 6614, 6535, 9975, 23578, 8447, 7935, 8398, 23320, 10196, 6582, 6657,
  13017, 19872, 7810, 7539
]
def certUpperTransitionBandSteps : List Nat :=
  certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps ++ certUpperTransitionBandFinalSteps

private theorem certUpperTransitionBand_entry_valid :
    checkBandChain14D cert14DGlobal 19619204 20436708 certUpperTransitionBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_initial_valid :
    checkBandChain14D cert14DGlobal 20436708 21286198 certUpperTransitionBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lower_valid :
    checkBandChain14D cert14DGlobal 21286198 22204366 certUpperTransitionBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 22204366 23155310 certUpperTransitionBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_central_valid :
    checkBandChain14D cert14DGlobal 23155310 24164206 certUpperTransitionBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 24164206 25268764 certUpperTransitionBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_upper_valid :
    checkBandChain14D cert14DGlobal 25268764 26384604 certUpperTransitionBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_final_valid :
    checkBandChain14D cert14DGlobal 26384604 27558840 certUpperTransitionBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certUpperTransitionBand_valid :
    checkBandChain14D cert14DGlobal certUpperTransitionBandStart certUpperTransitionBandEnd certUpperTransitionBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 19619204 26384604 27558840
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps) certUpperTransitionBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 19619204 25268764 26384604
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps) certUpperTransitionBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 19619204 24164206 25268764
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps) certUpperTransitionBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 19619204 23155310 24164206
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps) certUpperTransitionBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 19619204 22204366 23155310
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps) certUpperTransitionBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 19619204 21286198 22204366
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps) certUpperTransitionBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 19619204 20436708 21286198
    (certUpperTransitionBandEntrySteps) certUpperTransitionBandInitialSteps
    certUpperTransitionBand_entry_valid certUpperTransitionBand_initial_valid) certUpperTransitionBand_lower_valid) certUpperTransitionBand_lowermid_valid) certUpperTransitionBand_central_valid) certUpperTransitionBand_uppermid_valid) certUpperTransitionBand_upper_valid) certUpperTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity14D

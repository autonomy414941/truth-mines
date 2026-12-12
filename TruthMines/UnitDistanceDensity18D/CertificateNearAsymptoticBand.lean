import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-asymptotic oscillatory decay region `[75150638 / 65536, 100703988 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certNearAsymptoticBandStart : Nat := 75150638

def certNearAsymptoticBandEnd : Nat := 100703988

private def certNearAsymptoticBandEntrySteps : List Nat := [
  8518, 6139, 4760, 4272, 4273, 4745, 6111, 8475, 12127, 17432, 24467, 31697, 29198, 21665, 15234, 10590,
  7470, 5522, 4521, 4482, 4483, 5416, 7291, 10318, 14851, 21186, 28775, 32229, 25052, 17872, 12427, 8681,
  6267, 4894, 4470, 4471, 5066, 6609, 9234, 13263, 19059, 26506, 33286, 27391, 19841, 13834, 9624, 6867,
  5233, 4571, 4572, 4955, 6319, 8744, 12526, 18044, 25337, 32604, 28793, 21090, 14739, 10235, 7265, 5476,
  4689, 4690, 4974, 6274, 8645, 12372, 17838, 25121, 32523, 29158, 21390, 14946, 10374, 7363, 5556, 4778,
  4778, 5100, 6461, 8927, 12795, 18449, 25901, 33157, 28480, 20703, 14422, 10019, 7149, 5473, 4846, 4847
]

private def certNearAsymptoticBandInitialSteps : List Nat := [
  5354, 6916, 9646, 13875, 19975, 27727, 33751, 26724, 19113, 13260, 9245, 6687, 5284, 4976, 4977, 5828,
  7763, 10981, 15857, 22680, 30624, 31888, 24078, 16935, 11725, 8249, 6125, 5119, 5119, 5295, 6613, 9095,
  13035, 18829, 26471, 33781, 28285, 20398, 14160, 9844, 7082, 5545, 5152, 5153, 5981, 7944, 11238, 16244,
  23242, 31277, 31671, 23682, 16584, 11475, 8107, 6097, 5249, 5249, 5651, 7227, 10062, 14495, 20903, 28945,
  33700, 26128, 18491, 12785, 8952, 6591, 5442, 5442, 5560, 6917, 9516, 13662, 19756, 27688, 34581, 27385,
  19504, 13488, 9412, 6877, 5596, 5595, 5604, 6901, 9456, 13564, 19631, 27582, 34846, 27621, 19652, 13576,
  9470
]

private def certNearAsymptoticBandLowerSteps : List Nat := [
  6931, 5673, 5672, 5745, 7131, 9817, 14119, 20441, 28586, 34493, 26887, 19008, 13116, 9180, 6789, 5690,
  5689, 5963, 7550, 10496, 15151, 21896, 30238, 33566, 25484, 17855, 12316, 8682, 6547, 5718, 5719, 6306,
  8208, 11558, 16748, 24079, 32453, 31775, 23368, 16220, 11212, 8014, 6253, 5849, 5851, 6890, 9275, 13251,
  19241, 27289, 35021, 28546, 20301, 13994, 9761, 7184, 5990, 5989, 6263, 7943, 11074, 16023, 23152, 31691,
  32911, 24457, 16999, 11730, 8355, 6488, 6036, 6037, 7094, 9555, 13669, 19866, 28121, 35553, 27908, 19696,
  13557, 9496, 7091, 6113, 6113, 6679, 8684, 12254, 17799, 25568, 34010, 30824, 22215, 15319, 10628, 7740,
  6338
]

private def certNearAsymptoticBandLowerMidSteps : List Nat := [
  6336, 6495, 8172, 11376, 16479, 23838, 32537, 32686, 24007, 16608, 11470, 8247, 6573, 6454, 6458, 7932,
  10932, 15794, 22920, 31678, 33664, 25011, 17339, 11952, 8548, 6741, 6503, 6506, 7902, 10841, 15648, 22736,
  31540, 33962, 25278, 17520, 12071, 8634, 6822, 6617, 6620, 8080, 11119, 16074, 23347, 32224, 33551, 24768,
  17107, 11795, 8489, 6819, 6816, 6840, 8547, 11899, 17280, 25032, 33929, 32110, 23164, 15924, 11033, 8078,
  6753, 6752, 7177, 9255, 13071, 19053, 27387, 35881, 29714, 20956, 14368, 10061, 7594, 6781, 6782, 7763,
  10396, 14916, 21772, 30711, 35378, 26616, 18438, 12669, 9050, 7180, 7080, 7084, 8787, 12221, 17768, 25764,
  34772
]

private def certNearAsymptoticBandCentralSteps : List Nat := [
  31751, 22676, 15544, 10809, 8036, 6976, 6976, 7782, 10309, 14747, 21551, 30547, 35826, 27005, 18692, 12834,
  9180, 7329, 7326, 7342, 9214, 12898, 18804, 27190, 36058, 30465, 21452, 14679, 10293, 7844, 7192, 7195,
  8478, 11546, 16705, 24376, 33685, 33572, 24274, 16639, 11516, 8490, 7274, 7274, 8032, 10615, 15198, 22243,
  31475, 35672, 26522, 18263, 12556, 9079, 7468, 7466, 7850, 10134, 14383, 21053, 30124, 36754, 27848, 19247,
  13196, 9460, 7641, 7638, 7842, 10009, 14149, 20709, 29743, 37140, 28294, 19568, 13405, 9597, 7742, 7739,
  7943, 10146, 14357, 21027, 30170, 37047, 28036, 19344, 13259, 9534, 7781, 7778, 8129, 10491, 14918, 21871
]

private def certNearAsymptoticBandUpperMidSteps : List Nat := [
  31281, 36569, 27225, 18694, 12836, 9322, 7802, 7801, 8446, 11111, 15935, 23391, 33024, 35385, 25752, 17600,
  12148, 8986, 7844, 7845, 8914, 12010, 17389, 25487, 35217, 33424, 23724, 16163, 11275, 8597, 8015, 8019,
  9676, 13407, 19595, 28516, 37772, 30189, 20907, 14268, 10179, 8218, 8214, 8516, 10993, 15681, 23053, 32796,
  36100, 26325, 17966, 12394, 9198, 8131, 8133, 9393, 12781, 18599, 27233, 36961, 31909, 22256, 15151, 10717,
  8505, 8500, 8615, 11016, 15674, 23061, 32900, 36359, 26465, 18037, 12451, 9289, 8333, 8336, 9785, 13434,
  19625, 28672, 38208, 30517, 21055, 14359, 10308, 8502, 8500, 9127, 12034, 17349, 25538, 35635, 34149, 24108,
  16375
]

private def certNearAsymptoticBandUpperSteps : List Nat := [
  11472, 8933, 8783, 8792, 11092, 15728, 23167, 33160, 36660, 26578, 18074, 12496, 9412, 8664, 8669, 10439,
  14526, 21332, 30985, 38381, 28600, 19519, 13392, 9875, 8700, 8702, 10093, 13827, 20230, 29592, 39159, 29939,
  20503, 14011, 10217, 8795, 8796, 9981, 13550, 19781, 29075, 38950, 30737, 21072, 14366, 10427, 8910, 8910,
  10053, 13631, 19913, 29248, 39152, 30658, 20986, 14313, 10426, 8997, 8998, 10272, 14013, 20521, 30092, 39609,
  29837, 20339, 13913, 10253, 9099, 9102, 10692, 14782, 21742, 31711, 38798, 28568, 19389, 13337, 10014, 9273,
  9280, 11314, 15904, 23492, 33888, 37345, 26780, 18114, 12588, 9739, 9615, 9627, 12286, 17605, 26064, 36733,
  34798
]

private def certNearAsymptoticBandFinalSteps : List Nat := [
  24256, 16410, 11633, 9486, 9482, 10190, 13567, 19758, 29164, 39498, 31373, 21409, 14592, 10706, 9475, 9478,
  11160, 15494, 22861, 33260, 38341, 27660, 18688, 12958, 10019, 9936, 9949, 12772, 18378, 27241, 38048, 33854,
  23327, 15802, 11372, 9663, 9662, 10952, 14978, 22036, 32298, 39352, 28696, 19386, 13389, 10276, 10078, 10091,
  12892, 18541, 27511, 38427, 33791, 23207, 15726, 11383, 9839, 9841, 11384, 15733, 23239, 33884, 38509, 27547,
  18565, 12939, 10211, 10202, 10567, 13902, 20235, 29971, 40561, 31182, 21107, 14433, 10837, 10220, 10230, 12781,
  18271, 27175, 38354, 34616, 23756, 16064, 11634, 10139, 10142, 11882, 16559, 24560, 35627, 37636, 26409, 17766,
  12544
]
def certNearAsymptoticBandSteps : List Nat :=
  certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps ++ certNearAsymptoticBandFinalSteps

private theorem certNearAsymptoticBand_entry_valid :
    checkBandChain18D cert18DGlobal 75150638 77677962 certNearAsymptoticBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_initial_valid :
    checkBandChain18D cert18DGlobal 77677962 80520988 certNearAsymptoticBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lower_valid :
    checkBandChain18D cert18DGlobal 80520988 83428634 certNearAsymptoticBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 83428634 86535478 certNearAsymptoticBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_central_valid :
    checkBandChain18D cert18DGlobal 86535478 89731550 certNearAsymptoticBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 89731550 93266108 certNearAsymptoticBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_upper_valid :
    checkBandChain18D cert18DGlobal 93266108 96894018 certNearAsymptoticBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_final_valid :
    checkBandChain18D cert18DGlobal 96894018 100703988 certNearAsymptoticBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certNearAsymptoticBand_valid :
    checkBandChain18D cert18DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 75150638 96894018 100703988
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps) certNearAsymptoticBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 75150638 93266108 96894018
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps) certNearAsymptoticBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 75150638 89731550 93266108
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps) certNearAsymptoticBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 75150638 86535478 89731550
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps) certNearAsymptoticBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 75150638 83428634 86535478
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps) certNearAsymptoticBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 75150638 80520988 83428634
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps) certNearAsymptoticBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 75150638 77677962 80520988
    (certNearAsymptoticBandEntrySteps) certNearAsymptoticBandInitialSteps
    certNearAsymptoticBand_entry_valid certNearAsymptoticBand_initial_valid) certNearAsymptoticBand_lower_valid) certNearAsymptoticBand_lowermid_valid) certNearAsymptoticBand_central_valid) certNearAsymptoticBand_uppermid_valid) certNearAsymptoticBand_upper_valid) certNearAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity18D

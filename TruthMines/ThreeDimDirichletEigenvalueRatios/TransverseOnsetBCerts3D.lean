import TruthMines.ThreeDimDirichletEigenvalueRatios.TransverseBatching3D

/-!
# Certified 3D Transverse Semidefinite Certificates (`TransverseOnsetBCerts3D`)

Exact integer dual SDP certificates and BSP domain coverage witnesses verified in the Lean 4
kernel via `certified_transverse_interval_of_batch`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

private abbrev z : Int := Int.ofNat 0
private abbrev zp : Nat → Int := Int.ofNat
private abbrev zn : Nat → Int := Int.negSucc
private abbrev qmk (a : Int) (b : Nat) : ℚ := mkRat a b
private abbrev qint (a : Int) : ℚ := Rat.ofInt a

def onsetB3DSpec : IntervalSpec :=
  { xLo := qmk (zp 123) 100, xHi := qmk (zp 127) 100,
    tLo := qmk (zp 511) 200, tHi := qmk (zp 507) 200,
    beta := qmk (zp 3) 2,
    alpha := (qint (zp 1), qmk (zp 3) 4),
    gamma := (qint (zp 1), qmk (zp 1) 16) }

private def onsetB3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 51200,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zp 25600, zp 2201600, z, zn 15999, z, zp 819200, z, zp 1433600, z, zp 358400, zp 870400, zn 6246399, z, z, z, zn 2252799, z, zn 3942399, z, z, zp 32792898048, z, zp 962349728, z, zp 11477708800, z, zp 10535526400, z, zn 52205231871, zp 5498758656, z, zp 3953086592, z, zp 5999667200, z, zp 8148172800, z, zp 58479183, z, zp 326297600, z, zp 1894400, z, zn 3135620799, zp 2844414144, z, zp 4271001600, z, zp 5895782400, z, zp 4021990400, z, zp 3797644800, z, zn 17698252799, zp 8043980800, z, zp 7595724800, z, zp 6599833600, z, z, zp 13199667200, z, zp 170639155200] [zp 763, zp 34, zp 763, zp 2884, zn 8317, zp 180873, z, z, z, zp 74152, zn 20, zp 1, zp 5321, z, zp 5466, z, z, z, zp 53311, z, zp 1443, zp 1073, zn 3000, zp 63302, z, zn 1921, z, zp 834, z, z, z, zp 80911, z, zn 29389, z, zp 25167, zp 1878, zn 5251, zp 57977, z, zn 56081, z, zp 2451, z, zp 7477, z, z, z, zp 109885, z, zp 26130, z, zn 20948, z, zp 1733, zp 470, zn 20, zn 288636, z, zn 292672, z, zp 12082, z, zp 38766, z, zp 4574],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 6400000, z, zp 2174412800, z, zp 341964800] [zp 757, zp 8460, zp 45854, z, z, zp 18484],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 4403199],
      nu := [zp 3536179200, zp 142577817600, z, zp 100339865600, z, z, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, z, zp 25600, z, zp 1600, z, z, z, zp 51200, z, z, zp 870400, zn 204799, z, z, z, z, z, zn 102399, z, z, zp 38496010752, z, zp 1371299872, z, zp 11574067200, z, zp 7849830400, z, zn 40098448127, zp 5428035072, z, zp 3826597504, z, zp 4501964800, z, zp 5707110400, z, zp 80756967, z, zp 600985600, z, zp 6195200, z, zn 2356823999, zp 2804632128, z, zp 3938099200, z, zp 3562188800, z, zp 4627456000, z, zp 698329600, z, zn 17698252799, zp 9254912000, z, zp 1397094400, z, zp 4009932800, z, z, zp 8019865600, z, zp 69530521600] [zp 766, z, zp 766, zp 33, zn 266, zp 196203, z, z, z, zp 73673, zp 2, z, zp 6989, z, zp 5624, z, z, z, zp 51940, z, zp 10323, z, z, zp 58990, z, zp 33554, z, zp 4632, z, z, z, zp 61107, z, zp 74024, z, zp 6397, zp 67, zn 133, zp 40009, z, zn 48622, z, zn 6539, z, zp 1412, z, z, z, zp 77465, z, zn 44689, z, zn 4438, z, zp 1340, z, z, zn 204371, z, zn 165096, z, zn 22154, z, zp 2996, z, zp 2305],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 204800, z, zp 2069401600, z, zp 488857600] [zp 752, zp 272, zp 45487, z, z, zp 22103],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 51199],
      nu := [zp 3536179200, zp 142577817600, z, zp 75418368000, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 212889600, zn 927102687, zn 12172799, z, zn 56799, z, zp 233241600, z, zp 416960000, z, zp 935936000, zp 4048576000, zp 110464000, z, z, z, zn 930188799, z, zn 1787417599, z, zn 4112274239, zp 5320379008, z, zp 300574888, z, zp 8247052800, z, zp 3821465600, z, zn 2603888447, zp 14474029568, z, zp 10409838976, z, zp 19461696000, z, zp 10233536000, z, zp 19112093, z, zp 468108800, z, zp 223436800, z, zn 141670059, zp 7487168832, z, zp 13997222400, z, zp 7360153600, z, zp 13084352000, z, zp 6433187200, z, zn 2931891199, zp 26168704000, z, zp 13760153600, z, zp 3617856000, z, z, zp 7235712000, z, zp 5345408000] [zp 58353, zn 254204, zp 12486, zn 3337, zp 73601, zp 282306, z, z, z, zp 481231, zn 15, zn 316, zp 17118, z, zp 3394, z, z, z, zp 346107, z, zp 1873, zp 63953, zp 110060, zp 439473, z, zp 823, z, zp 2886, z, z, z, zp 647064, z, zp 1228, z, zp 2278, zp 114327, zp 37156, zp 208250, z, zp 6997, z, zp 1356, z, zp 3771, z, z, z, zp 340245, z, zp 643, z, zp 582, z, zp 1631, zp 256627, zn 44892, zn 132839, z, zn 889, z, zn 411, z, zn 191, z, zp 2265],
      z2 := compactPDWitness 3 (zp 1) [zp 194291200, zn 111167999, z, zp 63897600, z, zp 891366400] [zp 13936, zn 7976, zp 434, z, z, zp 29854],
      z3 := compactPDWitness 2 (zp 1) [zp 893888000, z, zp 217600] [zp 29897, z, zp 376],
      mu := [z, z, zp 24345600],
      nu := [zp 9308057600, zp 3421465600, zp 6207206400, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 252544000, zn 987498335, zn 14867199, z, zn 212399, z, zp 239961600, z, zp 459328000, z, zp 994112000, zp 3872332800, zp 120409600, z, z, z, zn 845785599, z, zn 1765657599, z, zn 3926058047, zp 5251949696, z, zp 289981256, z, zp 8131097600, z, zp 3796249600, z, zn 2559882303, zp 14287868416, z, zp 10270096512, z, zp 19173376000, z, zp 10207308800, z, zp 18844791, z, zp 451609600, z, zp 219008000, z, zn 135254811, zp 7382453184, z, zp 13782003200, z, zp 7337113600, z, zp 12865011200, z, zp 6373948800, z, zn 2931891199, zp 25730022400, z, zp 13697753600, z, zp 3646240000, z, z, zp 7292480000, z, zp 5113497600] [zp 63558, zn 248592, zp 12563, zn 3742, zp 79290, zp 278799, z, z, z, zp 478126, zn 52, zn 1057, zp 16942, z, zp 3498, z, z, z, zp 343678, z, zp 1866, zp 60408, zp 118153, zp 433843, z, zp 1104, z, zp 2924, z, z, z, zp 641617, z, zp 1233, z, zp 2281, zp 115631, zp 39365, zp 208220, z, zp 6953, z, zp 1603, z, zp 3495, z, z, z, zp 341577, z, zp 690, z, zp 690, z, zp 1663, zp 250258, zn 48130, zn 129860, z, zn 435, z, zn 402, z, zp 105, z, zp 2260],
      z2 := compactPDWitness 3 (zp 1) [zp 192448000, zn 121126399, z, zp 76531200, z, zp 891609600] [zp 13870, zn 8732, zp 438, z, z, zp 29859],
      z3 := compactPDWitness 2 (zp 1) [zp 949964800, z, zp 217600] [zp 30820, z, zp 376],
      mu := [z, z, zp 29734400],
      nu := [zp 9308057600, zp 3421465600, zp 6207206400, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zn 1887, zp 12800, z, zp 800, z, z, z, z, z, z, zp 217600, zn 76799, z, z, z, zn 25599, z, zn 25599, z, zn 5919, zp 60627584, z, zp 77224, z, zp 22259200, z, zp 17318400, z, zn 1426239, zp 6229952, z, zp 4250064, z, zp 10048000, z, zp 7833600, z, zp 217789, z, zp 12800, z, zp 12800, z, zn 89139, zp 3222648, z, zp 7091200, z, zp 5542400, z, zp 8518400, z, zp 6460800, z, z, zp 17036800, z, zp 13030400, z, zp 5241600, z, z, zp 10483200, z, zp 2828800] [zp 382, zn 4, zp 382, zp 34, zn 200, zp 7779, z, z, z, zp 2482, zp 2, z, zp 10, z, zp 382, z, z, z, zp 1713, z, zp 467, z, zn 66, zp 2860, z, zn 40, z, zp 513, z, z, z, zp 4049, z, zp 336, z, zp 677, z, zn 66, zp 2225, z, zn 23, z, zp 183, z, zp 427, z, z, z, zp 3157, z, zp 292, z, zp 223, z, zp 558, z, zn 15, zn 183, z, zn 228, z, zp 1005, z, zp 511, z, zp 1183],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 76800, z, zp 7424000, z, zp 844800] [zp 376, zp 204, zp 2703, z, z, zp 877],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 25599],
      nu := [zp 4006400, zp 38988800, zp 44250342400, z, zp 152128000, z, zp 34390835200, z, zp 29315840000] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zn 8415, zp 6400, z, zp 400, z, z, z, z, z, z, zp 217600, zn 38399, z, z, z, zn 12799, z, zn 12799, z, zn 1183, zp 59847808, z, zp 15688, z, zp 12992000, z, zp 18291200, z, zp 9152, zp 6149824, z, zp 4196368, z, zp 5875200, z, zp 8217600, z, zp 214743, z, z, z, z, z, zp 572, zp 3177576, z, zp 4147200, z, zp 5811200, z, zp 3046400, z, zp 3984000, z, z, zp 6092800, z, zp 8076800, z, zp 5830400, z, z, zp 11660800, z, zp 217600] [zp 381, zn 21, zp 381, zp 17, zn 99, zp 7731, z, z, z, zp 2465, zp 1, z, zp 2, z, zp 378, z, z, z, zp 1702, z, zp 456, z, zn 33, zp 1680, z, zn 8, z, zp 388, z, z, z, zp 2383, z, zp 199, z, zp 549, z, zn 33, zp 2366, z, zn 12, z, zp 21, z, zp 401, z, z, z, zp 3333, z, zp 301, z, zp 133, z, zp 608, z, zn 2, zp 1, z, zp 2, z, zn 4, z, zn 6, z, zp 381],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 38400, z, zp 7449600, z, zp 832000] [zp 376, zp 102, zp 2714, z, z, zp 869],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 12799],
      nu := [zp 4006400, zp 38988800, zp 44250342400, z, zp 147980800, z, zp 33944102400, z, zp 27988339200] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 2573491200, zn 8407840799, zn 11340799, z, zp 724800, z, zp 2857241600, z, zp 2248576000, z, zp 8199270400, zp 27474406400, zp 76672000, z, z, z, zn 9279948799, z, zn 7318399999, z, zn 26845687199, zp 7231640704, z, zp 429807944, z, zp 10283468800, z, zp 5300121600, z, zn 9793691583, zp 21463836672, z, zp 15436847104, z, zp 27667916800, z, zp 15866470400, z, zp 25977809, z, zp 612787200, z, zp 316262400, z, zn 577688339, zp 11102876928, z, zp 19899238400, z, zp 11411430400, z, zp 17833216000, z, zp 10057568000, z, zn 4788505599, zp 35666432000, z, zp 20453043200, z, zp 5864729600, z, z, zp 11729459200, z, zp 39294694400] [zp 202913, zn 662971, zp 7473, zn 893, zp 84823, zp 329406, z, z, z, zp 586020, zp 57, zp 5070, zp 19571, z, zp 2137, z, z, z, zp 421470, z, zp 2640, zp 225298, zp 118739, zp 469528, z, zp 190, z, zp 3806, z, z, z, zp 755413, z, zp 1611, z, zp 3119, zp 177304, zp 60649, zp 242303, z, zp 172, z, zp 1393, z, zp 2355, z, z, z, zp 433200, z, zp 887, z, zp 885, z, zp 2345, zp 646526, zn 120697, zn 442866, z, zn 236, z, zn 1941, z, zn 274, z, zp 3683],
      z2 := compactPDWitness 3 (zp 1) [zp 139366400, zn 78105599, z, zp 44339200, z, zp 1322060800] [zp 11799, zn 6619, zp 607, z, z, zp 36358],
      z3 := compactPDWitness 2 (zp 1) [zp 338124800, z, zp 435200] [zp 18384, z, zp 532],
      mu := [z, z, zp 22681600],
      nu := [zp 13803110400, zp 4650572800, zp 27014528000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 2760729600, zn 8540838559, zn 15654399, z, zp 1197600, z, zp 2105164800, z, zp 2103577600, z, zp 8246886400, zp 26432512000, zp 132608000, z, z, z, zn 6416076799, z, zn 6454963199, z, zn 25630033439, zp 7138629248, z, zp 420794728, z, zp 8379289600, z, zp 4749004800, z, zn 9470910143, zp 21187774464, z, zp 15229621248, z, zp 22046694400, z, zp 14231961600, z, zp 25614483, z, zp 495974400, z, zp 282265600, z, zn 551528867, zp 10947591936, z, zp 15847321600, z, zp 10230041600, z, zp 11470656000, z, zp 7201721600, z, zn 4788505599, zp 22941312000, z, zp 14809216000, z, zp 4780172800, z, z, zp 9560345600, z, zp 37082419200] [zp 210165, zn 650219, zp 11505, zn 1191, zp 117063, zp 317034, z, z, z, zp 582239, zp 91, zp 5153, zp 19334, z, zp 2669, z, z, z, zp 418512, z, zp 2616, zp 160268, zp 134887, zp 373680, z, zp 411, z, zp 3294, z, z, z, zp 605846, z, zp 1259, z, zp 2759, zp 160147, zp 73978, zp 212958, z, zp 1151, z, zp 1205, z, zp 2634, z, z, z, zp 391096, z, zp 848, z, zp 834, z, zp 2357, zp 627841, zn 160464, zn 416364, z, zn 1779, z, zn 1797, z, zn 1307, z, zp 3941],
      z2 := compactPDWitness 3 (zp 1) [zp 361600000, zn 134783999, z, zp 50739200, z, zp 1322419200] [zp 19012, zn 7089, zp 570, z, z, zp 36363],
      z3 := compactPDWitness 2 (zp 1) [zp 405990400, z, zp 435200] [zp 20145, z, zp 532],
      mu := [z, z, zp 31308800],
      nu := [zp 13803110400, zp 4650572800, zp 27014528000, z, z, z, z, z, z] } }
]
private theorem onsetB3D_batch0_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch0 = true := rfl

private def onsetB3D_batch1 : List CellPairCert := [
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 435200, zp 9280, zp 76800, z, zp 4800, z, zp 76800, z, zp 76800, z, z, zp 435200, zn 230399, z, z, z, zn 204799, z, zn 230399, z, zp 1920, zp 121294976, z, zp 220936, z, zp 105267200, z, zp 113612800, z, zn 3473535, zp 167631488, z, zp 120091616, z, zp 174796800, z, zp 190208000, z, zp 435721, z, zp 204800, z, zp 102400, z, zn 192439, zp 86712912, z, zp 125363200, z, zp 136806400, z, zp 92147200, z, zp 98732800, z, zn 3430399, zp 184294400, z, zp 197683200, z, zp 109017600, z, z, zp 218035200, z, zp 6476800] [zp 537, zp 17, zp 537, zp 143, zn 433, zp 10997, z, z, z, zp 12942, zp 9, z, zp 20, z, zp 537, z, z, z, zp 9280, z, zp 676, zp 143, zn 385, zp 9555, z, zp 24, z, zp 729, z, z, z, zp 13507, z, zp 43, z, zp 1311, zp 143, zn 433, zp 10312, z, zn 194, z, zp 24, z, zp 1512, z, z, z, zp 14697, z, zp 624, z, zn 651, z, zp 1030, z, zp 4, zn 315, z, zn 345, z, zn 553, z, zp 2119, z, zp 1147],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 230400, z, zp 14720000, z, zp 11264000] [zp 533, zp 432, zp 3792, z, z, zp 3334],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 153599],
      nu := [zp 107801600, zp 78003200, zp 59886489600, z, zp 200550400, z, zp 116274841600, z, zp 39674803200] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 1133081600, zn 1415776959, zn 76799, z, zn 4799, z, zn 4275199, z, zp 486400, z, zp 849331200, zp 1770112000, zn 179199, z, z, z, zp 5196800, z, zn 844799, z, zn 1061636735, zp 119734912, z, zp 110632, z, zp 62592000, z, zp 106214400, z, zn 474751, zp 165475456, z, zp 118487392, z, zp 104371200, z, zp 176819200, z, zp 429627, z, zp 51200, z, zp 102400, z, zn 727, zp 85500144, z, zp 74931200, z, zp 126950400, z, zp 33292800, z, zp 55737600, z, zn 3430399, zp 66585600, z, zp 111692800, z, zp 95001600, z, z, zp 190003200, z, zp 637312000] [zp 33659, zn 42061, zp 859, zn 1, zn 319, zp 10931, z, z, z, zp 12858, z, zn 6, zp 10, z, zp 534, z, z, z, zp 9215, z, zp 663, zn 126, zn 169, zp 5721, z, zn 12, z, zp 610, z, z, z, zp 8117, z, zp 199, z, zp 716, zp 14, zn 275, zp 9709, z, zp 8, z, zp 243, z, zp 680, z, z, z, zp 13752, z, zp 346, z, z, z, zp 795, zp 25233, zn 311, zn 46, z, zp 2, z, zn 12, z, zp 17, z, zp 589],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 179200, z, zp 14745600, z, zp 11238400] [zp 533, zp 336, zp 3805, z, z, zp 3330],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 153600],
      nu := [zp 107801600, zp 78003200, zp 59886489600, z, zp 197324800, z, zp 111925529600, z, zp 35754931200] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 3211596800, zn 3757657519, zn 6668799, z, zp 197600, z, zp 314956800, z, zp 4955776000, z, zp 3294976000, zp 4397644800, zp 17817600, z, z, z, zn 360038399, z, zn 5790207999, z, zn 3861410399, zp 10618346112, z, zp 620677032, z, zp 9426560000, z, zp 12691328000, z, zn 4310600767, zp 31940824576, z, zp 22965615232, z, zp 21653836800, z, zp 37569945600, z, zp 38143677, z, zp 552678400, z, zp 755686400, z, zn 244326539, zp 16522444224, z, zp 15428070400, z, zp 27140684800, z, zp 8403097600, z, zp 11777516800, z, zn 3490227199, zp 16806195200, z, zp 23555251200, z, zp 22958732800, z, z, zp 45917465600, z, zp 5160371200] [zp 226679, zn 265231, zp 3456, zn 470, zp 46370, zp 409562, z, z, z, zp 714878, zp 14, zp 1071, zp 24126, z, zp 4981, z, z, z, zp 514003, z, zp 12545, zp 22231, zp 39293, zp 363836, z, zp 4511, z, zp 3467, z, z, z, zp 484644, z, zn 180111, z, zp 39707, zp 349801, zp 39093, zp 491777, z, zp 36034, z, zp 11207, z, zp 13406, z, z, z, zp 840869, z, zp 162723, z, zn 33484, z, zp 3995, zp 232574, zn 27907, zn 164971, z, zp 19584, z, zp 4863, z, zp 7867, z, zp 3074],
      z2 := compactPDWitness 3 (zp 1) [zp 4403200, zn 18431999, z, zp 85939200, z, zp 1980006400] [zp 2062, zn 8937, zp 2429, z, z, zp 44496],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 13337600],
      nu := [zp 20540723200, zp 6828518400, zp 11657088000, z, zp 1229337600, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 3053107200, zn 3626572399, zn 9164799, z, zp 144000, z, zp 265548800, z, zp 4723635200, z, zp 3097344000, zp 4308915200, zp 22912000, z, z, z, zn 303923199, z, zn 5600972799, z, zn 3686554079, zp 10481775744, z, zp 605152584, z, zp 10528972800, z, zp 13651532800, z, zn 3762237759, zp 31530010112, z, zp 22643539584, z, zp 24506572800, z, zp 39141478400, z, zp 37610199, z, zp 610150400, z, zp 809932800, z, zn 205691067, zp 16291361088, z, zp 17349299200, z, zp 28354048000, z, zp 10604147200, z, zp 14160134400, z, zn 3490227199, zp 21208294400, z, zp 28320486400, z, zp 25319001600, z, z, zp 50638003200, z, zp 4539443200] [zp 221014, zn 262539, zp 3608, zn 662, zp 53325, zp 406032, z, z, z, zp 710266, zp 10, zp 759, zp 23747, z, zp 5912, z, z, z, zp 510086, z, zp 21723, zp 19224, zp 51079, zp 408225, z, zp 4970, z, zp 3595, z, z, z, zp 552054, z, zn 184412, z, zp 23634, zp 341960, zp 45097, zp 532585, z, zp 46333, z, zp 11106, z, zp 14639, z, z, z, zp 881731, z, zp 179816, z, zn 20091, z, zp 4295, zp 224227, zn 32197, zn 143658, z, zp 24100, z, zp 4394, z, zp 8213, z, zp 2950],
      z2 := compactPDWitness 3 (zp 1) [zp 6041600, zn 23628799, z, zp 99916800, z, zp 2007936000] [zp 2427, zn 9734, zp 2235, z, z, zp 44808],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 18329600],
      nu := [zp 20540723200, zp 6828518400, zp 11657088000, z, zp 2055961600, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 9702400, zn 10304799, zp 64000, z, zp 4000, z, zp 819200, z, zp 2816000, z, zp 4864000, zp 11852800, zn 204799, z, z, z, zn 972799, z, zn 3302399, z, zn 5406399, zp 121533824, z, zp 287064, z, zp 64179200, z, zp 161177600, z, zn 2931775, zp 338567040, z, zp 243058080, z, zp 152217600, z, zp 382899200, z, zp 436579, z, zp 128000, z, zp 307200, z, zn 179739, zp 175134960, z, zp 109414400, z, zp 275200000, z, zp 34585600, z, zp 85984000, z, zn 486399, zp 69171200, z, zp 172185600, z, zp 217062400, z, z, zp 434124800, z, zp 7731200] [zp 3092, zn 3332, zp 774, zp 21, zn 175, zp 11016, z, z, z, zp 18396, zp 1, zp 6, zp 26, z, zp 540, z, z, z, zp 13212, z, zp 651, zp 265, zn 115, zp 5824, z, zn 43, z, zp 665, z, z, z, zp 8274, z, zp 139, z, zp 736, zp 911, zn 343, zp 14624, z, zn 137, z, zp 805, z, zp 1205, z, z, z, zp 20814, z, zp 305, z, zn 107, z, zp 809, zp 1573, zn 209, zn 271, z, zn 320, z, zp 969, z, zp 1373, z, zp 1437],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 204800, z, zp 14617600, z, zp 21734400] [zp 533, zp 384, zp 3784, z, z, zp 4646],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 127999],
      nu := [zp 217728000, zp 78156800, zp 55508480000, z, zp 304921600, z, zp 139943782400, z, zp 18376371200] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 435200, zn 29599, zp 64000, z, zp 4000, z, zp 51200, z, zp 128000, z, z, zp 435200, zn 179199, z, z, z, zn 127999, z, zn 281599, z, zn 11199, zp 119970688, z, zp 176568, z, zp 88320000, z, zp 200115200, z, zn 451391, zp 334212480, z, zp 239779360, z, zp 208742400, z, zp 473420800, z, zp 430473, z, zp 128000, z, zp 281600, z, zn 24107, zp 172685520, z, zp 149913600, z, zp 340121600, z, zp 65728000, z, zp 147718400, z, zn 486399, zp 131456000, z, zp 295654400, z, zp 336166400, z, z, zp 672332800, z, zp 1203200] [zp 545, zn 53, zp 542, zp 118, zn 318, zp 10942, z, z, z, zp 18278, zp 7, zp 1, zp 16, z, zp 540, z, z, z, zp 13119, z, zp 668, zp 94, zn 226, zp 8064, z, zn 3, z, zp 703, z, z, z, zp 11421, z, zp 135, z, zp 932, zp 235, zn 495, zp 18273, z, zn 24, z, zp 322, z, zp 1317, z, z, z, zp 25902, z, zp 489, z, zn 239, z, zp 1003, z, zn 20, zn 41, z, zn 42, z, zn 218, z, zp 625, z, zp 788],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 179200, z, zp 14643200, z, zp 21760000] [zp 533, zp 336, zp 3792, z, z, zp 4648],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 127999],
      nu := [zp 217728000, zp 78156800, zp 55508480000, z, zp 295833600, z, zp 138096025600, z, zp 17554534400] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 217342400, zn 217337679, zp 1600, z, zp 100, z, zn 23311999, z, zp 299771200, z, zp 90948800, zp 217387200, zn 4799, z, z, z, zp 23315200, z, zn 299822399, z, zn 90956479, zp 124638848, z, zp 7227528, z, zn 5807999, z, zp 396816000, z, zn 116081687, zp 1614378608, z, zp 1161069556, z, zn 126735999, z, zp 2826798400, z, zp 447733, z, zn 246399, z, zp 21857600, z, zn 7086779, zp 835090542, z, zn 91041599, z, zp 2032996800, z, zp 7676000, z, zn 113097999, z, zn 23419199, zp 15352000, z, zn 226182399, z, zp 2476625600, z, z, zp 4953251200, z, zp 220817600] [zp 235876, zn 235879, zp 3028, zp 2, zn 270, zp 178620, z, z, z, zp 642867, z, zp 8, zp 10359, z, zp 2228, z, z, z, zp 462356, z, zp 2737, zn 25300, zp 230, zn 8322, z, zp 10389, z, zp 33842, z, z, z, zn 50467, z, zp 10112, z, zp 35755, zp 325347, zn 3804, zp 568712, z, zn 132652, z, zn 431674, z, zp 27855, z, z, z, zp 1125676, z, zn 5893, z, zn 28866, z, zp 3962, zp 98708, zn 489, zn 166370, z, zn 40784, z, zn 131753, z, zp 7741, z, zp 4633],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zp 4800, z, zp 1124800, z, zp 99428800] [zp 133, zp 36, zp 1055, z, z, zp 9971],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 3199],
      nu := [zp 1038185600, zp 80153600, zp 1098342400, z, zp 91833600, z, zp 68800, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 64625600, zn 67964079, zp 52000, z, zn 1549, z, zn 22062399, z, zp 282868800, z, zp 82555200, zp 71532800, zn 116799, z, z, z, zp 23227200, z, zn 297961599, z, zn 86837695, zp 123035776, z, zp 7040936, z, zn 9116799, z, zp 411734400, z, zn 125450647, zp 1593614896, z, zp 1145477572, z, zn 148908799, z, zp 2989670400, z, zp 441471, z, zn 404799, z, zp 22052800, z, zn 7643065, zp 823410954, z, zn 107257599, z, zp 2149180800, z, zp 9373600, z, zn 141793199, z, zn 23419199, zp 18747200, z, zn 283572799, z, zp 2806261600, z, z, zp 5612523200, z, zp 251468800] [zp 128615, zn 135277, zp 3135, zp 104, zn 5071, zp 177395, z, z, z, zp 638720, zn 2, zn 132, zp 10157, z, zp 2734, z, z, z, zp 459109, z, zp 3074, zn 43913, zp 1778, zn 13079, z, zp 10725, z, zp 13401, z, z, z, zn 59682, z, zn 18530, z, zp 29858, zp 563033, zn 35749, zp 592825, z, zn 138550, z, zn 169422, z, zp 27823, z, z, z, zp 1198265, z, zp 18098, z, zn 24895, z, zp 4162, zp 164321, zn 442, zn 181146, z, zn 42520, z, zn 51632, z, zp 7743, z, zp 4880],
      z2 := compactPDWitness 3 (zp 1) [zp 38400, zp 121600, z, zp 1297600, z, zp 99467200] [zp 170, zp 714, zp 883, z, z, zp 9973],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 103999],
      nu := [zp 1038185600, zp 80153600, zp 1098342400, z, zp 59604800, z, z, z, z] } }
]
private theorem onsetB3D_batch1_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch1 = true := rfl

private def onsetB3D_batch2 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 8963097600, zn 9129151599, zp 345600, z, zn 29599, z, zn 615475199, z, zp 14071014400, z, zp 4781644800, zp 9299225600, zn 972799, z, z, z, zp 626739200, z, zn 14334054399, z, zn 4869859919, zp 3391920256, z, zp 198606216, z, zp 1165696000, z, zp 5893376000, z, zn 4544629183, zp 25230628864, z, zp 18145986048, z, zp 1633280000, z, zp 40912614400, z, zp 12184601, z, zp 68812800, z, zp 333312000, z, zn 270318259, zp 13051374336, z, zp 1180748800, z, zp 29420134400, z, zp 445849600, z, zp 1007046400, z, zn 1909017599, zp 891699200, z, zp 2014310400, z, zp 33427609600, z, z, zp 66855219200, z, zp 8780288000] [zp 378691, zn 385713, zp 3219, zp 15, zn 3085, zp 232935, z, z, z, zp 635364, zn 0, zn 149, zp 13640, z, zp 2561, z, z, z, zp 456960, z, zp 2760, zn 26003, zn 738, zp 80062, z, zp 3444, z, zp 5722, z, z, z, zp 41130, z, zp 35248, z, zp 106446, zp 594511, zn 10549, zp 404631, z, zn 73032, z, zn 101223, z, zp 44484, z, z, z, zp 1030278, z, zn 26544, z, zn 86528, z, zp 4067, zp 202028, zp 2240, zn 312146, z, zn 26094, z, zn 36366, z, zp 14231, z, zp 4480],
      z2 := compactPDWitness 3 (zp 1) [zp 460800, zp 1024000, z, zp 26777600, z, zp 1553971200] [zp 560, zp 1829, zp 4825, z, z, zp 39419],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 691199],
      nu := [zp 16225484800, zp 2181299200, zp 18425395200, z, zp 20480000, z, zp 102400, zp 584601600, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 5536998400, zn 5880778799, zp 563200, z, zn 41599, z, zn 781644799, z, zp 11968256000, z, zp 4115328000, zp 6246860800, zn 1279999, z, z, z, zp 830028800, z, zn 12713727999, z, zn 4370273423, zp 3348294272, z, zp 196941992, z, zp 1011046400, z, zp 6774348800, z, zn 4396732607, zp 24906119168, z, zp 17900888576, z, zp 802585600, z, zp 44221644800, z, zp 12014187, z, zp 59494400, z, zp 398336000, z, zn 258688451, zp 12868837632, z, zp 534784000, z, zp 31821388800, z, zp 416153600, z, zp 355961600, z, zn 1909017599, zp 832307200, z, zp 712140800, z, zp 39574656000, z, z, zp 79149312000, z, zp 8834636800] [zp 297640, zn 316127, zp 3237, zp 30, zn 3369, zp 231428, z, z, z, zp 631265, zn 1, zn 217, zp 13613, z, zp 2146, z, z, z, zp 453715, z, zp 6493, zn 42017, zn 829, zp 69893, z, zp 99, z, zp 2219, z, z, z, zp 20342, z, zn 103654, z, zp 46438, zp 643368, zn 10194, zp 468118, z, zp 139, z, zp 869, z, zp 5587, z, z, z, zp 1120839, z, zp 92611, z, zn 38903, z, zp 4155, zp 221224, zp 3354, zn 303951, z, zn 100, z, zn 864, z, zn 1470, z, zp 3274],
      z2 := compactPDWitness 3 (zp 1) [zp 512000, zp 1356800, z, zp 24652800, z, zp 1557401600] [zp 600, zp 2263, zp 4402, z, z, zp 39462],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 1126399],
      nu := [zp 16225484800, zp 2181299200, zp 18425395200, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 2029036800, zn 2316976983, zp 81600, z, zn 4499, z, zp 426723200, z, zp 1669628800, z, zp 1353932800, zp 2645897600, zn 198399, z, z, z, zn 487382399, z, zn 1906799999, z, zn 1546001519, zp 606474880, z, zp 35645480, z, zp 453884800, z, zp 847414400, z, zn 811678959, zp 2775383904, z, zp 1995701128, z, zp 1497795200, z, zp 3766953600, z, zp 2178605, z, zp 26467200, z, zp 48988800, z, zn 48447299, zp 1435658796, z, zp 1071740800, z, zp 2713776000, z, zp 430992000, z, zp 991136800, z, zn 317583999, zp 861984000, z, zp 1982300800, z, zp 2580412800, z, z, zp 5160825600, z, zp 2008073600] [zp 720714, zn 822997, zp 4459, zp 29, zn 6040, zp 393975, z, z, z, zp 842908, zn 1, zn 294, zp 23157, z, zp 4097, z, z, z, zp 606115, z, zp 12171, zp 151573, zn 5666, zp 294830, z, zn 13020, z, zp 15107, z, z, z, zp 454896, z, zn 111244, z, zp 36842, zp 593058, zn 12499, zp 550404, z, zn 50658, z, zp 55143, z, zp 12504, z, z, z, zp 1144063, z, zp 106164, z, zn 31239, z, zp 6239, zp 480921, zp 4665, zn 527381, z, zn 45773, z, zp 47814, z, zp 12945, z, zp 8602],
      z2 := compactPDWitness 3 (zp 1) [zp 64000, zp 208000, z, zp 4518400, z, zp 171673600] [zp 212, zp 981, zp 1881, z, z, zp 13102],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 163199],
      nu := [zp 1784812800, zp 390016000, zp 3111449600, z, z, z, zp 975651200, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1912464000, zn 2184789047, zn 663999, z, zp 48100, z, zp 405481600, z, zp 1631676800, z, zp 1290985600, zp 2496012800, zp 1628800, z, z, z, zn 462575999, z, zn 1862841599, z, zn 1475993903, zp 598674560, z, zp 35409160, z, zp 452227200, z, zp 842092800, z, zn 782929199, zp 2739687648, z, zp 1968863336, z, zp 1479340800, z, zp 3739955200, z, zp 2148135, z, zp 26768000, z, zp 49881600, z, zn 46253459, zp 1415579652, z, zp 1057379200, z, zp 2693219200, z, zp 427875200, z, zp 982744800, z, zn 317583999, zp 855750400, z, zp 1965516800, z, zp 2578395200, z, z, zp 5156790400, z, zp 1894348800] [zp 699704, zn 799345, zp 4557, zn 242, zp 48889, zp 388415, z, z, z, zp 837470, zp 18, zp 3087, zp 22949, z, zp 3048, z, z, z, zp 601847, z, zp 12792, zp 148353, zp 36420, zp 293567, z, zp 142, z, zp 3890, z, z, z, zp 452209, z, zn 115040, z, zp 36612, zp 596980, zp 67103, zp 546942, z, zp 45, z, zp 2880, z, zp 4901, z, z, z, zp 1143240, z, zp 110093, z, zn 31287, z, zp 6152, zp 472331, zn 65460, zn 507484, z, zn 233, z, zn 2149, z, zn 1733, z, zp 4226],
      z2 := compactPDWitness 3 (zp 1) [zp 796800, zn 1718399, z, zp 4016000, z, zp 171804800] [zp 882, zn 1946, zp 453, z, z, zp 13107],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 1328000],
      nu := [zp 1784812800, zp 390016000, zp 3111449600, z, z, z, zp 1172886400, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 3935923200, zn 4272665169, zp 172800, z, zn 1999, z, zp 536851200, z, zp 3808300800, z, zp 2273139200, zp 4638451200, zn 351999, z, z, z, zn 582905599, z, zn 4134566399, z, zn 2467530539, zp 1154949504, z, zp 67822744, z, zp 688640000, z, zp 1687033600, z, zn 1545601695, zp 6222557664, z, zp 4475123048, z, zp 2269484800, z, zp 8773587200, z, zp 4148859, z, zp 40128000, z, zp 96761600, z, zn 92261339, zp 3218823036, z, zp 1626150400, z, zp 6315123200, z, zp 485632000, z, zp 1537668800, z, zn 603654399, zp 971264000, z, zp 3075392000, z, zp 6239475200, z, z, zp 12478950400, z, zp 3419372800] [zp 250947, zn 272418, zp 1576, zp 11, zn 1668, zp 135926, z, z, z, zp 315532, z, zn 21, zp 7983, z, zp 1440, z, z, z, zp 226925, z, zp 2403, zp 34229, zn 1199, zp 81043, z, zn 3444, z, zp 4076, z, z, z, zp 115081, z, zn 40093, z, zp 26238, zp 242812, zn 4107, zp 198513, z, zn 25453, z, zp 27182, z, zp 7902, z, z, z, zp 444891, z, zp 35429, z, zn 21792, z, zp 2030, zp 144932, zp 1137, zn 181932, z, zn 16481, z, zp 17084, z, zp 5750, z, zp 2601],
      z2 := compactPDWitness 3 (zp 1) [zp 121600, zp 364800, z, zp 8723200, z, zp 383590400] [zp 291, zp 1255, zp 2666, z, z, zp 19585],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 345599],
      nu := [zp 4001644800, zp 742732800, zp 4966099200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 3381222400, zn 3720998489, zn 537599, z, zp 36800, z, zp 393401600, z, zp 3816473600, z, zp 2139801600, zp 4095148800, zp 1273600, z, z, z, zn 432563199, z, zn 4199014399, z, zn 2355793307, zp 1140094848, z, zp 67387128, z, zp 652057600, z, zp 1846732800, z, zn 1490828831, zp 6142524768, z, zp 4414595976, z, zp 2047948800, z, zp 9428672000, z, zp 4090833, z, zp 38553600, z, zp 109241600, z, zn 88083467, zp 3173804532, z, zp 1460089600, z, zp 6787244800, z, zp 418924800, z, zp 1500820800, z, zn 603654399, zp 837849600, z, zp 3001696000, z, zp 7301606400, z, z, zp 14603212800, z, zp 3303078400] [zp 930368, zn 1023869, zp 6241, zn 147, zp 27976, zp 539511, z, z, z, zp 1253985, zp 10, zp 1661, zp 31889, z, zp 4301, z, z, z, zp 901236, z, zp 16056, zp 108248, zp 15404, zp 308634, z, zp 210, z, zp 5040, z, z, z, zp 418087, z, zn 187624, z, zp 66936, zp 1050141, zp 41731, zp 874405, z, zp 405, z, zp 3885, z, zp 8061, z, z, z, zp 1924856, z, zp 173400, z, zn 56613, z, zp 8320, zp 588788, zn 38570, zn 705241, z, zn 370, z, zn 2915, z, zn 2761, z, zp 6139],
      z2 := compactPDWitness 3 (zp 1) [zp 345600, zn 1343999, z, zp 7737600, z, zp 384595200] [zp 555, zn 2423, zp 1351, z, z, zp 19610],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 1075200],
      nu := [zp 4001644800, zp 742732800, zp 4966099200, z, z, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 3021875200, zn 5425267423, zn 18367999, z, zp 260000, z, zp 1334502400, z, zp 2824294400, z, zp 4890368000, zp 9743385600, zp 73804800, z, z, z, zn 2348364799, z, zn 5042534399, z, zn 8803740959, zp 11990050176, z, zp 692021336, z, zp 14729753600, z, zp 9752371200, z, zn 5654298303, zp 30449019776, z, zp 21899203232, z, zp 33754726400, z, zp 25426252800, z, zp 43071171, z, zp 854067200, z, zp 570547200, z, zn 319268819, zp 15750759024, z, zp 24277043200, z, zp 18287052800, z, zp 18710144000, z, zp 13264339200, z, zn 4747801599, zp 37420288000, z, zp 28187059200, z, zp 10616371200, z, z, zp 21232742400, z, zp 10563558400] [zp 219881, zn 394777, zp 6499, zn 1336, zp 100517, zp 426302, z, z, z, zp 697984, zp 19, zp 1149, zp 25702, z, zp 4997, z, z, z, zp 501999, z, zp 2672, zp 97107, zp 117244, zp 525498, z, zp 4419, z, zp 4002, z, z, z, zp 773765, z, zp 1405, z, zp 2922, zp 205514, zp 69542, zp 350274, z, zp 8438, z, zp 3332, z, zp 3636, z, z, z, zp 582850, z, zp 1099, z, zp 939, z, zp 2363, zp 355855, zn 57861, zn 197458, z, zp 5317, z, zp 966, z, zp 1980, z, zp 3257],
      z2 := compactPDWitness 3 (zp 1) [zp 49920000, zn 75212799, z, zp 114713600, z, zp 1875123200] [zp 7055, zn 10660, zp 953, z, z, zp 43301],
      z3 := compactPDWitness 2 (zp 1) [zp 1658598400, z, zp 435200] [zp 40724, z, zp 532],
      mu := [z, z, zp 36736000],
      nu := [zp 19581363200, zp 7710643200, zp 8859110400, z, z, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 3295257600, zn 5569992287, zn 23385599, z, zp 23200, z, zp 1673600000, z, zp 3107302400, z, zp 4957440000, zp 9418342400, zp 82022400, z, z, z, zn 2776191999, z, zn 5223039999, z, zn 8405080991, zp 11835837312, z, zp 673794232, z, zp 15694592000, z, zp 10112819200, z, zn 5517935039, zp 30057392512, z, zp 21605226784, z, zp 36118732800, z, zp 26448307200, z, zp 42468777, z, zp 899353600, z, zp 586982400, z, zn 304811363, zp 15530468688, z, zp 25962470400, z, zp 19011276800, z, zp 21701708800, z, zp 15042208000, z, zn 4747801599, zp 43403417600, z, zp 31782272000, z, zp 11636659200, z, z, zp 23273318400, z, zp 10013824000] [zp 229612, zn 388131, zp 6687, zn 1629, zp 101668, zp 423122, z, z, z, zp 693481, zp 2, zp 94, zp 25456, z, zp 5399, z, z, z, zp 498476, z, zp 2627, zp 116621, zp 126398, zp 563556, z, zp 5831, z, zp 4312, z, z, z, zp 833332, z, zp 1416, z, zp 2945, zp 216525, zp 70539, zp 366293, z, zp 11159, z, zp 3811, z, zp 3997, z, z, z, zp 610216, z, zp 1009, z, zp 1012, z, zp 2393, zp 345448, zn 60113, zn 192881, z, zp 7072, z, zp 1240, z, zp 2425, z, zp 3221],
      z2 := compactPDWitness 3 (zp 1) [zp 53504000, zn 83507199, z, zp 131891200, z, zp 1875635200] [zp 7304, zn 11432, zp 1007, z, z, zp 43307],
      z3 := compactPDWitness 2 (zp 1) [zp 1698073600, z, zp 435200] [zp 41206, z, zp 532],
      mu := [z, z, zp 46771200],
      nu := [zp 19581363200, zp 7710643200, zp 8859110400, z, z, z, z, z, z] } }
]
private theorem onsetB3D_batch2_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch2 = true := rfl

private def onsetB3D_batch3 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 5028096000, zn 7691289439, zn 4902399, z, zp 320800, z, zp 2911052800, z, zp 3444121600, z, zp 6266918400, zp 11765811200, zp 15795200, z, z, z, zn 4442943999, z, zn 5260953599, z, zn 9597850559, zp 3474641280, z, zp 206445080, z, zp 4262182400, z, zp 3184972800, z, zn 4684185151, zp 12299219008, z, zp 8845662256, z, zp 13047795200, z, zp 11401932800, z, zp 12481755, z, zp 253606400, z, zp 189670400, z, zn 277566299, zp 6362176392, z, zp 9384204800, z, zp 8200473600, z, zp 6921196800, z, zp 5907926400, z, zn 2114124799, zp 13842393600, z, zp 12096115200, z, zp 5285260800, z, z, zp 10570521600, z, zp 14110220800] [zp 283634, zn 433870, zp 2809, zn 276, zp 47250, zp 230999, z, z, z, zp 443606, zp 18, zp 2795, zp 13728, z, zp 1514, z, z, z, zp 319046, z, zp 1878, zp 164214, zp 57229, zp 283708, z, zp 92, z, zp 2470, z, z, z, zp 470608, z, zp 916, z, zp 2020, zp 194285, zp 42520, zp 212141, z, zp 121, z, zp 1204, z, zp 1797, z, z, z, zp 411245, z, zp 818, z, zp 795, z, zp 1779, zp 353521, zn 65173, zn 310692, z, zn 147, z, zn 1325, z, zn 297, z, zp 2349],
      z2 := compactPDWitness 3 (zp 1) [zp 12928000, zn 16422399, z, zp 21440000, z, zp 757504000] [zp 3585, zn 4580, zp 614, z, z, zp 27521],
      z3 := compactPDWitness 2 (zp 1) [zp 280371200, z, zp 217600] [zp 16742, z, zp 376],
      mu := [z, z, zp 9804800],
      nu := [zp 7909465600, zp 2234496000, zp 9658214400, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 16) [zp 4967488000, zn 7507753439, zn 9023999, z, zp 460000, z, zp 2436454400, z, zp 3347148800, z, zp 6048051200, zp 11348211200, zp 30092800, z, z, z, zn 3664422399, z, zn 5044812799, z, zn 9163230911, zp 3429951360, z, zp 201923960, z, zp 3855782400, z, zp 3090547200, z, zn 4525363007, zp 12141029696, z, zp 8726917872, z, zp 11598617600, z, zp 11076300800, z, zp 12307185, z, zp 227788800, z, zp 183104000, z, zn 264997259, zp 6273194904, z, zp 8337177600, z, zp 7961728000, z, zp 5540428800, z, zp 5127766400, z, zn 2114124799, zp 11080857600, z, zp 10581644800, z, zp 5052672000, z, z, zp 10105344000, z, zp 13306470400] [zp 1127679, zn 1704372, zp 15382, zn 2048, zp 273836, zp 896136, z, z, z, zp 1762976, zp 104, zp 11571, zp 54148, z, zp 8164, z, z, z, zp 1267227, z, zp 7478, zp 553112, zp 300134, zp 1011037, z, zp 4587, z, zp 10136, z, z, z, zp 1684223, z, zp 3242, z, zp 7894, zp 759853, zp 234110, zp 813079, z, zp 7297, z, zp 7320, z, zp 8812, z, z, z, zp 1608378, z, zp 2954, z, zp 2902, z, zp 7204, zp 1372999, zn 369598, zn 1176686, z, zp 1161, z, zn 4029, z, zp 1063, z, zp 9997],
      z2 := compactPDWitness 3 (zp 1) [zp 39436800, zn 31116799, z, zp 24896000, z, zp 757708800] [zp 6274, zn 4959, zp 473, z, z, zp 27525],
      z3 := compactPDWitness 2 (zp 1) [zp 326220800, z, zp 217600] [zp 18059, z, zp 376],
      mu := [z, z, zp 18048000],
      nu := [zp 7909465600, zp 2234496000, zp 9658214400, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 3860153600, zn 5016182135, zn 703999, z, zp 45600, z, zp 1461011200, z, zp 2510809600, z, zp 3532128000, zp 6518713600, zp 1836800, z, z, z, zn 1897625599, z, zn 3261849599, z, zn 4591296719, zp 1608442240, z, zp 95500440, z, zp 1699897600, z, zp 1706668800, z, zn 2165199551, zp 5852393024, z, zp 4206677168, z, zp 5197952000, z, zp 6305171200, z, zp 5777915, z, zp 100966400, z, zp 101395200, z, zn 128487899, zp 3027343176, z, zp 3719360000, z, zp 4550508800, z, zp 2350329600, z, zp 2754923200, z, zn 951244799, zp 4700659200, z, zp 5509900800, z, zp 3445267200, z, z, zp 6890534400, z, zp 6145324800] [zp 248519, zn 322947, zp 1797, zn 44, zp 8207, zp 160210, z, z, z, zp 306003, zp 3, zp 527, zp 9511, z, zp 1069, z, z, z, zp 219955, z, zp 7532, zp 94062, zp 8395, zp 169364, z, zp 18, z, zp 1578, z, z, z, zp 271786, z, zn 35964, z, zp 6994, zp 161649, zp 8198, zp 170069, z, zp 71, z, zp 855, z, zp 1319, z, z, z, zp 329679, z, zp 38978, z, zn 5984, z, zp 2131, zp 227403, zn 11871, zn 215563, z, zn 78, z, zn 902, z, zn 434, z, zp 1638],
      z2 := compactPDWitness 3 (zp 1) [zp 480000, zn 1926399, z, zp 10054400, z, zp 365235200] [zp 665, zn 2895, zp 1277, z, z, zp 19110],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 1408000],
      nu := [zp 3763596800, zp 1034368000, zp 4620172800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 3833798400, zn 4914961111, zn 3718399, z, zp 183600, z, zp 1363155200, z, zp 2525478400, z, zp 3413491200, zp 6301401600, zp 10118400, z, z, z, zn 1742188799, z, zn 3232249599, z, zn 4383388943, zp 1587754880, z, zp 93490680, z, zp 1645126400, z, zp 1707763200, z, zn 2091131327, zp 5777121088, z, zp 4150239216, z, zp 4978464000, z, zp 6317075200, z, zp 5697105, z, zp 97139200, z, zp 101088000, z, zn 122669579, zp 2985002712, z, zp 3558809600, z, zp 4557024000, z, zp 2192409600, z, zp 2671915200, z, zn 951244799, zp 4384819200, z, zp 5343884800, z, zp 3506816000, z, z, zp 7013632000, z, zp 5785190400] [zp 990678, zn 1270069, zp 8522, zn 960, zp 160750, zp 616939, z, z, z, zp 1216114, zp 47, zp 7071, zp 36952, z, zp 5797, z, z, z, zp 873653, z, zp 29706, zp 352251, zp 162337, zp 640898, z, zp 3578, z, zp 7094, z, z, z, zp 1047999, z, zn 152562, z, zp 30436, zp 652606, zp 164182, zp 666876, z, zp 7658, z, zp 6948, z, zp 7381, z, z, z, zp 1329786, z, zp 162505, z, zn 25885, z, zp 8500, zp 882076, zn 216976, zn 809808, z, zp 2214, z, zn 1581, z, zp 1549, z, zp 7838],
      z2 := compactPDWitness 3 (zp 1) [zp 9856000, zn 10534399, z, zp 11488000, z, zp 365203200] [zp 3134, zn 3361, zp 386, z, z, zp 19109],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 7436800],
      nu := [zp 3763596800, zp 1034368000, zp 4620172800, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 429811200, zn 903430023, zn 3918399, z, zp 251100, z, zp 539648000, z, zp 494883200, z, zp 876972800, zp 1899280000, zp 17059200, z, z, z, zn 1127433599, z, zn 1037465599, z, zn 1859846319, zp 1680454912, z, zp 100263632, z, zp 1329638400, z, zp 542544000, z, zn 3109966335, zp 2365824272, z, zp 1701501004, z, zp 2867302400, z, zp 1881280000, z, zp 6036602, z, zp 79945600, z, zp 32931200, z, zn 184580714, zp 1223800578, z, zp 2062211200, z, zp 1353046400, z, zp 1737606400, z, zp 1055903200, z, zn 1362390399, zp 3475212800, z, zp 2280102400, z, zp 748032000, z, z, zp 1496064000, z, zp 7515894400] [zp 331703, zn 697243, zp 7853, zn 3023, zp 287616, zp 589457, z, z, z, zp 778233, zp 194, zp 17207, zp 35150, z, zp 3017, z, z, z, zp 559709, z, zp 3692, zp 416486, zp 225363, zp 469634, z, zp 64, z, zp 4156, z, z, z, zp 943200, z, zp 2163, z, zp 4289, zp 381938, zp 90786, zp 193287, z, zp 89, z, zp 1187, z, zp 3338, z, z, z, zp 618848, z, zp 1334, z, zp 1380, z, zp 3380, zp 676825, zn 535899, zn 1085695, z, zn 341, z, zn 2163, z, zp 332, z, zp 6539],
      z2 := compactPDWitness 3 (zp 1) [zp 32572800, zn 17555199, z, zp 9529600, z, zp 145734400] [zp 5706, zn 3076, zp 211, z, z, zp 12071],
      z3 := compactPDWitness 2 (zp 1) [zp 168323200, z, zp 54400] [zp 12973, z, zp 188],
      mu := [z, z, zp 7836800],
      nu := [zp 1521430400, zp 1080678400, zp 2807315200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 450892800, zn 914517287, zn 4662399, z, zp 303800, z, zp 355737600, z, zp 453292800, z, zp 861475200, zp 1856067200, zp 24883200, z, z, z, zn 711459199, z, zn 915609599, z, zn 1775625263, zp 1658841344, z, zp 97991184, z, zp 1127574400, z, zp 475212800, z, zn 3003480191, zp 2335395664, z, zp 1678657148, z, zp 2217084800, z, zp 1667116800, z, zp 5952174, z, zp 67209600, z, zp 28870400, z, zn 176222342, zp 1206684486, z, zp 1593651200, z, zp 1198336000, z, zp 1052438400, z, zp 685237600, z, zn 1362390399, zp 2104876800, z, zp 1582694400, z, zp 595080000, z, z, zp 1190160000, z, zp 7052480000] [zp 339741, zn 689102, zp 16897, zn 3512, zp 233713, zp 608297, z, z, z, zp 773212, zp 229, zp 9336, zp 37654, z, zp 3743, z, z, z, zp 555781, z, zp 3782, zp 268054, zp 152871, zp 417350, z, zp 616, z, zp 3910, z, z, z, zp 734047, z, zp 1491, z, zp 4094, zp 341563, zp 57769, zp 179769, z, zp 1154, z, zp 1215, z, zp 3641, z, z, z, zp 551960, z, zp 1421, z, zp 797, z, zp 3728, zp 649135, zn 428419, zn 1095654, z, zn 1694, z, zn 2250, z, zn 346, z, zp 6492],
      z2 := compactPDWitness 3 (zp 1) [zp 57404800, zn 25478399, z, zp 11372800, z, zp 145779200] [zp 7575, zn 3362, zp 205, z, z, zp 12073],
      z3 := compactPDWitness 2 (zp 1) [zp 212246400, z, zp 54400] [zp 14568, z, zp 188],
      mu := [z, z, zp 9324800],
      nu := [zp 1521430400, zp 1080678400, zp 2807315200, zp 3200, zp 3200, z, zp 6400, z, zp 3200] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 433612800, zn 512732639, zp 76800, z, zp 4800, z, zp 921600, z, zp 2380800, z, zp 274201600, zp 607360000, zn 127999, z, z, z, zn 1100799, z, zn 2841599, z, zn 324600479, zp 121255168, z, zp 192848, z, zp 25318400, z, zp 68198400, z, zn 2589359, zp 57602176, z, zp 40974432, z, zp 24908800, z, zp 66508800, z, zp 435578, z, zp 51200, z, zp 102400, z, zn 161834, zp 29796624, z, zp 17868800, z, zp 47641600, z, zp 5734400, z, zp 14291200, z, z, zp 11468800, z, zp 28800000, z, zp 38924800, z, z, zp 77849600, z, zp 178432000] [zp 20820, zn 24626, zp 858, zp 4, zn 42, zp 11005, z, z, z, zp 7580, z, zp 7, zp 18, z, zp 544, z, z, z, zp 5405, z, zp 663, zp 44, zn 11, zp 2301, z, zp 20, z, zp 548, z, z, z, zp 3286, z, zp 162, z, zp 711, zp 114, zn 29, zp 6197, z, zn 10, z, zp 55, z, zp 607, z, z, z, zp 8774, z, zp 327, z, zn 116, z, zp 782, zp 13170, zn 304, zn 240, z, zn 291, z, zn 48, z, zn 37, z, zp 2145],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 128000, z, zp 14771200, z, zp 4454400] [zp 532, zp 240, zp 3816, z, z, zp 2074],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 153599],
      nu := [zp 37043200, zp 77977600, zp 65780787200, z, zp 421017600, z, zp 126741657600, z, zp 21140684800] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 435200, zn 7519, zp 25600, z, zp 1600, z, zp 25600, z, zp 25600, z, z, zp 435200, zn 76799, z, z, z, zn 51199, z, zn 51199, z, zp 224, zp 119695616, z, zp 56976, z, zp 65894400, z, zp 75955200, z, zp 20368, zp 56861312, z, zp 40418784, z, zp 64256000, z, zp 74009600, z, zp 429486, z, zp 25600, z, zp 25600, z, zp 1273, zp 29379888, z, zp 46003200, z, zp 53017600, z, zp 36838400, z, zp 41964800, z, z, zp 73676800, z, zp 84147200, z, zp 48793600, z, z, zp 97587200, z, zp 435200] [zp 540, zn 13, zp 540, zp 47, zn 140, zp 10933, z, z, z, zp 7531, zp 3, z, zp 5, z, zp 535, z, z, z, zp 5367, z, zp 658, zp 47, zn 93, zp 6026, z, zn 10, z, zp 612, z, z, z, zp 8532, z, zp 323, z, zp 796, zp 47, zn 93, zp 6946, z, zn 19, z, zp 162, z, zp 605, z, z, z, zp 9827, z, zp 420, z, zp 208, z, zp 807, z, z, zp 2, z, zp 2, z, zn 17, z, zn 15, z, zp 540],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 76800, z, zp 14848000, z, zp 4454400] [zp 532, zp 144, zp 3831, z, z, zp 2074],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 51199],
      nu := [zp 37043200, zp 77977600, zp 65780787200, z, zp 406937600, z, zp 126137139200, z, zp 20803174400] } }
]
private theorem onsetB3D_batch3_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch3 = true := rfl

private def onsetB3D_batch4 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 788428800, zn 860983727, zp 76800, z, zp 4800, z, zp 4454400, z, zp 12646400, z, zp 347648000, zp 941977600, zn 255999, z, z, z, zn 4966399, z, zn 14028799, z, zn 380004239, zp 242589952, z, zp 441872, z, zp 86323200, z, zp 252518400, z, zn 5472239, zp 479447552, z, zp 343918464, z, zp 172492800, z, zp 503040000, z, zp 871442, z, zp 153600, z, zp 460800, z, zn 342014, zp 248010048, z, zp 124006400, z, zp 361420800, z, zp 31718400, z, zp 90278400, z, z, zp 63436800, z, zp 180992000, z, zp 264883200, z, z, zp 529766400, z, zp 163840000] [zp 28074, zn 30667, zp 1073, zp 3, zn 159, zp 15566, z, z, z, zp 21890, z, zp 5, zp 28, z, zp 769, z, z, z, zp 15711, z, zp 942, zp 159, zn 93, zp 5545, z, zn 4, z, zp 813, z, z, z, zp 7880, z, zp 214, z, zp 1009, zp 450, zn 198, zp 16221, z, zp 1, z, zp 304, z, zp 1075, z, z, z, zp 22980, z, zp 392, z, zn 175, z, zp 1097, zp 12383, zn 213, zn 355, z, zn 432, z, zn 15, z, zp 147, z, zp 3136],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 256000, z, zp 29440000, z, zp 31334400] [zp 753, zp 340, zp 5387, z, z, zp 5571],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 153599],
      nu := [zp 308326400, zp 156006400, zp 116174899200, z, zp 841728000, z, zp 291399372800, z, zp 18481459200] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zn 60015, zp 51200, z, zp 3200, z, zp 51200, z, zp 102400, z, z, zp 870400, zn 153599, z, z, z, zn 102399, z, zn 204799, z, zn 2767, zp 239469824, z, zp 246864, z, zp 154931200, z, zp 342835200, z, zn 16047, zp 473281024, z, zp 339293568, z, zp 308736000, z, zp 682444800, z, zp 859254, z, zp 153600, z, zp 358400, z, zn 1002, zp 244541376, z, zp 221696000, z, zp 490137600, z, zp 101478400, z, zp 222630400, z, z, zp 202956800, z, zp 445696000, z, zp 493516800, z, z, zp 987033600, z, zp 870400] [zp 767, zn 77, zp 763, zp 67, zn 193, zp 15464, z, z, z, zp 21749, zp 4, z, zp 16, z, zp 760, z, z, z, zp 15601, z, zp 936, zp 67, zn 126, zp 10017, z, zn 7, z, zp 917, z, z, z, zp 14196, z, zp 248, z, zp 1046, zp 133, zn 254, zp 22166, z, zp 6, z, zp 613, z, zp 1209, z, z, z, zp 31379, z, zp 645, z, zp 86, z, zp 1302, z, zn 3, zn 0, z, zn 0, z, zp 11, z, zp 13, z, zp 767],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 153600, z, zp 29440000, z, zp 31334400] [zp 752, zp 204, zp 5394, z, z, zp 5570],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 102399],
      nu := [zp 308326400, zp 156006400, zp 116174899200, z, zp 814028800, z, zp 289208422400, z, zp 18370150400] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 16 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 1098444800, zn 1119298639, zp 3072000, z, zn 12799, z, zn 424140799, z, zp 4626176000, z, zp 1291520000, zp 1142323200, zn 4249599, z, z, z, zp 433971200, z, zn 4733798399, z, zn 1319286439, zp 8934746368, z, zp 519202448, z, zn 777727999, z, zp 11064268800, z, zn 15545951343, zp 45864548352, z, zp 32985956864, z, zn 7587327999, z, zp 86220185600, z, zp 32095778, z, zn 24422399, z, zp 416614400, z, zn 968662134, zp 23724949248, z, zn 5457100799, z, zp 62011187200, z, zp 634649600, z, zn 7137548799, z, zn 411801599, zp 1269299200, z, zn 14274662399, z, zp 81048729600, z, z, zp 162097459200, z, zp 32557619200] [zp 132553, zn 135105, zp 4339, zp 371, zn 4123, zp 378066, z, z, z, zp 856638, zn 1, zn 47, zp 21972, z, zp 5104, z, z, z, zp 616101, z, zp 3750, zn 51195, zp 6131, zn 32796, z, zp 64677, z, zp 47247, z, z, z, zn 141713, z, zn 984, z, zp 14845, zp 558407, zn 68351, zp 466953, z, zn 704742, z, zn 514274, z, zp 33127, z, z, z, zp 1610393, z, zp 3867, z, zn 11867, z, zp 5868, zp 155894, zn 10676, zn 658183, z, zn 203182, z, zn 147885, z, zp 9439, z, zp 7176],
      z2 := compactPDWitness 3 (zp 1) [zp 1126400, zp 4454400, z, zp 78438400, z, zp 2824908800] [zp 906, zp 4914, zp 7348, z, z, zp 53147],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 6143999],
      nu := [zp 29494886400, zp 5745817600, zp 31862630400, z, zp 407296000, zp 51200, zp 153600, zp 51200, zp 102400] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 737126400, zn 771919759, zp 3072000, z, zn 63999, z, zn 335769599, z, zp 4304384000, z, zp 1201664000, zp 810240000, zn 6809599, z, z, z, zp 353843200, z, zn 4537548799, z, zn 1259569607, zp 8819830016, z, zp 511354576, z, zn 641126399, z, zp 11422054400, z, zn 15046790447, zp 45274650624, z, zp 32543149568, z, zn 6358886399, z, zp 86602086400, z, zp 31646886, z, zn 20070399, z, zp 439756800, z, zn 936949826, zp 23393131776, z, zn 4571391999, z, zp 62250700800, z, zp 453760000, z, zn 6087897599, z, zn 411801599, zp 907520000, z, zn 12175359999, z, zp 82834124800, z, z, zp 165668249600, z, zp 31256678400] [zp 108579, zn 113748, zp 4499, zp 453, zn 12771, zp 375432, z, z, z, zp 851111, zn 8, zn 237, zp 21785, z, zp 5196, z, z, z, zp 611777, z, zp 3712, zn 49478, zp 7411, zn 27010, z, zp 51695, z, zp 36747, z, z, z, zn 119539, z, zn 2725, z, zp 14773, zp 634289, zn 100234, zp 482605, z, zn 672667, z, zn 475413, z, zp 39531, z, z, z, zp 1628029, z, zp 5301, z, zn 11909, z, zp 6165, zp 177076, zn 2421, zn 641552, z, zn 195175, z, zn 137399, z, zp 11307, z, zp 7035],
      z2 := compactPDWitness 3 (zp 1) [zp 1484800, zp 7065600, z, zp 79769600, z, zp 2825676800] [zp 1089, zp 6486, zp 6115, z, z, zp 53154],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 6143999],
      nu := [zp 29494886400, zp 5745817600, zp 31862630400, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 16, cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 4554086400, zn 4704951599, zp 1561600, z, zn 107199, z, zn 1018572799, z, zp 13002291200, z, zp 3858329600, zp 4862617600, zn 4915199, z, z, z, zp 1053235200, z, zn 13451007999, z, zn 3984788039, zp 10167361280, z, zp 590224880, z, zp 579481600, z, zp 11153100800, z, zn 17835085583, zp 45268941056, z, zp 32557452992, z, zn 4637849599, z, zp 83408128000, z, zp 36523630, z, zp 49100800, z, zp 450457600, z, zn 1096369024, zp 23416851744, z, zn 3344844799, z, zp 59996160000, z, zp 431257600, z, zn 4436518399, z, zn 2549401599, zp 862515200, z, zn 8872601599, z, zp 76980300800, z, z, zp 153960601600, z, zp 37204121600] [zp 67482, zn 69721, zp 1098, zp 23, zn 3007, zp 100787, z, z, z, zp 212764, zn 1, zn 100, zp 5853, z, zp 1402, z, z, z, zp 153021, z, zp 1035, zn 15093, zp 777, zp 5776, z, zp 10948, z, zp 7022, z, z, z, zn 21797, z, zn 8967, z, zp 17511, zp 192678, zn 15606, zp 110150, z, zn 139499, z, zn 89017, z, zp 9693, z, z, z, zp 392021, z, zp 8307, z, zn 14436, z, zp 1498, zp 57176, zp 1468, zn 176926, z, zn 43195, z, zn 27433, z, zp 2783, z, zp 1735],
      z2 := compactPDWitness 3 (zp 1) [zp 1126400, zp 5120000, z, zp 90470400, z, zp 2788505600] [zp 914, zp 5605, zp 7666, z, z, zp 52804],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 3123199],
      nu := [zp 29111859200, zp 6538496000, zp 32078796800, z, zp 653158400, z, z, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 3594393600, zn 3779838959, zp 2688000, z, zn 87999, z, zn 916428799, z, zp 12213760000, z, zp 3618406400, zp 3976601600, zn 6041599, z, z, z, zp 964659200, z, zn 12863283199, z, zn 3804344807, zp 10036591360, z, zp 582819760, z, zp 615475200, z, zp 11445811200, z, zn 17403513935, zp 44686703872, z, zp 32119955904, z, zn 4303871999, z, zp 83872665600, z, zp 36012810, z, zp 48998400, z, zp 485529600, z, zn 1066209044, zp 23089343328, z, zn 3111782399, z, zp 60303155200, z, zp 405657600, z, zn 4212723199, z, zn 2549401599, zp 811315200, z, zn 8425011199, z, zp 78864435200, z, z, zp 157728870400, z, zp 36170496000] [zp 239803, zn 252195, zp 4278, zp 179, zn 12023, zp 400545, z, z, z, zp 845566, zn 5, zn 345, zp 23271, z, zp 5473, z, z, z, zp 607781, z, zp 5202, zn 61144, zp 3262, zp 24711, z, zp 38315, z, zp 25649, z, z, z, zn 81438, z, zn 56042, z, zp 56599, zp 814918, zn 68639, zp 454784, z, zn 517725, z, zn 341248, z, zp 41271, z, z, z, zp 1587058, z, zp 51317, z, zn 47282, z, zp 6050, zp 241425, zp 3929, zn 695183, z, zn 160629, z, zn 105584, z, zp 11953, z, zp 6962],
      z2 := compactPDWitness 3 (zp 1) [zp 1331200, zp 6297600, z, zp 88934400, z, zp 2790144000] [zp 1011, zp 6227, zp 7061, z, z, zp 52819],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 5375999],
      nu := [zp 29111859200, zp 6538496000, zp 32078796800, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 10649600, zn 10940495, zp 102400, z, zp 6400, z, zp 870400, z, zp 3686400, z, zp 5324800, zp 13004800, zn 358399, z, z, z, zn 1075199, z, zn 4454399, z, zn 5922639, zp 243386112, z, zp 568432, z, zp 133171200, z, zp 330086400, z, zn 7109007, zp 701416960, z, zp 503560320, z, zp 320972800, z, zp 799027200, z, zp 874302, z, zp 256000, z, zp 512000, z, zn 431064, zp 362831040, z, zp 230758400, z, zp 574361600, z, zp 74265600, z, zp 182566400, z, zn 1843199, zp 148531200, z, zp 365568000, z, zp 456320000, z, z, zp 912640000, z, zp 16230400] [zp 3219, zn 3397, zp 1083, zp 32, zn 230, zp 15590, z, z, z, zp 26479, zp 2, zp 6, zp 37, z, zp 767, z, z, z, zp 19017, z, zp 940, zp 270, zn 144, zp 8539, z, zn 72, z, zp 980, z, z, z, zp 12122, z, zp 247, z, zp 1116, zp 1145, zn 519, zp 21163, z, zn 339, z, zp 1467, z, zp 2077, z, z, z, zp 30176, z, zp 523, z, zn 312, z, zp 1180, zp 1654, zn 278, zn 463, z, zn 541, z, zp 1621, z, zp 2507, z, zp 1926],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 358400, z, zp 29286400, z, zp 45004800] [zp 753, zp 476, zp 5363, z, z, zp 6686],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 204799],
      nu := [zp 451072000, zp 156518400, zp 106432870400, z, zp 841676800, z, zp 268304742400, z, zp 52871987200] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zn 46991, zp 128000, z, zp 8000, z, zp 102400, z, zp 256000, z, z, zp 870400, zn 307199, z, z, z, zn 255999, z, zn 563199, z, zn 28047, zp 240255744, z, zp 347184, z, zp 179353600, z, zp 406528000, z, zn 1728719, zp 692395520, z, zp 496794240, z, zp 430796800, z, zp 978995200, z, zp 862074, z, zp 256000, z, zp 512000, z, zn 92492, zp 357756480, z, zp 309350400, z, zp 703436800, z, zp 135321600, z, zp 304038400, z, zn 1843199, zp 270643200, z, zp 608512000, z, zp 694041600, z, z, zp 1388083200, z, zp 3942400] [zp 765, zn 60, zp 763, zp 167, zn 388, zp 15485, z, z, z, zp 26308, zp 10, zp 1, zp 22, z, zp 759, z, z, z, zp 18884, z, zp 935, zp 134, zn 324, zp 11573, z, zn 4, z, zp 993, z, z, z, zp 16375, z, zp 135, z, zp 1482, zp 335, zn 711, zp 26231, z, zn 100, z, zp 199, z, zp 2239, z, z, z, zp 37213, z, zp 768, z, zn 645, z, zp 1413, z, zn 36, zn 112, z, zn 117, z, zn 556, z, zp 1351, z, zp 1222],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 307200, z, zp 29337600, z, zp 45004800] [zp 753, zp 408, zp 5373, z, z, zp 6686],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 255999],
      nu := [zp 451072000, zp 156518400, zp 106432870400, z, zp 813772800, z, zp 264739840000, z, zp 50489036800] } }
]
private theorem onsetB3D_batch4_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch4 = true := rfl

private def onsetB3D_batch5 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 10548224000, zn 11151204639, zp 2124800, z, zn 71999, z, zn 1291980799, z, zp 22961100800, z, zp 7696844800, zp 11790489600, zn 4812799, z, z, z, zp 1365555200, z, zn 24282931199, z, zn 8134719839, zp 12171296000, z, zp 714933200, z, zp 3243827200, z, zp 11259750400, z, zn 21648152111, zp 43564521728, z, zp 31328418496, z, zp 659404800, z, zp 77444198400, z, zp 43722250, z, zp 195635200, z, zp 571545600, z, zn 1303431074, zp 22535184672, z, zp 374169600, z, zp 55781120000, z, zp 1053286400, z, zn 334246399, z, zn 6897868799, zp 2106572800, z, zn 668057599, z, zp 69645696000, z, z, zp 139291392000, z, zp 45282713600] [zp 410812, zn 434307, zp 4402, zp 83, zn 9328, zp 441190, z, z, z, zp 834882, zn 2, zn 276, zp 25922, z, zp 4778, z, z, z, zp 600390, z, zp 9491, zn 50318, zn 1158, zp 117624, z, zp 16889, z, zp 13924, z, z, z, zp 12637, z, zn 168636, z, zp 71430, zp 894271, zn 31256, zp 407512, z, zn 298168, z, zn 235767, z, zp 55425, z, z, z, zp 1484171, z, zp 149265, z, zn 59819, z, zp 6024, zp 299771, zp 8492, zn 784957, z, zn 105548, z, zn 83263, z, zp 17443, z, zp 6860],
      z2 := compactPDWitness 3 (zp 1) [zp 1126400, zp 5017600, z, zp 91545600, z, zp 2689945600] [zp 911, zp 5510, zp 7803, z, z, zp 51862],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 4249599],
      nu := [zp 28015769600, zp 7827200000, zp 32743526400, z, zp 1070745600, z, z, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 9388288000, zn 9929463199, zp 2099200, z, zn 73599, z, zn 1565695999, z, zp 22780518400, z, zp 7345715200, zp 10503628800, zn 4761599, z, z, z, zp 1655654400, z, zn 24101017599, z, zn 7766355167, zp 12014752000, z, zp 708707600, z, zp 3120896000, z, zp 11055052800, z, zn 21352866287, zp 43004206336, z, zp 30907362752, z, zn 366438399, z, zp 77561395200, z, zp 43110750, z, zp 187494400, z, zp 602828800, z, zn 1276353374, zp 22220007264, z, zn 372377599, z, zp 55840972800, z, zp 1098188800, z, zn 1296447999, z, zn 6897868799, zp 2196377600, z, zn 2592460799, z, zp 70796774400, z, z, zp 141593548800, z, zp 44322099200] [zp 387567, zn 409919, zp 4363, zp 87, zn 9319, zp 438343, z, z, z, zp 829495, zn 2, zn 285, zp 25863, z, zp 4031, z, z, z, zp 596167, z, zp 10024, zn 64636, zn 1262, zp 113902, z, zp 13288, z, zp 15384, z, z, z, zn 7067, z, zn 174006, z, zp 69347, zp 940453, zn 24254, zp 402820, z, zn 192708, z, zn 214968, z, zp 45734, z, z, z, zp 1496069, z, zp 154503, z, zn 57972, z, zp 6176, zp 303255, zp 11114, zn 779226, z, zn 65691, z, zn 72930, z, zp 13632, z, zp 6903],
      z2 := compactPDWitness 3 (zp 1) [zp 1177600, zp 4966400, z, zp 84428800, z, zp 2691584000] [zp 932, zp 5328, zp 7465, z, z, zp 51878],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 4198399],
      nu := [zp 28015769600, zp 7827200000, zp 32743526400, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zp 13760, zp 153600, z, zp 9600, z, zp 153600, z, zp 153600, z, z, zp 870400, zn 460799, z, z, z, zn 409599, z, zn 460799, z, zn 4159, zp 242589952, z, zp 416272, z, zp 219392000, z, zp 236544000, z, zn 7432687, zp 369657088, z, zp 264903616, z, zp 382617600, z, zp 415897600, z, zp 871442, z, zp 409600, z, zp 204800, z, zn 410814, zp 191217312, z, zp 274483200, z, zp 299161600, z, zp 200089600, z, zp 214310400, z, zn 7475199, zp 400179200, z, zp 429056000, z, zp 236262400, z, z, zp 472524800, z, zp 14489600] [zp 758, zp 18, zp 758, zp 203, zn 612, zp 15552, z, z, z, zp 19219, zp 13, z, zp 27, z, zp 759, z, z, z, zp 13784, z, zp 967, zp 203, zn 544, zp 14082, z, zp 43, z, zp 1067, z, z, z, zp 19909, z, zp 75, z, zp 1879, zp 203, zn 612, zp 15183, z, zn 265, z, zp 128, z, zp 2225, z, z, z, zp 21640, z, zp 913, z, zn 976, z, zp 1465, z, zn 4, zn 477, z, zn 524, z, zn 676, z, zp 3238, z, zp 1658],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 460800, z, zp 29491200, z, zp 24678400] [zp 754, zp 611, zp 5368, z, z, zp 4937],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 307199],
      nu := [zp 237721600, zp 156006400, zp 109656780800, z, zp 839526400, z, zp 212873779200, z, zp 108971417600] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 2059622400, zn 2572884799, zp 76800, z, zp 4800, z, zn 9215999, z, zp 1331200, z, zp 1541785600, zp 3216281600, zn 307199, z, z, z, zp 11417600, z, zn 1843199, z, zn 1926838591, zp 239469824, z, zp 170064, z, zp 129740800, z, zp 220108800, z, zn 1076399, zp 364902656, z, zp 261388992, z, zp 227123200, z, zp 384819200, z, zp 859254, z, zp 102400, z, zp 153600, z, zn 4202, zp 188542944, z, zp 163072000, z, zp 276326400, z, zp 71449600, z, zp 119692800, z, zn 7475199, zp 142899200, z, zp 239820800, z, zp 203929600, z, z, zp 407859200, z, zp 1155532800] [zp 45380, zn 56696, zp 1221, zp 2, zn 172, zp 15465, z, z, z, zp 19095, z, zp 5, zp 11, z, zp 756, z, z, z, zp 13689, z, zp 932, zn 202, zn 78, zp 8389, z, zp 13, z, zp 863, z, z, z, zp 11894, z, zp 268, z, zp 1031, zp 29, zn 146, zp 14231, z, zn 3, z, zp 352, z, zp 980, z, z, z, zp 20153, z, zp 486, z, zn 17, z, zp 1092, zp 33975, zn 464, zn 78, z, zn 5, z, zp 54, z, zp 34, z, zp 844],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 307200, z, zp 29593600, z, zp 24576000] [zp 753, zp 408, zp 5397, z, z, zp 4927],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 153599],
      nu := [zp 237721600, zp 156006400, zp 109656780800, z, zp 813926400, z, zp 204943718400, z, zp 100183193600] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 12243916800, zn 13536724255, zp 793600, z, zn 52799, z, zp 1915392000, z, zp 15487206400, z, zp 8221670400, zp 14966963200, zn 1868799, z, z, z, zn 2118220799, z, zn 17124044799, z, zn 9088414559, zp 6991638272, z, zp 414961392, z, zp 3646899200, z, zp 5946547200, z, zn 12349351951, zp 22086911488, z, zp 15879142016, z, zp 8288588800, z, zp 32747878400, z, zp 25115662, z, zp 216038400, z, zp 349644800, z, zn 734869264, zp 11425182912, z, zp 5854617600, z, zp 23640345600, z, zp 2205094400, z, zp 5546681600, z, zn 5142988799, zp 4410188800, z, zp 11093580800, z, zp 24828518400, z, z, zp 49657036800, z, zp 27395609600] [zp 442606, zn 489345, zp 3133, zp 29, zn 5061, zp 334422, z, z, z, zp 594465, zn 1, zn 297, zp 19849, z, zp 2352, z, z, z, zp 427387, z, zp 11889, zp 69240, zn 2871, zp 174432, z, zn 2705, z, zp 6560, z, z, z, zp 223087, z, zn 140509, z, zp 32400, zp 559855, zn 7057, zp 284350, z, zn 21559, z, zp 46354, z, zp 17277, z, z, z, zp 881408, z, zp 129823, z, zn 27532, z, zp 4248, zp 297209, zp 7496, zn 590750, z, zn 12512, z, zp 25392, z, zp 11109, z, zp 5195],
      z2 := compactPDWitness 3 (zp 1) [zp 512000, zp 1971200, z, zp 44032000, z, zp 1372083200] [zp 603, zp 3267, zp 5763, z, z, zp 37040],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 1587199],
      nu := [zp 14203801600, zp 4496230400, zp 18291148800, z, zp 1058892800, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 11808947200, zn 12983310751, zn 10828799, z, zp 603200, z, zp 1602099200, z, zp 15545676800, z, zp 7869593600, zp 14275456000, zp 25267200, z, z, z, zn 1754931199, z, zn 17082214399, z, zn 8676863711, zp 6901713664, z, zp 407997104, z, zp 3450393600, z, zp 5746227200, z, zn 12425249615, zp 21802835456, z, zp 15666315392, z, zp 7446425600, z, zp 32837606400, z, zp 24764394, z, zp 204364800, z, zp 343321600, z, zn 733184132, zp 11265390144, z, zp 5248307200, z, zp 23689420800, z, zp 1944524800, z, zp 4992249600, z, zn 5142988799, zp 3889049600, z, zp 9984716800, z, zp 25292262400, z, z, zp 50584524800, z, zp 27591244800] [zp 434673, zn 477905, zp 3306, zn 398, zp 64664, zp 325950, z, z, z, zp 590629, zp 22, zp 3210, zp 19391, z, zp 2769, z, z, z, zp 424396, z, zp 11472, zp 58972, zp 31520, zp 163189, z, zp 1083, z, zp 2646, z, z, z, zp 201722, z, zn 142700, z, zp 34167, zp 572225, zp 46637, zp 273514, z, zp 9790, z, zp 5872, z, zp 10839, z, z, z, zp 889562, z, zp 131064, z, zn 28848, z, zp 4343, zp 289674, zn 118859, zn 585986, z, zp 2468, z, zp 35, z, zp 3324, z, zp 4613],
      z2 := compactPDWitness 3 (zp 1) [zp 15641600, zn 26547199, z, zp 46720000, z, zp 1371622400] [zp 3936, zn 6743, zp 1044, z, z, zp 37033],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 21657600],
      nu := [zp 14203801600, zp 4496230400, zp 18291148800, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 702816000, zn 1033534549, zn 952799, z, zp 62050, z, zp 396668800, z, zp 501939200, z, zp 831540800, zp 1519966400, zp 2960000, z, z, z, zn 582095999, z, zn 737404799, z, zn 1225753259, zp 663042048, z, zp 39513728, z, zp 532508800, z, zp 321216000, z, zn 1224378111, zp 1157221048, z, zp 832272586, z, zp 1228838400, z, zp 1091518400, z, zp 2381808, z, zp 31804800, z, zp 19228800, z, zn 72828359, zp 598610727, z, zp 883800000, z, zp 785038400, z, zp 652472000, z, zp 542101200, z, zn 514124799, zp 1304944000, z, zp 1159096000, z, zp 514799200, z, z, zp 1029598400, z, zp 3240782400] [zp 424168, zn 623772, zp 3968, zn 574, zp 100577, zp 399525, z, z, z, zp 544285, zp 37, zp 5888, zp 23837, z, zp 2146, z, z, z, zp 391453, z, zp 2645, zp 239403, zp 79844, zp 321455, z, zp 247, z, zp 2847, z, z, z, zp 577974, z, zp 1302, z, zp 2792, zp 302937, zp 47572, zp 194283, z, zp 36, z, zp 762, z, zp 2395, z, z, z, zp 513387, z, zp 1265, z, zp 1013, z, zp 2540, zp 501863, zn 187457, zn 736619, z, zn 261, z, zn 2077, z, zn 570, z, zp 4137],
      z2 := compactPDWitness 3 (zp 1) [zp 2510400, zn 3081599, z, zp 3852800, z, zp 71286400] [zp 1581, zn 1948, zp 214, z, z, zp 8443],
      z3 := compactPDWitness 2 (zp 1) [zp 74907200, z, zp 27200] [zp 8654, z, zp 133],
      mu := [z, z, zp 1905600],
      nu := [zp 744193600, zp 426393600, zp 1233462400, z, z, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 700318400, zn 1016474669, zn 1847999, z, zp 108500, z, zp 286697600, z, zp 470304000, z, zp 801572800, zp 1475566400, zp 6404800, z, z, z, zn 413561599, z, zn 681073599, z, zn 1170247451, zp 654514176, z, zp 38658336, z, zp 466524800, z, zp 297428800, z, zn 1181894399, zp 1142337176, z, zp 821100082, z, zp 1015142400, z, zp 1016539200, z, zp 2348496, z, zp 27691200, z, zp 17790400, z, zn 69530471, zp 590238549, z, zp 729691200, z, zp 730694400, z, zp 451080000, z, zp 405874000, z, zn 514124799, zp 902160000, z, zp 903371200, z, zp 452321600, z, z, zp 904643200, z, zp 3044240000] [zp 423414, zn 614569, zp 6788, zn 1116, zp 140393, zp 384502, z, z, z, zp 540774, zp 66, zp 5939, zp 23570, z, zp 2844, z, z, z, zp 388705, z, zp 2617, zp 173340, zp 96925, zp 275724, z, zp 1075, z, zp 2847, z, z, z, zp 480564, z, zp 1142, z, zp 2706, zp 284350, zp 58692, zp 177423, z, zp 1834, z, zp 1395, z, zp 2822, z, z, z, zp 481226, z, zp 1062, z, zp 741, z, zp 2583, zp 484639, zn 256179, zn 691953, z, zn 216, z, zn 1629, z, zn 80, z, zp 4253],
      z2 := compactPDWitness 3 (zp 1) [zp 9854400, zn 6628799, z, zp 4497600, z, zp 71305600] [zp 3138, zn 2112, zp 158, z, z, zp 8444],
      z3 := compactPDWitness 2 (zp 1) [zp 91636800, z, zp 27200] [zp 9572, z, zp 133],
      mu := [z, z, zp 3696000],
      nu := [zp 744193600, zp 426393600, zp 1233462400, z, z, z, z, z, z] } }
]
private theorem onsetB3D_batch5_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch5 = true := rfl

private def onsetB3D_batch6 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 2073292800, zn 2628037003, zn 1251199, z, zp 85000, z, zp 777747200, z, zp 1463289600, z, zp 1825475200, zp 3331353600, zp 3417600, z, z, z, zn 984531199, z, zn 1853782399, z, zn 2317348679, zp 1184128768, z, zp 70520048, z, zp 866307200, z, zp 697283200, z, zn 2186228847, zp 2318054672, z, zp 1665069004, z, zp 2020540800, z, zp 2542230400, z, zp 4253678, z, zp 51654400, z, zp 41641600, z, zn 130064384, zp 1199090178, z, zp 1434896000, z, zp 1843475200, z, zp 926320000, z, zp 1060010400, z, zn 914771199, zp 1852640000, z, zp 2120048000, z, zp 1444499200, z, z, zp 2888998400, z, zp 5639865600] [zp 728532, zn 923469, zp 4925, zn 439, zp 95209, zp 542280, z, z, z, zp 770336, zp 30, zp 5601, zp 32308, z, zp 3034, z, z, z, zp 553340, z, zp 27881, zp 273294, zp 68811, zp 397107, z, zp 91, z, zp 3806, z, z, z, zp 671471, z, zn 151302, z, zp 22475, zp 514188, zp 54622, zp 320001, z, zp 139, z, zp 1282, z, zp 3499, z, z, z, zp 844841, z, zp 159447, z, zn 19090, z, zp 5971, zp 641457, zn 177623, zn 1000370, z, zn 315, z, zn 2712, z, zn 1120, z, zp 5704],
      z2 := compactPDWitness 3 (zp 1) [zp 1907200, zn 3580799, z, zp 6976000, z, zp 146944000] [zp 1374, zn 2605, zp 407, z, z, zp 12121],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 2502400],
      nu := [zp 1490710400, zp 761497600, zp 2331923200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 2065395200, zn 2588995067, zn 3012799, z, zp 157300, z, zp 616982400, z, zp 1386985600, z, zp 1758140800, zp 3245580800, zp 8448000, z, z, z, zn 770323199, z, zn 1736239999, z, zn 2212412135, zp 1168898816, z, zp 68972976, z, zp 797692800, z, zp 652825600, z, zn 2110288943, zp 2288240464, z, zp 1643549948, z, zp 1756214400, z, zp 2387980800, z, zp 4194186, z, zp 47257600, z, zp 38928000, z, zn 124174676, zp 1182319686, z, zp 1247452800, z, zp 1728796800, z, zp 730100800, z, zp 861980000, z, zn 914771199, zp 1460201600, z, zp 1723987200, z, zp 1298848000, z, z, zp 2597696000, z, zp 5297526400] [zp 727143, zn 911488, zp 7195, zn 1060, zp 166217, zp 521157, z, z, z, zp 765366, zp 55, zp 7016, zp 31643, z, zp 4322, z, z, z, zp 549735, z, zp 21454, zp 217217, zp 109503, zp 357356, z, zp 2274, z, zp 4338, z, z, z, zp 587420, z, zn 166750, z, zp 30652, zp 488306, zp 84551, zp 294705, z, zp 4620, z, zp 3453, z, zp 4948, z, z, z, zp 798733, z, zp 162216, z, zn 26132, z, zp 5853, zp 618976, zn 304042, zn 938374, z, zp 731, z, zn 1734, z, zp 721, z, zp 6120],
      z2 := compactPDWitness 3 (zp 1) [zp 9580800, zn 8793599, z, zp 8166400, z, zp 145260800] [zp 3092, zn 2843, zp 249, z, z, zp 12052],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 6025600],
      nu := [zp 1490710400, zp 761497600, zp 2331923200, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 3342515200, zn 6863369631, zn 34687999, z, zp 2235200, z, zp 4053196800, z, zp 3808435200, z, zp 6631142400, zp 14095564800, zp 148121600, z, z, z, zn 8269721599, z, zn 7801420799, z, zn 13768314559, zp 15127756544, z, zp 903039984, z, zp 10585420800, z, zp 3822848000, z, zn 29663553583, zp 16821188864, z, zp 12097747648, z, zp 20409728000, z, zp 13385932800, z, zp 54342574, z, zp 637158400, z, zp 233139200, z, zn 1762333474, zp 8701314336, z, zp 14678988800, z, zp 9627366400, z, zp 12382438400, z, zp 7332307200, z, zn 12749721599, zp 24764876800, z, zp 16242022400, z, zp 5326451200, z, z, zp 10652902400, z, zp 71057356800] [zp 231253, zn 474864, zp 5498, zn 2399, zp 223770, zp 438136, z, z, z, zp 518784, zp 155, zp 13357, zp 26156, z, zp 2146, z, z, z, zp 373111, z, zp 2639, zp 280434, zp 155067, zp 308901, z, zp 79, z, zp 2883, z, z, z, zp 629464, z, zp 1519, z, zp 2978, zp 263499, zp 55238, zp 112835, z, zp 128, z, zp 790, z, zp 2325, z, z, z, zp 412840, z, zp 988, z, zp 954, z, zp 2264, zp 458797, zn 441320, zn 855353, z, zn 216, z, zn 1407, z, zp 263, z, zp 4838],
      z2 := compactPDWitness 3 (zp 1) [zp 275840000, zn 152524799, z, zp 84889600, z, zp 1036288000] [zp 16604, zn 9185, zp 599, z, z, zp 32189],
      z3 := compactPDWitness 2 (zp 1) [zp 1577625600, z, zp 435200] [zp 39717, z, zp 532],
      mu := [z, z, zp 69376000],
      nu := [zp 10817484800, zp 9728460800, zp 20782361600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 3590835200, zn 7043912223, zn 40652799, z, zp 2886400, z, zp 2487987200, z, zp 3438259200, z, zp 6561638400, zp 13828454400, zp 220339200, z, z, z, zn 4799231999, z, zn 6719513599, z, zn 13144830911, zp 14933187328, z, zp 882687408, z, zp 9013478400, z, zp 3246489600, z, zn 28641700335, zp 16604839168, z, zp 11935331776, z, zp 15463500800, z, zp 11552819200, z, zp 53582538, z, zp 537676800, z, zp 198784000, z, zn 1682530494, zp 8579617632, z, zp 11115238400, z, zp 8304230400, z, zp 7200729600, z, zp 4374124800, z, zn 12749721599, zp 14401459200, z, zp 10758963200, z, zp 4019276800, z, z, zp 8038553600, z, zp 66646246400] [zp 239690, zn 470201, zp 12752, zn 2713, zp 176396, zp 455857, z, z, z, zp 515437, zp 193, zp 7104, zp 28233, z, zp 2719, z, z, z, zp 370492, z, zp 2671, zp 166081, zp 102244, zp 277787, z, zp 600, z, zp 2667, z, z, z, zp 480012, z, zp 1131, z, zp 2823, zp 229514, zp 31832, zp 102996, z, zp 828, z, zp 752, z, zp 2564, z, z, z, zp 358618, z, zp 897, z, zp 418, z, zp 2540, zp 438009, zn 342237, zn 870248, z, zn 1296, z, zn 1726, z, zn 152, z, zp 4593],
      z2 := compactPDWitness 3 (zp 1) [zp 505907200, zn 225766399, z, zp 101273600, z, zp 1036595200] [zp 22489, zn 10038, zp 583, z, z, zp 32194],
      z3 := compactPDWitness 2 (zp 1) [zp 2010931200, z, zp 435200] [zp 44842, z, zp 532],
      mu := [z, z, zp 81305600],
      nu := [zp 10817484800, zp 9728460800, zp 20782361600, zp 25600, z, z, zp 51200, z, zp 25600] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 430924800, zn 509470079, zp 25600, z, zp 1600, z, zp 947200, z, zp 2457600, z, zp 272512000, zp 603417600, zn 127999, z, z, z, zn 1151999, z, zn 2969599, z, zn 322531199, zp 121255168, z, zp 192848, z, zp 25318400, z, zp 68198400, z, zn 2717199, zp 57602176, z, zp 40974432, z, zp 24908800, z, zp 66508800, z, zp 435578, z, zp 51200, z, zp 102400, z, zn 169824, zp 29796624, z, zp 17868800, z, zp 47641600, z, zp 5747200, z, zp 14304000, z, z, zp 11494400, z, zp 28825600, z, zp 38924800, z, z, zp 77849600, z, zp 177792000] [zp 20755, zn 24546, zp 860, zp 1, zn 113, zp 11004, z, z, z, zp 7580, z, zp 2, zp 18, z, zp 540, z, z, z, zp 5406, z, zp 658, zp 46, zn 36, zp 2300, z, zp 20, z, zp 555, z, z, z, zp 3286, z, zp 161, z, zp 725, zp 118, zn 72, zp 6197, z, zn 10, z, zp 75, z, zp 598, z, z, z, zp 8774, z, zp 324, z, zn 80, z, zp 780, zp 13130, zn 278, zn 250, z, zn 306, z, zn 45, z, zn 29, z, zp 2240],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 128000, z, zp 14771200, z, zp 4454400] [zp 532, zp 240, zp 3816, z, z, zp 2074],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 51199],
      nu := [zp 37043200, zp 77977600, zp 65772544000, z, zp 446592000, z, zp 126732185600, z, zp 21142092800] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 435200, zn 1919, zp 25600, z, zn 23999, z, zp 25600, z, zp 25600, z, z, zp 435200, zn 76799, z, z, z, zn 51199, z, zn 51199, z, zn 1919, zp 119695616, z, zp 44176, z, zp 65920000, z, zp 75929600, z, zp 16560, zp 56861312, z, zp 40418784, z, zp 64256000, z, zp 73984000, z, zp 429486, z, zp 25600, z, zp 25600, z, zp 1035, zp 29379888, z, zp 46003200, z, zp 53017600, z, zp 36851200, z, zp 41952000, z, z, zp 73702400, z, zp 84121600, z, zp 48768000, z, z, zp 97536000, z, zp 435200] [zp 543, zn 3, zp 543, zp 47, zn 140, zp 10933, z, z, z, zp 7531, zn 43, z, zp 4, z, zp 536, z, z, z, zp 5367, z, zp 661, zp 47, zn 93, zp 6028, z, zp 4, z, zp 603, z, z, z, zp 8532, z, zp 325, z, zp 815, zp 47, zn 93, zp 6944, z, zn 2, z, zp 142, z, zp 620, z, z, z, zp 9823, z, zp 450, z, zp 200, z, zp 808, z, zn 3, zp 1, z, zp 2, z, zn 14, z, zn 12, z, zp 543],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 102400, z, zp 14873600, z, zp 4454400] [zp 532, zp 192, zp 3832, z, z, zp 2074],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 51199],
      nu := [zp 37043200, zp 77977600, zp 65772544000, z, zp 431590400, z, zp 126121369600, z, zp 20800563200] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 778393600, zn 849826911, zp 51200, z, zp 3200, z, zp 4505600, z, zp 13260800, z, zp 343142400, zp 929689600, zn 255999, z, z, z, zn 4966399, z, zn 14694399, z, zn 374998559, zp 242589952, z, zp 416272, z, zp 86169600, z, zp 252569600, z, zn 5761999, zp 479288320, z, zp 343799040, z, zp 172083200, z, zp 502988800, z, zp 871442, z, zp 153600, z, zp 409600, z, zn 360124, zp 247927680, z, zp 123699200, z, zp 361420800, z, zp 31590400, z, zp 90099200, z, z, zp 63180800, z, zp 180633600, z, zp 264960000, z, z, zp 529920000, z, zp 162713600] [zp 27894, zn 30465, zp 1111, zp 2, zn 179, zp 15565, z, z, z, zp 21886, z, zp 3, zp 27, z, zp 761, z, z, z, zp 15709, z, zp 936, zp 162, zn 40, zp 5536, z, zp 7, z, zp 792, z, z, z, zp 7863, z, zp 200, z, zp 1014, zp 475, zn 189, zp 16225, z, zn 31, z, zp 254, z, zp 1050, z, z, z, zp 22982, z, zp 429, z, zn 151, z, zp 1113, zp 12301, zn 202, zn 373, z, zn 460, z, zp 99, z, zp 135, z, zp 3267],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 256000, z, zp 29491200, z, zp 31334400] [zp 753, zp 340, zp 5392, z, z, zp 5571],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 102399],
      nu := [zp 308224000, zp 156006400, zp 116160204800, z, zp 892825600, z, zp 291384320000, z, zp 18489036800] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zn 1503, zp 51200, z, zp 3200, z, zp 51200, z, zp 102400, z, z, zp 870400, zn 153599, z, z, z, zn 102399, z, zn 204799, z, zp 7008, zp 239469824, z, zp 221264, z, zp 154880000, z, zp 342835200, z, zn 31759, zp 473123840, z, zp 339175680, z, zp 308531200, z, zp 682291200, z, zp 859254, z, zp 153600, z, zp 307200, z, zn 1984, zp 244460160, z, zp 221542400, z, zp 490035200, z, zp 101376000, z, zp 222528000, z, z, zp 202752000, z, zp 445491200, z, zp 493465600, z, z, zp 986931200, z, zp 870400] [zp 761, zn 1, zp 761, zp 67, zn 201, zp 15464, z, z, z, zp 21745, zp 4, z, zp 14, z, zp 754, z, z, z, zp 15598, z, zp 933, zp 67, zn 133, zp 10014, z, zp 14, z, zp 890, z, z, z, zp 14189, z, zp 241, z, zp 1040, zp 135, zn 268, zp 22166, z, zn 12, z, zp 590, z, zp 1188, z, z, z, zp 31377, z, zp 654, z, zp 123, z, zp 1289, z, zp 9, zn 1, z, zn 2, z, zp 23, z, zp 27, z, zp 760],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 153600, z, zp 29491200, z, zp 31334400] [zp 752, zp 204, zp 5399, z, z, zp 5570],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 102399],
      nu := [zp 308224000, zp 156006400, zp 116160204800, z, zp 863334400, z, zp 289171865600, z, zp 18367846400] } }
]
private theorem onsetB3D_batch6_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch6 = true := rfl

private def onsetB3D_batch7 : List CellPairCert := [
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 7) 8, mHi := qmk (zp 15) 16, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 140800, zn 30386, zp 12800, z, zp 800, z, z, z, zp 89600, z, zp 32000, zp 140800, zn 31999, z, z, z, zn 12799, z, zn 115199, z, zn 8289, zp 238529536, z, zp 13048896, z, zp 168083200, z, zp 33856000, z, zn 457778559, zp 118418848, z, zp 84910136, z, zp 121920000, z, zp 119174400, z, zp 856856, z, zp 9427200, z, zp 70400, z, zn 26232499, zp 61256052, z, zp 82649600, z, zp 89760000, z, zp 120208000, z, zp 11411200, z, zn 330943999, zp 240416000, z, zp 22886400, z, zp 103625600, z, z, zp 207251200, z, zp 921971200] [zp 1281, zn 378, zp 1224, zp 160, zn 368, zp 61771, z, z, z, zp 43521, zp 10, zp 3, zp 3380, z, zp 1294, z, z, z, zp 31216, z, zp 2245, z, zn 166, zp 43536, z, zp 2850, z, zp 4382, z, z, z, zp 44822, z, zn 34205, z, zp 25826, zp 1119, zn 1158, zp 8760, z, zn 22009, z, zn 31095, z, zp 11253, z, z, z, zp 43813, z, zp 30509, z, zn 21451, z, zp 2194, zp 400, zp 15, zn 118574, z, zn 14642, z, zn 20797, z, zp 6149, z, zp 2459],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 32000, z, zp 3718400, z, zp 7808000] [zp 266, zp 120, zp 1915, z, z, zp 2787],
      z3 := compactPDWitness 2 (zp 1) [zp 121600, z, zp 115200] [zp 285, z, zp 274],
      mu := [z, z, zn 25599],
      nu := [zp 76153600, zp 153395200, zp 13006291200, zp 12800, zp 49785600, zp 19200, zp 36529856000, zp 12800, zp 2154163200] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 1) [zp 115200, zn 4318, zp 28800, z, zn 4599, z, zn 6399, z, zp 307200, z, zp 70400, zp 115200, zn 63999, z, z, z, zn 19199, z, zn 351999, z, zn 15497, zp 235461632, z, zp 13100352, z, zp 164428800, z, zp 19635200, z, zn 469147519, zp 116895776, z, zp 83703832, z, zp 117542400, z, zp 110758400, z, zp 844872, z, zp 9235200, z, zp 89600, z, zn 26529379, zp 60399324, z, zp 78470400, z, zp 84467200, z, zp 115616000, z, zp 6075200, z, zn 330943999, zp 231232000, z, zp 12211200, z, zp 96246400, z, z, zp 192492800, z, zp 951494400] [zp 282, zn 14, zp 281, zp 102, zn 221, zp 15342, z, z, z, zp 10810, zn 15, zn 0, zp 854, z, zp 282, z, z, z, zp 7743, z, zp 639, zn 22, zn 69, zp 10717, z, zp 293, z, zp 797, z, z, z, zp 10873, z, zn 8954, z, zp 5726, zp 1091, zn 1192, zp 1255, z, zn 3427, z, zn 8066, z, zp 3898, z, z, z, zp 10246, z, zp 8033, z, zn 4760, z, zp 530, zp 250, zn 40, zn 30581, z, zn 1447, z, zn 3471, z, zp 1308, z, zp 508],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 70400, z, zp 3232000, z, zp 7936000] [zp 267, zp 264, zp 1768, z, z, zp 2810],
      z3 := compactPDWitness 2 (zp 1) [zp 115200, z, zp 108800] [zp 278, z, zp 266],
      mu := [z, z, zn 57599],
      nu := [zp 76153600, zp 153395200, zp 13006291200, zp 6400, zp 12800, zp 6400, zp 36078400000, zp 6400, zp 2056595200] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 15) 16, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 1188556800, zn 1247866527, zp 1408000, z, zn 39999, z, zn 317414399, z, zp 4249600000, z, zp 1192627200, zp 1311052800, zn 3097599, z, z, z, zp 334003200, z, zn 4474009599, z, zn 1252139839, zp 4688825088, z, zp 270715568, z, zp 63411200, z, zp 5230771200, z, zn 8837456111, zp 22713529216, z, zp 16335537312, z, zn 2586470399, z, zp 42637516800, z, zp 16843398, z, zp 12672000, z, zp 179532800, z, zn 546232574, zp 11749321584, z, zn 1863987199, z, zp 30668723200, z, zp 189107200, z, zn 2464198399, z, zn 849868799, zp 378214400, z, zn 4928179199, z, zp 40052108800, z, z, zp 80104217600, z, zp 19501260800] [zp 137893, zn 144791, zp 3127, zp 163, zn 8283, zp 273770, z, z, z, zp 602838, zn 4, zn 214, zp 15815, z, zp 4124, z, z, z, zp 433563, z, zp 3114, zn 36829, zp 3627, zp 3838, z, zp 34593, z, zp 21032, z, z, z, zn 68647, z, zn 19468, z, zp 30944, zp 493088, zn 60401, zp 303581, z, zn 470227, z, zn 282704, z, zp 29139, z, z, z, zp 1131647, z, zp 18940, z, zn 25757, z, zp 4248, zp 138383, zp 785, zn 516546, z, zn 138144, z, zn 82866, z, zp 8234, z, zp 5239],
      z2 := compactPDWitness 3 (zp 1) [zp 665600, zp 3225600, z, zp 44672000, z, zp 1399219200] [zp 718, zp 4495, zp 4931, z, z, zp 37404],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 2815999],
      nu := [zp 14606771200, zp 3015321600, zp 15120179200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 1020288000, zn 1070594335, zp 1420800, z, zn 39199, z, zn 317670399, z, zp 4071782400, z, zp 1139328000, zp 1124275200, zn 3148799, z, z, z, zp 334105600, z, zn 4284569599, z, zn 1195439167, zp 4628518656, z, zp 267868016, z, zp 54400000, z, zp 5299020800, z, zn 8458692527, zp 22421393792, z, zp 16116243744, z, zn 2671513599, z, zp 42262681600, z, zp 16607826, z, zp 11571200, z, zp 197401600, z, zn 521497514, zp 11584995408, z, zn 1924275199, z, zp 30382003200, z, zp 204070400, z, zn 2557036799, z, zn 849868799, zp 408140800, z, zn 5113855999, z, zp 39866176000, z, z, zp 79732352000, z, zp 18236646400] [zp 127759, zn 134076, zp 3072, zp 178, zn 8632, zp 271992, z, z, z, zp 598949, zn 4, zn 213, zp 15751, z, zp 3909, z, z, z, zp 430521, z, zp 3105, zn 39783, zp 3775, zp 3346, z, zp 34036, z, zp 22274, z, z, z, zn 71364, z, zn 20658, z, zp 31751, zp 509934, zn 59457, zp 309496, z, zn 441677, z, zn 287482, z, zp 27831, z, z, z, zp 1128982, z, zp 19945, z, zn 26436, z, zp 4183, zp 142685, zp 1219, zn 497639, z, zn 129147, z, zn 83736, z, zp 7750, z, zp 5179],
      z2 := compactPDWitness 3 (zp 1) [zp 691200, zp 3276800, z, zp 42828800, z, zp 1399603200] [zp 733, zp 4468, zp 4766, z, z, zp 37409],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 2841599],
      nu := [zp 14606771200, zp 3015321600, zp 15120179200, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 5529600, zn 5203071, zp 102400, z, zp 6400, z, zp 51200, z, zp 2048000, z, zp 2560000, zp 6656000, zn 358399, z, z, z, zn 204799, z, zn 2559999, z, zn 2865279, zp 245615360, z, zp 656560, z, zp 136243200, z, zp 330035200, z, zn 12646895, zp 700143104, z, zp 502656128, z, zp 323584000, z, zp 799078400, z, zp 882310, z, zp 358400, z, zp 409600, z, zn 738174, zp 362172096, z, zp 232704000, z, zp 574310400, z, zp 76697600, z, zp 183564800, z, zn 7270399, zp 153395200, z, zp 367564800, z, zp 457804800, z, z, zp 915609600, z, zp 25907200] [zp 2290, zn 2271, zp 1098, zp 45, zn 233, zp 15661, z, z, z, zp 26455, zp 3, zp 6, zp 42, z, zp 770, z, z, z, zp 19001, z, zp 929, zp 22, zn 139, zp 8697, z, zn 7, z, zp 865, z, z, z, zp 12232, z, zp 320, z, zp 1842, zp 894, zn 479, zp 21064, z, zn 615, z, zp 318, z, zp 3510, z, z, z, zp 30205, z, zp 420, z, zn 1101, z, zp 1251, zp 1118, zn 295, zn 814, z, zn 915, z, zn 294, z, zp 4432, z, zp 1747],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 358400, z, zp 29388800, z, zp 44902400] [zp 753, zp 476, zp 5372, z, z, zp 6678],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 204799],
      nu := [zp 450252800, zp 157952000, zp 106415308800, z, zp 892006400, z, zp 268271360000, z, zp 52869376000] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zp 18816, zp 128000, z, zp 8000, z, zp 102400, z, zp 204800, z, z, zp 870400, zn 307199, z, z, z, zn 204799, z, zn 511999, z, zn 9855, zp 242456320, z, zp 459120, z, zp 181657600, z, zp 405401600, z, zn 7062703, zp 691138048, z, zp 495876736, z, zp 431923200, z, zp 975667200, z, zp 869970, z, zp 409600, z, zp 460800, z, zn 380074, zp 357106752, z, zp 309964800, z, zp 701184000, z, zp 137676800, z, zp 303065600, z, zn 7270399, zp 275353600, z, zp 606566400, z, zp 691712000, z, z, zp 1383424000, z, zp 14387200] [zp 766, zp 25, zp 765, zp 167, zn 406, zp 15556, z, z, z, zp 26284, zp 10, z, zp 29, z, zp 765, z, z, z, zp 18866, z, zp 946, zp 134, zn 271, zp 11669, z, zp 85, z, zp 1058, z, z, z, zp 16433, z, zn 61, z, zp 2242, zp 267, zn 677, zp 26041, z, zn 401, z, zn 943, z, zp 3424, z, z, z, zp 37120, z, zp 926, z, zn 1500, z, zp 1460, z, zn 12, zn 453, z, zn 479, z, zn 1824, z, zp 2894, z, zp 1401],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 307200, z, zp 29388800, z, zp 44953600] [zp 753, zp 408, zp 5378, z, z, zp 6682],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 255999],
      nu := [zp 450252800, zp 157952000, zp 106415308800, z, zp 862003200, z, zp 264698112000, z, zp 50480742400] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 7) 8, mHi := qmk (zp 15) 16, cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 15397376000, zn 16422043223, zp 1510400, z, zn 59199, z, zn 865791999, z, zp 26778214400, z, zp 9850470400, zp 17516697600, zn 3430399, z, z, z, zp 922880000, z, zn 28565452799, z, zn 10503883439, zp 10196341504, z, zp 600432944, z, zp 3704115200, z, zp 9780275200, z, zn 19305731439, zp 39928618240, z, zp 28711391680, z, zp 3542579200, z, zp 68363468800, z, zp 36627734, z, zp 219392000, z, zp 537600000, z, zn 1151884774, zp 20654393760, z, zp 2409676800, z, zp 49281331200, z, zp 1399142400, z, zp 1930048000, z, zn 7613695999, zp 2798284800, z, zp 3860531200, z, zp 59504716800, z, z, zp 119009433600, z, zp 43401574400] [zp 496340, zn 529379, zp 4356, zp 49, zn 6683, zp 403847, z, z, z, zp 799283, zn 1, zn 231, zp 23785, z, zp 3962, z, z, z, zp 574743, z, zp 11673, zn 27909, zn 2005, zp 146723, z, zp 5042, z, zp 6747, z, z, z, zp 70915, z, zn 188733, z, zp 64175, zp 863222, zn 17141, zp 387097, z, zn 153378, z, zn 160682, z, zp 86241, z, z, z, zp 1368496, z, zp 168585, z, zn 53928, z, zp 6019, zp 317539, zp 8497, zn 764770, z, zn 59997, z, zn 63323, z, zp 31330, z, zp 7143],
      z2 := compactPDWitness 3 (zp 1) [zp 1024000, zp 3584000, z, zp 73676800, z, zp 2470144000] [zp 853, zp 4202, zp 7465, z, z, zp 49698],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 3020799],
      nu := [zp 25677568000, zp 6557132800, zp 42279782400, z, zp 1150566400, z, zp 25773875200, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 14033561600, zn 14965121207, zn 8371199, z, zp 603200, z, zn 494335999, z, zp 26029107200, z, zp 9384857600, zp 15960166400, zp 19353600, z, z, z, zp 531148800, z, zn 27748966399, z, zn 10028235887, zp 10065198848, z, zp 595666928, z, zp 3824537600, z, zp 9125017600, z, zn 19172664879, zp 39415066880, z, zp 28326253760, z, zp 4341708800, z, zp 66213734400, z, zp 36115458, z, zp 226304000, z, zp 542054400, z, zn 1134050994, zp 20365521120, z, zp 2987827200, z, zp 47703808000, z, zp 1471411200, z, zp 2556249600, z, zn 7613695999, zp 2942822400, z, zp 5112934400, z, zp 56583500800, z, z, zp 113167001600, z, zp 42780057600] [zp 473849, zn 505312, zp 4155, zn 282, zp 40152, zp 399283, z, z, z, zp 794126, zp 20, zp 2477, zp 23620, z, zp 3087, z, z, z, zp 570715, z, zp 11323, zn 16691, zp 15359, zp 151700, z, zn 17, z, zp 3303, z, z, z, zp 87476, z, zn 187138, z, zp 66390, zp 878900, zp 32738, zp 362986, z, zn 3, z, zp 760, z, zp 5927, z, z, z, zp 1334069, z, zp 166679, z, zn 55738, z, zp 6172, zp 316889, zn 77841, zn 760231, z, zn 472, z, zn 2083, z, zn 1714, z, zp 6149],
      z2 := compactPDWitness 3 (zp 1) [zp 7219200, zn 20479999, z, zp 66816000, z, zp 2470092800] [zp 2630, zn 7785, zp 2427, z, z, zp 49697],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zp 16742400],
      nu := [zp 25677568000, zp 6557132800, zp 42279782400, z, z, z, zp 31311616000, z, z] } }
]
private theorem onsetB3D_batch7_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch7 = true := rfl

private def onsetB3D_batch8 : List CellPairCert := [
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 15) 16, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 10444390400, zn 11057164135, zp 1996800, z, zn 79999, z, zn 1409279999, z, zp 23023564800, z, zp 7423078400, zp 11707750400, zn 4505599, z, z, z, zp 1491712000, z, zn 24383436799, z, zn 7856342639, zp 11198070016, z, zp 657408976, z, zp 3104921600, z, zp 10296371200, z, zn 21478795663, zp 43690315008, z, zp 31418334656, z, zp 109977600, z, zp 77827020800, z, zp 40226186, z, zp 187699200, z, zp 516659200, z, zn 1290922024, zp 22600255392, z, zn 31078399, z, zp 56064768000, z, zp 1089510400, z, zn 862323199, z, zn 7165593599, zp 2179020800, z, zn 1724211199, z, zp 70166092800, z, z, zp 140332185600, z, zp 47631411200] [zp 408786, zn 432780, zp 4479, zp 78, zn 8542, zp 423192, z, z, z, zp 836086, zn 2, zn 302, zp 24849, z, zp 4633, z, z, z, zp 601246, z, zp 10154, zn 55159, zn 1040, zp 117380, z, zp 18543, z, zp 16189, z, z, z, zp 2105, z, zn 173586, z, zp 68723, zp 901150, zn 30034, zp 388511, z, zn 300836, z, zn 256118, z, zp 51374, z, z, z, zp 1489358, z, zp 154213, z, zn 57512, z, zp 5685, zp 290542, zp 8802, zn 811943, z, zn 102532, z, zn 86921, z, zp 15267, z, zp 7194],
      z2 := compactPDWitness 3 (zp 1) [zp 1126400, zp 4710400, z, zp 84940800, z, zp 2698803200] [zp 908, zp 5187, zp 7598, z, z, zp 51947],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 3993599],
      nu := [zp 28096665600, zp 7201331200, zp 31623014400, z, zp 435712000, z, z, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 9338726400, zn 9854311431, zp 1945600, z, zn 83199, z, zn 1763532799, z, zp 23103590400, z, zp 7110860800, zp 10400307200, zn 4351999, z, z, z, zp 1860608000, z, zn 24385894399, z, zn 7500583727, zp 11054043392, z, zp 652272912, z, zp 3019417600, z, zp 10096230400, z, zn 20894788815, zp 43128381696, z, zp 30996654272, z, zn 1028812799, z, zp 77736806400, z, zp 39663582, z, zp 181145600, z, zp 557465600, z, zn 1245464604, zp 22284167904, z, zn 851711999, z, zp 55969638400, z, zp 1185843200, z, zn 1957567999, z, zn 7165593599, zp 2371686400, z, zn 3914700799, z, zp 70964710400, z, z, zp 141929420800, z, zp 45400934400] [zp 386542, zn 407895, zp 4625, zp 81, zn 7952, zp 420472, z, z, z, zp 830692, zn 2, zn 303, zp 24815, z, zp 3760, z, z, z, zp 597028, z, zp 9984, zn 72996, zn 1195, zp 114888, z, zp 12445, z, zp 16877, z, z, z, zn 19815, z, zn 179957, z, zp 71867, zp 956318, zn 20818, zp 383609, z, zn 160301, z, zn 214171, z, zp 41600, z, z, z, zp 1497292, z, zp 159147, z, zn 60182, z, zp 5712, zp 294337, zp 10705, zn 794951, z, zn 52270, z, zn 69341, z, zp 11152, z, zp 6914],
      z2 := compactPDWitness 3 (zp 1) [zp 1126400, zp 4556800, z, zp 77209600, z, zp 2699264000] [zp 910, zp 5010, zp 7198, z, z, zp 51952],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 3891199],
      nu := [zp 28096665600, zp 7201331200, zp 31623014400, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zp 35680, zp 153600, z, zp 9600, z, zp 153600, z, zp 153600, z, z, zp 870400, zn 409599, z, z, z, zn 409599, z, zn 409599, z, zn 14239, zp 242589952, z, zp 390672, z, zp 219494400, z, zp 236492800, z, zn 7903439, zp 369657088, z, zp 264903616, z, zp 382822400, z, zp 415846400, z, zp 871442, z, zp 358400, z, zp 153600, z, zn 436924, zp 191217312, z, zp 274585600, z, zp 299110400, z, zp 200268800, z, zp 214336000, z, zn 7935999, zp 400537600, z, zp 429107200, z, zp 236160000, z, z, zp 472320000, z, zp 16179200] [zp 765, zp 47, zp 764, zp 201, zn 547, zp 15555, z, z, z, zp 19219, zp 13, zn 0, zp 25, z, zp 766, z, z, z, zp 13783, z, zp 975, zp 201, zn 547, zp 14089, z, zp 6, z, zp 1073, z, z, z, zp 19919, z, zp 37, z, zp 1868, zp 201, zn 547, zp 15182, z, zn 296, z, zp 101, z, zp 2226, z, z, z, zp 21637, z, zp 899, z, zn 1024, z, zp 1417, z, zn 18, zn 508, z, zn 553, z, zn 722, z, zp 3423, z, zp 1757],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 409600, z, zp 29542400, z, zp 24678400] [zp 754, zp 544, zp 5380, z, z, zp 4937],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 307199],
      nu := [zp 237721600, zp 156006400, zp 109645363200, z, zp 890368000, z, zp 212851763200, z, zp 108960051200] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 2069350400, zn 2585088799, zp 51200, z, zp 3200, z, zn 9779199, z, zp 1382400, z, zp 1549670400, zp 3231590400, zn 307199, z, z, z, zp 12134400, z, zn 1945599, z, zn 1936731167, zp 239469824, z, zp 170064, z, zp 129587200, z, zp 220160000, z, zn 1154319, zp 364902656, z, zp 261388992, z, zp 226867200, z, zp 384921600, z, zp 859254, z, zp 102400, z, zp 153600, z, zn 5184, zp 188542944, z, zp 162867200, z, zp 276377600, z, zp 71270400, z, zp 119564800, z, zn 7935999, zp 142540800, z, zp 239564800, z, zp 204032000, z, z, zp 408064000, z, zp 1161881600] [zp 45487, zn 56830, zp 1229, zp 1, zn 197, zp 15465, z, z, z, zp 19095, z, zp 3, zp 11, z, zp 761, z, z, z, zp 13689, z, zp 938, zn 214, zn 67, zp 8379, z, zp 13, z, zp 858, z, z, z, zp 11881, z, zp 247, z, zp 1022, zp 30, zn 177, zp 14234, z, zn 3, z, zp 343, z, zp 995, z, z, z, zp 20158, z, zp 466, z, zn 45, z, zp 1102, zp 34068, zn 470, zn 82, z, zn 6, z, zp 62, z, zp 43, z, zp 844],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 307200, z, zp 29593600, z, zp 24576000] [zp 753, zp 408, zp 5397, z, z, zp 4927],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 102399],
      nu := [zp 237721600, zp 156006400, zp 109645363200, z, zp 863232000, z, zp 204897126400, z, zp 100152576000] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 15476889600, zn 17681770087, zn 5734399, z, zp 384000, z, zp 3439616000, z, zp 14070528000, z, zp 10573312000, zp 20201728000, zp 14387200, z, z, z, zn 3925247999, z, zn 16070655999, z, zn 12095282639, zp 7939227904, z, zp 472227344, z, zp 4566681600, z, zp 4901401600, z, zn 15557233359, zp 17270541568, z, zp 12412054976, z, zp 9811712000, z, zp 22972518400, z, zp 28519634, z, zp 271820800, z, zp 292224000, z, zn 924893724, zp 8933756832, z, zp 6927308800, z, zp 16628480000, z, zp 3393267200, z, zp 5950393600, z, zn 6599423999, zp 6786534400, z, zp 11901004800, z, zp 15825292800, z, z, zp 31650585600, z, zp 37695308800] [zp 497622, zn 568519, zp 3201, zn 183, zp 39165, zp 354248, z, z, z, zp 525668, zp 12, zp 2193, zp 21086, z, zp 2152, z, z, z, zp 377792, z, zp 14535, zp 110594, zp 22096, zp 203874, z, zp 175, z, zp 2492, z, z, z, zp 298644, z, zn 136792, z, zp 26114, zp 452408, zp 22713, zp 219102, z, zp 74, z, zp 727, z, zp 2692, z, z, z, zp 699226, z, zp 130307, z, zn 22145, z, zp 4487, zp 339963, zn 77761, zn 693885, z, zn 243, z, zn 1975, z, zn 986, z, zp 4321],
      z2 := compactPDWitness 3 (zp 1) [zp 5248000, zn 15129599, z, zp 47948800, z, zp 1081702400] [zp 2258, zn 6700, zp 1700, z, z, zp 32887],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 11468800],
      nu := [zp 11106457600, zp 5105612800, zp 24342707200, z, z, z, zp 12684211200, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 15272115200, zn 17340286215, zn 16243199, z, zp 828000, z, zp 3304729600, z, zp 12692428800, z, zp 10130867200, zp 19689856000, zp 41369600, z, z, z, zn 3739468799, z, zn 14400511999, z, zn 11547571727, zp 7837115648, z, zp 461710928, z, zp 4587571200, z, zp 4384512000, z, zn 15019110159, zp 17048412416, z, zp 12250411712, z, zp 9725030400, z, zp 20659660800, z, zp 28120758, z, zp 271308800, z, zp 261939200, z, zn 883011744, zp 8808809184, z, zp 6905420800, z, zp 14919961600, z, zp 3406054400, z, zp 5325894400, z, zn 6599423999, zp 6812108800, z, zp 10652006400, z, zp 13026547200, z, z, zp 26053094400, z, zp 35465036800] [zp 494319, zn 561265, zp 4010, zn 525, zp 91487, zp 342084, z, z, z, zp 522276, zp 27, zp 3752, zp 20592, z, zp 3098, z, z, z, zp 375293, z, zp 9689, zp 106967, zp 51182, zp 201047, z, zp 1976, z, zp 3077, z, z, z, zp 297928, z, zn 136596, z, zp 39648, zp 410825, zp 43395, zp 194099, z, zp 6568, z, zp 4145, z, zp 5229, z, z, z, zp 632911, z, zp 123045, z, zn 33347, z, zp 4265, zp 327913, zn 178225, zn 654306, z, zp 1645, z, zn 490, z, zp 2016, z, zp 4683],
      z2 := compactPDWitness 3 (zp 1) [zp 33920000, zn 43212799, z, zp 56217600, z, zp 1071795200] [zp 5811, zn 7436, zp 872, z, z, zp 32736],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 32486400],
      nu := [zp 11106457600, zp 5105612800, zp 24342707200, z, z, z, zp 14769331200, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1591769600, zn 1735793104, zp 64000, z, zp 800, z, zp 134998400, z, zp 2043724800, z, zp 998022400, zp 1892969600, zn 95999, z, z, z, zn 147228799, z, zn 2228735999, z, zn 1088312069, zp 963035136, z, zp 57268096, z, zp 449148800, z, zp 657696000, z, zn 1876441167, zp 2507680080, z, zp 1802777660, z, zp 750294400, z, zp 3868329600, z, zp 3459456, z, zp 26710400, z, zp 39107200, z, zn 111595399, zp 1297180170, z, zp 524099200, z, zp 2794896000, z, zp 220988800, z, zp 480052000, z, zn 790563199, zp 441977600, z, zp 960131200, z, zp 3073228800, z, z, zp 6146457600, z, zp 4282364800] [zp 638348, zn 696113, zp 4576, zp 26, zn 1465, zp 496518, z, z, z, zp 801225, z, zp 49, zp 29527, z, zp 3017, z, z, z, zp 576007, z, zp 17016, zp 54139, zn 785, zp 231572, z, zp 85, z, zp 3365, z, z, z, zp 239727, z, zn 230084, z, zp 52280, zp 819605, zn 3870, zp 339048, z, zp 95, z, zp 1078, z, zp 4388, z, z, z, zp 1235973, z, zp 209480, z, zn 44079, z, zp 5885, zp 400242, zp 1342, zn 967491, z, zn 479, z, zn 2380, z, zn 1462, z, zp 6037],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 99200, z, zp 5843200, z, zp 155964800] [zp 190, zp 523, zp 2356, z, z, zp 12488],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 127999],
      nu := [zp 1612656000, zp 619315200, zp 2190313600, z, zp 19040000, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1539756800, zn 1669516404, zn 1511999, z, zp 75100, z, zp 91321600, z, zp 2018704000, z, zp 954905600, zp 1810348800, zp 3488000, z, z, z, zn 98172799, z, zn 2187910399, z, zn 1039030013, zp 950648832, z, zp 56053952, z, zp 442553600, z, zp 652793600, z, zn 1820487311, zp 2475426960, z, zp 1778631020, z, zp 681206400, z, zp 3858601600, z, zp 3411072, z, zp 26131200, z, zp 39219200, z, zn 107110079, zp 1279037790, z, zp 474236800, z, zp 2786227200, z, zp 211598400, z, zp 424885600, z, zn 790563199, zp 423196800, z, zp 849798400, z, zp 3102816000, z, z, zp 6205632000, z, zp 4075468800] [zp 627832, zn 680748, zp 5028, zn 616, zp 94116, zp 484255, z, z, z, zp 796056, zp 31, zp 4146, zp 28827, z, zp 4525, z, z, z, zp 571982, z, zp 16301, zp 37237, zp 43066, zp 225632, z, zp 1239, z, zp 3476, z, z, z, zp 219066, z, zn 239084, z, zp 56410, zp 823131, zp 47899, zp 336836, z, zp 23501, z, zp 7844, z, zp 20119, z, z, z, zp 1240870, z, zp 215858, z, zn 47433, z, zp 5751, zp 389365, zn 185315, zn 925881, z, zp 5880, z, zn 200, z, zp 5550, z, zp 6712],
      z2 := compactPDWitness 3 (zp 1) [zp 2060800, zn 3657599, z, zp 6723200, z, zp 155878400] [zp 1429, zn 2559, zp 389, z, z, zp 12484],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 3024000],
      nu := [zp 1612656000, zp 619315200, zp 2190313600, z, z, z, z, z, z] } }
]
private theorem onsetB3D_batch8_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch8 = true := rfl

private def onsetB3D_batch9 : List CellPairCert := [
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 22349209600, zn 32662048159, zn 31846399, z, zp 2105600, z, zp 12461107200, z, zp 15938918400, z, zp 26154854400, zp 47736473600, zp 98508800, z, z, z, zn 18172979199, z, zn 23272601599, z, zn 38326835519, zp 22459275520, z, zp 1338885520, z, zp 16789913600, z, zp 9513779200, z, zn 43966562639, zp 34679614976, z, zp 24941500032, z, zp 36801638400, z, zp 32700518400, z, zp 80679170, z, zp 1003212800, z, zp 570060800, z, zn 2616431124, zp 17939173824, z, zp 26468300800, z, zp 23518720000, z, zp 19527680000, z, zp 16024332800, z, zn 18292735999, zp 39055360000, z, zp 34702336000, z, zp 15418009600, z, z, zp 30836019200, z, zp 116537702400] [zp 597982, zn 873926, zp 5536, zn 851, zp 150195, zp 580331, z, z, z, zp 744895, zp 56, zp 8894, zp 34612, z, zp 3025, z, z, z, zp 535732, z, zp 3721, zp 333417, zp 111064, zp 434651, z, zp 239, z, zp 3810, z, z, z, zp 790482, z, zp 1831, z, zp 4057, zp 426472, zp 62100, zp 246853, z, zp 185, z, zp 1045, z, zp 3318, z, z, z, zp 702392, z, zp 1659, z, zp 1636, z, zp 3508, zp 699816, zn 296444, zn 1134427, z, zn 335, z, zn 2717, z, zn 775, z, zp 6433],
      z2 := compactPDWitness 3 (zp 1) [zp 82636800, zn 102604799, z, zp 129638400, z, zp 2136422400] [zp 9074, zn 11307, zp 1208, z, z, zp 46218],
      z3 := compactPDWitness 2 (zp 1) [zp 2654105600, z, zp 870400] [zp 51515, z, zp 752],
      mu := [z, z, zp 63692800],
      nu := [zp 22302003200, zp 14443264000, zp 38567884800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 22386380800, zn 32244686879, zn 63667199, z, zp 3854400, z, zp 8630118400, z, zp 14740889600, z, zp 25228953600, zp 46451404800, zp 222003200, z, z, z, zn 12347391999, z, zn 21186303999, z, zn 36591280703, zp 22170410240, z, zp 1309951440, z, zp 14638336000, z, zp 8652800000, z, zn 42436738959, zp 34233574912, z, zp 24606662784, z, zp 29865011200, z, zp 29973504000, z, zp 79550790, z, zp 869376000, z, zp 518758400, z, zn 2497951224, zp 17688276288, z, zp 21467084800, z, zp 21545164800, z, zp 13027763200, z, zp 11436582400, z, zn 18292735999, zp 26055526400, z, zp 26149068800, z, zp 13122636800, z, z, zp 26245273600, z, zp 109393612800] [zp 598479, zn 862042, zp 9969, zn 1701, zp 209117, zp 557664, z, z, z, zp 740090, zp 103, zp 8910, zp 34243, z, zp 4023, z, z, z, zp 531972, z, zp 3747, zp 230721, zp 133751, zp 370539, z, zp 1514, z, zp 4026, z, z, z, zp 645652, z, zp 1319, z, zp 3970, zp 394089, zp 74334, zp 221587, z, zp 2331, z, zp 2006, z, zp 3930, z, z, z, zp 647997, z, zp 1730, z, zp 543, z, zp 3989, zp 674482, zn 404061, zn 1063980, z, zn 620, z, zn 2409, z, zp 30, z, zp 6414],
      z2 := compactPDWitness 3 (zp 1) [zp 351744000, zn 229836799, z, zp 151398400, z, zp 2137036800] [zp 18747, zn 12259, zp 890, z, z, zp 46225],
      z3 := compactPDWitness 2 (zp 1) [zp 3276339200, z, zp 870400] [zp 57237, z, zp 752],
      mu := [z, z, zp 127334400],
      nu := [zp 22302003200, zp 14443264000, zp 38567884800, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 4132505600, zn 5219445843, zn 2671999, z, zp 178600, z, zp 1531200000, z, zp 2916025600, z, zp 3604998400, zp 6592550400, zp 7155200, z, z, z, zn 1931391999, z, zn 3681139199, z, zn 4560711479, zp 2507505920, z, zp 149384720, z, zp 1722438400, z, zp 1298342400, z, zn 4908007567, zp 4361663040, z, zp 3132428080, z, zp 3794784000, z, zp 4781632000, z, zp 9007570, z, zp 102745600, z, zp 77593600, z, zn 292116124, zp 2256213960, z, zp 2689324800, z, zp 3471872000, z, zp 1752051200, z, zp 1974187200, z, zn 2036083199, zp 3504102400, z, zp 3948428800, z, zp 2732041600, z, z, zp 5464083200, z, zp 12742899200] [zp 1028549, zn 1299090, zp 6848, zn 664, zp 141328, zp 788631, z, z, z, zp 1056682, zp 44, zp 8433, zp 46981, z, zp 4306, z, z, z, zp 758886, z, zp 40903, zp 381107, zp 95853, zp 542270, z, zp 274, z, zp 5342, z, z, z, zp 919354, z, zn 225363, z, zp 32257, zp 725782, zp 70922, zp 409362, z, zp 320, z, zp 1562, z, zp 4912, z, z, z, zp 1158435, z, zp 236614, z, zn 27595, z, zp 8709, zp 897264, zn 279632, zn 1542335, z, zn 678, z, zn 4563, z, zn 1229, z, zp 8606],
      z2 := compactPDWitness 3 (zp 1) [zp 3974400, zn 7500799, z, zp 14668800, z, zp 277638400] [zp 1984, zn 3780, zp 579, z, z, zp 16661],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 5344000],
      nu := [zp 2804928000, zp 1612544000, zp 4589395200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 4130368000, zn 5157289507, zn 6351999, z, zp 351800, z, zp 1172307200, z, zp 2723033600, z, zp 3470944000, zp 6440070400, zp 18387200, z, z, z, zn 1457356799, z, zn 3395539199, z, zn 4354188695, zp 2475255040, z, zp 146111440, z, zp 1578675200, z, zp 1193017600, z, zn 4737082831, zp 4305564480, z, zp 3092597360, z, zp 3235750400, z, zp 4412345600, z, zp 8881590, z, zp 93574400, z, zp 71276800, z, zn 278888224, zp 2224658520, z, zp 2296025600, z, zp 3196217600, z, zp 1342265600, z, zp 1537806400, z, zn 2036083199, zp 2684531200, z, zp 3075667200, z, zp 2375398400, z, z, zp 4750796800, z, zp 11962848000] [zp 1028283, zn 1283952, zp 10697, zn 1580, zp 250218, zp 755675, z, z, z, zp 1049864, zp 88, zp 10512, zp 46018, z, zp 6031, z, z, z, zp 754102, z, zp 28870, zp 291856, zp 153887, zp 484464, z, zp 2976, z, zp 5965, z, z, z, zp 789009, z, zn 249755, z, zp 48148, zp 677923, zp 108741, zp 369571, z, zp 6237, z, zp 4386, z, zp 6885, z, z, z, zp 1075911, z, zp 238487, z, zn 40884, z, zp 7936, zp 864122, zn 484270, zn 1442621, z, zp 938, z, zn 3071, z, zp 1569, z, zp 9110],
      z2 := compactPDWitness 3 (zp 1) [zp 21542400, zn 19135999, z, zp 17184000, z, zp 273152000] [zp 4637, zn 4125, zp 347, z, z, zp 16526],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 12704000],
      nu := [zp 2804928000, zp 1612544000, zp 4589395200, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 5) 2), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 2589900800, zn 5180874719, zn 43161599, z, zp 2780800, z, zp 2960051200, z, zp 2974540800, z, zp 4982758400, zp 10366489600, zp 178892800, z, z, z, zn 5870591999, z, zn 5938278399, z, zn 10165569599, zp 19180250752, z, zp 1145876072, z, zp 10665881600, z, zp 2648166400, z, zn 40774747279, zp 12371848704, z, zp 8897676928, z, zp 15226598400, z, zp 9692108800, z, zp 68900117, z, zp 643379200, z, zp 164352000, z, zn 2425958664, zp 6399746496, z, zp 10951168000, z, zp 6970675200, z, zp 9370585600, z, zp 4907411200, z, zn 17038335999, zp 18741171200, z, zp 11928934400, z, zp 3796748800, z, z, zp 7593497600, z, zp 95922688000] [zp 203559, zn 407223, zp 5500, zn 3392, zp 269248, zp 484124, z, z, z, zp 444913, zp 219, zp 16185, zp 28871, z, zp 2153, z, z, z, zp 319979, z, zp 2643, zp 232664, zp 148545, zp 271518, z, zp 56, z, zp 2688, z, z, z, zp 547581, z, zp 1615, z, zp 3061, zp 233803, zp 35955, zp 69162, z, zn 74, z, zp 499, z, zp 2335, z, z, z, zp 348549, z, zp 933, z, zp 964, z, zp 2394, zp 391652, zn 574434, zn 1025360, z, zn 387, z, zn 1412, z, zp 572, z, zp 5059],
      z2 := compactPDWitness 3 (zp 1) [zp 323097600, zn 184371199, z, zp 105779200, z, zp 762419200] [zp 17971, zn 10259, zp 609, z, z, zp 27609],
      z3 := compactPDWitness 2 (zp 1) [zp 2114329600, z, zp 435200] [zp 45980, z, zp 532],
      mu := [z, z, zp 86323200],
      nu := [zp 7956172800, zp 12334566400, zp 15344256000, z, z, z, zp 517555200, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 3278566400, zn 5846783839, zn 47001599, z, zp 3718400, z, zp 1473843200, z, zp 2626457600, z, zp 5242777600, zp 10439040000, zp 252979200, z, z, z, zn 2548582399, z, zn 4672025599, z, zn 9705241919, zp 18933559424, z, zp 1119680264, z, zp 9327232000, z, zp 1987840000, z, zn 39357838287, zp 12212725248, z, zp 8778219136, z, zp 11356262400, z, zp 7535385600, z, zp 67936479, z, zp 555852800, z, zp 124902400, z, zn 2316103932, zp 6310239552, z, zp 8162892800, z, zp 5416448000, z, zp 5280345600, z, zp 2183136000, z, zn 17038335999, zp 10560691200, z, zp 7007155200, z, zp 2325017600, z, z, zp 4650035200, z, zp 89893606400] [zp 229030, zn 408454, zp 13654, zn 3283, zp 198217, zp 513453, z, z, z, zp 442042, zp 260, zp 7771, zp 31893, z, zp 2654, z, z, z, zp 317733, z, zp 2656, zp 102962, zp 93617, zp 255169, z, zp 516, z, zp 2498, z, z, z, zp 411047, z, zp 1092, z, zp 2777, zp 183484, zp 14106, zp 57672, z, zp 694, z, zp 472, z, zp 2418, z, z, z, zp 272748, z, zp 757, z, zp 467, z, zp 2428, zp 366260, zn 416216, zn 1063430, z, zn 1024, z, zn 1688, z, zp 38, z, zp 4904],
      z2 := compactPDWitness 3 (zp 1) [zp 531635200, zn 259635199, z, zp 127334400, z, zp 762649600] [zp 23054, zn 11261, zp 590, z, z, zp 27613],
      z3 := compactPDWitness 2 (zp 1) [zp 2641100800, z, zp 435200] [zp 51390, z, zp 532],
      mu := [z, z, zp 94003200],
      nu := [zp 7956172800, zp 12334566400, zp 15344256000, z, z, z, zp 153600, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 427955200, zn 505954799, zp 25600, z, zp 1600, z, zp 998400, z, zp 2585600, z, zp 270668800, zp 599244800, zn 127999, z, z, z, zn 1177599, z, zn 3097599, z, zn 320329679, zp 121255168, z, zp 180048, z, zp 25318400, z, zp 68198400, z, zn 2845039, zp 57602176, z, zp 40974432, z, zp 24908800, z, zp 66483200, z, zp 435578, z, zp 51200, z, zp 102400, z, zn 177814, zp 29796624, z, zp 17868800, z, zp 47641600, z, zp 5734400, z, zp 14291200, z, z, zp 11468800, z, zp 28800000, z, zp 38924800, z, z, zp 77849600, z, zp 177075200] [zp 20684, zn 24461, zp 855, zp 1, zn 113, zp 11005, z, z, z, zp 7580, z, zp 2, zp 16, z, zp 541, z, z, z, zp 5405, z, zp 659, zp 48, zp 4, zp 2301, z, zp 25, z, zp 543, z, z, z, zp 3286, z, zp 161, z, zp 708, zp 125, zn 45, zp 6197, z, zp 2, z, zp 51, z, zp 601, z, z, z, zp 8771, z, zp 352, z, zn 108, z, zp 804, zp 13086, zn 258, zn 262, z, zn 321, z, zn 33, z, zn 28, z, zp 2333],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 128000, z, zp 14796800, z, zp 4454400] [zp 532, zp 240, zp 3819, z, z, zp 2074],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 51199],
      nu := [zp 37043200, zp 77977600, zp 65764275200, z, zp 472166400, z, zp 126723148800, z, zp 21143756800] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 435200, zp 7760, zp 25600, z, zp 1600, z, zp 25600, z, zp 25600, z, z, zp 435200, zn 76799, z, z, z, zn 51199, z, zn 51199, z, zn 15, zp 119695616, z, zp 44176, z, zp 65894400, z, zp 75929600, z, zp 12752, zp 56861312, z, zp 40418784, z, zp 64256000, z, zp 73984000, z, zp 429486, z, zp 25600, z, zp 25600, z, zp 797, zp 29379888, z, zp 46003200, z, zp 53017600, z, zp 36838400, z, zp 41952000, z, z, zp 73676800, z, zp 84121600, z, zp 48768000, z, z, zp 97536000, z, zp 435200] [zp 539, zp 14, zp 538, zp 48, zn 143, zp 10933, z, z, z, zp 7531, zp 3, z, zp 4, z, zp 533, z, z, z, zp 5367, z, zp 656, zp 48, zn 95, zp 6026, z, zp 2, z, zp 610, z, z, z, zp 8532, z, zp 322, z, zp 794, zp 48, zn 95, zp 6944, z, zn 4, z, zp 164, z, zp 609, z, z, z, zp 9824, z, zp 447, z, zp 200, z, zp 802, z, z, zp 1, z, zp 1, z, zn 11, z, zn 9, z, zp 538],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 76800, z, zp 14873600, z, zp 4454400] [zp 532, zp 144, zp 3834, z, z, zp 2074],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 51199],
      nu := [zp 37043200, zp 77977600, zp 65764275200, z, zp 456243200, z, zp 126105523200, z, zp 20797952000] } }
]
private theorem onsetB3D_batch9_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch9 = true := rfl

private def onsetB3D_batch10 : List CellPairCert := [
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 766924800, zn 837459023, zp 51200, z, zn 47999, z, zp 4710400, z, zp 13875200, z, zp 338380800, zp 916428800, zn 204799, z, z, z, zn 5222399, z, zn 15359999, z, zn 369924719, zp 242589952, z, zp 390672, z, zp 86118400, z, zp 252569600, z, zn 6000559, zp 479208704, z, zp 343739328, z, zp 171980800, z, zp 503091200, z, zp 871442, z, zp 153600, z, zp 409600, z, zn 375034, zp 247886496, z, zp 123648000, z, zp 361472000, z, zp 31564800, z, zp 90048000, z, z, zp 63129600, z, zp 180531200, z, zp 265062400, z, z, zp 530124800, z, zp 161689600] [zp 27688, zn 30245, zp 1149, zp 2, zn 129, zp 15566, z, z, z, zp 21884, zn 1, zn 45, zp 25, z, zp 763, z, z, z, zp 15707, z, zp 942, zp 170, zn 66, zp 5532, z, zp 18, z, zp 801, z, z, z, zp 7859, z, zp 225, z, zp 1017, zp 501, zn 176, zp 16225, z, zp 2, z, zp 244, z, zp 1093, z, z, z, zp 22989, z, zp 410, z, zn 216, z, zp 1070, zp 12221, zn 247, zn 388, z, zn 465, z, zp 81, z, zp 114, z, zp 3406],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 256000, z, zp 29542400, z, zp 31334400] [zp 753, zp 340, zp 5397, z, z, zp 5571],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 102399],
      nu := [zp 308172800, zp 156006400, zp 116145305600, z, zp 944025600, z, zp 291371161600, z, zp 18496716800] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zn 5007, zp 51200, z, zn 47999, z, zp 51200, z, zp 51200, z, z, zp 870400, zn 102399, z, z, z, zn 102399, z, zn 204799, z, zp 7376, zp 239469824, z, zp 195664, z, zp 154931200, z, zp 342732800, z, zn 73071, zp 473045248, z, zp 339116736, z, zp 308633600, z, zp 682137600, z, zp 859254, z, zp 102400, z, zp 256000, z, zn 4566, zp 244419552, z, zp 221644800, z, zp 489932800, z, zp 101452800, z, zp 222553600, z, z, zp 202905600, z, zp 445542400, z, zp 493286400, z, z, zp 986572800, z, zp 870400] [zp 769, zn 6, zp 769, zp 67, zn 132, zp 15465, z, z, z, zp 21743, zn 61, zn 0, zp 13, z, zp 759, z, z, z, zp 15596, z, zp 944, zp 67, zn 132, zp 10017, z, zn 29, z, zp 904, z, z, z, zp 14194, z, zp 276, z, zp 1033, zp 67, zn 265, zp 22159, z, zn 34, z, zp 610, z, zp 1238, z, z, z, zp 31372, z, zp 671, z, zp 39, z, zp 1269, z, zp 10, zn 4, z, zn 5, z, zp 53, z, zp 59, z, zp 765],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 153600, z, zp 29542400, z, zp 31334400] [zp 752, zp 204, zp 5403, z, z, zp 5570],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 102399],
      nu := [zp 308172800, zp 156006400, zp 116145305600, z, zp 912588800, z, zp 289134950400, z, zp 18365491200] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 7) 8, mHi := qmk (zp 15) 16, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 108800, zp 2703, zp 16000, z, zn 5399, z, z, z, zp 96000, z, zp 25600, zp 108800, zn 31999, z, z, z, zn 6399, z, zn 121599, z, zn 1589, zp 268863232, z, zp 14928752, z, zp 180281600, z, zp 34131200, z, zn 556387087, zp 127723968, z, zp 91543376, z, zp 123392000, z, zp 134208000, z, zp 965822, z, zp 10227200, z, zp 70400, z, zn 32032684, zp 66069432, z, zp 82419200, z, zp 101632000, z, zp 122588800, z, zp 9563200, z, zn 381427199, zp 245177600, z, zp 19180800, z, zp 119241600, z, z, zp 238483200, z, zp 1195443200] [zp 1081, zp 40, zp 1080, zp 237, zn 482, zp 65582, z, z, z, zp 45200, zn 79, zp 3, zp 3642, z, zp 1267, z, z, z, zp 32405, z, zp 2541, z, zn 94, zp 43983, z, zp 2705, z, zp 4363, z, z, z, zp 43679, z, zn 38057, z, zp 23791, zp 1421, zn 1853, zp 8308, z, zn 22892, z, zn 34525, z, zp 10801, z, z, z, zp 47508, z, zp 34093, z, zn 19783, z, zp 2112, zp 379, zn 37, zn 135743, z, zn 14237, z, zn 21527, z, zp 5365, z, zp 2241],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 38400, z, zp 3750400, z, zp 8499200] [zp 266, zp 144, zp 1921, z, z, zp 2909],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 31999],
      nu := [zp 82137600, zp 172902400, zp 12918803200, z, zp 34521600, z, zp 36269920000, z, zp 2139673600] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 1) [zp 108800, zn 5268, zp 44800, z, zn 3599, z, zp 6400, z, zp 608000, z, zp 128000, zp 115200, zn 102399, z, z, z, zn 44799, z, zn 671999, z, zn 29677, zp 265405184, z, zp 14911024, z, zp 180953600, z, zp 15987200, z, zn 557286223, zp 126081216, z, zp 90320912, z, zp 129529600, z, zp 111449600, z, zp 952314, z, zp 10201600, z, zp 108800, z, zn 31612096, zp 65145384, z, zp 87219200, z, zp 84857600, z, zp 123670400, z, zp 7291200, z, zn 381427199, zp 247340800, z, zp 14636800, z, zp 93152000, z, z, zp 186304000, z, zp 1182995200] [zp 269, zn 19, zp 280, zp 167, zn 353, zp 16285, z, z, z, zp 11227, zn 12, zn 0, zp 916, z, zp 278, z, z, z, zp 8045, z, zp 622, zp 24, zn 157, zp 11108, z, zp 109, z, zp 464, z, z, z, zp 11537, z, zn 9000, z, zp 5759, zp 2261, zn 2242, zp 910, z, zn 2506, z, zn 6352, z, zp 5959, z, z, z, zp 9927, z, zp 8031, z, zn 4792, z, zp 503, zp 476, zn 72, zn 34225, z, zn 950, z, zn 2520, z, zp 1930, z, zp 546],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 108800, z, zp 3353600, z, zp 8480000] [zp 268, zp 405, zp 1775, z, z, zp 2906],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 89599],
      nu := [zp 82137600, zp 172902400, zp 12918803200, z, z, z, zp 35842316800, z, zp 2042726400] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 15) 16, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 2535577600, zn 2664664831, zp 2764800, z, zn 83199, z, zn 633343999, z, zp 8532377600, z, zp 2351052800, zp 2802073600, zn 6092799, z, z, z, zp 666931200, z, zn 8990975999, z, zn 2470325759, zp 9506548480, z, zp 549000880, z, zp 448204800, z, zp 9818265600, z, zn 19001561743, zp 45690905856, z, zp 32860665792, z, zn 4847411199, z, zp 85103564800, z, zp 34149830, z, zp 44492800, z, zp 312883200, z, zn 1170766024, zp 23635126944, z, zn 3499263999, z, zp 61218560000, z, zp 397798400, z, zn 4637478399, z, zn 2341785599, zp 795596800, z, zn 9274521599, z, zp 79366118400, z, z, zp 158732236800, z, zp 43551334400] [zp 201407, zn 211683, zp 4311, zp 220, zn 11828, zp 389821, z, z, z, zp 855015, zn 6, zn 324, zp 22524, z, zp 5874, z, z, z, zp 614926, z, zp 4866, zn 50313, zp 4714, zp 18568, z, zp 50197, z, zp 30693, z, z, z, zn 90709, z, zn 42772, z, zp 51645, zp 677822, zn 86196, zp 399988, z, zn 685461, z, zn 414034, z, zp 41320, z, z, z, zp 1592554, z, zp 39905, z, zn 43072, z, zp 5924, zp 186770, zp 2570, zn 779936, z, zn 198016, z, zn 119308, z, zp 11099, z, zp 7569],
      z2 := compactPDWitness 3 (zp 1) [zp 1331200, zp 6348800, z, zp 90316800, z, zp 2815027200] [zp 1011, zp 6277, zp 7114, z, z, zp 53054],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 5529599],
      nu := [zp 29383219200, zp 6113536000, zp 29830348800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 2630144000, zn 2697533183, zp 2073600, z, zn 75199, z, zn 767027199, z, zp 8495820800, z, zp 2299852800, zp 2768435200, zn 4505599, z, z, z, zp 787968000, z, zn 8731391999, z, zn 2358461951, zp 9384277760, z, zp 544686960, z, zp 342425600, z, zp 9565696000, z, zn 18200144335, zp 45103241472, z, zp 32419891904, z, zn 6051174399, z, zp 83130368000, z, zp 33672210, z, zp 39628800, z, zp 337203200, z, zn 1117750204, zp 23304565728, z, zn 4354764799, z, zp 59759001600, z, zp 560870400, z, zn 5706150399, z, zn 2341785599, zp 1121740800, z, zn 11411865599, z, zp 76719513600, z, z, zp 153439027200, z, zp 40443904000] [zp 205128, zn 210406, zp 4370, zp 162, zn 8707, zp 387386, z, z, z, zp 849498, zn 5, zn 281, zp 22491, z, zp 5313, z, z, z, zp 610617, z, zp 3874, zn 59827, zp 4400, zp 14267, z, zp 59113, z, zp 40898, z, z, z, zn 113971, z, zn 21455, z, zp 67032, zp 662673, zn 62002, zp 393416, z, zn 652435, z, zn 450497, z, zp 33615, z, z, z, zp 1565731, z, zp 21049, z, zn 55034, z, zp 5806, zp 179388, zp 2110, zn 751737, z, zn 183566, z, zn 126391, z, zp 8802, z, zp 7304],
      z2 := compactPDWitness 3 (zp 1) [zp 1126400, zp 4710400, z, zp 83660800, z, zp 2815078400] [zp 909, zp 5183, zp 7516, z, z, zp 53054],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 4147199],
      nu := [zp 29383219200, zp 6113536000, zp 29830348800, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zn 24911, zp 76800, z, zp 4800, z, zp 51200, z, zp 204800, z, zp 102400, zp 870400, zn 255999, z, z, z, zn 153599, z, zn 358399, z, zn 79, zp 827926784, z, zp 38126224, z, zp 737945600, z, zp 206592000, z, zn 1397439791, zp 607629312, z, zp 435933184, z, zp 770611200, z, zp 445644800, z, zp 2974114, z, zp 36198400, z, zp 153600, z, zn 77792594, zp 314316288, z, zp 544102400, z, zp 328345600, z, zp 672512000, z, zp 127449600, z, zn 1328332799, zp 1345024000, z, zp 255334400, z, zp 296140800, z, z, zp 592281600, z, zp 2862336000] [zp 764, zn 32, zp 764, zp 100, zn 330, zp 28767, z, z, z, zp 24644, zp 6, z, zp 1325, z, zp 965, z, z, z, zp 17689, z, zp 1063, zp 67, zn 197, zp 25650, z, zp 2283, z, zp 3006, z, z, z, zp 31269, z, zn 8485, z, zp 17174, zp 268, zn 457, zp 7175, z, zn 9696, z, zn 11503, z, zp 4209, z, z, z, zp 18083, z, zp 7973, z, zn 14116, z, zp 1462, zp 134, zp 6, zn 48578, z, zn 13895, z, zn 16820, z, zp 4818, z, zp 1688],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 256000, z, zp 27238400, z, zp 39577600] [zp 753, zp 340, zp 5179, z, z, zp 6267],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 153599],
      nu := [zp 390758400, zp 532428800, zp 105258956800, z, zp 773427200, z, zp 265508044800, z, zp 52300544000] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zn 30863, zp 102400, z, zp 6400, z, zp 51200, z, zp 256000, z, zp 102400, zp 870400, zn 255999, z, z, z, zn 204799, z, zn 460799, z, zn 16015, zp 817278208, z, zp 38100688, z, zp 741683200, z, zp 209971200, z, zn 1415898351, zp 599814144, z, zp 428612608, z, zp 770713600, z, zp 502579200, z, zp 2932518, z, zp 35737600, z, zp 204800, z, zn 77285838, zp 309920256, z, zp 522188800, z, zp 386662400, z, zp 678758400, z, zp 154713600, z, zn 1328332799, zp 1357516800, z, zp 309862400, z, zp 366745600, z, z, zp 733491200, z, zp 2881792000] [zp 766, zn 39, zp 765, zp 134, zn 327, zp 28581, z, z, z, zp 24485, zp 8, z, zp 1333, z, zp 934, z, z, z, zp 17505, z, zp 1793, zp 67, zn 263, zp 25947, z, zp 1230, z, zp 1908, z, z, z, zp 31477, z, zn 16064, z, zp 10411, zp 334, zn 584, zp 7338, z, zn 10261, z, zn 12178, z, zp 7650, z, z, z, zp 20526, z, zp 15260, z, zn 8747, z, zp 1585, zp 134, zn 13, zn 49540, z, zn 12047, z, zn 14718, z, zp 7921, z, zp 1632],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 256000, z, zp 25958400, z, zp 42496000] [zp 753, zp 340, zp 5054, z, z, zp 6496],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 204799],
      nu := [zp 390758400, zp 532428800, zp 105258956800, z, zp 641894400, z, zp 262087168000, z, zp 49932185600] } }
]
private theorem onsetB3D_batch10_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch10 = true := rfl

private def onsetB3D_batch11 : List CellPairCert := [
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 7) 8, mHi := qmk (zp 15) 16, cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 14829260800, zn 15816220567, zp 1254400, z, zn 126399, z, zn 976332799, z, zp 26292582400, z, zp 9500979200, zp 16870707200, zn 3532799, z, z, z, zp 1040486400, z, zn 28045311999, z, zn 10129304879, zp 14667416832, z, zp 871887952, z, zp 5920153600, z, zp 8133888000, z, zn 30383941743, zp 34891552768, z, zp 25084376576, z, zp 4172032000, z, zp 58706585600, z, zp 52688922, z, zp 351948800, z, zp 483174400, z, zn 1806345734, zp 18048805632, z, zp 2753433600, z, zp 42425139200, z, zp 2454860800, z, zp 1551244800, z, zn 12890521599, zp 4909721600, z, zp 3102924800, z, zp 51129318400, z, z, zp 102258636800, z, zp 69036441600] [zp 487097, zn 519525, zp 4419, zp 41, zn 7946, zp 484366, z, z, z, zp 747168, zn 3, zn 487, zp 28793, z, zp 3019, z, z, z, zp 537162, z, zp 15286, zn 32069, zn 3064, zp 195512, z, zp 63, z, zp 3213, z, z, z, zp 89341, z, zn 257448, z, zp 65490, zp 863650, zn 8261, zp 268476, z, zp 40, z, zp 537, z, zp 5019, z, z, z, zp 1257154, z, zp 229447, z, zn 54926, z, zp 5875, zp 312085, zp 15239, zn 1003443, z, zn 230, z, zn 2374, z, zn 761, z, zp 6499],
      z2 := compactPDWitness 3 (zp 1) [zp 1024000, zp 3737600, z, zp 89651200, z, zp 2168576000] [zp 849, zp 4403, zp 8364, z, z, zp 46565],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 2508799],
      nu := [zp 22438297600, zp 9432422400, zp 40772044800, z, z, z, zp 31561728000, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 13835520000, zn 14751625975, zn 18995199, z, zp 963200, z, zn 348620799, z, zp 24284723200, z, zp 9024409600, zp 15730380800, zp 43264000, z, z, z, zp 381747200, z, zn 25887487999, z, zn 9670619375, zp 14478768384, z, zp 853415824, z, zp 6253056000, z, zp 7814297600, z, zn 29333029167, zp 34442786816, z, zp 24748800512, z, zp 5829785600, z, zp 55900979200, z, zp 51952014, z, zp 368435200, z, zp 477030400, z, zn 1724550546, zp 17796374784, z, zp 3959705600, z, zp 40370892800, z, zp 2709964800, z, zp 2775692800, z, zn 12890521599, zp 5419929600, z, zp 5551820800, z, zp 47090278400, z, z, zp 94180556800, z, zp 65280614400] [zp 470493, zn 501656, zp 4700, zn 645, zp 78327, zp 474890, z, z, z, zp 742348, zp 33, zp 3496, zp 28177, z, zp 4530, z, z, z, zp 533417, z, zp 14276, zn 11855, zp 34159, zp 205028, z, zn 239, z, zp 3311, z, z, z, zp 125651, z, zn 256999, z, zp 69838, zp 825848, zp 19602, zp 261170, z, zp 39291, z, zn 1614, z, zp 35713, z, z, z, zp 1204847, z, zp 227530, z, zn 58504, z, zp 5869, zp 306892, zn 164985, zn 960659, z, zp 9313, z, zn 2984, z, zp 8756, z, zp 6546],
      z2 := compactPDWitness 3 (zp 1) [zp 21043200, zn 45414399, z, zp 103014400, z, zp 2166579200] [zp 4555, zn 9970, zp 1814, z, z, zp 46543],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zp 37990400],
      nu := [zp 22438297600, zp 9432422400, zp 40772044800, zp 51200, z, z, zp 37453875200, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 15) 16, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 3) 16 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 4) [zp 8292864000, zn 8760761247, zp 2278400, z, zn 113599, z, zn 1327462399, z, zp 19649638400, z, zp 5999564800, zp 9256704000, zn 5017599, z, z, z, zp 1402368000, z, zn 20769996799, z, zn 6335789599, zp 11768598272, z, zp 689431792, z, zp 2854758400, z, zp 9646489600, z, zn 24012325967, zp 43658946304, z, zp 31396369728, z, zn 1224857599, z, zp 78575206400, z, zp 42275662, z, zp 176179200, z, zp 432640000, z, zn 1449345684, zp 22584028896, z, zn 976435199, z, zp 56590848000, z, zp 983347200, z, zn 1952294399, z, zn 7154739199, zp 1966694400, z, zn 3904153599, z, zp 71457638400, z, z, zp 142915276800, z, zp 55098419200] [zp 364255, zn 384818, zp 4146, zp 100, zn 10074, zp 433811, z, z, z, zp 835786, zn 4, zn 462, zp 25417, z, zp 5083, z, z, z, zp 601041, z, zp 9475, zn 58308, zn 145, zp 105301, z, zp 27947, z, zp 21448, z, z, z, zn 23447, z, zn 161432, z, zp 69659, zp 863116, zn 42515, zp 354600, z, zn 414303, z, zn 311278, z, zp 47513, z, z, z, zp 1504216, z, zp 143312, z, zn 58282, z, zp 6219, zp 263533, zp 9598, zn 885470, z, zn 133295, z, zn 99880, z, zp 13062, z, zp 7412],
      z2 := compactPDWitness 3 (zp 1) [zp 1177600, zp 5273600, z, zp 92211200, z, zp 2695680000] [zp 934, zp 5647, zp 7747, z, z, zp 51917],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 4556799],
      nu := [zp 28076492800, zp 7568230400, zp 30603059200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 10594508800, zn 10936210975, zp 2048000, z, zn 25599, z, zn 1536563199, z, zp 22791321600, z, zp 6813337600, zp 11290726400, zn 3788799, z, z, z, zp 1586073600, z, zn 23532851199, z, zn 7031413919, zp 11617233664, z, zp 684067504, z, zp 2992179200, z, zp 8938803200, z, zn 23105328783, zp 43097416448, z, zp 30977603136, z, zn 946790399, z, zp 74932940800, z, zp 41684394, z, zp 181299200, z, zp 452454400, z, zn 1383714936, zp 22268168352, z, zn 719923199, z, zp 53894502400, z, zp 1041715200, z, zn 1689151999, z, zn 7154739199, zp 2083430400, z, zn 3377868799, z, zp 65871462400, z, z, zp 131742924800, z, zp 51318016000] [zp 102928, zn 106250, zp 1096, zp 20, zn 1527, zp 107771, z, z, z, zp 207598, z, zn 23, zp 6347, z, zp 1054, z, z, z, zp 149219, z, zp 1274, zn 14927, zn 82, zp 27766, z, zp 4801, z, zp 4958, z, z, z, zn 4560, z, zn 30924, z, zp 33256, zp 221429, zn 5302, zp 82826, z, zn 69533, z, zn 70583, z, zp 11613, z, z, z, zp 360951, z, zp 26518, z, zn 27410, z, zp 1481, zp 66195, zp 1700, zn 214380, z, zn 21780, z, zn 22065, z, zp 3086, z, zp 1762],
      z2 := compactPDWitness 3 (zp 1) [zp 1024000, zp 3942400, z, zp 84019200, z, zp 2690918400] [zp 855, zp 4611, zp 7903, z, z, zp 51871],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 4095999],
      nu := [zp 28076492800, zp 7568230400, zp 30603059200, z, z, z, z, zp 1965056000, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 15) 16, mHi := qint (zp 1), cLo := qmk (zp 3) 16, cHi := qmk (zp 1) 4 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 7346713600, zn 7805453123, zp 896000, z, zn 46399, z, zn 746163199, z, zp 13987968000, z, zp 4776396800, zp 8293734400, zn 2150399, z, z, z, zp 792371200, z, zn 14863411199, z, zn 5072637019, zp 7292268288, z, zp 432790768, z, zp 2736230400, z, zp 4562969600, z, zn 15077689423, zp 19932980224, z, zp 14331674368, z, zp 1366220800, z, zp 34348902400, z, zp 26195598, z, zp 162867200, z, zp 262041600, z, zn 898069364, zp 10310990976, z, zp 869862400, z, zp 24796646400, z, zp 1105766400, z, zp 240390400, z, zn 6161561599, zp 2211532800, z, zp 480998400, z, zp 30424870400, z, z, zp 60849740800, z, zp 34406630400] [zp 342849, zn 364263, zp 3075, zp 42, zn 6235, zp 341519, z, z, z, zp 564735, zn 1, zn 256, zp 20271, z, zp 2415, z, z, z, zp 406043, z, zp 10118, zn 34821, zn 2075, zp 128157, z, zp 3039, z, zp 6286, z, z, z, zp 38708, z, zn 177819, z, zp 47583, zp 652788, zn 8964, zp 213529, z, zn 56624, z, zn 100926, z, zp 39943, z, z, z, zp 973169, z, zp 157891, z, zn 39865, z, zp 4072, zp 222904, zp 10950, zn 706209, z, zn 20691, z, zn 36798, z, zp 12516, z, zp 5080],
      z2 := compactPDWitness 3 (zp 1) [zp 537600, zp 2252800, z, zp 45952000, z, zp 1236121600] [zp 623, zp 3615, zp 5722, z, z, zp 35156],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 1791999],
      nu := [zp 12818636800, zp 4689561600, zp 15533081600, z, z, z, z, zp 1140940800, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 16) [zp 8410496000, zn 8866411987, zn 7961599, z, zp 449600, z, zn 576281599, z, zp 14577177600, z, zp 5149209600, zp 9348019200, zp 18099200, z, z, z, zp 611507200, z, zn 15364326399, z, zn 5448784523, zp 7198477056, z, zp 425085616, z, zp 2874726400, z, zp 4414950400, z, zn 14550243983, zp 19676607488, z, zp 14140930816, z, zp 2046720000, z, zp 32762803200, z, zp 25829226, z, zp 169548800, z, zp 267673600, z, zn 857402072, zp 10166781312, z, zp 1383961600, z, zp 23621478400, z, zp 1187673600, z, zp 766521600, z, zn 6161561599, zp 2375347200, z, zp 1533260800, z, zp 28089664000, z, z, zp 56179328000, z, zp 32551552000] [zp 1467327, zn 1546894, zp 13098, zn 1388, zp 189704, zp 1344166, z, z, z, zp 2244365, zp 78, zp 9264, zp 79651, z, zp 12038, z, z, z, zp 1612963, z, zp 31755, zn 100541, zp 77713, zp 536428, z, zn 2882, z, zp 9821, z, z, z, zp 233456, z, zn 701048, z, zp 249160, zp 2543234, zp 64813, zp 834320, z, zp 105485, z, zn 35974, z, zp 100820, z, z, z, zp 3737038, z, zp 610721, z, zn 207793, z, zp 16084, zp 898366, zn 397802, zn 2714060, z, zp 24783, z, zn 15606, z, zp 22274, z, zp 19216],
      z2 := compactPDWitness 3 (zp 1) [zp 7782400, zn 19046399, z, zp 49638400, z, zp 1233049600] [zp 2764, zn 6891, zp 1414, z, z, zp 35113],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 15923200],
      nu := [zp 12818636800, zp 4689561600, zp 15533081600, z, z, z, z, zp 2300979200, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 870400, zn 17119, zp 128000, z, zp 8000, z, zp 102400, z, zp 153600, z, z, zp 870400, zn 409599, z, z, z, zn 358399, z, zn 409599, z, zn 23519, zp 242589952, z, zp 365072, z, zp 219494400, z, zp 236492800, z, zn 8317103, zp 369657088, z, zp 264903616, z, zp 382720000, z, zp 415846400, z, zp 871442, z, zp 358400, z, zp 153600, z, zn 459834, zp 191217312, z, zp 274534400, z, zp 299110400, z, zp 200192000, z, zp 214336000, z, zn 8345599, zp 400384000, z, zp 429107200, z, zp 236160000, z, z, zp 472320000, z, zp 17868800] [zp 761, zn 21, zp 761, zp 168, zn 532, zp 15556, z, z, z, zp 19219, zp 11, z, zp 23, z, zp 762, z, z, z, zp 13783, z, zp 971, zp 135, zn 466, zp 14093, z, zp 37, z, zp 1031, z, z, z, zp 19914, z, zp 55, z, zp 1880, zp 202, zn 531, zp 15182, z, zn 266, z, zp 109, z, zp 2227, z, z, z, zp 21637, z, zp 898, z, zn 969, z, zp 1451, z, zn 30, zn 535, z, zn 586, z, zn 764, z, zp 3612, z, zp 1820],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 409600, z, zp 29593600, z, zp 24678400] [zp 754, zp 544, zp 5385, z, z, zp 4937],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 255999],
      nu := [zp 237721600, zp 156006400, zp 109634201600, z, zp 941312000, z, zp 212830003200, z, zp 108948940800] },
    hi := {
      certScale := zp 858993459200,
      z1 := compactPDWitness 11 (zp 1) [zp 2079283200, zn 2598101599, zp 76800, z, zp 4800, z, zn 10291199, z, zp 1484800, z, zp 1558784000, zp 3248486400, zn 307199, z, z, z, zp 12748800, z, zn 2047999, z, zn 1948485983, zp 239469824, z, zp 170064, z, zp 129638400, z, zp 220160000, z, zn 1225327, zp 364902656, z, zp 261388992, z, zp 227020800, z, zp 384870400, z, zp 859254, z, zp 102400, z, zp 153600, z, zn 6166, zp 188542944, z, zp 162969600, z, zp 276377600, z, zp 71372800, z, zp 119641600, z, zn 8345599, zp 142745600, z, zp 239718400, z, zp 204006400, z, z, zp 408012800, z, zp 1169920000] [zp 45596, zn 56980, zp 1177, zp 2, zn 178, zp 15465, z, z, z, zp 19095, z, zp 5, zp 11, z, zp 758, z, z, z, zp 13689, z, zp 935, zn 225, zn 94, zp 8382, z, zp 13, z, zp 880, z, z, z, zp 11889, z, zp 238, z, zp 1028, zp 33, zn 163, zp 14234, z, zn 3, z, zp 366, z, zp 969, z, z, z, zp 20156, z, zp 503, z, zn 29, z, zp 1108, zp 34187, zn 417, zn 87, z, zn 8, z, zp 76, z, zp 42, z, zp 841],
      z2 := compactPDWitness 3 (zp 1) [zp 870400, zp 307200, z, zp 29593600, z, zp 24576000] [zp 753, zp 408, zp 5397, z, z, zp 4927],
      z3 := compactPDWitness 2 (zp 1) [zp 870400, z, zp 870400] [zp 752, z, zp 752],
      mu := [z, z, zn 153599],
      nu := [zp 237721600, zp 156006400, zp 109634201600, z, zp 912537600, z, zp 204849817600, z, zp 100118476800] } }
]
private theorem onsetB3D_batch11_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch11 = true := rfl

private def onsetB3D_batch12 : List CellPairCert := [
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1860355200, zn 2125423320, zn 857599, z, zp 58400, z, zp 416835200, z, zp 1689107200, z, zp 1270217600, zp 2428384000, zp 2096000, z, z, z, zn 475641599, z, zn 1929286399, z, zn 1453557329, zp 1143365376, z, zp 68076336, z, zp 612761600, z, zp 556662400, z, zn 2366063999, zp 1985851936, z, zp 1426929752, z, zp 1152995200, z, zp 2618774400, z, zp 4107246, z, zp 36512000, z, zp 33244800, z, zn 140809604, zp 1027247364, z, zp 810540800, z, zp 1898822400, z, zp 422072000, z, zp 677332000, z, zn 983567999, zp 844144000, z, zp 1354691200, z, zp 1805510400, z, z, zp 3611020800, z, zp 5761472000] [zp 690106, zn 788441, zp 4605, zn 317, zp 62056, zp 537444, z, z, z, zp 713003, zp 22, zp 3709, zp 31998, z, zp 3019, z, z, z, zp 512332, z, zp 22068, zp 154628, zp 32803, zp 288180, z, zp 243, z, zp 3476, z, z, z, zp 413977, z, zn 208222, z, zp 36910, zp 626587, zp 28245, zp 262264, z, zp 95, z, zp 928, z, zp 3694, z, z, z, zp 940257, z, zp 198259, z, zn 31467, z, zp 6013, zp 471197, zn 130185, zn 1111713, z, zn 481, z, zn 2708, z, zn 983, z, zp 6422],
      z2 := compactPDWitness 3 (zp 1) [zp 780800, zn 2207999, z, zp 6768000, z, zp 124918400] [zp 873, zn 2529, zp 590, z, z, zp 11176],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 1715200],
      nu := [zp 1277075200, zp 735283200, zp 2925398400, z, z, z, zp 1614620800, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1871843200, zn 2119442716, zn 2305599, z, zp 124700, z, zp 395168000, z, zp 1484620800, z, zp 1219475200, zp 2399968000, zp 5990400, z, z, z, zn 445689599, z, zn 1679849599, z, zn 1387735865, zp 1128659712, z, zp 66565232, z, zp 613283200, z, zp 476668800, z, zn 2283714815, zp 1960310432, z, zp 1408735224, z, zp 1130588800, z, zp 2267660800, z, zp 4049802, z, zp 36316800, z, zp 28601600, z, zn 134433320, zp 1012880268, z, zp 803520000, z, zp 1637504000, z, zp 417385600, z, zp 574016800, z, zn 983567999, zp 834771200, z, zp 1148060800, z, zp 1381588800, z, z, zp 2763177600, z, zp 5409657600] [zp 692234, zn 783806, zp 5879, zn 852, zp 147179, zp 516982, z, z, z, zp 708403, zp 46, zp 6149, zp 31212, z, zp 4513, z, z, z, zp 509083, z, zp 11276, zp 146140, zp 76367, zp 282187, z, zp 2952, z, zp 4394, z, z, z, zp 408568, z, zn 203440, z, zp 73356, zp 549038, zp 50778, zp 222487, z, zp 8930, z, zp 5616, z, zp 6981, z, z, z, zp 819478, z, zp 178989, z, zn 61278, z, zp 5633, zp 450983, zn 302253, zn 1044061, z, zp 2104, z, zn 760, z, zp 2422, z, zp 6939],
      z2 := compactPDWitness 3 (zp 1) [zp 5014400, zn 6259199, z, zp 7952000, z, zp 122995200] [zp 2235, zn 2799, zp 301, z, z, zp 11089],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 4611200],
      nu := [zp 1277075200, zp 735283200, zp 2925398400, z, z, z, zp 1852211200, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 6062425600, zn 6604447899, zn 1651199, z, zp 101600, z, zp 501235200, z, zp 7944153600, z, zp 3790361600, zp 7195443200, zp 3776000, z, z, z, zn 545177599, z, zn 8653683199, z, zn 4133484839, zp 4473065728, z, zp 266293008, z, zp 2005427200, z, zp 2398592000, z, zn 9255131247, zp 9542236352, z, zp 6859262864, z, zp 2859340800, z, zp 14670451200, z, zp 16068338, z, zp 119411200, z, zp 143065600, z, zn 550874314, zp 4936036248, z, zp 1983462400, z, zp 10611084800, z, zp 940921600, z, zp 1733296000, z, zn 3836019199, zp 1881843200, z, zp 3466700800, z, zp 11699123200, z, z, zp 23398246400, z, zp 21516377600] [zp 311445, zn 339293, zp 2394, zn 84, zp 13213, zp 267195, z, z, z, zp 390736, zp 5, zp 740, zp 15909, z, zp 1520, z, z, z, zp 280876, z, zp 9185, zp 25750, zp 5866, zp 119806, z, zp 46, z, zp 1653, z, z, z, zp 117085, z, zn 125309, z, zp 26395, zp 408119, zp 5565, zp 143485, z, zp 27, z, zp 363, z, zp 2130, z, z, z, zp 600731, z, zp 113957, z, zn 22336, z, zp 2843, zp 194724, zn 28007, zn 552761, z, zn 114, z, zn 1289, z, zn 534, z, zp 3278],
      z2 := compactPDWitness 3 (zp 1) [zp 819200, zn 3980799, z, zp 26547200, z, zp 594828800] [zp 862, zn 4617, zp 2269, z, z, zp 24388],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 3302400],
      nu := [zp 6136486400, zp 2876569600, zp 8318963200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 16) [zp 6561433600, zn 6999040139, zn 6086399, z, zp 310800, z, zp 502297600, z, zp 7835187200, z, zp 3684275200, zp 7466380800, zp 14336000, z, z, z, zn 532313599, z, zn 8355417599, z, zn 3946314567, zp 4415534336, z, zp 260482896, z, zp 2036096000, z, zp 2171507200, z, zn 8932727599, zp 9419506624, z, zp 6769641168, z, zp 2846387200, z, zp 13759347200, z, zp 15843606, z, zp 120396800, z, zp 131430400, z, zn 525929062, zp 4867000776, z, zp 2005824000, z, zp 9923174400, z, zp 978227200, z, zp 1606928000, z, zn 3836019199, zp 1956454400, z, zp 3213964800, z, zp 10456115200, z, z, zp 20912230400, z, zp 20129024000] [zp 1296036, zn 1382488, zp 9995, zn 1201, zp 200900, zp 1044029, z, z, z, zp 1552860, zp 61, zp 8492, zp 62238, z, zp 9560, z, z, z, zp 1116023, z, zp 20621, zp 99217, zp 89394, zp 482171, z, zp 4943, z, zp 7642, z, z, z, zp 469247, z, zn 494616, z, zp 189722, zp 1547649, zp 62031, zp 522308, z, zp 54110, z, zp 21801, z, zp 38377, z, z, z, zp 2268326, z, zp 428105, z, zn 157505, z, zp 11315, zp 727738, zn 416904, zn 2109278, z, zp 14009, z, zp 1131, z, zp 12725, z, zp 13511],
      z2 := compactPDWitness 3 (zp 1) [zp 7552000, zn 15027199, z, zp 30976000, z, zp 589977600] [zp 2735, zn 5494, zp 839, z, z, zp 24288],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 12172800],
      nu := [zp 6136486400, zp 2876569600, zp 8318963200, z, z, z, z, zp 12800, z] } },
  { cell := { pLo := qmk (zp 19) 8, pHi := some (qmk (zp 5) 2), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 108800, zp 2896, zp 19200, z, zp 1200, z, zn 12799, z, zp 320000, z, zp 64000, zp 108800, zn 44799, z, z, z, zp 6400, z, zn 345599, z, zn 12719, zp 7512167680, z, zp 449264080, z, zp 2789395200, z, zp 23072000, z, zn 17045708879, zp 553311296, z, zp 397066672, z, zp 980352000, z, zp 166380800, z, zp 26985530, z, zp 166899200, z, zp 166400, z, zn 1019840724, zp 286218504, z, zp 684313600, z, zp 136531200, z, zp 1036464000, z, zn 1044799, z, zn 6332671999, zp 2072928000, z, zn 2035199, z, zp 156419200, z, z, zp 312838400, z, zp 38696288000] [zp 4321, zp 172, zp 4317, zp 1138, zn 2701, zp 1386758, z, z, z, zp 376349, zp 71, zn 2, zp 82936, z, zp 4561, z, z, z, zp 270093, z, zp 17684, zn 757, zp 410, zp 514933, z, zp 4388, z, zp 12238, z, z, z, zp 666855, z, zn 278686, z, zp 91096, zp 18960, zn 21246, zp 4202, z, zn 67383, z, zn 172628, z, zp 69744, z, z, z, zp 113176, z, zp 247914, z, zn 75768, z, zp 8154, zp 3792, zn 904, zn 3146697, z, zn 23319, z, zn 58848, z, zp 20096, z, zp 10240],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 44800, z, zp 40492800, z, zp 35833600] [zp 266, zp 168, zp 6358, z, z, zp 5983],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 38399],
      nu := [zp 355827200, zp 4830976000, zp 38400, zp 1429817600, z, z, z, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 22969600, zn 22859247, zn 3199, z, zn 199, z, z, z, z, z, zp 6400, zp 22969600, zp 6400, z, z, z, z, z, z, z, zn 12143, zp 7415548160, z, zp 437807760, z, zp 3055558400, z, zp 89600, z, zn 15368744079, zp 546194752, z, zp 392484464, z, zp 1172230400, z, zp 774400, z, zp 26608110, z, zp 180563200, z, zp 492800, z, zn 907114584, zp 282215448, z, zp 842720000, z, zp 416000, z, zp 1259200000, z, zp 158400, z, zn 6332671999, zp 2518400000, z, zp 371200, z, zp 467200, z, z, zp 934400, z, zp 31852435200] [zp 19156, zn 19093, zp 1540, zn 2, zp 33, zp 344453, z, z, z, zp 93480, z, zn 1, zp 20336, z, zp 3404, z, z, z, zp 67177, z, zp 1439, z, z, zp 141932, z, zp 774, z, zp 1166, z, z, z, zp 200638, z, zp 3596, z, zp 5021, z, z, zp 4, z, zp 2292, z, zp 145, z, zp 1275, z, z, z, zp 133, z, zn 1562, z, zn 2993, z, zp 1717, zp 5, zn 59, zn 713883, z, zp 1164, z, zn 606, z, zp 307, z, zp 2419],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zn 6399, z, zp 51328000, z, zp 34323200] [zp 266, zn 23, zp 7162, z, z, zp 5855],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 6400],
      nu := [zp 355827200, zp 4830976000, zp 38400, z, zp 764358400, z, zp 45331200, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 5) 2), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 10688896000, zn 15474601839, zn 17395199, z, zp 1165600, z, zp 5834291200, z, zp 7602201600, z, zp 12298752000, zp 22404428800, zp 53145600, z, z, z, zn 8428236799, z, zn 10997119999, z, zn 17865316319, zp 12457714560, z, zp 743048760, z, zp 8265548800, z, zp 4109286400, z, zn 26458504623, zp 15341565312, z, zp 11033572384, z, zp 16321049600, z, zp 14413542400, z, zp 44751135, z, zp 494208000, z, zp 246656000, z, zn 1575678074, zp 7935930288, z, zp 11738342400, z, zp 10366438400, z, zp 8681996800, z, zp 6887571200, z, zn 10849177599, zp 17363993600, z, zp 15334195200, z, zp 6771225600, z, z, zp 13542451200, z, zp 70263372800] [zp 413546, zn 598708, zp 3987, zn 672, zp 112210, zp 432122, z, z, z, zp 495442, zp 45, zp 6772, zp 25754, z, zp 2148, z, z, z, zp 356323, z, zp 2619, zp 225728, zp 73579, zp 287290, z, zn 12, z, zp 2710, z, z, z, zp 527078, z, zp 1355, z, zp 2850, zp 294128, zp 35865, zp 143298, z, zn 69, z, zp 562, z, zp 2330, z, z, z, zp 465477, z, zp 1219, z, zp 974, z, zp 2453, zp 475836, zn 240162, zn 916562, z, zn 309, z, zn 2183, z, zn 254, z, zp 4600],
      z2 := compactPDWitness 3 (zp 1) [zp 43827200, zn 55398399, z, zp 71116800, z, zp 945203200] [zp 6609, zn 8381, zp 843, z, z, zp 30742],
      z3 := compactPDWitness 2 (zp 1) [zp 1559270400, z, zp 435200] [zp 39486, z, zp 532],
      mu := [z, z, zp 34790400],
      nu := [zp 9865958400, zp 8011392000, zp 17977676800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 10571110400, zn 15148241199, zn 35635199, z, zp 2252800, z, zp 3826739200, z, zp 6879590400, z, zp 11790822400, zp 21711436800, zp 127513600, z, z, z, zn 5440051199, z, zn 9838207999, z, zn 17056320863, zp 12297486720, z, zp 727082520, z, zp 7279308800, z, zp 3678694400, z, zn 25533864815, zp 15144246144, z, zp 10874805408, z, zp 12858675200, z, zp 12709657600, z, zp 44125245, z, zp 432793600, z, zp 221670400, z, zn 1504326614, zp 7824938256, z, zp 9146163200, z, zp 9216179200, z, zp 5711052800, z, zp 4687289600, z, zn 10849177599, zp 11422105600, z, zp 10279116800, z, zp 5594713600, z, z, zp 11189427200, z, zp 66007244800] [zp 411261, zn 589338, zp 7800, zn 1385, zp 156810, zp 414929, z, z, z, zp 492246, zp 88, zp 6622, zp 25535, z, zp 2803, z, z, z, zp 353476, z, zp 15862, zp 148878, zp 89600, zp 247332, z, zp 999, z, zp 2766, z, z, z, zp 417960, z, zn 88264, z, zp 16444, zp 267649, zp 41585, zp 127032, z, zp 1492, z, zp 1089, z, zp 2734, z, z, z, zp 413116, z, zp 90302, z, zn 13956, z, zp 3806, zp 458719, zn 328239, zn 859024, z, zn 346, z, zn 1918, z, zp 176, z, zp 4597],
      z2 := compactPDWitness 3 (zp 1) [zp 211379200, zn 131993599, z, zp 83020800, z, zp 966758400] [zp 14534, zn 9081, zp 624, z, z, zp 31090],
      z3 := compactPDWitness 2 (zp 1) [zp 904755200, z, zp 435200] [zp 30077, z, zp 532],
      mu := [z, z, zp 71270400],
      nu := [zp 9865958400, zp 8011392000, zp 17977676800, z, z, z, z, z, z] } }
]
private theorem onsetB3D_batch12_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch12 = true := rfl

private def onsetB3D_batch13 : List CellPairCert := [
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 5) 2), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 16) [zp 7961996800, zn 10006270975, zn 5855999, z, zp 389200, z, zp 2896793600, z, zp 5615616000, z, zp 6855475200, zp 12575961600, zp 15680000, z, z, z, zn 3635507199, z, zn 7054246399, z, zn 8633521919, zp 5595531904, z, zp 333567144, z, zp 3461401600, z, zp 2273740800, z, zn 11882410191, zp 7771875072, z, zp 5579357504, z, zp 6782604800, z, zp 8482726400, z, zp 20100509, z, zp 206617600, z, zp 136076800, z, zn 707734704, zp 4020258528, z, zp 4785996800, z, zp 6176652800, z, zp 3198124800, z, zp 3453187200, z, zn 4857868799, zp 6396249600, z, zp 6906483200, z, zp 4888358400, z, z, zp 9776716800, z, zp 31115584000] [zp 1427674, zn 1794250, zp 9591, zn 1049, zp 222079, zp 1176060, z, z, z, zp 1410525, zp 70, zp 13055, zp 70144, z, zp 6086, z, z, z, zp 1012612, z, zp 61517, zp 519432, zp 135638, zp 728315, z, zn 10, z, zp 7270, z, z, z, zp 1230993, z, zn 346303, z, zp 46389, zp 1006951, zp 87109, zp 479389, z, zp 290, z, zp 1747, z, zp 6857, z, z, z, zp 1539553, z, zp 361742, z, zn 39794, z, zp 12608, zp 1229273, zn 475101, zn 2495701, z, zn 650, z, zn 5509, z, zn 1670, z, zp 13235],
      z2 := compactPDWitness 3 (zp 1) [zp 8640000, zn 16435199, z, zp 32307200, z, zp 499097600] [zp 2926, zn 5616, zp 827, z, z, zp 22339],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 11712000],
      nu := [zp 4997990400, zp 3598412800, zp 8687820800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 16) [zp 8013427200, zn 9946497791, zn 14188799, z, zp 828400, z, zp 2077849600, z, zp 5095283200, z, zp 6599014400, zp 12347072000, zp 42252800, z, z, z, zn 2565516799, z, zn 6316582399, z, zn 8242569983, zp 5523563648, z, zp 326265928, z, zp 3163865600, z, zp 2014528000, z, zn 11466793743, zp 7671915264, z, zp 5511088448, z, zp 5609728000, z, zp 7559180800, z, zp 19819383, z, zp 187699200, z, zp 120857600, z, zn 675686340, zp 3964031136, z, zp 3975513600, z, zp 5480332800, z, zp 2355993600, z, zp 2482614400, z, zn 4857868799, zp 4711987200, z, zp 4965337600, z, zp 3983366400, z, z, zp 7966732800, z, zp 29192192000] [zp 1432278, zn 1777799, zp 16069, zn 2535, zp 392560, zp 1122455, z, z, z, zp 1401425, zp 148, zp 16381, zp 68683, z, zp 8344, z, z, z, zp 1006717, z, zp 35973, zp 371387, zp 216557, zp 646690, z, zp 3808, z, zp 8276, z, z, z, zp 1024736, z, zn 386061, z, zp 84396, zp 910712, zp 125652, zp 417569, z, zp 7949, z, zp 5253, z, zp 9131, z, z, z, zp 1380845, z, zp 357077, z, zn 71338, z, zp 11830, zp 1179483, zn 822186, zn 2325038, z, zp 1118, z, zn 4179, z, zp 1976, z, zp 13500],
      z2 := compactPDWitness 3 (zp 1) [zp 51481600, zn 43967999, z, zp 37913600, z, zp 485696000] [zp 7170, zn 6131, zp 486, z, z, zp 22037],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 28377600],
      nu := [zp 4997990400, zp 3598412800, zp 8687820800, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 5) 2, pHi := some (qint (zp 3)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 16) [zp 435200, zn 15359, zp 38400, z, zp 2400, z, zn 25599, z, zp 384000, z, zp 51200, zp 435200, zn 51199, z, z, z, zp 25600, z, zn 409599, z, z, zp 26755792768, z, zp 1599737848, z, zp 9991168000, z, zp 74316800, z, zn 65510938335, zp 1906365312, z, zp 1368884384, z, zp 3474560000, z, zp 518425600, z, zp 96113303, z, zp 597811200, z, zp 332800, z, zn 3918465429, zp 986130288, z, zp 2441753600, z, zp 419276800, z, zp 3736883200, z, zn 24838399, z, zn 24482534399, zp 7473766400, z, zn 49459199, z, zp 504883200, z, z, zp 1009766400, z, zp 160470630400] [zp 8662, zn 453, zp 8650, zp 1135, zn 1455, zp 2617144, z, z, z, zp 698565, zp 71, zp 4, zp 156481, z, zp 9076, z, z, z, zp 501649, z, zp 27592, zn 756, zp 718, zp 977302, z, zp 12193, z, zp 36554, z, z, z, zp 1273306, z, zn 495203, z, zp 216128, zp 11349, zn 11526, zp 7258, z, zn 115832, z, zn 328903, z, zp 85463, z, z, z, zp 189985, z, zp 435955, z, zn 178985, z, zp 16628, zp 1513, zp 79, zn 6408053, z, zn 42940, z, zn 120310, z, zp 22807, z, zp 21024],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 51200, z, zp 144998400, z, zp 121779200] [zp 532, zp 96, zp 12035, z, z, zp 11028],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 76799],
      nu := [zp 1225958400, zp 17206297600, z, z, z, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 104601600, zn 104202239, z, z, z, z, z, z, z, z, z, zp 104601600, z, z, z, z, z, z, z, z, z, zp 26411666816, z, zp 1562434776, z, zp 10493619200, z, zp 153600, z, zn 61620148319, zp 1881846144, z, zp 1352197408, z, zp 3959910400, z, zp 1766400, z, zp 94769061, z, zp 621235200, z, zp 1126400, z, zn 3644687885, zp 972338256, z, zp 2846592000, z, zp 947200, z, zp 4169830400, z, zp 339200, z, zn 24482534399, zp 8339660800, z, zp 896000, z, zp 1088000, z, z, zp 2176000, z, zp 143766758400] [zp 40883, zn 40780, zp 2880, z, z, zp 650065, z, z, z, zp 173515, z, z, zp 38456, z, zp 5933, z, z, z, zp 124688, z, zp 2848, z, z, zp 258279, z, zp 1243, z, zp 2374, z, z, z, zp 365148, z, zp 5581, z, zp 8235, z, z, zp 4, z, zp 3013, z, zp 297, z, zp 2450, z, z, z, zp 163, z, zn 1808, z, zn 4254, z, zp 3343, z, z, zn 1516651, z, zp 1602, z, zn 1539, z, zp 556, z, zp 5197],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, z, z, zp 176588800, z, zp 118374400] [zp 532, z, zp 13283, z, z, zp 10873],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, z],
      nu := [zp 1225958400, zp 17206297600, z, z, zp 3082803200, z, zp 208358400, z, z] } },
  { cell := { pLo := qint (zp 3), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 435200, zn 2559, zp 89600, z, zp 5600, z, zn 179199, z, zp 1356800, z, zp 358400, zp 435200, zn 230399, z, z, z, zp 153600, z, zn 1407999, z, z, zp 18473499520, z, zp 1103419320, z, zp 7053465600, z, zp 44185600, z, zn 57626729023, zp 1278951424, z, zp 918919168, z, zp 2453606400, z, zp 278937600, z, zp 66361295, z, zp 421734400, z, zp 76800, z, zn 3443362299, zp 661579776, z, zp 1741465600, z, zp 219289600, z, zp 2700966400, z, zn 28767999, z, zn 22025497599, zp 5401932800, z, zn 57318399, z, zp 284096000, z, z, zp 568192000, z, zp 179833984000] [zp 2159, zn 18, zp 2159, zp 664, zn 1701, zp 543664, z, z, z, zp 143042, zp 42, z, zp 32474, z, zp 2224, z, z, z, zp 102786, z, zp 4240, zn 1327, zp 1127, zp 207588, z, zp 3004, z, zp 10402, z, z, z, zp 274449, z, zn 81648, z, zp 66631, zp 10057, zn 10347, zp 1256, z, zn 17969, z, zn 61715, z, zp 14201, z, z, z, zp 31201, z, zp 71146, z, zn 55095, z, zp 4227, zp 2657, zp 23, zn 1695954, z, zn 9112, z, zn 30442, z, zp 4265, z, zp 6553],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 230400, z, zp 102348800, z, zp 80588800] [zp 532, zp 433, zp 10100, z, z, zp 8969],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 179199],
      nu := [zp 822476800, zp 11880064000, z, z, z, z, z, z, z] },
    hi := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 16) [zp 62899200, zn 62489599, z, z, z, z, z, z, z, z, z, zp 62899200, z, z, z, z, z, z, z, z, z, zp 18235898240, z, zp 1077650840, z, zp 7369241600, z, zp 51200, z, zn 54503075135, zp 1262501888, z, zp 907030016, z, zp 2741196800, z, zp 1075200, z, zp 65433165, z, zp 435814400, z, zp 640000, z, zn 3220602059, zp 652326912, z, zp 1970355200, z, zp 563200, z, zp 2978547200, z, zp 185600, z, zn 22025497599, zp 5957094400, z, zp 588800, z, zp 742400, z, z, zp 1484800, z, zp 162902041600] [zp 126750, zn 126211, zp 11663, z, z, zp 2160637, z, z, z, zp 568475, z, z, zp 127684, z, zp 20273, z, z, z, zp 408461, z, zp 10901, z, z, zp 873134, z, zp 4110, z, zp 9565, z, z, z, zp 1234437, z, zp 17615, z, zp 28898, z, z, zp 6, z, zp 8043, z, zp 958, z, zp 9367, z, z, z, zp 484, z, zn 4915, z, zn 12469, z, zp 12786, z, z, zn 6457718, z, zp 3583, z, zn 9239, z, zp 2050, z, zp 25575],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, z, z, zp 124185600, z, zp 79692800] [zp 532, z, zp 11137, z, z, zp 8919],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, z],
      nu := [zp 822476800, zp 11880064000, z, z, zp 2138700800, z, zp 124953600, z, z] } }
]
private theorem onsetB3D_batch13_valid : checkTransverseCellBatch onsetB3DSpec onsetB3D_batch13 = true := rfl

def onsetB3DCerts : List CellPairCert := onsetB3D_batch0 ++ onsetB3D_batch1 ++ onsetB3D_batch2 ++ onsetB3D_batch3 ++ onsetB3D_batch4 ++ onsetB3D_batch5 ++ onsetB3D_batch6 ++ onsetB3D_batch7 ++ onsetB3D_batch8 ++ onsetB3D_batch9 ++ onsetB3D_batch10 ++ onsetB3D_batch11 ++ onsetB3D_batch12 ++ onsetB3D_batch13

theorem onsetB3DCerts_valid : checkTransverseCellBatch onsetB3DSpec onsetB3DCerts = true :=
  (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append onsetB3D_batch0_valid onsetB3D_batch1_valid) onsetB3D_batch2_valid) onsetB3D_batch3_valid) onsetB3D_batch4_valid) onsetB3D_batch5_valid) onsetB3D_batch6_valid) onsetB3D_batch7_valid) onsetB3D_batch8_valid) onsetB3D_batch9_valid) onsetB3D_batch10_valid) onsetB3D_batch11_valid) onsetB3D_batch12_valid) onsetB3D_batch13_valid)

def onsetB3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.splitP (qint (zp 2)) (.splitM (qmk (zp 1) 2) (.splitP (qint (zp 1)) (.leaf 1) (.splitC (qmk (zp 1) 2) (.leaf 2) (.leaf 3))) (.splitC (qmk (zp 1) 2) (.splitM (qmk (zp 3) 4) (.leaf 4) (.splitP (qint (zp 1)) (.leaf 5) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 7) 8) (.leaf 6) (.splitC (qmk (zp 1) 8) (.leaf 7) (.leaf 8))) (.splitM (qmk (zp 7) 8) (.leaf 9) (.leaf 10))))) (.splitP (qint (zp 1)) (.leaf 11) (.splitM (qmk (zp 3) 4) (.leaf 12) (.leaf 13))))) (.splitP (qint (zp 3)) (.splitP (qmk (zp 5) 2) (.splitP (qmk (zp 9) 4) (.splitP (qmk (zp 17) 8) (.splitM (qmk (zp 1) 2) (.leaf 14) (.splitC (qmk (zp 1) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 15) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 16) (.splitC (qmk (zp 1) 16) (.leaf 17) (.leaf 18))) (.splitM (qmk (zp 7) 8) (.leaf 19) (.leaf 20)))) (.splitM (qmk (zp 3) 4) (.leaf 21) (.leaf 22))) (.splitM (qmk (zp 3) 4) (.leaf 23) (.leaf 24)))) (.splitM (qmk (zp 1) 2) (.leaf 25) (.splitC (qmk (zp 1) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 26) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 27) (.splitM (qmk (zp 15) 16) (.leaf 28) (.leaf 29))) (.splitM (qmk (zp 7) 8) (.leaf 30) (.splitM (qmk (zp 15) 16) (.leaf 31) (.leaf 32))))) (.splitM (qmk (zp 3) 4) (.leaf 33) (.splitM (qmk (zp 7) 8) (.leaf 34) (.leaf 35)))) (.splitM (qmk (zp 3) 4) (.leaf 36) (.leaf 37))))) (.splitM (qmk (zp 1) 2) (.leaf 38) (.splitC (qmk (zp 1) 2) (.splitP (qmk (zp 19) 8) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 39) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 40) (.splitM (qmk (zp 15) 16) (.leaf 41) (.leaf 42))) (.splitM (qmk (zp 7) 8) (.leaf 43) (.splitM (qmk (zp 15) 16) (.leaf 44) (.splitC (qmk (zp 3) 16) (.leaf 45) (.leaf 46)))))) (.splitM (qmk (zp 3) 4) (.leaf 47) (.splitM (qmk (zp 7) 8) (.leaf 48) (.leaf 49)))) (.leaf 50)) (.splitM (qmk (zp 3) 4) (.leaf 51) (.leaf 52))))) (.leaf 53)) (.leaf 54))) (.leaf 0))

theorem onsetB3D_spec_ok : checkIntervalSpecB onsetB3DSpec = true := rfl
theorem onsetB3D_cover_ok : checkCoverTreeB (onsetB3DCerts.map CellPairCert.cell) fullParameterDomainBox onsetB3DTree = true := rfl

theorem onsetB3D_excludes_all_cells {x : ℝ}
    (hxLo : ((onsetB3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((onsetB3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified onsetB3DSpec onsetB3DCerts x :=
  certified_transverse_interval_of_batch onsetB3D_spec_ok onsetB3D_cover_ok onsetB3DCerts_valid hxLo hxHi

end TruthMines.ThreeDimDirichletEigenvalueRatios

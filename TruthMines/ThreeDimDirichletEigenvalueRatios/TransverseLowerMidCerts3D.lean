import TruthMines.ThreeDimDirichletEigenvalueRatios.TransverseBatching3D

/-!
# Certified 3D Transverse Semidefinite Certificates (`TransverseLowerMidCerts3D`)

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

def lowerMid3DSpec : IntervalSpec :=
  { xLo := qmk (zp 127) 100, xHi := qmk (zp 7) 5,
    tLo := qmk (zp 507) 200, tHi := qmk (zp 62) 25,
    beta := qmk (zp 3) 2,
    alpha := (qint (zp 1), qmk (zp 3) 4),
    gamma := (qint (zp 1), qmk (zp 1) 8) }

private def lowerMid3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 16) [zp 329766400, zn 329562239, zn 31999, z, zn 16799, z, zn 12799, z, z, z, zp 102400, zp 329779200, z, z, z, z, z, z, zn 12799, z, z, zp 8510368896, z, zp 589991312, z, zp 1353280000, z, zp 2913100800, z, zn 14920355967, zp 891803072, z, zp 639917904, z, zp 333388800, z, zp 1986291200, z, zp 71412239, z, zp 128742400, z, zp 2444800, z, zn 1809919999, zp 460789128, z, zp 261632000, z, zp 1409638400, z, zp 255673600, z, zp 233244800, z, zn 3266636799, zp 511347200, z, zp 466598400, z, zp 2311321600, z, z, zp 4622643200, z, zp 46012083200] [zp 290521, zn 290401, zp 8491, zn 27, zn 963, zp 1476020, z, z, z, zp 477790, zn 14, zn 505, zp 102327, z, zp 88275, z, z, z, zp 342868, z, zp 19642, zn 10, zn 385, zp 234712, z, zp 101279, z, zp 9351, z, z, z, zp 178630, z, zp 291789, z, zp 117633, z, zn 385, zp 505246, z, zn 578584, z, zn 29755, z, zp 27571, z, z, z, zp 1064254, z, zn 205224, z, zn 91603, z, zp 15266, zp 90, zp 3086, zn 2587774, z, zn 2249072, z, zn 116909, z, zp 98094, z, zp 29434],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 12800, z, zp 947609600, z, zp 57868800] [zp 376, zp 34, zp 30782, z, z, zp 7602],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 64000],
      nu := [zp 580979200, zp 31519884800, z, zp 28958720000, z, zp 617382400, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 858112000, zn 857897599, zn 76799, z, zn 9599, z, zn 25599, z, z, z, zp 89600, zp 858112000, z, z, z, z, z, z, z, z, z, zp 12607953920, z, zp 1173767040, z, zp 2956121600, z, zp 1372902400, z, zn 10888796159, zp 859849216, z, zp 587517312, z, zp 645465600, z, zp 919155200, z, zp 135437005, z, zp 344896000, z, zp 12032000, z, zn 1279433599, zp 442815084, z, zp 670041600, z, zp 508339200, z, zp 880460800, z, zp 10947200, z, zn 3266636799, zp 1760921600, z, zp 22003200, z, zp 666432000, z, z, zp 1332864000, z, zp 12125324800] [zp 117169, zn 117149, zp 2129, zn 9, zn 576, zp 449139, z, z, z, zp 117288, zn 0, zn 71, zp 41814, z, zp 20431, z, z, z, zp 80147, z, zp 25697, zn 2, zn 191, zp 105308, z, zp 54574, z, zp 4258, z, z, z, zp 88052, z, zp 142569, z, zp 9725, z, z, zp 48908, z, zn 90671, z, zn 6317, z, zp 2902, z, z, z, zp 125388, z, zn 74564, z, zn 5969, z, zp 2640, zp 12, zp 673, zn 387898, z, zn 208083, z, zn 14410, z, zp 4427, z, zp 3471],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, z, z, zp 804454400, z, zp 114739200] [zp 376, z, zp 28362, z, z, zp 10708],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 153600],
      nu := [zp 580979200, zp 31519884800, z, zp 20470937600, z, zp 1745267200, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 1) [zp 108800, zp 6696, zp 3200, z, zp 400, z, z, z, z, z, z, zp 108800, zn 25599, z, z, z, zn 12799, z, zn 6399, z, zp 664, zp 7790432, z, zp 52204, z, zp 2988800, z, zp 2099200, z, zn 550687, zp 893984, z, zp 526488, z, zp 1369600, z, zp 992000, z, zp 111813, z, zp 25600, z, zp 6400, z, zn 64515, zp 461916, z, zp 915200, z, zp 672000, z, zp 1270400, z, zp 808000, z, zn 255999, zp 2540800, z, zp 1670400, z, zp 704000, z, z, zp 1408000, z, zp 1049600] [zp 271, zp 25, zp 270, zp 12, zn 95, zp 2783, z, z, z, zp 927, zp 1, z, zp 19, z, zp 276, z, z, z, zp 568, z, zp 322, z, zn 46, zp 1072, z, zp 20, z, zp 287, z, z, z, zp 1478, z, zp 234, z, zp 515, z, zn 23, zp 753, z, zn 27, z, zn 1, z, zp 315, z, z, z, zp 1071, z, zp 198, z, zp 81, z, zp 425, z, zp 2, zn 197, z, zn 220, z, zn 136, z, zp 452, z, zp 838],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 25600, z, zp 1843200, z, zp 288000] [zp 266, zp 96, zp 1340, z, z, zp 500],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 6399],
      nu := [zp 582400, zp 5075200, zp 22965049600, z, zp 11808000, z, zp 17624774400, z, zp 14525395200] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 198438400, zn 280340223, z, z, z, z, zn 486399, z, zp 38400, z, zp 198233600, zp 396659200, zn 25599, z, z, z, zp 691200, z, zn 51199, z, zn 280333183, zp 15022592, z, zp 28224, z, zp 2304000, z, zp 4531200, z, zn 108031, zp 1723904, z, zp 1004928, z, zp 1139200, z, zp 2112000, z, zp 214903, z, z, z, zp 12800, z, zn 703, zp 887796, z, zp 755200, z, zp 1408000, z, zp 576000, z, zp 707200, z, zn 511999, zp 1152000, z, zp 1523200, z, zp 1606400, z, z, zp 3212800, z, zp 198438400] [zp 14084, zn 19903, zp 636, z, zn 39, zp 3867, z, z, z, zp 1286, z, z, zp 7, z, zp 381, z, z, z, zp 781, z, zp 455, zn 34, zp 6, zp 596, z, zn 10, z, zp 387, z, z, z, zp 886, z, zp 138, z, zp 528, zp 3, zp 5, zp 1172, z, zp 11, z, zp 23, z, zp 403, z, z, z, zp 1642, z, zp 274, z, zp 58, z, zp 606, zp 14075, zn 288, zn 30, z, zn 0, z, zn 14, z, zn 0, z, zp 430],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 25600, z, zp 3699200, z, zp 576000] [zp 376, zp 68, zp 1902, z, z, zp 707],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, z],
      nu := [zp 1164800, zp 10150400, zp 45930099200, z, zp 21913600, z, zp 33424294400, z, zp 24241587200] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 4, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 64) [zp 181612800, zn 916883976, zp 3200, z, zp 400, z, zn 286399, z, zp 520000, z, zp 898724800, zp 4629652800, zn 36799, z, z, z, zp 1414400, z, zn 2636799, z, zn 4537925897, zp 3772416, z, zp 283552, z, zp 4736000, z, zp 2276800, z, zn 3985607, zp 5518632, z, zp 3938174, z, zp 8118400, z, zp 3942400, z, zp 54144, z, zp 360000, z, zp 182400, z, zn 388607, zp 2851443, z, zp 5822400, z, zp 2827200, z, zp 6014400, z, zp 2881200, z, zn 6494399, zp 12028800, z, zp 5828800, z, zp 1428800, z, z, zp 2857600, z, zp 4453603200] [zp 862467, zn 4354433, zp 43841, zp 15, zn 1928, zp 124144, z, z, z, zp 150226, zp 2, zp 189, zp 9358, z, zp 9887, z, z, z, zp 107376, z, zp 10649, zn 1359, zn 2949, zp 156214, z, zp 1335, z, zp 13545, z, z, z, zp 221353, z, zp 7558, z, zp 13396, zp 2470, zn 1066, zp 75104, z, zp 4496, z, zp 4676, z, zp 11227, z, z, z, zp 107492, z, zp 3581, z, zp 4041, z, zp 9204, zp 4268194, zn 40500, zn 132652, z, zn 35478, z, zn 10744, z, zn 36632, z, zp 49931],
      z2 := compactPDWitness 3 (zp 1) [zp 30400, zp 36800, z, zp 376000, z, zp 401600] [zp 145, zp 253, zp 550, z, z, zp 626],
      z3 := compactPDWitness 2 (zp 1) [zp 80000, z, zp 27200] [zp 265, z, zp 133],
      mu := [z, z, zn 6399],
      nu := [zp 3595200, zp 2457600, zp 4783057600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 395632000, zn 1773194191, zp 153600, z, zp 22400, z, zn 2924799, z, zp 185600, z, zp 1728352000, zp 7948636800, zp 352000, z, z, z, zp 13142400, z, zn 729599, z, zn 7748550111, zp 7274496, z, zp 603712, z, zp 188800, z, zp 755200, z, zn 7134975, zp 10641792, z, zp 7579744, z, zp 684800, z, zp 1449600, z, zp 104064, z, zp 16000, z, zp 64000, z, zn 567151, zp 5480433, z, zp 496000, z, zp 1033600, z, zp 80000, z, zp 18400, z, zn 12988799, zp 160000, z, zp 64000, z, zp 132800, z, z, zp 265600, z, zp 7559996800] [zp 318241, zn 1426396, zp 15476, zp 124, zp 17211, zp 39516, z, z, z, zp 52151, zp 18, zp 1661, zp 3188, z, zp 3033, z, z, z, zp 37207, z, zp 3754, zn 2352, zp 547, zp 992, z, zp 22, z, zp 3023, z, z, z, zp 3362, z, zp 507, z, zp 4988, zp 149, zp 1692, zp 4155, z, zp 108, z, zp 4, z, zp 3052, z, z, z, zp 7116, z, zn 41, z, zn 1505, z, zp 3251, zp 1390324, zn 30684, zn 37205, z, zn 224, z, zn 100, z, zn 340, z, zp 5153],
      z2 := compactPDWitness 3 (zp 1) [zp 278400, zn 355199, z, zp 611200, z, zp 803200] [zp 510, zn 696, zp 328, z, z, zp 886],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 307199],
      nu := [zp 7190400, zp 4915200, zp 9566115200, z, zp 1542400, z, z, z, zp 6400] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 4, mHi := qmk (zp 1) 2, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 2350422400, zn 4689086929, zp 1600, z, zp 200, z, zp 7184000, z, zp 12576000, z, zp 4057504000, zp 9354985600, zn 3199, z, z, z, zn 14326399, z, zn 25087999, z, zn 8094901979, zp 17732320, z, zp 1883740, z, zp 32073600, z, zp 22393600, z, zn 17137455, zp 80576448, z, zp 57862736, z, zp 96851200, z, zp 67702400, z, zp 254505, z, zp 3417600, z, zp 2387200, z, zn 1826659, zp 41633352, z, zp 69596800, z, zp 48649600, z, zp 58268800, z, zp 40668000, z, zn 18697599, zp 116537600, z, zp 81427200, z, zp 28488000, z, z, zp 56976000, z, zp 7021254400] [zp 775696, zn 1547521, zp 6826, zp 1, z, zp 67343, z, z, z, zp 143608, z, zp 15, zp 7161, z, zp 3069, z, z, z, zp 103148, z, zp 3758, zp 2371, zp 216, zp 121926, z, zp 584, z, zp 6347, z, z, z, zp 172650, z, zp 2178, z, zp 4029, zp 4150, zp 48, zp 85128, z, zp 496, z, zp 3383, z, zp 3567, z, z, z, zp 120689, z, zp 1454, z, zp 1295, z, zp 3439, zp 1339083, zn 4931, zn 65157, z, zn 340, z, zn 2472, z, zn 615, z, zp 4019],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 3200, z, zp 665600, z, zp 5139200] [zp 188, zp 17, zp 804, z, z, zp 2263],
      z3 := compactPDWitness 2 (zp 1) [zp 118400, z, zp 54400] [zp 315, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 52492800, zp 11552000, zp 8532176000, z, z, z, zp 424777600, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 5380320000, zn 9498871199, zp 214400, z, zp 26800, z, zn 23679999, z, zp 9792000, z, zp 7828211200, zp 16770694400, zp 819200, z, z, z, zp 41907200, z, zn 16767999, z, zn 13822125119, zp 34193920, z, zp 3378240, z, zp 3065600, z, zp 14835200, z, zn 32428159, zp 155378688, z, zp 111385216, z, zp 9580800, z, zp 44921600, z, zp 489155, z, zp 307200, z, zp 1472000, z, zn 3118639, zp 80018712, z, zp 6918400, z, zp 32204800, z, zp 489600, z, zp 1291200, z, zn 37395199, zp 979200, z, zp 2636800, z, zp 6582400, z, z, zp 13164800, z, zp 11421734400] [zp 1173607, zn 2071997, zp 10583, zp 47, zp 28973, zp 88910, z, z, z, zp 199419, zp 6, zp 1145, zp 9354, z, zp 5219, z, z, z, zp 142989, z, zp 5461, zn 5164, zp 2425, zp 8039, z, zp 134, z, zp 4353, z, z, z, zp 12299, z, zp 2283, z, zp 9220, zp 2136, zp 12572, zp 38617, z, zp 231, z, zp 139, z, zp 4683, z, z, z, zp 57667, z, zn 246, z, zn 3651, z, zp 4700, zp 1707575, zn 35025, zn 82854, z, zp 1296, z, zn 481, z, zn 1606, z, zp 6671],
      z2 := compactPDWitness 3 (zp 1) [zp 505600, zn 819199, z, zp 1792000, z, zp 10297600] [zp 684, zn 1196, zp 566, z, z, zp 3203],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 428799],
      nu := [zp 104985600, zp 23104000, zp 17064352000, z, zp 6400, z, z, z, z] } }
]
private theorem lowerMid3D_batch0_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch0 = true := rfl

private def lowerMid3D_batch1 : List CellPairCert := [
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 54400, zn 859, zp 6400, z, zp 800, z, zp 6400, z, zp 9600, z, zp 3200, zp 54400, zn 25599, z, z, z, zn 19199, z, zn 22399, z, zn 1959, zp 5020064, z, zp 181108, z, zp 4323200, z, zp 3094400, z, zn 2655103, zp 4779376, z, zp 3366932, z, zp 5724800, z, zp 4816000, z, zp 72051, z, zp 176000, z, zp 9600, z, zn 287931, zp 2469474, z, zp 3968000, z, zp 3545600, z, zp 3844800, z, zp 2538400, z, zn 2604799, zp 7689600, z, zp 5104000, z, zp 2864000, z, z, zp 5728000, z, zp 4579200] [zp 191, zn 4, zp 191, zp 34, zn 132, zp 2232, z, z, z, zp 2182, zp 4, z, zp 81, z, zp 218, z, z, z, zp 1543, z, zp 266, zp 34, zn 99, zp 1930, z, zp 89, z, zp 287, z, z, z, zp 2624, z, zn 300, z, zp 835, zp 50, zn 115, zp 1378, z, zn 469, z, zn 326, z, zp 776, z, z, z, zp 2207, z, zp 527, z, zn 631, z, zp 403, zp 17, zn 9, zn 1189, z, zn 878, z, zn 804, z, zp 1241, z, zp 430],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 25600, z, zp 892800, z, zp 435200] [zp 189, zp 136, zp 925, z, z, zp 645],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 12799],
      nu := [zp 3113600, zp 3270400, zp 7823776000, z, zp 3667200, z, zp 15008636800, z, zp 4948534400] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 1) [zp 1116345600, zn 1395301759, zp 9600, z, zp 1200, z, zn 3942399, z, zp 4985600, z, zp 837177600, zp 1744243200, zn 38399, z, z, z, zp 4915200, z, zn 6252799, z, zn 1046474239, zp 9680384, z, zp 342848, z, zp 4448000, z, zp 7475200, z, zn 4592383, zp 9216256, z, zp 6499392, z, zp 6182400, z, zp 10355200, z, zp 138481, z, zp 166400, z, zp 275200, z, zn 443807, zp 4746294, z, zp 4409600, z, zp 7392000, z, zp 2188800, z, zp 3457600, z, zn 5209599, zp 4377600, z, zp 6969600, z, zp 5968000, z, z, zp 11936000, z, zp 634329600] [zp 33411, zn 41760, zp 431, z, zn 60, zp 3105, z, z, z, zp 3030, z, zp 3, zp 110, z, zp 300, z, z, z, zp 2145, z, zp 330, zn 117, zn 28, zp 1432, z, zp 28, z, zp 294, z, z, z, zp 2040, z, zp 99, z, zp 410, zp 149, zn 48, zp 2407, z, zp 32, z, zp 91, z, zp 326, z, z, z, zp 3418, z, zp 184, z, zn 54, z, zp 427, zp 25057, zn 152, zn 1483, z, zn 932, z, zn 359, z, zn 342, z, zp 1762],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 38400, z, zp 1734400, z, zp 825600] [zp 267, zp 144, zp 1295, z, z, zp 888],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 19199],
      nu := [zp 6227200, zp 6540800, zp 15647552000, z, zp 7027200, z, zp 26148224000, z, zp 6356729600] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 242571200, zn 277971985, zn 535199, z, zp 75500, z, zp 47744000, z, zp 301048000, z, zp 223636800, zp 318611200, zp 1576000, z, z, z, zn 54063999, z, zn 343985599, z, zn 256721123, zp 683524448, z, zp 81267756, z, zp 491457600, z, zp 862374400, z, zn 222649975, zp 1984548696, z, zp 1426467522, z, zp 1160180800, z, zp 2399798400, z, zp 9810357, z, zp 58627200, z, zp 103486400, z, zn 25888461, zp 1025404029, z, zp 832593600, z, zp 1726108800, z, zp 363176800, z, zp 681007600, z, zn 115127999, zp 726353600, z, zp 1362028800, z, zp 1468426400, z, z, zp 2936852800, z, zp 280161600] [zp 249190, zn 285567, zp 3602, zn 549, zp 68410, zp 412674, z, z, z, zp 712771, zp 78, zp 6148, zp 49395, z, zp 5606, z, z, z, zp 512333, z, zp 4045, zp 49049, zp 46179, zp 297283, z, zp 6522, z, zp 3572, z, z, z, zp 416693, z, zn 84356, z, zp 72078, zp 309275, zp 71802, zp 523479, z, zp 30307, z, zp 9406, z, zp 8460, z, z, z, zp 861916, z, zp 73234, z, zn 59611, z, zp 4018, zp 229748, zn 31058, zn 132664, z, zp 17600, z, zp 4739, z, zp 5210, z, zp 3287],
      z2 := compactPDWitness 3 (zp 1) [zp 380800, zn 1718399, z, zp 8345600, z, zp 123888000] [zp 610, zn 2817, zp 627, z, z, zp 11130],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 1070400],
      nu := [zp 1292865600, zp 445292800, zp 811766400, z, zp 149080000, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 396211200, zn 464999295, zn 1844799, z, zp 105400, z, zp 73971200, z, zp 511699200, z, zp 372307200, zp 545910400, zp 4739200, z, z, z, zn 84764799, z, zn 598108799, z, zn 438353855, zp 1318066688, z, zp 154364736, z, zp 1167276800, z, zp 1923952000, z, zn 343876223, zp 3826882176, z, zp 2745406432, z, zp 2762758400, z, zp 5148380800, z, zp 18855367, z, zp 137648000, z, zp 230790400, z, zn 37228127, zp 1970811999, z, zp 1970979200, z, zp 3704172800, z, zp 1049323200, z, zp 1808202400, z, zn 230255999, zp 2098646400, z, zp 3616432000, z, zp 3511649600, z, z, zp 7023299200, z, zp 449196800] [zp 318474, zn 373781, zp 5924, zn 1482, zp 111231, zp 570128, z, z, z, zp 989786, zp 85, zp 5346, zp 68270, z, zp 11527, z, z, z, zp 710076, z, zp 17738, zp 59461, zp 88711, zp 506980, z, zp 12740, z, zp 5056, z, z, z, zp 714564, z, zn 159247, z, zp 35871, zp 411321, zp 106154, zp 844256, z, zp 73069, z, zp 14482, z, zp 14363, z, z, z, zp 1331586, z, zp 154504, z, zn 30463, z, zp 6310, zp 299273, zn 60003, zn 141922, z, zp 39398, z, zp 6464, z, zp 8287, z, zp 4465],
      z2 := compactPDWitness 3 (zp 1) [zp 1296000, zn 5075199, z, zp 20787200, z, zp 249510400] [zp 1130, zn 4490, zp 775, z, z, zp 15795],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 3689600],
      nu := [zp 2585731200, zp 890585600, zp 1623532800, z, zp 366182400, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 336003200, zn 337092666, zn 26399, z, zp 6300, z, zn 1083199, z, zp 392555200, z, zp 177259200, zp 338241600, zp 81600, z, z, z, zp 1104000, z, zn 393729599, z, zn 177864818, zp 278068320, z, zp 33198540, z, zp 92635200, z, zp 665731200, z, zn 86642319, zp 1756170168, z, zp 1262313226, z, zp 294808000, z, zp 2683318400, z, zp 3991005, z, zp 11060800, z, zp 79515200, z, zn 10333624, zp 907402257, z, zp 212478400, z, zp 1928331200, z, zp 30893600, z, zp 220548400, z, zn 29431999, zp 61787200, z, zp 441110400, z, zp 2053576800, z, z, zp 4107153600, z, zp 120676800] [zp 293282, zn 294240, zp 3100, zn 22, zp 4552, zp 266763, z, z, z, zp 670505, zp 5, zp 522, zp 31850, z, zp 2155, z, z, z, zp 481953, z, zp 3695, zn 945, zp 1425, zp 88873, z, zp 90, z, zp 2239, z, z, z, zp 112558, z, zp 39696, z, zp 39624, zp 342653, zp 9017, zp 638747, z, zp 2355, z, zp 1660, z, zp 14642, z, z, z, zp 1024495, z, zn 28728, z, zn 31562, z, zp 4061, zp 154726, zn 2147, zn 83096, z, zp 699, z, zn 100, z, zp 5347, z, zp 3473],
      z2 := compactPDWitness 3 (zp 1) [zp 28800, zn 91199, z, zp 3120000, z, zp 109628800] [zp 140, zn 649, zp 1639, z, z, zp 10470],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 52800],
      nu := [zp 1144084800, zp 181152000, zp 1124836800, z, zp 407555200, z, zp 1600, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 283782400, zn 305599791, zn 310399, z, zp 47600, z, zp 22707200, z, zp 629804800, z, zp 281792000, zp 329212800, zp 761600, z, z, z, zn 24310399, z, zn 677235199, z, zn 303705935, zp 536209920, z, zp 63904640, z, zp 182880000, z, zp 1404572800, z, zn 238961599, zp 3386491008, z, zp 2430153056, z, zp 619817600, z, zp 5862892800, z, zp 7670655, z, zp 21804800, z, zp 167600000, z, zn 28398599, zp 1744014267, z, zp 443920000, z, zp 4208067200, z, zp 64268800, z, zp 529797600, z, zn 58863999, zp 128537600, z, zp 1059622400, z, zp 5081227200, z, z, zp 10162454400, z, zp 386156800] [zp 269525, zn 290264, zp 4511, zn 294, zp 24250, zp 369699, z, z, z, zp 931095, zp 45, zp 2909, zp 44060, z, zp 3051, z, z, z, zp 668159, z, zp 5163, zp 21568, zp 8177, zp 126117, z, zp 162, z, zp 3257, z, z, z, zp 170416, z, zn 42878, z, zp 44954, zp 598201, zp 58586, zp 969239, z, zp 1009, z, zp 2881, z, zp 8898, z, z, z, zp 1611974, z, zp 40694, z, zn 37766, z, zp 6332, zp 267651, zn 13072, zn 164398, z, zn 199, z, zn 394, z, zp 36, z, zp 3993],
      z2 := compactPDWitness 3 (zp 1) [zp 169600, zn 847999, z, zp 6243200, z, zp 219430400] [zp 388, zn 2182, zp 1208, z, z, zp 14813],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 620800],
      nu := [zp 2288169600, zp 362304000, zp 2249673600, z, zp 523843200, z, z, z, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 386227200, zn 422594227, zp 3200, z, zp 400, z, zn 34847999, z, zp 30598400, z, zp 176268800, zp 462611200, zn 19199, z, z, z, zp 38131200, z, zn 33497599, z, zn 192909563, zp 29029920, z, zp 2825540, z, zp 13145600, z, zp 11027200, z, zn 39366535, zp 8792480, z, zp 6162360, z, zp 9465600, z, zp 9171200, z, zp 416655, z, zp 1388800, z, zp 1004800, z, zn 4325304, zp 4543020, z, zp 7468800, z, zp 5996800, z, zp 9545600, z, zp 2027200, z, zn 35289599, zp 19091200, z, zp 4108800, z, zp 6896000, z, z, zp 13792000, z, zp 141075200] [zp 78607, zn 86016, zp 1539, zp 1, zn 162, zp 21538, z, z, z, zp 11837, z, zp 5, zp 2099, z, zp 1302, z, z, z, zp 8330, z, zp 1656, zn 7092, zn 15, zp 9766, z, zp 1323, z, zp 2176, z, z, z, zp 12795, z, zp 7808, z, zp 8957, zp 6228, zn 155, zp 8190, z, zn 855, z, zn 1029, z, zp 1442, z, z, z, zp 12397, z, zn 4415, z, zn 6518, z, zp 2106, zp 35878, zn 266, zn 29246, z, zn 6000, z, zn 7623, z, zp 2120, z, zp 3906],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 19200, z, zp 1606400, z, zp 864000] [zp 266, zp 72, zp 1250, z, z, zp 909],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 6399],
      nu := [zp 5728000, zp 18912000, zp 14919001600, z, zp 14528000, z, zp 36352000000, z, zp 1973248000] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zn 2367, zp 6400, z, zp 800, z, z, z, zp 25600, z, zp 12800, zp 217600, zn 25599, z, z, z, zn 12799, z, zn 38399, z, zn 4415, zp 55979520, z, zp 5621440, z, zp 45568000, z, zp 2854400, z, zn 85603199, zp 16954880, z, zp 11909760, z, zp 33472000, z, zp 5440000, z, zp 800805, z, zp 4633600, z, zp 12800, z, zn 8935919, zp 8731620, z, zp 23232000, z, zp 4416000, z, zp 37523200, z, zp 1763200, z, zn 70579199, zp 75046400, z, zp 3635200, z, zp 4313600, z, z, zp 8627200, z, zp 136486400] [zp 381, zn 5, zp 381, zp 17, zn 66, zp 7477, z, z, z, zp 4109, zp 2, z, zp 752, z, zp 404, z, z, z, zp 2899, z, zp 507, z, zn 33, zp 6094, z, zp 128, z, zp 541, z, z, z, zp 8146, z, zn 751, z, zp 2836, zp 67, zn 99, zp 381, z, zn 677, z, zn 875, z, zp 1690, z, z, z, zp 1324, z, zp 1141, z, zn 2218, z, zp 760, zp 34, zn 10, zn 11448, z, zn 811, z, zn 1293, z, zp 1581, z, zp 700],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 25600, z, zp 2752000, z, zp 1612800] [zp 376, zp 68, zp 1634, z, z, zp 1240],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 12799],
      nu := [zp 11456000, zp 37824000, zp 29838003200, z, z, z, zp 71753420800, z, zp 4028121600] } }
]
private theorem lowerMid3D_batch1_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch1 = true := rfl

private def lowerMid3D_batch2 : List CellPairCert := [
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qmk (zp 7) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 2950323200, zn 2950155819, zp 12800, z, zn 11199, z, zn 47039999, z, zp 1906073600, z, zp 723328000, zp 2950400000, zn 25599, z, z, z, zp 47040000, z, zn 1906163199, z, zn 723336107, zp 1656031680, z, zp 197403960, z, zp 99955200, z, zp 4143539200, z, zn 1177811047, zp 12437498368, z, zp 8940014976, z, zp 76953600, z, zp 21215232000, z, zp 23768370, z, zp 12198400, z, zp 482521600, z, zn 144785364, zp 6426378432, z, zp 55910400, z, zp 15249203200, z, zp 11065600, z, zp 57180800, z, zn 144652799, zp 22131200, z, zp 114470400, z, zp 18100896000, z, z, zp 36201792000, z, zp 1961574400] [zp 217265, zn 217257, zp 2081, zp 1, zn 97, zp 162774, z, z, z, zp 446093, zn 0, zn 85, zp 19404, z, zp 1627, z, z, z, zp 320651, z, zp 1923, zn 3463, zp 12, zp 9825, z, zp 2781, z, zp 7723, z, z, z, zp 2760, z, zp 4960, z, zp 17909, zp 140369, zn 1169, zp 407291, z, zn 112285, z, zn 296272, z, zp 60306, z, z, z, zp 760926, z, zn 2425, z, zn 14330, z, zp 2779, zp 53268, zn 244, zn 115773, z, zn 43064, z, zn 112983, z, zp 22661, z, zp 3038],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 38400, z, zp 19200000, z, zp 776217600] [zp 376, zp 102, zp 4372, z, z, zp 27859],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 25599],
      nu := [zp 8102604800, zp 1078848000, zp 9148915200, z, zp 2118848000, z, zp 89600, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 318361600, zn 334857759, zp 979200, z, zn 120799, z, zn 115455999, z, zp 1700019200, z, zp 587225600, zp 352665600, zn 2342399, z, z, z, zp 121702400, z, zn 1794265599, z, zn 617551775, zp 1596695040, z, zp 189526080, z, zn 113881599, z, zp 4507571200, z, zn 1203735999, zp 11991855104, z, zp 8605449728, z, zn 1006527999, z, zp 23224409600, z, zp 22841235, z, zn 12799999, z, zp 524236800, z, zn 146850679, zp 6175704096, z, zn 723276799, z, zp 16667161600, z, zp 53299200, z, zn 984335999, z, zn 144652799, zp 106598400, z, zn 1968563199, z, zp 22498054400, z, z, zp 44996108800, z, zp 2090265600] [zp 71363, zn 75076, zp 2213, zp 220, zn 9485, zp 159549, z, z, z, zp 438028, zn 26, zn 918, zp 18952, z, zp 2076, z, z, z, zp 314334, z, zp 2028, zn 25885, zp 1711, zn 11282, z, zp 4771, z, zp 5345, z, z, z, zn 36765, z, zn 7730, z, zp 17115, zp 381156, zn 41613, zp 449032, z, zn 72263, z, zn 74918, z, zp 22174, z, z, z, zp 848326, z, zp 8226, z, zn 14257, z, zp 2934, zp 131660, zp 1737, zn 120791, z, zn 26623, z, zn 27157, z, zp 7673, z, zp 3148],
      z2 := compactPDWitness 3 (zp 1) [zp 550400, zp 2585600, z, zp 20121600, z, zp 776883200] [zp 689, zp 3750, zp 2446, z, z, zp 27871],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 1958399],
      nu := [zp 8102604800, zp 1078848000, zp 9148915200, z, zp 1437145600, z, z, z, z] } },
  { cell := { pLo := qmk (zp 7) 4, pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 16) [zp 409356800, zn 429588219, zp 1593600, z, zn 146399, z, zn 142643199, z, zp 2013555200, z, zp 622963200, zp 451302400, zn 3686399, z, z, z, zp 150489600, z, zn 2125580799, z, zn 653779323, zp 2409139520, z, zp 284502440, z, zn 150630399, z, zp 3353024000, z, zn 3740146151, zp 11319527168, z, zp 8136403776, z, zn 1402777599, z, zp 21823756800, z, zp 34577430, z, zn 12863999, z, zp 324096000, z, zn 465323924, zp 5848729632, z, zn 1008563199, z, zp 15687283200, z, zp 89734400, z, zn 1354710399, z, zn 130035199, zp 179468800, z, zn 2709311999, z, zp 21040409600, z, z, zp 42080819200, z, zp 7463756800] [zp 323692, zn 339749, zp 9191, zp 1260, zn 56088, zp 783309, z, z, z, zp 1702287, zn 115, zn 4279, zp 92674, z, zp 15044, z, z, z, zp 1223601, z, zp 7577, zn 112812, zp 21447, zn 47511, z, zp 79011, z, zp 35588, z, z, z, zn 210957, z, zn 8417, z, zp 36759, zp 1592469, zn 338003, zp 1069065, z, zn 1154519, z, zn 502765, z, zp 86785, z, z, z, zp 3281986, z, zp 13700, z, zn 30120, z, zp 11951, zp 492686, zp 2464, zn 1222964, z, zn 380068, z, zn 163981, z, zp 28050, z, zp 13583],
      z2 := compactPDWitness 3 (zp 1) [zp 704000, zp 4032000, z, zp 33280000, z, zp 706483200] [zp 794, zp 5081, zp 2718, z, z, zp 26578],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 3187199],
      nu := [zp 7374284800, zp 1569472000, zp 8269145600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 16) [zp 277209600, zn 290921119, zp 1516800, z, zn 155999, z, zn 115814399, z, zp 1655283200, z, zp 531916800, zp 305766400, zn 3545599, z, z, z, zp 122201600, z, zn 1748044799, z, zn 558167327, zp 2322818560, z, zp 274697920, z, zn 153881599, z, zp 3583833600, z, zn 3204187839, zp 10913941504, z, zp 7831926528, z, zn 1315276799, z, zp 21195878400, z, zp 33228665, z, zn 14515199, z, zp 369715200, z, zn 397272599, zp 5620587696, z, zn 944153599, z, zp 15210880000, z, zp 82643200, z, zn 1280137599, z, zn 130035199, zp 165286400, z, zn 2560166399, z, zp 20585203200, z, z, zp 41170406400, z, zp 6045107200] [zp 266359, zn 279606, zp 8821, zp 1458, zn 56686, zp 769030, z, z, z, zp 1671511, zn 149, zn 4751, zp 91093, z, zp 12941, z, z, z, zp 1199497, z, zp 7657, zn 111309, zp 18198, zn 49672, z, zp 67902, z, zp 36592, z, z, z, zn 201440, z, zn 9856, z, zp 40240, zp 1590907, zn 302820, zp 1167673, z, zn 998392, z, zn 528140, z, zp 89034, z, z, z, zp 3246250, z, zp 15302, z, zn 32901, z, zp 12113, zp 511230, zp 5942, zn 1067162, z, zn 338873, z, zn 177378, z, zp 28841, z, zp 13063],
      z2 := compactPDWitness 3 (zp 1) [zp 704000, zp 3891200, z, zp 31308800, z, zp 707059200] [zp 792, zp 4910, zp 2669, z, z, zp 26589],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 3033599],
      nu := [zp 7374284800, zp 1569472000, zp 8269145600, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 1) [zp 38745600, zn 42880501, zp 9600, z, zp 1200, z, zn 5465599, z, zp 7859200, z, zp 19846400, zp 47692800, zn 19199, z, z, z, zp 6060800, z, zn 8729599, z, zn 22015477, zp 32016416, z, zp 3173252, z, zp 22156800, z, zp 4851200, z, zn 48227751, zp 8448640, z, zp 5949280, z, zp 14758400, z, zp 4812800, z, zp 459519, z, zp 2374400, z, zp 268800, z, zn 5371288, zp 4365360, z, zp 10860800, z, zp 3187200, z, zp 17046400, z, zp 1291200, z, zn 38943999, zp 34092800, z, zp 2636800, z, zp 3648000, z, z, zp 7296000, z, zp 92224000] [zp 6222, zn 6891, zp 394, zp 2, zn 21, zp 5655, z, z, z, zp 2900, z, zp 3, zp 561, z, zp 329, z, z, z, zp 2051, z, zp 349, zn 877, zp 16, zp 3918, z, zp 534, z, zp 774, z, z, z, zp 5088, z, zp 1214, z, zp 2586, zp 1263, zn 59, zp 857, z, zn 644, z, zn 790, z, zp 485, z, z, z, zp 1659, z, zn 620, z, zn 1953, z, zp 552, zp 3190, zn 76, zn 8528, z, zn 1778, z, zn 2284, z, zp 664, z, zp 654],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 19200, z, zp 1657600, z, zp 774400] [zp 266, zp 72, zp 1271, z, z, zp 858],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 19199],
      nu := [zp 5504000, zp 20857600, zp 13753734400, z, zp 6406400, z, zp 34212601600, z, zp 6480396800] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zn 7711, zp 6400, z, zp 800, z, z, z, zp 38400, z, zp 25600, zp 217600, zn 25599, z, z, z, zn 12799, z, zn 38399, z, zn 3231, zp 61738496, z, zp 6405312, z, zp 50726400, z, zp 294400, z, zn 94419327, zp 16291840, z, zp 11457280, z, zp 36416000, z, zp 780800, z, zp 883189, z, zp 5286400, z, z, z, zn 9855215, zp 8390160, z, zp 25830400, z, zp 665600, z, zp 42048000, z, zp 201600, z, zn 77887999, zp 84096000, z, zp 512000, z, zp 710400, z, z, zp 1420800, z, zp 145510400] [zp 381, zn 19, zp 381, zp 17, zn 65, zp 7852, z, z, z, zp 4027, zp 2, z, zp 816, z, zp 382, z, z, z, zp 2845, z, zp 474, z, zn 33, zp 6460, z, zp 45, z, zp 496, z, z, z, zp 9042, z, zp 225, z, zp 1488, zp 101, zn 94, zp 36, z, zn 77, z, zn 67, z, zp 779, z, z, z, zp 194, z, zp 241, z, zn 870, z, zp 704, zp 67, zn 4, zn 12023, z, zn 122, z, zn 423, z, zp 504, z, zp 633],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 25600, z, zp 2624000, z, zp 1523200] [zp 376, zp 68, zp 1595, z, z, zp 1203],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 12799],
      nu := [zp 11008000, zp 41715200, zp 27507468800, z, z, z, zp 66151654400, z, zp 11140518400] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 1267238400, zn 1334341619, zp 640000, z, zn 60799, z, zn 196819199, z, zp 2868832000, z, zp 1020748800, zp 1405235200, zn 1503999, z, z, z, zp 207270400, z, zn 3023596799, z, zn 1074261275, zp 1386392352, z, zp 164188644, z, zp 152051200, z, zp 1774809600, z, zn 2054146919, zp 5388375584, z, zp 3873009688, z, zn 284153599, z, zp 10142150400, z, zp 19898343, z, zp 19155200, z, zp 193132800, z, zn 249928832, zp 2784140316, z, zn 208108799, z, zp 7293408000, z, zp 51030400, z, zn 305521599, z, zn 405305599, zp 102060800, z, zn 610988799, z, zp 9578492800, z, z, zp 19156985600, z, zp 3991270400] [zp 142391, zn 149934, zp 1601, zp 72, zn 8294, zp 148704, z, z, z, zp 293621, zn 6, zn 639, zp 17630, z, zp 2559, z, z, z, zp 211048, z, zp 2105, zn 22115, zp 232, zp 16384, z, zp 6888, z, zp 3296, z, z, z, zn 15483, z, zn 29389, z, zp 22997, zp 322361, zn 27646, zp 189265, z, zn 102442, z, zn 44865, z, zp 15674, z, z, z, zp 552666, z, zp 26396, z, zn 19241, z, zp 2168, zp 114698, zp 5691, zn 220756, z, zn 40014, z, zn 17325, z, zp 5614, z, zp 2302],
      z2 := compactPDWitness 3 (zp 1) [zp 256000, zp 1644800, z, zp 18220800, z, zp 336544000] [zp 468, zp 3517, zp 2411, z, z, zp 18344],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 1279999],
      nu := [zp 3510342400, zp 903187200, zp 4529164800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 2387622400, zn 2519535679, zp 857600, z, zn 135999, z, zn 418047999, z, zp 5702374400, z, zp 2069875200, zp 2659200000, zn 2188799, z, z, z, zp 441024000, z, zn 6019750399, z, zn 2182721343, zp 2673434112, z, zp 318844864, z, zp 334784000, z, zp 3696921600, z, zn 3576169855, zp 10390613504, z, zp 7456064128, z, zn 468134399, z, zp 19684710400, z, zp 38244333, z, zp 39974400, z, zp 440358400, z, zn 426755951, zp 5351078196, z, zn 345663999, z, zp 14134144000, z, zp 115379200, z, zn 535555199, z, zn 810611199, zp 230758400, z, zn 1071001599, z, zp 18727468800, z, z, zp 37454937600, z, zp 6580889600] [zp 195450, zn 206254, zp 2234, zp 70, zn 9195, zp 206614, z, z, z, zp 407736, zn 10, zn 1027, zp 24645, z, zp 1522, z, z, z, zp 292584, z, zp 3275, zn 34221, zn 958, zp 25894, z, zp 32, z, zp 1522, z, z, z, zn 18369, z, zn 47573, z, zp 33019, zp 466809, zn 15373, zp 285444, z, zp 177, z, zp 194, z, zp 3601, z, z, z, zp 772449, z, zp 42759, z, zn 27615, z, zp 3024, zp 169445, zp 11299, zn 276489, z, zn 258, z, zn 395, z, zn 563, z, zp 2542],
      z2 := compactPDWitness 3 (zp 1) [zp 409600, zp 2432000, z, zp 30668800, z, zp 673792000] [zp 578, zp 4207, zp 3591, z, z, zp 25956],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 1715199],
      nu := [zp 7020684800, zp 1806374400, zp 9058329600, z, z, z, z, zp 696819200, z] } }
]
private theorem lowerMid3D_batch2_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch2 = true := rfl

private def lowerMid3D_batch3 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 3650572800, zn 4030147527, zp 547200, z, zn 46799, z, zp 608128000, z, zp 3727776000, z, zp 2341344000, zp 4449440000, zn 1318399, z, z, z, zn 671814399, z, zn 4117241599, z, zn 2584419287, zp 1247245216, z, zp 147192052, z, zp 574905600, z, zp 1957676800, z, zn 1585505903, zp 5789145664, z, zp 4161040048, z, zp 2013356800, z, zp 8997996800, z, zp 17901219, z, zp 66534400, z, zp 223488000, z, zn 192723761, zp 2991215736, z, zp 1444044800, z, zp 6470432000, z, zp 370374400, z, zp 1546091200, z, zn 323820799, zp 740748800, z, zp 3092236800, z, zp 7009990400, z, z, zp 14019980800, z, zp 3590803200] [zp 966715, zn 1067240, zp 6593, zp 145, zn 27732, zp 564372, z, z, z, zp 1217379, zn 11, zn 2005, zp 66668, z, zp 11168, z, z, z, zp 875016, z, zp 9425, zp 161041, zn 17413, zp 259881, z, zn 29174, z, zp 13411, z, z, z, zp 423384, z, zn 84100, z, zp 57402, zp 987169, zn 70755, zp 884274, z, zn 167388, z, zp 67343, z, zp 23339, z, z, z, zp 1892169, z, zp 79817, z, zn 48596, z, zp 8330, zp 620022, zp 15372, zn 718590, z, zn 124617, z, zp 47195, z, zp 17786, z, zp 11249],
      z2 := compactPDWitness 3 (zp 1) [zp 224000, zp 1433600, z, zp 17427200, z, zp 361638400] [zp 433, zp 3314, zp 2531, z, z, zp 19016],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 1094399],
      nu := [zp 3771430400, zp 812537600, zp 5448051200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 6310464000, zn 6880073727, zn 1587199, z, zp 224000, z, zp 680665600, z, zp 7223539200, z, zp 4045184000, zp 7501580800, zp 3865600, z, z, z, zn 741286399, z, zn 7872268799, z, zn 4412921471, zp 2405111296, z, zp 286750912, z, zp 943948800, z, zp 4031398400, z, zn 2762150143, zp 11163433984, z, zp 8010617088, z, zp 2945305600, z, zp 18292428800, z, zp 34405889, z, zp 112601600, z, zp 481177600, z, zn 329077727, zp 5749074216, z, zp 2105932800, z, zp 13133363200, z, zp 444288000, z, zp 2362556800, z, zn 647641599, zp 888576000, z, zp 4725222400, z, zp 15033286400, z, z, zp 30066572800, z, zp 5763520000] [zp 317752, zn 346437, zp 2278, zn 79, zp 14999, zp 195591, z, z, z, zp 422627, zp 11, zp 1716, zp 23326, z, zp 1520, z, z, z, zp 303269, z, zp 3429, zp 34274, zp 5813, zp 76787, z, zp 109, z, zp 1661, z, z, z, zp 111505, z, zn 35283, z, zp 23191, zp 363732, zp 23802, zp 328106, z, zp 398, z, zp 1066, z, zp 2970, z, z, z, zp 692522, z, zp 32951, z, zn 19543, z, zp 2985, zp 203690, zn 17922, zn 224495, z, zn 175, z, zn 639, z, zn 952, z, zp 2103],
      z2 := compactPDWitness 3 (zp 1) [zp 883200, zn 4287999, z, zp 27776000, z, zp 723916800] [zp 899, zn 4771, zp 2221, z, z, zp 26904],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 3174400],
      nu := [zp 7542860800, zp 1625075200, zp 10896102400, z, z, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 1295968000, zn 2116674655, zn 3180799, z, zp 530400, z, zp 676288000, z, zp 853324800, z, zp 1809683200, zp 3457510400, zp 12441600, z, z, z, zn 1096774399, z, zn 1387315199, z, zn 2959079903, zp 3064390496, z, zp 366664812, z, zp 3329766400, z, zp 2753324800, z, zn 1329696111, zp 7127724608, z, zp 5121300656, z, zp 7514553600, z, zp 6559776000, z, zp 43981989, z, zp 398905600, z, zp 330060800, z, zn 157836073, zp 3682851192, z, zp 5390265600, z, zp 4724563200, z, zp 3974912000, z, zp 3440980800, z, zn 496351999, zp 7949824000, z, zp 6882016000, z, zp 3039721600, z, z, zp 6079443200, z, zp 3100499200] [zp 575985, zn 940768, zp 8249, zn 1413, zp 224870, zp 856684, z, z, z, zp 1350810, zp 236, zp 26884, zp 102513, z, zp 4325, z, z, z, zp 970568, z, zp 28269, zp 300580, zp 242706, zp 931812, z, zp 301, z, zp 6343, z, z, z, zp 1424127, z, zn 81502, z, zp 19104, zp 379265, zp 199793, zp 770950, z, zp 603, z, zp 3170, z, zp 5139, z, z, z, zp 1243182, z, zp 102449, z, zn 15854, z, zp 8979, zp 804324, zn 101973, zn 369254, z, zn 188, z, zn 726, z, zp 87, z, zp 5729],
      z2 := compactPDWitness 3 (zp 1) [zp 5580800, zn 13369599, z, zp 32768000, z, zp 448985600] [zp 2354, zn 5678, zp 695, z, z, zp 21188],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 6361600],
      nu := [zp 4643468800, zp 1996345600, zp 3118924800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 2774284800, zn 4122598015, zn 12876799, z, zp 899200, z, zp 1415961600, z, zp 1870566400, z, zp 3392358400, zp 6127616000, zp 41420800, z, z, z, zn 2080115199, z, zn 2761011199, z, zn 5052658175, zp 5909182976, z, zp 695460672, z, zp 6893043200, z, zp 5798438400, z, zn 2354594047, zp 13744667648, z, zp 9859022336, z, zp 15508403200, z, zp 13802316800, z, zp 84532759, z, zp 816089600, z, zp 689958400, z, zn 269506655, zp 7078387752, z, zp 11103462400, z, zp 9926003200, z, zp 8784518400, z, zp 7744009600, z, zn 992703999, zp 17569036800, z, zp 15488128000, z, zp 6982572800, z, z, zp 13965145600, z, zp 5083225600] [zp 210683, zn 313083, zp 4367, zn 977, zp 81644, zp 296444, z, z, z, zp 468949, zp 68, zp 4895, zp 36188, z, zp 4224, z, z, z, zp 336378, z, zp 10138, zp 107533, zp 88157, zp 348114, z, zp 4954, z, zp 2865, z, z, z, zp 529128, z, zn 32733, z, zp 7420, zp 142057, zp 68614, zp 294531, z, zp 8336, z, zp 2718, z, zp 2540, z, z, z, zp 470919, z, zp 40368, z, zn 6066, z, zp 3216, zp 257627, zn 42027, zn 114659, z, zp 6007, z, zp 1164, z, zp 1411, z, zp 2458],
      z2 := compactPDWitness 3 (zp 1) [zp 22617600, zn 43929599, z, zp 86374400, z, zp 898956800] [zp 4748, zn 9252, zp 828, z, z, zp 29981],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 25753600],
      nu := [zp 9286937600, zp 3992691200, zp 6237849600, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 3194700800, zn 4745588779, zn 3247999, z, zp 464400, z, zp 1610182400, z, zp 1898662400, z, zp 3765011200, zp 7049728000, zp 10624000, z, z, z, zn 2385299199, z, zn 2815020799, z, zn 5600454551, zp 1838080224, z, zp 219750428, z, zp 2103180800, z, zp 1726054400, z, zn 2383930223, zp 5825484640, z, zp 4187327880, z, zp 6126931200, z, zp 5663520000, z, zp 26381241, z, zp 251891200, z, zp 206880000, z, zn 284019317, zp 3009991860, z, zp 4404083200, z, zp 4070982400, z, zp 3222096000, z, zp 2935854400, z, zn 827967999, zp 6444192000, z, zp 5956691200, z, zp 2753132800, z, z, zp 5506265600, z, zp 7519539200] [zp 904342, zn 1343374, zp 7972, zn 918, zp 186233, zp 660194, z, z, z, zp 1221194, zp 131, zp 22154, zp 78962, z, zp 4312, z, z, z, zp 877793, z, zp 5266, zp 455808, zp 211414, zp 756537, z, zp 612, z, zp 6433, z, z, z, zp 1284394, z, zp 2436, z, zp 5476, zp 537471, zp 173124, zp 621216, z, zp 606, z, zp 3259, z, zp 5095, z, z, z, zp 1187249, z, zp 2377, z, zp 2176, z, zp 4987, zp 1065795, zn 245092, zn 853781, z, zn 612, z, zn 3662, z, zn 1388, z, zp 6617],
      z2 := compactPDWitness 3 (zp 1) [zp 6739200, zn 11494399, z, zp 20019200, z, zp 363571200] [zp 2589, zn 4439, zp 520, z, z, zp 19067],
      z3 := compactPDWitness 2 (zp 1) [zp 85036800, z, zp 108800] [zp 9219, z, zp 266],
      mu := [z, z, zp 6496000],
      nu := [zp 3795104000, zp 1197446400, zp 5902982400, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 16) [zp 6323084800, zn 8928361919, zn 14457599, z, zp 804000, z, zp 1965388800, z, zp 3530521600, z, zp 6743795200, zp 12610662400, zp 51968000, z, z, z, zn 2749913599, z, zn 4961855999, z, zn 9562831487, zp 3544441344, z, zp 412629568, z, zp 3167718400, z, zp 3177164800, z, zn 4210913535, zp 11233507840, z, zp 8058865280, z, zp 8722432000, z, zp 10357529600, z, zp 50704371, z, zp 372352000, z, zp 375948800, z, zn 484965791, zp 5785161660, z, zp 6236070400, z, zp 7452211200, z, zp 3453542400, z, zp 3953641600, z, zn 1655935999, zp 6907084800, z, zp 7907392000, z, zp 4843097600, z, z, zp 9686195200, z, zp 12162278400] [zp 1272278, zn 1796509, zp 29360, zn 2908, zp 275121, zp 911953, z, z, z, zp 1695807, zp 162, zp 9899, zp 112846, z, zp 11395, z, z, z, zp 1216571, z, zp 30618, zp 395463, zp 220583, zp 823945, z, zp 8401, z, zp 9186, z, z, z, zp 1316744, z, zn 178933, z, zp 48622, zp 710390, zp 203939, zp 832623, z, zp 13260, z, zp 7277, z, zp 8979, z, z, z, zp 1563579, z, zp 181615, z, zn 42025, z, zp 10855, zp 1356945, zn 351455, zn 1071713, z, zp 4117, z, zn 1902, z, zp 926, z, zp 10494],
      z2 := compactPDWitness 3 (zp 1) [zp 49331200, zn 54579199, z, zp 60851200, z, zp 732531200] [zp 7018, zn 7776, zp 550, z, z, zp 27064],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 28915200],
      nu := [zp 7590208000, zp 2394892800, zp 11805964800, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 2209171200, zn 2818713223, zn 1107199, z, zp 165600, z, zp 783673600, z, zp 1355542400, z, zp 1939977600, zp 3596585600, zp 3171200, z, z, z, zn 998195199, z, zn 1727638399, z, zn 2477582447, zp 823988000, z, zp 98488100, z, zp 810416000, z, zp 919088000, z, zn 1067337407, zp 2880514688, z, zp 2069882016, z, zp 2474416000, z, zp 3259193600, z, zp 11826375, z, zp 96979200, z, zp 110044800, z, zn 127322249, zp 1488344112, z, zp 1773283200, z, zp 2347136000, z, zp 1075950400, z, zp 1385986400, z, zn 361180799, zp 2151900800, z, zp 2772000000, z, zp 1858577600, z, z, zp 3717155200, z, zp 3083811200] [zp 752026, zn 959528, zp 5095, zn 376, zp 88349, zp 450700, z, z, z, zp 858724, zp 56, zp 10616, zp 53861, z, zp 3039, z, z, z, zp 617066, z, zp 15509, zp 266773, zp 86082, zp 443669, z, zp 466, z, zp 4240, z, z, z, zp 737665, z, zn 79153, z, zp 21620, zp 461445, zp 97054, zp 503408, z, zp 398, z, zp 2372, z, zp 3891, z, z, z, zp 971620, z, zp 84644, z, zn 18405, z, zp 6184, zp 660395, zn 116404, zn 582881, z, zn 481, z, zn 2450, z, zn 1327, z, zp 4399],
      z2 := compactPDWitness 3 (zp 1) [zp 1398400, zn 3475199, z, zp 9020800, z, zp 181008000] [zp 1175, zn 2957, zp 503, z, z, zp 13453],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 2214400],
      nu := [zp 1876556800, zp 536800000, zp 2611417600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 4335923200, zn 5313532223, zn 6035199, z, zp 314400, z, zp 1098841600, z, zp 2614329600, z, zp 3441785600, zp 6512448000, zp 17216000, z, z, z, zn 1339193599, z, zn 3195052799, z, zn 4230496511, zp 1588928000, z, zp 185176000, z, zp 1348243200, z, zp 1754284800, z, zn 1883704319, zp 5554608128, z, zp 3985380096, z, zp 3922464000, z, zp 6227948800, z, zp 22730125, z, zp 158643200, z, zp 207904000, z, zn 217403999, zp 2860576272, z, zp 2805523200, z, zp 4476992000, z, zp 1426777600, z, zp 2159384000, z, zn 722361599, zp 2853555200, z, zp 4318822400, z, zp 3529164800, z, z, zp 7058329600, z, zp 4955916800] [zp 263390, zn 322777, zp 3570, zn 366, zp 44016, zp 153247, z, z, z, zp 298116, zp 19, zp 1727, zp 18838, z, zp 2293, z, z, z, zp 213897, z, zp 4094, zp 66751, zp 33224, zp 131382, z, zp 2055, z, zp 1681, z, z, z, zp 210520, z, zn 34499, z, zp 12138, zp 158811, zp 39219, zp 172274, z, zp 4567, z, zp 1914, z, zp 2011, z, z, z, zp 334256, z, zp 33091, z, zn 10289, z, zp 2099, zp 209076, zn 56768, zn 179864, z, zp 1662, z, zp 10, z, zp 627, z, zp 1937],
      z2 := compactPDWitness 3 (zp 1) [zp 12601600, zn 18284799, z, zp 26880000, z, zp 361152000] [zp 3544, zn 5158, zp 477, z, z, zp 19003],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 12070400],
      nu := [zp 3753113600, zp 1073600000, zp 5222835200, z, z, z, z, z, z] } }
]
private theorem lowerMid3D_batch3_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch3 = true := rfl

private def lowerMid3D_batch4 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 650505600, zn 1299934035, zn 5249599, z, zp 729400, z, zp 643446400, z, zp 587116800, z, zp 1223401600, zp 2598051200, zp 22636800, z, z, z, zn 1276681599, z, zn 1168975999, z, zn 2466622487, zp 1718453376, z, zp 205635472, z, zp 1302614400, z, zp 614720000, z, zn 3073095111, zp 2158224736, z, zp 1551305352, z, zp 2654016000, z, zp 1803177600, z, zp 24664284, z, zp 157228800, z, zp 74790400, z, zn 365217718, zp 1115141364, z, zp 1907721600, z, zp 1296134400, z, zp 1631916800, z, zp 1052252000, z, zn 1121135999, zp 3263833600, z, zp 2217462400, z, zp 753316800, z, z, zp 1506633600, z, zp 7761715200] [zp 408075, zn 815494, zp 8012, zn 3292, zp 388067, zp 537878, z, z, z, zp 743304, zp 458, zp 46572, zp 64274, z, zp 3083, z, z, z, zp 534282, z, zp 3800, zp 403657, zp 293281, zp 410848, z, zp 228, z, zp 4216, z, z, z, zp 914065, z, zp 2194, z, zp 4256, zp 368319, zp 137899, zp 195337, z, zp 219, z, zp 1192, z, zp 3402, z, z, z, zp 621029, z, zp 1505, z, zp 1518, z, zp 3506, zp 767484, zn 695912, zn 955836, z, zn 704, z, zn 2206, z, zn 223, z, zp 6184],
      z2 := compactPDWitness 3 (zp 1) [zp 31606400, zn 24022399, z, zp 18342400, z, zp 134726400] [zp 5620, zn 4273, zp 234, z, z, zp 11606],
      z3 := compactPDWitness 2 (zp 1) [zp 112985600, z, zp 54400] [zp 10629, z, zp 188],
      mu := [z, z, zp 10499200],
      nu := [zp 1406009600, zp 1119513600, zp 3899798400, zp 1721600, z, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 393259200, zn 683458143, zn 2659199, z, zp 186000, z, zp 100102400, z, zp 240403200, z, zp 590966400, zp 1190904000, zp 19510400, z, z, z, zn 167203199, z, zn 415561599, z, zn 1052945567, zp 828440064, z, zp 95917408, z, zp 434353600, z, zp 219817600, z, zn 1358971871, zp 1040447104, z, zp 746494528, z, zp 718025600, z, zp 647296000, z, zp 11851101, z, zp 50952000, z, zp 26632000, z, zn 155857283, zp 535821471, z, zp 513598400, z, zp 465926400, z, zp 254360800, z, zp 178139600, z, zn 560567999, zp 508721600, z, zp 434262400, z, zp 207264800, z, z, zp 414529600, z, zp 3105222400] [zp 317289, zn 551438, zp 28006, zn 2145, zp 136098, zp 439944, z, z, z, zp 516093, zp 150, zp 2955, zp 54900, z, zp 2971, z, z, z, zp 370287, z, zp 7454, zp 80766, zp 61903, zp 233991, z, zp 855, z, zp 2551, z, z, z, zp 356165, z, zn 53964, z, zp 21550, zp 193966, zp 20590, zp 122486, z, zp 1118, z, zp 627, z, zp 2487, z, z, z, zp 321081, z, zp 51652, z, zn 18533, z, zp 3574, zp 476813, zn 236406, zn 715315, z, zn 503, z, zn 1480, z, zp 10, z, zp 4037],
      z2 := compactPDWitness 3 (zp 1) [zp 26334400, zn 20028799, z, zp 15275200, z, zp 67681600] [zp 5131, zn 3903, zp 166, z, z, zp 8226],
      z3 := compactPDWitness 2 (zp 1) [zp 77996800, z, zp 27200] [zp 8831, z, zp 133],
      mu := [z, z, zp 5318400],
      nu := [zp 703004800, zp 559756800, zp 1949899200, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 1271475200, zn 1504259519, zp 25600, z, zp 3200, z, zp 665600, z, zp 1715200, z, zp 804556800, zp 1780736000, zn 127999, z, z, z, zn 819199, z, zn 2073599, z, zn 952200767, zp 31161728, z, zp 234416, z, zp 6067200, z, zp 16614400, z, zn 1894055, zp 13203456, z, zp 9032192, z, zp 5785600, z, zp 15283200, z, zp 447252, z, zp 51200, z, zp 128000, z, zn 236756, zp 6822144, z, zp 4121600, z, zp 10777600, z, zp 1625600, z, zp 3283200, z, z, zp 3251200, z, zp 6784000, z, zp 9408000, z, z, zp 18816000, z, zp 512896000] [zp 35656, zn 42187, zp 849, zp 1, zn 114, zp 5568, z, z, z, zp 3613, z, zp 4, zp 42, z, zp 547, z, z, z, zp 2500, z, zp 654, zp 19, zn 36, zp 1089, z, zp 10, z, zp 540, z, z, z, zp 1601, z, zp 183, z, zp 712, zp 48, zn 51, zp 2983, z, zp 4, z, zp 60, z, zp 596, z, z, z, zp 4230, z, zp 314, z, zn 63, z, zp 823, zp 22565, zn 275, zn 348, z, zn 407, z, zn 87, z, zn 87, z, zp 1791],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 128000, z, zp 7321600, z, zp 1740800] [zp 533, zp 240, zp 2667, z, z, zp 1261],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 51199],
      nu := [zp 8601600, zp 20300800, zp 67730329600, z, zp 102144000, z, zp 126929254400, z, zp 19515315200] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zn 639, zp 12800, z, zn 11199, z, z, z, z, z, z, zp 217600, zn 25599, z, z, z, zn 12799, z, zn 12799, z, zn 2047, zp 15022592, z, zp 28224, z, zp 7884800, z, zp 8934400, z, zn 11615, zp 6365184, z, zp 4338688, z, zp 7244800, z, zp 8204800, z, zp 214903, z, zp 12800, z, zp 12800, z, zn 1451, zp 3278016, z, zp 5107200, z, zp 5798400, z, zp 4409600, z, zp 4758400, z, z, zp 8819200, z, zp 9625600, z, zp 5606400, z, z, zp 11212800, z, zp 217600] [zp 384, zn 1, zp 384, zp 33, zn 65, zp 3866, z, z, z, zp 2509, zn 28, z, zp 8, z, zp 380, z, z, z, zp 1729, z, zp 467, z, zn 32, zp 2039, z, zn 6, z, zp 426, z, z, z, zp 2887, z, zp 244, z, zp 593, z, zn 32, zp 2310, z, zn 11, z, zp 110, z, zp 431, z, z, z, zp 3270, z, zp 308, z, zp 182, z, zp 567, z, zn 4, zn 2, z, zn 3, z, zp 14, z, zp 12, z, zp 384],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 38400, z, zp 3699200, z, zp 870400] [zp 376, zp 102, zp 1901, z, z, zp 891],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 25599],
      nu := [zp 4300800, zp 10150400, zp 33865164800, z, zp 45196800, z, zp 62643033600, z, zp 9143590400] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 1475148800, zn 1614330775, z, z, zn 25599, z, zn 139110399, z, zp 130457600, z, zp 676352000, zp 1767577600, zn 51199, z, z, z, zp 152268800, z, zn 142847999, z, zn 740316807, zp 162253184, z, zp 16953648, z, zp 77388800, z, zp 41881600, z, zn 250031591, zp 28686080, z, zp 19991360, z, zp 41779200, z, zp 28108800, z, zp 2328756, z, zp 8524800, z, zp 4070400, z, zn 28055420, zp 14821920, z, zp 32819200, z, zp 17689600, z, zp 51916800, z, zp 6649600, z, zn 189542399, zp 103833600, z, zp 13516800, z, zp 23667200, z, z, zp 47334400, z, zp 724966400] [zp 38406, zn 42032, zp 789, z, zn 64, zp 12732, z, z, z, zp 5343, zn 0, zn 35, zp 1331, z, zp 643, z, z, z, zp 3742, z, zp 824, zn 3621, zp 24, zp 6078, z, zp 670, z, zp 1123, z, z, z, zp 7820, z, zp 4318, z, zp 4889, zp 3397, zn 85, zp 3289, z, zn 480, z, zn 635, z, zp 726, z, z, z, zp 5261, z, zn 2421, z, zn 3510, z, zp 1147, zp 17611, zn 99, zn 19637, z, zn 2955, z, zn 3922, z, zp 1163, z, zp 1880],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 76800, z, zp 6656000, z, zp 3046400] [zp 532, zp 144, zp 2546, z, z, zp 1701],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, z],
      nu := [zp 18688000, zp 105702400, zp 59589555200, z, zp 102681600, z, zp 145350707200, z, zp 7941964800] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zp 2016, z, z, z, z, z, z, z, z, z, zp 217600, z, z, z, z, z, z, z, z, zp 1312, zp 78219776, z, zp 8401472, z, zp 54092800, z, z, z, zn 136680287, zp 13829120, z, zp 9693440, z, zp 31936000, z, zp 140800, z, zp 1118959, z, zp 5824000, z, z, z, zn 14715755, zp 7121880, z, zp 22732800, z, zp 115200, z, zp 37721600, z, zn 3199, z, zn 94771199, zp 75443200, z, zp 102400, z, zp 217600, z, z, zp 435200, z, zp 239692800] [zp 380, zp 5, zp 380, z, z, zp 8840, z, z, z, zp 3709, z, z, zp 950, z, zp 378, z, z, z, zp 2614, z, zp 467, z, z, zp 6119, z, zp 23, z, zp 453, z, z, z, zp 8611, z, zp 489, z, zp 994, z, z, z, z, z, z, zn 6, z, zp 380, z, z, z, zp 38, z, zp 34, z, zn 242, z, zp 548, z, zp 3, zn 15460, z, zn 56, z, zn 353, z, zn 6, z, zp 659],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, z, z, zp 2752000, z, zp 1356800] [zp 376, z, zp 1636, z, z, zp 1132],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, z],
      nu := [zp 9344000, zp 52851200, zp 29794777600, z, z, z, zp 71655641600, z, zp 4022297600] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 220345600, zn 231279659, zp 748800, z, zn 66399, z, zn 80665599, z, zp 1051699200, z, zp 306739200, zp 242982400, zn 1747199, z, z, z, zp 85068800, z, zn 1110054399, z, zn 321823083, zp 1105278592, z, zp 130457424, z, zn 40889599, z, zp 1481926400, z, zn 1894481911, zp 5719522976, z, zp 4111149432, z, zn 725644799, z, zp 10929420800, z, zp 15863628, z, zn 2150399, z, zp 139129600, z, zn 234739122, zp 2955242124, z, zn 521983999, z, zp 7856467200, z, zp 50400000, z, zn 697131199, z, zn 122732799, zp 100800000, z, zn 1394207999, z, zp 10446041600, z, z, zp 20892083200, z, zp 4011129600] [zp 237485, zn 249309, zp 6216, zp 807, zn 39580, zp 530448, z, z, z, zp 1210037, zn 71, zn 2870, zp 62746, z, zp 10325, z, z, z, zp 869771, z, zp 5659, zn 86953, zp 15923, zn 18412, z, zp 62404, z, zp 29075, z, z, z, zn 153519, z, zn 17769, z, zp 43720, zp 1133691, zn 246608, zp 695068, z, zn 835061, z, zn 380047, z, zp 56765, z, z, z, zp 2312270, z, zp 19629, z, zn 36327, z, zp 8100, zp 330653, zp 7803, zn 914218, z, zn 259888, z, zn 117209, z, zp 16583, z, zp 9808],
      z2 := compactPDWitness 3 (zp 1) [zp 345600, zp 1907200, z, zp 15404800, z, zp 356985600] [zp 555, zp 3437, zp 1885, z, z, zp 18893],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 1497599],
      nu := [zp 3726073600, zp 720051200, zp 4070489600, z, zp 1491200, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 71200000, zn 74681839, zp 353600, z, zn 38999, z, zn 34233599, z, zp 434243200, z, zp 131084800, zp 78448000, zn 828799, z, z, z, zp 36070400, z, zn 458022399, z, zn 137379023, zp 532837888, z, zp 63052736, z, zn 22044799, z, zp 794003200, z, zn 814230303, zp 2757294464, z, zp 1978650848, z, zn 351811199, z, zp 5312105600, z, zp 7622417, z, zn 1663999, z, zp 81734400, z, zn 100244627, zp 1419983361, z, zn 252700799, z, zp 3812275200, z, zp 25131200, z, zn 341239199, z, zn 61366399, zp 50262400, z, zn 682451199, z, zp 5119209600, z, z, zp 10238419200, z, zp 1618694400] [zp 134991, zn 141627, zp 4434, zp 671, zn 26430, zp 368379, z, z, z, zp 840156, zn 73, zn 2361, zp 43648, z, zp 6003, z, z, z, zp 602905, z, zp 4077, zn 64920, zp 8877, zn 14564, z, zp 37631, z, zp 22522, z, z, z, zn 107198, z, zn 14905, z, zp 33895, zp 823507, zn 140307, zp 540216, z, zn 487418, z, zn 285871, z, zp 39115, z, z, z, zp 1618626, z, zp 15838, z, zn 28228, z, zp 5743, zp 248592, zp 8681, zn 565667, z, zn 155461, z, zn 90423, z, zp 11750, z, zp 6670],
      z2 := compactPDWitness 3 (zp 1) [zp 172800, zp 912000, z, zp 7104000, z, zp 178640000] [zp 392, zp 2327, zp 1292, z, z, zp 13365],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 707199],
      nu := [zp 1863036800, zp 360025600, zp 2035244800, z, z, z, z, z, z] } }
]
private theorem lowerMid3D_batch4_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch4 = true := rfl

private def lowerMid3D_batch5 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 19699200, zn 21618491, zp 12800, z, zn 11199, z, zn 1971199, z, zp 4019200, z, zp 9945600, zp 24192000, zn 38399, z, z, z, zp 2176000, z, zn 4467199, z, zn 11001147, zp 94113920, z, zp 9953040, z, zp 55833600, z, zp 5939200, z, zn 154635447, zp 13989376, z, zp 9813632, z, zp 28224000, z, zp 5529600, z, zp 1350780, z, zp 6195200, z, zp 140800, z, zn 17685454, zp 7228224, z, zp 20582400, z, zp 3584000, z, zp 34579200, z, zp 1456000, z, zn 97420799, zp 69158400, z, zp 3020800, z, zp 4313600, z, z, zp 8627200, z, zp 280588800] [zp 4430, zn 4879, zp 556, zp 3, zn 43, zp 9697, z, z, z, zp 3731, zn 2, zn 21, zp 1026, z, zp 475, z, z, z, zp 2631, z, zp 487, zn 444, zp 9, zp 5758, z, zp 601, z, zp 893, z, z, z, zp 7565, z, zp 1400, z, zp 3145, zp 907, zn 72, zp 612, z, zn 1023, z, zn 1172, z, zp 784, z, z, z, zp 1482, z, zn 646, z, zn 2316, z, zp 757, zp 2245, zn 83, zn 15946, z, zn 2770, z, zn 3289, z, zp 1298, z, zp 988],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 51200, z, zp 3622400, z, zp 1356800] [zp 376, zp 136, zp 1878, z, z, zp 1132],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 25599],
      nu := [zp 9113600, zp 61312000, zp 27458470400, z, zp 36966400, z, zp 68439846400, z, zp 13003609600] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 1) [zp 108800, zp 1712, z, z, z, z, z, z, z, z, z, zp 108800, z, z, z, z, z, z, z, z, zn 527, zp 45370880, z, zp 4951360, z, zp 28256000, z, z, z, zn 78028319, zp 6744064, z, zp 4725248, z, zp 15296000, z, zp 70400, z, zp 649045, z, zp 3091200, z, z, z, zn 8535779, zp 3473136, z, zp 10880000, z, zp 64000, z, zp 17744000, z, zn 1599, z, zn 48710399, zp 35488000, z, zp 51200, z, zp 108800, z, z, zp 217600, z, zp 134617600] [zp 269, zp 6, zp 269, z, z, zp 6733, z, z, z, zp 2590, z, z, zp 735, z, zp 268, z, z, z, zp 1824, z, zp 328, z, z, zp 4197, z, zp 19, z, zp 309, z, z, z, zp 5906, z, zp 318, z, zp 685, z, z, z, z, z, z, zn 4, z, zp 269, z, z, z, zp 27, z, zp 44, z, zn 179, z, zp 382, z, zn 1, zn 11588, z, zn 50, z, zn 245, z, zn 4, z, zp 467],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, z, z, zp 1440000, z, zp 665600] [zp 266, z, zp 1184, z, z, zp 792],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, z],
      nu := [zp 4556800, zp 30656000, zp 13729235200, z, z, z, zp 33019366400, z, zp 5560339200] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 626118400, zn 662234974, zp 294400, z, zn 27199, z, zn 76659199, z, zp 1440326400, z, zp 488934400, zp 700550400, zn 687999, z, z, z, zp 81075200, z, zn 1524793599, z, zn 516832700, zp 598242304, z, zp 70821888, z, zp 86992000, z, zp 761795200, z, zn 1012269311, zp 2803307872, z, zp 2014925704, z, zn 74921599, z, zp 5135216000, z, zp 8586336, z, zp 10723200, z, zp 81993600, z, zn 122895575, zp 1448451828, z, zn 56044799, z, zp 3693027200, z, zp 23265600, z, zn 88229599, z, zn 215590399, zp 46531200, z, zn 176431999, z, zp 4720827200, z, z, zp 9441654400, z, zp 2156537600] [zp 400352, zn 423457, zp 4436, zp 188, zn 21732, zp 390734, z, z, z, zp 847138, zn 16, zn 1659, zp 46309, z, zp 6796, z, z, z, zp 608899, z, zp 6434, zn 49018, zn 479, zp 56992, z, zp 15341, z, zp 8050, z, z, z, zn 22640, z, zn 87271, z, zp 61468, zp 920999, zn 77329, zp 494366, z, zn 296532, z, zn 137076, z, zp 56470, z, z, z, zp 1551832, z, zp 78724, z, zn 51430, z, zp 5792, zp 312643, zp 18473, zn 662338, z, zn 110820, z, zn 50767, z, zp 19504, z, zp 7069],
      z2 := compactPDWitness 3 (zp 1) [zp 124800, zp 752000, z, zp 7916800, z, zp 175110400] [zp 326, zp 2307, zp 1606, z, z, zp 13232],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 588799],
      nu := [zp 1826259200, zp 389734400, zp 2179004800, z, zp 67353600, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 276496000, zn 291345939, zn 263999, z, zp 40600, z, zn 49345599, z, zp 709192000, z, zp 236804800, zp 307046400, zp 636800, z, z, z, zp 52052800, z, zn 746873599, z, zn 250111435, zp 288403456, z, zp 34380032, z, zp 41542400, z, zp 383980800, z, zn 455625727, zp 1351431808, z, zp 969760256, z, zn 64307199, z, zp 2505251200, z, zp 4125704, z, zp 4939200, z, zp 45963200, z, zn 54258335, zp 695975967, z, zn 47350399, z, zp 1798809600, z, zp 14805600, z, zn 71231599, z, zn 107795199, zp 29611200, z, zn 142449599, z, zp 2332325600, z, z, zp 4664651200, z, zp 922016000] [zp 266047, zn 280343, zp 2988, zn 253, zp 30727, zp 269972, z, z, z, zp 588187, zp 39, zp 3666, zp 32184, z, zp 2183, z, z, z, zp 422074, z, zp 4597, zn 47481, zp 4743, zp 38808, z, zn 33, z, zp 2220, z, z, z, zn 27988, z, zn 67081, z, zp 47905, zp 682411, zp 36894, zp 360551, z, zp 387, z, zn 65, z, zp 5431, z, z, z, zp 1090374, z, zp 60167, z, zn 39927, z, zp 4280, zp 227862, zn 49753, zn 426167, z, zn 473, z, zn 668, z, zn 830, z, zp 4042],
      z2 := compactPDWitness 3 (zp 1) [zp 179200, zn 710399, z, zp 3340800, z, zp 87627200] [zp 412, zn 1723, zp 599, z, z, zp 9360],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 528000],
      nu := [zp 913129600, zp 194867200, zp 1089502400, z, z, z, z, zp 58974400, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 435200, zn 2559, zp 64000, z, zn 17599, z, zp 51200, z, zp 51200, z, z, zp 435200, zn 179199, z, z, z, zn 153599, z, zn 179199, z, zn 10495, zp 31161728, z, zp 247216, z, zp 26342400, z, zp 27033600, z, zn 2715303, zp 38981632, z, zp 27546624, z, zp 41548800, z, zp 43648000, z, zp 447252, z, zp 230400, z, zp 76800, z, zn 292756, zp 20141568, z, zp 29542400, z, zp 31334400, z, zp 23052800, z, zp 22944000, z, zn 2764799, zp 46105600, z, zp 46105600, z, zp 25408000, z, z, zp 50816000, z, zp 5376000] [zp 540, zn 4, zp 540, zp 119, zn 330, zp 5558, z, z, z, zp 6232, zn 32, z, zp 45, z, zp 548, z, z, z, zp 4420, z, zp 678, zp 95, zn 283, zp 4720, z, zp 37, z, zp 732, z, z, z, zp 6667, z, zp 108, z, zp 1225, zp 95, zn 330, zp 4842, z, zn 252, z, zn 6, z, zp 1280, z, z, z, zp 7004, z, zp 555, z, zn 528, z, zp 1015, z, zn 18, zn 489, z, zn 493, z, zn 601, z, zp 1747, z, zp 1155],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 204800, z, zp 7296000, z, zp 3379200] [zp 534, zp 384, zp 2645, z, z, zp 1797],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 127999],
      nu := [zp 25395200, zp 20300800, zp 57650790400, z, zp 101248000, z, zp 110590105600, z, zp 54696166400] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 2050329600, zn 2562660479, zp 19200, z, zp 2400, z, zn 1638399, z, zp 345600, z, zp 1537600000, zp 3203532800, zn 76799, z, z, z, zp 2022400, z, zn 473599, z, zn 1922009855, zp 15022592, z, zp 60224, z, zp 7475200, z, zp 12672000, z, zn 275295, zp 18792448, z, zp 13255936, z, zp 11955200, z, zp 20147200, z, zp 214903, z, zp 25600, z, zp 51200, z, zp 148, zp 9677952, z, zp 8524800, z, zp 14387200, z, zp 3987200, z, zp 6396800, z, zn 1382399, zp 7974400, z, zp 12902400, z, zp 11059200, z, z, zp 22118400, z, zp 1153433600] [zp 181119, zn 226383, zp 2336, zp 2, zn 361, zp 15463, z, z, z, zp 17308, z, zp 21, zp 63, z, zp 1519, z, z, z, zp 12254, z, zp 1884, zn 144, zn 173, zp 7731, z, zn 47, z, zp 1688, z, z, z, zp 11052, z, zp 510, z, zp 2014, zp 31, zn 284, zp 13105, z, zp 1, z, zp 586, z, zp 1909, z, z, z, zp 18625, z, zp 1038, z, zp 32, z, zp 2190, zp 135831, zn 906, zn 320, z, zp 8, z, zn 79, z, zn 79, z, zp 1675],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 76800, z, zp 3635200, z, zp 1676800] [zp 377, zp 204, zp 1876, z, z, zp 1265],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 38399],
      nu := [zp 12697600, zp 10150400, zp 28825395200, z, zp 45222400, z, zp 48185932800, z, zp 19504550400] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 12882252800, zn 14107987583, zn 4761599, z, zp 736000, z, zp 1656780800, z, zp 16640281600, z, zp 8555571200, zp 15451315200, zp 11801600, z, z, z, zn 1811763199, z, zn 18218393599, z, zn 9381677183, zp 7072219008, z, zp 845448176, z, zp 2930432000, z, zp 6210252800, z, zn 12575679623, zp 21798591488, z, zp 15665423616, z, zp 6555750400, z, zp 34048921600, z, zp 101504772, z, zp 350515200, z, zp 744115200, z, zn 1502594576, zp 11263197312, z, zp 4646963200, z, zp 24528204800, z, zp 1428339200, z, zp 4716691200, z, zn 4110540799, zp 2856678400, z, zp 9433600000, z, zp 26960243200, z, z, zp 53920486400, z, zp 28034611200] [zp 453998, zn 497199, zp 3233, zn 167, zp 32598, zp 334799, z, z, z, zp 590572, zp 26, zp 3989, zp 40015, z, zp 2158, z, z, z, zp 424414, z, zp 9053, zp 58389, zp 13257, zp 138783, z, zp 172, z, zp 2300, z, z, z, zp 177611, z, zn 113675, z, zp 35166, zp 586445, zp 26707, zp 294480, z, zp 154, z, zp 885, z, zp 3359, z, z, z, zp 922466, z, zp 104274, z, zn 29827, z, zp 4289, zp 301520, zn 59128, zn 595080, z, zn 476, z, zn 1214, z, zn 1327, z, zp 4009],
      z2 := compactPDWitness 3 (zp 1) [zp 2688000, zn 13132799, z, zp 77158400, z, zp 1367040000] [zp 1592, zn 8249, zp 2990, z, z, zp 36971],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 9523200],
      nu := [zp 14201036800, zp 4607308800, zp 19776921600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 6599257600, zn 7015789695, zn 7891199, z, zp 447200, z, zp 512460800, z, zp 7955878400, z, zp 3891648000, zp 7459404800, zp 18969600, z, z, z, zn 540889599, z, zn 8456204799, z, zn 4156756223, zp 3409408512, z, zp 398528064, z, zp 1453401600, z, zp 2911014400, z, zn 5542444255, zp 10508767232, z, zp 7540794624, z, zp 2803622400, z, zp 15914969600, z, zp 48772683, z, zp 171532800, z, zp 360115200, z, zn 641423771, zp 5411926368, z, zp 1994304000, z, zp 11435366400, z, zp 661331200, z, zp 1877488000, z, zn 2055270399, zp 1322662400, z, zp 3755084800, z, zp 12261331200, z, z, zp 24522662400, z, zp 11306956800] [zp 324941, zn 345454, zp 3194, zn 388, zp 52994, zp 227466, z, z, z, zp 410048, zp 22, zp 2381, zp 27478, z, zp 4302, z, z, z, zp 294241, z, zp 3476, zp 25233, zp 19648, zp 97698, z, zp 2942, z, zp 1950, z, z, z, zp 109397, z, zn 80598, z, zp 51937, zp 391745, zp 9647, zp 203183, z, zp 34228, z, zp 7151, z, zp 10830, z, z, z, zp 621000, z, zp 69758, z, zn 42968, z, zp 2884, zp 191623, zn 97318, zn 366855, z, zp 10492, z, zp 1406, z, zp 3795, z, zp 3145],
      z2 := compactPDWitness 3 (zp 1) [zp 7769600, zn 20403199, z, zp 55296000, z, zp 681561600] [zp 2774, zn 7354, zp 1061, z, z, zp 26105],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 15782400],
      nu := [zp 7100518400, zp 2303654400, zp 9888460800, z, z, z, z, zp 303859200, z] } }
]
private theorem lowerMid3D_batch5_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch5 = true := rfl

private def lowerMid3D_batch6 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 12543744000, zn 16553934943, zn 23731199, z, zp 3459200, z, zp 6937651200, z, zp 10587494400, z, zp 12702796800, zp 21847475200, zp 69452800, z, z, z, zn 9130316799, z, zn 13953228799, z, zn 16832239775, zp 11775714432, z, zp 1408924304, z, zp 7886412800, z, zp 6009574400, z, zn 20963252663, zp 20733944960, z, zp 14886253920, z, zp 19180953600, z, zp 22032230400, z, zp 169012188, z, zp 947097600, z, zp 724377600, z, zn 2501919782, zp 10713101040, z, zp 13657344000, z, zp 15943936000, z, zp 9137113600, z, zp 9900934400, z, zn 7021439999, zp 18274227200, z, zp 19802086400, z, zp 12024588800, z, z, zp 24049177600, z, zp 50099686400] [zp 447993, zn 591220, zp 3819, zn 847, zp 159753, zp 403593, z, z, z, zp 575969, zp 124, zp 19124, zp 48286, z, zp 2155, z, z, z, zp 413529, z, zp 20028, zp 247777, zp 106330, zp 271080, z, zp 93, z, zp 2731, z, z, z, zp 532833, z, zn 91082, z, zp 13367, zp 378131, zp 80476, zp 207182, z, zp 164, z, zp 984, z, zp 2504, z, z, z, zp 612039, z, zp 100221, z, zn 11400, z, zp 4342, zp 453679, zn 285751, zn 717003, z, zn 468, z, zn 1720, z, zn 523, z, zp 4046],
      z2 := compactPDWitness 3 (zp 1) [zp 46259200, zn 75878399, z, zp 126080000, z, zp 1328409600] [zp 6790, zn 11174, zp 1027, z, z, zp 36445],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zp 47462400],
      nu := [zp 13507456000, zp 7671475200, zp 17741491200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 6331814400, zn 7966560255, zn 23475199, z, zp 1251200, z, zp 1923827200, z, zp 4696960000, z, zp 5644172800, zp 10028403200, zp 78400000, z, z, z, zn 2397670399, z, zn 5897139199, z, zn 7185303935, zp 5676891648, z, zp 660529856, z, zp 3211456000, z, zp 2565171200, z, zn 9246249503, zp 9995517440, z, zp 7171690880, z, zp 6584320000, z, zp 9473702400, z, zp 81209757, z, zp 379699200, z, zp 311078400, z, zn 1068013187, zp 5147607060, z, zp 4695667200, z, zp 6822707200, z, zp 2415270400, z, zp 2902659200, z, zn 3510719999, zp 4830540800, z, zp 5805427200, z, zp 4681958400, z, z, zp 9363916800, z, zp 20028659200] [zp 318289, zn 400468, zp 8814, zn 1179, zp 88700, zp 288028, z, z, z, zp 399909, zp 63, zp 2858, zp 35813, z, zp 2738, z, z, z, zp 286933, z, zp 5482, zp 96708, zp 41528, zp 166004, z, zp 1955, z, zp 2194, z, z, z, zp 263433, z, zn 83346, z, zp 30723, zp 236110, zp 22775, zp 136449, z, zp 3906, z, zp 1842, z, zp 2508, z, z, z, zp 379034, z, zp 74038, z, zn 25789, z, zp 2765, zp 283726, zn 152192, zn 465599, z, zp 1198, z, zn 311, z, zp 913, z, zp 3016],
      z2 := compactPDWitness 3 (zp 1) [zp 69849600, zn 82585599, z, zp 98163200, z, zp 649894400] [zp 8353, zn 9886, zp 581, z, z, zp 25492],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 46950400],
      nu := [zp 6753728000, zp 3835737600, zp 8870745600, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 4) [zp 4735974400, zn 9441656031, zn 49446399, z, zp 6875200, z, zp 4678860800, z, zp 4330547200, z, zp 8897152000, zp 18825804800, zp 212992000, z, z, z, zn 9254502399, z, zn 8603903999, z, zn 17959729215, zp 15938654080, z, zp 1907518960, z, zp 10273382400, z, zp 4170803200, z, zn 30850114711, zp 14715919744, z, zp 10577560608, z, zp 18243251200, z, zp 12222182400, z, zp 228761220, z, zp 1242265600, z, zp 510899200, z, zn 3668451474, zp 7603624656, z, zp 13113318400, z, zp 8785356800, z, zp 11308582400, z, zp 7009248000, z, zn 11129651199, zp 22617164800, z, zp 15152230400, z, zp 5075891200, z, z, zp 10151782400, z, zp 76072857600] [zp 275270, zn 548794, zp 5896, zn 2873, zp 310480, zp 398259, z, z, z, zp 485234, zp 400, zp 37196, zp 47639, z, zp 2161, z, z, z, zp 348782, z, zp 2627, zp 271958, zp 199656, zp 259044, z, zp 207, z, zp 2734, z, z, z, zp 601548, z, zp 1477, z, zp 3096, zp 251712, zp 80737, zp 106436, z, zp 70, z, zp 547, z, zp 2333, z, z, z, zp 403011, z, zp 1024, z, zp 1090, z, zp 2436, zp 517146, zn 601891, zn 766435, z, zn 593, z, zn 1513, z, zp 107, z, zp 4716],
      z2 := compactPDWitness 3 (zp 1) [zp 302438400, zn 226047999, z, zp 169625600, z, zp 918758400] [zp 17386, zn 13000, zp 662, z, z, zp 30309],
      z3 := compactPDWitness 2 (zp 1) [zp 1133952000, z, zp 435200] [zp 33672, z, zp 532],
      mu := [z, z, zp 98892800],
      nu := [zp 9586918400, zp 10383488000, zp 28394828800, zp 1229107200, z, z, zp 789555200, z, z] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 2947392000, zn 5036304127, zn 22764799, z, zp 1596000, z, zp 622976000, z, zp 1769894400, z, zp 4329881600, zp 8637606400, zp 184230400, z, z, z, zn 1003609599, z, zn 3012774399, z, zn 7666603775, zp 7683781120, z, zp 888370240, z, zp 3729036800, z, zp 1488524800, z, zn 13378460319, zp 7094319616, z, zp 5088266112, z, zp 4854195200, z, zp 4006144000, z, zp 109918955, z, zp 436851200, z, zp 182937600, z, zn 1533186899, zp 3653514684, z, zp 3435302400, z, zp 2915289600, z, zp 1949708800, z, zp 1109820800, z, zn 5564825599, zp 3899417600, z, zp 2219776000, z, zp 1366636800, z, z, zp 2733273600, z, zp 29547980800] [zp 217157, zn 371071, zp 22498, zn 1676, zp 103354, zp 335044, z, z, z, zp 336909, zp 118, zp 1939, zp 41826, z, zp 2089, z, z, z, zp 241644, z, zp 7946, zp 45901, zp 43321, zp 164946, z, zp 531, z, zp 1783, z, z, z, zp 230528, z, zn 93251, z, zp 23462, zp 130405, zp 8231, zp 69198, z, zp 667, z, zp 334, z, zp 1720, z, z, z, zp 190254, z, zp 84430, z, zn 19997, z, zp 2525, zp 319023, zn 190463, zn 578535, z, zn 502, z, zn 1104, z, zn 76, z, zp 2975],
      z2 := compactPDWitness 3 (zp 1) [zp 247462400, zn 188671999, z, zp 144204800, z, zp 464947200] [zp 15728, zn 11995, zp 481, z, z, zp 21561],
      z3 := compactPDWitness 2 (zp 1) [zp 243200, z, zp 217600] [zp 409, z, zp 376],
      mu := [z, z, zp 45529600],
      nu := [zp 4793459200, zp 5191744000, zp 14197414400, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 1269145600, zn 1501525839, zp 25600, z, zp 3200, z, zp 691200, z, zp 1792000, z, zp 803097600, zp 1777484800, zn 102399, z, z, z, zn 844799, z, zn 2150399, z, zn 950458095, zp 31161728, z, zp 234416, z, zp 6067200, z, zp 16588800, z, zn 1993719, zp 13164160, z, zp 9002720, z, zp 5785600, z, zp 15257600, z, zp 447252, z, zp 51200, z, zp 128000, z, zn 249214, zp 6801840, z, zp 4121600, z, zp 10777600, z, zp 1625600, z, zp 3283200, z, z, zp 3251200, z, zp 6784000, z, zp 9408000, z, z, zp 18816000, z, zp 512256000] [zp 35623, zn 42149, zp 825, zp 1, zn 86, zp 5569, z, z, z, zp 3608, z, zp 5, zp 42, z, zp 547, z, z, z, zp 2495, z, zp 656, zp 19, zn 32, zp 1089, z, zp 10, z, zp 541, z, z, z, zp 1603, z, zp 184, z, zp 707, zp 50, zn 35, zp 2978, z, zp 5, z, zp 69, z, zp 618, z, z, z, zp 4229, z, zp 345, z, zn 84, z, zp 814, zp 22544, zn 247, zn 364, z, zn 428, z, zn 80, z, zn 78, z, zp 1863],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 102400, z, zp 7321600, z, zp 1740800] [zp 532, zp 192, zp 2671, z, z, zp 1261],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 51199],
      nu := [zp 8576000, zp 20300800, zp 67728051200, z, zp 108364800, z, zp 126930380800, z, zp 19518080000] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zn 2879, zp 6400, z, zp 800, z, z, z, z, z, z, zp 217600, zn 25599, z, z, z, zn 12799, z, zn 12799, z, zn 1855, zp 15022592, z, zp 28224, z, zp 7884800, z, zp 8934400, z, zn 12319, zp 6346240, z, zp 4324480, z, zp 7244800, z, zp 8192000, z, zp 214903, z, zp 12800, z, zp 12800, z, zn 1539, zp 3268260, z, zp 5107200, z, zp 5785600, z, zp 4409600, z, zp 4758400, z, z, zp 8819200, z, zp 9625600, z, zp 5606400, z, z, zp 11212800, z, zp 217600] [zp 381, zn 7, zp 381, zp 17, zn 66, zp 3866, z, z, z, zp 2505, zp 2, z, zp 7, z, zp 378, z, z, z, zp 1726, z, zp 464, z, zn 33, zp 2039, z, zn 4, z, zp 423, z, z, z, zp 2892, z, zp 245, z, zp 567, z, zn 33, zp 2310, z, zn 10, z, zp 109, z, zp 427, z, z, z, zp 3271, z, zp 300, z, zp 163, z, zp 572, z, zn 4, zn 2, z, zn 3, z, zp 15, z, zp 13, z, zp 381],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 25600, z, zp 3699200, z, zp 870400] [zp 376, zp 68, zp 1902, z, z, zp 891],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 12799],
      nu := [zp 4288000, zp 10150400, zp 33864025600, z, zp 47936000, z, zp 62640921600, z, zp 9143283200] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 1422156800, zn 1556150815, zp 12800, z, zp 1600, z, zn 124057599, z, zp 131430400, z, zp 650777600, zp 1703705600, zn 76799, z, z, z, zp 135756800, z, zn 143871999, z, zn 712256607, zp 186931072, z, zp 19871984, z, zp 87270400, z, zp 40601600, z, zn 304847639, zp 27192832, z, zp 18922624, z, zp 41651200, z, zp 26240000, z, zp 2682948, z, zp 9728000, z, zp 3942400, z, zn 34624034, zp 14050368, z, zp 32665600, z, zp 16384000, z, zp 53504000, z, zp 6252800, z, zn 206335999, zp 107008000, z, zp 12723200, z, zp 22566400, z, z, zp 45132800, z, zp 830284800] [zp 37710, zn 41266, zp 785, z, zn 79, zp 13667, z, z, z, zp 5201, z, zp 2, zp 1454, z, zp 650, z, z, z, zp 3638, z, zp 816, zn 3289, zn 3, zp 6386, z, zp 681, z, zp 1138, z, z, z, zp 8009, z, zp 4320, z, zp 4905, zp 3485, zn 55, zp 2970, z, zn 578, z, zn 750, z, zp 739, z, z, z, zp 5045, z, zn 2418, z, zn 3513, z, zp 1154, zp 17258, zn 114, zn 22306, z, zn 3365, z, zn 4239, z, zp 1313, z, zp 1915],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 76800, z, zp 6988800, z, zp 2944000] [zp 532, zp 144, zp 2611, z, z, zp 1671],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 25599],
      nu := [zp 17715200, zp 121779200, zp 59537715200, z, zp 119987200, z, zp 145341952000, z, zp 7989888000] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zn 1023, zn 6399, z, zn 799, z, z, z, z, z, zp 12800, zp 217600, z, z, z, z, z, z, z, z, zn 2687, zp 90116608, z, zp 9830976, z, zp 56384000, z, z, z, zn 164485279, zp 13109248, z, zp 9179136, z, zp 30182400, z, zp 140800, z, zp 1289147, z, zp 6169600, z, z, z, zn 17981459, zp 6751152, z, zp 21465600, z, zp 115200, z, zp 35584000, z, zn 3199, z, zn 103167999, zp 71168000, z, zp 102400, z, zp 217600, z, z, zp 435200, z, zp 301158400] [zp 381, zn 2, zp 381, zn 16, z, zp 9489, z, z, z, zp 3611, zn 1, z, zp 1036, z, zp 379, z, z, z, zp 2542, z, zp 464, z, z, zp 5942, z, zp 36, z, zp 451, z, z, z, zp 8359, z, zp 461, z, zp 1002, z, z, z, z, z, z, zn 6, z, zp 381, z, z, z, zp 39, z, zp 35, z, zn 238, z, zp 550, zp 34, zn 6, zn 17333, z, zn 60, z, zn 372, z, zn 6, z, zp 689],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, z, z, zp 2867200, z, zp 1305600] [zp 376, z, zp 1671, z, z, zp 1109],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 12800],
      nu := [zp 8857600, zp 60889600, zp 29768857600, z, z, z, zp 71595059200, z, zp 4018790400] } }
]
private theorem lowerMid3D_batch6_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch6 = true := rfl

private def lowerMid3D_batch7 : List CellPairCert := [
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 7) 8, mHi := qmk (zp 15) 16, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 429496729600,
      z1 := compactPDWitness 11 (zp 1) [zp 435200, zp 15596, zp 76800, z, zn 15999, z, zp 25600, z, zp 512000, z, zp 204800, zp 435200, zn 230399, z, z, z, zn 51199, z, zn 716799, z, zn 41527, zp 733931392, z, zp 84727024, z, zp 234854400, z, zp 75340800, z, zn 1391434391, zp 161074304, z, zp 115173728, z, zp 88320000, z, zp 235545600, z, zp 10533828, z, zp 27315200, z, zp 665600, z, zn 166357634, zp 83226096, z, zp 58624000, z, zp 173004800, z, zp 75737600, z, zp 19590400, z, zn 448691199, zp 151475200, z, zp 39398400, z, zp 212492800, z, z, zp 424985600, z, zp 2739865600] [zp 539, zp 29, zp 538, zp 142, zn 435, zp 27085, z, z, z, zp 12686, zn 29, zp 2, zp 3128, z, zp 776, z, z, z, zp 9079, z, zp 809, zp 47, zn 97, zp 8669, z, zp 252, z, zp 601, z, z, z, zp 6962, z, zn 5666, z, zp 8411, zp 950, zn 1381, zp 2754, z, zn 10212, z, zn 3152, z, zp 9365, z, z, z, zp 18568, z, zp 5476, z, zn 6994, z, zp 1077, zp 380, zn 97, zn 51376, z, zn 7242, z, zn 2476, z, zp 6326, z, zp 1161],
      z2 := compactPDWitness 3 (zp 1) [zp 435200, zp 256000, z, zp 14028800, z, zp 11264000] [zp 533, zp 480, zp 3694, z, z, zp 3334],
      z3 := compactPDWitness 2 (zp 1) [zp 435200, z, zp 435200] [zp 532, z, zp 532],
      mu := [z, z, zn 153599],
      nu := [zp 104934400, zp 478131200, zp 54030003200, zp 15564800, z, z, zp 150141414400, z, zp 8543411200] },
    hi := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 12953600, zn 13572015, zn 172799, z, zp 29600, z, zp 524800, z, zp 32691200, z, zp 11929600, zp 14694400, zp 448000, z, z, z, zn 473599, z, zn 34854399, z, zn 13234207, zp 353817088, z, zp 41398336, z, zp 113280000, z, zp 14976000, z, zn 701930399, zp 77651456, z, zp 55416192, z, zp 42841600, z, zp 100940800, z, zp 5061467, z, zp 13260800, z, zp 1881600, z, zn 82132659, zp 39989844, z, zp 28262400, z, zp 74342400, z, zp 36537600, z, zp 6294400, z, zn 224345599, zp 73075200, z, zp 12697600, z, zp 84825600, z, z, zp 169651200, z, zp 1404134400] [zp 3589, zn 3781, zp 567, zn 47, zp 469, zp 18802, z, z, z, zp 8808, zp 8, zp 55, zp 2200, z, zp 379, z, z, z, zp 6292, z, zp 576, zp 146, zp 140, zp 6022, z, zp 4, z, zp 404, z, z, z, zp 4864, z, zn 4059, z, zp 5732, zp 9109, zn 721, zp 838, z, zp 7, z, zp 45, z, zp 748, z, z, z, zp 11460, z, zp 3883, z, zn 4758, z, zp 718, zp 3324, zn 1171, zn 37294, z, zn 81, z, zn 221, z, zp 180, z, zp 813],
      z2 := compactPDWitness 3 (zp 1) [zp 256000, zn 499199, z, zp 5657600, z, zp 5644800] [zp 427, zn 1168, zp 2054, z, z, zp 2360],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 345600],
      nu := [zp 52467200, zp 239065600, zp 27015001600, zp 184537600, z, z, zp 72392115200, z, zp 3620556800] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 15) 16, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 230963200, zn 242132473, zp 752000, z, zn 59599, z, zn 89254399, z, zp 1065369600, z, zp 299360000, zp 254092800, zn 1689599, z, z, z, zp 94028800, z, zn 1123187199, z, zn 313721011, zp 1060874112, z, zp 125105264, z, zn 40870399, z, zp 1388019200, z, zn 1930734167, zp 5750537344, z, zp 4133440608, z, zn 807180799, z, zp 10998854400, z, zp 15226308, z, zn 1715199, z, zp 125836800, z, zn 239058434, zp 2971267056, z, zn 580646399, z, zp 7906425600, z, zp 61708800, z, zn 776347199, z, zn 135308799, zp 123417600, z, zn 1552639999, z, zp 10522630400, z, z, zp 21045260800, z, zp 4248044800] [zp 243141, zn 254938, zp 6701, zp 792, zn 34427, zp 519989, z, z, z, zp 1213313, zn 62, zn 2387, zp 61434, z, zp 10437, z, z, z, zp 872125, z, zp 5728, zn 93974, zp 16945, zn 18855, z, zp 72230, z, zp 33122, z, z, z, zn 170308, z, zn 20003, z, zp 46694, zp 1121715, zn 233926, zp 666151, z, zn 881273, z, zn 397082, z, zp 52353, z, z, z, zp 2320676, z, zp 21759, z, zn 38723, z, zp 8108, zp 315193, zp 6296, zn 950597, z, zn 264965, z, zn 118098, z, zp 14424, z, zp 10223],
      z2 := compactPDWitness 3 (zp 1) [zp 332800, zp 1843200, z, zp 15008000, z, zp 358924800] [zp 544, zp 3387, zp 1870, z, z, zp 18944],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 1503999],
      nu := [zp 3746278400, zp 691123200, zp 3968012800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 88880000, zn 90654455, zp 230400, z, zn 25599, z, zn 45516799, z, zp 449952000, z, zp 131347200, zp 92579200, zn 515199, z, z, z, zp 46582400, z, zn 460678399, z, zn 133922031, zp 511431168, z, zp 60584896, z, zn 32089599, z, zp 728825600, z, zn 829924959, zp 2772246016, z, zp 1989387712, z, zn 468515199, z, zp 5271011200, z, zp 7316187, z, zn 2559999, z, zp 74073600, z, zn 102049259, zp 1427683284, z, zn 336291199, z, zp 3782656000, z, zp 42795200, z, zn 448067999, z, zn 67654399, zp 85590400, z, zn 896108799, z, zp 5013337600, z, z, zp 10026675200, z, zp 1699078400] [zp 150826, zn 153868, zp 4463, zp 391, zn 16070, zp 361474, z, z, z, zp 842431, zn 42, zn 1497, zp 42840, z, zp 5545, z, z, z, zp 604540, z, zp 3716, zn 77255, zp 8455, zn 22266, z, zp 55520, z, zp 36505, z, z, z, zn 142373, z, zn 5403, z, zp 40088, zp 763710, zn 94622, zp 511130, z, zn 548718, z, zn 357700, z, zp 30121, z, z, z, zp 1601767, z, zp 7440, z, zn 32786, z, zp 5909, zp 222938, zp 4294, zn 587812, z, zn 167057, z, zn 108097, z, zp 8655, z, zp 6879],
      z2 := compactPDWitness 3 (zp 1) [zp 102400, zp 569600, z, zp 6688000, z, zp 179593600] [zp 289, zp 1969, zp 1671, z, z, zp 13401],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 460799],
      nu := [zp 1873139200, zp 345561600, zp 1984006400, zp 9600, z, zp 3200, zp 9600, zp 3200, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 54400, zp 486, zp 3200, z, zp 400, z, z, z, zp 6400, z, zp 6400, zp 54400, zn 9599, z, z, z, zn 3199, z, zn 9599, z, zp 134, zp 25188736, z, zp 2676592, z, zp 14240000, z, zp 1721600, z, zn 45172807, zp 3615232, z, zp 2540224, z, zp 6931200, z, zp 1945600, z, zp 361524, z, zp 1555200, z, zp 3200, z, zn 5203854, zp 1867968, z, zp 4880000, z, zp 1443200, z, zp 8180800, z, zp 680800, z, zn 26236799, zp 16361600, z, zp 1388800, z, zp 1579200, z, z, zp 3158400, z, zp 88035200] [zp 191, zp 3, zp 191, zp 17, zn 49, zp 5017, z, z, z, zp 1897, zp 2, z, zp 534, z, zp 243, z, z, z, zp 1339, z, zp 237, z, zn 16, zp 2838, z, zp 168, z, zp 280, z, z, z, zp 3654, z, zn 59, z, zp 1728, zp 33, zn 50, zp 343, z, zn 738, z, zn 599, z, zp 731, z, z, z, zp 1026, z, zp 292, z, zn 1355, z, zp 407, zp 33, z, zn 9003, z, zn 1645, z, zn 1436, z, zp 1375, z, zp 521],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 9600, z, zp 944000, z, zp 342400] [zp 188, zp 51, zp 960, z, z, zp 569],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 6399],
      nu := [zp 2355200, zp 16409600, zp 6859436800, z, zp 7555200, z, zp 17108038400, z, zp 3253945600] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 1) [zp 27200, zp 344, z, z, z, z, z, z, z, z, z, zp 27200, z, z, z, z, z, z, z, z, zn 375, zp 12143104, z, zp 1333888, z, zp 7222400, z, z, z, zn 22007519, zp 1742848, z, zp 1222336, z, zp 3843200, z, zp 19200, z, zp 173711, z, zp 795200, z, z, z, zn 2422979, zp 897552, z, zp 2734400, z, zp 16000, z, zp 4331200, z, zn 399, z, zn 13118399, zp 8662400, z, zp 12800, z, zp 27200, z, z, zp 54400, z, zp 40003200] [zp 134, zp 3, zp 134, z, z, zp 3483, z, z, z, zp 1317, z, z, zp 383, z, zp 134, z, z, z, zp 928, z, zp 163, z, z, zp 2073, z, zp 9, z, zp 152, z, z, z, zp 2919, z, zp 152, z, zp 333, z, z, z, z, z, z, zn 2, z, zp 134, z, z, z, zp 15, z, zp 15, z, zn 95, z, zp 189, z, zn 2, zn 6317, z, zn 27, z, zn 123, z, zn 1, z, zp 251],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, z, z, zp 368000, z, zp 169600] [zp 133, z, zp 599, z, z, zp 400],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, z],
      nu := [zp 1177600, zp 8204800, zp 3429718400, z, z, z, zp 8248734400, z, zp 1389035200] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 583680000, zn 616163354, zp 281600, z, zn 44799, z, zn 114092799, z, zp 1486419200, z, zp 470233600, zp 650566400, zn 723199, z, z, z, zp 120377600, z, zn 1569932799, z, zn 495735536, zp 719195392, z, zp 85765024, z, zp 162976000, z, zp 668953600, z, zn 1350871807, zp 2695165280, z, zp 1937076360, z, zn 110044799, z, zp 4941193600, z, zp 10322328, z, zp 19651200, z, zp 76982400, z, zn 162064209, zp 1392575220, z, zn 84716799, z, zp 3556368000, z, zp 60300800, z, zn 151928799, z, zn 402652799, zp 120601600, z, zn 303830399, z, zp 4574486400, z, z, zp 9148972800, z, zp 2937267200] [zp 386546, zn 408069, zp 4345, zp 186, zn 25091, zp 428345, z, z, z, zp 830637, zn 29, zn 2785, zp 51094, z, zp 4418, z, z, z, zp 597002, z, zp 9152, zn 75560, zn 4034, zp 97199, z, zp 11526, z, zp 11232, z, z, z, zn 33915, z, zn 157329, z, zp 70472, zp 984420, zn 43706, zp 396810, z, zn 149319, z, zn 136641, z, zp 40550, z, z, z, zp 1522862, z, zp 139760, z, zn 58796, z, zp 5776, zp 311425, zp 40247, zn 805124, z, zn 52034, z, zn 47023, z, zp 11660, z, zp 7093],
      z2 := compactPDWitness 3 (zp 1) [zp 131200, zp 803200, z, zp 8268800, z, zp 168595200] [zp 336, zp 2392, zp 1590, z, z, zp 12984],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 563199],
      nu := [zp 1755808000, zp 468531200, zp 2090057600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 315619200, zn 329384739, zn 496799, z, zp 46700, z, zn 62457599, z, zp 743560000, z, zp 241470400, zp 343816000, zp 1166400, z, z, z, zp 65408000, z, zn 776172799, z, zn 253354331, zp 346713088, z, zp 40923936, z, zp 86832000, z, zp 334716800, z, zn 607815359, zp 1299297920, z, zp 932333440, z, zn 44283199, z, zp 2351040000, z, zp 4959842, z, zp 10008000, z, zp 42523200, z, zn 70943759, zp 669127455, z, zn 34031999, z, zp 1689001600, z, zp 34566400, z, zn 69113199, z, zn 201326399, zp 69132800, z, zn 138212799, z, zp 2152078400, z, z, zp 4304156800, z, zp 1254220800] [zp 284247, zn 296652, zp 3443, zn 446, zp 48172, zp 293999, z, z, z, zp 576730, zp 42, zp 3624, zp 35041, z, zp 5137, z, z, z, zp 413846, z, zp 5106, zn 56250, zp 16689, zp 72789, z, zn 9080, z, zp 4826, z, z, z, zn 19655, z, zn 113083, z, zp 67241, zp 669670, zn 11931, zp 294429, z, zp 113670, z, zn 46269, z, zp 24077, z, z, z, zp 1043583, z, zp 98304, z, zn 55808, z, zp 4141, zp 217475, zn 100003, zn 512538, z, zp 29481, z, zn 12963, z, zp 5240, z, zp 4608],
      z2 := compactPDWitness 3 (zp 1) [zp 364800, zn 1275199, z, zp 4830400, z, zp 84280000] [zp 596, zn 2137, zp 498, z, z, zp 9180],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 993600],
      nu := [zp 877904000, zp 234265600, zp 1045028800, zp 28195200, z, z, z, zp 83472000, z] } }
]
private theorem lowerMid3D_batch7_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch7 = true := rfl

private def lowerMid3D_batch8 : List CellPairCert := [
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 1) [zp 217600, zn 2639, zp 25600, z, zp 3200, z, zp 25600, z, zp 25600, z, z, zp 217600, zn 89599, z, z, z, zn 76799, z, zn 76799, z, zn 4687, zp 17801088, z, zp 413936, z, zp 15500800, z, zp 13158400, z, zn 6643735, zp 20139200, z, zp 14214800, z, zp 22732800, z, zp 21324800, z, zp 255492, z, zp 409600, z, zp 38400, z, zn 717714, zp 10405800, z, zp 15936000, z, zp 15513600, z, zp 13958400, z, zp 11196800, z, zn 6681599, zp 27916800, z, zp 22502400, z, zp 12492800, z, z, zp 24985600, z, zp 12876800] [zp 381, zn 6, zp 381, zp 67, zn 233, zp 4203, z, z, z, zp 4480, zp 8, z, zp 98, z, zp 416, z, z, z, zp 3173, z, zp 514, zp 67, zn 200, zp 3675, z, zp 114, z, zp 565, z, z, z, zp 5075, z, zn 325, z, zp 1409, zp 67, zn 200, zp 3118, z, zn 645, z, zn 413, z, zp 1437, z, z, z, zp 4760, z, zp 794, z, zn 991, z, zp 799, z, zn 11, zn 1580, z, zn 1350, z, zn 1269, z, zp 2456, z, zp 912],
      z2 := compactPDWitness 3 (zp 1) [zp 217600, zp 89600, z, zp 3622400, z, zp 1779200] [zp 377, zp 238, zp 1868, z, z, zp 1305],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zn 51199],
      nu := [zp 13120000, zp 11596800, zp 28821171200, z, zp 52697600, z, zp 55287052800, z, zp 27344076800] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 1) [zp 1028550400, zn 1285557119, zp 9600, z, zp 1200, z, zn 2636799, z, zp 3046400, z, zp 771347200, zp 1607059200, zn 38399, z, z, z, zp 3283200, z, zn 3827199, z, zn 964184767, zp 8581632, z, zp 183104, z, zp 4147200, z, zp 7014400, z, zn 2616479, zp 9708800, z, zp 6852800, z, zp 6304000, z, zp 10604800, z, zp 122763, z, zp 96000, z, zp 160000, z, zn 243539, zp 4999950, z, zp 4499200, z, zp 7571200, z, zp 2147200, z, zp 3432000, z, zn 3340799, zp 4294400, z, zp 6918400, z, zp 5932800, z, z, zp 11865600, z, zp 582489600] [zp 32070, zn 40084, zp 426, z, zn 61, zp 2922, z, z, z, zp 3110, z, zp 4, zp 63, z, zp 286, z, z, z, zp 2203, z, zp 328, zn 81, zn 29, zp 1418, z, zp 25, z, zp 300, z, z, z, zp 2027, z, zp 99, z, zp 372, zp 95, zn 45, zp 2399, z, zp 34, z, zp 115, z, zp 338, z, z, z, zp 3410, z, zp 175, z, zn 29, z, zp 412, zp 24052, zn 150, zn 900, z, zn 654, z, zn 244, z, zn 235, z, zp 1610],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, zp 38400, z, zp 1779200, z, zp 857600] [zp 267, zp 144, zp 1312, z, z, zp 905],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 19199],
      nu := [zp 6560000, zp 5798400, zp 14410585600, z, zp 23500800, z, zp 24079763200, z, zp 9744204800] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 12800,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 796420800, zn 869949705, zn 334399, z, zp 51000, z, zp 92665600, z, zp 1047553600, z, zp 525336000, zp 950326400, zp 833600, z, z, z, zn 101043199, z, zn 1143975999, z, zn 574740605, zp 516781696, z, zp 61797712, z, zp 200035200, z, zp 366155200, z, zn 974277271, zp 1304560888, z, zp 937467866, z, zp 375507200, z, zp 2049350400, z, zp 7417164, z, zp 23932800, z, zp 43908800, z, zn 116452104, zp 674058537, z, zp 264980800, z, zp 1477136000, z, zp 88272800, z, zp 263826000, z, zn 316003199, zp 176545600, z, zp 527665600, z, zp 1638020800, z, z, zp 3276041600, z, zp 2182612800] [zp 451532, zn 493224, zp 3171, zn 189, zp 37804, zp 361752, z, z, z, zp 577897, zp 29, zp 4497, zp 43262, z, zp 2148, z, z, z, zp 415284, z, zp 9769, zp 52538, zp 14436, zp 140077, z, zp 140, z, zp 2294, z, z, z, zp 166344, z, zn 127445, z, zp 35783, zp 593919, zp 24640, zp 256852, z, zp 310, z, zp 656, z, zp 3186, z, z, z, zp 907832, z, zp 116508, z, zn 30227, z, zp 4152, zp 297844, zn 72392, zn 681741, z, zn 502, z, zn 1337, z, zn 1010, z, zp 4379],
      z2 := compactPDWitness 3 (zp 1) [zp 180800, zn 926399, z, zp 5600000, z, zp 81905600] [zp 414, zn 2237, zp 764, z, z, zp 9050],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 668800],
      nu := [zp 849876800, zp 336665600, zp 1211574400, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1852214400, zn 1935646655, zn 1881599, z, zp 110400, z, zp 162854400, z, zp 1995004800, z, zp 963859200, zp 2023014400, zp 4572800, z, z, z, zn 169299199, z, zn 2085091199, z, zn 1012362463, zp 996530176, z, zp 116499072, z, zp 417062400, z, zp 610211200, z, zn 1717147839, zp 2515635328, z, zp 1805236896, z, zp 718659200, z, zp 3559145600, z, zp 14255684, z, zp 49392000, z, zp 77126400, z, zn 198843319, zp 1295530947, z, zp 515881600, z, zp 2553993600, z, zp 189696000, z, zp 437402400, z, zn 632006399, zp 379392000, z, zp 874832000, z, zp 2575732800, z, z, zp 5151465600, z, zp 3462499200] [zp 688594, zn 719618, zp 5987, zn 699, zp 111457, zp 492630, z, z, z, zp 802495, zp 41, zp 4934, zp 59424, z, zp 9453, z, z, z, zp 575880, z, zp 3709, zp 60545, zp 38168, zp 208181, z, zp 8743, z, zp 4393, z, z, z, zp 229256, z, zp 11268, z, zp 210795, zp 741687, zn 8643, zp 320111, z, zp 77682, z, zp 18076, z, zp 19414, z, z, z, zp 1135386, z, zn 6309, z, zn 172042, z, zp 5578, zp 358336, zn 217100, zn 842704, z, zp 24248, z, zp 4732, z, zp 7265, z, zp 6497],
      z2 := compactPDWitness 3 (zp 1) [zp 1558400, zn 4918399, z, zp 16134400, z, zp 162979200] [zp 1241, zn 3963, zp 634, z, z, zp 12766],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 3763200],
      nu := [zp 1699753600, zp 673331200, zp 2423148800, zp 3200, z, z, zp 3200, zp 61974400, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 214748364800,
      z1 := compactPDWitness 11 (zp 4) [zp 6136729600, zn 8030814735, zn 13510399, z, zp 1972000, z, zp 3310336000, z, zp 5197721600, z, zp 6117760000, zp 10510169600, zp 39283200, z, z, z, zn 4319436799, z, zn 6793446399, z, zn 8047112303, zp 6742211200, z, zp 806814800, z, zp 3981849600, z, zp 2729459200, z, zn 12759562247, zp 9369600704, z, zp 6724870928, z, zp 8638323200, z, zp 9987392000, z, zp 96768300, z, zp 478451200, z, zp 329676800, z, zn 1523370224, zp 4841214696, z, zp 6131827200, z, zp 7242726400, z, zp 4146304000, z, zp 4425667200, z, zn 4241484799, zp 8292608000, z, zp 8851443200, z, zp 5517062400, z, z, zp 11034124800, z, zp 30196518400] [zp 313347, zn 410065, zp 2731, zn 689, zp 126584, zp 303068, z, z, z, zp 387185, zp 101, zp 15122, zp 36279, z, zp 1513, z, z, z, zp 277898, z, zp 15201, zp 169031, zp 74286, zp 179573, z, zp 121, z, zp 1845, z, z, z, zp 356969, z, zn 71816, z, zp 9799, zp 265404, zp 50508, zp 123606, z, zp 48, z, zp 518, z, zp 1718, z, z, z, zp 412718, z, zp 78300, z, zn 8285, z, zp 3044, zp 312382, zn 240399, zn 572500, z, zn 317, z, zn 1105, z, zn 221, z, zp 3094],
      z2 := compactPDWitness 3 (zp 1) [zp 25932800, zn 42943999, z, zp 71923200, z, zp 604659200] [zp 5085, zn 8444, zp 726, z, z, zp 24588],
      z3 := compactPDWitness 2 (zp 1) [zp 217600, z, zp 217600] [zp 376, z, zp 376],
      mu := [z, z, zp 27020800],
      nu := [zp 6103974400, zp 4392320000, zp 8481804800, zp 65177600, z, z, z, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 3157708800, zn 3928521983, zn 12857599, z, zp 709600, z, zp 822899200, z, zp 2219200000, z, zp 2719251200, zp 4890534400, zp 44755200, z, z, z, zn 1011871999, z, zn 2756505599, z, zn 3435130943, zp 3250316800, z, zp 378043200, z, zp 1639814400, z, zp 1102841600, z, zn 5612576479, zp 4516941056, z, zp 3241238592, z, zp 2835628800, z, zp 4075705600, z, zp 46496825, z, zp 193868800, z, zp 135059200, z, zn 648553499, zp 2326186494, z, zp 2026918400, z, zp 2931366400, z, zp 1047990400, z, zp 1146001600, z, zn 2120742399, zp 2095980800, z, zp 2292057600, z, zp 1951484800, z, z, zp 3902969600, z, zp 11998144000] [zp 899091, zn 1118575, zp 27465, zn 3660, zp 268058, zp 871896, z, z, z, zp 1075327, zp 202, zp 8229, zp 108469, z, zp 7777, z, z, z, zp 771633, z, zp 8810, zp 234306, zp 111040, zp 448316, z, zp 5248, z, zp 5682, z, z, z, zp 675070, z, zn 228703, z, zp 168928, zp 631878, zp 41428, zp 313725, z, zp 9907, z, zp 4181, z, zp 6805, z, z, z, zp 970292, z, zp 195351, z, zn 139531, z, zp 7333, zp 774258, zn 485220, zn 1495495, z, zp 2845, z, zn 756, z, zp 2189, z, zp 8841],
      z2 := compactPDWitness 3 (zp 1) [zp 39398400, zn 47071999, z, zp 56492800, z, zp 292934400] [zp 6274, zn 7502, zp 405, z, z, zp 17114],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zp 25715200],
      nu := [zp 3051987200, zp 2196160000, zp 4240902400, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 5) 2), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 27200, zn 239, zp 800, z, zp 100, z, zn 1599, z, zp 11200, z, zp 3200, zp 27200, zn 1599, z, z, z, z, z, zn 12799, z, zn 799, zp 2099997888, z, zp 251335736, z, zp 637342400, z, zp 26904000, z, zn 4518839407, zp 184521736, z, zp 132220902, z, zp 179444800, z, zp 182099200, z, zp 30140442, z, zp 76473600, z, zp 856000, z, zn 541631766, zp 95341239, z, zp 117673600, z, zp 140120000, z, zp 194606400, z, zn 5899599, z, zn 1376187199, zp 389212800, z, zn 11785599, z, zp 172999200, z, z, zp 345998400, z, zp 9743347200] [zp 2160, zn 27, zp 2160, zp 95, zn 187, zp 733210, z, z, z, zp 217337, zp 12, z, zp 87754, z, zp 3597, z, z, z, zp 155742, z, zp 12221, zn 189, zn 1, zp 222528, z, zp 13788, z, zp 10400, z, z, z, zp 211367, z, zn 228646, z, zp 51775, zp 1327, zn 1498, zp 9393, z, zn 168257, z, zn 123107, z, zp 26963, z, z, z, zp 214494, z, zp 201689, z, zn 43234, z, zp 4237, zp 379, zn 89, zn 1577750, z, zn 56766, z, zn 41120, z, zp 7614, z, zp 5025],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zp 1600, z, zp 22328000, z, zp 12340800] [zp 133, zp 12, zp 4724, z, z, zp 3512],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 1599],
      nu := [zp 120209600, zp 1368076800, z, zp 445676800, z, z, z, zp 1600, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 76617600, zn 76562079, zn 129599, z, zn 19399, z, zn 60799, z, zp 6400, z, zp 243200, zp 76617600, zn 9599, z, z, z, zp 6400, z, zn 9599, z, z, zp 4049507328, z, zp 467978816, z, zp 1572188800, z, zp 534400, z, zn 7089926463, zp 355820416, z, zp 255174112, z, zp 657241600, z, zp 2432000, z, zp 57929502, z, zp 182224000, z, zp 1904000, z, zn 817431447, zp 183244509, z, zp 472470400, z, zp 1193600, z, zp 610526400, z, zp 466400, z, zn 2752374399, zp 1221052800, z, zp 960000, z, zp 950400, z, z, zp 1900800, z, zp 12414329600] [zp 140033, zn 139965, zp 4348, zn 236, zn 8191, zp 1018137, z, z, z, zp 301803, zn 34, zn 1141, zp 117659, z, zp 31308, z, z, z, zp 216447, z, zp 7505, zn 110, zn 3200, zp 395285, z, zp 4367, z, zp 3231, z, z, z, zp 557495, z, zp 37847, z, zp 18756, zp 12, zn 188, zp 133, z, zp 15063, z, zp 153, z, zp 3404, z, z, z, zp 2063, z, zn 18779, z, zn 10319, z, zp 4292, zp 445, zp 14312, zn 1782573, z, zp 15661, z, zn 1723, z, zp 1142, z, zp 6200],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 12800, z, zp 76419200, z, zp 23382400] [zp 188, zp 68, zp 8740, z, z, zp 4834],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 259200],
      nu := [zp 240419200, zp 2736153600, z, z, zp 957564800, z, zp 156336000, z, z] } }
]
private theorem lowerMid3D_batch8_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch8 = true := rfl

private def lowerMid3D_batch9 : List CellPairCert := [
  { cell := { pLo := qmk (zp 5) 2, pHi := some (qint (zp 3)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 54400, zn 1439, zp 4800, z, zp 600, z, z, z, zp 3200, z, zn 12799, zp 54400, z, z, z, z, z, z, zn 3199, z, z, zp 3727333664, z, zp 446031908, z, zp 1131056000, z, zp 40915200, z, zn 8810735239, zp 264020000, z, zp 189546200, z, zp 280723200, z, zp 250595200, z, zp 53496951, z, zp 136192000, z, zp 643200, z, zn 1055901012, zp 136417500, z, zp 191318400, z, zp 188649600, z, zp 353686400, z, zn 40165599, z, zn 2692793599, zp 707372800, z, zn 80303999, z, zp 266096000, z, z, zp 532192000, z, zp 20862544000] [zp 3041, zn 120, zp 3038, zp 404, zp 16, zp 976828, z, z, z, zp 259970, zp 51, zp 2, zp 116893, z, zp 5158, z, z, z, zp 186652, z, zp 8910, z, z, zp 296419, z, zp 41856, z, zp 30379, z, z, z, zp 276436, z, zn 294031, z, zp 134948, zp 269, zn 258, zp 10723, z, zn 211073, z, zn 152278, z, zp 16113, z, z, z, zp 246768, z, zp 250805, z, zn 111367, z, zp 6002, zn 1077, zn 42, zn 2309053, z, zn 77321, z, zn 55017, z, zp 3771, z, zp 7549],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 39769600, z, zp 16937600] [zp 188, z, zp 6305, z, z, zp 4113],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 9599],
      nu := [zp 172000000, zp 2428230400, z, zp 3200, z, z, z, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 4) [zp 139692800, zn 139590719, zp 9600, z, zp 1200, z, zp 6400, z, z, z, zn 19199, zp 139699200, z, z, z, z, z, z, z, z, z, zp 7187561984, z, zp 833024448, z, zp 2665561600, z, zp 512000, z, zn 14522927615, zp 509120000, z, zp 365123200, z, zp 1001305600, z, zp 2790400, z, zp 102820381, z, zp 309996800, z, zp 2617600, z, zn 1680726271, zp 262192500, z, zp 719424000, z, zp 1376000, z, zp 988844800, z, zp 628800, z, zn 5385587199, zp 1977689600, z, zp 1312000, z, zp 1171200, z, z, zp 2342400, z, zp 29346054400] [zp 47271, zn 47247, zp 1488, zp 3, zp 103, zp 339117, z, z, z, zp 90252, z, zp 13, zp 39303, z, zp 9990, z, z, z, zp 64730, z, zp 2132, zp 2, zp 69, zp 125765, z, zp 1701, z, zp 1126, z, z, z, zp 177514, z, zp 9541, z, zp 6348, z, z, zp 24, z, zp 4097, z, zp 49, z, zp 1171, z, z, z, zp 495, z, zn 4691, z, zn 3473, z, zp 1603, zn 5, zn 205, zn 685210, z, zp 3942, z, zn 593, z, zp 368, z, zp 2424],
      z2 := compactPDWitness 3 (zp 1) [zp 108800, z, z, zp 130841600, z, zp 33433600] [zp 266, z, zp 11437, z, z, zp 5779],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 19199],
      nu := [zp 344000000, zp 4856460800, z, z, zp 1955756800, z, zp 278886400, z, z] } },
  { cell := { pLo := qint (zp 3), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 12800,
    lo := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 64) [zp 13600, zn 519, z, z, z, z, zn 799, z, zp 1600, z, zp 800, zp 13600, z, z, z, z, zp 800, z, zn 2399, z, z, zp 658178528, z, zp 78725516, z, zp 199577600, z, zp 7290400, z, zn 1980288723, zp 40263664, z, zp 28926948, z, zp 46182400, z, zp 37234400, z, zp 9446577, z, zp 24096000, z, zp 37600, z, zn 237303373, zp 20803986, z, zp 32860800, z, zp 27030400, z, zp 63580000, z, zn 9131799, z, zn 606383199, zp 127160000, z, zn 18256799, z, zp 42300400, z, z, zp 84600800, z, zp 5969710400] [zp 6113, zn 347, zp 6104, z, z, zp 1641914, z, z, z, zp 406081, z, z, zp 196393, z, zp 10237, z, z, z, zp 291776, z, zp 7833, zn 535, zp 506, zp 497876, z, zp 89676, z, zp 66950, z, z, z, zp 465826, z, zn 168415, z, zp 524853, zp 1072, zn 1548, zp 18187, z, zn 333864, z, zn 246716, z, zp 23968, z, z, z, zp 375571, z, zp 144747, z, zn 429362, z, zp 12180, zp 536, zp 31, zn 4940126, z, zn 174880, z, zn 126823, z, zp 7050, z, zp 18526],
      z2 := compactPDWitness 3 (zp 1) [zp 13600, z, z, zp 7093600, z, zp 2541600] [zp 94, z, zp 2662, z, z, zp 1593],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, z],
      nu := [zp 26230400, zp 428780800, z, z, z, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 24584000, zn 24557359, zn 799, z, zn 99, z, z, z, z, z, zp 1600, zp 24584000, z, z, z, z, z, z, z, z, z, zp 1269191168, z, zp 147077696, z, zp 467489600, z, zp 40000, z, zn 3292644127, zp 77641984, z, zp 55677088, z, zp 163302400, z, zp 328000, z, zp 18156187, z, zp 54393600, z, zp 371200, z, zn 381261355, zp 39984966, z, zp 117273600, z, zp 164800, z, zp 172268000, z, zp 88400, z, zn 1212766399, zp 344536000, z, zp 190400, z, zp 150400, z, z, zp 300800, z, zp 8542353600] [zp 79317, zn 79259, zp 2990, zn 2, zn 67, zp 570009, z, z, z, zp 140975, z, zn 8, zp 66055, z, zp 16804, z, z, z, zp 101105, z, zp 3395, z, z, zp 209957, z, zp 3338, z, zp 2291, z, z, z, zp 296545, z, zp 11731, z, zp 11072, z, z, zp 18, z, zp 5584, z, zp 96, z, zp 2227, z, z, z, zp 596, z, zn 5311, z, zn 5921, z, zp 3318, zp 5, zp 137, zn 1478776, z, zp 4615, z, zn 1826, z, zp 436, z, zp 5704],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, z, z, zp 23142400, z, zp 5108800] [zp 133, z, zp 4810, z, z, zp 2258],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 1600],
      nu := [zp 52460800, zp 857561600, z, z, zp 382984000, z, zp 47806400, z, z] } }
]
private theorem lowerMid3D_batch9_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3D_batch9 = true := rfl

def lowerMid3DCerts : List CellPairCert := lowerMid3D_batch0 ++ lowerMid3D_batch1 ++ lowerMid3D_batch2 ++ lowerMid3D_batch3 ++ lowerMid3D_batch4 ++ lowerMid3D_batch5 ++ lowerMid3D_batch6 ++ lowerMid3D_batch7 ++ lowerMid3D_batch8 ++ lowerMid3D_batch9

theorem lowerMid3DCerts_valid : checkTransverseCellBatch lowerMid3DSpec lowerMid3DCerts = true :=
  (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append lowerMid3D_batch0_valid lowerMid3D_batch1_valid) lowerMid3D_batch2_valid) lowerMid3D_batch3_valid) lowerMid3D_batch4_valid) lowerMid3D_batch5_valid) lowerMid3D_batch6_valid) lowerMid3D_batch7_valid) lowerMid3D_batch8_valid) lowerMid3D_batch9_valid)

def lowerMid3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.splitP (qint (zp 2)) (.splitM (qmk (zp 1) 2) (.splitC (qmk (zp 1) 2) (.leaf 1) (.splitM (qmk (zp 1) 4) (.leaf 2) (.leaf 3))) (.splitC (qmk (zp 1) 2) (.splitM (qmk (zp 3) 4) (.leaf 4) (.splitP (qint (zp 1)) (.leaf 5) (.splitC (qmk (zp 1) 4) (.splitP (qmk (zp 3) 2) (.leaf 6) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 7) (.splitP (qmk (zp 7) 4) (.leaf 8) (.leaf 9))) (.splitM (qmk (zp 7) 8) (.leaf 10) (.leaf 11)))) (.leaf 12)))) (.splitP (qint (zp 1)) (.leaf 13) (.splitM (qmk (zp 3) 4) (.leaf 14) (.leaf 15))))) (.splitP (qint (zp 3)) (.splitP (qmk (zp 5) 2) (.splitP (qmk (zp 9) 4) (.splitP (qmk (zp 17) 8) (.splitM (qmk (zp 1) 2) (.leaf 16) (.splitC (qmk (zp 1) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 17) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 18) (.leaf 19)) (.splitM (qmk (zp 7) 8) (.leaf 20) (.leaf 21)))) (.splitM (qmk (zp 3) 4) (.leaf 22) (.leaf 23))) (.leaf 24))) (.splitM (qmk (zp 1) 2) (.leaf 25) (.splitC (qmk (zp 1) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 26) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 27) (.splitM (qmk (zp 15) 16) (.leaf 28) (.leaf 29))) (.splitM (qmk (zp 7) 8) (.leaf 30) (.leaf 31)))) (.splitM (qmk (zp 3) 4) (.leaf 32) (.leaf 33))) (.leaf 34)))) (.leaf 35)) (.leaf 36)) (.leaf 37))) (.leaf 0))

theorem lowerMid3D_spec_ok : checkIntervalSpecB lowerMid3DSpec = true := rfl
theorem lowerMid3D_cover_ok : checkCoverTreeB (lowerMid3DCerts.map CellPairCert.cell) fullParameterDomainBox lowerMid3DTree = true := rfl

theorem lowerMid3D_excludes_all_cells {x : ℝ}
    (hxLo : ((lowerMid3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((lowerMid3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified lowerMid3DSpec lowerMid3DCerts x :=
  certified_transverse_interval_of_batch lowerMid3D_spec_ok lowerMid3D_cover_ok lowerMid3DCerts_valid hxLo hxHi

end TruthMines.ThreeDimDirichletEigenvalueRatios

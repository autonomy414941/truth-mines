import TruthMines.ThreeDimDirichletEigenvalueRatios.TransverseBatching3D

/-!
# Certified 3D Transverse Semidefinite Certificates (`TransverseMidUpperCerts3D`)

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

def mid3DSpec : IntervalSpec :=
  { xLo := qmk (zp 7) 5, xHi := qmk (zp 39) 25,
    tLo := qmk (zp 62) 25, tHi := qmk (zp 241) 100,
    beta := qmk (zp 3) 2,
    alpha := (qint (zp 1), qmk (zp 3) 4),
    gamma := (qint (zp 1), qmk (zp 1) 4) }

private def mid3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 548598400, zn 548557919, zn 4799, z, zp 2000, z, zp 12800, z, zn 3199, z, z, zp 548620800, zp 3200, z, z, z, zn 12799, z, zp 3200, z, z, zp 2285292800, z, zp 412737600, z, zp 398950400, z, zp 320636800, z, zn 4364694399, zp 61042304, z, zp 43189728, z, zp 49657600, z, zp 137328000, z, zp 98196175, z, zp 88630400, z, zp 1411200, z, zn 1044091199, zp 31436271, z, zp 45036800, z, zp 90851200, z, zp 81345600, z, zp 16288800, z, zn 941647999, zp 162691200, z, zp 32604800, z, zp 180312000, z, z, zp 360624000, z, zp 11108896000] [zp 374749, zn 374732, zp 4167, zn 2, zn 97, zp 764873, z, z, z, zp 124989, zp 1, zp 123, zp 138142, z, zp 77785, z, z, z, zp 88460, z, zp 14762, zp 9, z, zp 133527, z, zp 54557, z, zp 3738, z, z, z, zp 101708, z, zp 171544, z, zp 43274, zn 1, z, zp 107316, z, zn 185941, z, zn 4076, z, zp 6891, z, z, z, zp 281272, z, zn 109977, z, zn 32225, z, zp 8206, z, z, zn 1460846, z, zn 841850, z, zn 18842, z, zp 23150, z, zp 13980],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zn 6399, z, zp 317171200, z, zp 5184000] [zp 188, zn 33, zp 17809, z, z, zp 2273],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 9600],
      nu := [zp 41244800, zp 5713232000, z, zp 8352729600, z, zp 613865600, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 476668800, zn 476619999, zp 84800, z, zp 21200, z, zp 22400, z, zp 9600, z, zn 111999, zp 476675200, z, z, z, z, z, z, zn 12799, z, z, zp 3199409920, z, zp 676554880, z, zp 758729600, z, zp 132940800, z, zn 3580984639, zp 58155168, z, zp 39001976, z, zp 103404800, z, zp 59705600, z, zp 155328495, z, zp 176096000, z, zp 2912000, z, zn 829330799, zp 29812257, z, zp 97209600, z, zp 26208000, z, zp 200056000, z, zn 786399, z, zn 941647999, zp 400112000, z, zn 1545599, z, zp 57604800, z, z, zp 115209600, z, zp 4433760000] [zp 349317, zn 349294, zp 4173, zp 62, zp 5202, zp 904996, z, z, z, zp 121996, zp 16, zp 1300, zp 191372, z, zp 55985, z, z, z, zp 81843, z, zp 30481, zp 16, zp 1374, zp 214617, z, zp 71572, z, zp 4982, z, z, z, zp 216987, z, zp 233810, z, zp 25951, zp 7, zn 195, zp 37607, z, zn 115228, z, zn 5008, z, zp 5009, z, z, z, zp 125288, z, zn 116287, z, zn 15110, z, zp 6392, zn 81, zn 6869, zn 1012928, z, zn 329603, z, zn 14096, z, zp 8173, z, zp 7841],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 246595200, z, zp 9228800] [zp 188, z, zp 15703, z, z, zp 3035],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 169599],
      nu := [zp 41244800, zp 5713232000, z, zp 6634646400, z, zp 930262400, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1921577600, zn 3801213183, zp 1600, z, zp 400, z, zp 275200, z, zp 1340800, z, zp 3279782400, zp 7519721600, zn 6399, z, z, z, zn 547199, z, zn 2652799, z, zn 6488157887, zp 2420096, z, zp 448224, z, zp 3328000, z, zp 2323200, z, zn 2327295, zp 5782656, z, zp 4093792, z, zp 7344000, z, zp 5142400, z, zp 138481, z, zp 630400, z, zp 441600, z, zn 441503, zp 2978019, z, zp 5244800, z, zp 3673600, z, zp 4732800, z, zp 3266400, z, zn 2806399, zp 9465600, z, zp 6592000, z, zp 2334400, z, z, zp 4668800, z, zp 5600499200] [zp 701370, zn 1387442, zp 6690, zp 1, zn 123, zp 24797, z, z, z, zp 38415, z, zp 30, zp 4628, z, zp 3066, z, z, z, zp 27281, z, zp 3671, zp 100, zn 106, zp 34357, z, zp 782, z, zp 5091, z, z, z, zp 48941, z, zp 2046, z, zp 4380, zp 489, zn 16, zp 23984, z, zp 673, z, zp 2278, z, zp 3443, z, z, z, zp 34269, z, zp 1509, z, zp 1669, z, zp 3338, zp 1197121, zn 4565, zn 24077, z, zn 535, z, zn 2263, z, zn 854, z, zp 4177],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 6400, z, zp 313600, z, zp 486400] [zp 188, zp 34, zp 542, z, z, zp 684],
      z3 := compactPDWitness 2 (zp 1) [zp 86400, z, zp 54400] [zp 260, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 3907200, zp 1635200, zp 12015107200, z, z, z, zp 1287110400, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 2704950400, zn 4236314567, zp 35200, z, zp 12000, z, zn 2220799, z, zp 700800, z, zp 3260332800, zp 6634851200, zp 134400, z, z, z, zp 3488000, z, zn 1023999, z, zn 5106420559, zp 2305632, z, zp 384408, z, zp 134400, z, zp 857600, z, zn 2175711, zp 5509152, z, zp 3887064, z, zp 412800, z, zp 1948800, z, zp 131327, z, zp 25600, z, zp 147200, z, zn 347479, zp 2824173, z, zp 304000, z, zp 1385600, z, zp 64000, z, zp 50400, z, zn 2806399, zp 128000, z, zp 128000, z, zp 379200, z, z, zp 758400, z, zp 3932083200] [zp 832143, zn 1303256, zp 6256, zp 11, zp 7756, zp 22923, z, z, z, zp 37493, zp 4, zp 769, zp 4033, z, zp 3484, z, z, z, zp 26541, z, zp 3735, zn 682, zp 405, zp 1364, z, zp 213, z, zp 3037, z, z, z, zp 2819, z, zp 808, z, zp 4421, zp 216, zp 3010, zp 8559, z, zp 244, z, zp 34, z, zp 3166, z, z, z, zp 13306, z, zp 416, z, zn 1146, z, zp 3313, zp 1003006, zn 10993, zn 21051, z, zp 200, z, zn 15, z, zn 951, z, zp 4668],
      z2 := compactPDWitness 3 (zp 1) [zp 112000, zn 137599, z, zp 384000, z, zp 489600] [zp 305, zn 450, zp 401, z, z, zp 686],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 70399],
      nu := [zp 3907200, zp 1635200, zp 12015107200, z, z, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 237814400, zn 276869967, zp 227200, z, zn 114399, z, zp 86734400, z, zp 235102400, z, zp 217041600, zp 322403200, zn 825599, z, z, z, zn 101372799, z, zn 274479999, z, zn 252585215, zp 705588224, z, zp 168724256, z, zp 482240000, z, zp 928345600, z, zn 162925151, zp 1894158464, z, zp 1359271648, z, zp 1166124800, z, zp 2345105600, z, zp 40374664, z, zp 115259200, z, zp 221832000, z, zn 39115687, zp 975475611, z, zp 836686400, z, zp 1683030400, z, zp 361154400, z, zp 720002000, z, zn 32311999, zp 722308800, z, zp 1440017600, z, zp 1453356800, z, z, zp 2906713600, z, zp 235851200] [zp 246735, zn 287265, zp 3299, zp 236, zn 43533, zp 422768, z, z, z, zp 696349, zn 118, zn 10333, zp 101104, z, zp 2189, z, z, z, zp 499711, z, zp 2852, zp 89991, zn 30294, zp 288842, z, zp 393, z, zp 2642, z, z, z, zp 428704, z, zn 12853, z, zp 30921, zp 243931, zn 58740, zp 555959, z, zp 579, z, zp 1774, z, zp 3282, z, z, z, zp 862135, z, zp 13059, z, zn 25504, z, zp 4315, zp 225192, zp 8538, zn 97902, z, zn 129, z, zp 19, z, zp 133, z, zp 2543],
      z2 := compactPDWitness 3 (zp 1) [zp 91200, zp 996800, z, zp 15345600, z, zp 122694400] [zp 286, zp 3481, zp 1793, z, z, zp 11076],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 454399],
      nu := [zp 1279836800, zp 476748800, zp 935500800, z, zp 201963200, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 177646400, zn 210163695, zn 1176799, z, zp 408200, z, zp 67044800, z, zp 185340800, z, zp 167644800, zp 248710400, zp 3524800, z, z, z, zn 77572799, z, zn 216126399, z, zn 198793919, zp 672215808, z, zp 160166752, z, zp 564633600, z, zp 1035756800, z, zn 115279199, zp 1804569888, z, zp 1291972216, z, zp 1340641600, z, zp 2543648000, z, zp 38288888, z, zp 134942400, z, zp 247958400, z, zn 26557959, zp 925082037, z, zp 959280000, z, zp 1821683200, z, zp 500580800, z, zp 942357200, z, zn 32311999, zp 1001161600, z, zp 1884728000, z, zp 1795196000, z, z, zp 3590392000, z, zp 178366400] [zp 213249, zn 252295, zp 3777, zn 1412, zp 144529, zp 388837, z, z, z, zp 679682, zp 490, zp 32731, zp 93285, z, zp 5094, z, z, z, zp 486617, z, zp 4741, zp 80486, zp 118484, zp 327992, z, zp 6058, z, zp 3802, z, z, z, zp 504948, z, zn 29694, z, zp 20988, zp 222497, zp 213568, zp 603341, z, zp 18686, z, zp 7113, z, zp 5650, z, z, z, zp 958057, z, zp 30391, z, zn 17927, z, zp 4513, zp 201253, zn 30670, zn 63764, z, zp 10759, z, zp 3556, z, zp 3190, z, zp 3371],
      z2 := compactPDWitness 3 (zp 1) [zp 1161600, zn 4227199, z, zp 15774400, z, zp 122910400] [zp 1073, zn 3937, zp 506, z, z, zp 11086],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 2353600],
      nu := [zp 1279836800, zp 476748800, zp 935500800, z, zp 192772800, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 218928000, zn 259046159, zp 1600, z, zp 400, z, zn 1945599, z, zp 1494400, z, zp 138579200, zp 306636800, zn 9599, z, z, z, zp 2304000, z, zn 1772799, z, zn 164009487, zp 2107520, z, zp 325280, z, zp 384000, z, zp 934400, z, zn 2043839, zp 487808, z, zp 292256, z, zp 272000, z, zp 620800, z, zp 120595, z, zp 64000, z, zp 150400, z, zn 428719, zp 251217, z, zp 188800, z, zp 416000, z, zp 144000, z, zp 162400, z, zn 1644799, zp 288000, z, zp 352000, z, zp 489600, z, z, zp 979200, z, zp 90540800] [zp 59183, zn 70032, zp 1127, z, zn 108, zp 5782, z, z, z, zp 2744, z, zp 7, zp 900, z, zp 918, z, z, z, zp 1704, z, zp 916, zn 525, zp 24, zp 1063, z, zp 73, z, zp 784, z, z, z, zp 1586, z, zp 347, z, zp 1302, zp 404, zn 62, zp 2584, z, zp 87, z, zp 75, z, zp 835, z, z, z, zp 3620, z, zp 531, z, zn 225, z, zp 1397, zp 37465, zn 325, zn 5664, z, zn 1918, z, zn 561, z, zn 367, z, zp 2903],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 9600, z, zp 403200, z, zp 147200] [zp 188, zp 51, zp 618, z, z, zp 358],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 329600, zp 1424000, zp 8843068800, z, zp 1184000, z, zp 15840915200, z, zp 2059609600] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 54400, zn 1259, zp 1600, z, zp 400, z, z, z, zp 3200, z, zp 3200, zp 54400, zn 6399, z, z, z, zn 3199, z, zn 3199, z, zn 59, zp 2007840, z, zp 308360, z, zp 1324800, z, zp 256000, z, zn 2276143, zp 464736, z, zp 273352, z, zp 825600, z, zp 249600, z, zp 114365, z, zp 220800, z, zp 3200, z, zn 453899, zp 238239, z, zp 528000, z, zp 185600, z, zp 966400, z, zp 132000, z, zn 1644799, zp 1932800, z, zp 291200, z, zp 206400, z, z, zp 412800, z, zp 3452800] [zp 190, zn 6, zp 190, zp 8, zn 32, zp 1410, z, z, z, zp 668, zp 2, z, zp 219, z, zp 220, z, z, z, zp 409, z, zp 229, z, zn 16, zp 939, z, zp 70, z, zp 247, z, z, z, zp 1236, z, zp 98, z, zp 615, zp 17, zn 15, zp 181, z, zn 165, z, zn 107, z, zp 340, z, z, z, zp 374, z, zp 143, z, zn 299, z, zp 380, zp 17, z, zn 1613, z, zn 459, z, zn 390, z, zp 511, z, zp 451],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 6400, z, zp 387200, z, zp 150400] [zp 188, zp 34, zp 606, z, z, zp 362],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 329600, zp 1424000, zp 8843068800, z, z, z, zp 15586038400, z, zp 1879152000] } }
]
private theorem mid3D_batch0_valid : checkTransverseCellBatch mid3DSpec mid3D_batch0 = true := rfl

private def mid3D_batch1 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 691945600, zn 691900479, zn 6399, z, zp 4800, z, zn 12799, z, zp 663491200, z, zp 325542400, zp 691964800, zp 22400, z, z, z, zp 19200, z, zn 663459199, z, zn 325550879, zp 661870208, z, zp 158205152, z, zp 156371200, z, zp 1520000000, z, zn 160881119, zp 3157633280, z, zp 2265938560, z, zp 443731200, z, zp 5175318400, z, zp 37873063, z, zp 37379200, z, zp 363632000, z, zn 38321239, zp 1626154470, z, zp 318931200, z, zp 3713523200, z, zp 37001600, z, zp 359205600, z, zn 37980799, zp 74003200, z, zp 718438400, z, zp 4244611200, z, z, zp 8489222400, z, zp 220336000] [zp 420872, zn 420855, zp 4329, zn 3, zp 946, zp 411623, z, z, z, zp 899083, zp 3, zp 284, zp 98392, z, zp 3141, z, z, z, zp 645191, z, zp 4367, zn 7, zp 378, zp 97251, z, zp 92, z, zp 3144, z, z, z, zp 126346, z, zp 29597, z, zp 45837, zp 403576, zp 361, zp 945335, z, zp 24019, z, zp 7247, z, zp 171625, z, z, z, zp 1473593, z, zn 19979, z, zn 36443, z, zp 5790, zp 198015, zn 1252, zn 100051, z, zp 10765, z, zp 2566, z, zp 83857, z, zp 5025],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zn 28799, z, zp 14524800, z, zp 204572800] [zp 188, zn 152, zp 3806, z, z, zp 14302],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 12800],
      nu := [zp 2133536000, zp 447209600, zp 2411488000, z, zp 900896000, z, zp 169600, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 210022400, zn 224749479, zn 78399, z, zp 31600, z, zp 6153600, z, zp 503689600, z, zp 239324800, zp 240630400, zp 217600, z, z, z, zn 6559999, z, zn 538812799, z, zn 256220599, zp 630565536, z, zp 150372584, z, zp 125446400, z, zp 1600470400, z, zn 226234823, zp 3008285760, z, zp 2153814320, z, zp 359596800, z, zp 5630316800, z, zp 35916521, z, zp 29920000, z, zp 381817600, z, zn 53900049, zp 1542146490, z, zp 257081600, z, zp 4031497600, z, zp 25193600, z, zp 333229600, z, zn 37980799, zp 50387200, z, zp 666486400, z, zp 5271892800, z, z, zp 10543785600, z, zp 353945600] [zp 231865, zn 248143, zp 4618, zn 86, zp 7412, zp 401703, z, z, z, zp 877563, zp 35, zp 1875, zp 95796, z, zp 3122, z, z, z, zp 628304, z, zp 4336, zp 6794, zp 1422, zp 79921, z, zp 179, z, zp 3088, z, z, z, zp 104900, z, zn 22264, z, zp 37346, zp 556120, zp 13392, zp 1019831, z, zp 1658, z, zp 1167, z, zp 9563, z, z, z, zp 1642459, z, zp 22940, z, zn 31153, z, zp 6012, zp 264237, zn 5125, zn 144024, z, zn 328, z, zn 144, z, zp 336, z, zp 3850],
      z2 := compactPDWitness 3 (zp 1) [zp 57600, zn 268799, z, zp 14537600, z, zp 204800000] [zp 198, zn 1357, zp 3560, z, z, zp 14310],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 156800],
      nu := [zp 2133536000, zp 447209600, zp 2411488000, z, zp 519120000, z, z, z, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 57580800, zn 63635327, zp 1600, z, zp 400, z, zn 2729599, z, zp 3664000, z, zp 27430400, zp 70448000, zn 6399, z, z, z, zp 3020800, z, zn 4054399, z, zn 30340671, zp 3187328, z, zp 600032, z, zp 1100800, z, zp 1360000, z, zn 4169503, zp 658304, z, zp 415328, z, zp 620800, z, zp 940800, z, zp 182383, z, zp 224000, z, zp 252800, z, zn 899175, zp 339021, z, zp 448000, z, zp 627200, z, zp 582400, z, zp 295200, z, zn 2863999, zp 1164800, z, zp 617600, z, zp 883200, z, z, zp 1766400, z, zp 19420800] [zp 7587, zn 8386, zp 285, z, zn 15, zp 1780, z, z, z, zp 800, z, zp 2, zp 337, z, zp 225, z, z, z, zp 519, z, zp 226, zn 359, zp 11, zp 619, z, zp 69, z, zp 217, z, z, z, zp 776, z, zp 199, z, zp 710, zp 483, zn 13, zp 764, z, zn 20, z, zn 8, z, zp 218, z, z, z, zp 1176, z, zp 74, z, zn 435, z, zp 412, zp 3615, zn 57, zn 2342, z, zn 486, z, zn 366, z, zp 136, z, zp 669],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 6400, z, zp 393600, z, zp 156800] [zp 188, zp 34, zp 611, z, z, zp 371],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 444800, zp 2153600, zp 7480307200, z, zp 947200, z, zp 17861664000, z, zp 1959001600] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 54400, zn 1175, z, z, z, z, z, z, z, z, z, zp 54400, z, z, z, z, z, z, z, z, zn 239, zp 3036576, z, zp 595944, z, zp 2131200, z, z, z, zn 4005399, zp 627168, z, zp 391976, z, zp 1321600, z, zp 35200, z, zp 172961, z, zp 425600, z, z, z, zn 800869, zp 321507, z, zp 896000, z, zp 28800, z, zp 1577600, z, zn 799, z, zn 2863999, zp 3155200, z, zp 25600, z, zp 54400, z, z, zp 108800, z, zp 5433600] [zp 190, zn 5, zp 190, z, z, zp 1737, z, z, z, zp 780, z, z, zp 343, z, zp 192, z, z, z, zp 502, z, zp 225, z, z, zp 1227, z, zp 25, z, zp 232, z, z, z, zp 1694, z, zp 200, z, zp 477, z, z, z, z, z, z, zn 2, z, zp 190, z, z, z, zp 45, z, zp 27, z, zn 117, z, zp 272, z, zn 0, zn 2305, z, zn 51, z, zn 148, z, zn 2, z, zp 274],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 326400, z, zp 156800] [zp 188, z, zp 554, z, z, zp 371],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, z],
      nu := [zp 444800, zp 2153600, zp 7480307200, z, z, z, zp 17139654400, z, zp 1589564800] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qmk (zp 7) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 27214400, zn 28588499, zp 430400, z, zn 130799, z, zn 10215999, z, zp 181206400, z, zp 69248000, zp 30091200, zn 1142399, z, z, z, zp 10856000, z, zn 193043199, z, zn 72620387, zp 392164480, z, zp 93382720, z, zn 21081599, z, zp 604611200, z, zn 445222479, zp 1339094528, z, zp 960944096, z, zn 129084799, z, zp 2678123200, z, zp 22440155, z, zn 4412799, z, zp 132688000, z, zn 110600019, zp 689622372, z, zn 92657599, z, zp 1921900800, z, zp 6536000, z, zn 129352399, z, zn 14111999, zp 13072000, z, zn 258691199, z, zp 2678353600, z, z, zp 5356707200, z, zp 775574400] [zp 83454, zn 87696, zp 3221, zp 1320, zn 54844, zp 312061, z, z, z, zp 585496, zn 400, zn 10922, zp 74689, z, zp 6673, z, z, z, zp 420159, z, zp 2694, zn 31337, zp 9590, zn 15475, z, zp 17743, z, zp 6523, z, z, z, zn 56440, z, zn 2354, z, zp 12373, zp 555859, zn 208633, zp 456975, z, zn 332463, z, zn 110760, z, zp 39020, z, z, z, zp 1170972, z, zp 4477, z, zn 10035, z, zp 4421, zp 212422, zp 11747, zn 364073, z, zn 136049, z, zn 44294, z, zp 15601, z, zp 4388],
      z2 := compactPDWitness 3 (zp 1) [zp 232000, zp 1380800, z, zp 9316800, z, zp 86753600] [zp 472, zp 2926, zp 862, z, z, zp 9314],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 860799],
      nu := [zp 904793600, zp 264976000, zp 1075857600, z, zp 45265600, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 16569600, zn 17450624, zp 415200, z, zn 139399, z, zn 7339199, z, zp 137870400, z, zp 54443200, zp 18436800, zn 1121599, z, z, z, zp 7824000, z, zn 147543999, z, zn 57154934, zp 373616160, z, zp 88884840, z, zn 18801599, z, zp 628792000, z, zn 369949459, zp 1275758976, z, zp 913393632, z, zn 111249599, z, zp 2573929600, z, zp 21280885, z, zn 4043199, z, zp 141195200, z, zn 91499524, zp 653996124, z, zn 79683199, z, zp 1842899200, z, zp 5231200, z, zn 112557999, z, zn 14111999, zp 10462400, z, zn 225102399, z, zp 2596887200, z, z, zp 5193774400, z, zp 618475200] [zp 65112, zn 68610, zp 3171, zp 1632, zn 55231, zp 304286, z, z, z, zp 571482, zn 547, zn 11859, zp 72630, z, zp 5431, z, z, z, zp 409162, z, zp 2691, zn 28855, zp 7295, zn 14338, z, zp 14194, z, zp 6628, z, z, z, zn 49834, z, zn 3068, z, zp 13532, zp 542067, zn 182773, zp 492927, z, zn 280956, z, zn 118247, z, zp 40757, z, z, z, zp 1153012, z, zp 5046, z, zn 11100, z, zp 4283, zp 214055, zp 17303, zn 309250, z, zn 117910, z, zn 48721, z, zp 16661, z, zp 4226],
      z2 := compactPDWitness 3 (zp 1) [zp 233600, zp 1364800, z, zp 9038400, z, zp 86851200] [zp 473, zp 2882, zp 849, z, z, zp 9319],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 830399],
      nu := [zp 904793600, zp 264976000, zp 1075857600, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 7) 4, pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 63164800, zn 66371039, zp 816000, z, zn 234399, z, zn 27030399, z, zp 393689600, z, zp 136512000, zp 69862400, zn 2156799, z, z, z, zp 28761600, z, zn 419695999, z, zn 143173439, zp 675320448, z, zp 160580512, z, zn 45561599, z, zp 1004652800, z, zn 930133839, zp 2732690944, z, zp 1960999808, z, zn 331126399, z, zp 5406329600, z, zp 38642703, z, zn 9094399, z, zp 212480000, z, zn 231000659, zp 1407312756, z, zn 237676799, z, zp 3879750400, z, zp 20723200, z, zn 328123999, z, zn 30655999, zp 41446400, z, zn 656220799, z, zp 5348534400, z, z, zp 10697068800, z, zp 1778643200] [zp 127144, zn 133634, zp 4677, zp 1643, zn 71109, zp 409656, z, z, z, zp 836400, zn 471, zn 13484, zp 98010, z, zp 9999, z, z, z, zp 600211, z, zp 3846, zn 54424, zp 19226, zn 24915, z, zp 34751, z, zp 11854, z, z, z, zn 101348, z, zn 3756, z, zp 17889, zp 792678, zn 323369, zp 568511, z, zn 531195, z, zn 170122, z, zp 44703, z, z, z, zp 1654736, z, zp 6805, z, zn 14587, z, zp 5980, zp 274861, zp 16845, zn 579431, z, zn 198923, z, zn 62191, z, zp 16473, z, zp 6650],
      z2 := compactPDWitness 3 (zp 1) [zp 464000, zp 2595200, z, zp 16499200, z, zp 177036800] [zp 667, zp 3891, zp 1159, z, z, zp 13305],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 1631999],
      nu := [zp 1846412800, zp 456297600, zp 2121088000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 36096000, zn 37944239, zp 752000, z, zn 247199, z, zn 18463999, z, zp 292553600, z, zp 107552000, zp 40006400, zn 2019199, z, z, z, zp 19651200, z, zn 312284799, z, zn 112682799, zp 643379616, z, zp 152977704, z, zn 41507199, z, zp 1093964800, z, zn 735807979, zp 2603442048, z, zp 1863963936, z, zn 277769599, z, zp 5190499200, z, zp 36646401, z, zn 8790399, z, zp 242464000, z, zn 181806074, zp 1334610252, z, zn 198947199, z, zp 3716332800, z, zp 15670400, z, zn 277639199, z, zn 30655999, zp 31340800, z, zn 555251199, z, zp 5174929600, z, z, zp 10349859200, z, zp 1314195200] [zp 96104, zn 101074, zp 4561, zp 2003, zn 68935, zp 399930, z, z, z, zp 816380, zn 657, zn 14590, zp 95411, z, zp 7763, z, z, z, zp 584501, z, zp 3812, zn 49183, zp 13024, zn 24077, z, zp 26355, z, zp 11997, z, z, z, zn 87102, z, zn 4936, z, zp 20183, zp 779300, zn 258030, zp 651879, z, zn 435056, z, zn 185357, z, zp 48074, z, z, z, zp 1627634, z, zp 7394, z, zn 16662, z, zp 5975, zp 286495, zp 24290, zn 468246, z, zn 170465, z, zn 71261, z, zp 18116, z, zp 6264],
      z2 := compactPDWitness 3 (zp 1) [zp 438400, zp 2454400, z, zp 15734400, z, zp 177235200] [zp 648, zp 3790, zp 1163, z, z, zp 13312],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 1503999],
      nu := [zp 1846412800, zp 456297600, zp 2121088000, z, z, z, z, z, z] } }
]
private theorem mid3D_batch1_valid : checkTransverseCellBatch mid3DSpec mid3D_batch1 = true := rfl

private def mid3D_batch2 : List CellPairCert := [
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 318299200, zn 335966479, zp 345600, z, zn 95999, z, zn 39182399, z, zp 704484800, z, zp 279142400, zp 354673600, zn 911999, z, z, z, zp 41364800, z, zn 745115199, z, zn 294250687, zp 350667648, z, zp 83350112, z, zp 18646400, z, zp 514049600, z, zn 460153823, zp 1299217408, z, zp 932314656, z, zn 63529599, z, zp 2512451200, z, zp 20065653, z, zp 4716800, z, zp 116548800, z, zn 111953015, zp 669085992, z, zn 46006399, z, zp 1803331200, z, zp 6150400, z, zn 65463599, z, zn 61708799, zp 12300800, z, zn 130913599, z, zp 2432915200, z, z, zp 4865830400, z, zp 875340800] [zp 285451, zn 301303, zp 3216, zp 310, zn 43553, zp 296431, z, z, z, zp 576713, zn 85, zn 8064, zp 70797, z, zp 7569, z, z, z, zp 413850, z, zp 3440, zn 35139, zp 511, zp 16215, z, zp 8010, z, zp 3174, z, z, z, zn 28199, z, zn 31066, z, zp 37233, zp 631800, zn 119946, zp 425652, z, zn 160027, z, zn 36600, z, zp 33713, z, z, z, zp 1115265, z, zp 29111, z, zn 31113, z, zp 4256, zp 250342, zp 31345, zn 393047, z, zn 73862, z, zn 16255, z, zp 14239, z, zp 4667],
      z2 := compactPDWitness 3 (zp 1) [zp 166400, zp 1094400, z, zp 8633600, z, zp 84196800] [zp 396, zp 2763, zp 994, z, z, zp 9175],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 691199],
      nu := [zp 877849600, zp 236937600, zp 1172339200, z, z, z, z, zp 113704000, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 312673600, zn 330363079, zn 123199, z, zp 46000, z, zn 36387199, z, zp 671905600, z, zp 279736000, zp 349108800, zp 340800, z, z, z, zp 38465600, z, zn 709638399, z, zn 295820759, zp 334082016, z, zp 79673304, z, zp 26361600, z, zp 543080000, z, zn 369723143, zp 1237767936, z, zp 886177152, z, zn 31092799, z, zp 2398120000, z, zp 19029051, z, zp 6278400, z, zp 129691200, z, zn 88111169, zp 634520664, z, zn 22795199, z, zp 1717433600, z, zp 6340000, z, zn 35345199, z, zn 61708799, zp 12680000, z, zn 70676799, z, zp 2327774400, z, z, zp 4655548800, z, zp 659273600] [zp 282917, zn 298931, zp 3069, zn 110, zp 17570, zp 291914, z, z, z, zp 562909, zp 42, zp 4054, zp 69627, z, zp 2194, z, z, z, zp 403016, z, zp 3606, zn 32924, zp 1561, zp 23012, z, zp 32, z, zp 2175, z, z, z, zn 14139, z, zn 37925, z, zp 40069, zp 607979, zp 25044, zp 474989, z, zp 913, z, zp 11, z, zp 5128, z, z, z, zp 1090618, z, zp 34984, z, zn 33559, z, zp 4426, zp 253121, zn 20885, zn 322881, z, zn 451, z, zn 300, z, zn 684, z, zp 3390],
      z2 := compactPDWitness 3 (zp 1) [zp 49600, zn 417599, z, zp 7694400, z, zp 84297600] [zp 201, zn 2082, zp 1829, z, z, zp 9181],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 246400],
      nu := [zp 877849600, zp 236937600, zp 1172339200, z, z, z, z, zp 217958400, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 54400, zn 79, zp 4800, z, zp 1200, z, zp 3200, z, zp 6400, z, zp 6400, zp 54400, zn 15999, z, z, z, zn 12799, z, zn 15999, z, zn 2927, zp 2462720, z, zp 425280, z, zp 1987200, z, zp 355200, z, zn 3228799, zp 1018240, z, zp 667680, z, zp 1696000, z, zp 540800, z, zp 140920, z, zp 355200, z, zp 6400, z, zn 672319, zp 524385, z, zp 1116800, z, zp 432000, z, zp 1692800, z, zp 274400, z, zn 2697599, zp 3385600, z, zp 576000, z, zp 371200, z, z, zp 742400, z, zp 5244800] [zp 191, z, zp 191, zp 25, zn 83, zp 1561, z, z, z, zp 1000, zp 6, z, zp 272, z, zp 221, z, z, z, zp 668, z, zp 246, zp 17, zn 66, zp 1269, z, zp 43, z, zp 240, z, z, z, zp 1696, z, zn 61, z, zp 698, zp 34, zn 83, zp 222, z, zn 246, z, zn 14, z, zp 484, z, z, z, zp 541, z, zp 288, z, zn 461, z, zp 367, zp 34, zn 14, zn 2069, z, zn 493, z, zn 213, z, zp 688, z, zp 423],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 16000, z, zp 380800, z, zp 192000] [zp 189, zp 85, zp 596, z, z, zp 416],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 9599],
      nu := [zp 688000, zp 1664000, zp 7718217600, z, zp 12800, z, zp 14278598400, z, zp 6251750400] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 667171200, zn 833897659, zn 12799, z, zp 6400, z, zn 2175999, z, zp 2352000, z, zp 500329600, zp 1042425600, zp 60800, z, z, z, zp 2736000, z, zn 2911999, z, zn 625471459, zp 2346240, z, zp 428160, z, zp 851200, z, zp 1411200, z, zn 2876927, zp 970080, z, zp 637960, z, zp 780800, z, zp 1276800, z, zp 133640, z, zp 160000, z, zp 262400, z, zn 530399, zp 497295, z, zp 544000, z, zp 889600, z, zp 377600, z, zp 516000, z, zn 2697599, zp 755200, z, zp 1059200, z, zp 928000, z, z, zp 1856000, z, zp 378883200] [zp 103317, zn 129139, zp 1203, zn 1, zp 596, zp 6074, z, z, z, zp 3903, zp 1, zp 106, zp 1117, z, zp 769, z, z, z, zp 2615, z, zp 911, zn 336, zp 215, zp 2221, z, zp 73, z, zp 811, z, z, z, zp 3201, z, zp 366, z, zp 1191, zp 364, zp 370, zp 3681, z, zp 59, z, zp 148, z, zp 846, z, z, z, zp 5234, z, zp 599, z, zn 20, z, zp 1286, zp 77482, zn 1228, zn 7431, z, zn 166, z, zn 331, z, zn 413, z, zp 1121],
      z2 := compactPDWitness 3 (zp 1) [zp 73600, zn 70399, z, zp 316800, z, zp 179200] [zp 233, zn 301, zp 455, z, z, zp 400],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 25600],
      nu := [zp 688000, zp 1664000, zp 7718217600, z, z, z, zp 11934425600, z, zp 3669420800] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1721539200, zn 1862975183, zp 640000, z, zn 153599, z, zp 152390400, z, zp 1882313600, z, zp 1095350400, zp 2016153600, zn 1692799, z, z, z, zn 165254399, z, zn 2039321599, z, zn 1184752655, zp 668585856, z, zp 158536864, z, zp 181737600, z, zp 1099606400, z, zn 752554303, zp 2601726336, z, zp 1866989152, z, zp 548508800, z, zp 4512032000, z, zp 38257341, z, zp 42499200, z, zp 254777600, z, zn 182957615, zp 1339867089, z, zp 392937600, z, zp 3238492800, z, zp 63452800, z, zp 470575200, z, zn 103619199, zp 126905600, z, zp 941177600, z, zp 3917134400, z, z, zp 7834268800, z, zp 1575497600] [zp 663859, zn 718407, zp 4617, zp 247, zn 55463, zp 409972, z, z, z, zp 816111, zn 58, zn 9216, zp 97749, z, zp 12226, z, z, z, zp 585642, z, zp 4937, zp 58765, zn 18984, zp 110879, z, zn 10632, z, zp 4271, z, z, z, zp 172058, z, zn 34897, z, zp 40761, zp 725865, zn 129864, zp 668624, z, zn 105354, z, zp 20909, z, zp 21015, z, z, z, zp 1415347, z, zp 33855, z, zn 34308, z, zp 6201, zp 422393, zp 33303, zn 465667, z, zn 80701, z, zp 13685, z, zp 13957, z, zp 7459],
      z2 := compactPDWitness 3 (zp 1) [zp 288000, zp 2006400, z, zp 17219200, z, zp 168611200] [zp 519, zp 3866, zp 1500, z, z, zp 12984],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 1279999],
      nu := [zp 1757923200, zp 451747200, zp 2925315200, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1613113600, zn 1743760907, zn 750399, z, zp 286000, z, zp 112739200, z, zp 1708892800, z, zp 1016268800, zp 1885097600, zp 2105600, z, z, z, zn 121500799, z, zn 1845046399, z, zn 1099841019, zp 636963552, z, zp 151900088, z, zp 183955200, z, zp 1133539200, z, zn 604991055, zp 2478671712, z, zp 1774597384, z, zp 516499200, z, zp 4354374400, z, zp 36280947, z, zp 43904000, z, zp 270835200, z, zn 143994419, zp 1270648863, z, zp 368940800, z, zp 3118336000, z, zp 61094400, z, zp 447154400, z, zn 103619199, zp 122188800, z, zp 894336000, z, zp 3830718400, z, z, zp 7661436800, z, zp 1214105600] [zp 642614, zn 694666, zp 4276, zn 298, zp 77497, zp 396298, z, z, z, zp 796577, zp 114, zp 18510, zp 94505, z, zp 3139, z, z, z, zp 570311, z, zp 5202, zp 44912, zp 22183, zp 114527, z, zp 124, z, zp 3194, z, z, z, zp 165990, z, zn 41719, z, zp 44529, zp 680777, zp 135925, zp 706174, z, zp 1156, z, zp 1562, z, zp 6430, z, z, z, zp 1399387, z, zp 40046, z, zn 37352, z, zp 6442, zp 404854, zn 74974, zn 375843, z, zn 627, z, zn 601, z, zn 1735, z, zp 4041],
      z2 := compactPDWitness 3 (zp 1) [zp 508800, zn 2579199, z, zp 14681600, z, zp 168812800] [zp 700, zn 3684, zp 1041, z, z, zp 12992],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 1500800],
      nu := [zp 1757923200, zp 451747200, zp 2925315200, z, z, z, z, zp 334793600, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1046281600, zn 1510038879, zp 1662400, z, zn 649999, z, zp 408480000, z, zp 515315200, z, zp 1178915200, zp 2179539200, zn 6406399, z, z, z, zn 593478399, z, zn 747836799, z, zn 1700092799, zp 1510253568, z, zp 360976192, z, zp 1470806400, z, zp 1533404800, z, zn 570371583, zp 3180768640, z, zp 2282459680, z, zp 3179612800, z, zp 3390764800, z, zp 86418648, z, zp 351113600, z, zp 365990400, z, zn 137759615, zp 1638068985, z, zp 2281033600, z, zp 2433897600, z, zp 1590737600, z, zp 1693157600, z, zn 96665599, zp 3181475200, z, zp 3386342400, z, zp 1809182400, z, z, zp 3618364800, z, zp 1546060800] [zp 517536, zn 746942, zp 5736, zp 822, zn 178845, zp 595511, z, z, z, zp 902370, zn 321, zn 41870, zp 142603, z, zp 5432, z, z, z, zp 647528, z, zp 6988, zp 202055, zn 175489, zp 579291, z, zn 1219, z, zp 4560, z, z, z, zp 902048, z, zn 22344, z, zp 16241, zp 254902, zn 182920, zp 603897, z, zn 203, z, zp 2355, z, zp 3751, z, z, z, zp 961951, z, zp 26903, z, zn 13583, z, zp 6238, zp 583152, zp 62432, zn 227247, z, zn 10780, z, zp 2330, z, zp 141, z, zp 7667],
      z2 := compactPDWitness 3 (zp 1) [zp 1737600, zp 7472000, z, zp 33174400, z, zp 206233600] [zp 1311, zp 5698, zp 828, z, z, zp 14360],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3324799],
      nu := [zp 2149168000, zp 1020441600, zp 2098880000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1037350400, zn 1375554239, zn 2601599, z, zp 930400, z, zp 371632000, z, zp 539251200, z, zp 1007760000, zp 1824185600, zp 8627200, z, z, z, zn 487651199, z, zn 709180799, z, zn 1338035999, zp 1438822656, z, zp 343267264, z, zp 1436230400, z, zp 1643606400, z, zn 460754047, zp 3030326880, z, zp 2169498760, z, zp 3081203200, z, zp 3616780800, z, zp 81954216, z, zp 343222400, z, zp 392950400, z, zn 108421919, zp 1553445495, z, zp 2205120000, z, zp 2590320000, z, zp 1568764800, z, zp 1836327200, z, zn 96665599, zp 3137529600, z, zp 3672681600, z, zp 2161092800, z, z, zp 4322185600, z, zp 1125059200] [zp 515322, zn 683342, zp 5426, zn 1291, zp 244248, zp 555586, z, z, z, zp 880772, zp 462, zp 58204, zp 132582, z, zp 3121, z, z, z, zp 630574, z, zp 7360, zp 184618, zp 243013, zp 555375, z, zp 777, z, zp 4297, z, z, z, zp 895564, z, zn 28364, z, zp 19045, zp 267887, zp 278005, zp 635739, z, zp 887, z, zp 2370, z, zp 3819, z, z, z, zp 1051232, z, zp 32927, z, zn 16058, z, zp 6593, zp 500631, zn 80034, zn 175953, z, zn 201, z, zn 404, z, zn 151, z, zp 3618],
      z2 := compactPDWitness 3 (zp 1) [zp 3228800, zn 10207999, z, zp 32876800, z, zp 206492800] [zp 1792, zn 5697, zp 628, z, z, zp 14369],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 5203200],
      nu := [zp 2149168000, zp 1020441600, zp 2098880000, z, z, z, z, z, z] } }
]
private theorem mid3D_batch2_valid : checkTransverseCellBatch mid3DSpec mid3D_batch2 = true := rfl

private def mid3D_batch3 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1999104000, zn 2567866975, zn 1471999, z, zp 524800, z, zp 813244800, z, zp 1303027200, z, zp 1842355200, zp 3298598400, zp 4700800, z, z, z, zn 1042121599, z, zn 1670796799, z, zn 2369808575, zp 981266048, z, zp 234609312, z, zp 881264000, z, zp 1046384000, z, zn 1126418751, zp 2843963264, z, zp 2040524448, z, zp 2519865600, z, zp 3338259200, z, zp 56149303, z, zp 211068800, z, zp 250761600, z, zn 268522127, zp 1464617061, z, zp 1805433600, z, zp 2397980800, z, zp 1123467200, z, zp 1471391200, z, zn 261651199, zp 2246934400, z, zp 2942809600, z, zp 1967332800, z, z, zp 3934665600, z, zp 2988000000] [zp 715378, zn 918917, zp 5110, zn 526, zp 140761, zp 481026, z, z, z, zp 853258, zp 188, zp 33768, zp 114977, z, zp 3088, z, z, z, zp 612211, z, zp 11615, zp 291022, zp 125640, zp 432558, z, zp 669, z, zp 4062, z, z, z, zp 756026, z, zn 56525, z, zp 20976, zp 466292, zp 148703, zp 513878, z, zp 603, z, zp 2306, z, zp 3975, z, z, z, zp 1001566, z, zp 61429, z, zn 18027, z, zp 6111, zp 659292, zn 163566, zn 550889, z, zn 804, z, zn 1916, z, zn 1104, z, zp 4289],
      z2 := compactPDWitness 3 (zp 1) [zp 1516800, zn 5593599, z, zp 21414400, z, zp 184896000] [zp 1224, zn 4568, zp 719, z, z, zp 13597],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 2944000],
      nu := [zp 1921596800, zp 663017600, zp 2925689600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1957094400, zn 2358594351, zn 4203199, z, zp 718800, z, zp 500966400, z, zp 1226444800, z, zp 1539660800, zp 2843283200, zp 13414400, z, z, z, zn 598889599, z, zn 1471875199, z, zn 1865127119, zp 934854816, z, zp 218902504, z, zp 671264000, z, zp 988816000, z, zn 918609775, zp 2709451488, z, zp 1939760616, z, zp 1802873600, z, zp 3140227200, z, zp 53248601, z, zp 159648000, z, zp 237296000, z, zn 211336859, zp 1388954187, z, zp 1288675200, z, zp 2250092800, z, zp 613972800, z, zp 1031919200, z, zn 261651199, zp 1227945600, z, zp 2063865600, z, zp 1831492800, z, z, zp 3662985600, z, zp 2110649600] [zp 707822, zn 853039, zp 14098, zn 1519, zp 151604, zp 465115, z, z, z, zp 832835, zp 260, zp 15730, zp 115358, z, zp 8490, z, z, z, zp 596251, z, zp 7265, zp 181186, zp 88182, zp 341314, z, zp 7352, z, zp 4323, z, z, z, zp 554174, z, zn 72360, z, zp 44774, zp 443572, zp 112397, zp 509060, z, zp 16538, z, zp 4646, z, zp 5605, z, z, z, zp 965254, z, zp 67469, z, zn 37678, z, zp 5630, zp 556854, zn 174071, zn 447044, z, zp 7230, z, zp 653, z, zp 1893, z, zp 5357],
      z2 := compactPDWitness 3 (zp 1) [zp 7849600, zn 15183999, z, zp 29622400, z, zp 184656000] [zp 2798, zn 5425, zp 404, z, z, zp 13588],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 8406400],
      nu := [zp 1921596800, zp 663017600, zp 2925689600, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qint (zp 3)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 54400, zn 479, zp 3200, z, zp 800, z, z, z, zp 3200, z, zn 6399, zp 54400, z, z, z, z, z, z, zn 3199, z, z, zp 4775673472, z, zp 1141084768, z, zp 943212800, z, zp 190732800, z, zn 9078710079, zp 566719232, z, zp 406204224, z, zp 114848000, z, zp 964812800, z, zp 273270167, z, zp 227843200, z, zp 22326400, z, zn 2178094319, zp 291855618, z, zp 67152000, z, zp 704832000, z, zp 197140800, z, zn 63840799, z, zn 1831663999, zp 394281600, z, zn 127654399, z, zp 962174400, z, z, zp 1924348800, z, zp 17396915200] [zp 3036, zn 39, zp 3035, zp 270, zp 4, zp 1105698, z, z, z, zp 380888, zp 67, zp 1, zp 264193, z, zp 12429, z, z, z, zp 273016, z, zp 13145, z, z, zp 218380, z, zp 50957, z, zp 13297, z, z, z, zp 77191, z, zn 295424, z, zp 87734, zp 270, zn 265, zp 44160, z, zn 478823, z, zn 119380, z, zp 28932, z, z, z, zp 648464, z, zp 258351, z, zn 73081, z, zp 6011, zn 539, zn 6, zn 2101974, z, zn 182220, z, zn 44427, z, zp 9241, z, zp 6375],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 105667200, z, zp 37670400] [zp 188, z, zp 10279, z, z, zp 6136],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 6399],
      nu := [zp 382918400, zp 3226806400, z, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 275078400, zn 275020639, zp 25600, z, zp 3200, z, zp 6400, z, zn 6399, z, zn 38399, zp 275068800, z, z, z, z, zn 3199, z, zp 3200, z, z, zp 4549797024, z, zp 1062622056, z, zp 1176982400, z, zp 11923200, z, zn 7089354319, zp 539914944, z, zp 381345808, z, zp 490588800, z, zp 100220800, z, zp 259152889, z, zp 277043200, z, zp 20204800, z, zn 1644122099, zp 276778206, z, zp 381264000, z, zp 54281600, z, zp 304953600, z, zp 6517600, z, zn 1831663999, zp 609907200, z, zp 13062400, z, zp 27880000, z, z, zp 55760000, z, zp 11059020800] [zp 265359, zn 265320, zp 4241, zp 25, zp 1545, zp 1079232, z, z, z, zp 371771, zp 3, zp 193, zp 252060, z, zp 52956, z, z, z, zp 262593, z, zp 43537, zp 6, zp 193, zp 279187, z, zp 10410, z, zp 3149, z, z, z, zp 337817, z, zp 204309, z, zp 16397, zn 5, zn 192, zp 2829, z, zp 84211, z, zp 714, z, zp 5719, z, z, z, zp 69012, z, zn 97063, z, zn 8430, z, zp 3850, zn 36, zn 2316, zn 1681632, z, zp 56219, z, zn 394, z, zp 3867, z, zp 5984],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 3200, z, zp 149654400, z, zp 47180800] [zp 188, zp 17, zp 12233, z, z, zp 6867],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 51199],
      nu := [zp 382918400, zp 3226806400, z, z, zp 560950400, z, zp 552108800, z, z] } },
  { cell := { pLo := qint (zp 3), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 131353600, zn 131326959, zn 7999, z, zn 1999, z, z, z, zn 1599, z, zp 19200, zp 131356800, z, z, z, z, zn 1599, z, zp 1600, z, z, zp 1661014656, z, zp 397271264, z, zp 359508800, z, z, z, zn 4434274815, zp 24106240, z, zp 17270880, z, zp 61214400, z, zp 19200, z, zp 95045391, z, zp 85987200, z, z, z, zn 1060580303, zp 12414510, z, zp 43907200, z, zp 12800, z, zp 77840000, z, zn 399, z, zn 959767999, zp 155680000, z, zp 12800, z, zp 27200, z, z, zp 54400, z, zp 11838040000] [zp 183369, zn 183343, zp 3159, zn 10, zn 647, zp 652087, z, z, z, zp 78543, zn 2, zn 161, zp 155963, z, zp 2220, z, z, z, zp 56292, z, zp 2657, z, zn 129, zp 141138, z, zp 190, z, zp 2198, z, z, z, zp 199521, z, zp 3306, z, zp 5697, zn 1, z, z, z, z, z, zn 46, z, zp 2173, z, z, z, zp 63, z, zn 92, z, zn 1562, z, zp 3038, zp 27, zp 1556, zn 1740831, z, zn 1401, z, zn 1244, z, zn 26, z, zp 5872],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, z, z, zp 35964800, z, zp 1617600] [zp 133, z, zp 5996, z, z, zp 1268],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 16000],
      nu := [zp 16288000, zp 1122307200, z, z, z, z, zp 101929600, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 64) [zp 85646400, zn 85620239, zn 5599, z, zn 1399, z, zn 1599, z, zn 1599, z, zp 11200, zp 85646400, z, z, z, z, z, z, zp 1600, z, z, zp 1582453152, z, zp 365573288, z, zp 441395200, z, zp 113600, z, zn 3441802959, zp 22966080, z, zp 16403760, z, zp 75020800, z, zp 246400, z, zp 90135297, z, zp 102800000, z, zp 776000, z, zn 793266979, zp 11773170, z, zp 53784000, z, zp 116800, z, zp 123268800, z, zp 142000, z, zn 959767999, zp 246537600, z, zp 297600, z, zp 126400, z, z, zp 252800, z, zp 7486619200] [zp 592259, zn 592140, zp 11810, zn 38, zn 1941, zp 2545916, z, z, z, zp 306646, zn 9, zn 484, zp 588153, z, zp 152423, z, z, z, zp 219112, z, zp 13244, zn 10, zn 554, zp 710139, z, zp 22296, z, zp 8775, z, z, z, zp 1002085, z, zp 55145, z, zp 50648, zn 10, z, zp 183, z, zp 20148, z, zp 299, z, zp 8618, z, z, z, zp 3291, z, zn 18328, z, zn 21094, z, zp 14362, zp 77, zp 3884, zn 5537345, z, zp 49767, z, zn 3690, z, zp 1212, z, zp 21037],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, z, z, zp 60080000, z, zp 1641600] [zp 133, z, zp 7751, z, z, zp 1278],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 11200],
      nu := [zp 16288000, zp 1122307200, z, z, zp 331592000, z, zp 171867200, z, z] } }
]
private theorem mid3D_batch3_valid : checkTransverseCellBatch mid3DSpec mid3D_batch3 = true := rfl

def mid3DCerts : List CellPairCert := mid3D_batch0 ++ mid3D_batch1 ++ mid3D_batch2 ++ mid3D_batch3

theorem mid3DCerts_valid : checkTransverseCellBatch mid3DSpec mid3DCerts = true :=
  (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append mid3D_batch0_valid mid3D_batch1_valid) mid3D_batch2_valid) mid3D_batch3_valid)

def mid3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.splitP (qint (zp 2)) (.splitM (qmk (zp 1) 2) (.leaf 1) (.splitC (qmk (zp 1) 2) (.splitP (qint (zp 1)) (.leaf 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 3) (.splitP (qmk (zp 3) 2) (.leaf 4) (.splitM (qmk (zp 7) 8) (.leaf 5) (.splitC (qmk (zp 1) 8) (.splitP (qmk (zp 7) 4) (.leaf 6) (.leaf 7)) (.leaf 8))))) (.splitM (qmk (zp 3) 4) (.leaf 9) (.leaf 10)))) (.splitP (qint (zp 1)) (.leaf 11) (.leaf 12)))) (.splitP (qint (zp 3)) (.leaf 13) (.leaf 14))) (.leaf 0))

theorem mid3D_spec_ok : checkIntervalSpecB mid3DSpec = true := rfl
theorem mid3D_cover_ok : checkCoverTreeB (mid3DCerts.map CellPairCert.cell) fullParameterDomainBox mid3DTree = true := rfl

theorem mid3D_excludes_all_cells {x : ℝ}
    (hxLo : ((mid3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((mid3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified mid3DSpec mid3DCerts x :=
  certified_transverse_interval_of_batch mid3D_spec_ok mid3D_cover_ok mid3DCerts_valid hxLo hxHi

def upperMid3DSpec : IntervalSpec :=
  { xLo := qmk (zp 39) 25, xHi := qmk (zp 43) 25,
    tLo := qmk (zp 241) 100, tHi := qmk (zp 467) 200,
    beta := qmk (zp 3) 2,
    alpha := (qint (zp 1), qmk (zp 3) 4),
    gamma := (qint (zp 1), qmk (zp 1) 4) }

private def upperMid3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 492832000, zn 492787999, zp 3200, z, zp 800, z, zn 6399, z, zp 6400, z, zn 3199, zp 492851200, z, z, z, z, zp 6400, z, zn 6399, z, z, zp 2717666560, z, zp 560095040, z, zp 462083200, z, zp 165292800, z, zn 4828671103, zp 25334880, z, zp 17362760, z, zp 37113600, z, zp 52838400, z, zp 131940285, z, zp 107638400, z, zp 1145600, z, zn 1141950399, zp 12987495, z, zp 36556800, z, zp 29820800, z, zp 87972800, z, zp 3287200, z, zn 931676799, zp 175945600, z, zp 6601600, z, zp 75984000, z, z, zp 151968000, z, zp 9889014400] [zp 355191, zn 355171, zp 4253, zp 2, zp 193, zp 834097, z, z, z, zp 80505, zp 1, zp 48, zp 171904, z, zp 64971, z, z, z, zp 55212, z, zp 16484, zn 4, z, zp 141822, z, zp 48879, z, zp 3701, z, z, z, zp 118019, z, zp 172438, z, zp 37068, zp 5, z, zp 50731, z, zn 129714, z, zn 3494, z, zp 5947, z, z, z, zp 168022, z, zn 99658, z, zn 25753, z, zp 8508, zn 1, zn 192, zn 1482008, z, zn 578361, z, zn 15621, z, zp 18119, z, zp 12502],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 238643200, z, zp 3276800] [zp 188, z, zp 15447, z, z, zp 1805],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 6399],
      nu := [zp 17968000, zp 4852976000, z, zp 9135603200, z, zp 606745600, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 428544000, zn 428489759, zn 3199, z, zn 799, z, z, z, z, z, zp 3200, zp 428544000, z, z, z, z, z, z, z, z, z, zp 3494142720, z, zp 783930880, z, zp 725721600, z, zp 43811200, z, zn 4343637247, zp 23987280, z, zp 16267260, z, zp 70454400, z, zp 16921600, z, zp 180470045, z, zp 167683200, z, zp 857600, z, zn 1002058399, zp 12229470, z, zp 58707200, z, zp 6240000, z, zp 155996800, z, zn 517599, z, zn 931676799, zp 311993600, z, zn 1007999, z, zp 18356800, z, z, zp 36713600, z, zp 5566867200] [zp 82803, zn 82795, zp 1074, zn 0, zn 47, zp 236444, z, z, z, zp 19583, z, zn 11, zp 53048, z, zp 8552, z, z, z, zp 13291, z, zp 4329, z, z, zp 49109, z, zp 9097, z, zp 1101, z, z, z, zp 57563, z, zp 40258, z, zp 7577, z, z, zp 2965, z, zn 16783, z, zn 1078, z, zp 1323, z, z, z, zp 13825, z, zn 19383, z, zn 4166, z, zp 1693, zp 1, zp 48, zn 293929, z, zn 51509, z, zn 3301, z, zp 2485, z, zp 2060],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 179209600, z, zp 3446400] [zp 188, z, zp 13386, z, z, zp 1851],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 6400],
      nu := [zp 17968000, zp 4852976000, z, zp 8016467200, z, zp 850854400, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1789443200, zn 3422199407, zp 3200, z, zp 800, z, zn 412799, z, zp 518400, z, zp 2917120000, zp 6545004800, zn 19199, z, z, z, zp 780800, z, zn 998399, z, zn 5578972959, zp 1669440, z, zp 258960, z, zp 1331200, z, zp 876800, z, zn 1556543, zp 1024224, z, zp 675368, z, zp 1475200, z, zp 976000, z, zp 95090, z, zp 214400, z, zp 140800, z, zn 251599, zp 525051, z, zp 1024000, z, zp 684800, z, zp 1153600, z, zp 722400, z, zn 1964799, zp 2307200, z, zp 1472000, z, zp 528000, z, z, zp 1056000, z, zp 4757148800] [zp 676826, zn 1294399, zp 6746, zp 1, zn 495, zp 20557, z, z, z, zp 16052, z, zp 58, zp 3226, z, zp 3066, z, z, z, zp 10771, z, zp 3725, zn 155, zn 328, zp 16570, z, zp 472, z, zp 3986, z, z, z, zp 23527, z, zp 2348, z, zp 5206, zp 196, zn 264, zp 10912, z, zp 279, z, zp 987, z, zp 3225, z, z, z, zp 15565, z, zp 2056, z, zp 1116, z, zp 4249, zp 1103361, zn 4032, zn 19545, z, zn 472, z, zn 1993, z, zn 625, z, zp 4252],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 19200, z, zp 316800, z, zp 185600] [zp 189, zp 101, zp 537, z, z, zp 409],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 6399],
      nu := [zp 726400, zp 1184000, zp 13126995200, z, z, z, zp 2409817600, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 1611148800, zn 2190640523, zp 12000, z, zp 4600, z, zn 1060799, z, zp 224000, z, zp 1484305600, zp 2978644800, zp 51200, z, z, z, zp 1443200, z, zn 286399, z, zn 2018275511, zp 790320, z, zp 104780, z, zp 4800, z, zp 216000, z, zn 717743, zp 484872, z, zp 317254, z, zp 46400, z, zp 257600, z, zp 44770, z, zp 1600, z, zp 30400, z, zn 91019, zp 247203, z, zp 36800, z, zp 176000, z, zp 28000, z, zp 1200, z, zn 982399, zp 56000, z, zp 16000, z, zp 88000, z, z, zp 176000, z, zp 1368200000] [zp 642224, zn 873221, zp 3835, zp 5, zp 4507, zp 13405, z, z, z, zp 11037, zp 2, zp 418, zp 1861, z, zp 2347, z, z, z, zp 7359, z, zp 2611, zn 422, zp 57, zp 73, z, zp 107, z, zp 2157, z, z, z, zp 1076, z, zp 575, z, zp 3245, zp 89, zp 1213, zp 3717, z, zp 153, z, zn 4, z, zp 2212, z, z, z, zp 5975, z, zp 416, z, zn 792, z, zp 2497, zp 591666, zn 5962, zn 11912, z, zp 115, z, zn 53, z, zn 601, z, zp 3197],
      z2 := compactPDWitness 3 (zp 1) [zp 43200, zn 52799, z, zp 185600, z, zp 92800] [zp 185, zn 285, zp 308, z, z, zp 289],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 23999],
      nu := [zp 363200, zp 592000, zp 6563497600, z, z, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 569033600, zn 627285119, zp 1129600, z, zn 562399, z, zp 146790400, z, zp 491449600, z, zp 436464000, zp 691625600, zn 3897599, z, z, z, zn 163222399, z, zn 545420799, z, zn 480746399, zp 1544290656, z, zp 368295064, z, zp 805462400, z, zp 2085046400, z, zn 279027567, zp 3369345024, z, zp 2412339968, z, zp 1753110400, z, zp 4670147200, z, zp 87961591, z, zp 191827200, z, zp 496348800, z, zn 67437819, zp 1727237376, z, zp 1255180800, z, zp 3343731200, z, zp 457790400, z, zp 1213600800, z, zn 33129599, zp 915580800, z, zp 2427228800, z, zp 3237779200, z, z, zp 6475558400, z, zp 386499200] [zp 381665, zn 420748, zp 4691, zp 758, zn 144752, zp 611866, z, z, z, zp 928734, zn 376, zn 33836, zp 146087, z, zp 5195, z, z, z, zp 664947, z, zp 3727, zp 98459, zn 76409, zp 318801, z, zn 2558, z, zp 4086, z, z, z, zp 483234, z, zp 333, z, zp 29473, zp 329638, zn 198916, zp 824900, z, zn 9345, z, zp 5906, z, zp 7431, z, z, z, zp 1287298, z, zp 2878, z, zn 23635, z, zp 6019, zp 292756, zp 22555, zn 111768, z, zn 12000, z, zp 4707, z, zp 5627, z, zp 5822],
      z2 := compactPDWitness 3 (zp 1) [zp 688000, zp 4742400, z, zp 35555200, z, zp 229337600] [zp 818, zp 5798, zp 1384, z, z, zp 15143],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 2259199],
      nu := [zp 2389606400, zp 1095241600, zp 2262336000, z, zp 391452800, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 177662400, zn 202503319, zn 644799, z, zp 240400, z, zp 51542400, z, zp 176196800, z, zp 152428800, zp 230880000, zp 1883200, z, z, z, zn 58023999, z, zn 199035199, z, zn 173917079, zp 731073768, z, zp 173940442, z, zp 467339200, z, zp 1162104000, z, zn 95611923, zp 1595062272, z, zp 1138875904, z, zp 999155200, z, zp 2540526400, z, zp 41413823, z, zp 111310400, z, zp 276894400, z, zn 22412148, zp 813212928, z, zp 713236800, z, zp 1814131200, z, zp 313980800, z, zp 794737200, z, zn 16564799, zp 627961600, z, zp 1589488000, z, zp 2024167200, z, z, zp 4048334400, z, zp 143187200] [zp 213259, zn 243088, zp 3277, zn 773, zp 89692, zp 423211, z, z, z, zp 639010, zp 289, zp 21406, zp 100681, z, zp 2193, z, z, z, zp 456256, z, zp 3241, zp 61873, zp 56872, zp 270753, z, zp 292, z, zp 2581, z, z, z, zp 400281, z, zn 13026, z, zp 19001, zp 211510, zp 141207, zp 673417, z, zp 631, z, zp 2040, z, zp 3732, z, z, z, zp 1017785, z, zp 14448, z, zn 15957, z, zp 4625, zp 182979, zn 13030, zn 54738, z, zn 91, z, zp 15, z, zp 166, z, zp 2502],
      z2 := compactPDWitness 3 (zp 1) [zp 323200, zn 2284799, z, zp 17656000, z, zp 114841600] [zp 560, zn 4078, zp 1003, z, z, zp 10716],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 1289600],
      nu := [zp 1194803200, zp 547620800, zp 1131168000, z, zp 157489600, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 54400, zn 1379, zp 4800, z, zp 1200, z, zp 3200, z, zp 6400, z, zp 6400, zp 54400, zn 15999, z, z, z, zn 9599, z, zn 12799, z, zn 1639, zp 2206368, z, zp 362792, z, zp 1465600, z, zp 284800, z, zn 2470895, zp 613632, z, zp 378624, z, zp 1004800, z, zp 352000, z, zp 125673, z, zp 249600, z, zp 6400, z, zn 498779, zp 314568, z, zp 649600, z, zp 272000, z, zp 1051200, z, zp 183200, z, zn 1699199, zp 2102400, z, zp 393600, z, zp 260800, z, z, zp 521600, z, zp 3516800] [zp 191, zn 6, zp 191, zp 25, zn 82, zp 1477, z, z, z, zp 772, zp 6, z, zp 246, z, zp 218, z, z, z, zp 491, z, zp 237, zp 17, zn 49, zp 989, z, zp 30, z, zp 225, z, z, z, zp 1302, z, zp 46, z, zp 622, zp 34, zn 65, zp 189, z, zn 183, z, zn 6, z, zp 410, z, z, z, zp 456, z, zp 204, z, zn 336, z, zp 375, zp 34, zn 6, zn 1673, z, zn 403, z, zn 140, z, zp 583, z, zp 416],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 16000, z, zp 377600, z, zp 163200] [zp 189, zp 85, zp 593, z, z, zp 380],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 9599],
      nu := [zp 435200, zp 1564800, zp 8856169600, z, z, z, zp 15609136000, z, zp 3763868800] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 368849600, zn 461030374, zn 3999, z, zp 2200, z, zn 687999, z, zp 744000, z, zp 276614400, zp 576315200, zp 25600, z, z, z, zp 867200, z, zn 918399, z, zn 345788437, zp 1044504, z, zp 181126, z, zp 331200, z, zp 553600, z, zn 1027619, zp 290496, z, zp 178672, z, zp 248000, z, zp 404800, z, zp 59169, z, zp 59200, z, zp 99200, z, zn 180440, zp 148104, z, zp 168000, z, zp 275200, z, zp 136000, z, zp 178800, z, zn 849599, zp 272000, z, zp 371200, z, zp 329600, z, z, zp 659200, z, zp 208516800] [zp 307284, zn 384086, zp 3361, zn 2, zp 1569, zp 16207, z, z, z, zp 8491, zp 2, zp 209, zp 2841, z, zp 2184, z, z, z, zp 5387, z, zp 2576, zn 572, zp 551, zp 5178, z, zp 152, z, zp 2255, z, z, z, zp 7477, z, zp 1061, z, zp 3216, zp 620, zp 880, zp 8659, z, zp 280, z, zp 338, z, zp 2404, z, z, z, zp 12204, z, zp 1830, z, zp 572, z, zp 3726, zp 230449, zn 2732, zn 15919, z, zn 374, z, zn 625, z, zn 940, z, zp 2975],
      z2 := compactPDWitness 3 (zp 1) [zp 33600, zn 28799, z, zp 160000, z, zp 78400] [zp 155, zn 185, zp 340, z, z, zp 262],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 8000],
      nu := [zp 217600, zp 782400, zp 4428084800, z, z, z, zp 6466966400, z, zp 670059200] } }
]
private theorem upperMid3D_batch0_valid : checkTransverseCellBatch upperMid3DSpec upperMid3D_batch0 = true := rfl

private def upperMid3D_batch1 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 6400,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 90972800, zn 100531213, zp 1600, z, zp 400, z, zn 1478399, z, zp 2035200, z, zp 42944000, zp 111212800, zn 9599, z, z, z, zp 1632000, z, zn 2255999, z, zn 47482859, zp 1908576, z, zp 286744, z, zp 499200, z, zp 1180800, z, zn 1500087, zp 708384, z, zp 449688, z, zp 428800, z, zp 1020800, z, zp 108711, z, zp 83200, z, zp 182400, z, zn 295949, zp 363141, z, zp 297600, z, zp 697600, z, zp 214400, z, zp 284000, z, zn 1129599, zp 428800, z, zp 595200, z, zp 848000, z, z, zp 1696000, z, zp 21929600] [zp 9537, zn 10540, zp 281, z, zn 27, zp 1375, z, z, z, zp 831, z, zp 2, zp 209, z, zp 217, z, z, z, zp 541, z, zp 229, zn 154, zn 6, zp 363, z, zp 34, z, zp 199, z, z, z, zp 516, z, zp 80, z, zp 372, zp 213, zn 22, zp 858, z, zp 15, z, zp 24, z, zp 215, z, z, z, zp 1228, z, zp 143, z, zn 134, z, zp 361, zp 4503, zn 61, zn 1092, z, zn 312, z, zn 122, z, zn 75, z, zp 564],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 9600, z, zp 380800, z, zp 163200] [zp 188, zp 51, zp 599, z, z, zp 380],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 502400, zp 1353600, zp 7871996800, z, zp 508800, z, zp 17834524800, z, zp 1577833600] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 54400, zn 1648, zp 4800, z, zn 1999, z, z, z, zp 19200, z, zp 9600, zp 54400, zn 15999, z, z, z, zn 6399, z, zn 25599, z, zn 6153, zp 1807056, z, zp 280564, z, zp 1308800, z, zp 313600, z, zn 1447235, zp 670704, z, zp 419828, z, zp 985600, z, zp 499200, z, zp 102366, z, zp 217600, z, zp 16000, z, zn 260144, zp 341946, z, zp 636800, z, zp 371200, z, zp 1041600, z, zp 172000, z, zn 1129599, zp 2083200, z, zp 371200, z, zp 425600, z, z, zp 851200, z, zp 1462400] [zp 191, zn 8, zp 191, zp 25, zn 82, zp 1335, z, z, z, zp 808, zn 9, z, zp 210, z, zp 200, z, z, z, zp 520, z, zp 232, z, zn 33, zp 978, z, zp 59, z, zp 248, z, z, z, zp 1220, z, zp 13, z, zp 760, zp 101, zn 129, zp 225, z, zn 151, z, zn 175, z, zp 526, z, z, z, zp 618, z, zp 216, z, zn 506, z, zp 384, zp 50, zn 29, zn 1086, z, zn 154, z, zn 232, z, zp 326, z, zp 274],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 19200, z, zp 342400, z, zp 166400] [zp 189, zp 101, zp 560, z, z, zp 384],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 9599],
      nu := [zp 502400, zp 1353600, zp 7871996800, z, z, z, zp 17077248000, z, zp 1210307200] } },
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 152886400, zn 154018109, zp 364800, z, zn 145599, z, zn 39638399, z, zp 547852800, z, zp 250320000, zp 155260800, zn 1020799, z, z, z, zp 40009600, z, zn 553631999, z, zn 252026019, zp 1087572480, z, zp 259102720, z, zn 39260799, z, zp 1633660800, z, zn 820608447, zp 2524242912, z, zp 1807260584, z, zn 248710399, z, zp 5085292800, z, zp 61947280, z, zn 8505599, z, zp 377673600, z, zn 200949199, zp 1294010163, z, zn 178012799, z, zp 3640902400, z, zp 15600000, z, zn 253213599, z, zn 60041599, zp 31200000, z, zn 506399999, z, zp 5124651200, z, z, zp 10249302400, z, zp 1188384000] [zp 197824, zn 199311, zp 4145, zp 472, zn 40349, zp 526104, z, z, z, zp 803867, zn 187, zn 9060, zp 125383, z, zp 7130, z, z, z, zp 575542, z, zp 3740, zn 51294, zp 4520, zn 18710, z, zp 28043, z, zp 14174, z, z, z, zn 79204, z, zp 3799, z, zp 41169, zp 708964, zn 102546, zp 786431, z, zn 380983, z, zn 182960, z, zp 40771, z, z, z, zp 1619466, z, zp 236, z, zn 33283, z, zp 6183, zp 323934, zp 10870, zn 398760, z, zn 180265, z, zn 85341, z, zp 18708, z, zp 5551],
      z2 := compactPDWitness 3 (zp 1) [zp 115200, zp 1257600, z, zp 25580800, z, zp 171843200] [zp 311, zp 4047, zp 3030, z, z, zp 13108],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 729599],
      nu := [zp 1790243200, zp 771328000, zp 2372009600, z, zp 31478400, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 62134400, zn 65666264, zp 1011200, z, zn 380799, z, zn 18083199, z, zp 373180800, z, zp 173318400, zp 69513600, zn 2774399, z, z, z, zp 19107200, z, zn 397731199, z, zn 182348237, zp 1029722880, z, zp 244915520, z, zp 14748800, z, zp 1763766400, z, zn 614573375, zp 2389974672, z, zp 1706433004, z, zn 76483199, z, zp 5016483200, z, zp 58331680, z, zp 3718400, z, zp 415168000, z, zn 148239599, zp 1218484278, z, zn 54975999, z, zp 3582156800, z, zp 5588800, z, zn 84103199, z, zn 60041599, zp 11177600, z, zn 168179199, z, zp 5268228800, z, z, zp 10536457600, z, zp 860112000] [zp 126102, zn 133308, zp 4433, zp 2053, zn 98476, zp 503887, z, z, z, zp 782195, zn 772, zn 23244, zp 119890, z, zp 3726, z, z, z, zp 558488, z, zp 4246, zn 36710, zn 542, zp 7537, z, zp 1974, z, zp 4182, z, z, z, zn 25031, z, zn 22118, z, zp 41726, zp 757593, zn 186175, zp 856610, z, zn 42304, z, zn 45963, z, zp 48691, z, z, z, zp 1641815, z, zp 22890, z, zn 34752, z, zp 6252, zp 351853, zp 50515, zn 303794, z, zn 21807, z, zn 22445, z, zp 23063, z, zp 5390],
      z2 := compactPDWitness 3 (zp 1) [zp 518400, zp 3408000, z, zp 25030400, z, zp 172096000] [zp 707, zp 4821, zp 1330, z, z, zp 13118],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 2022399],
      nu := [zp 1790243200, zp 771328000, zp 2372009600, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1714444800, zn 1855257003, zp 1003200, z, zn 273999, z, zp 215161600, z, zp 1668953600, z, zp 1157216000, zp 2007766400, zn 2726399, z, z, z, zn 233372799, z, zn 1808787199, z, zn 1251557659, zp 1154661408, z, zp 273638152, z, zp 312128000, z, zp 1489817600, z, zn 895989479, zp 2297510400, z, zp 1644908800, z, zp 703766400, z, zp 4052288000, z, zp 65768613, z, zp 73091200, z, zp 347280000, z, zn 217522649, zp 1177779600, z, zp 503443200, z, zp 2901699200, z, zp 112140800, z, zp 616796000, z, zn 92495999, zp 224281600, z, zp 1233619200, z, zp 3577188800, z, z, zp 7154377600, z, zp 1504563200] [zp 662490, zn 716909, zp 4869, zp 388, zn 86269, zp 536792, z, z, z, zp 766915, zn 105, zn 15589, zp 127995, z, zp 14370, z, z, z, zp 549079, z, zp 4391, zp 83143, zn 28229, zp 144259, z, zn 12826, z, zp 4307, z, z, z, zp 234921, z, zn 24732, z, zp 40149, zp 644918, zn 143992, zp 686897, z, zn 82945, z, zp 13806, z, zp 14278, z, z, z, zp 1352674, z, zp 25056, z, zn 33502, z, zp 6155, zp 447172, zp 37698, zn 421567, z, zn 76018, z, zp 10664, z, zp 11174, z, zp 6498],
      z2 := compactPDWitness 3 (zp 1) [zp 406400, zp 3251200, z, zp 30054400, z, zp 156448000] [zp 622, zp 5223, zp 1660, z, z, zp 12507],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 2006399],
      nu := [zp 1629440000, zp 818908800, zp 2960617600, z, z, z, z, zp 615721600, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1506003200, zn 1634667273, zn 759999, z, zp 283600, z, zp 144006400, z, zp 1428739200, z, zp 1011552000, zp 1774444800, zp 2115200, z, z, z, zn 155945599, z, zn 1548988799, z, zn 1098795633, zp 1093243248, z, zp 260082012, z, zp 312252800, z, zp 1583280000, z, zn 662834699, zp 2175302400, z, zp 1553137600, z, zp 649558400, z, zp 3982592000, z, zp 61929978, z, zp 74332800, z, zp 377120000, z, zn 157384034, zp 1109037600, z, zp 463120000, z, zp 2844188800, z, zp 103056000, z, zp 589173600, z, zn 92495999, zp 206112000, z, zp 1178374400, z, zp 3650718400, z, z, zp 7301436800, z, zp 1080796800] [zp 620912, zn 673967, zp 4557, zn 312, zp 72479, zp 524035, z, z, z, zp 746239, zp 117, zp 17292, zp 124663, z, zp 3079, z, z, z, zp 532809, z, zp 4795, zp 59373, zp 20547, zp 149735, z, zp 193, z, zp 3127, z, z, z, zp 222833, z, zn 35241, z, zp 43166, zp 589064, zp 102934, zp 759575, z, zp 968, z, zp 1243, z, zp 5488, z, z, z, zp 1366243, z, zp 34482, z, zn 36263, z, zp 6345, zp 417059, zn 45453, zn 317269, z, zn 401, z, zn 272, z, zn 859, z, zp 3654],
      z2 := compactPDWitness 3 (zp 1) [zp 307200, zn 2588799, z, zp 26457600, z, zp 156678400] [zp 537, zn 4819, zp 1792, z, z, zp 12516],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 1520000],
      nu := [zp 1629440000, zp 818908800, zp 2960617600, z, z, z, z, zp 832006400, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 6400,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 4) [zp 45049600, zn 49790695, zp 800, z, zp 200, z, zn 975999, z, zp 1817600, z, zp 21323200, zp 55089600, zn 3199, z, z, z, zp 1078400, z, zn 2009599, z, zn 23579439, zp 1642368, z, zp 310592, z, zp 395200, z, zp 704000, z, zn 2006367, zp 212064, z, zp 123048, z, zp 174400, z, zp 368000, z, zp 93548, z, zp 80000, z, zp 132800, z, zn 433159, zp 108711, z, zp 120000, z, zp 241600, z, zp 146400, z, zp 131600, z, zn 977599, zp 292800, z, zp 276800, z, zp 407200, z, z, zp 814400, z, zp 12937600] [zp 26845, zn 29675, zp 791, z, zn 46, zp 5112, z, z, z, zp 1803, z, zp 4, zp 972, z, zp 640, z, z, z, zp 1092, z, zp 637, zn 581, zn 10, zp 1237, z, zp 121, z, zp 563, z, z, z, zp 1548, z, zp 362, z, zp 1420, zp 1083, zn 5, zp 2203, z, zn 26, z, zp 25, z, zp 587, z, z, z, zp 3266, z, zp 471, z, zn 559, z, zp 1300, zp 12709, zn 151, zn 6281, z, zn 1287, z, zn 574, z, zp 88, z, zp 1964],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zp 3200, z, zp 200000, z, zp 72000] [zp 133, zp 24, zp 436, z, z, zp 250],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 1599],
      nu := [zp 150400, zp 1164800, zp 3935219200, z, z, z, zp 8916507200, z, zp 789075200] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 1) [zp 13600, zn 57, z, z, z, z, z, z, z, z, z, zp 13600, z, z, z, z, z, z, z, z, zp 12, zp 777504, z, zp 152776, z, zp 423200, z, z, z, zn 883175, zp 100392, z, zp 57294, z, zp 200800, z, zp 8800, z, zp 44044, z, zp 84800, z, z, z, zn 176801, zp 51183, z, zp 131200, z, zp 6400, z, zp 247200, z, zn 199, z, zn 488799, zp 494400, z, zp 6400, z, zp 13600, z, z, zp 27200, z, zp 1033600] [zp 95, zn 0, zp 95, z, z, zp 879, z, z, z, zp 310, z, z, zp 174, z, zp 97, z, z, z, zp 185, z, zp 112, z, z, zp 481, z, zp 12, z, zp 104, z, z, z, zp 648, z, zp 101, z, zp 244, z, z, z, z, z, z, zn 1, z, zp 95, z, z, z, zp 28, z, zp 10, z, zn 53, z, zp 138, z, z, zn 1004, z, zn 22, z, zn 47, z, zn 0, z, zp 131],
      z2 := compactPDWitness 3 (zp 1) [zp 13600, z, z, zp 83200, z, zp 36000] [zp 94, z, zp 280, z, z, zp 177],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, z],
      nu := [zp 75200, zp 582400, zp 1967609600, zp 160800, z, z, zp 4268649600, z, zp 302520000] } }
]
private theorem upperMid3D_batch1_valid : checkTransverseCellBatch upperMid3DSpec upperMid3D_batch1 = true := rfl

private def upperMid3D_batch2 : List CellPairCert := [
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qmk (zp 7) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 100236800, zn 105775059, zp 1072000, z, zn 359199, z, zn 27535999, z, zp 536547200, z, zp 224361600, zp 111744000, zn 2889599, z, z, z, zp 29126400, z, zn 570495999, z, zn 235845079, zp 1035824352, z, zp 246501688, z, zp 13283200, z, zp 1410352000, z, zn 1038575947, zp 2557997184, z, zp 1831416288, z, zn 145235199, z, zp 5178336000, z, zp 58999747, z, zp 3868800, z, zp 320982400, z, zn 253675954, zp 1311313716, z, zn 104393599, z, zp 3707904000, z, zp 8846400, z, zn 151149599, z, zn 85257599, zp 17692800, z, zn 302271999, z, zp 5245201600, z, z, zp 10490403200, z, zp 1643289600] [zp 160175, zn 169055, zp 4681, zp 1713, zn 96150, zp 505884, z, z, z, zp 809223, zn 573, zn 20732, zp 120802, z, zp 8708, z, z, z, zp 579373, z, zp 4240, zn 44009, zp 3480, zp 7532, z, zp 14628, z, zp 6347, z, z, z, zn 45945, z, zn 24795, z, zp 42412, zp 857540, zn 229644, zp 667150, z, zn 309007, z, zn 104033, z, zp 57072, z, z, z, zp 1638180, z, zp 24797, z, zn 35359, z, zp 6165, zp 358587, zp 52314, zn 516837, z, zn 139578, z, zn 46002, z, zp 24564, z, zp 5708],
      z2 := compactPDWitness 3 (zp 1) [zp 550400, zp 3516800, z, zp 24908800, z, zp 174163200] [zp 729, zp 4822, zp 1280, z, z, zp 13196],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 2143999],
      nu := [zp 1814182400, zp 734627200, zp 2219718400, z, z, z, z, z, z] },
    hi := {
      certScale := zp 107374182400,
      z1 := compactPDWitness 11 (zp 16) [zp 101081600, zn 106691819, zp 1590400, z, zn 607199, z, zn 38054399, z, zp 740134400, z, zp 324960000, zp 112864000, zn 4371199, z, z, z, zp 40128000, z, zn 786284799, z, zn 341281703, zp 1961454624, z, zp 466584456, z, zp 60793600, z, zp 3055500800, z, zn 1529721587, zp 4843867008, z, zp 3458493856, z, zn 167993599, z, zp 9910592000, z, zp 111112364, z, zp 14835200, z, zp 719680000, z, zn 367084028, zp 2469555792, z, zn 121087999, z, zp 7077260800, z, zp 16371200, z, zn 183668799, z, zn 170515199, zp 32742400, z, zn 367283199, z, zp 10149193600, z, z, zp 20298387200, z, zp 2247008000] [zp 160835, zn 169820, zp 6694, zp 2531, zn 102948, zp 701084, z, z, z, zp 1113562, zn 965, zn 24518, zp 166776, z, zp 4394, z, z, z, zp 795083, z, zp 6333, zn 60570, zn 2014, zp 22122, z, zp 119, z, zp 4425, z, z, z, zn 38620, z, zn 46110, z, zp 68958, zp 1178071, zn 183389, zp 1084530, z, zp 1522, z, zn 5277, z, zp 21616, z, z, z, zp 2278374, z, zp 44531, z, zn 57703, z, zp 8701, zp 517238, zp 70195, zn 550135, z, zn 688, z, zn 2442, z, zp 7279, z, zp 7268],
      z2 := compactPDWitness 3 (zp 1) [zp 716800, zp 5376000, z, zp 47558400, z, zp 348812800] [zp 824, zp 6524, zp 2228, z, z, zp 18676],
      z3 := compactPDWitness 2 (zp 1) [zp 108800, z, zp 108800] [zp 266, z, zp 266],
      mu := [z, z, zn 3180799],
      nu := [zp 3628364800, zp 1469254400, zp 4439436800, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 7) 4, pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 6710886400,
      z1 := compactPDWitness 11 (zp 16) [zp 6800, zn 99, zp 600, z, zp 150, z, z, z, z, z, zn 799, zp 6800, z, z, z, z, z, z, z, z, z, zp 667433088, z, zp 158936272, z, zp 88573200, z, zp 32547600, z, zn 1085887095, zp 48039264, z, zp 34384448, z, zn 10465999, z, zp 105389600, z, zp 38016468, z, zp 22199200, z, zp 3223200, z, zn 260478049, zp 24626511, z, zn 7933999, z, zp 75812400, z, zp 19333200, z, zn 26651899, z, zn 157053199, zp 38666400, z, zn 53300399, z, zp 128271400, z, z, zp 256542800, z, zp 1788855600] [zp 1074, zn 23, zp 1074, zp 143, zp 3, zp 413355, z, z, z, zp 110894, zp 36, zp 1, zp 98433, z, zp 6528, z, z, z, zp 79377, z, zp 1762, z, z, zp 54855, z, zp 43419, z, zp 7372, z, z, z, zn 24160, z, zn 64303, z, zp 71967, z, z, zp 20157, z, zn 177554, z, zn 29742, z, zp 4472, z, z, z, zp 243293, z, zp 54555, z, zn 59174, z, zp 2219, zn 190, zn 3, zn 672513, z, zn 74284, z, zn 12094, z, zp 1496, z, zp 2027],
      z2 := compactPDWitness 3 (zp 1) [zp 6800, z, z, zp 15844000, z, zp 3290000] [zp 66, z, zp 3980, z, z, zp 1813],
      z3 := compactPDWitness 2 (zp 1) [zp 6800, z, zp 6800] [zp 66, z, zp 66],
      mu := [z, z, zn 1199],
      nu := [zp 34070400, zp 473356800, z, zp 574999600, z, z, z, z, z] },
    hi := {
      certScale := zp 3355443200,
      z1 := compactPDWitness 11 (zp 64) [zp 15333600, zn 15330209, zn 599, z, zn 149, z, z, z, zn 199, z, zp 600, zp 15333600, z, z, z, z, z, z, z, z, z, zp 315965664, z, zp 74120616, z, zp 70734000, z, zp 7546600, z, zn 355397155, zp 22741992, z, zp 16136794, z, zp 18930200, z, zp 22026800, z, zp 17898804, z, zp 16924000, z, zp 4481800, z, zn 81781894, zp 11594583, z, zp 14944000, z, zp 14576400, z, zp 16054000, z, zp 3455950, z, zn 78526599, zp 32108000, z, zp 6913600, z, zp 14662700, z, z, zp 29325400, z, zp 404733400] [zp 250603, zn 250565, zp 4307, zn 9, zn 570, zp 1137625, z, z, z, zp 305199, zn 1, zn 142, zp 266870, z, zp 45709, z, z, z, zp 216568, z, zp 24191, z, z, zp 254677, z, zp 29648, z, zp 3661, z, z, z, zp 254057, z, zp 255877, z, zp 38623, zn 2, zn 189, zp 27171, z, zp 242979, z, zp 8713, z, zp 14170, z, z, z, zp 295616, z, zn 178407, z, zn 29381, z, zp 5542, zp 10, zp 571, zn 1279600, z, zp 142395, z, zp 4894, z, zp 8957, z, zp 4774],
      z2 := compactPDWitness 3 (zp 1) [zp 3400, z, z, zp 9741600, z, zp 1839400] [zp 47, z, zp 3121, z, z, zp 1356],
      z3 := compactPDWitness 2 (zp 1) [zp 3400, z, zp 3400] [zp 47, z, zp 47],
      mu := [z, z, zp 1200],
      nu := [zp 17035200, zp 236678400, z, zp 108415600, z, z, zp 30389400, z, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 927134400, zn 1009787155, zn 235199, z, zp 91600, z, zp 107049600, z, zp 991780800, z, zp 646660800, zp 1099865600, zp 667200, z, z, z, zn 116484799, z, zn 1079825599, z, zn 704785139, zp 642459168, z, zp 153270792, z, zp 173651200, z, zp 625260800, z, zn 710645879, zp 1095351168, z, zp 784182976, z, zp 334169600, z, zp 1908788800, z, zp 36593973, z, zp 41446400, z, zp 149331200, z, zn 169442909, zp 561513132, z, zp 238238400, z, zp 1367483200, z, zp 59340000, z, zp 283621200, z, zn 117407999, zp 118680000, z, zp 567256000, z, zp 1670029600, z, z, zp 3340059200, z, zp 1236814400] [zp 487180, zn 530615, zp 3120, zn 123, zp 33728, zp 404141, z, z, z, zp 529535, zp 48, zp 8187, zp 96405, z, zp 2200, z, z, z, zp 379108, z, zp 4749, zp 56252, zp 8963, zp 109267, z, zp 125, z, zp 2199, z, z, z, zp 161552, z, zn 54009, z, zp 36929, zp 521154, zp 31295, zp 393615, z, zp 484, z, zp 659, z, zp 3310, z, z, z, zp 922790, z, zp 50322, z, zn 30951, z, zp 4581, zp 339803, zn 38461, zn 446839, z, zn 570, z, zn 537, z, zn 883, z, zp 3114],
      z2 := compactPDWitness 3 (zp 1) [zp 72000, zn 817599, z, zp 14688000, z, zp 74660800] [zp 251, zn 3263, zp 2007, z, z, zp 8640],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 470400],
      nu := [zp 776844800, zp 455644800, zp 1459926400, z, z, z, z, zp 478867200, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 974632000, zn 1029127485, zn 1218399, z, zp 258600, z, zp 74864000, z, zp 868417600, z, zp 578417600, zp 1086777600, zp 3296000, z, z, z, zn 78547199, z, zn 916044799, z, zn 613005925, zp 608285808, z, zp 142817052, z, zp 186358400, z, zp 601081600, z, zn 532654595, zp 1037087808, z, zp 740475856, z, zp 323644800, z, zp 1695297600, z, zp 34458138, z, zp 44307200, z, zp 146310400, z, zn 122596928, zp 528739992, z, zp 230795200, z, zp 1210708800, z, zp 63220800, z, zp 253953200, z, zn 117407999, zp 126441600, z, zp 507920000, z, zp 1394476000, z, z, zp 2788952000, z, zp 813619200] [zp 499503, zn 527436, zp 4754, zn 623, zp 108201, zp 379488, z, z, z, zp 515259, zp 133, zp 14703, zp 92151, z, zp 10529, z, z, z, zp 367896, z, zp 2768, zp 38368, zp 27110, zp 118050, z, zp 5748, z, zp 2522, z, z, z, zp 160799, z, zn 26610, z, zp 76173, zp 445072, zp 50507, zp 391817, z, zp 51983, z, zp 5310, z, zp 9603, z, z, z, zp 842287, z, zp 24380, z, zn 62520, z, zp 4335, zp 296444, zn 120669, zn 324431, z, zp 23457, z, zp 1984, z, zp 4547, z, zp 3600],
      z2 := compactPDWitness 3 (zp 1) [zp 833600, zn 3859199, z, zp 18508800, z, zp 74680000] [zp 908, zn 4251, zp 650, z, z, zp 8641],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 2436800],
      nu := [zp 776844800, zp 455644800, zp 1459926400, z, z, z, z, zp 552620800, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 1727123200, zn 2217293927, zp 1624000, z, zn 608399, z, zp 379718400, z, zp 600806400, z, zp 1484182400, zp 2846752000, zn 5705599, z, z, z, zn 490374399, z, zn 775215999, z, zn 1904558279, zp 1549380192, z, zp 368777048, z, zp 1219484800, z, zp 1655427200, z, zn 482080687, zp 2657874816, z, zp 1902924512, z, zp 2353641600, z, zp 3240883200, z, zp 88251487, z, zp 289939200, z, zp 393651200, z, zn 116752939, zp 1362514284, z, zp 1684969600, z, zp 2320550400, z, zp 1042870400, z, zp 1434274400, z, zn 53817599, zp 2085740800, z, zp 2868576000, z, zp 1976646400, z, z, zp 3953292800, z, zp 1429539200] [zp 664935, zn 853657, zp 5673, zp 625, zn 163396, zp 608225, z, z, z, zp 824871, zn 233, zn 35248, zp 145748, z, zp 10140, z, z, z, zp 590576, z, zp 4374, zp 146192, zn 130149, zp 478163, z, zn 1987, z, zp 3960, z, z, z, zp 730457, z, zn 8679, z, zp 17396, zp 231310, zn 175467, zp 649388, z, zn 296, z, zp 2008, z, zp 3885, z, z, z, zp 1005814, z, zp 11776, z, zn 14128, z, zp 6229, zp 571410, zp 39089, zn 192991, z, zn 24538, z, zp 1985, z, zp 378, z, zp 8230],
      z2 := compactPDWitness 3 (zp 1) [zp 1270400, zp 6720000, z, zp 37136000, z, zp 180963200] [zp 1119, zp 6006, zp 1024, z, z, zp 13452],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3247999],
      nu := [zp 1885017600, zp 1098851200, zp 2987542400, z, z, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 784921600, zn 942190973, zn 601599, z, zp 222400, z, zp 149564800, z, zp 307766400, z, zp 573748800, zp 1131038400, zp 1840000, z, z, z, zn 178684799, z, zn 368031999, z, zn 689001965, zp 733483176, z, zp 174514794, z, zp 560649600, z, zp 925758400, z, zn 178635539, zp 1258249248, z, zp 898382136, z, zp 1071944000, z, zp 1801136000, z, zp 41550311, z, zp 133467200, z, zp 220414400, z, zn 42237092, zp 641495052, z, zp 765236800, z, zp 1286164800, z, zp 457259200, z, zp 766614800, z, zn 26908799, zp 914518400, z, zp 1533243200, z, zp 1289780800, z, z, zp 2579561600, z, zp 462723200] [zp 448261, zn 538081, zp 3393, zn 343, zp 84329, zp 425039, z, z, z, zp 567547, zp 127, zp 20139, zp 101114, z, zp 2202, z, z, z, zp 405228, z, zp 3284, zp 85416, zp 64073, zp 325035, z, zp 306, z, zp 2644, z, z, z, zp 483515, z, zn 10136, z, zp 14984, zp 175764, zp 105894, zp 536715, z, zp 708, z, zp 1530, z, zp 3034, z, z, z, zp 812428, z, zp 12132, z, zn 12549, z, zp 4693, zp 327666, zn 21658, zn 103029, z, zn 148, z, zn 166, z, zn 131, z, zp 2371],
      z2 := compactPDWitness 3 (zp 1) [zp 304000, zn 2212799, z, zp 17712000, z, zp 90609600] [zp 543, zn 4077, zp 1038, z, z, zp 9518],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 1203200],
      nu := [zp 942508800, zp 549425600, zp 1493771200, z, z, z, z, z, z] } }
]
private theorem upperMid3D_batch2_valid : checkTransverseCellBatch upperMid3DSpec upperMid3D_batch2 = true := rfl

private def upperMid3D_batch3 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 2756880000, zn 3330025663, zn 831999, z, zp 310400, z, zp 714112000, z, zp 1445478400, z, zp 2137024000, zp 4022460800, zp 2563200, z, z, z, zn 861558399, z, zn 1744463999, z, zn 2582835039, zp 1183515648, z, zp 282339712, z, zp 782665600, z, zp 1180950400, z, zn 1123111807, zp 2108931360, z, zp 1509792920, z, zp 1715497600, z, zp 2854678400, z, zp 67412128, z, zp 186854400, z, zp 282006400, z, zn 267550079, zp 1081107765, z, zp 1226883200, z, zp 2045008000, z, zp 702923200, z, zp 1155936800, z, zn 188969599, zp 1405846400, z, zp 2311900800, z, zp 1937273600, z, z, zp 3874547200, z, zp 2721238400] [zp 840093, zn 1014751, zp 4810, zn 253, zp 82930, zp 544149, z, z, z, zp 734767, zp 95, zp 19954, zp 129788, z, zp 3117, z, z, z, zp 526027, z, zp 7392, zp 217610, zp 54317, zp 360036, z, zp 589, z, zp 3632, z, z, z, zp 597697, z, zn 43608, z, zp 27371, zp 440478, zp 81728, zp 543339, z, zp 668, z, zp 1751, z, zp 4061, z, z, z, zp 994598, z, zp 45512, z, zn 23260, z, zp 6394, zp 651211, zn 80600, zn 515790, z, zn 759, z, zn 1229, z, zn 1115, z, zp 3976],
      z2 := compactPDWitness 3 (zp 1) [zp 406400, zn 3081599, z, zp 27078400, z, zp 143811200] [zp 622, zn 4952, zp 1591, z, z, zp 11991],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 1664000],
      nu := [zp 1495696000, zp 839372800, zp 3872755200, z, z, z, z, zp 227907200, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 1336644800, zn 1504949831, zn 1687999, z, zp 338000, z, zp 189819200, z, zp 687064000, z, zp 831529600, zp 1694657600, zp 5073600, z, z, z, zn 212372799, z, zn 771174399, z, zn 939108567, zp 560281344, z, zp 131138336, z, zp 284515200, z, zp 573238400, z, zn 421175231, zp 998377080, z, zp 712829210, z, zp 576432000, z, zp 1371870400, z, zp 31738784, z, zp 67428800, z, zp 136892800, z, zn 96790175, zp 509004045, z, zp 411204800, z, zp 979844800, z, zp 172235200, z, zp 391043600, z, zn 94484799, zp 344470400, z, zp 782100800, z, zp 946879200, z, z, zp 1893758400, z, zp 834144000] [zp 584960, zn 658620, zp 6976, zn 738, zp 116446, zp 360374, z, z, z, zp 505551, zp 148, zp 13966, zp 88645, z, zp 8360, z, z, z, zp 360961, z, zp 3161, zp 83072, zp 49511, zp 186284, z, zp 5375, z, zp 2656, z, z, z, zp 291892, z, zn 29512, z, zp 45934, zp 300684, zp 88340, zp 379285, z, zp 17319, z, zp 2741, z, zp 4433, z, z, z, zp 694685, z, zp 27298, z, zn 38090, z, zp 4115, zp 363908, zn 105315, zn 264414, z, zp 9297, z, zp 772, z, zp 1758, z, zp 3580],
      z2 := compactPDWitness 3 (zp 1) [zp 1934400, zn 5833599, z, zp 17864000, z, zp 71907200] [zp 1387, zn 4203, zp 421, z, z, zp 8479],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 3376000],
      nu := [zp 747848000, zp 419686400, zp 1936377600, z, z, z, z, zp 91908800, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 420275200, zn 420215519, zp 25600, z, zp 6400, z, z, z, zp 3200, z, zn 47999, zp 420265600, z, z, z, z, zp 6400, z, zn 3199, z, z, zp 5391727200, z, zp 1286677400, z, zp 874867200, z, z, z, zn 10215103391, zp 42593280, z, zp 30439360, z, zp 109891200, z, zp 35200, z, zp 307108575, z, zp 208780800, z, z, z, zn 2437748999, zp 21834720, z, zp 78633600, z, zp 25600, z, zp 142011200, z, zn 799, z, zn 1657526399, zp 284022400, z, zp 25600, z, zp 54400, z, z, zp 108800, z, zp 19353667200] [zp 328003, zn 327969, zp 4352, zp 20, zp 1506, zp 1174851, z, z, z, zp 104400, zp 5, zp 376, zp 280366, z, zp 3120, z, z, z, zp 74641, z, zp 3724, z, zp 376, zp 190633, z, zp 205, z, zp 3026, z, z, z, zp 269466, z, zp 4584, z, zp 8506, zp 2, z, z, z, z, z, zn 67, z, zp 3057, z, z, z, zp 86, z, zp 30, z, zn 1979, z, zp 4398, zn 36, zn 2822, zn 2225866, z, zn 1389, z, zn 559, z, zn 11, z, zp 6415],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 122508800, z, zp 3011200] [zp 188, z, zp 11068, z, z, zp 1730],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 51199],
      nu := [zp 30208000, zp 3823920000, z, z, z, z, zp 495520000, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 158481600, zn 158454479, z, z, z, z, z, z, zp 1600, z, z, zp 158480000, z, z, z, z, z, z, zn 1599, z, z, zp 2552466600, z, zp 590523050, z, zp 566814400, z, zp 526400, z, zn 3733144951, zp 20163840, z, zp 14319680, z, zp 70504000, z, zp 504000, z, zp 144591975, z, zp 131531200, z, zp 1347200, z, zn 858697549, zp 10280160, z, zp 50728000, z, zp 192000, z, zp 125917600, z, zp 178000, z, zn 828763199, zp 251835200, z, zp 369600, z, zp 216000, z, z, zp 432000, z, zp 5463182400] [zp 201417, zn 201394, zp 2960, z, z, zp 808350, z, z, z, zp 71830, z, z, zp 187015, z, zp 45149, z, z, z, zp 51035, z, zp 4982, z, z, zp 179507, z, zp 2245, z, zp 2170, z, z, z, zp 251273, z, zp 32659, z, zp 16204, zp 2, z, zp 167, z, zp 6948, z, zp 19, z, zp 2152, z, z, z, zp 1796, z, zn 8534, z, zn 4812, z, zp 3000, z, z, zn 1182266, z, zp 28255, z, zn 694, z, zp 363, z, zp 4241],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, z, z, zp 95187200, z, zp 1606400] [zp 133, z, zp 9756, z, z, zp 1264],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, z],
      nu := [zp 15104000, zp 1911960000, z, z, zp 185552000, z, zp 319366400, z, z] } }
]
private theorem upperMid3D_batch3_valid : checkTransverseCellBatch upperMid3DSpec upperMid3D_batch3 = true := rfl

def upperMid3DCerts : List CellPairCert := upperMid3D_batch0 ++ upperMid3D_batch1 ++ upperMid3D_batch2 ++ upperMid3D_batch3

theorem upperMid3DCerts_valid : checkTransverseCellBatch upperMid3DSpec upperMid3DCerts = true :=
  (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append upperMid3D_batch0_valid upperMid3D_batch1_valid) upperMid3D_batch2_valid) upperMid3D_batch3_valid)

def upperMid3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.splitP (qint (zp 2)) (.splitM (qmk (zp 1) 2) (.leaf 1) (.splitC (qmk (zp 1) 2) (.splitP (qint (zp 1)) (.leaf 2) (.splitM (qmk (zp 3) 4) (.leaf 3) (.splitP (qmk (zp 3) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 7) 8) (.leaf 4) (.leaf 5)) (.leaf 6)) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 7) 8) (.leaf 7) (.splitP (qmk (zp 7) 4) (.leaf 8) (.leaf 9))) (.leaf 10))))) (.splitP (qint (zp 1)) (.leaf 11) (.leaf 12)))) (.leaf 13)) (.leaf 0))

theorem upperMid3D_spec_ok : checkIntervalSpecB upperMid3DSpec = true := rfl
theorem upperMid3D_cover_ok : checkCoverTreeB (upperMid3DCerts.map CellPairCert.cell) fullParameterDomainBox upperMid3DTree = true := rfl

theorem upperMid3D_excludes_all_cells {x : ℝ}
    (hxLo : ((upperMid3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((upperMid3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified upperMid3DSpec upperMid3DCerts x :=
  certified_transverse_interval_of_batch upperMid3D_spec_ok upperMid3D_cover_ok upperMid3DCerts_valid hxLo hxHi

def preBall3DSpec : IntervalSpec :=
  { xLo := qmk (zp 43) 25, xHi := qmk (zp 19) 10,
    tLo := qmk (zp 467) 200, tHi := qmk (zp 9) 4,
    beta := qmk (zp 3) 2,
    alpha := (qint (zp 1), qmk (zp 1) 2),
    gamma := (qint (zp 1), qmk (zp 1) 2) }

private def preBall3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 188464800, zn 188451799, zn 399, z, zn 199, z, zn 1599, z, zp 1600, z, zp 800, zp 188465600, z, z, z, z, zp 1600, z, zn 1599, z, z, zp 647326656, z, zp 283607728, z, zp 87583200, z, zp 23391200, z, zn 1205300111, zp 3558576, z, zp 1600488, z, zp 5120000, z, zp 7409600, z, zp 133735889, z, zp 41237600, z, zp 634400, z, zn 570959399, zp 806344, z, zp 3437600, z, zp 2709600, z, zp 12730800, z, zp 254600, z, zn 176059199, zp 25461600, z, zp 516000, z, zp 10623600, z, z, zp 21247200, z, zp 2438550400] [zp 219649, zn 219638, zp 2130, z, zn 47, zp 407080, z, z, z, zp 30163, z, zn 23, zp 178352, z, zp 49253, z, z, z, zp 13583, z, zp 4555, zn 1, z, zp 55078, z, zp 14893, z, zp 1584, z, z, z, zp 43454, z, zp 63613, z, zp 24128, zp 2, z, zp 14710, z, zn 49969, z, zn 526, z, zp 2195, z, z, z, zp 62886, z, zn 35245, z, zn 14854, z, zp 4527, zp 1, zp 96, zn 757974, z, zn 222917, z, zn 2094, z, zp 4325, z, zp 5091],
      z2 := compactPDWitness 3 (zp 1) [zp 13600, z, z, zp 80111200, z, zp 357600] [zp 94, z, zp 8950, z, z, zp 594],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zp 800],
      nu := [zp 2665600, zp 899064800, z, zp 2283837600, z, zp 272316000, z, z] },
    hi := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 33253440, zn 33250791, z, z, z, z, z, z, z, z, z, zp 33253440, z, z, z, z, z, z, z, z, z, zp 161831664, z, zp 75083192, z, zp 25916800, z, z, z, zn 219868287, zp 666400, z, zp 312560, z, zp 2345760, z, zp 2080, z, zp 34838761, z, zp 12024480, z, z, z, zn 102011479, zp 149940, z, zp 1105600, z, zp 480, z, zp 4153280, z, zn 39, z, zn 35211839, zp 8306560, z, zp 1280, z, zp 2720, z, z, zp 5440, z, zp 298725920] [zp 369056, zn 369036, zp 3763, z, z, zp 814161, z, z, z, zp 52209, z, z, zp 377739, z, zp 2969, z, z, z, zp 24521, z, zp 3015, z, z, zp 130386, z, zp 124, z, zp 2749, z, z, z, zp 184033, z, zp 5236, z, zp 11151, z, z, z, z, z, z, zn 59, z, zp 2715, z, z, z, zp 163, z, zn 674, z, zn 1905, z, zp 3795, z, z, zn 1106144, z, zn 1541, z, zn 628, z, zn 13, z, zp 4256],
      z2 := compactPDWitness 3 (zp 1) [zp 2720, z, z, zp 11665280, z, zp 41280] [zp 42, z, zp 3415, z, z, zp 201],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, z],
      nu := [zp 533120, zp 179812960, z, zp 408045920, z, zp 67274080, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 388255200, zn 716056572, zp 400, z, zn 599, z, zn 11999, z, zp 19200, z, zp 601671200, zp 1320680800, zn 2399, z, z, z, zp 21600, z, zn 35999, z, zn 1109695913, zp 89712, z, zp 22856, z, zp 57600, z, zp 33600, z, zn 66383, zp 74760, z, zp 14580, z, zp 77600, z, zp 48000, z, zp 20328, z, zp 17600, z, zp 9600, z, zn 20663, zp 16940, z, zp 18400, z, zp 12000, z, zp 56800, z, zp 25000, z, zn 69599, zp 113600, z, zp 56800, z, zp 28000, z, z, zp 56000, z, zp 932501600] [zp 315265, zn 581447, zp 3300, z, zn 128, zp 4669, z, z, z, zp 4242, z, zn 85, zp 1251, z, zp 1576, z, z, z, zp 880, z, zp 1554, zn 9, zn 40, zp 3157, z, zp 351, z, zp 1817, z, z, z, zp 4684, z, zp 379, z, zp 2420, zp 16, zn 45, zp 1841, z, zp 96, z, zp 304, z, zp 1590, z, z, z, zp 2897, z, zp 336, z, zp 349, z, zp 2136, zp 488566, zn 1921, zn 3726, z, zn 352, z, zn 686, z, zn 377, z, zp 2095],
      z2 := compactPDWitness 3 (zp 1) [zp 13600, zp 3200, z, zp 44000, z, zp 45600] [zp 95, zp 34, zp 195, z, z, zp 202],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zn 799],
      nu := [zp 56000, zp 67200, zp 3608767200, z, z, z, zp 976788000, z, z] },
    hi := {
      certScale := zp 1342177280,
      z1 := compactPDWitness 11 (zp 64) [zp 98400000, zn 112776114, zp 80, z, zp 120, z, zn 13039, z, zp 3440, z, zp 55101680, zp 129255760, zp 560, z, z, z, zp 14880, z, zn 3759, z, zn 63153425, zp 8400, z, zp 1720, z, zn 399, z, zp 2480, z, zn 5483, zp 7000, z, zp 1140, z, zp 800, z, zp 4160, z, zp 1890, z, zn 79, z, zp 560, z, zn 1175, zp 1575, z, zp 240, z, zp 800, z, zp 1360, z, zn 139, z, zn 6959, zp 2720, z, zp 400, z, zp 2200, z, z, zp 4400, z, zp 30861920] [zp 634858, zn 727612, zp 2964, zp 1, zp 901, zp 5633, z, z, z, zp 5178, zp 1, zp 190, zp 1220, z, zp 2086, z, z, z, zp 902, z, zp 1942, zn 83, zn 89, zn 275, z, zp 13, z, zp 1901, z, z, z, zp 633, z, zp 212, z, zp 2972, zp 22, zp 252, zp 1763, z, zp 45, z, zn 32, z, zp 1993, z, z, z, zp 3291, z, zp 159, z, zn 160, z, zp 2297, zp 355507, zn 1614, zn 3761, z, zn 92, z, zp 114, z, zn 422, z, zp 2511],
      z2 := compactPDWitness 3 (zp 1) [zp 1440, zn 639, z, zp 4960, z, zp 4720] [zp 31, zn 19, zp 64, z, z, zp 65],
      z3 := compactPDWitness 2 (zp 1) [zp 1360, z, zp 1360] [zp 30, z, zp 30],
      mu := [z, z, zn 159],
      nu := [zp 5600, zp 6720, zp 360876720, z, z, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 800,
    lo := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 143241600, zn 155781399, zp 250400, z, zn 501999, z, zp 26446400, z, zp 89926400, z, zp 92571200, zp 169452800, zn 1421599, z, z, z, zn 29343199, z, zn 99477599, z, zn 100554959, zp 354004620, z, zp 168491910, z, zp 178562400, z, zp 514394400, z, zn 39847829, zp 958483008, z, zp 456236304, z, zp 426340000, z, zp 1241019200, z, zp 80214530, z, zp 84877600, z, zp 244451200, z, zn 19368794, zp 217184352, z, zp 202941600, z, zp 590730400, z, zp 94922000, z, zp 275932200, z, zn 3083999, zp 189844000, z, zp 551871200, z, zp 803498400, z, z, zp 1606996800, z, zp 64366400] [zp 191491, zn 208260, zp 2476, zp 335, zn 118805, zp 276603, z, z, z, zp 495349, zn 670, zn 56438, zp 131701, z, zp 1669, z, z, z, zp 235786, z, zp 1685, zp 35356, zn 60028, zp 139436, z, zp 341, z, zp 1702, z, z, z, zp 220336, z, zp 534, z, zp 7127, zp 120221, zn 173223, zp 401531, z, zp 895, z, zp 889, z, zp 2403, z, z, z, zp 641368, z, zp 692, z, zn 5277, z, zp 2959, zp 123757, zp 12754, zn 31550, z, zn 103, z, zp 32, z, zp 68, z, zp 1669],
      z2 := compactPDWitness 3 (zp 1) [zp 260000, zp 2048800, z, zp 17020800, z, zp 46010400] [zp 505, zp 4054, zp 761, z, z, zp 6783],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zn 500799],
      nu := [zp 717964800, zp 265172000, zp 654016000, z, zp 85605600, z, z, z, z] },
    hi := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 14384000, zn 16080551, zn 25439, z, zp 30640, z, zp 2802080, z, zp 10243520, z, zp 10231840, zp 17983200, zp 100800, z, z, z, zn 3088319, z, zn 11328319, z, zn 11445279, zp 66293000, z, zp 31441940, z, zp 41192640, z, zp 114998560, z, zn 4218499, zp 179491200, z, zp 85136480, z, zp 96835040, z, zp 272484640, z, zp 14915925, z, zp 19546400, z, zp 54575200, z, zn 1970469, zp 40385520, z, zp 45928480, z, zp 129250080, z, zp 26151920, z, zp 73475720, z, zn 616799, zp 52303840, z, zp 146952800, z, zp 206858160, z, z, zp 413716320, z, zp 7548320] [zp 242720, zn 271364, zp 4036, zn 428, zp 73427, zp 515888, z, z, z, zp 857434, zp 517, zp 34762, zp 244692, z, zp 2989, z, z, z, zp 406701, z, zp 3126, zp 47286, zp 45109, zp 320676, z, zp 832, z, zp 3136, z, z, z, zp 462585, z, zn 3485, z, zp 15342, zp 172863, zp 125941, zp 895273, z, zp 2078, z, zp 2208, z, zp 4655, z, z, z, zp 1301672, z, zp 5497, z, zn 12819, z, zp 5856, zp 172666, zn 5998, zn 32495, z, zn 78, z, zp 85, z, zp 155, z, zp 2933],
      z2 := compactPDWitness 3 (zp 1) [zp 8800, zn 144159, z, zp 3409120, z, zp 9218240] [zp 90, zn 1604, zp 912, z, z, zp 3036],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zp 50880],
      nu := [zp 143592960, zp 53034400, zp 130803200, z, zp 10680160, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 1600,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 1) [zp 27200, zn 264, zp 1600, z, zn 799, z, zp 1600, z, zp 3200, z, zp 3200, zp 28800, zn 4799, z, z, z, zn 4799, z, zn 4799, z, zn 2121, zp 211464, z, zp 57732, z, zp 123200, z, zp 32000, z, zn 189323, zp 151656, z, zp 30228, z, zp 144000, z, zp 75200, z, zp 47916, z, zp 36800, z, zp 3200, z, zn 73061, zp 34364, z, zp 33600, z, zp 19200, z, zp 108800, z, zp 23600, z, zn 119999, zp 217600, z, zp 60800, z, zp 48800, z, z, zp 97600, z, zp 284800] [zp 135, zn 1, zp 141, zp 12, zn 33, zp 449, z, z, z, zp 378, zn 5, z, zp 129, z, zp 149, z, z, z, zp 80, z, zp 138, zp 12, zn 33, zp 272, z, zp 12, z, zp 157, z, z, z, zp 381, z, zp 22, z, zp 251, zp 24, zn 33, zp 68, z, zn 35, z, zp 26, z, zp 177, z, z, z, zp 199, z, zp 24, z, zn 61, z, zp 211, zp 24, zn 14, zn 423, z, zn 122, z, zn 25, z, zp 136, z, zp 248],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zp 6400, z, zp 96000, z, zp 91200] [zp 134, zp 48, zp 291, z, z, zp 286],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 3199],
      nu := [zp 113600, zp 158400, zp 4795211200, z, z, z, zp 8002142400, z, zp 1474523200] },
    hi := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 16) [zp 44621760, zn 55774218, zn 239, z, zp 200, z, zn 9439, z, zp 10880, z, zp 33464480, zp 69720480, zp 1280, z, z, z, zp 12160, z, zn 12959, z, zn 41831617, zp 19800, z, zp 5500, z, zp 6080, z, zp 10240, z, zn 13715, zp 14200, z, zp 2380, z, zp 8480, z, zp 12800, z, zp 4455, z, zp 1920, z, zp 3360, z, zn 4157, zp 3195, z, zp 1760, z, zp 2720, z, zp 4880, z, zp 3720, z, zn 11999, zp 9760, z, zp 8800, z, zp 8880, z, z, zp 17760, z, zp 25112000] [zp 106878, zn 133592, zp 1041, zn 0, zp 241, zp 2189, z, z, z, zp 1848, z, zp 61, zp 636, z, zp 715, z, z, z, zp 330, z, zp 700, zn 22, zp 89, zp 701, z, zp 55, z, zp 725, z, z, z, zp 1175, z, zp 90, z, zp 944, zp 26, zp 157, zp 1180, z, zp 139, z, zp 143, z, zp 772, z, z, z, zp 1773, z, zp 160, z, zp 165, z, zp 1063, zp 80156, zn 601, zn 1516, z, zn 139, z, zn 185, z, zn 204, z, zp 862],
      z2 := compactPDWitness 3 (zp 1) [zp 3200, zn 1599, z, zp 8800, z, zp 9440] [zp 47, zn 33, zp 82, z, z, zp 92],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zp 480],
      nu := [zp 11360, zp 15840, zp 479521120, z, z, z, zp 637707840, z, zp 252960] } }
]
private theorem preBall3D_batch0_valid : checkTransverseCellBatch preBall3DSpec preBall3D_batch0 = true := rfl

private def preBall3D_batch1 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 6400,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 112630400, zn 124469408, zp 1600, z, zp 800, z, zn 217599, z, zp 422400, z, zp 53104000, zp 137676800, zn 6399, z, z, z, zp 240000, z, zn 470399, z, zn 58713513, zp 388752, z, zp 98376, z, zp 89600, z, zp 265600, z, zn 241267, zp 375936, z, zp 99968, z, zp 156800, z, zp 390400, z, zp 88088, z, zp 28800, z, zp 80000, z, zn 89529, zp 85184, z, zp 51200, z, zp 121600, z, zp 78400, z, zp 71200, z, zn 172799, zp 156800, z, zp 169600, z, zp 268800, z, z, zp 537600, z, zp 25337600] [zp 10612, zn 11728, zp 290, z, zn 15, zp 609, z, z, z, zp 598, z, zp 3, zp 162, z, zp 210, z, z, z, zp 167, z, zp 198, zn 20, zn 1, zp 147, z, zp 24, z, zp 194, z, z, z, zp 262, z, zp 37, z, zp 262, zp 40, zn 11, zp 436, z, zp 45, z, zp 35, z, zp 236, z, z, z, zp 653, z, zp 63, z, zn 14, z, zp 299, zp 5004, zn 62, zn 398, z, zn 119, z, zn 44, z, zn 79, z, zp 302],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 6400, z, zp 192000, z, zp 176000] [zp 188, zp 34, zp 415, z, z, zp 396],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 281600, zp 291200, zp 8347388800, z, zp 89600, z, zp 17859536000, z, zp 1165984000] },
    hi := {
      certScale := zp 5368709120,
      z1 := compactPDWitness 11 (zp 1) [zp 9600, zn 4602, zp 160, z, zn 239, z, zn 639, z, zp 6400, z, zp 4480, zp 10880, zn 639, z, z, z, zp 320, z, zn 7359, z, zn 4945, zp 36400, z, zp 9400, z, zp 24640, z, zp 10560, z, zn 20515, zp 35200, z, zp 8640, z, zp 32000, z, zp 25600, z, zp 8190, z, zp 7360, z, zp 2880, z, zn 6369, zp 7920, z, zp 8960, z, zp 7680, z, zp 25120, z, zp 7120, z, zn 17279, zp 50240, z, zp 16960, z, zp 18240, z, z, zp 36480, z, zp 24320] [zp 88, zn 51, zp 80, zp 2, zn 6, zp 186, z, z, z, zp 183, zn 2, zn 1, zp 51, z, zp 62, z, z, z, zp 47, z, zp 62, zn 6, zn 0, zp 133, z, zp 10, z, zp 75, z, z, z, zp 175, z, zp 11, z, zp 133, zp 72, zn 44, zp 54, z, zp 4, z, zp 5, z, zp 79, z, z, z, zp 140, z, zp 17, z, zn 57, z, zp 107, zp 51, zn 28, zn 111, z, zn 9, z, zn 26, z, zp 16, z, zp 74],
      z2 := compactPDWitness 3 (zp 1) [zp 5440, zp 960, z, zp 17600, z, zp 17920] [zp 60, zp 16, zp 124, z, z, zp 127],
      z3 := compactPDWitness 2 (zp 1) [zp 5440, z, zp 5440] [zp 59, z, zp 59],
      mu := [z, z, zn 319],
      nu := [zp 28160, zp 29120, zp 834738880, z, z, z, zp 1695568640, z, zp 73029760] } },
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 1600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 103715200, zn 105791144, zp 696000, z, zn 957599, z, zn 1513599, z, zp 354816000, z, zp 199283200, zp 108032000, zn 2809599, z, z, z, zp 1452800, z, zn 366527999, z, zn 202850861, zp 1033379712, z, zp 491550656, z, zp 47491200, z, zp 1939747200, z, zn 400888671, zp 3093453456, z, zp 1472465928, z, zp 93520000, z, zp 5543062400, z, zp 234155328, z, zp 22646400, z, zp 912793600, z, zn 196509679, zp 700951064, z, zp 44521600, z, zp 2638508800, z, zp 2264000, z, zp 83108000, z, zn 21859199, zp 4528000, z, zp 166243200, z, zp 4966878400, z, z, zp 9933756800, z, zp 582956800] [zp 162931, zn 166220, zp 4703, zp 1094, zn 114294, zp 501474, z, z, z, zp 889899, zn 1504, zn 53182, zp 238816, z, zp 8676, z, z, z, zp 423589, z, zp 3340, zn 2377, zn 4973, zp 23116, z, zp 1037, z, zp 3024, z, z, z, zp 26903, z, zp 487, z, zp 20749, zp 557494, zn 247520, zp 932601, z, zn 157936, z, zn 7749, z, zp 68564, z, z, z, zp 1594591, z, zp 2127, z, zn 16500, z, zp 6385, zp 313118, zp 24860, zn 199667, z, zn 95571, z, zn 4314, z, zp 39026, z, zp 5348],
      z2 := compactPDWitness 3 (zp 1) [zp 390400, zp 4115200, z, zp 50278400, z, zp 148521600] [zp 610, zp 6749, zp 2170, z, z, zp 12186],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 1391999],
      nu := [zp 2317193600, zp 774067200, zp 2638710400, z, zp 404089600, z, zp 3200, z, z] },
    hi := {
      certScale := zp 5368709120,
      z1 := compactPDWitness 11 (zp 64) [zp 3159040, zn 3349042, zp 64160, z, zn 80559, z, zp 236480, z, zp 19782080, z, zp 10930880, zp 3562240, zn 248639, z, z, z, zn 267199, z, zn 21368639, z, zn 11544357, zp 96758400, z, zp 45885440, z, zp 8484480, z, zp 193819200, z, zn 34076943, zp 289649200, z, zp 137385560, z, zp 19723200, z, zp 543903360, z, zp 21770640, z, zp 4015680, z, zp 91227840, z, zn 16546639, zp 65171070, z, zp 9349440, z, zp 257992640, z, zp 766240, z, zp 18435760, z, zn 2185919, zp 1532480, z, zp 36874240, z, zp 510755200, z, z, zp 1021510400, z, zp 50053120] [zp 113719, zn 120627, zp 5703, zp 2311, zn 129698, zp 616026, z, z, z, zp 1089218, zn 2901, zn 61374, zp 292184, z, zp 4253, z, z, z, zp 516638, z, zp 4316, zp 8518, zn 11745, zp 53909, z, zp 158, z, zp 3798, z, z, z, zp 74169, z, zn 5379, z, zp 27197, zp 712522, zn 276365, zp 1227858, z, zp 3205, z, zp 1215, z, zp 18240, z, z, z, zp 2045347, z, zp 7960, z, zn 22856, z, zp 8425, zp 393714, zp 36326, zn 220408, z, zn 718, z, zp 462, z, zp 7771, z, zp 6194],
      z2 := compactPDWitness 3 (zp 1) [zp 31680, zp 361280, z, zp 4987520, z, zp 14878080] [zp 173, zp 2094, zp 775, z, z, zp 3857],
      z3 := compactPDWitness 2 (zp 1) [zp 5440, z, zp 5440] [zp 59, z, zp 59],
      mu := [z, z, zn 128319],
      nu := [zp 231719360, zp 77406720, zp 263871040, z, zp 1544320, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 1600,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 854620800, zn 909735055, zp 626400, z, zn 645199, z, zp 117432000, z, zp 695636800, z, zp 543436800, zp 968484800, zn 2439999, z, z, z, zn 125625599, z, zn 743423999, z, zn 577935295, zp 545476728, z, zp 258304764, z, zp 167064000, z, zp 766476800, z, zn 322085813, zp 1389235176, z, zp 661263988, z, zp 431099200, z, zp 2141347200, z, zp 123600532, z, zp 78385600, z, zp 358870400, z, zn 157054394, zp 314789244, z, zp 205182400, z, zp 1019300800, z, zp 67568800, z, zp 331679600, z, zn 22158399, zp 135137600, z, zp 663372800, z, zp 1650845600, z, z, zp 3301691200, z, zp 548609600] [zp 467740, zn 497909, zp 3975, zp 343, zn 114205, zp 355804, z, z, z, zp 596357, zn 352, zn 44235, zp 171651, z, zp 14778, z, z, z, zp 283863, z, zp 2377, zp 64272, zn 39874, zp 107341, z, zn 6745, z, zp 2600, z, z, z, zp 185059, z, zn 1986, z, zp 18494, zp 380731, zn 187930, zp 490789, z, zn 37380, z, zp 4588, z, zp 6930, z, z, z, zp 919222, z, zp 3366, z, zn 15164, z, zp 4406, zp 297430, zp 35667, zn 220577, z, zn 44707, z, zp 3352, z, zp 4730, z, zp 4240],
      z2 := compactPDWitness 3 (zp 1) [zp 427200, zp 3398400, z, zp 28867200, z, zp 66707200] [zp 646, zp 5257, zp 1103, z, z, zp 8167],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 1252799],
      nu := [zp 1040625600, zp 408596800, zp 1589094400, z, z, z, z, zp 422900800, z] },
    hi := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 64211520, zn 69465495, zn 12239, z, zp 15320, z, zp 6219200, z, zp 50352640, z, zp 41089600, zp 75155200, zp 48000, z, z, z, zn 6716959, z, zn 54415359, z, zn 44466383, zp 51074600, z, zp 24223300, z, zp 16771680, z, zp 87222400, z, zn 18873237, zp 130078200, z, zp 61697660, z, zp 39513760, z, zp 221383360, z, zp 11491785, z, zp 7956800, z, zp 41385920, z, zn 8938054, zp 29267595, z, zp 18733760, z, zp 105014720, z, zp 6113520, z, zp 33525480, z, zn 2215839, zp 12227040, z, zp 67052320, z, zp 188483520, z, z, zp 376967040, z, zp 33266080] [zp 512842, zn 554811, zp 3974, zn 97, zp 35829, zp 455976, z, z, z, zp 729929, zp 122, zp 17084, zp 216254, z, zp 3005, z, z, z, zp 346217, z, zp 3222, zp 49672, zp 11554, zp 149762, z, zp 357, z, zp 2791, z, z, z, zp 221732, z, zn 10455, z, zp 28355, zp 402160, zp 59842, zp 778897, z, zp 1931, z, zp 1216, z, zp 5082, z, z, z, zp 1242293, z, zp 11677, z, zn 24239, z, zp 6016, zp 328177, zn 14514, zn 168325, z, zn 432, z, zn 229, z, zn 278, z, zp 3025],
      z2 := compactPDWitness 3 (zp 1) [zp 4480, zn 69439, z, zp 2628000, z, zp 6682880] [zp 60, zn 1164, zp 1127, z, z, zp 2585],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zp 24480],
      nu := [zp 104062560, zp 40859680, zp 158909440, z, z, z, z, zp 47219040, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 6400,
    lo := {
      certScale := zp 3355443200,
      z1 := compactPDWitness 11 (zp 16) [zp 7051200, zn 7792541, zp 100, z, zn 149, z, zn 14999, z, zp 49600, z, zp 3324800, zp 8619400, zn 199, z, z, z, zp 16400, z, zn 54999, z, zn 3675971, zp 32040, z, zp 9720, z, zp 7200, z, zp 20600, z, zn 31445, zp 22428, z, zp 5714, z, zp 10200, z, zp 25200, z, zp 7260, z, zp 2600, z, zp 7200, z, zn 12914, zp 5082, z, zp 3200, z, zp 7600, z, zp 5300, z, zp 5150, z, zn 15599, zp 10600, z, zp 12000, z, zp 18700, z, z, zp 37400, z, zp 1614400] [zp 42483, zn 46956, zp 1142, zp 1, zn 19, zp 2814, z, z, z, zp 2336, zn 0, zn 36, zp 884, z, zp 889, z, z, z, zp 626, z, zp 790, zn 89, zn 39, zp 655, z, zp 96, z, zp 790, z, z, z, zp 1118, z, zp 151, z, zp 1075, zp 299, zn 39, zp 1874, z, zp 208, z, zp 123, z, zp 917, z, z, z, zp 2762, z, zp 274, z, zn 52, z, zp 1258, zp 20035, zn 230, zn 2866, z, zn 856, z, zn 293, z, zn 446, z, zp 1519],
      z2 := compactPDWitness 3 (zp 1) [zp 3400, zp 400, z, zp 12600, z, zp 11000] [zp 47, zp 8, zp 107, z, z, zp 99],
      z3 := compactPDWitness 2 (zp 1) [zp 3400, z, zp 3400] [zp 47, z, zp 47],
      mu := [z, z, zn 199],
      nu := [zp 16800, zp 24000, zp 521702400, z, z, z, zp 1116173200, z, zp 72859800] },
    hi := {
      certScale := zp 671088640,
      z1 := compactPDWitness 11 (zp 1) [zp 1440, zn 885, z, z, z, z, zp 80, z, zp 960, z, zp 760, zp 1680, z, z, z, z, zn 79, z, zn 1079, z, zn 875, zp 6000, z, zp 1900, z, zp 3440, z, zp 1040, z, zn 4923, zp 4200, z, zp 980, z, zp 3720, z, zp 2880, z, zp 1350, z, zp 1240, z, zp 360, z, zn 1759, zp 945, z, zp 1000, z, zp 840, z, zp 2920, z, zp 750, z, zn 3119, zp 5840, z, zp 1840, z, zp 2040, z, z, zp 4080, z, zp 5960] [zp 35, zn 24, zp 28, z, z, zp 76, z, z, z, zp 63, z, z, zp 25, z, zp 22, z, z, z, zp 16, z, zp 22, zp 2, zn 0, zp 45, z, zp 5, z, zp 25, z, z, z, zp 59, z, zp 4, z, zp 46, zp 28, zn 12, zp 14, z, zp 1, z, zp 2, z, zp 26, z, z, z, zp 46, z, zp 6, z, zn 18, z, zp 37, zp 22, zn 10, zn 64, z, zn 5, z, zn 8, z, zp 6, z, zp 28],
      z2 := compactPDWitness 3 (zp 1) [zp 680, z, z, zp 2200, z, zp 2240] [zp 21, z, zp 44, z, z, zp 45],
      z3 := compactPDWitness 2 (zp 1) [zp 680, z, zp 680] [zp 21, z, zp 21],
      mu := [z, z, z],
      nu := [zp 3360, zp 4800, zp 104340480, zp 1160, z, z, zp 211942720, z, zp 9128040] } }
]
private theorem preBall3D_batch1_valid : checkTransverseCellBatch preBall3DSpec preBall3D_batch1 = true := rfl

private def preBall3D_batch2 : List CellPairCert := [
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qmk (zp 7) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 1600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 61302400, zn 65000654, zp 1308800, z, zn 1566399, z, zn 2127999, z, zp 373292800, z, zp 186345600, zp 69052800, zn 4985599, z, z, z, zp 2099200, z, zn 403385599, z, zn 195619937, zp 947123760, z, zp 450368280, z, zp 41977600, z, zp 1612636800, z, zn 722937965, zp 3126629808, z, zp 1488255704, z, zp 65401600, z, zp 5685516800, z, zp 214610440, z, zp 20035200, z, zp 746214400, z, zn 354506294, zp 708468552, z, zp 31049600, z, zp 2706387200, z, zp 1992000, z, zp 58324000, z, zn 38681599, zp 3984000, z, zp 116675200, z, zp 5170422400, z, z, zp 10340844800, z, zp 1177184000] [zp 125255, zn 132849, zp 4881, zp 2675, zn 188695, zp 454803, z, z, z, zp 894658, zn 3200, zn 87143, zp 217367, z, zp 9112, z, z, z, zp 425854, z, zp 3454, zn 4348, zn 8278, zp 20219, z, zn 145, z, zp 3019, z, z, z, zp 18714, z, zn 6025, z, zp 25076, zp 762946, zn 391196, zp 740929, z, zn 183323, z, zp 941, z, zp 76924, z, z, z, zp 1626870, z, zp 7585, z, zn 21175, z, zp 6227, zp 380858, zp 106206, zn 365103, z, zn 100702, z, zp 198, z, zp 39360, z, zp 5551],
      z2 := compactPDWitness 3 (zp 1) [zp 1174400, zp 7206400, z, zp 46387200, z, zp 150118400] [zp 1075, zp 6704, zp 1196, z, z, zp 12252],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 2617599],
      nu := [zp 2342044800, zp 709456000, zp 2544649600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 5368709120,
      z1 := compactPDWitness 11 (zp 64) [zp 2574400, zn 2720692, zp 29600, z, zn 37679, z, zn 49919, z, zp 20107200, z, zp 10549120, zp 2887360, zn 115199, z, z, z, zp 45440, z, zn 21460159, z, zn 11132841, zp 88682000, z, zp 42057480, z, zp 7695680, z, zp 173679680, z, zn 42090981, zp 292755600, z, zp 138858760, z, zp 16143040, z, zp 539145920, z, zp 19953450, z, zp 3650880, z, zp 81969920, z, zn 20175154, zp 65870010, z, zp 7642880, z, zp 255743040, z, zp 674240, z, zp 14663920, z, zn 3868159, zp 1348480, z, zp 29330560, z, zp 496639680, z, z, zp 993279360, z, zp 63417280] [zp 102652, zn 108559, zp 5832, zp 1181, zn 58927, zp 599800, z, z, z, zp 1095043, zn 1502, zn 27988, zp 284461, z, zp 4272, z, z, z, zp 519400, z, zp 4461, zn 1991, zn 5164, zp 52050, z, zp 68, z, zp 3819, z, z, z, zp 60383, z, zn 12920, z, zp 41268, zp 802312, zn 137448, zp 1170964, z, zp 3288, z, zp 759, z, zp 21511, z, z, z, zp 2016671, z, zp 14487, z, zn 35069, z, zp 8008, zp 420928, zp 16460, zn 286648, z, zn 816, z, zn 119, z, zp 9519, z, zp 6309],
      z2 := compactPDWitness 3 (zp 4) [zp 11520, zp 167680, z, zp 4567040, z, zp 15038080] [zp 393, zp 6829, zp 5138, z, z, zp 15511],
      z3 := compactPDWitness 2 (zp 1) [zp 5440, z, zp 5440] [zp 59, z, zp 59],
      mu := [z, z, zn 59199],
      nu := [zp 234204480, zp 70945600, zp 254464960, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 7) 4, pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 1600,
    lo := {
      certScale := zp 3355443200,
      z1 := compactPDWitness 11 (zp 64) [zp 3400, zn 109, zn 99, z, zn 49, z, z, z, z, z, zp 200, zp 3400, z, z, z, z, z, z, z, z, z, zp 264505152, z, zp 125713676, z, zp 24914800, z, zp 30102000, z, zn 425525507, zp 52743714, z, zp 25099857, z, zn 8589999, z, zp 103511000, z, zp 59934688, z, zp 12454000, z, zp 10028600, z, zn 204300269, zp 11951291, z, zn 4225799, z, zp 49379800, z, zp 4416400, z, zn 11600049, z, zn 47013799, zp 8832800, z, zn 23198399, z, zp 104284200, z, z, zp 208568400, z, zp 707834200] [zp 3043, zn 147, zp 3039, zn 134, zn 6, zp 1040869, z, z, z, zp 464794, zn 66, zn 2, zp 494705, z, zp 27472, z, z, z, zp 221193, z, zp 4654, z, z, zp 98044, z, zp 91319, z, zp 11538, z, z, z, zn 75698, z, zn 121342, z, zp 125380, z, z, zp 118457, z, zn 637887, z, zn 75967, z, zp 20954, z, z, z, zp 912191, z, zp 105234, z, zn 105271, z, zp 6524, zp 269, zp 13, zn 1674516, z, zn 306571, z, zn 34350, z, zp 9041, z, zp 5532],
      z2 := compactPDWitness 3 (zp 4) [zp 3400, z, z, zp 13077800, z, zp 2544000] [zp 188, z, zp 14465, z, z, zp 6378],
      z3 := compactPDWitness 2 (zp 1) [zp 3400, z, zp 3400] [zp 47, z, zp 47],
      mu := [z, z, zp 200],
      nu := [zp 39508400, zp 198131200, z, zp 360261000, z, z, z, z, z] },
    hi := {
      certScale := zp 1342177280,
      z1 := compactPDWitness 11 (zp 64) [zp 7596640, zn 7595411, zp 1120, z, zp 560, z, zp 560, z, zp 80, z, zn 1119, zp 7596800, z, z, z, z, zn 319, z, zp 160, z, z, zp 99065600, z, zp 46699560, z, zp 19384240, z, zp 9797760, z, zn 100757163, zp 19754200, z, zp 9342980, z, zp 7945920, z, zp 24185120, z, zp 22289760, z, zp 9322480, z, zp 6640240, z, zn 46147339, zp 4444695, z, zp 4093360, z, zp 11210640, z, zp 3918720, z, zp 3279500, z, zn 18805519, zp 7837440, z, zp 6559680, z, zp 15889080, z, z, zp 31778160, z, zp 109136800] [zp 176392, zn 176373, zp 2646, zp 26, zp 1733, zp 636999, z, z, z, zp 284449, zp 13, zp 867, zp 300283, z, zp 33563, z, z, z, zp 134537, z, zp 10174, zp 13, zp 371, zp 124643, z, zp 22541, z, zp 2287, z, z, z, zp 114419, z, zp 134939, z, zp 28286, zp 2, zp 371, zp 63000, z, zp 246709, z, zp 8398, z, zp 13220, z, z, z, zp 348260, z, zn 91898, z, zn 20449, z, zp 3582, zn 25, zn 1732, zn 647878, z, zp 164734, z, zp 5822, z, zp 9589, z, zp 3015],
      z2 := compactPDWitness 3 (zp 1) [zp 1360, z, z, zp 5666480, z, zp 1068240] [zp 30, z, zp 2380, z, z, zp 1033],
      z3 := compactPDWitness 2 (zp 1) [zp 1360, z, zp 1360] [zp 30, z, zp 30],
      mu := [z, z, zn 2239],
      nu := [zp 15803360, zp 79252480, z, zp 80570480, z, z, zp 15903440, z, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 1600,
    lo := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 905720000, zn 985278962, zn 26399, z, zp 26800, z, zp 129180800, z, zp 820772800, z, zp 624504000, zp 1071888000, zp 91200, z, z, z, zn 140511999, z, zn 892815999, z, zn 679434782, zp 511809096, z, zp 243594948, z, zp 173656000, z, zp 668160000, z, zn 433495325, zp 1308613992, z, zp 622875796, z, zp 441244800, z, zp 2055131200, z, zp 115971724, z, zp 82660800, z, zp 318062400, z, zn 206305070, zp 296521148, z, zp 209776000, z, zp 978452800, z, zp 77378400, z, zp 343797200, z, zn 58014399, zp 154756800, z, zp 687608000, z, zp 1616221600, z, z, zp 3232443200, z, zp 797795200] [zp 481521, zn 523822, zp 3297, zn 13, zp 4851, zp 361936, z, z, z, zp 578794, zp 14, zp 2263, zp 172266, z, zp 2387, z, z, z, zp 275497, z, zp 2915, zp 68679, zp 1356, zp 122813, z, zp 252, z, zp 2227, z, z, z, zp 195162, z, zn 21928, z, zp 32348, zp 436363, zp 4858, zp 472547, z, zp 1185, z, zp 660, z, zp 3424, z, z, z, zp 908982, z, zp 21275, z, zn 27961, z, zp 4554, zp 332017, zn 5234, zn 306531, z, zn 781, z, zn 410, z, zn 796, z, zp 2738],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zn 131199, z, zp 24619200, z, zp 62862400] [zp 134, zn 979, zp 4863, z, z, zp 7928],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 52800],
      nu := [zp 980235200, zp 383377600, zp 1581131200, z, z, z, z, zp 629572800, z] },
    hi := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 87482560, zn 93313608, zn 112799, z, zp 108560, z, zp 8383200, z, zp 72442080, z, zp 54321440, zp 99547680, zp 426560, z, z, z, zn 8855839, z, zn 76972959, z, zn 58213626, zp 47922200, z, zp 22593180, z, zp 15502080, z, zp 63924960, z, zn 34382045, zp 122529400, z, zp 58116940, z, zp 36468160, z, zp 189831520, z, zp 10782495, z, zp 7381760, z, zp 30758880, z, zn 15885698, zp 27569115, z, zp 17279840, z, zp 90056160, z, zp 5853760, z, zp 27884680, z, zn 5801439, zp 11707520, z, zp 55770720, z, zp 147367840, z, z, zp 294735680, z, zp 58698720] [zp 598602, zn 638507, zp 7135, zn 771, zp 175801, zp 406668, z, z, z, zp 708433, zp 743, zp 66475, zp 198825, z, zp 14508, z, z, z, zp 336019, z, zp 3234, zp 57363, zp 49498, zp 134849, z, zp 6289, z, zp 2970, z, z, z, zp 210851, z, zn 22173, z, zp 54777, zp 495693, zp 171335, zp 570731, z, zp 52032, z, zp 3534, z, zp 9691, z, z, z, zp 1097564, z, zp 20870, z, zn 46050, z, zp 5589, zp 371700, zn 155487, zn 278376, z, zp 23466, z, zp 1094, z, zp 4657, z, zp 4639],
      z2 := compactPDWitness 3 (zp 1) [zp 130720, zn 591519, z, zp 2735840, z, zp 6295520] [zp 360, zn 1641, zp 197, z, z, zp 2509],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zp 225600],
      nu := [zp 98023520, zp 38337760, zp 158113120, zp 16579040, z, z, z, zp 74922560, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 6710886400,
      z1 := compactPDWitness 11 (zp 64) [zp 413748400, zn 483901949, zn 12799, z, zp 14400, z, zp 48848000, z, zp 100724000, z, zp 262279200, zp 565966800, zp 50800, z, z, z, zn 57098399, z, zn 117746799, z, zn 306772489, zp 82347606, z, zp 39190203, z, zp 75100800, z, zp 131858400, z, zn 39879701, zp 296126496, z, zp 140951648, z, zp 209634000, z, zp 373559200, z, zp 18659289, z, zp 35746800, z, zp 62762800, z, zn 18967706, zp 67099824, z, zp 99774400, z, zp 177822400, z, zp 74274000, z, zp 132161300, z, zn 5400799, zp 148548000, z, zp 264326000, z, zp 235691600, z, z, zp 471383200, z, zp 185577600] [zp 1301808, zn 1522545, zp 6718, zn 39, zp 21847, zp 580353, z, z, z, zp 1101329, zp 45, zp 10269, zp 276209, z, zp 4722, z, z, z, zp 524219, z, zp 5061, zp 153695, zp 19747, zp 529312, z, zp 1767, z, zp 5541, z, z, z, zp 779659, z, zn 7210, z, zp 22874, zp 316917, zp 34271, zp 929359, z, zp 2687, z, zp 3918, z, zp 6460, z, z, z, zp 1389320, z, zp 10220, z, zn 19376, z, zp 9229, zp 825233, zn 12556, zn 280931, z, zn 881, z, zn 1031, z, zn 1124, z, zp 4767],
      z2 := compactPDWitness 3 (zp 1) [zp 8000, zn 71599, z, zp 3967200, z, zp 14223200] [zp 75, zn 951, zp 1749, z, z, zp 3771],
      z3 := compactPDWitness 2 (zp 1) [zp 6800, z, zp 6800] [zp 66, z, zp 66],
      mu := [z, z, zp 25600],
      nu := [zp 221817600, zp 61683600, zp 595048000, z, z, z, z, zp 64613200, z] },
    hi := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 154703360, zn 169943615, zn 78399, z, zp 67040, z, zp 7630720, z, zp 33452800, z, zp 74004640, zp 186700160, zp 307040, z, z, z, zn 8260959, z, zn 36424319, z, zn 81400599, zp 30841800, z, zp 14492340, z, zp 18940960, z, zp 52344320, z, zn 9607847, zp 110908800, z, zp 52605120, z, zp 51528320, z, zp 146257600, z, zp 6939405, z, zp 8964800, z, zp 24831680, z, zn 4317851, zp 24954480, z, zp 24438560, z, zp 69375200, z, zp 12044400, z, zp 33914200, z, zn 2160319, zp 24088800, z, zp 67829760, z, zp 96492240, z, z, zp 192984480, z, zp 38547200] [zp 796028, zn 874452, zp 7271, zn 402, zp 124447, zp 332922, z, z, z, zp 674002, zp 345, zp 41486, zp 162795, z, zp 14025, z, z, z, zp 319688, z, zp 3029, zp 39264, zp 68462, zp 207490, z, zp 6254, z, zp 3163, z, z, z, zp 313144, z, zn 2736, z, zp 24434, zp 172133, zp 182643, zp 575938, z, zp 22415, z, zp 2535, z, zp 5187, z, z, z, zp 888827, z, zp 4366, z, zn 19995, z, zp 5334, zp 380794, zn 59191, zn 95619, z, zp 14597, z, zp 320, z, zp 1301, z, zp 4437],
      z2 := compactPDWitness 3 (zp 1) [zp 94720, zn 413279, z, zp 1857120, z, zp 5698560] [zp 306, zn 1348, zp 188, z, z, zp 2387],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zp 156800],
      nu := [zp 88727040, zp 24673440, zp 238019200, z, z, z, z, zp 37841120, z] } }
]
private theorem preBall3D_batch2_valid : checkTransverseCellBatch preBall3DSpec preBall3D_batch2 = true := rfl

private def preBall3D_batch3 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 6710886400,
      z1 := compactPDWitness 11 (zp 16) [zp 99409600, zn 99402979, z, z, z, z, z, z, z, z, z, zp 99409600, z, z, z, z, z, z, z, z, z, zp 619063530, z, zp 294675765, z, zp 82514400, z, z, z, zn 1092809997, zp 4503756, z, zp 2135278, z, zp 9945200, z, zp 5200, z, zp 140274695, z, zp 39277600, z, z, z, zn 520186054, zp 1020514, z, zp 4722000, z, zp 2400, z, zp 11005000, z, zn 99, z, zn 145660799, zp 22010000, z, zp 3200, z, zp 6800, z, z, zp 13600, z, zp 1929125200] [zp 159525, zn 159517, zp 1498, z, z, zp 398095, z, z, z, zp 33947, z, z, zp 189495, z, zp 1193, z, z, z, zp 16103, z, zp 1177, z, z, zp 53062, z, zp 86, z, zp 1064, z, z, z, zp 74999, z, zp 985, z, zp 2864, z, z, z, z, z, z, zn 23, z, zp 1080, z, z, z, zp 39, z, zn 13, z, zn 735, z, zp 1538, z, z, zn 702744, z, zn 841, z, zn 87, z, zn 1, z, zp 2026],
      z2 := compactPDWitness 3 (zp 4) [zp 6800, z, z, zp 29712000, z, zp 233200] [zp 266, z, zp 21803, z, z, zp 1922],
      z3 := compactPDWitness 2 (zp 1) [zp 6800, z, zp 6800] [zp 66, z, zp 66],
      mu := [z, z, z],
      nu := [zp 3373600, zp 463718000, z, zp 369624800, z, z, zp 139674800, z, z] },
    hi := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 32063040, zn 32060423, zp 80, z, zp 40, z, z, z, zn 159, z, z, zp 32063040, z, z, z, z, z, z, zp 160, z, z, zp 231859000, z, zp 106366700, z, zp 48428640, z, zp 640640, z, zn 280260103, zp 1686800, z, zp 790840, z, zp 5423040, z, zp 865280, z, zp 52168275, z, zp 22812960, z, zp 1975040, z, zn 127020579, zp 379530, z, zp 2674240, z, zp 324000, z, zp 10223440, z, zp 431160, z, zn 58264319, zp 20446880, z, zp 863680, z, zp 843440, z, z, zp 1686880, z, zp 339486560] [zp 362390, zn 362370, zp 3755, zp 1, zp 87, zp 974521, z, z, z, zp 83099, z, zp 44, zp 447069, z, zp 117503, z, z, z, zp 38981, z, zp 5602, z, z, zp 203550, z, zp 20774, z, zp 2718, z, z, z, zp 267304, z, zp 95313, z, zp 56662, zn 1, z, zp 2693, z, zp 58602, z, zp 197, z, zp 3088, z, z, z, zp 42650, z, zn 59880, z, zn 38041, z, zp 7340, z, z, zn 1177958, z, zp 54063, z, zn 84, z, zp 1186, z, zp 4699],
      z2 := compactPDWitness 3 (zp 1) [zp 2720, z, z, zp 19125600, z, zp 105120] [zp 42, z, zp 4373, z, z, zp 323],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zn 159],
      nu := [zp 1349440, zp 185487200, z, zp 118559200, z, z, zp 64019360, z, z] } }
]
private theorem preBall3D_batch3_valid : checkTransverseCellBatch preBall3DSpec preBall3D_batch3 = true := rfl

def preBall3DCerts : List CellPairCert := preBall3D_batch0 ++ preBall3D_batch1 ++ preBall3D_batch2 ++ preBall3D_batch3

theorem preBall3DCerts_valid : checkTransverseCellBatch preBall3DSpec preBall3DCerts = true :=
  (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append preBall3D_batch0_valid preBall3D_batch1_valid) preBall3D_batch2_valid) preBall3D_batch3_valid)

def preBall3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.splitP (qint (zp 2)) (.splitM (qmk (zp 1) 2) (.leaf 1) (.splitC (qmk (zp 1) 2) (.splitP (qint (zp 1)) (.leaf 2) (.splitM (qmk (zp 3) 4) (.leaf 3) (.splitP (qmk (zp 3) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 7) 8) (.leaf 4) (.leaf 5)) (.leaf 6)) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 7) 8) (.leaf 7) (.splitP (qmk (zp 7) 4) (.leaf 8) (.leaf 9))) (.leaf 10))))) (.leaf 11))) (.leaf 12)) (.leaf 0))

theorem preBall3D_spec_ok : checkIntervalSpecB preBall3DSpec = true := rfl
theorem preBall3D_cover_ok : checkCoverTreeB (preBall3DCerts.map CellPairCert.cell) fullParameterDomainBox preBall3DTree = true := rfl

theorem preBall3D_excludes_all_cells {x : ℝ}
    (hxLo : ((preBall3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((preBall3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified preBall3DSpec preBall3DCerts x :=
  certified_transverse_interval_of_batch preBall3D_spec_ok preBall3D_cover_ok preBall3DCerts_valid hxLo hxHi

end TruthMines.ThreeDimDirichletEigenvalueRatios

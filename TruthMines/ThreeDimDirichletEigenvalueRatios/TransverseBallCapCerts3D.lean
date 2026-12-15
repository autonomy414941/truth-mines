import TruthMines.ThreeDimDirichletEigenvalueRatios.TransverseBatching3D

/-!
# Certified 3D Transverse Semidefinite Certificates (`TransverseBallCapCerts3D`)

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

def nearBall3DSpec : IntervalSpec :=
  { xLo := qmk (zp 19) 10, xHi := qmk (zp 41) 20,
    tLo := qmk (zp 9) 4, tHi := qmk (zp 109) 50,
    beta := qmk (zp 3) 2,
    alpha := (qint (zp 1), qmk (zp 1) 2),
    gamma := (qint (zp 1), qmk (zp 1) 2) }

private def nearBall3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 1342177280,
      z1 := compactPDWitness 11 (zp 64) [zp 15770480, zn 15769163, z, z, z, z, z, z, z, z, z, zp 15770480, z, z, z, z, z, z, z, z, z, zp 73323360, z, zp 33337840, z, zp 7754000, z, zp 1412880, z, zn 124660143, zp 170600, z, zp 74020, z, zp 290160, z, zp 376240, z, zp 15784890, z, zp 3682880, z, zp 50800, z, zn 59220139, zp 38385, z, zp 202560, z, zp 124720, z, zp 860920, z, zp 620, z, zn 13821919, zp 1721840, z, zp 1920, z, zp 588080, z, z, zp 1176160, z, zp 222258080] [zp 254154, zn 254139, zp 2653, z, z, zp 548024, z, z, z, zp 26399, z, z, zp 249171, z, zp 50664, z, z, z, zp 11485, z, zp 4843, z, z, zp 57954, z, zp 12722, z, zp 1977, z, z, z, zp 45020, z, zp 64554, z, zp 29269, z, z, zp 10560, z, zn 47828, z, zn 503, z, zp 2750, z, z, z, zp 58376, z, zn 32951, z, zn 16846, z, zp 6184, z, z, zn 931724, z, zn 205407, z, zn 1981, z, zp 4964, z, zp 5869],
      z2 := compactPDWitness 3 (zp 1) [zp 1360, z, z, zp 6647680, z, zp 22560] [zp 30, z, zp 2578, z, z, zp 149],
      z3 := compactPDWitness 2 (zp 1) [zp 1360, z, zp 1360] [zp 30, z, zp 30],
      mu := [z, z, z],
      nu := [zp 136480, zp 81470400, z, zp 236880560, z, zp 28495840, z, z] },
    hi := {
      certScale := zp 6710886400,
      z1 := compactPDWitness 11 (zp 64) [zp 76525600, zn 76518659, z, z, z, z, z, z, z, z, z, zp 76525600, z, z, z, z, z, z, z, z, z, zp 427719600, z, zp 200718000, z, zp 50050800, z, z, z, zn 590579339, zp 805232, z, zp 371816, z, zp 3055200, z, zp 4800, z, zp 94200150, z, zp 23488000, z, z, z, zn 277148399, zp 179983, z, zp 1424800, z, zp 1200, z, zp 5863600, z, zn 99, z, zn 69109599, zp 11727200, z, zp 3200, z, zp 6800, z, z, zp 13600, z, zp 815469200] [zp 559857, zn 559822, zp 6194, z, z, zp 1323605, z, z, z, zp 57350, z, z, zp 621138, z, zp 4751, z, z, z, zp 26556, z, zp 4771, z, z, zp 154886, z, zp 259, z, zp 4275, z, z, z, zp 218207, z, zp 8668, z, zp 18330, z, z, z, z, z, z, zn 95, z, zp 4313, z, z, z, zp 343, z, zn 877, z, zn 2950, z, zp 6072, z, z, zn 1827593, z, zn 2566, z, zn 753, z, zn 16, z, zp 6674],
      z2 := compactPDWitness 3 (zp 4) [zp 6800, z, z, zp 26283600, z, zp 61600] [zp 266, z, zp 20506, z, z, zp 973],
      z3 := compactPDWitness 2 (zp 1) [zp 6800, z, zp 6800] [zp 66, z, zp 66],
      mu := [z, z, z],
      nu := [zp 682400, zp 407352000, z, zp 1108593600, z, zp 153467600, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 53276960, zn 94225731, zp 80, z, zp 40, z, zp 1600, z, zp 4000, z, zp 77719680, zp 166658560, zn 639, z, z, z, zn 3039, z, zn 7199, z, zn 137461799, zp 17800, z, zp 3620, z, zp 9120, z, zp 5920, z, zn 12631, zp 13400, z, zp 1900, z, zp 12000, z, zp 8320, z, zp 4005, z, zp 2240, z, zp 1600, z, zn 4983, zp 3015, z, zp 2080, z, zp 1440, z, zp 8320, z, zp 3640, z, zn 5919, zp 16640, z, zp 8640, z, zp 5040, z, z, zp 10080, z, zp 113403360] [zp 467139, zn 826196, zp 5376, zp 1, zn 379, zp 8312, z, z, z, zp 7157, z, zp 54, zp 1786, z, zp 3089, z, z, z, zp 1087, z, zp 2738, zp 14, zn 159, zp 4487, z, zp 379, z, zp 3180, z, z, z, zp 6868, z, zp 384, z, zp 4144, zp 35, zn 95, zp 2913, z, zp 439, z, zp 522, z, zp 2831, z, z, z, zp 4762, z, zp 263, z, zp 624, z, zp 3806, zp 681467, zn 3288, zn 6431, z, zn 2908, z, zn 1375, z, zn 1230, z, zp 5915],
      z2 := compactPDWitness 3 (zp 1) [zp 2720, zp 640, z, zp 10560, z, zp 9600] [zp 42, zp 15, zp 97, z, z, zp 93],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zn 159],
      nu := [zp 10720, zp 14240, zp 785496000, z, z, z, zp 302495680, z, z] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 64) [zp 886211200, zn 919703439, zp 400, z, zp 200, z, zn 114399, z, zp 51200, z, zp 245984800, zp 954488800, zp 1600, z, z, z, zp 118400, z, zn 51999, z, zn 255286199, zp 84016, z, zp 19608, z, zn 4799, z, zp 29600, z, zn 34051, zp 63248, z, zp 5624, z, zp 5600, z, zp 43200, z, zp 18779, z, zn 1599, z, zp 8000, z, zn 9255, zp 14137, z, zp 1600, z, zp 4800, z, zp 13600, z, zn 1799, z, zn 29599, zp 27200, z, zp 3200, z, zp 25600, z, z, zp 51200, z, zp 68308800] [zp 1905230, zn 1977243, zp 8613, zp 1, zp 958, zp 18027, z, z, z, zp 15518, z, zp 99, zp 4450, z, zp 6234, z, z, z, zp 1484, z, zp 6120, zn 245, zn 153, zn 1081, z, zn 275, z, zp 6011, z, z, z, zp 1478, z, zp 712, z, zp 9512, zp 110, zp 540, zp 6697, z, zp 467, z, zp 19, z, zp 6422, z, z, z, zp 11402, z, zp 447, z, zn 426, z, zp 7815, zp 528836, zn 1762, zn 7668, z, zn 615, z, zp 13, z, zn 873, z, zp 6663],
      z2 := compactPDWitness 3 (zp 1) [zp 13600, zn 1599, z, zp 44800, z, zp 52000] [zp 94, zn 16, zp 199, z, z, zp 217],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zn 799],
      nu := [zp 53600, zp 71200, zp 3927480000, z, z, z, zp 477842400, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 800,
    lo := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 27810720, zn 29010043, zp 53280, z, zn 93199, z, zp 2470400, z, zp 13466080, z, zp 12968960, zp 30267520, zn 260639, z, z, z, zn 2647039, z, zn 14374079, z, zn 13518595, zp 71707200, z, zp 34008320, z, zp 24364800, z, zp 113865600, z, zn 3932927, zp 161015000, z, zp 76372620, z, zp 52292320, z, zp 245562720, z, zp 16134120, z, zp 11545280, z, zp 53946080, z, zn 1923263, zp 36228375, z, zp 24803840, z, zp 116477120, z, zp 8498080, z, zp 39871320, z, zn 191999, zp 16996160, z, zp 79744000, z, zp 187260560, z, z, zp 374521120, z, zp 6275040] [zp 337504, zn 352069, zp 4303, zp 647, zn 195205, zp 505572, z, z, z, zp 812104, zn 1130, zn 92549, zp 239793, z, zp 3780, z, z, z, zp 385200, z, zp 3001, zp 29981, zn 66654, zp 171622, z, zp 189, z, zp 2902, z, z, z, zp 263746, z, zp 560, z, zp 7088, zp 163426, zn 311112, zp 802174, z, zn 247, z, zp 1796, z, zp 5466, z, z, z, zp 1238541, z, zp 1598, z, zn 4207, z, zp 5483, zp 157393, zp 9605, zn 28355, z, zn 2940, z, zp 711, z, zp 1939, z, zp 4114],
      z2 := compactPDWitness 3 (zp 4) [zp 41920, zp 380480, z, zp 3690560, z, zp 8269760] [zp 810, zp 7517, zp 1588, z, z, zp 11502],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zn 106559],
      nu := [zp 128812000, zp 57365760, zp 154498240, z, zp 12384960, z, zp 320, z, z] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 36338400, zn 39528351, zn 14399, z, zp 17600, z, zp 3652000, z, zp 25337600, z, zp 23069600, zp 43028800, zp 55200, z, z, z, zn 3959199, z, zn 27499199, z, zn 25105963, zp 338457984, z, zp 159997392, z, zp 127907200, z, zp 627609600, z, zn 8686671, zp 759990800, z, zp 359287800, z, zp 271974400, z, zp 1340092000, z, zp 75651096, z, zp 60469600, z, zp 296715200, z, zn 4091335, zp 169870825, z, zp 128575200, z, zp 633546400, z, zp 48720800, z, zp 239743400, z, zn 959999, zp 97441600, z, zp 479493600, z, zp 1181559200, z, z, zp 2363118400, z, zp 14888000] [zp 96444, zn 104922, zp 2298, zn 37, zp 4405, zp 294321, z, z, z, zp 441086, zp 47, zp 2133, zp 139134, z, zp 1667, z, z, z, zp 208526, z, zp 1677, zp 9694, zp 1547, zp 111232, z, zp 229, z, zp 1568, z, z, z, zp 157850, z, zn 339, z, zp 5205, zp 67256, zp 7362, zp 545793, z, zp 1215, z, zp 752, z, zp 2894, z, z, z, zp 777771, z, zp 1581, z, zn 3918, z, zp 3413, zp 61236, zn 901, zn 7533, z, zn 32, z, zp 51, z, zp 109, z, zp 1667],
      z2 := compactPDWitness 3 (zp 1) [zp 13600, zn 79999, z, zp 18463200, z, zp 41415200] [zp 95, zn 844, zp 4212, z, z, zp 6435],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zp 28800],
      nu := [zp 644060000, zp 286828800, zp 772491200, z, zp 20922400, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 174462720, zn 200261045, zp 19120, z, zn 23079, z, zp 5914880, z, zp 14228960, z, zp 99023040, zp 229880640, zn 77439, z, z, z, zn 6829119, z, zn 16415039, z, zn 113659537, zp 37390600, z, zp 17732420, z, zp 26575040, z, zp 54992160, z, zn 5480203, zp 79140800, z, zp 37536320, z, zp 54964160, z, zp 113951520, z, zp 8412885, z, zp 12603040, z, zp 26079200, z, zn 2617341, zp 17806680, z, zp 26069920, z, zp 54049120, z, zp 19091520, z, zp 39568200, z, zn 545599, zp 38183040, z, zp 79137760, z, zp 82043920, z, z, zp 164087840, z, zp 57014400] [zp 845338, zn 970344, zp 4209, zp 93, zn 54000, zp 387598, z, z, z, zp 569348, zn 111, zn 25780, zp 183798, z, zp 3011, z, z, z, zp 270044, z, zp 2993, zp 28660, zn 38490, zp 275466, z, zp 899, z, zp 3127, z, z, z, zp 395423, z, zp 325, z, zp 5892, zp 68945, zn 79715, zp 570015, z, zp 1709, z, zp 1753, z, zp 4084, z, z, z, zp 819789, z, zp 2104, z, zn 2702, z, zp 5802, zp 479806, zp 6731, zn 57089, z, zn 145, z, zn 154, z, zn 271, z, zp 2915],
      z2 := compactPDWitness 3 (zp 4) [zp 8960, zp 110080, z, zp 1925760, z, zp 4068160] [zp 358, zp 4914, zp 2579, z, z, zp 8067],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zn 38239],
      nu := [zp 63312640, zp 29912480, zp 256247840, z, z, z, z, zp 92788960, z] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 829821600, zn 930438971, zn 327999, z, zp 406400, z, zp 7621600, z, zp 32388000, z, zp 421996800, zp 1043296800, zp 1376800, z, z, z, zn 7941599, z, zn 34813599, z, zn 473259621, zp 176483632, z, zp 83314616, z, zp 106551200, z, zp 266725600, z, zn 11153755, zp 373544576, z, zp 176585488, z, zp 219339200, z, zp 549756800, z, zp 39447083, z, zp 50335200, z, zp 126060800, z, zn 4860777, zp 83493544, z, zp 103689600, z, zp 259896800, z, zp 64428400, z, zp 161385400, z, zn 2727999, zp 128856800, z, zp 322777600, z, zp 404587200, z, z, zp 809174400, z, zp 215447200] [zp 460905, zn 516792, zp 2775, zn 181, zp 93087, zp 191085, z, z, z, zp 309235, zp 226, zp 42038, zp 91139, z, zp 4860, z, z, z, zp 146186, z, zp 1662, zp 4233, zp 55738, zp 115600, z, zp 1237, z, zp 1725, z, z, z, zp 181580, z, zp 38, z, zp 3863, zp 17989, zp 138539, zp 289865, z, zp 5228, z, zp 1015, z, zp 2503, z, z, z, zp 455116, z, zp 1145, z, zn 2294, z, zp 3222, zp 234389, zn 8517, zn 10569, z, zp 4969, z, zn 53, z, zp 600, z, zp 2363],
      z2 := compactPDWitness 3 (zp 1) [zp 398400, zn 1947199, z, zp 9854400, z, zp 20373600] [zp 628, zn 3102, zp 471, z, z, zp 4513],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zp 656000],
      nu := [zp 316563200, zp 149562400, zp 1281239200, z, z, z, z, zp 696677600, z] } }
]
private theorem nearBall3D_batch0_valid : checkTransverseCellBatch nearBall3DSpec nearBall3D_batch0 = true := rfl

private def nearBall3D_batch1 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 800,
    lo := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 1) [zp 4800, zn 2690, zp 80, z, zn 119, z, z, z, zp 1760, z, zp 2400, zp 6240, zn 479, z, z, z, zn 159, z, zn 2399, z, zn 2881, zp 18400, z, zp 4800, z, zp 12640, z, zp 2880, z, zn 12191, zp 14200, z, zp 2380, z, zp 15200, z, zp 6560, z, zp 4140, z, zp 3840, z, zp 800, z, zn 3863, zp 3195, z, zp 3040, z, zp 1440, z, zp 12720, z, zp 2120, z, zn 9919, zp 25440, z, zp 5600, z, zp 4720, z, z, zp 9440, z, zp 15360] [zp 62, zn 42, zp 59, zp 1, zn 6, zp 132, z, z, z, zp 115, zn 1, zn 0, zp 36, z, zp 44, z, z, z, zp 21, z, zp 43, z, zn 2, zp 96, z, zp 8, z, zp 51, z, z, z, zp 132, z, zp 7, z, zp 84, zp 28, zn 19, zp 20, z, zp 2, z, zp 2, z, zp 47, z, z, z, zp 57, z, zp 6, z, zn 22, z, zp 69, zp 38, zn 20, zn 93, z, zn 9, z, zn 17, z, zp 10, z, zp 57],
      z2 := compactPDWitness 3 (zp 1) [zp 2720, zp 640, z, zp 8800, z, zp 9440] [zp 42, zp 15, zp 87, z, z, zp 92],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zn 159],
      nu := [zp 11360, zp 14720, zp 513834080, z, z, z, zp 802874080, z, zp 89915200] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 220860000, zn 234436009, z, z, zp 800, z, zn 143199, z, zp 52000, z, zp 78656000, zp 248876000, zp 3200, z, z, z, zp 152000, z, zn 52799, z, zn 83498037, zp 86848, z, zp 17024, z, zn 1599, z, zp 33600, z, zn 40391, zp 67024, z, zp 9112, z, zp 9600, z, zp 48000, z, zp 19412, z, z, z, zp 8000, z, zn 7175, zp 14981, z, zp 2400, z, zp 8000, z, zp 13600, z, zn 999, z, zn 49599, zp 27200, z, zp 4800, z, zp 28800, z, z, zp 57600, z, zp 28051200] [zp 237779, zn 252399, zp 2257, z, zp 363, zp 4577, z, z, z, zp 4001, zp 1, zp 96, zp 945, z, zp 1707, z, z, z, zp 583, z, zp 1530, zn 153, zn 0, zn 88, z, zp 50, z, zp 1514, z, z, z, zp 614, z, zp 167, z, zp 2325, zp 56, zp 272, zp 1858, z, zp 156, z, zn 58, z, zp 1632, z, z, z, zp 3072, z, zp 168, z, zn 294, z, zp 2010, zp 84683, zn 616, zn 2209, z, zp 139, z, zp 101, z, zn 295, z, zp 1819],
      z2 := compactPDWitness 3 (zp 1) [zp 13600, zn 3999, z, zp 52800, z, zp 48800] [zp 95, zn 41, zp 215, z, z, zp 210],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, z],
      nu := [zp 56800, zp 73600, zp 2569170400, z, z, z, zp 3320684000, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 16) [zp 54609280, zn 62276072, zn 2319, z, zp 2840, z, zp 5007040, z, zp 13304960, z, zp 31840160, zp 71025440, zp 9600, z, z, z, zn 5706239, z, zn 15165439, z, zn 36316139, zp 11045000, z, zp 5235620, z, zp 6269760, z, zp 13241120, z, zn 6470773, zp 17497000, z, zp 8296020, z, zp 11841440, z, zp 25858400, z, zp 2485125, z, zp 2973120, z, zp 6279200, z, zn 3065754, zp 3936825, z, zp 5614080, z, zp 12263680, z, zp 4021920, z, zp 8738680, z, zn 753919, zp 8043840, z, zp 17478720, z, zp 19123360, z, z, zp 38246720, z, zp 22358400] [zp 118236, zn 134837, zp 1033, zn 4, zp 1723, zp 53144, z, z, z, zp 66925, zp 6, zp 802, zp 25194, z, zp 754, z, z, z, zp 31734, z, zp 762, zp 10841, zp 953, zp 30172, z, zp 166, z, zp 757, z, z, z, zp 45295, z, zn 234, z, zp 2697, zp 28807, zp 1907, zp 63724, z, zp 370, z, zp 310, z, zp 916, z, z, z, zp 98912, z, zp 863, z, zn 2045, z, zp 1528, zp 68939, zn 1297, zn 31121, z, zn 171, z, zn 146, z, zn 188, z, zp 777],
      z2 := compactPDWitness 3 (zp 1) [zp 3040, zn 13599, z, zp 573760, z, zp 904960] [zp 46, zn 297, zp 696, z, z, zp 951],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zp 4640],
      nu := [zp 13997600, zp 8836000, zp 415041600, zp 4531520, z, z, zp 700461920, z, z] },
    hi := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 16) [zp 32799680, zn 34990949, zn 5359, z, zp 12040, z, zn 943999, z, zp 3555200, z, zp 12613280, zp 37337600, zp 71520, z, z, z, zp 1019360, z, zn 3751839, z, zn 13488851, zp 10426480, z, zp 4811880, z, zp 2328320, z, zp 8209440, z, zn 1831657, zp 16517168, z, zp 7802184, z, zp 3924320, z, zp 15057920, z, zp 2330495, z, zp 1089920, z, zp 3855520, z, zn 717924, zp 3691867, z, zp 1876800, z, zp 7101120, z, zp 552080, z, zp 1740680, z, zn 753919, zp 1104160, z, zp 3482720, z, zp 6893280, z, z, zp 13786560, z, zp 5314720] [zp 91632, zn 97756, zp 1344, zn 14, zp 12530, zp 50119, z, z, z, zp 65024, zp 34, zp 2446, zp 23967, z, zp 3999, z, z, z, zp 30717, z, zp 1161, zn 2636, zp 2336, zp 11308, z, zp 596, z, zp 684, z, z, z, zp 15450, z, zp 5068, z, zp 4248, zp 9932, zp 7803, zp 39984, z, zp 2325, z, zp 85, z, zp 859, z, z, z, zp 59283, z, zn 2679, z, zn 2532, z, zp 1036, zp 35239, zn 6195, zn 7795, z, zp 4259, z, zp 37, z, zp 190, z, zp 1109],
      z2 := compactPDWitness 3 (zp 1) [zp 12000, zn 86239, z, zp 802720, z, zp 912800] [zp 105, zn 819, zp 359, z, z, zp 955],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, zp 10720],
      nu := [zp 13997600, zp 8836000, zp 415041600, z, z, z, zp 717329120, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 800,
    lo := {
      certScale := zp 5368709120,
      z1 := compactPDWitness 11 (zp 64) [zp 11655360, zn 12403934, zp 139200, z, zn 174559, z, zp 992640, z, zp 38829760, z, zp 22481920, zp 13213760, zn 540159, z, z, z, zn 1100159, z, zn 42077439, z, zn 23795323, zp 110377600, z, zp 52344480, z, zp 12135040, z, zp 207139200, z, zn 39747871, zp 291184400, z, zp 138113800, z, zp 27717440, z, zp 548365120, z, zp 24834960, z, zp 5734720, z, zp 97440000, z, zn 19316079, zp 65516490, z, zp 13140800, z, zp 260109440, z, zp 1421600, z, zp 26010000, z, zn 2479359, zp 2843200, z, zp 52022720, z, zp 516436800, z, z, zp 1032873600, z, zp 57899840] [zp 218479, zn 232546, zp 6195, zp 2610, zn 259159, zp 620426, z, z, z, zp 1092101, zn 3272, zn 122836, zp 294277, z, zp 4261, z, z, z, zp 518005, z, zp 4313, zp 18610, zn 28828, zp 67994, z, zn 0, z, zp 3868, z, z, z, zp 103956, z, zn 5832, z, zp 28241, zp 727973, zn 494184, zp 1158026, z, zp 2867, z, zp 1014, z, zp 11062, z, z, z, zp 2056682, z, zp 8340, z, zn 23762, z, zp 8325, zp 421487, zp 88707, zn 227130, z, zn 805, z, zp 418, z, zp 2914, z, zp 5731],
      z2 := compactPDWitness 3 (zp 1) [zp 113600, zp 784320, z, zp 5688640, z, zp 14956800] [zp 334, zp 2346, zp 425, z, z, zp 3867],
      z3 := compactPDWitness 2 (zp 1) [zp 5440, z, zp 5440] [zp 59, z, zp 59],
      mu := [z, z, zn 278399],
      nu := [zp 232947520, zp 88302080, zp 271946560, z, z, z, z, z, z] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 9270400, zn 9852804, zn 145199, z, zp 181000, z, zn 427999, z, zp 36009600, z, zp 20702400, zp 10500800, zp 564000, z, z, z, zp 511200, z, zn 37477599, z, zn 22095657, zp 260491136, z, zp 123129568, z, zp 35190400, z, zp 540030400, z, zn 39126879, zp 687195184, z, zp 324870392, z, zp 75105600, z, zp 1316730400, z, zp 58224184, z, zp 16624000, z, zp 256257600, z, zn 17936359, zp 153599771, z, zp 35464800, z, zp 622532000, z, zp 4785600, z, zp 71355800, z, zn 6198399, zp 9571200, z, zp 142718400, z, zp 1262049200, z, z, zp 2524098400, z, zp 52092000] [zp 48704, zn 51787, zp 2244, zn 762, zp 46732, zp 253969, z, z, z, zp 419429, zp 951, zp 21958, zp 120077, z, zp 1667, z, z, z, zp 198286, z, zp 1787, zn 2249, zp 6400, zp 34287, z, zp 136, z, zp 1524, z, z, z, zp 45841, z, zn 5942, z, zp 17675, zp 189274, zp 92683, zp 527864, z, zp 1522, z, zp 264, z, zp 5081, z, z, z, zp 803671, z, zp 6578, z, zn 15051, z, zp 3397, zp 108816, zn 9382, zn 37385, z, zp 13, z, zn 39, z, zp 1646, z, zp 2225],
      z2 := compactPDWitness 3 (zp 4) [zp 60800, zn 817599, z, zp 14232000, z, zp 37454400] [zp 946, zn 13822, zp 6046, z, z, zp 24478],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zp 290400],
      nu := [zp 582368800, zp 220755200, zp 679866400, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 5368709120,
      z1 := compactPDWitness 11 (zp 16) [zp 85794880, zn 97802260, zn 27359, z, zp 34320, z, zp 16681920, z, zp 44773760, z, zp 59703040, zp 111502400, zp 113920, z, z, z, zn 18989759, z, zn 50993919, z, zn 68151579, zp 48596000, z, zp 23044080, z, zp 16506240, z, zp 29005760, z, zn 52191207, zp 36638400, z, zp 17371200, z, zp 25200640, z, zp 54498240, z, zp 10934100, z, zp 7837120, z, zp 13780800, z, zn 24718819, zp 8243640, z, zp 11930560, z, zp 25860800, z, zp 8859840, z, zp 18567600, z, zn 6119039, zp 17719680, z, zp 37137920, z, zp 40704640, z, z, zp 81409280, z, zp 97571840] [zp 148199, zn 168943, zp 1444, zn 46, zp 14664, zp 110567, z, z, z, zp 96845, zp 59, zp 6935, zp 52435, z, zp 1066, z, z, z, zp 45919, z, zp 1166, zp 28816, zp 4833, zp 37589, z, zp 98, z, zp 993, z, z, z, zp 66615, z, zn 4013, z, zp 9059, zp 77342, zp 8366, zp 66082, z, zp 270, z, zp 188, z, zp 1101, z, z, z, zp 144060, z, zp 4506, z, zn 7862, z, zp 2182, zp 103131, zn 16201, zn 118646, z, zn 460, z, zn 183, z, zn 275, z, zp 1365],
      z2 := compactPDWitness 3 (zp 1) [zp 15680, zn 161919, z, zp 2507840, z, zp 1896000] [zp 118, zn 1374, zp 784, z, z, zp 1376],
      z3 := compactPDWitness 2 (zp 1) [zp 5440, z, zp 5440] [zp 59, z, zp 59],
      mu := [z, z, zp 54720],
      nu := [zp 29310720, zp 38876800, zp 778875200, zp 51251200, z, z, zp 1362173120, z, z] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 91923200, zn 101160854, zn 263999, z, zp 140800, z, zp 1643200, z, zp 44506400, z, zp 56723200, zp 111436000, zp 1323200, z, z, z, zn 1575999, z, zn 48840799, z, zn 63283609, zp 114686560, z, zp 52660880, z, zp 36581600, z, zp 64672800, z, zn 52895619, zp 86466624, z, zp 40843712, z, zp 40397600, z, zp 101618400, z, zp 25634390, z, zp 17237600, z, zp 31800800, z, zn 22432189, zp 19326756, z, zp 19372000, z, zp 47808800, z, zp 11846400, z, zp 22065800, z, zn 15297599, zp 23692800, z, zp 44138400, z, zp 60894000, z, z, zp 121788000, z, zp 61275200] [zp 153399, zn 168822, zp 5044, zn 440, zp 52414, zp 163129, z, z, z, zp 148776, zp 235, zp 7865, zp 80115, z, zp 9000, z, z, z, zp 70280, z, zp 2689, zp 2742, zp 11797, zp 53625, z, zp 2585, z, zp 1599, z, z, z, zp 69512, z, zp 27483, z, zp 21839, zp 74275, zp 7134, zp 99400, z, zp 11562, z, zp 511, z, zp 2417, z, z, z, zp 174855, z, zn 18520, z, zn 15851, z, zp 2802, zp 94663, zn 43503, zn 68775, z, zp 9692, z, zp 290, z, zp 1419, z, zp 2361],
      z2 := compactPDWitness 3 (zp 1) [zp 285600, zn 1595999, z, zp 9364800, z, zp 4779200] [zp 530, zn 3010, zp 543, z, z, zp 2185],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zp 528000],
      nu := [zp 73276800, zp 97192000, zp 1947188000, zp 45506400, z, z, zp 3483380000, z, z] } }
]
private theorem nearBall3D_batch1_valid : checkTransverseCellBatch nearBall3DSpec nearBall3D_batch1 = true := rfl

private def nearBall3D_batch2 : List CellPairCert := [
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 800,
    lo := {
      certScale := zp 5368709120,
      z1 := compactPDWitness 11 (zp 64) [zp 7121920, zn 7560782, zp 90560, z, zn 114079, z, zp 411840, z, zp 38718720, z, zp 21434880, zp 8038720, zn 351679, z, z, z, zn 463679, z, zn 41528319, z, zn 22620219, zp 126988000, z, zp 60225040, z, zp 13019840, z, zp 195404160, z, zn 75704471, zp 292507600, z, zp 138740840, z, zp 24151040, z, zp 545980480, z, zp 28572300, z, zp 6166080, z, zp 91824640, z, zn 36379259, zp 65814210, z, zp 11432320, z, zp 258992000, z, zp 1363040, z, zp 22217520, z, zn 6546559, zp 2726080, z, zp 44437760, z, zp 509846400, z, z, zp 1019692800, z, zp 110027840] [zp 170774, zn 181344, zp 5759, zp 2172, zn 181731, zp 697928, z, z, z, zp 1094579, zn 2735, zn 86160, zp 331022, z, zp 4236, z, z, z, zp 519179, z, zp 4542, zp 9878, zn 18739, zp 71500, z, zp 106, z, zp 3789, z, z, z, zp 90375, z, zn 20704, z, zp 50617, zp 928664, zn 293757, zp 1067406, z, zp 2258, z, zp 1174, z, zp 15795, z, z, z, zp 2043101, z, zp 21146, z, zn 43275, z, zp 8458, zp 514113, zp 100582, zn 419703, z, zn 1265, z, zp 248, z, zp 6653, z, zp 6320],
      z2 := compactPDWitness 3 (zp 1) [zp 45440, zp 511040, z, zp 6537920, z, zp 15025920] [zp 209, zp 2449, zp 732, z, z, zp 3876],
      z3 := compactPDWitness 2 (zp 1) [zp 5440, z, zp 5440] [zp 59, z, zp 59],
      mu := [z, z, zn 181119],
      nu := [zp 234006080, zp 101590400, zp 258516800, zp 21068800, z, z, z, z, z] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 64) [zp 5154400, zn 5282324, zn 219999, z, zp 321200, z, zn 1896799, z, zp 35327200, z, zp 20227200, zp 5441600, zp 928800, z, z, z, zp 2020800, z, zn 35119999, z, zn 21004489, zp 299691680, z, zp 141615040, z, zp 30064800, z, zp 518332800, z, zn 85755099, zp 690317936, z, zp 326348168, z, zp 43824800, z, zp 1264452800, z, zp 66986170, z, zp 14027200, z, zp 248396000, z, zn 38581369, zp 154297759, z, zp 20737600, z, zp 597767200, z, zp 3750400, z, zp 38233000, z, zn 16366399, zp 7500800, z, zp 76472800, z, zp 1159613600, z, z, zp 2319227200, z, zp 108184800] [zp 145240, zn 148969, zp 8873, zn 6203, zp 324593, zp 1059302, z, z, z, zp 1681524, zp 9058, zp 152084, zp 501034, z, zp 10534, z, z, z, zp 794947, z, zp 6758, zn 53492, zp 34750, zp 105290, z, zn 9380, z, zp 10035, z, z, z, zp 106752, z, zp 11681, z, zp 138466, zp 996286, zp 514559, zp 1852400, z, zp 193098, z, zn 120782, z, zp 95615, z, z, z, zp 3080062, z, zn 4428, z, zn 112076, z, zp 13298, zp 570441, zn 118964, zn 291793, z, zp 103951, z, zn 68752, z, zp 52661, z, zp 10068],
      z2 := compactPDWitness 3 (zp 1) [zp 125600, zn 1359999, z, zp 16461600, z, zp 37621600] [zp 348, zn 3909, zp 1082, z, z, zp 6133],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zp 440000],
      nu := [zp 585015200, zp 253976000, zp 646292000, zp 38766400, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 1342177280,
      z1 := compactPDWitness 11 (zp 256) [zp 87111680, zn 101546828, zp 2520, z, zn 3299, z, zp 10475040, z, zp 22639920, z, zp 55679920, zp 118377280, zn 10879, z, z, z, zn 12216079, z, zn 26400959, z, zn 64902918, zp 22026200, z, zp 10446220, z, zp 14003280, z, zp 24874160, z, zn 12812239, zp 34531800, z, zp 16377940, z, zp 26465120, z, zp 48425360, z, zp 4955895, z, zp 6641120, z, zp 11796480, z, zn 6079581, zp 7769655, z, zp 12549840, z, zp 22970960, z, zp 10163760, z, zp 18536500, z, zn 1451279, zp 20327520, z, zp 37073680, z, zp 33975960, z, z, zp 67951920, z, zp 43046240] [zp 2389335, zn 2785281, zp 12097, zp 69, zn 43027, zp 1200678, z, z, z, zp 1504343, zn 90, zn 20839, zp 569434, z, zp 8457, z, z, z, zp 713497, z, zp 9198, zp 287315, zn 28032, zp 763313, z, zp 2169, z, zp 8755, z, z, z, zp 1152941, z, zn 16738, z, zp 51017, zp 620980, zn 50263, zp 1355856, z, zp 3854, z, zp 3609, z, zp 10140, z, z, z, zp 2109629, z, zp 22865, z, zn 43775, z, zp 17215, zp 1527220, zp 21497, zn 698640, z, zn 1813, z, zn 1850, z, zn 2147, z, zp 8762],
      z2 := compactPDWitness 3 (zp 1) [zp 1520, zp 15440, z, zp 1133760, z, zp 1775920] [zp 33, zp 474, zp 953, z, z, zp 1332],
      z3 := compactPDWitness 2 (zp 1) [zp 1360, z, zp 1360] [zp 30, z, zp 30],
      mu := [z, z, zn 5039],
      nu := [zp 27625440, zp 17620960, zp 124337520, zp 5816320, z, z, z, zp 64528640, z] },
    hi := {
      certScale := zp 6710886400,
      z1 := compactPDWitness 11 (zp 64) [zp 420876000, zn 464596985, zn 243599, z, zp 273800, z, zp 28793600, z, zp 109815600, z, zp 215140000, zp 512896800, zp 1050800, z, z, z, zn 31455999, z, zn 120405599, z, zn 237920540, zp 103963664, z, zp 48865432, z, zp 47197200, z, zp 120730400, z, zn 48724845, zp 162990096, z, zp 77049048, z, zp 87010000, z, zp 234938800, z, zp 23237641, z, zp 22314800, z, zp 57206000, z, zn 22457617, zp 36431049, z, zp 41126000, z, zp 111071200, z, zp 23460200, z, zp 62513700, z, zn 7256399, zp 46920400, z, zp 125030800, z, zp 169500600, z, z, zp 339001200, z, zp 132937200] [zp 1312973, zn 1449373, zp 11459, zn 759, zp 279483, zp 589673, z, z, z, zp 817067, zp 854, zp 108035, zp 288226, z, zp 20624, z, z, z, zp 386251, z, zp 4744, zp 89826, zp 117555, zp 272241, z, zp 7636, z, zp 4728, z, z, z, zp 436186, z, zn 5294, z, zp 43482, zp 342585, zp 292530, zp 700413, z, zp 26282, z, zp 2721, z, zp 7103, z, z, z, zp 1177761, z, zp 7653, z, zn 35782, z, zp 8951, zp 671159, zn 153818, zn 264683, z, zp 16833, z, zp 448, z, zp 1756, z, zp 6559],
      z2 := compactPDWitness 3 (zp 4) [zp 342800, zn 1446399, z, zp 6232800, z, zp 8892000] [zp 2334, zn 9915, zp 1166, z, z, zp 11926],
      z3 := compactPDWitness 2 (zp 1) [zp 6800, z, zp 6800] [zp 66, z, zp 66],
      mu := [z, z, zp 487200],
      nu := [zp 138127200, zp 88104800, zp 621687600, zp 55469600, z, z, z, zp 354612000, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qint (zp 4)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 800,
    lo := {
      certScale := zp 2684354560,
      z1 := compactPDWitness 11 (zp 64) [zp 35962080, zn 35959447, z, z, z, z, z, z, z, z, z, zp 35962080, z, z, z, z, z, z, z, z, z, zp 220594200, z, zp 104633500, z, zp 25164960, z, zp 480, z, zn 356514215, zp 959600, z, zp 451720, z, zp 2343040, z, zp 2720, z, zp 49633695, z, zp 11936480, z, z, z, zn 169106123, zp 215910, z, zp 1106240, z, zp 1120, z, zp 2873520, z, zp 40, z, zn 40671039, zp 5747040, z, zp 1440, z, zp 3360, z, z, zp 6720, z, zp 576192640] [zp 383793, zn 383774, zp 3745, z, z, zp 950553, z, z, z, zp 62664, z, z, zp 450873, z, zp 3008, z, z, z, zp 29527, z, zp 2964, z, z, zp 108438, z, zp 58, z, zp 2728, z, z, z, zp 153152, z, zp 3074, z, zp 8433, z, z, zp 2, z, zn 309, z, zn 15, z, zp 3146, z, z, z, zp 178, z, zn 222, z, zn 2447, z, zp 4205, z, z, zn 1536245, z, zn 2125, z, zn 581, z, zp 798, z, zp 4987],
      z2 := compactPDWitness 3 (zp 1) [zp 2720, z, z, zp 11327200, z, zp 56160] [zp 42, z, zp 3365, z, z, zp 235],
      z3 := compactPDWitness 2 (zp 1) [zp 2720, z, zp 2720] [zp 42, z, zp 42],
      mu := [z, z, z],
      nu := [zp 767680, zp 176475360, z, zp 305826240, z, z, zp 59443040, z, z] },
    hi := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 158540000, zn 158526199, z, z, z, z, z, z, z, z, z, zp 158540000, z, z, z, z, z, z, z, z, z, zp 1041204624, z, zp 480119512, z, zp 172321600, z, zp 2203200, z, zn 1234880031, zp 4529312, z, zp 2105856, z, zp 14808000, z, zp 2674400, z, zp 232726881, z, zp 81615200, z, zp 6517600, z, zn 564059275, zp 1012378, z, zp 7301600, z, zp 994400, z, zp 28942800, z, zp 1411400, z, zn 203355199, zp 57885600, z, zp 2829600, z, zp 2692800, z, z, zp 5385600, z, zp 1467165600] [zp 201457, zn 201445, zp 2171, z, z, zp 516282, z, z, z, zp 34034, z, z, zp 238069, z, zp 53854, z, z, z, zp 15840, z, zp 2662, z, z, zp 85446, z, zp 10240, z, zp 1511, z, z, z, zp 111383, z, zp 39401, z, zp 29306, z, z, zp 1092, z, zp 26153, z, zp 119, z, zp 1733, z, z, z, zp 20116, z, zn 24065, z, zn 19382, z, zp 4241, z, z, zn 612318, z, zp 25528, z, zn 11, z, zp 755, z, zp 2556],
      z2 := compactPDWitness 3 (zp 1) [zp 13600, z, z, zp 80965600, z, zp 317600] [zp 94, z, zp 8998, z, z, zp 559],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, z],
      nu := [zp 3838400, zp 882376800, z, zp 1567983200, z, z, zp 317783200, z, z] } }
]
private theorem nearBall3D_batch2_valid : checkTransverseCellBatch nearBall3DSpec nearBall3D_batch2 = true := rfl

def nearBall3DCerts : List CellPairCert := nearBall3D_batch0 ++ nearBall3D_batch1 ++ nearBall3D_batch2

theorem nearBall3DCerts_valid : checkTransverseCellBatch nearBall3DSpec nearBall3DCerts = true :=
  (checkTransverseCellBatch_append (checkTransverseCellBatch_append nearBall3D_batch0_valid nearBall3D_batch1_valid) nearBall3D_batch2_valid)

def nearBall3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.splitM (qmk (zp 1) 2) (.leaf 1) (.splitP (qint (zp 2)) (.splitP (qint (zp 1)) (.splitC (qmk (zp 1) 2) (.leaf 2) (.leaf 3)) (.splitC (qmk (zp 1) 2) (.splitM (qmk (zp 3) 4) (.leaf 4) (.splitP (qmk (zp 3) 2) (.splitM (qmk (zp 7) 8) (.leaf 5) (.leaf 6)) (.splitM (qmk (zp 7) 8) (.leaf 7) (.leaf 8)))) (.leaf 9))) (.leaf 10))) (.leaf 0))

theorem nearBall3D_spec_ok : checkIntervalSpecB nearBall3DSpec = true := rfl
theorem nearBall3D_cover_ok : checkCoverTreeB (nearBall3DCerts.map CellPairCert.cell) fullParameterDomainBox nearBall3DTree = true := rfl

theorem nearBall3D_excludes_all_cells {x : ℝ}
    (hxLo : ((nearBall3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((nearBall3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified nearBall3DSpec nearBall3DCerts x :=
  certified_transverse_interval_of_batch nearBall3D_spec_ok nearBall3D_cover_ok nearBall3DCerts_valid hxLo hxHi

def postBall3DSpec : IntervalSpec :=
  { xLo := qmk (zp 41) 20, xHi := qmk (zp 11) 5,
    tLo := qmk (zp 109) 50, tHi := qmk (zp 447) 200,
    beta := qmk (zp 3) 2,
    alpha := (qint (zp 1), qmk (zp 3) 4),
    gamma := (qint (zp 1), qmk (zp 1) 4) }

private def postBall3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 338998400, zn 338944479, zn 6399, z, zn 1599, z, z, z, z, z, zp 9600, zp 339001600, z, z, z, z, z, z, z, z, z, zp 3797666880, z, zp 877674320, z, zp 315568000, z, zp 47398400, z, zn 5426954799, zp 3507904, z, zp 2202128, z, zp 7052800, z, zp 9318400, z, zp 209097730, z, zp 75651200, z, zp 697600, z, zn 1295193999, zp 1764171, z, zp 8022400, z, zp 4185600, z, zp 27467200, z, zn 557599, z, zn 468911999, zp 54934400, z, zn 1087999, z, zp 17608000, z, z, zp 35216000, z, zp 8025868800] [zp 294583, zn 294551, zp 4378, zn 5, zn 373, zp 986001, z, z, z, zp 29890, zn 0, zn 93, zp 227875, z, zp 39969, z, z, z, zp 18861, z, zp 9553, z, z, zp 81932, z, zp 17423, z, zp 3238, z, z, z, zp 60406, z, zp 95718, z, zp 35323, z, z, zp 12306, z, zn 65692, z, zn 1987, z, zp 5662, z, z, z, zp 79810, z, zn 45405, z, zn 21327, z, zp 11151, zp 8, zp 561, zn 1409024, z, zn 262414, z, zn 7576, z, zp 15178, z, zp 10767],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 143484800, z, zp 857600] [zp 188, z, zp 11978, z, z, zp 916],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 12800],
      nu := [zp 2972800, zp 3616825600, z, zp 10361552000, z, zp 636403200, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 172128000, zn 172102159, z, z, z, z, z, z, z, z, z, zp 172128000, z, z, z, z, z, z, z, z, z, zp 2170095360, z, zp 513430240, z, zp 193910400, z, z, z, zn 2623822399, zp 1835704, z, zp 1275978, z, zp 7904000, z, zp 16000, z, zp 121502735, z, zp 45878400, z, z, z, zn 620787199, zp 928071, z, zp 5587200, z, zp 6400, z, zp 17353600, z, zn 399, z, zn 234455999, zp 34707200, z, zp 12800, z, zp 27200, z, z, zp 54400, z, zp 3172480000] [zp 209911, zn 209889, zp 2932, z, z, zp 745347, z, z, z, zp 21625, z, z, zp 176345, z, zp 2204, z, z, z, zp 15105, z, zp 2664, z, z, zp 66601, z, zp 33, z, zp 2115, z, z, z, zp 93570, z, zp 6344, z, zp 9331, z, z, z, z, z, z, zn 47, z, zp 2155, z, z, z, zp 189, z, zn 458, z, zn 1235, z, zp 3136, z, z, zn 901188, z, zn 644, z, zn 173, z, zn 3, z, zp 3223],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, z, z, zp 58187200, z, zp 201600] [zp 133, z, zp 7627, z, z, zp 438],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, z],
      nu := [zp 1486400, zp 1808412800, z, zp 4966297600, z, zp 339806400, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 444803200, zn 763393951, zp 3200, z, zn 2399, z, zn 12799, z, zp 73600, z, zp 620457600, zp 1310384000, zn 19199, z, z, z, zp 12800, z, zn 127999, z, zn 1064986623, zp 1159232, z, zp 67408, z, zp 400000, z, zp 284800, z, zn 331023, zp 147264, z, zp 43248, z, zp 176000, z, zp 131200, z, zp 64777, z, zp 25600, z, zp 19200, z, zn 63855, zp 74061, z, zp 80000, z, zp 64000, z, zp 196800, z, zp 103200, z, zn 143999, zp 393600, z, zp 233600, z, zp 128000, z, z, zp 256000, z, zp 866003200] [zp 84360, zn 144787, zp 1494, zp 1, zn 146, zp 4272, z, z, z, zp 1441, z, zn 43, zp 251, z, zp 832, z, z, z, zp 480, z, zp 822, zn 1, zn 97, zp 1495, z, zp 36, z, zp 790, z, z, z, zp 1954, z, zp 416, z, zp 1424, zp 14, zn 17, zp 1066, z, zp 47, z, zp 68, z, zp 790, z, z, z, zp 1457, z, zp 395, z, zp 511, z, zp 1131, zp 117678, zn 897, zn 1286, z, zn 822, z, zn 192, z, zn 296, z, zp 2075],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 22400, z, zp 444800, z, zp 134400] [zp 189, zp 118, zp 642, z, z, zp 340],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 6399],
      nu := [zp 124800, zp 982400, zp 16384409600, z, z, z, zp 8140288000, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 1242052800, zn 1250163791, z, z, z, z, zn 662399, z, zp 195200, z, zp 142430400, zp 1258380800, zp 1600, z, z, z, zp 665600, z, zn 196799, z, zn 143363583, zp 606632, z, zp 64458, z, zn 35199, z, zp 168000, z, zn 77583, zp 77064, z, zp 23398, z, zp 1600, z, zp 78400, z, zp 34077, z, zn 3199, z, zp 19200, z, zn 8595, zp 38961, z, zp 6400, z, zp 35200, z, zp 29600, z, zn 9999, z, zn 71999, zp 59200, z, zn 6399, z, zp 76000, z, z, zp 152000, z, zp 16369600] [zp 563882, zn 567568, zp 3000, z, zp 137, zp 12370, z, z, z, zp 4178, z, z, zp 1334, z, zp 2161, z, z, z, zp 1434, z, zp 2376, zn 300, zn 95, zn 726, z, zp 70, z, zp 2161, z, z, z, zp 98, z, zp 630, z, zp 3532, zp 89, zn 27, zp 3477, z, zp 128, z, zn 6, z, zp 2251, z, z, z, zp 4804, z, zp 894, z, zn 756, z, zp 3491, zp 64663, zn 173, zn 1603, z, zn 27, z, zn 77, z, zn 68, z, zp 2111],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zn 1599, z, zp 174400, z, zp 68800] [zp 133, zn 11, zp 406, z, z, zp 243],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, z],
      nu := [zp 62400, zp 491200, zp 8192204800, z, z, z, zp 2558366400, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 623500800, zn 815806039, zp 1600, z, zp 400, z, zn 204799, z, zp 128000, z, zp 526163200, zp 1067561600, zn 6399, z, z, z, zp 265600, z, zn 169599, z, zn 688503503, zp 1045952, z, zp 69488, z, zp 512000, z, zp 521600, z, zn 203775, zp 336064, z, zp 180048, z, zp 400000, z, zp 406400, z, zp 58447, z, zp 35200, z, zp 35200, z, zn 14403, zp 169011, z, zp 252800, z, zp 262400, z, zp 318400, z, zp 269600, z, zn 278399, zp 636800, z, zp 566400, z, zp 329600, z, z, zp 659200, z, zp 444156800] [zp 399514, zn 522750, zp 4798, zp 1, zn 229, zp 16223, z, z, z, zp 9028, z, zp 28, zp 1097, z, zp 3037, z, z, z, zp 5106, z, zp 3558, zn 130, zn 126, zp 8078, z, zp 51, z, zp 3419, z, z, z, zp 11343, z, zp 1912, z, zp 5115, zp 82, zn 112, zp 8229, z, zn 3, z, zp 743, z, zp 3398, z, z, z, zp 11525, z, zp 2342, z, zp 1916, z, zp 4717, zp 337154, zn 1982, zn 3264, z, zn 44, z, zn 262, z, zn 238, z, zp 3488],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 6400, z, zp 384000, z, zp 144000] [zp 188, zp 34, zp 603, z, z, zp 354],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 284800, zp 886400, zp 10592361600, z, z, z, zp 13992121600, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 4) [zp 1147008000, zn 1150680834, z, z, z, z, zn 1798399, z, zp 398400, z, zp 92384000, zp 1154419200, zp 1600, z, z, z, zp 1804800, z, zn 398399, z, zn 92683163, zp 547352, z, zp 35238, z, zn 27199, z, zp 182400, z, zn 91275, zp 175864, z, zp 94298, z, zp 8000, z, zp 148800, z, zp 30747, z, zn 1599, z, zp 12800, z, zn 1938, zp 88911, z, zp 12800, z, zp 89600, z, zp 31200, z, zn 9999, z, zn 139199, zp 62400, z, zn 6399, z, zp 90400, z, z, zp 180800, z, zp 7496000] [zp 135469, zn 135903, zp 754, z, zp 34, zp 2934, z, z, z, zp 1634, z, z, zp 192, z, zp 557, z, z, z, zp 924, z, zp 651, zn 211, zp 13, zn 147, z, zp 5, z, zp 535, z, z, z, zp 78, z, zp 203, z, zp 898, zp 47, zp 27, zp 994, z, zp 25, z, zn 4, z, zp 556, z, z, z, zp 1457, z, zp 134, z, zn 271, z, zp 729, zp 10911, zn 54, zn 496, z, zp 116, z, zp 31, z, zn 36, z, zp 685],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zn 1599, z, zp 203200, z, zp 75200] [zp 133, zn 11, zp 440, z, z, zp 256],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, z],
      nu := [zp 142400, zp 443200, zp 5296180800, z, z, z, zp 5874593600, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 123056000, zn 131945303, zp 40000, z, zn 15599, z, zp 5104000, z, zp 129497600, z, zp 92467200, zp 141593600, zn 111999, z, z, z, zn 5484799, z, zn 139036799, z, zn 99188023, zp 1752018688, z, zp 414036672, z, zp 298521600, z, zp 3059193600, z, zn 55723103, zp 2298915648, z, zp 1630249136, z, zp 482816000, z, zp 5018460800, z, zp 97901468, z, zp 70547200, z, zp 722944000, z, zn 13187375, zp 1156154877, z, zp 342355200, z, zp 3558899200, z, zp 51131200, z, zp 526624800, z, zn 5663999, zp 102262400, z, zp 1053276800, z, zp 5478049600, z, z, zp 10956099200, z, zp 71340800] [zp 177476, zn 190323, zp 4469, zp 58, zn 3958, zp 669699, z, z, z, zp 767149, zn 22, zn 957, zp 158265, z, zp 3092, z, z, z, zp 544019, z, zp 3774, zp 7362, zn 646, zp 114109, z, zp 79, z, zp 3084, z, z, z, zp 161117, z, zn 2089, z, zp 14541, zp 186794, zn 9404, zp 1169340, z, zp 1219, z, zp 823, z, zp 6140, z, z, z, zp 1674676, z, zp 6002, z, zn 11525, z, zp 7025, zp 133379, zn 1525, zn 21320, z, zn 6, z, zp 2, z, zp 507, z, zp 3380],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 137600, z, zp 47936000, z, zp 187875200] [zp 188, zp 730, zp 6884, z, z, zp 13706],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 79999],
      nu := [zp 1948233600, zp 1484761600, zp 3051939200, z, zp 87520000, z, z, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 624608000, zn 624582738, zp 800, z, zp 1800, z, zn 404799, z, zp 19312000, z, zp 13352000, zp 624611200, zp 6400, z, z, z, zp 408000, z, zn 19302399, z, zn 13352233, zp 916840288, z, zp 217222872, z, zp 224780800, z, zp 1183324800, z, zn 10853263, zp 1203034248, z, zp 855361286, z, zp 362030400, z, zp 1929587200, z, zp 51502668, z, zp 53252800, z, zp 280782400, z, zn 2288515, zp 608214177, z, zp 257515200, z, zp 1371899200, z, zp 55140800, z, zp 289873200, z, zn 2831999, zp 110281600, z, zp 579760000, z, zp 1547841600, z, z, zp 3095683200, z, zp 9723200] [zp 399872, zn 399860, zp 3023, zp 1, zp 610, zp 484467, z, z, z, zp 554954, zp 1, zp 152, zp 114784, z, zp 2654, z, z, z, zp 394577, z, zp 3033, zn 258, zp 272, zp 118777, z, zn 388, z, zp 2322, z, z, z, zp 167004, z, zp 9155, z, zp 15986, zp 12364, zp 770, zp 625286, z, zp 40491, z, zn 18751, z, zp 55836, z, z, z, zp 890117, z, zn 4547, z, zn 12082, z, zp 4232, zp 8548, zn 48, zn 5734, z, zp 27290, z, zn 13330, z, zp 38065, z, zp 3077],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zn 7999, z, zp 23974400, z, zp 93828800] [zp 133, zn 59, zp 4895, z, z, zp 9686],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zn 1599],
      nu := [zp 974116800, zp 742380800, zp 1525969600, z, zp 7675200, z, zp 110420800, z, z] } }
]
private theorem postBall3D_batch0_valid : checkTransverseCellBatch postBall3DSpec postBall3D_batch0 = true := rfl

private def postBall3D_batch1 : List CellPairCert := [
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 5882419200, zn 6689356327, zp 1600, z, zp 400, z, zn 191999, z, zp 294400, z, zp 3185158400, zp 7607107200, zn 6399, z, z, z, zp 214400, z, zn 335999, z, zn 3622122583, zp 1151680, z, zp 108720, z, zp 528000, z, zp 1094400, z, zn 157519, zp 808064, z, zp 516448, z, zp 640000, z, zp 1292800, z, zp 64355, z, zp 51200, z, zp 108800, z, zn 15859, zp 406386, z, zp 435200, z, zp 886400, z, zp 307200, z, zp 525600, z, zn 179199, zp 614400, z, zp 1078400, z, zp 1144000, z, z, zp 2288000, z, zp 1724761600] [zp 1227149, zn 1395490, zp 4507, z, zn 259, zp 17036, z, z, z, zp 14224, z, zp 26, zp 1634, z, zp 3045, z, z, z, zp 9295, z, zp 3622, zn 39, zn 223, zp 7931, z, zp 50, z, zp 3341, z, z, z, zp 11518, z, zp 1202, z, zp 4318, zp 61, zn 68, zp 16444, z, zp 323, z, zp 1230, z, zp 4037, z, z, z, zp 23267, z, zp 2944, z, zp 1051, z, zp 5485, zp 664467, zn 1156, zn 2397, z, zn 54, z, zn 149, z, zn 311, z, zp 3208],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 6400, z, zp 358400, z, zp 179200] [zp 188, zp 34, zp 582, z, z, zp 400],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 684800, zp 976000, zp 6479222400, z, z, z, z, zp 5980796800, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 3297228800, zn 3500466852, zn 3199, z, zp 800, z, zn 185599, z, zp 248000, z, zp 1175491200, zp 3716289600, zp 11200, z, z, z, zp 200000, z, zn 255999, z, zn 1247959793, zp 602680, z, zp 61870, z, zp 158400, z, zp 587200, z, zn 87899, zp 422864, z, zp 272348, z, zp 198400, z, zp 694400, z, zp 33855, z, zp 17600, z, zp 64000, z, zn 8534, zp 213786, z, zp 137600, z, zp 476800, z, zp 70400, z, zp 162000, z, zn 89599, zp 140800, z, zp 337600, z, zp 625600, z, z, zp 1251200, z, zp 419118400] [zp 918743, zn 975375, zp 3127, zn 0, zp 639, zp 12312, z, z, z, zp 10293, z, zp 70, zp 1283, z, zp 2172, z, z, z, zp 6773, z, zp 2560, zn 51, zp 242, zp 3281, z, zp 129, z, zp 2209, z, z, z, zp 4934, z, zp 705, z, zp 2984, zp 69, zp 597, zp 12179, z, zp 331, z, zp 602, z, zp 2950, z, z, z, zp 17270, z, zp 1987, z, zn 62, z, zp 3976, zp 327541, zn 739, zn 1765, z, zp 27, z, zn 12, z, zn 233, z, zp 2305],
      z2 := compactPDWitness 3 (zp 1) [zp 28800, zn 12799, z, zp 177600, z, zp 89600] [zp 138, zn 92, zp 399, z, z, zp 283],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 6400],
      nu := [zp 342400, zp 488000, zp 3239611200, zp 51200, z, z, z, zp 2325840000, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 1) [zp 623478400, zn 815777199, zp 1600, z, zp 400, z, zn 271999, z, zp 294400, z, zp 526147200, zp 1067529600, zn 6399, z, z, z, zp 352000, z, zn 387199, z, zn 688482911, zp 1227200, z, zp 132400, z, zp 614400, z, zp 649600, z, zn 444719, zp 400256, z, zp 226592, z, zp 486400, z, zp 512000, z, zp 68575, z, zp 70400, z, zp 73600, z, zn 50699, zp 201294, z, zp 313600, z, zp 336000, z, zp 374400, z, zp 340000, z, zn 460799, zp 748800, z, zp 707200, z, zp 414400, z, z, zp 828800, z, zp 444272000] [zp 24969, zn 32670, zp 308, z, zn 13, zp 1100, z, z, z, zp 618, z, zp 2, zp 120, z, zp 190, z, z, z, zp 366, z, zp 222, zn 10, zn 12, zp 559, z, zp 17, z, zp 210, z, z, z, zp 787, z, zp 115, z, zp 315, zp 12, zn 5, zp 591, z, zp 13, z, zp 47, z, zp 212, z, z, z, zp 828, z, zp 147, z, zp 124, z, zp 297, zp 21072, zn 119, zn 406, z, zn 8, z, zn 24, z, zn 34, z, zp 221],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 6400, z, zp 348800, z, zp 147200] [zp 188, zp 34, zp 573, z, z, zp 358],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 3199],
      nu := [zp 339200, zp 1040000, zp 10592044800, z, z, z, zp 13991622400, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 1146665600, zn 1150343849, z, z, z, z, zn 2961599, z, zp 723200, z, zp 92380800, zp 1154089600, zp 3200, z, z, z, zp 2971200, z, zn 724799, z, zn 92680391, zp 642200, z, zp 56550, z, zn 25599, z, zp 216000, z, zn 165539, zp 209456, z, zp 117892, z, zp 11200, z, zp 176000, z, zp 36075, z, zn 1599, z, zp 19200, z, zn 6824, zp 105894, z, zp 17600, z, zp 108800, z, zp 35200, z, zn 10799, z, zn 230399, zp 70400, z, zn 7999, z, zp 103200, z, z, zp 206400, z, zp 7532800] [zp 541797, zn 543538, zp 3089, z, zp 265, zp 12727, z, z, z, zp 7160, z, z, zp 1137, z, zp 2364, z, z, z, zp 4215, z, zp 2644, zn 1398, zp 6, zn 514, z, zp 75, z, zp 2105, z, z, z, zp 400, z, zp 1066, z, zp 3791, zp 342, zp 60, zp 4343, z, zn 10, z, zn 22, z, zp 2254, z, z, z, zp 6293, z, zp 503, z, zn 1345, z, zp 2971, zp 43650, zn 207, zn 3324, z, zp 861, z, zp 154, z, zn 197, z, zp 2968],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, zn 3199, z, zp 208000, z, zp 78400] [zp 133, zn 23, zp 445, z, z, zp 262],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, z],
      nu := [zp 169600, zp 520000, zp 5296022400, z, z, z, zp 5875008000, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 6400,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 801059200, zn 913397987, zn 47999, z, zp 20000, z, zp 83760000, z, zp 240947200, z, zp 483171200, zp 1041612800, zp 144000, z, z, z, zn 95478399, z, zn 274681599, z, zn 551023407, zp 284532928, z, zp 67139632, z, zp 111241600, z, zp 232131200, z, zn 178133551, zp 162269824, z, zp 115015968, z, zp 129670400, z, zp 291299200, z, zp 15899483, z, zp 26259200, z, zp 54793600, z, zn 42023467, zp 81607626, z, zp 91878400, z, zp 206595200, z, zp 52316800, z, zp 115980000, z, zn 19123199, zp 104633600, z, zp 231987200, z, zp 261976000, z, z, zp 523952000, z, zp 403011200] [zp 113211, zn 129089, zp 1140, zn 6, zp 1253, zp 67459, z, z, z, zp 50951, zp 3, zp 320, zp 15918, z, zp 782, z, z, z, zp 36118, z, zp 966, zp 11838, zp 422, zp 26378, z, zp 109, z, zp 819, z, z, z, zp 40720, z, zn 683, z, zp 3910, zp 34053, zp 864, zp 55045, z, zp 129, z, zp 277, z, zp 982, z, z, z, zp 91475, z, zp 1679, z, zn 3047, z, zp 1761, zp 68286, zn 1138, zn 42221, z, zn 123, z, zn 126, z, zn 210, z, zp 895],
      z2 := compactPDWitness 3 (zp 1) [zp 57600, zn 175999, z, zp 7987200, z, zp 13372800] [zp 197, zn 892, zp 2678, z, z, zp 3654],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 96000],
      nu := [zp 137516800, zp 241129600, zp 8477283200, zp 242147200, z, z, zp 14199312000, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 784480000, zn 789102100, zp 16000, z, zp 23200, z, zn 76351999, z, zp 40979200, z, zp 147350400, zp 793859200, zp 224000, z, z, z, zp 76864000, z, zn 41155199, z, zn 148352455, zp 297795056, z, zp 68901564, z, zp 12956800, z, zp 121961600, z, zn 24133223, zp 169833248, z, zp 119723736, z, zp 12275200, z, zp 131107200, z, zp 16728366, z, zp 1868800, z, zp 28886400, z, zn 3164825, zp 85862052, z, zp 13734400, z, zp 90041600, z, zp 9788800, z, zp 298400, z, zn 19123199, zp 19577600, z, zp 624000, z, zp 52752000, z, z, zp 105504000, z, zp 37692800] [zp 112033, zn 112695, zp 1071, zp 2, zp 3588, zp 68932, z, z, z, zp 52125, zp 3, zp 349, zp 15975, z, zp 3471, z, z, z, zp 36750, z, zp 4793, zn 10903, zp 902, zp 2961, z, zn 5092, z, zp 1384, z, z, z, zp 3768, z, zp 16957, z, zp 3351, zp 5852, zp 992, zp 28257, z, zp 3000, z, zn 500, z, zp 890, z, z, z, zp 40244, z, zn 7983, z, zn 1868, z, zp 988, zp 21044, zn 1949, zn 5500, z, zp 10904, z, zn 2113, z, zp 503, z, zp 1506],
      z2 := compactPDWitness 3 (zp 1) [zp 57600, zn 243199, z, zp 11094400, z, zp 15302400] [zp 198, zn 1226, zp 3094, z, z, zp 3909],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 31999],
      nu := [zp 137516800, zp 241129600, zp 8477283200, z, z, z, zp 15380659200, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 7) 8, mHi := qmk (zp 15) 16, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 25600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 250000000, zn 266587451, zp 57600, z, zn 23999, z, zp 2316800, z, zp 267936000, z, zp 184636800, zp 284396800, zn 163199, z, z, z, zn 2483199, z, zn 285945599, z, zn 196916303, zp 831833920, z, zp 196515280, z, zp 97404800, z, zp 1359004800, z, zn 121102039, zp 999790400, z, zp 708956400, z, zp 145091200, z, zp 2238777600, z, zp 46482245, z, zp 23011200, z, zp 321036800, z, zn 28638349, zp 502807725, z, zp 102816000, z, zp 1587680000, z, zp 11481600, z, zp 161621600, z, zn 12473599, zp 22963200, z, zp 323270400, z, zp 2507475200, z, z, zp 5014950400, z, zp 154089600] [zp 252973, zn 269776, zp 4642, zp 58, zn 5612, zp 461426, z, z, z, zp 505907, zn 23, zn 1411, zp 109010, z, zp 3136, z, z, z, zp 358747, z, zp 3822, zp 2345, zn 689, zp 54032, z, zn 14, z, zp 3072, z, z, z, zp 73419, z, zn 4734, z, zp 21478, zp 271142, zn 11704, zp 753803, z, zp 1111, z, zp 691, z, zp 5874, z, z, z, zp 1132870, z, zp 8302, z, zn 17600, z, zp 6984, zp 186846, zn 837, zn 67221, z, zn 78, z, zp 68, z, zp 51, z, zp 3419],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 201600, z, zp 22886400, z, zp 81772800] [zp 190, zp 1063, zp 4662, z, z, zp 9042],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 115199],
      nu := [zp 847280000, zp 704944000, zp 6058963200, z, z, z, zp 9629497600, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 83452800, zn 87541218, zn 387199, z, zp 252000, z, zn 790399, z, zp 56137600, z, zp 50339200, zp 91948800, zp 1689600, z, z, z, zp 1232000, z, zn 57782399, z, zn 53015927, zp 870605840, z, zp 205454660, z, zp 281337600, z, zp 878262400, z, zn 38325459, zp 1046390800, z, zp 743924300, z, zp 429113600, z, zp 1394185600, z, zp 48905490, z, zp 66496000, z, zp 208969600, z, zn 7710324, zp 529020450, z, zp 305648000, z, zp 990848000, z, zp 91008000, z, zp 283784800, z, zn 12473599, zp 182016000, z, zp 567596800, z, zp 930321600, z, z, zp 1860643200, z, zp 35616000] [zp 36537, zn 38334, zp 1138, zn 169, zp 18039, zp 116636, z, z, z, zp 129391, zp 110, zp 3717, zp 27609, z, zp 2469, z, z, z, zp 91991, z, zp 1299, zn 345, zp 5660, zp 37718, z, zp 639, z, zp 808, z, z, z, zp 53063, z, zp 6989, z, zp 6891, zp 24583, zp 15717, zp 118084, z, zp 8976, z, zp 648, z, zp 2947, z, z, z, zp 172400, z, zn 4380, z, zn 5200, z, zp 1408, zp 22044, zn 2798, zn 4791, z, zp 6854, z, zp 348, z, zp 2119, z, zp 1110],
      z2 := compactPDWitness 3 (zp 1) [zp 224000, zn 2038399, z, zp 24393600, z, zp 81737600] [zp 453, zn 4497, zp 2035, z, z, zp 9040],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zp 774400],
      nu := [zp 847280000, zp 704944000, zp 6058963200, z, z, z, zp 12229436800, z, z] } }
]
private theorem postBall3D_batch1_valid : checkTransverseCellBatch postBall3DSpec postBall3D_batch1 = true := rfl

private def postBall3D_batch2 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qmk (zp 3) 2), mLo := qmk (zp 15) 16, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 32598400, zn 34523463, zp 753600, z, zn 281999, z, zn 1766399, z, zp 154332800, z, zp 89804800, zp 36681600, zn 2073599, z, z, z, zp 1817600, z, zn 165907199, z, zn 95088031, zp 1728528192, z, zp 408469648, z, zp 77129600, z, zp 2965728000, z, zn 246423719, zp 2174420928, z, zp 1541961296, z, zp 107881600, z, zp 5025510400, z, zp 96588837, z, zp 18252800, z, zp 698684800, z, zn 59509709, zp 1093544847, z, zp 76435200, z, zp 3563923200, z, zp 3595200, z, zp 123871200, z, zn 15971199, zp 7190400, z, zp 247769600, z, zp 5808329600, z, z, zp 11616659200, z, zp 283596800] [zp 91327, zn 96773, zp 4548, zp 2112, zn 71763, zp 661320, z, z, z, zp 746088, zn 789, zn 16817, zp 156298, z, zp 3092, z, z, z, zp 529083, z, zp 3802, zn 4950, zn 3047, zp 29542, z, zp 46, z, zp 3027, z, z, z, zp 37017, z, zn 4593, z, zp 21089, zp 432615, zn 133348, zp 1132195, z, zp 930, z, zn 333, z, zp 11170, z, z, z, zp 1724369, z, zp 8110, z, zn 17265, z, zp 6954, zp 251734, zp 4118, zn 95748, z, zn 279, z, zn 319, z, zp 4639, z, zp 4405],
      z2 := compactPDWitness 3 (zp 1) [zp 192000, zp 2544000, z, zp 47324800, z, zp 177708800] [zp 416, zp 6121, zp 3136, z, z, zp 13330],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 1507199],
      nu := [zp 1842729600, zp 1464854400, zp 2925785600, z, z, z, z, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 1022707200, zn 1022642417, zp 3200, z, zp 800, z, zp 339200, z, zp 36275200, z, zp 25600000, zp 1022688000, zp 9600, z, z, z, zn 335999, z, zn 36262399, z, zn 25602223, zp 1809095184, z, zp 428587396, z, zp 438288000, z, zp 2257484800, z, zn 73670099, zp 2275771056, z, zp 1618061892, z, zp 685638400, z, zp 3662675200, z, zp 101624274, z, zp 103878400, z, zp 536883200, z, zn 16021844, zp 1150554294, z, zp 487977600, z, zp 2603865600, z, zp 106296000, z, zp 549626400, z, zn 15971199, zp 212592000, z, zp 1099280000, z, zp 2948988800, z, z, zp 5897977600, z, zp 67158400] [zp 127918, zn 127911, zp 1084, z, zp 189, zp 170133, z, z, z, zp 190819, z, zp 12, zp 40306, z, zp 1054, z, z, z, zp 135673, z, zp 1217, zp 42, zp 47, zp 41218, z, zp 666, z, zp 1020, z, z, z, zp 57490, z, zp 6417, z, zp 7409, zp 4537, zp 165, zp 212303, z, zp 31340, z, zp 21744, z, zp 25206, z, z, z, zp 307111, z, zn 3934, z, zn 5683, z, zp 1473, zp 3202, zn 49, zn 6927, z, zp 21736, z, zp 15127, z, zp 17703, z, zp 1138],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zn 9599, z, zp 47372800, z, zp 177532800] [zp 188, zn 50, zp 6881, z, z, zp 13323],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 6399],
      nu := [zp 1842729600, zp 1464854400, zp 2925785600, z, z, z, zp 1274473600, zp 3200, z] } },
  { cell := { pLo := qmk (zp 3) 2, pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 446816000, zn 446763039, z, z, z, z, z, z, z, z, z, zp 446816000, z, z, z, z, z, z, z, z, z, zp 5019176256, z, zp 1186342864, z, zp 521238400, z, zp 169600, z, zn 6258245447, zp 13257536, z, zp 9344752, z, zp 37667200, z, zp 240000, z, zp 280467741, z, zp 123203200, z, zp 6400, z, zn 1479256841, zp 6667389, z, zp 26675200, z, zp 156800, z, zp 54185600, z, zn 2399, z, zn 649939199, zp 108371200, z, zp 22400, z, zp 288000, z, z, zp 576000, z, zp 7803523200] [zp 338202, zn 338174, zp 4232, z, z, zp 1133536, z, z, z, zp 58218, z, z, zp 267926, z, zp 3291, z, z, z, zp 41091, z, zp 3707, z, z, zp 117717, z, zp 138, z, zp 3080, z, z, z, zp 165633, z, zp 6139, z, zp 16324, z, z, zp 38, z, zn 2620, z, zn 1545, z, zp 7737, z, z, z, zp 1055, z, zn 869, z, zn 10029, z, zp 6355, z, z, zn 1413373, z, zn 3089, z, zn 1680, z, zp 5614, z, zp 5205],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 136902400, z, zp 1196800] [zp 188, z, zp 11700, z, z, zp 1085],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, z],
      nu := [zp 11235200, zp 4253539200, z, zp 9898694400, z, z, zp 701081600, z, z] },
    hi := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 4) [zp 381753600, zn 381700319, z, z, z, z, z, z, z, z, z, zp 381753600, z, z, z, z, z, z, z, z, z, zp 5253120912, z, zp 1217357028, z, zp 716172800, z, zp 9388800, z, zn 4780601595, zp 13875472, z, zp 9749004, z, zp 47833600, z, zp 7801600, z, zp 295089282, z, zp 168275200, z, zp 12995200, z, zn 1097659518, zp 7014978, z, zp 35356800, z, zp 4412800, z, zp 98104000, z, zp 3210400, z, zn 649939199, zp 196208000, z, zp 6448000, z, zp 9128000, z, z, zp 18256000, z, zp 4358742400] [zp 78152, zn 78144, zp 1064, z, z, zp 289913, z, z, z, zp 14890, z, z, zp 67185, z, zp 14400, z, z, z, zp 10476, z, zp 1489, z, z, zp 39525, z, zp 2565, z, zp 765, z, z, z, zp 51398, z, zp 18326, z, zp 12704, z, z, zp 518, z, zp 12021, z, zp 61, z, zp 988, z, z, z, zp 8383, z, zn 11560, z, zn 9116, z, zp 2178, z, z, zn 263835, z, zp 11333, z, zn 24, z, zp 479, z, zp 1150],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 191846400, z, zp 1315200] [zp 188, z, zp 13850, z, z, zp 1138],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, z],
      nu := [zp 11235200, zp 4253539200, z, zp 8260217600, z, z, zp 774492800, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 4082384000, zn 4695326239, zp 51200, z, zn 22399, z, zp 348236800, z, zp 909024000, z, zp 2452732800, zp 5400422400, zn 159999, z, z, z, zn 400569599, z, zn 1045603199, z, zn 2820962687, zp 1019308544, z, zp 240831936, z, zp 418124800, z, zp 813987200, z, zn 683863295, zp 540236096, z, zp 383050672, z, zp 464832000, z, zp 959062400, z, zp 56958184, z, zp 98793600, z, zp 192323200, z, zn 161604863, zp 271691829, z, zp 329456000, z, zp 680240000, z, zp 201281600, z, zp 411452000, z, zn 71321599, zp 402563200, z, zp 822931200, z, zp 852508800, z, z, zp 1705017600, z, zp 1932572800] [zp 1022294, zn 1175789, zp 4590, zp 13, zn 5639, zp 510790, z, z, z, zp 371881, zn 5, zn 1436, zp 120685, z, zp 3097, z, z, z, zp 263689, z, zp 4076, zp 87204, zn 2543, zp 209527, z, zp 361, z, zp 3237, z, z, z, zp 319986, z, zn 8860, z, zp 24118, zp 227635, zn 5060, zp 407896, z, zp 539, z, zp 761, z, zp 3756, z, z, z, zp 660210, z, zp 12586, z, zn 19755, z, zp 7297, zp 614206, zp 2451, zn 342729, z, zn 450, z, zn 668, z, zn 959, z, zp 3629],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, zp 195200, z, zp 27990400, z, zp 44252800] [zp 189, zp 1031, zp 5187, z, z, zp 6651],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, zn 102399],
      nu := [zp 457827200, zp 863820800, zp 4584396800, zp 955948800, z, z, z, zp 4747968000, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 16) [zp 2262313600, zn 2397636199, zn 791999, z, zp 174800, z, zp 63134400, z, zp 466436800, z, zp 880691200, zp 2541144000, zp 2430400, z, z, z, zn 66555199, z, zn 493305599, z, zn 934273407, zp 533409344, z, zp 124063536, z, zp 140281600, z, zp 423323200, z, zn 230834975, zp 282708296, z, zp 200984022, z, zp 144393600, z, zp 494699200, z, zp 29963784, z, zp 33001600, z, zp 99851200, z, zn 52359623, zp 142927929, z, zp 102772800, z, zp 351641600, z, zp 38816800, z, zp 124854800, z, zn 35660799, zp 77633600, z, zp 249723200, z, zp 434026400, z, z, zp 868052800, z, zp 443822400] [zp 761019, zn 806542, zp 4293, zn 265, zp 94873, zp 357141, z, z, z, zp 269019, zp 59, zp 11047, zp 85995, z, zp 12302, z, z, z, zp 191258, z, zp 2787, zp 21238, zp 21223, zp 94932, z, zp 3985, z, zp 2308, z, z, z, zp 137406, z, zp 10726, z, zp 29606, zp 156905, zp 61629, zp 287185, z, zp 14262, z, zp 1086, z, zp 3337, z, z, z, zp 470759, z, zn 5764, z, zn 23444, z, zp 4718, zp 296257, zn 53614, zn 150999, z, zp 12680, z, zp 482, z, zp 1087, z, zp 3251],
      z2 := compactPDWitness 3 (zp 1) [zp 449600, zn 2803199, z, zp 18577600, z, zp 22094400] [zp 664, zn 4223, zp 854, z, z, zp 4699],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, zp 1584000],
      nu := [zp 228913600, zp 431910400, zp 2292198400, zp 373526400, z, z, z, zp 1748206400, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qint (zp 4)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 3200,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 383443200, zn 383389919, z, z, z, z, z, z, z, z, z, zp 383443200, z, z, z, z, z, z, z, z, z, zp 4753107968, z, zp 1106529792, z, zp 340102400, z, zp 98595200, z, zn 6317464223, zp 14027840, z, zp 9826480, z, zp 13001600, z, zp 37718400, z, zp 265600048, z, zp 80032000, z, zp 1545600, z, zn 1519347215, zp 7054785, z, zp 10969600, z, zp 25254400, z, zp 24481600, z, zp 4748000, z, zn 457286399, zp 48963200, z, zp 9523200, z, zp 59803200, z, z, zp 119606400, z, zp 8694444800] [zp 313300, zn 313270, zp 4249, z, z, zp 1103083, z, z, z, zp 59888, z, z, zp 256800, z, zp 45197, z, z, z, zp 42005, z, zp 6082, z, z, zp 78930, z, zp 4845, z, zp 3045, z, z, z, zp 55578, z, zp 77885, z, zp 58095, z, z, zp 22882, z, zn 121254, z, zn 1003, z, zp 8808, z, z, z, zp 161234, z, zn 50564, z, zn 44492, z, zp 9040, z, z, zn 1466137, z, zn 275432, z, zn 2845, z, zp 16698, z, zp 7944],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 163494400, z, zp 1388800] [zp 188, z, zp 12786, z, z, zp 1170],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, z],
      nu := [zp 11888000, zp 4028057600, z, zp 9012892800, z, z, zp 631936000, z, z] },
    hi := {
      certScale := zp 26843545600,
      z1 := compactPDWitness 11 (zp 4) [zp 189540800, zn 189514159, z, z, z, z, z, z, z, z, z, zp 189540800, z, z, z, z, z, z, z, z, z, zp 2487325568, z, zp 588690592, z, zp 223619200, z, zp 499200, z, zn 2544596543, zp 7340840, z, zp 5169630, z, zp 16558400, z, zp 956800, z, zp 139723248, z, zp 53041600, z, zp 587200, z, zn 601852655, zp 3711285, z, zp 11998400, z, zp 492800, z, zp 20168000, z, zp 194000, z, zn 228643199, zp 40336000, z, zp 401600, z, zp 626400, z, z, zp 1252800, z, zp 2603675200] [zp 55068, zn 55062, zp 752, z, z, zp 199492, z, z, z, zp 10831, z, z, zp 47215, z, zp 2481, z, z, z, zp 7637, z, zp 957, z, z, zp 17935, z, zp 749, z, zp 563, z, z, z, zp 24461, z, zp 5403, z, zp 4208, z, z, zp 40, z, zp 3025, z, zp 216, z, zp 826, z, z, z, zp 1413, z, zn 3038, z, zn 2786, z, zp 949, z, z, zn 204085, z, zp 2546, z, zp 187, z, zp 521, z, zp 862],
      z2 := compactPDWitness 3 (zp 1) [zp 27200, z, z, zp 66281600, z, zp 672000] [zp 133, z, zp 8141, z, z, zp 814],
      z3 := compactPDWitness 2 (zp 1) [zp 27200, z, zp 27200] [zp 133, z, zp 133],
      mu := [z, z, z],
      nu := [zp 5944000, zp 2014028800, z, zp 4391875200, z, z, zp 380379200, z, z] } }
]
private theorem postBall3D_batch2_valid : checkTransverseCellBatch postBall3DSpec postBall3D_batch2 = true := rfl

def postBall3DCerts : List CellPairCert := postBall3D_batch0 ++ postBall3D_batch1 ++ postBall3D_batch2

theorem postBall3DCerts_valid : checkTransverseCellBatch postBall3DSpec postBall3DCerts = true :=
  (checkTransverseCellBatch_append (checkTransverseCellBatch_append postBall3D_batch0_valid postBall3D_batch1_valid) postBall3D_batch2_valid)

def postBall3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.splitM (qmk (zp 1) 2) (.leaf 1) (.splitP (qint (zp 2)) (.splitP (qint (zp 1)) (.splitM (qmk (zp 3) 4) (.leaf 2) (.splitC (qmk (zp 1) 2) (.leaf 3) (.leaf 4))) (.splitM (qmk (zp 3) 4) (.leaf 5) (.splitM (qmk (zp 7) 8) (.leaf 6) (.splitC (qmk (zp 1) 2) (.splitP (qmk (zp 3) 2) (.splitM (qmk (zp 15) 16) (.leaf 7) (.leaf 8)) (.leaf 9)) (.leaf 10))))) (.leaf 11))) (.leaf 0))

theorem postBall3D_spec_ok : checkIntervalSpecB postBall3DSpec = true := rfl
theorem postBall3D_cover_ok : checkCoverTreeB (postBall3DCerts.map CellPairCert.cell) fullParameterDomainBox postBall3DTree = true := rfl

theorem postBall3D_excludes_all_cells {x : ℝ}
    (hxLo : ((postBall3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((postBall3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified postBall3DSpec postBall3DCerts x :=
  certified_transverse_interval_of_batch postBall3D_spec_ok postBall3D_cover_ok postBall3DCerts_valid hxLo hxHi

def thompson3DSpec : IntervalSpec :=
  { xLo := qmk (zp 11) 5, xHi := qmk (zp 7) 3,
    tLo := qmk (zp 447) 200, tHi := qmk (zp 471) 200,
    beta := qmk (zp 3) 2,
    alpha := (qint (zp 1), qmk (zp 3) 4),
    gamma := (qint (zp 1), qmk (zp 1) 4) }

private def thompson3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 9600,
    lo := {
      certScale := zp 53687091200,
      z1 := compactPDWitness 11 (zp 16) [zp 330032000, zn 329982239, z, z, z, z, z, z, z, z, z, zp 330032000, z, z, z, z, z, z, z, z, z, zp 4055473920, z, zp 949625280, z, zp 277500800, z, zp 35030400, z, zn 5517003519, zp 2580656, z, zp 1597892, z, zp 4963200, z, zp 6848000, z, zp 227064295, z, zp 66748800, z, zp 595200, z, zn 1320961599, zp 1304694, z, zp 5811200, z, zp 3027200, z, zp 19716800, z, zn 501599, z, zn 388595199, zp 39433600, z, zn 975999, z, zp 12820800, z, z, zp 25641600, z, zp 7687590400] [zp 290661, zn 290631, zp 4069, z, z, zp 1018919, z, z, z, zp 25616, z, z, zp 238590, z, zp 34623, z, z, z, zp 15969, z, zp 8634, z, z, zp 69721, z, zp 13082, z, zp 3299, z, z, z, zp 49601, z, zp 80569, z, zp 33749, z, z, zp 8801, z, zn 56248, z, zn 1886, z, zp 5719, z, z, z, zp 68437, z, zn 36819, z, zn 20083, z, zp 10822, z, z, zn 1386127, z, zn 215165, z, zn 7055, z, zp 14608, z, zp 10397],
      z2 := compactPDWitness 3 (zp 1) [zp 54400, z, z, zp 128486400, z, zp 675200] [zp 188, z, zp 11334, z, z, zp 810],
      z3 := compactPDWitness 2 (zp 1) [zp 54400, z, zp 54400] [zp 188, z, zp 188],
      mu := [z, z, z],
      nu := [zp 2089600, zp 3379561600, z, zp 10567692800, z, zp 585171200, z, z] },
    hi := {
      certScale := zp 161061273600,
      z1 := compactPDWitness 11 (zp 4) [zp 960720000, zn 960562079, z, z, z, z, z, z, z, z, z, zp 960720000, z, z, z, z, z, z, z, z, z, zp 13518246400, z, zp 3216889600, z, zp 975792000, z, z, z, zn 16150135999, zp 8494224, z, zp 5895468, z, zp 34195200, z, zp 105600, z, zp 765681925, z, zp 232204800, z, z, z, zn 3843236399, zp 4337226, z, zp 24259200, z, zp 38400, z, zp 70598400, z, zn 2399, z, zn 1165785599, zp 141196800, z, zp 76800, z, zp 163200, z, z, zp 326400, z, zp 19294838400] [zp 123978, zn 123964, zp 1815, z, z, zp 465071, z, z, z, zp 11620, z, z, zp 110672, z, zp 1338, z, z, z, zp 8118, z, zp 1619, z, z, zp 33571, z, zn 22, z, zp 1309, z, z, z, zp 47084, z, zp 3668, z, zp 5282, z, z, z, z, z, z, zn 28, z, zp 1315, z, z, z, zp 145, z, zn 349, z, zn 820, z, zp 1878, z, z, zn 555618, z, zn 353, z, zn 131, z, zn 2, z, zp 2053],
      z2 := compactPDWitness 3 (zp 1) [zp 163200, z, z, zp 325344000, z, zp 950400] [zp 326, z, zp 18036, z, z, zp 945],
      z3 := compactPDWitness 2 (zp 1) [zp 163200, z, zp 163200] [zp 326, z, zp 326],
      mu := [z, z, z],
      nu := [zp 6268800, zp 10138684800, z, zp 30745891200, z, zp 1936896000, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 4800,
    lo := {
      certScale := zp 13421772800,
      z1 := compactPDWitness 11 (zp 16) [zp 5036800, zn 5703643, zp 382800, z, zn 140299, z, zp 6661600, z, zp 16361600, z, zp 12953600, zp 6490400, zn 1106399, z, z, z, zn 7914399, z, zn 19515199, z, zn 14670403, zp 531866088, z, zp 126005722, z, zp 277250400, z, zp 742322400, z, zn 29292815, zp 720287568, z, zp 512133276, z, zp 469187200, z, zp 1250734400, z, zp 29877093, z, zp 65388800, z, zp 175142400, z, zn 7536563, zp 364153482, z, zp 333599200, z, zp 889308800, z, zp 152855600, z, zp 407329400, z, zp 1422400, zp 305711200, z, zp 814665600, z, zp 1085968800, z, z, zp 2171937600, z, zp 35142400] [zp 35893, zn 40679, zp 2346, zp 2730, zn 73383, zp 361613, z, z, z, zp 429409, zn 1000, zn 17350, zp 85691, z, zp 1557, z, z, z, zp 305317, z, zp 1878, zp 47513, zn 39738, zp 187853, z, zp 170, z, zp 2085, z, z, z, zp 279714, z, zn 94, z, zp 4570, zp 116697, zn 105959, zp 503135, z, zp 423, z, zp 2551, z, zp 3095, z, z, z, zp 745647, z, zp 2162, z, zn 2962, z, zp 3395, zp 92390, zp 1212, zn 21188, z, zn 104, z, zp 1461, z, zp 1331, z, zp 2250],
      z2 := compactPDWitness 3 (zp 1) [zp 143200, zp 1342400, z, zp 13921600, z, zp 56164800] [zp 372, zp 3608, zp 948, z, z, zp 7494],
      z3 := compactPDWitness 2 (zp 1) [zp 13600, z, zp 13600] [zp 94, z, zp 94],
      mu := [z, z, zn 765599],
      nu := [zp 583228800, zp 430660800, zp 838308800, z, z, z, z, z, z] },
    hi := {
      certScale := zp 40265318400,
      z1 := compactPDWitness 11 (zp 16) [zp 249712800, zn 249676835, zp 8400, z, zn 7499, z, zp 9614400, z, zp 30722400, z, zp 27242400, zp 249720000, zn 43199, z, z, z, zn 9623999, z, zn 30763199, z, zn 27245035, zp 1750636152, z, zp 416815038, z, zp 437006400, z, zp 1868870400, z, zn 53141103, zp 2370825072, z, zp 1694068404, z, zp 738033600, z, zp 3123991200, z, zp 99321147, z, zp 103588800, z, zp 443479200, z, zn 13996475, zp 1210564278, z, zp 527445600, z, zp 2232232800, z, zp 115168800, z, zp 486066600, z, zp 4267200, zp 230337600, z, zp 972153600, z, zp 2058386400, z, z, zp 4116772800, z, zp 52572000] [zp 252830, zn 252806, zp 3643, zp 9, zn 2444, zp 669443, z, z, z, zp 779056, zn 7, zn 526, zp 159391, z, zp 4104, z, z, z, zp 556676, z, zp 3593, zp 9735, zn 734, zp 167112, z, zn 28694, z, zp 25193, z, z, z, zp 242520, z, zp 5850, z, zp 10618, zp 31108, zn 3059, zp 714659, z, zn 92875, z, zp 80777, z, zp 8844, z, z, z, zp 1026553, z, zn 1554, z, zn 7457, z, zp 4661, zp 27584, zn 355, zn 20322, z, zn 83759, z, zp 72100, z, zp 6975, z, zp 4255],
      z2 := compactPDWitness 3 (zp 1) [zp 40800, zp 52800, z, zp 41688000, z, zp 168100800] [zp 163, zp 324, zp 6447, z, z, zp 12965],
      z3 := compactPDWitness 2 (zp 1) [zp 40800, z, zp 40800] [zp 163, z, zp 163],
      mu := [z, z, zn 16799],
      nu := [zp 1749686400, zp 1291982400, zp 2514926400, z, z, z, zp 741600, z, z] } }
]
private theorem thompson3D_batch0_valid : checkTransverseCellBatch thompson3DSpec thompson3D_batch0 = true := rfl

def thompson3DCerts : List CellPairCert := thompson3D_batch0

theorem thompson3DCerts_valid : checkTransverseCellBatch thompson3DSpec thompson3DCerts = true :=
  thompson3D_batch0_valid

def thompson3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.leaf 1) (.leaf 0))

theorem thompson3D_spec_ok : checkIntervalSpecB thompson3DSpec = true := rfl
theorem thompson3D_cover_ok : checkCoverTreeB (thompson3DCerts.map CellPairCert.cell) fullParameterDomainBox thompson3DTree = true := rfl

theorem thompson3D_excludes_all_cells {x : ℝ}
    (hxLo : ((thompson3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((thompson3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified thompson3DSpec thompson3DCerts x :=
  certified_transverse_interval_of_batch thompson3D_spec_ok thompson3D_cover_ok thompson3DCerts_valid hxLo hxHi

end TruthMines.ThreeDimDirichletEigenvalueRatios

import TruthMines.ThreeDimDirichletEigenvalueRatios.TransverseBatching3D

/-!
# Certified 3D Transverse Semidefinite Certificates (`TransverseOnsetACerts3D`)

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

def onsetA3DSpec : IntervalSpec :=
  { xLo := qmk (zp 243) 200, xHi := qmk (zp 123) 100,
    tLo := qmk (zp 1283) 500, tHi := qmk (zp 511) 200,
    beta := qmk (zp 5) 4,
    alpha := (qint (zp 1), qint (zp 1)),
    gamma := (qint (zp 1), qmk (zp 1) 16) }

private def onsetA3D_batch0 : List CellPairCert := [
  { cell := { pLo := qint (zp 4), pHi := none, mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 4831838208000,
      z1 := compactPDWitness 11 (zp 1) [zp 15777216000, zn 15772519999, zn 1151999, z, zn 71999, z, zn 575999, z, zp 576000, z, zp 3168000, zp 15776928000, z, z, z, z, zp 288000, z, zn 575999, z, z, zp 152038553760, z, zp 7845401610, z, zp 41715360000, z, zp 12069792000, z, zn 338109055199, zp 3915200448, z, zp 3794528448, z, zp 7331328000, z, zp 5436864000, z, zp 478803585, z, zp 2378880000, z, zp 3456000, z, zn 20442626999, zp 3811028448, z, zp 8262720000, z, zp 4452192000, z, zp 12191616000, z, zp 1283688000, z, zn 102576959999, zp 24383232000, z, zp 2569824000, z, zp 6514848000, z, z, zp 13029696000, z, zp 881708256000] [zp 125601, zn 125575, zp 2435, zn 8, zn 472, zp 389919, z, z, z, zp 62559, zn 0, zn 29, zp 20121, z, zp 8508, z, z, z, zp 60655, z, zp 11418, zn 4, zn 117, zp 106985, z, zp 26598, z, zp 6071, z, z, z, zp 117191, z, zp 101108, z, zp 20617, zp 5, z, zp 30955, z, zn 72801, z, zn 15084, z, zp 5233, z, z, z, zp 86908, z, zn 71747, z, zn 17491, z, zp 4617, zp 25, zp 1301, zn 867124, z, zn 352102, z, zn 72891, z, zp 20670, z, zp 9070],
      z2 := compactPDWitness 3 (zp 1) [zp 4896000, z, z, zp 3314016000, z, zp 241344000] [zp 1784, z, zp 57553, z, z, zp 15480],
      z3 := compactPDWitness 2 (zp 1) [zp 4896000, z, zp 4896000] [zp 1784, z, zp 1784],
      mu := [z, z, zp 2304000],
      nu := [zp 2500128000, zp 707156064000, z, zp 654164064000, z, zp 25138656000, z, z] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 23452416000, zn 23444902399, zn 1843199, z, zn 115199, z, zn 460799, z, z, z, zp 4147200, zp 23452416000, z, z, z, z, z, z, z, z, z, zp 260233431552, z, zp 13719360672, z, zp 76419072000, z, zp 15373209600, z, zn 505294410239, zp 6220318464, z, zp 5978168064, z, zp 13812019200, z, zp 6395443200, z, zp 832381617, z, zp 4452710400, z, zp 5990400, z, zn 30401265599, zp 6053643264, z, zp 15571814400, z, zp 4620902400, z, zp 24222873600, z, zp 1149811200, z, zn 164123135999, zp 48445747200, z, zp 2303539200, z, zp 7298611200, z, z, zp 14597222400, z, zp 1120776652800] [zp 153133, zn 153100, zp 3141, zn 11, zn 586, zp 510128, z, z, z, zp 78853, zn 0, zn 36, zp 26894, z, zp 10321, z, z, z, zp 75814, z, zp 17414, zn 2, zn 146, zp 149804, z, zp 41072, z, zp 9603, z, z, z, zp 175162, z, zp 131619, z, zp 20921, z, z, zp 30136, z, zn 77947, z, zn 16988, z, zp 4828, z, z, z, zp 81106, z, zn 87753, z, zn 16877, z, zp 5547, zp 27, zp 1320, zn 990522, z, zn 364522, z, zn 79885, z, zp 16425, z, zp 10348],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, z, z, zp 5090457600, z, zp 484300800] [zp 2257, z, zp 71328, z, z, zp 21944],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zp 3686400],
      nu := [zp 4000204800, zp 1131449702400, z, zp 972840499200, z, zp 46266624000, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 6442450944000,
      z1 := compactPDWitness 11 (zp 1) [zp 1718400000, zn 2421050367, zp 192000, z, zp 12000, z, zp 3456000, z, zp 5376000, z, zp 1712256000, zp 3430656000, zn 2687999, z, z, z, zn 4991999, z, zn 8063999, z, zn 2421426047, zp 1706614272, z, zp 2215392, z, zp 288000000, z, zp 471552000, z, zn 18484991, zp 114856704, z, zp 106792704, z, zp 105216000, z, zp 170112000, z, zp 6489087, z, zp 384000, z, zp 768000, z, zn 1155311, zp 111800704, z, zp 103680000, z, zp 167424000, z, zp 55296000, z, zp 79776000, z, z, zp 110592000, z, zp 162816000, z, zp 137088000, z, z, zp 274176000, z, zp 1747968000] [zp 41428, zn 58439, zp 3637, zp 5, zn 664, zp 41280, z, z, z, zp 10616, z, zp 5, zp 54, z, zp 2083, z, z, z, zp 10059, z, zp 2910, zp 83, zn 31, zp 6976, z, zp 4, z, zp 2115, z, z, z, zp 9911, z, zp 1370, z, zp 2889, zp 130, zn 131, zp 11421, z, zp 74, z, zp 40, z, zp 2111, z, z, z, zp 16023, z, zp 2145, z, zp 372, z, zp 3246, zp 41331, zn 1653, zn 478, z, zn 543, z, zn 73, z, zn 31, z, zp 5855],
      z2 := compactPDWitness 3 (zp 1) [zp 6528000, zp 2688000, z, zp 208896000, z, zp 16128000] [zp 2063, zp 1303, zp 14315, z, z, zp 3722],
      z3 := compactPDWitness 2 (zp 1) [zp 6528000, z, zp 6528000] [zp 2060, z, zp 2060],
      mu := [z, z, zn 383999],
      nu := [zp 73344000, zp 1089792000, zp 1313044992000, z, zp 2907648000, z, zp 1022890752000, z, zp 882119040000] },
    hi := {
      certScale := zp 966367641600,
      z1 := compactPDWitness 11 (zp 1) [zp 979200, zn 6495, zp 57600, z, zp 3600, z, z, z, z, z, z, zp 979200, zn 345599, z, z, z, zn 115199, z, zn 57599, z, zn 15839, zp 254193984, z, zp 104724, z, zp 92736000, z, zp 68083200, z, zp 8640, zp 17107488, z, zp 15897888, z, zp 33292800, z, zp 24537600, z, zp 966339, z, zp 57600, z, z, z, zp 540, zp 16649088, z, zp 32774400, z, zp 24249600, z, zp 34934400, z, zp 24926400, z, z, zp 69868800, z, zp 50342400, z, zp 19267200, z, z, zp 38534400, z, zp 979200] [zp 810, zn 7, zp 810, zp 71, zn 425, zp 15927, z, z, z, zp 4097, zp 4, z, zp 7, z, zp 802, z, z, z, zp 3880, z, zp 1126, z, zn 141, zp 5819, z, zp 24, z, zp 857, z, z, z, zp 8126, z, zp 1102, z, zp 1515, z, zn 70, zp 4273, z, zn 34, z, zp 66, z, zp 823, z, z, z, zp 5989, z, zp 895, z, zp 452, z, zp 1155, z, zn 19, z, z, zp 1, z, zn 2, z, zn 0, z, zp 810],
      z2 := compactPDWitness 3 (zp 1) [zp 979200, zp 345600, z, zp 31564800, z, zp 2419200] [zp 799, zp 433, zp 5571, z, z, zp 1441],
      z3 := compactPDWitness 2 (zp 1) [zp 979200, z, zp 979200] [zp 798, z, zp 798],
      mu := [z, z, zn 115199],
      nu := [zp 11001600, zp 163468800, zp 196956748800, z, zp 433209600, z, zp 153091296000, z, zp 130483814400] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 838517760000, zn 2335213543807, zp 3456000, z, zn 2087999, z, zn 6061823999, z, zp 13563648000, z, zp 2179507968000, zp 6503742720000, zn 25343999, z, z, z, zp 16858368000, z, zn 37792511999, z, zn 6070036601663, zp 25671375360, z, zp 1228908960, z, zp 41299200000, z, zp 31327488000, z, zn 28837221119, zp 72608679936, z, zp 71597223936, z, zp 98316288000, z, zp 74774016000, z, zp 97610685, z, zp 1981440000, z, zp 1502208000, z, zn 1384180559, zp 70676775936, z, zp 96998400000, z, zp 73771776000, z, zp 66619008000, z, zp 50372928000, z, zn 62235647999, zp 133238016000, z, zp 101304576000, z, zp 38542464000, z, z, zp 77084928000, z, zp 5697821952000] [zp 915699, zn 2550196, zp 15058, zp 4, zn 1043, zp 160181, z, z, z, zp 269437, zn 1, zn 385, zp 7670, z, zp 5118, z, z, z, zp 265729, z, zp 7237, zn 6619, zn 1569, zp 257819, z, zp 679, z, zp 9449, z, z, z, zp 364895, z, zp 4845, z, zp 7309, zp 14812, zn 1203, zp 195568, z, zp 365, z, zp 5058, z, zp 6057, z, z, z, zp 277520, z, zp 3695, z, zp 2879, z, zp 5781, zp 2380157, zn 11201, zn 180157, z, zn 263, z, zn 5127, z, zn 1642, z, zp 7208],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 27648000, z, zp 751104000, z, zp 2022912000] [zp 5083, zp 5440, zp 26612, z, z, zp 44828],
      z3 := compactPDWitness 2 (zp 1) [zp 578304000, z, zp 39168000] [zp 23761, z, zp 5046],
      mu := [z, z, zn 6911999],
      nu := [zp 46365696000, zp 16392960000, zp 5990660352000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 1932735283200,
      z1 := compactPDWitness 11 (zp 1) [zp 43094361600, zn 117417454191, zp 5587200, z, zp 694800, z, zn 1058918399, z, zp 203788800, z, zp 109224460800, zp 319939891200, zp 26841600, z, z, z, zp 2897625600, z, zn 540172799, z, zn 297660936239, zp 1274552640, z, zp 60881940, z, zp 373248000, z, zp 450777600, z, zn 1443888575, zp 3604932864, z, zp 3554360064, z, zp 991756800, z, zp 1078848000, z, zp 4845315, z, zp 17856000, z, zp 21542400, z, zn 67877099, zp 3508337664, z, zp 978393600, z, zp 1064332800, z, zp 137491200, z, zp 127209600, z, zn 3111782399, zp 274982400, z, zp 296870400, z, zp 162547200, z, z, zp 325094400, z, zp 278518924800] [zp 207590, zn 565620, zp 3460, zp 27, zp 12158, zp 33557, z, z, z, zp 60036, zp 3, zp 547, zp 1616, z, zp 1139, z, z, z, zp 59204, z, zp 1608, zn 5100, zp 3581, zp 9829, z, zp 26, z, zp 1181, z, z, z, zp 16519, z, zp 235, z, zp 1183, zp 982, zp 4362, zp 11852, z, z, z, zp 85, z, zp 1203, z, z, z, zp 17970, z, zp 269, z, zn 40, z, zp 1209, zp 526154, zn 16502, zn 37469, z, zn 48, z, zn 390, z, zn 338, z, zp 1897],
      z2 := compactPDWitness 3 (zp 1) [zp 22809600, zn 27187199, z, zp 37555200, z, zp 101145600] [zp 4702, zn 5782, zp 1847, z, z, zp 10022],
      z3 := compactPDWitness 2 (zp 1) [zp 43430400, z, zp 1958400] [zp 6538, z, zp 1128],
      mu := [z, z, zn 11174399],
      nu := [zp 2318284800, zp 819648000, zp 299533017600, z, z, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 39168000, zp 536000, zp 5760000, z, zp 360000, z, zp 4608000, z, zp 4608000, z, z, zp 39168000, zn 16127999, z, z, z, zn 11519999, z, zn 13823999, z, zp 158400, zp 10243293696, z, zp 12365856, z, zp 7481088000, z, zp 7713792000, z, zn 158178815, zp 6425961984, z, zp 6300393984, z, zp 8372736000, z, zp 8665344000, z, zp 38948241, z, zp 9216000, z, zp 6912000, z, zn 8926415, zp 6254985984, z, zp 8252928000, z, zp 8554752000, z, zp 5528448000, z, zp 5644224000, z, zn 142847999, zp 11056896000, z, zp 11308032000, z, zp 5922432000, z, z, zp 11844864000, z, zp 313344000] [zp 5126, zp 105, zp 5125, zp 1124, zn 3169, zp 101090, z, z, z, zp 80082, zp 70, zn 0, zp 122, z, zp 5102, z, z, z, zp 78675, z, zp 7238, zp 899, zn 2265, zp 73924, z, zp 33, z, zp 6702, z, z, z, zp 104553, z, zp 3771, z, zp 9927, zp 899, zn 2715, zp 76211, z, zn 472, z, zp 516, z, zp 9627, z, z, z, zp 108206, z, zp 5755, z, zn 2710, z, zp 9104, z, zp 31, zn 1563, z, zn 1711, z, zn 4046, z, zp 12521, z, zp 11042],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 16128000, z, zp 1255680000, z, zp 251136000] [zp 5053, zp 3192, zp 35098, z, z, zp 15411],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 11519999],
      nu := [zp 4103424000, zp 6541056000, zp 5323334400000, z, zp 17388288000, z, zp 10414273536000, z, zp 3595912704000] },
    hi := {
      certScale := zp 644245094400,
      z1 := compactPDWitness 11 (zp 1) [zp 405235200, zn 505771799, zp 57600, z, zp 3600, z, zn 2956799, z, zp 307200, z, zp 303398400, zp 632908800, zn 230399, z, z, z, zp 3609600, z, zn 499199, z, zn 379270799, zp 169522368, z, zp 131148, z, zp 82790400, z, zp 116544000, z, zn 299711, zp 106347072, z, zp 104273472, z, zp 92928000, z, zp 130598400, z, zp 644453, z, zp 76800, z, zp 76800, z, zn 1619, zp 103497472, z, zp 91660800, z, zp 128832000, z, zp 41280000, z, zp 57148800, z, zn 2380799, zp 82560000, z, zp 114624000, z, zp 81081600, z, z, zp 162163200, z, zp 228172800] [zp 20125, zn 25131, zp 1048, zp 3, zn 150, zp 13011, z, z, z, zp 10302, z, zp 4, zp 10, z, zp 652, z, z, z, zp 10122, z, zp 909, zn 146, zn 78, zp 6362, z, zp 20, z, zp 744, z, z, z, zp 9021, z, zp 392, z, zp 904, zp 15, zn 109, zp 8956, z, zn 20, z, zp 216, z, zp 768, z, z, z, zp 12677, z, zp 567, z, zp 52, z, zp 953, zp 15076, zn 377, zn 30, z, zn 3, z, z, z, zp 5, z, zp 730],
      z2 := compactPDWitness 3 (zp 1) [zp 652800, zp 230400, z, zp 20928000, z, zp 4147200] [zp 652, zp 353, zp 4536, z, z, zp 1980],
      z3 := compactPDWitness 2 (zp 1) [zp 652800, z, zp 652800] [zp 651, z, zp 651],
      mu := [z, z, zn 115199],
      nu := [zp 68390400, zp 109017600, zp 88722240000, z, zp 288844800, z, zp 171335462400, z, zp 58019942400] } }
]
private theorem onsetA3D_batch0_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch0 = true := rfl

private def onsetA3D_batch1 : List CellPairCert := [
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 4831838208000,
      z1 := compactPDWitness 11 (zp 1) [zp 29650176000, zn 30489883375, zn 12815999, z, zp 351000, z, zn 15878303999, z, zp 52633152000, z, zp 22613760000, zp 31363200000, zp 29088000, z, z, z, zp 16348320000, z, zn 54132767999, z, zn 23273201447, zp 99261448704, z, zp 5983952544, z, zp 65547648000, z, zp 165637152000, z, zn 26840112191, zp 240043595904, z, zp 236817419904, z, zp 115162560000, z, zp 416989152000, z, zp 377423409, z, zp 3852288000, z, zp 10355904000, z, zn 1468735991, zp 233656739904, z, zp 114412320000, z, zp 410695776000, z, zp 52615296000, z, zp 78114456000, z, zn 31072895999, zp 105230592000, z, zp 156231360000, z, zp 381411216000, z, z, zp 762822432000, z, zp 26376480000] [zp 172188, zn 177073, zp 2557, zn 73, zp 6222, zp 314994, z, z, z, zp 489941, zp 2, zp 141, zp 18994, z, zp 3876, z, z, z, zp 483359, z, zp 4357, zn 92214, zp 7609, zp 207920, z, zn 25253, z, zp 13557, z, z, z, zp 235054, z, zp 182895, z, zp 128561, zp 305673, zn 2384, zp 525962, z, zp 94268, z, zn 48454, z, zp 9877, z, z, z, zp 851101, z, zn 158796, z, zn 114965, z, zp 3753, zp 131332, zn 6943, zn 85039, z, zp 37993, z, zn 19787, z, zp 2663, z, zp 2151],
      z2 := compactPDWitness 3 (zp 1) [zp 6912000, zn 30239999, z, zp 439776000, z, zp 6452352000] [zp 2287, zn 13224, zp 16223, z, z, zp 80316],
      z3 := compactPDWitness 2 (zp 1) [zp 4896000, z, zp 4896000] [zp 1784, z, zp 1784],
      mu := [z, z, zp 25632000],
      nu := [zp 153284544000, zp 63385344000, zp 137813184000, z, zp 38634048000, z, z, z, z] },
    hi := {
      certScale := zp 80530636800,
      z1 := compactPDWitness 11 (zp 16) [zp 411907200, zn 443966257, zn 535199, z, zn 4649, z, zn 231801599, z, zp 829564800, z, zp 352435200, zp 478694400, zp 1161600, z, z, z, zp 250512000, z, zn 894148799, z, zn 380421809, zp 1642736832, z, zp 98091852, z, zp 1164345600, z, zp 2896132800, z, zn 433350623, zp 3972624432, z, zp 3917890032, z, zp 2124220800, z, zp 7220241600, z, zp 6244997, z, zp 67944000, z, zp 179592000, z, zn 23362139, zp 3866176832, z, zp 2054150400, z, zp 7159944000, z, zp 963468000, z, zp 1552395600, z, zn 517881599, zp 1926936000, z, zp 3104832000, z, zp 6922869600, z, z, zp 13845739200, z, zp 436008000] [zp 324717, zn 350012, zp 5435, zn 421, zp 27541, zp 647900, z, z, z, zp 1008457, zn 3, zn 235, zp 38768, z, zp 9421, z, z, z, zp 994569, z, zp 23805, zn 182746, zp 30743, zp 458633, z, zn 40355, z, zp 18058, z, z, z, zp 539240, z, zn 438942, z, zp 99185, zp 654011, zp 1905, zp 1144672, z, zp 169985, z, zn 69284, z, zp 23342, z, z, z, zp 1832882, z, zp 420836, z, zn 88761, z, zp 8093, zp 277852, zn 25027, zn 169981, z, zp 64146, z, zn 26776, z, zp 6148, z, zp 4422],
      z2 := compactPDWitness 3 (zp 1) [zp 235200, zn 1190399, z, zp 9158400, z, zp 109468800] [zp 456, zn 2612, zp 1517, z, z, zp 10461],
      z3 := compactPDWitness 2 (zp 1) [zp 81600, z, zp 81600] [zp 230, z, zp 230],
      mu := [z, z, zp 1070400],
      nu := [zp 2554742400, zp 1056422400, zp 2296886400, z, zp 652171200, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 3865470566400,
      z1 := compactPDWitness 11 (zp 1) [zp 744883200, zn 820796431, zp 345600, z, zp 21600, z, zn 59443199, z, zp 116812800, z, zp 365184000, zp 913305600, zn 1151999, z, z, z, zp 65433600, z, zn 130175999, z, zn 404576207, zp 1086027264, z, zp 5668704, z, zp 543974400, z, zp 931968000, z, zn 135156095, zp 1073399040, z, zp 1054967040, z, zp 752256000, z, zp 1328716800, z, zp 4129419, z, zp 4147200, z, zp 2764800, z, zn 7549415, zp 1044839040, z, zp 745804800, z, zp 1307750400, z, zp 288691200, z, zp 448300800, z, zn 133631999, zp 577382400, z, zp 898560000, z, zp 841996800, z, z, zp 1683993600, z, zp 400665600] [zp 27269, zn 30099, zp 2444, zp 13, zn 314, zp 32934, z, z, z, zp 32743, zp 1, zp 10, zp 172, z, zp 1673, z, z, z, zp 32220, z, zp 2330, zn 2179, zn 74, zp 16517, z, zp 780, z, zp 3033, z, z, z, zp 22975, z, zp 2390, z, zp 6522, zp 4284, zn 503, zp 28292, z, zn 1258, z, zn 2875, z, zp 3435, z, z, z, zp 40580, z, zp 114, z, zn 5217, z, zp 2949, zp 13392, zn 601, zn 4114, z, zn 4091, z, zn 10986, z, zp 6400, z, zp 4929],
      z2 := compactPDWitness 3 (zp 1) [zp 3916800, zp 1152000, z, zp 124416000, z, zp 36864000] [zp 1597, zp 721, zp 11069, z, z, zp 5958],
      z3 := compactPDWitness 2 (zp 1) [zp 3916800, z, zp 3916800] [zp 1596, z, zp 1596],
      mu := [z, z, zn 691199],
      nu := [zp 685440000, zp 693504000, zp 496635264000, z, zp 2569190400, z, zp 1261192550400, z, zp 166929408000] },
    hi := {
      certScale := zp 193273528320,
      z1 := compactPDWitness 11 (zp 1) [zp 195840, zn 1297, zp 23040, z, zn 10079, z, zp 11520, z, zp 23040, z, z, zp 195840, zn 46079, z, z, z, zn 34559, z, zn 57599, z, zp 180, zp 53919936, z, zp 259596, z, zp 36748800, z, zp 58682880, z, zn 6590303, zp 53292960, z, zp 52371360, z, zp 50526720, z, zp 84695040, z, zp 204981, z, zp 241920, z, zp 57600, z, zn 363869, zp 51864960, z, zp 49605120, z, zp 83761920, z, zp 25764480, z, zp 38646720, z, zn 6681599, zp 51528960, z, zp 77391360, z, zp 69212160, z, z, zp 138424320, z, zp 11554560] [zp 365, zn 3, zp 365, zp 63, zn 125, zp 7337, z, z, z, zp 7296, zn 27, z, zp 36, z, zp 374, z, z, z, zp 7178, z, zp 525, zp 32, zn 93, zp 5007, z, zp 172, z, zp 772, z, z, z, zp 6925, z, zn 202, z, zp 1861, zp 63, zn 156, zp 7995, z, zn 601, z, zn 1671, z, zp 1432, z, z, z, zp 11609, z, zp 825, z, zn 1522, z, zp 776, z, z, zn 897, z, zn 886, z, zn 2630, z, zp 1570, z, zp 716],
      z2 := compactPDWitness 3 (zp 1) [zp 195840, zp 57600, z, zp 6220800, z, zp 1843200] [zp 357, zp 161, zp 2475, z, z, zp 1332],
      z3 := compactPDWitness 2 (zp 1) [zp 195840, z, zp 195840] [zp 357, z, zp 357],
      mu := [z, z, zn 46079],
      nu := [zp 34272000, zp 34675200, zp 24831763200, z, zp 126190080, z, zp 62685607680, z, zp 8225521920] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 442107648000, zn 442066352319, z, z, z, z, zn 332255231999, z, zp 818597376000, z, zp 154473984000, zp 442107648000, z, z, z, z, zp 332255232000, z, zn 818599679999, z, zn 154473367967, zp 95934813696, z, zp 5592725856, z, zn 105640703999, z, zp 403520256000, z, zn 102388155263, zp 815000320512, z, zp 804044800512, z, zn 857173247999, z, zp 2536637184000, z, zp 364774491, z, zn 6135551999, z, zp 23470848000, z, zn 5982135623, zp 793315552512, z, zn 845213183999, z, zp 2502231552000, z, zp 492482304000, z, zn 1371036095999, z, zn 62083583999, zp 984964608000, z, zn 2742052607999, z, zp 3980636928000, z, z, zp 7961273856000, z, zp 190674432000] [zp 664902, zn 664858, zp 7515, z, z, zp 309712, z, z, z, zp 902766, z, z, zp 18058, z, zp 5063, z, z, z, zp 890645, z, zp 7296, zn 499705, zp 2824, zn 341092, z, zp 4709, z, zp 355512, z, z, z, zn 949495, z, zp 61842, z, zp 282107, zp 1231155, zn 7263, zp 1302887, z, zn 11146, z, zn 875756, z, zp 15455, z, z, z, zp 2809849, z, zn 47610, z, zn 252271, z, zp 10130, zp 232326, zn 1230, zn 330590, z, zn 2446, z, zn 165215, z, zn 2044, z, zp 9357],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, z, z, zp 806400000, z, zp 21911040000] [zp 5046, z, zp 28155, z, z, zp 147977],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, z],
      nu := [zp 520434432000, zp 61261056000, zp 1829426688000, z, zp 56862720000, z, zp 167463936000, zp 2304000, z] },
    hi := {
      certScale := zp 644245094400,
      z1 := compactPDWitness 11 (zp 4) [zp 4098048000, zn 4180689159, zp 172800, z, zn 27599, z, zn 5498265599, z, zp 13028582400, z, zp 2475033600, zp 4266355200, zn 499199, z, z, z, zp 5610508800, z, zn 13295001599, z, zn 2524989959, zp 1587682368, z, zp 92510148, z, zn 2051635199, z, zp 7061222400, z, zn 1768835615, zp 13487925696, z, zp 13305064896, z, zn 15868953599, z, zp 44148288000, z, zp 6035703, z, zn 119539199, z, zp 411456000, z, zn 103115129, zp 13126512896, z, zn 15682713599, z, zp 43577664000, z, zp 10030368000, z, zn 26609673599, z, zn 1034726399, zp 20060736000, z, zn 53219020799, z, zp 72841152000, z, z, zp 145682304000, z, zp 3467404800] [zp 256057, zn 261234, zp 3830, zp 11, zn 1348, zp 159366, z, z, z, zp 464546, zn 1, zn 117, zp 9287, z, zp 2617, z, z, z, zp 458256, z, zp 4737, zn 343564, zp 4466, zn 205917, z, zn 142, z, zp 4837, z, z, z, zn 546561, z, zn 96764, z, zp 113469, zp 814104, zn 12462, zp 708769, z, zp 396, z, zn 10956, z, zp 7729, z, z, z, zp 1520564, z, zp 91907, z, zn 101602, z, zp 5269, zp 154655, zp 370, zn 177593, z, zn 94, z, zp 1418, z, zn 1533, z, zp 3553],
      z2 := compactPDWitness 3 (zp 1) [zp 652800, zp 537600, z, zp 13440000, z, zp 365721600] [zp 657, zp 818, zp 3543, z, z, zp 19118],
      z3 := compactPDWitness 2 (zp 1) [zp 652800, z, zp 652800] [zp 651, z, zp 651],
      mu := [z, z, zn 345599],
      nu := [zp 8673907200, zp 1021017600, zp 30490444800, z, zp 758860800, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 1866689280000, zn 1899709989439, zp 11520000, z, zn 1583999, z, zn 473119487999, z, zp 1884455424000, z, zp 587411712000, zp 1933394688000, zn 25343999, z, z, z, zp 481503744000, z, zn 1917872639999, z, zn 597799198367, zp 179483143680, z, zp 10725792480, z, zn 46941695999, z, zp 444782592000, z, zn 241634154239, zp 879140874240, z, zp 867325962240, z, zn 442621439999, z, zp 2298396672000, z, zp 682451655, z, zn 2750975999, z, zp 26364672000, z, zn 14516386919, zp 855749514240, z, zn 437103359999, z, zp 2267981568000, z, zp 133375104000, z, zn 598462271999, z, zn 87181055999, zp 266750208000, z, zn 1196904959999, z, zp 3022531200000, z, z, zp 6045062400000, z, zp 512255232000] [zp 1366264, zn 1390441, zp 7296, zp 8, zn 1866, zp 423635, z, z, z, zp 937618, zn 0, zn 220, zp 25318, z, zp 5324, z, z, z, zp 925031, z, zp 7339, zn 346286, zp 1598, zn 110792, z, zp 10139, z, zp 32662, z, z, z, zn 472069, z, zn 57755, z, zp 201373, zp 1379277, zn 9427, zp 1049850, z, zn 40460, z, zn 125378, z, zp 21956, z, z, z, zp 2451314, z, zp 59907, z, zn 180028, z, zp 10436, zp 429940, zp 1055, zn 570386, z, zn 14065, z, zn 41400, z, zp 2932, z, zp 11435],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 27648000, z, zp 983808000, z, zp 23629824000] [zp 5074, zp 5449, zp 30671, z, z, zp 153676],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 23039999],
      nu := [zp 561392640000, zp 114612480000, zp 2262237696000, z, z, z, z, zp 49492224000, z] },
    hi := {
      certScale := zp 644245094400,
      z1 := compactPDWitness 11 (zp 4) [zp 24088972800, zn 24811268119, zn 1094399, z, zp 85200, z, zn 9091737599, z, zp 29648332800, z, zp 9092428800, zp 25556582400, zp 2457600, z, z, z, zp 9363955200, z, zn 30534412799, z, zn 9367077959, zp 2970373440, z, zp 177814740, z, zn 1482316799, z, zp 8384409600, z, zn 3963635423, zp 14549425920, z, zp 14352222720, z, zn 10457510399, z, zp 41719334400, z, zp 11292115, z, zn 88819199, z, zp 502233600, z, zn 237283649, zp 14159569920, z, zn 10338892799, z, zp 41176665600, z, zp 4172467200, z, zn 15377097599, z, zn 1453017599, zp 8344934400, z, zn 30753868799, z, zp 60171360000, z, z, zp 120342720000, z, zp 8721792000] [zp 620822, zn 639442, zp 3841, zn 27, zp 5542, zp 217926, z, z, z, zp 482480, zp 2, zp 366, zp 13046, z, zp 2634, z, z, z, zp 475948, z, zp 4828, zn 234314, zn 1983, zn 108810, z, zn 133, z, zp 2993, z, z, z, zn 346791, z, zn 76128, z, zp 86345, zp 764105, zp 13247, zp 615340, z, zp 627, z, zn 3549, z, zp 7096, z, z, z, zp 1383495, z, zp 73546, z, zn 77345, z, zp 5485, zp 234333, zn 8058, zn 290771, z, zn 290, z, zp 1398, z, zn 2690, z, zp 3286],
      z2 := compactPDWitness 3 (zp 1) [zp 1113600, zn 2611199, z, zp 15667200, z, zp 394406400] [zp 940, zn 2778, zp 2777, z, z, zp 19854],
      z3 := compactPDWitness 2 (zp 1) [zp 652800, z, zp 652800] [zp 651, z, zp 651],
      mu := [z, z, zp 2188800],
      nu := [zp 9356544000, zp 1910208000, zp 37703961600, z, z, z, z, z, z] } }
]
private theorem onsetA3D_batch1_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch1 = true := rfl

private def onsetA3D_batch2 : List CellPairCert := [
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 9663676416000,
      z1 := compactPDWitness 11 (zp 1) [zp 220845888000, zn 244839064351, zn 195551999, z, zn 6461999, z, zn 26205119999, z, zp 203605056000, z, zp 144435456000, zp 271467072000, zp 467712000, z, z, z, zp 29282112000, z, zn 225603071999, z, zn 160328963087, zp 258297693696, z, zp 15006293856, z, zp 235177344000, z, zp 278278848000, z, zn 125533028447, zp 457441178112, z, zp 451218650112, z, zp 392769216000, z, zp 640770624000, z, zp 982129491, z, zp 13665600000, z, zp 16797888000, z, zn 6963605207, zp 445270010112, z, zp 383369472000, z, zp 635893056000, z, zp 217212192000, z, zp 229372272000, z, zn 131305535999, zp 434424384000, z, zp 458749440000, z, zp 491827104000, z, z, zp 983654208000, z, zp 156425472000] [zp 469939, zn 521001, zp 4576, zn 415, zp 54830, zp 505260, z, z, z, zp 676342, zn 13, zn 1565, zp 29870, z, zp 9177, z, z, z, zp 667146, z, zp 13522, zn 55762, zp 50169, zp 459968, z, zp 451, z, zp 3480, z, z, z, zp 580726, z, zn 300219, z, zp 83941, zp 433258, zp 27400, zp 548147, z, zp 51605, z, zp 1237, z, zp 15188, z, z, z, zp 947407, z, zp 283552, z, zn 75126, z, zp 5027, zp 307349, zn 43567, zn 243470, z, zp 26685, z, zn 1234, z, zp 7532, z, zp 3445],
      z2 := compactPDWitness 3 (zp 1) [zp 108288000, zn 473471999, z, zp 2274624000, z, zp 12445056000] [zp 10248, zn 46200, zp 11697, z, z, zp 111543],
      z3 := compactPDWitness 2 (zp 1) [zp 9792000, z, zp 9792000] [zp 2523, z, zp 2523],
      mu := [z, z, zp 391104000],
      nu := [zp 292108032000, zp 164941056000, zp 316464768000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 483183820800,
      z1 := compactPDWitness 11 (zp 4) [zp 9968947200, zn 11258291347, zn 12441599, z, zn 431999, z, zn 1212767999, z, zp 10313020800, z, zp 6951081600, zp 12715920000, zp 29088000, z, z, z, zp 1383696000, z, zn 11638972799, z, zn 7862171579, zp 12824167104, z, zp 740944044, z, zp 11808000000, z, zp 15084979200, z, zn 6218679311, zp 22711399488, z, zp 22385469888, z, zp 19777305600, z, zp 34557926400, z, zp 48752109, z, zp 681552000, z, zp 909014400, z, zn 341479529, zp 22102841088, z, zp 19068134400, z, zp 34488345600, z, zp 11018102400, z, zp 12641004000, z, zn 6565276799, zp 22036204800, z, zp 25282252800, z, zp 28697817600, z, z, zp 57395635200, z, zp 7911763200] [zp 399375, zn 451035, zp 4308, zn 497, zp 55842, zp 449517, z, z, z, zp 602810, zn 16, zn 1811, zp 26598, z, zp 8168, z, z, z, zp 594163, z, zp 24757, zn 48586, zp 52181, zp 413755, z, zn 799, z, zp 3120, z, z, z, zp 524936, z, zn 274984, z, zp 37439, zp 413166, zp 30010, zp 533661, z, zp 50366, z, zn 68, z, zp 14988, z, z, z, zp 917249, z, zp 275392, z, zn 33457, z, zp 4642, zp 278478, zn 44332, zn 215529, z, zp 23688, z, zn 1660, z, zp 6637, z, zp 2989],
      z2 := compactPDWitness 3 (zp 1) [zp 7660800, zn 29433599, z, zp 121132800, z, zp 651859200] [zp 2737, zn 10752, zp 2311, z, z, zp 25528],
      z3 := compactPDWitness 2 (zp 1) [zp 489600, z, zp 489600] [zp 564, z, zp 564],
      mu := [z, z, zp 24883200],
      nu := [zp 14605401600, zp 8247052800, zp 15823238400, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 2783602944000, zn 2975646548223, zp 14976000, z, zn 1367999, z, zp 172882944000, z, zp 1640966400000, z, zp 1248086016000, zp 3181024512000, zn 36863999, z, z, z, zn 184822271999, z, zn 1754242559999, z, zn 1334187421055, zp 334449492480, z, zp 20275253280, z, zp 141500160000, z, zp 555224832000, z, zn 444663008639, zp 1091107418112, z, zp 1076439002112, z, zp 370600704000, z, zp 2028273408000, z, zp 1271682705, z, zp 8568576000, z, zp 33555456000, z, zn 27049884119, zp 1062076250112, z, zp 364925952000, z, zp 2001745152000, z, zp 70680960000, z, zp 337157568000, z, zn 110370815999, zp 141361920000, z, zp 674334720000, z, zp 1892183040000, z, z, zp 3784366080000, z, zp 1153059840000] [zp 1668409, zn 1783522, zp 7549, zp 9, zn 2762, zp 578298, z, z, z, zp 1044555, zn 0, zn 193, zp 35059, z, zp 5421, z, z, z, zp 1030524, z, zp 9088, zp 103621, zn 1468, zp 244675, z, zn 1799, z, zp 7690, z, z, z, zp 354793, z, zn 76684, z, zp 97929, zp 983551, zn 7411, zp 960051, z, zn 19160, z, zp 38319, z, zp 34768, z, z, z, zp 1941759, z, zp 78673, z, zn 87357, z, zp 10184, zp 748069, zp 1537, zn 768920, z, zn 16817, z, zp 28731, z, zp 29521, z, zp 14748],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 39168000, z, zp 1255680000, z, zp 29336832000] [zp 5089, zp 7696, zp 34397, z, z, zp 171241],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 29951999],
      nu := [zp 696748032000, zp 213569280000, zp 2633481216000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 1932735283200,
      z1 := compactPDWitness 11 (zp 4) [zp 129321561600, zn 139154202975, zn 8351999, z, zp 630000, z, zp 3072499200, z, zp 85156416000, z, zp 60788505600, zp 149738803200, zp 19699200, z, z, z, zn 3302668799, z, zn 91612799999, z, zn 65425548959, zp 16605011520, z, zp 1007976420, z, zp 5289638400, z, zp 30405427200, z, zn 21858079391, zp 54172159488, z, zp 53437759488, z, zp 11969280000, z, zp 109844006400, z, zp 63125295, z, zp 321177600, z, zp 1846656000, z, zn 1326465449, zp 52720601088, z, zp 11752588800, z, zp 108411955200, z, zp 1760256000, z, zp 11712124800, z, zn 5518540799, zp 3520512000, z, zp 23425228800, z, zp 111778502400, z, z, zp 223557004800, z, zp 57342528000] [zp 1438449, zn 1547824, zp 6960, zn 92, zp 24627, zp 514843, z, z, z, zp 930991, zp 7, zp 1558, zp 31251, z, zp 4593, z, z, z, zp 918380, z, zp 9854, zp 34176, zp 7945, zp 164014, z, zp 141, z, zp 4732, z, z, z, zp 205704, z, zn 88594, z, zp 78455, zp 947203, zp 43009, zp 943035, z, zp 494, z, zp 2019, z, zp 9126, z, z, z, zp 1887777, z, zp 90681, z, zn 69918, z, zp 9348, zp 676156, zn 34091, zn 677539, z, zn 311, z, zn 1609, z, zn 4756, z, zp 5986],
      z2 := compactPDWitness 3 (zp 1) [zp 9446400, zn 20851199, z, zp 59673600, z, zp 1468800000] [zp 2962, zn 7038, zp 3075, z, z, zp 38316],
      z3 := compactPDWitness 2 (zp 1) [zp 1958400, z, zp 1958400] [zp 1128, z, zp 1128],
      mu := [z, z, zp 16704000],
      nu := [zp 34837401600, zp 10678464000, zp 131674060800, z, z, z, z, z, z] } },
  { cell := { pLo := qint (z), pHi := some (qint (zp 1)), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 19327352832000,
      z1 := compactPDWitness 11 (zp 1) [zp 208947456000, zn 337197666303, zn 722879999, z, zn 23291999, z, zp 63043200000, z, zp 173976192000, z, zp 285570432000, zp 544307328000, zp 2528640000, z, z, z, zn 100289663999, z, zn 279823103999, z, zn 461764969343, zp 538478295552, z, zp 31482797472, z, zp 632541312000, z, zp 505482624000, z, zn 255058972415, zp 1020898100736, z, zp 1004705588736, z, zp 1236074112000, z, zp 1102573440000, z, zp 2047464717, z, zp 37217664000, z, zp 30076416000, z, zn 14517165095, zp 993734996736, z, zp 1204507008000, z, zp 1101268224000, z, zp 762901632000, z, zp 647834400000, z, zn 211947263999, zp 1525803264000, z, zp 1295678592000, z, zp 621920448000, z, z, zp 1243840896000, z, zp 510958080000] [zp 457101, zn 737686, zp 10883, zn 1580, zp 125152, zp 723054, z, z, z, zp 1010392, zn 50, zn 3453, zp 44139, z, zp 9007, z, z, z, zp 994372, z, zp 70378, zp 137920, zp 133412, zp 852029, z, zp 8619, z, zp 6881, z, z, z, zp 1223361, z, zn 170067, z, zp 16187, zp 380608, zp 86968, zp 684874, z, zp 18478, z, zp 6863, z, zp 6951, z, z, z, zp 1091233, z, zp 229849, z, zn 12589, z, zp 7451, zp 624743, zn 82721, zn 337067, z, zp 11862, z, zp 2018, z, zp 4044, z, zp 5472],
      z2 := compactPDWitness 3 (zp 1) [zp 1524096000, zn 2550527999, z, zp 4344192000, z, zp 32385024000] [zp 38951, zn 65480, zp 7039, z, z, zp 179939],
      z3 := compactPDWitness 2 (zp 1) [zp 19584000, z, zp 19584000] [zp 3568, z, zp 3568],
      mu := [z, z, zp 1445760000],
      nu := [zp 651914496000, zp 343855872000, zp 455726592000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 966367641600,
      z1 := compactPDWitness 11 (zp 4) [zp 10697817600, zn 16938459295, zn 41500799, z, zn 1326599, z, zp 3745612800, z, zp 9185875200, z, zp 14271436800, zp 26826624000, zp 135187200, z, z, z, zn 5852620799, z, zn 14495903999, z, zn 22643915039, zp 26734794048, z, zp 1556358228, z, zp 33252652800, z, zp 26195443200, z, zn 12608922527, zp 50686352064, z, zp 49866560064, z, zp 65273414400, z, zp 57265747200, z, zp 101634483, z, zp 1949414400, z, zp 1556179200, z, zn 711889109, zp 49328196864, z, zp 63609753600, z, zp 57193920000, z, zp 42727190400, z, zp 35897716800, z, zn 10597363199, zp 85454380800, z, zp 71795923200, z, zp 33717830400, z, z, zp 67435660800, z, zp 24978931200] [zp 413715, zn 655076, zp 9741, zn 1604, zp 114116, zp 643993, z, z, z, zp 900542, zn 50, zn 3449, zp 39279, z, zp 8155, z, z, z, zp 885983, z, zp 65430, zp 144858, zp 128430, zp 803765, z, zp 8597, z, zp 6306, z, z, z, zp 1159717, z, zn 148757, z, zp 13858, zp 355254, zp 80531, zp 637441, z, zp 19241, z, zp 6556, z, zp 6743, z, z, z, zp 1017444, z, zp 208844, z, zn 10528, z, zp 6779, zp 551933, zn 76371, zn 298359, z, zp 11509, z, zp 1792, z, zp 4074, z, zp 4946],
      z2 := compactPDWitness 3 (zp 1) [zp 82598400, zn 136454399, z, zp 229132800, z, zp 1639584000] [zp 9069, zn 15045, zp 1555, z, z, zp 40488],
      z3 := compactPDWitness 2 (zp 1) [zp 979200, z, zp 979200] [zp 798, z, zp 798],
      mu := [z, z, zp 83001600],
      nu := [zp 32595724800, zp 17192793600, zp 22786329600, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 1516273920000, zn 2237720675199, zn 345599999, z, zp 22176000, z, zp 564141312000, z, zp 677981952000, z, zp 1714406400000, zp 3302551296000, zp 1073664000, z, z, z, zn 831983615999, z, zn 1000018943999, z, zn 2530931840639, zp 567371672064, z, zp 34669305504, z, zp 604597248000, z, zp 578693376000, z, zn 751735103615, zp 1244515083264, z, zp 1227570315264, z, zp 1456874496000, z, zp 1488976128000, z, zp 2157326469, z, zp 36963072000, z, zp 35384832000, z, zn 45888357815, zp 1211402187264, z, zp 1435806720000, z, zp 1470431232000, z, zp 854519040000, z, zp 869253696000, z, zn 162989567999, zp 1709038080000, z, zp 1738526976000, z, zp 893793024000, z, z, zp 1787586048000, z, zp 2933551872000] [zp 1231366, zn 1817266, zp 8830, zn 280, zp 63832, zp 750523, z, z, z, zp 1115573, zp 18, zp 3707, zp 45878, z, zp 5123, z, z, z, zp 1100395, z, zp 22830, zp 458143, zp 66181, zp 800111, z, zp 351, z, zp 7382, z, z, z, zp 1305943, z, zn 54580, z, zp 23648, zp 550594, zp 63049, zp 765897, z, zp 616, z, zp 3767, z, zp 6243, z, z, z, zp 1334719, z, zp 75057, z, zn 18747, z, zp 10661, zp 1392281, zn 89002, zn 993524, z, zn 449, z, zn 4404, z, zn 2285, z, zp 7507],
      z2 := compactPDWitness 3 (zp 1) [zp 847872000, zn 1117439999, z, zp 1582848000, z, zp 33889536000] [zp 28883, zn 38688, zp 8506, z, z, zp 184054],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zp 691200000],
      nu := [zp 794709504000, zp 362306304000, zp 2497835520000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 644245094400,
      z1 := compactPDWitness 11 (zp 4) [zp 25279027200, zn 37078224399, zn 9446399, z, zp 676800, z, zp 8467852800, z, zp 10800345600, z, zp 28188595200, zp 54386880000, zp 31718400, z, z, z, zn 12403084799, z, zn 15824601599, z, zn 41370400799, zp 9389771712, z, zp 573055932, z, zp 9276096000, z, zp 9187161600, z, zn 12313792991, zp 20596221312, z, zp 20314480512, z, zp 22208870400, z, zp 23635123200, z, zp 35695977, z, zp 566668800, z, zp 561408000, z, zn 750087269, zp 20044339712, z, zp 21884928000, z, zp 23338214400, z, zp 12008064000, z, zp 12701788800, z, zn 2716492799, zp 24016128000, z, zp 25403942400, z, zp 13612915200, z, z, zp 27225830400, z, zp 47556441600] [zp 635973, zn 932825, zp 4778, zn 237, zp 59812, zp 382956, z, z, z, zp 574052, zp 17, zp 3324, zp 23423, z, zp 2846, z, z, z, zp 566206, z, zp 10833, zp 213037, zp 57967, zp 378636, z, zp 527, z, zp 3902, z, z, z, zp 619006, z, zn 30076, z, zp 13476, zp 271719, zp 57012, zp 375106, z, zp 769, z, zp 2224, z, zp 3460, z, z, z, zp 658759, z, zp 38647, z, zn 11136, z, zp 5429, zp 709178, zn 81038, zn 501375, z, zn 83, z, zn 2118, z, zn 762, z, zp 4069],
      z2 := compactPDWitness 3 (zp 1) [zp 41011200, zn 32985599, z, zp 27609600, z, zp 563481600] [zp 6386, zn 5164, zp 838, z, z, zp 23733],
      z3 := compactPDWitness 2 (zp 1) [zp 691200, z, zp 652800] [zp 680, z, zp 651],
      mu := [z, z, zp 18892800],
      nu := [zp 13245158400, zp 6038438400, zp 41630592000, z, z, z, z, z, z] } }
]
private theorem onsetA3D_batch2_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch2 = true := rfl

private def onsetA3D_batch3 : List CellPairCert := [
  { cell := { pLo := qint (zp 1), pHi := some (qint (zp 2)), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 2291309568000, zn 2881244807295, zn 259199999, z, zp 18360000, z, zp 580603392000, z, zp 967585536000, z, zp 1849909248000, zp 3623169024000, zp 709632000, z, z, z, zn 729752831999, z, zn 1216286207999, z, zn 2326744683647, zp 511713676800, z, zp 31237912800, z, zp 467223552000, z, zp 589305600000, z, zn 678375498239, zp 1174045985280, z, zp 1158169121280, z, zp 1157898240000, z, zp 1595340288000, z, zp 1945697175, z, zp 28532736000, z, zp 35990784000, z, zn 41386804199, zp 1142808065280, z, zp 1141138944000, z, zp 1575097344000, z, zp 573913728000, z, zp 783468864000, z, zn 150573311999, zp 1147827456000, z, zp 1566957312000, z, zp 1087608960000, z, z, zp 2175217920000, z, zp 2392436736000] [zp 1513703, zn 1903440, zp 8196, zn 170, zp 46814, zp 713799, z, z, z, zp 1083528, zp 12, zp 2817, zp 43578, z, zp 5080, z, z, z, zp 1068887, z, zp 16603, zp 383565, zp 41548, zp 651926, z, zp 260, z, zp 6706, z, z, z, zp 1068637, z, zn 67057, z, zp 36505, zp 639218, zp 52091, zp 822327, z, zp 157, z, zp 3966, z, zp 6756, z, z, z, zp 1472357, z, zp 79136, z, zn 31538, z, zp 10595, zp 1222108, zn 65012, zn 945815, z, zn 310, z, zn 4166, z, zn 2916, z, zp 7342],
      z2 := compactPDWitness 3 (zp 1) [zp 419328000, zn 744191999, z, zp 1488384000, z, zp 31753728000] [zp 20154, zn 36925, zp 10569, z, z, zp 178159],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zp 518400000],
      nu := [zp 749710080000, zp 326764800000, zp 2296318464000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 1932735283200,
      z1 := compactPDWitness 11 (zp 4) [zp 114660864000, zn 143411652303, zn 23443199, z, zp 1530000, z, zp 27776908800, z, zp 47165184000, z, zp 91185062400, zp 179376883200, zp 64972800, z, z, z, zn 34711027199, z, zn 58953254399, z, zn 114098323679, zp 25405963200, z, zp 1548531900, z, zp 22577126400, z, zp 28589414400, z, zn 33338048543, zp 58289958720, z, zp 57496979520, z, zp 55740211200, z, zp 77420390400, z, zp 96582825, z, zp 1377216000, z, zp 1744588800, z, zn 2029515749, zp 56728062720, z, zp 54929894400, z, zp 76428633600, z, zp 26806348800, z, zp 36849801600, z, zn 7528665599, zp 53612697600, z, zp 73700582400, z, zp 51600844800, z, z, zp 103201689600, z, zp 116220326400] [zp 1354461, zn 1694095, zp 7605, zn 276, zp 75004, zp 633134, z, z, z, zp 965727, zp 18, zp 4026, zp 38656, z, zp 4937, z, z, z, zp 952600, z, zp 13849, zp 328124, zp 65296, zp 562957, z, zp 991, z, zp 6403, z, z, z, zp 923494, z, zn 60816, z, zp 35392, zp 557154, zp 81547, zp 713069, z, zp 2133, z, zp 4304, z, zp 6502, z, z, z, zp 1282688, z, zp 70034, z, zn 30684, z, zp 9093, zp 1077153, zn 101603, zn 829980, z, zp 249, z, zn 3154, z, zn 1140, z, zp 7280],
      z2 := compactPDWitness 3 (zp 1) [zp 62092800, zn 67967999, z, zp 78681600, z, zp 1585958400] [zp 7837, zn 8671, zp 1673, z, z, zp 39816],
      z3 := compactPDWitness 2 (zp 1) [zp 1958400, z, zp 1958400] [zp 1128, z, zp 1128],
      mu := [z, z, zp 46886400],
      nu := [zp 37485504000, zp 16338240000, zp 114815923200, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 4831838208000,
      z1 := compactPDWitness 11 (zp 1) [zp 69277248000, zn 144175848847, zn 105839999, z, zp 7497000, z, zp 58565088000, z, zp 55066464000, z, zp 133661664000, zp 300076416000, zp 472032000, z, z, z, zn 121707071999, z, zn 114481727999, z, zn 278645176655, zp 115728652800, z, zp 7096672800, z, zp 84614976000, z, zp 58439232000, z, zn 210304421279, zp 126842842944, z, zp 125139178944, z, zp 168192576000, z, zp 136428768000, z, zp 440036925, z, zp 5200704000, z, zp 3594816000, z, zn 12870024524, zp 123467926944, z, zp 165939840000, z, zp 134601408000, z, zp 111517920000, z, zp 89391672000, z, zn 40781663999, zp 223035840000, z, zp 180910656000, z, zp 73374768000, z, z, zp 146749536000, z, zp 639349632000] [zp 263203, zn 547774, zp 4178, zn 401, zp 60257, zp 334807, z, z, z, zp 356148, zp 28, zp 3734, zp 20524, z, zp 1807, z, z, z, zp 351369, z, zp 2532, zp 222509, zp 42608, zp 245326, z, zp 68, z, zp 2348, z, z, z, zp 472255, z, zp 1675, z, zp 2587, zp 209217, zp 29215, zp 169539, z, zp 54, z, zp 745, z, zp 1969, z, z, z, zp 383068, z, zp 1334, z, zp 1057, z, zp 2025, zp 507828, zn 112446, zn 607287, z, zn 252, z, zn 1436, z, zn 457, z, zp 3697],
      z2 := compactPDWitness 3 (zp 1) [zp 886752000, zn 486143999, z, zp 272736000, z, zp 3407328000] [zp 29750, zn 16340, zp 2011, z, z, zp 58358],
      z3 := compactPDWitness 2 (zp 1) [zp 2129760000, z, zp 4896000] [zp 46131, z, zp 1784],
      mu := [z, z, zp 211680000],
      nu := [zp 80997984000, zp 73900800000, zp 412502112000, zp 864000, z, z, z, z, z] },
    hi := {
      certScale := zp 966367641600,
      z1 := compactPDWitness 11 (zp 4) [zp 14133945600, zn 29032840807, zn 24623999, z, zp 2205000, z, zp 9339206400, z, zp 9906220800, z, zp 26535513600, zp 59643648000, zp 131443200, z, z, z, zn 19135411199, z, zn 20314367999, z, zn 54656529839, zp 22983148800, z, zp 1407704400, z, zp 14286067200, z, zp 10337126400, z, zn 41329384271, zp 25190373024, z, zp 24849611424, z, zp 27556300800, z, zp 24184339200, z, zp 87372300, z, zp 877651200, z, zp 636076800, z, zn 2524462874, zp 24515389824, z, zp 27184608000, z, zp 23858092800, z, zp 15073315200, z, zp 12990254400, z, zn 8156332799, zp 30146630400, z, zp 26456774400, z, zp 11610172800, z, z, zp 23220345600, z, zp 123980486400] [zp 475540, zn 976838, zp 8922, zn 827, zp 145013, zp 588809, z, z, z, zp 634855, zp 74, zp 8123, zp 36252, z, zp 3548, z, z, z, zp 626275, z, zp 4544, zp 314227, zp 87682, zp 367050, z, zp 176, z, zp 3916, z, z, z, zp 694491, z, zp 2549, z, zp 4140, zp 333305, zp 62192, zp 266048, z, zp 728, z, zp 1158, z, zp 3778, z, z, z, zp 609508, z, zp 2109, z, zp 1235, z, zp 3722, zp 892814, zn 265616, zn 1056390, z, zn 1104, z, zn 2174, z, zn 1371, z, zp 6590],
      z2 := compactPDWitness 3 (zp 1) [zp 324230400, zn 135187199, z, zp 57484800, z, zp 681523200] [zp 17997, zn 7511, zp 853, z, z, zp 26100],
      z3 := compactPDWitness 2 (zp 1) [zp 476755200, z, zp 979200] [zp 21827, z, zp 798],
      mu := [z, z, zp 49248000],
      nu := [zp 16199596800, zp 14780160000, zp 82500422400, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 19327352832000,
      z1 := compactPDWitness 11 (zp 1) [zp 12264192000, zn 14491599679, z, z, z, z, zp 23040000, z, zp 44928000, z, zp 7750656000, zp 17170560000, zn 5759999, z, z, z, zn 27647999, z, zn 55295999, z, zn 9173236895, zp 5119842816, z, zp 6646176, z, zp 1158912000, z, zp 2353536000, z, zn 59223887, zp 1298903040, z, zp 1262039040, z, zp 830592000, z, zp 1672704000, z, zp 19467261, z, zp 1152000, z, zp 3456000, z, zn 3701492, zp 1264343040, z, zp 820224000, z, zp 1648512000, z, zp 282816000, z, zp 534816000, z, z, zp 565632000, z, zp 1079424000, z, zp 1104768000, z, z, zp 2209536000, z, zp 5027328000] [zp 110715, zn 130891, zp 5611, z, zn 1026, zp 71500, z, z, z, zp 35950, z, z, zp 93, z, zp 3603, z, z, z, zp 35105, z, zp 5049, zp 208, zn 72, zp 16207, z, zn 97, z, zp 3688, z, z, z, zp 23104, z, zp 1814, z, zp 4698, zp 406, zn 388, zp 32911, z, zp 110, z, zp 357, z, zp 3836, z, z, z, zp 46528, z, zp 2997, z, zn 211, z, zp 5399, zp 70006, zn 1795, zn 853, z, zn 1004, z, zn 258, z, zn 206, z, zp 10722],
      z2 := compactPDWitness 3 (zp 1) [zp 19584000, zp 5760000, z, zp 626688000, z, zp 73728000] [zp 3571, zp 1613, zp 24845, z, z, zp 8179],
      z3 := compactPDWitness 2 (zp 1) [zp 19584000, z, zp 19584000] [zp 3568, z, zp 3568],
      mu := [z, z, z],
      nu := [zp 829440000, zp 3269376000, zp 2933146368000, z, zp 18101376000, z, zp 5710393728000, z, zp 972323712000] },
    hi := {
      certScale := zp 1288490188800,
      z1 := compactPDWitness 11 (zp 1) [zp 1305600, zp 7840, zp 76800, z, zp 4800, z, z, z, zp 76800, z, z, zp 1305600, zn 230399, z, z, z, zn 153599, z, zn 153599, z, zp 4320, zp 338925312, z, zp 139632, z, zp 171571200, z, zp 182323200, z, zp 59760, zp 85985280, z, zp 83527680, z, zp 121881600, z, zp 129408000, z, zp 1288452, z, zp 76800, z, zp 76800, z, zp 3735, zp 83681280, z, zp 120192000, z, zp 127718400, z, zp 88473600, z, zp 92640000, z, z, zp 176947200, z, zp 185932800, z, zp 99724800, z, z, zp 199449600, z, zp 1305600] [zp 934, zp 8, zp 934, zp 82, zn 246, zp 18396, z, z, z, zp 9249, zp 5, z, zp 8, z, zp 925, z, z, z, zp 9031, z, zp 1303, z, zn 163, zp 9324, z, zp 7, z, zp 1036, z, z, z, zp 13177, z, zp 917, z, zp 1427, zp 82, zn 164, zp 9908, z, zp 2, z, zp 219, z, zp 1018, z, z, z, zp 13991, z, zp 1054, z, zp 425, z, zp 1407, z, zp 5, zp 3, z, zp 4, z, zn 28, z, zn 24, z, zp 933],
      z2 := compactPDWitness 3 (zp 1) [zp 1305600, zp 230400, z, zp 42086400, z, zp 4915200] [zp 921, zp 250, zp 6447, z, z, zp 2112],
      z3 := compactPDWitness 2 (zp 1) [zp 1305600, z, zp 1305600] [zp 921, z, zp 921],
      mu := [z, z, zn 153599],
      nu := [zp 55296000, zp 217958400, zp 195543091200, z, zp 1191398400, z, zp 379944038400, z, zp 64773657600] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 12884901888000,
      z1 := compactPDWitness 11 (zp 1) [zp 2256384000, zn 2483713663, zp 1152000, z, zp 72000, z, zn 125951999, z, zp 273408000, z, zp 1085952000, zp 2761728000, zn 3839999, z, z, z, zp 138240000, z, zn 304895999, z, zn 1202610815, zp 3515457024, z, zp 11588064, z, zp 1709568000, z, zp 3082752000, z, zn 253969391, zp 3569577984, z, zp 3508521984, z, zp 2419968000, z, zp 4425216000, z, zp 13366879, z, zp 7680000, z, zp 6912000, z, zn 14268326, zp 3474601984, z, zp 2393088000, z, zp 4360704000, z, zp 861312000, z, zp 1477056000, z, zn 238847999, zp 1722624000, z, zp 2960640000, z, zp 2779776000, z, z, zp 5559552000, z, zp 964608000] [zp 47456, zn 52337, zp 4259, zp 24, zn 602, zp 59251, z, z, z, zp 59709, zp 2, zp 19, zp 196, z, zp 2995, z, z, z, zp 58760, z, zp 4186, zn 2653, zn 156, zp 28852, z, zp 681, z, zp 4120, z, z, z, zp 40529, z, zp 2773, z, zp 8245, zp 5761, zn 788, zp 52018, z, zn 1089, z, zn 1909, z, zp 5559, z, z, z, zp 74112, z, zp 1401, z, zn 5694, z, zp 5305, zp 22884, zn 1158, zn 4306, z, zn 4486, z, zn 12369, z, zp 11295, z, zp 10768],
      z2 := compactPDWitness 3 (zp 1) [zp 13056000, zp 3840000, z, zp 416256000, z, zp 122112000] [zp 2915, zp 1317, zp 20248, z, z, zp 10842],
      z3 := compactPDWitness 2 (zp 1) [zp 13056000, z, zp 13056000] [zp 2913, z, zp 2913],
      mu := [z, z, zn 2303999],
      nu := [zp 2279424000, zp 2244864000, zp 1654729728000, z, zp 12053760000, z, zp 4202711808000, z, zp 556479744000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 7833600, zn 87231, zp 691200, z, zp 43200, z, zp 460800, z, zp 921600, z, z, zp 7833600, zn 1843199, z, z, z, zn 1382399, z, zn 2303999, z, zp 17280, zp 2094458112, z, zp 6026832, z, zp 1403136000, z, zp 2365286400, z, zn 138597551, zp 2126702592, z, zp 2090068992, z, zp 1978214400, z, zp 3414988800, z, zp 7962252, z, zp 5529600, z, zp 1843200, z, zn 7632314, zp 2069716992, z, zp 1946419200, z, zp 3373516800, z, zp 961459200, z, zp 1558310400, z, zn 143308799, zp 1922918400, z, zp 3120537600, z, zp 2789452800, z, z, zp 5578905600, z, zp 261734400] [zp 2285, zn 37, zp 2285, zp 302, zn 801, zp 45729, z, z, z, zp 46088, zp 19, z, zp 132, z, zp 2310, z, z, z, zp 45350, z, zp 3243, zp 202, zn 601, zp 30672, z, zp 644, z, zp 4154, z, z, z, zp 42923, z, zn 33, z, zp 8829, zp 403, zn 1001, zp 51704, z, zn 2152, z, zn 6464, z, zp 8119, z, z, z, zp 74097, z, zp 4079, z, zn 6770, z, zp 4837, z, zp 8, zn 3030, z, zn 3131, z, zn 11633, z, zp 9206, z, zp 4475],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 1843200, z, zp 249753600, z, zp 73267200] [zp 2258, zp 816, zp 15696, z, z, zp 8398],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 1382399],
      nu := [zp 1367654400, zp 1346918400, zp 992837836800, z, zp 7117516800, z, zp 2506332672000, z, zp 328877568000] } }
]
private theorem onsetA3D_batch3_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch3 = true := rfl

private def onsetA3D_batch4 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 16 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 395241984000, zn 395216606079, zp 1152000, z, zp 72000, z, zn 179437823999, z, zp 435409920000, z, zp 76674816000, zp 395269632000, zn 2303999, z, z, z, zp 179447040000, z, zn 435437567999, z, zn 76677556895, zp 60395383296, z, zp 3384183456, z, zn 124662527999, z, zp 353283840000, z, zn 60122453327, zp 742673069568, z, zp 732687533568, z, zn 933513983999, z, zp 2451499776000, z, zp 229642341, z, zn 6416639999, z, zp 18420480000, z, zn 3617017532, zp 722912717568, z, zn 920943359999, z, zp 2418603264000, z, zp 595027584000, z, zn 1548183743999, z, zn 20931839999, zp 1190055168000, z, zn 3096347903999, z, zp 4052883456000, z, z, zp 8105766912000, z, zp 122317056000] [zp 628672, zn 628652, zp 7217, zp 2, zn 159, zp 245728, z, z, z, zp 861777, z, zp 10, zp 13772, z, zp 5178, z, z, z, zp 850205, z, zp 7106, zn 285422, zp 2046, zn 507315, z, zp 110107, z, zp 494015, z, z, z, zn 1083242, z, zp 4992, z, zp 128849, zp 692586, zn 5695, zp 1437695, z, zn 266415, z, zn 1197923, z, zp 14066, z, z, z, zp 2844703, z, zp 3101, z, zn 115325, z, zp 10549, zp 121963, zn 707, zn 244671, z, zn 47771, z, zn 212514, z, zn 960, z, zp 10881],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 2304000, z, zp 781056000, z, zp 19971072000] [zp 5046, zp 457, zp 27697, z, z, zp 141271],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 2303999],
      nu := [zp 474248448000, zp 38566656000, zp 1816169472000, z, zp 99182592000, z, zp 1292544000, zp 2304000, z] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 20608358400, zn 20956172479, zp 4377600, z, zn 187199, z, zn 37121587199, z, zp 85996800000, z, zp 14786150400, zp 21326284800, zn 9676799, z, z, z, zp 37783296000, z, zn 87534028799, z, zn 15040153439, zp 11994230016, z, zp 660704976, z, zn 27690854399, z, zp 73490227200, z, zn 12416635439, zp 147491267328, z, zp 145493468928, z, zn 206141183999, z, zp 511751577600, z, zp 45597036, z, zn 1378713599, z, zp 3709900800, z, zn 745950194, zp 143539196928, z, zn 203421542399, z, zp 504902707200, z, zp 145772928000, z, zn 359206156799, z, zn 4186367999, zp 291545856000, z, zn 718408396799, z, zp 889293312000, z, z, zp 1778586624000, z, zp 26083584000] [zp 143547, zn 145987, zp 3339, zp 30, zn 1564, zp 109495, z, z, z, zp 384043, zn 0, zn 56, zp 6033, z, zp 2568, z, z, z, zp 378847, z, zp 3368, zn 258601, zp 9117, zn 252692, z, zp 56859, z, zp 108283, z, z, z, zn 536766, z, zn 20487, z, zp 54820, zp 599084, zn 22407, zp 670686, z, zn 131221, z, zn 250622, z, zp 5959, z, z, z, zp 1332539, z, zp 21977, z, zn 49177, z, zp 4793, zp 103006, zn 765, zn 113438, z, zn 23924, z, zn 44759, z, zn 308, z, zp 5096],
      z2 := compactPDWitness 3 (zp 1) [zp 8294400, zp 10137600, z, zp 177868800, z, zp 3995596800] [zp 2367, zp 4283, zp 12523, z, z, zp 63189],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 8755199],
      nu := [zp 94849689600, zp 7713331200, zp 363233894400, z, zp 18287769600, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 16, cHi := qmk (zp 1) 8 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 9663676416000,
      z1 := compactPDWitness 11 (zp 1) [zp 238919040000, zn 241121255079, zp 2880000, z, zp 180000, z, zn 147884543999, z, zp 396482688000, z, zp 82706112000, zp 243364608000, zn 6335999, z, z, z, zp 149256576000, z, zn 400163327999, z, zn 83467797137, zp 36589377024, z, zp 2172788064, z, zn 17425151999, z, zp 88240320000, z, zn 57918018671, zp 186602755968, z, zp 184093699968, z, zn 184692095999, z, zp 571070016000, z, zp 139124379, z, zn 1009727999, z, zp 5173056000, z, zn 3455083826, zp 181637803968, z, zn 182325887999, z, zp 563516928000, z, zp 101420352000, z, zn 291639023999, z, zn 24527231999, zp 202840704000, z, zn 583273151999, z, zp 881996544000, z, z, zp 1763993088000, z, zp 120885696000] [zp 488790, zn 493301, zp 3803, zp 6, zn 901, zp 191273, z, z, z, zp 431972, z, zp 48, zp 11360, z, zp 2630, z, z, z, zp 426171, z, zp 3632, zn 302551, zp 1826, zn 91082, z, zp 9499, z, zp 38597, z, z, z, zn 427555, z, zn 31409, z, zp 138010, zp 811151, zn 5470, zp 461281, z, zn 25494, z, zn 102509, z, zp 7701, z, z, z, zp 1322008, z, zp 31931, z, zn 123453, z, zp 4995, zp 169206, zp 461, zn 302805, z, zn 5833, z, zn 22269, z, zn 262, z, zp 5511],
      z2 := compactPDWitness 3 (zp 1) [zp 9792000, zp 6336000, z, zp 228096000, z, zp 5018112000] [zp 2536, zp 2499, zp 14781, z, z, zp 70815],
      z3 := compactPDWitness 2 (zp 1) [zp 9792000, z, zp 9792000] [zp 2523, z, zp 2523],
      mu := [z, z, zn 5759999],
      nu := [zp 119158848000, zp 23364864000, zp 483838272000, z, zp 19646784000, z, zp 1152000, zp 44373312000, z] },
    hi := {
      certScale := zp 1932735283200,
      z1 := compactPDWitness 11 (zp 1) [zp 23928076800, zn 24383134579, zp 403200, z, zp 25200, z, zn 25837286399, z, zp 61636147200, z, zp 11794521600, zp 24850944000, zn 115199, z, z, z, zp 26330688000, z, zn 62812684799, z, zn 12020357069, zp 7266472704, z, zp 432036144, z, zn 4890931199, z, zp 18975398400, z, zn 11632577615, zp 37058401728, z, zp 36555726528, z, zn 46271462399, z, zp 123682060800, z, zp 27624084, z, zn 290879999, z, zp 1128384000, z, zn 691778204, zp 36065411328, z, zn 45735551999, z, zp 122092646400, z, zp 31195468800, z, zn 79333372799, z, zn 4905446399, zp 62390937600, z, zn 158665766399, z, zp 208342886400, z, z, zp 416685772800, z, zp 24443712000] [zp 154685, zn 157630, zp 1678, zp 3, zp 176, zp 85240, z, z, z, zp 192504, z, zp 15, zp 5068, z, zp 1143, z, z, z, zp 189896, z, zp 2074, zn 167031, zp 800, zn 57374, z, zn 53, z, zp 1653, z, z, z, zn 240365, z, zn 43860, z, zp 51871, zp 398462, zn 1612, zp 222603, z, zp 79, z, zn 2650, z, zp 2857, z, z, z, zp 642491, z, zp 41561, z, zn 46455, z, zp 2241, zp 76249, zn 723, zn 136469, z, zn 77, z, zp 665, z, zn 1047, z, zp 1776],
      z2 := compactPDWitness 3 (zp 1) [zp 1958400, zp 115200, z, zp 44236800, z, zp 1005350400] [zp 1128, zp 102, zp 6599, z, z, zp 31696],
      z3 := compactPDWitness 2 (zp 1) [zp 1958400, z, zp 1958400] [zp 1128, z, zp 1128],
      mu := [z, z, zn 806399],
      nu := [zp 23831769600, zp 4672972800, zp 96767654400, z, zp 3403814400, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 1718410752000, zn 1752770533599, zp 12672000, z, zp 792000, z, zn 593252351999, z, zp 2023566336000, z, zp 580349952000, zp 1787897088000, zn 27647999, z, z, z, zp 605134080000, z, zn 2064100607999, z, zn 591944911919, zp 262064512512, z, zp 15822616032, z, zn 39859199999, z, zp 394919424000, z, zn 458903969135, zp 752638542336, z, zp 742512462336, z, zn 525521663999, z, zp 2118021120000, z, zp 996452127, z, zn 2333951999, z, zp 23597568000, z, zn 27788085350, zp 732613038336, z, zn 519386111999, z, zp 2090460672000, z, zp 213250176000, z, zn 766611647999, z, zn 132973055999, zp 426500352000, z, zn 1533203711999, z, zp 3005087616000, z, z, zp 6010175232000, z, zp 1002269952000] [zp 1310877, zn 1337097, zp 7338, zp 10, zn 2005, zp 511906, z, z, z, zp 867540, zp 1, zp 110, zp 30910, z, zp 5323, z, z, z, zp 855883, z, zp 8085, zn 452560, zp 2061, zn 77847, z, zp 13589, z, zp 46652, z, z, z, zn 605760, z, zn 114548, z, zp 215454, zp 1543674, zn 7853, zp 771409, z, zn 46299, z, zn 156618, z, zp 18433, z, z, z, zp 2441410, z, zp 111366, z, zn 192787, z, zp 10503, zp 442719, zp 1849, zn 896461, z, zn 14880, z, zn 47256, z, zp 2685, z, zp 12125],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 27648000, z, zp 1112832000, z, zp 20252160000] [zp 5070, zp 5453, zp 32705, z, z, zp 142263],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 25343999],
      nu := [zp 480612096000, zp 167346432000, zp 2211690240000, z, zp 43382016000, z, z, zp 63392256000, z] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 283377715200, zn 290733948399, zn 14284799, z, zp 950400, z, zn 131302655999, z, zp 393831475200, z, zp 107079321600, zp 298297497600, zp 32256000, z, z, z, zp 134710272000, z, zn 404038195199, z, zn 109893358799, zp 52044740352, z, zp 3145429872, z, zn 12922214399, z, zp 83557324800, z, zn 92664336527, zp 149470361856, z, zp 147442611456, z, zn 131158425599, z, zp 449542195200, z, zp 197852292, z, zn 781977599, z, zp 5053132800, z, zn 5600372264, zp 145465261056, z, zn 129703219199, z, zp 443759616000, z, zp 64060416000, z, zn 203251161599, z, zn 26594611199, zp 128120832000, z, zn 406498406399, z, zp 681593702400, z, z, zp 1363187404800, z, zp 205462886400] [zp 532330, zn 546153, zp 3316, zn 26, zp 5308, zp 228066, z, z, z, zp 386611, zp 2, zp 294, zp 13785, z, zp 2265, z, z, z, zp 381372, z, zp 4212, zn 246656, zn 640, zn 56673, z, zn 43, z, zp 2444, z, z, z, zn 339251, z, zn 76417, z, zp 84774, zp 739826, zp 6187, zp 366317, z, zp 150, z, zn 1453, z, zp 4478, z, z, z, zp 1162778, z, zp 73192, z, zn 75854, z, zp 4652, zp 201152, zn 10054, zn 406047, z, zn 191, z, zp 828, z, zn 2669, z, zp 3782],
      z2 := compactPDWitness 3 (zp 1) [zp 13363200, zn 34099199, z, zp 214732800, z, zp 4055500800] [zp 3264, zn 10447, zp 10142, z, z, zp 63662],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zp 28569600],
      nu := [zp 96122419200, zp 33469286400, zp 442338048000, z, zp 3718656000, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 19327352832000,
      z1 := compactPDWitness 11 (zp 1) [zp 19584000, zp 213920, zp 2880000, z, zp 180000, z, zp 2304000, z, zp 2304000, z, z, zp 19584000, zn 8063999, z, z, z, zn 5759999, z, zn 6911999, z, zn 206927, zp 5119842816, z, zp 6070176, z, zp 3911040000, z, zp 4037760000, z, zn 82045007, zp 3584611584, z, zp 3517219584, z, zp 4622976000, z, zp 4791168000, z, zp 19467261, z, zp 4608000, z, zp 2304000, z, zn 4601492, zp 3489235584, z, zp 4556160000, z, zp 4730112000, z, zp 3018240000, z, zp 3088800000, z, zn 78335999, zp 6036480000, z, zp 6187392000, z, zp 3242880000, z, z, zp 6485760000, z, zp 175104000] [zp 3640, zp 59, zp 3639, zp 791, zn 2228, zp 71470, z, z, z, zp 59819, zp 49, zn 0, zp 84, z, zp 3622, z, z, z, zp 58798, z, zp 5069, zp 633, zn 1592, zp 54666, z, zn 9, z, zp 4533, z, z, z, zp 77283, z, zp 2380, z, zp 7197, zp 633, zn 1908, zp 56430, z, zn 686, z, zp 121, z, zp 6907, z, z, z, zp 80095, z, zp 4083, z, zn 1709, z, zp 6682, z, zn 56, zn 1149, z, zn 1243, z, zn 3437, z, zp 9314, z, zp 8206],
      z2 := compactPDWitness 3 (zp 1) [zp 19584000, zp 8064000, z, zp 627840000, z, zp 134784000] [zp 3573, zp 2257, zp 24818, z, z, zp 11312],
      z3 := compactPDWitness 2 (zp 1) [zp 19584000, z, zp 19584000] [zp 3568, z, zp 3568],
      mu := [z, z, zn 5759999],
      nu := [zp 2289024000, zp 3269376000, zp 2433403008000, z, zp 18072576000, z, zp 4760172288000, z, zp 2465645184000] },
    hi := {
      certScale := zp 3865470566400,
      z1 := compactPDWitness 11 (zp 1) [zp 2150323200, zn 2683826479, zp 230400, z, zp 14400, z, zn 19583999, z, zp 1843200, z, zp 1609344000, zp 3359923200, zn 1382399, z, z, z, zp 23961600, z, zn 3225599, z, zn 2012422319, zp 1016775936, z, zp 649296, z, zp 515865600, z, zp 726220800, z, zn 1507247, zp 711886464, z, zp 698408064, z, zp 611481600, z, zp 859622400, z, zp 3865356, z, zp 460800, z, zp 460800, z, zp 18405, zp 692811264, z, zp 603187200, z, zp 848102400, z, zp 266572800, z, zp 369734400, z, zn 15667199, zp 533145600, z, zp 741427200, z, zp 524390400, z, z, zp 1048780800, z, zp 1210752000] [zp 46358, zn 57893, zp 2647, zp 5, zn 413, zp 31864, z, z, z, zp 26658, z, zp 7, zp 20, z, zp 1614, z, z, z, zp 26199, z, zp 2270, zn 421, zn 186, zp 16187, z, zp 81, z, zp 1753, z, z, z, zp 22938, z, zp 978, z, zp 2182, zp 40, zn 348, zp 22786, z, zn 1, z, zp 481, z, zp 1886, z, z, z, zp 32247, z, zp 1436, z, zp 152, z, zp 2361, zp 34716, zn 987, zn 65, z, zp 10, z, zn 71, z, zn 103, z, zp 1823],
      z2 := compactPDWitness 3 (zp 1) [zp 3916800, zp 1382400, z, zp 125798400, z, zp 26956800] [zp 1597, zp 865, zp 11121, z, z, zp 5059],
      z3 := compactPDWitness 2 (zp 1) [zp 3916800, z, zp 3916800] [zp 1596, z, zp 1596],
      mu := [z, z, zn 460799],
      nu := [zp 457804800, zp 653875200, zp 486680601600, z, zp 3574425600, z, zp 939952972800, z, zp 479614003200] } }
]
private theorem onsetA3D_batch4_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch4 = true := rfl

private def onsetA3D_batch5 : List CellPairCert := [
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 4294967296000,
      z1 := compactPDWitness 11 (zp 1) [zp 297916416000, zn 318242015103, zn 23039999, z, zp 1632000, z, zp 1835264000, z, zp 217361664000, z, zp 137582336000, zp 339963904000, zp 53760000, z, z, z, zn 1953791999, z, zn 232164863999, z, zn 147024163775, zp 53893651968, z, zp 3288097248, z, zp 12486656000, z, zp 55047680000, z, zn 98250782703, zp 98423175168, z, zp 97095175168, z, zp 15150080000, z, zp 204882432000, z, zp 204920703, z, zp 761856000, z, zp 3361024000, z, zn 5993426438, zp 95804423168, z, zp 14751488000, z, zp 202313728000, z, zp 2908928000, z, zp 14098240000, z, zn 21915903999, zp 5817856000, z, zp 28198656000, z, zp 214859904000, z, z, zp 429719808000, z, zp 242634752000] [zp 545816, zn 583056, zp 2548, zn 41, zp 11440, zp 231865, z, z, z, zp 313722, zp 3, zp 684, zp 14147, z, zp 1695, z, z, z, zp 309494, z, zp 4062, zp 3362, zp 2627, zp 53724, z, zn 2, z, zp 1733, z, z, z, zp 48291, z, zn 47850, z, zp 34564, zp 398233, zp 10832, zp 236951, z, zp 119, z, zp 451, z, zp 2465, z, z, z, zp 653069, z, zp 47455, z, zn 30904, z, zp 3457, zp 252067, zn 21369, zn 422640, z, zn 184, z, zn 741, z, zn 1791, z, zp 3057],
      z2 := compactPDWitness 3 (zp 1) [zp 25088000, zn 56831999, z, zp 160512000, z, zp 2656000000] [zp 4853, zn 11710, zp 4671, z, z, zp 51521],
      z3 := compactPDWitness 2 (zp 1) [zp 4352000, z, zp 4352000] [zp 1682, z, zp 1682],
      mu := [z, z, zp 46080000],
      nu := [zp 62850048000, zp 34414848000, zp 290203136000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 551318169600, zn 585406142655, zn 56217599, z, zp 4320000, z, zp 14211993600, z, zp 380214835200, z, zp 244287590400, zp 621619200000, zp 145152000, z, z, z, zn 15068620799, z, zn 403650201599, z, zn 259550429759, zp 96327159552, z, zp 5865849072, z, zp 25350912000, z, zp 93335040000, z, zn 173825380367, zp 175917284352, z, zp 173530340352, z, zp 37380096000, z, zp 350928230400, z, zp 366195492, z, zp 1544140800, z, zp 5696870400, z, zn 10580549264, zp 171203530752, z, zp 36599500800, z, zp 346442342400, z, zp 7047244800, z, zp 34379942400, z, zn 39448627199, zp 14094489600, z, zp 68763801600, z, zp 352787558400, z, z, zp 705575116800, z, zp 421864704000] [zp 742506, zn 788418, zp 3464, zn 75, zp 24670, zp 309380, z, z, z, zp 419422, zp 6, zp 1324, zp 18854, z, zp 2530, z, z, z, zp 413737, z, zp 4766, zp 19141, zp 6400, zp 81435, z, zp 54, z, zp 2377, z, z, z, zp 89123, z, zn 57477, z, zp 53341, zp 512070, zp 21698, zp 300079, z, zp 2900, z, zp 1074, z, zp 6474, z, z, z, zp 836695, z, zp 56796, z, zn 47624, z, zp 4482, zp 329004, zn 45423, zn 558147, z, zp 493, z, zn 956, z, zp 142, z, zp 4969],
      z2 := compactPDWitness 3 (zp 1) [zp 85248000, zn 152985599, z, zp 309196800, z, zp 4773888000] [zp 9087, zn 16834, zp 4805, z, z, zp 69074],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zp 112435200],
      nu := [zp 113130086400, zp 61946726400, zp 522365644800, z, z, z, z, z, z] } },
  { cell := { pLo := qint (zp 2), pHi := some (qmk (zp 17) 8), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 6442450944000,
      z1 := compactPDWitness 11 (zp 4) [zp 256968960000, zn 337191087231, zn 108095999, z, zp 7836000, z, zp 116940672000, z, zp 168773376000, z, zp 243846528000, zp 442475520000, zp 306432000, z, z, z, zn 153351935999, z, zn 221367935999, z, zn 320279343551, zp 145805474304, z, zp 8938122144, z, zp 88152960000, z, zp 88174848000, z, zn 264715731791, zp 194926258944, z, zp 192254386944, z, zp 202972416000, z, zp 252092544000, z, zp 554398509, z, zp 5410560000, z, zp 5414784000, z, zn 16214792516, zp 189739842944, z, zp 199755648000, z, zp 249164544000, z, zp 106583040000, z, zp 130191456000, z, zn 49107455999, zp 213166080000, z, zp 260386176000, z, zp 164268288000, z, z, zp 328536576000, z, zp 711658752000] [zp 2027676, zn 2660709, zp 14004, zn 852, zp 188046, zp 1515748, z, z, z, zp 1766008, zp 62, zp 11748, zp 92892, z, zp 8320, z, z, z, zp 1741821, z, zp 43172, zp 922756, zp 111121, zp 917262, z, zp 13, z, zp 9838, z, z, z, zp 1838926, z, zn 161884, z, zp 52613, zp 1331758, zp 109656, zp 917905, z, zn 13, z, zp 3006, z, zp 9719, z, z, z, zp 2283953, z, zp 194471, z, zn 44852, z, zp 16670, zp 1924146, zn 348086, zn 2750030, z, zn 1250, z, zn 5778, z, zn 4262, z, zp 16641],
      z2 := compactPDWitness 3 (zp 1) [zp 307200000, zn 321023999, z, zp 349440000, z, zp 5343744000] [zp 17461, zn 18384, zp 3019, z, z, zp 73085],
      z3 := compactPDWitness 2 (zp 1) [zp 6528000, z, zp 6528000] [zp 2060, z, zp 2060],
      mu := [z, z, zp 216192000],
      nu := [zp 124473984000, zp 93106944000, zp 316091136000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 1288490188800,
      z1 := compactPDWitness 11 (zp 4) [zp 51623424000, zn 67426452671, zn 28684799, z, zp 1970400, z, zp 21047500800, z, zp 31438080000, z, zp 48031334400, zp 88071091200, zp 85632000, z, z, z, zn 27464524799, z, zn 41036774399, z, zn 62823113279, zp 28956259584, z, zp 1772479824, z, zp 16364620800, z, zp 16273382400, z, zn 52018235567, zp 38711409024, z, zp 38180721024, z, zp 36958156800, z, zp 46618598400, z, zp 110079564, z, zp 1003622400, z, zp 999091200, z, zn 3180547754, zp 37674125824, z, zp 36376780800, z, zp 46064179200, z, zp 17845401600, z, zp 22032672000, z, zn 9821491199, zp 35690803200, z, zp 44065996800, z, zp 28314432000, z, z, zp 56628864000, z, zp 138048076800] [zp 908828, zn 1187048, zp 6697, zn 504, zp 115069, zp 670859, z, z, z, zp 787004, zp 35, zp 6148, zp 41219, z, zp 4193, z, z, z, zp 776224, z, zp 15985, zp 370543, zp 62814, zp 379801, z, zp 917, z, zp 4678, z, z, z, zp 751369, z, zn 75198, z, zp 28911, zp 553470, zp 60951, zp 378082, z, zp 1741, z, zp 2507, z, zp 4891, z, z, z, zp 947768, z, zp 84236, z, zn 25356, z, zp 7189, zp 845596, zn 209857, zn 1204002, z, zp 23, z, zn 2164, z, zn 767, z, zp 7767],
      z2 := compactPDWitness 3 (zp 1) [zp 110284800, zn 89395199, z, zp 74572800, z, zp 1061376000] [zp 10481, zn 8529, zp 1172, z, z, zp 32572],
      z3 := compactPDWitness 2 (zp 1) [zp 1305600, z, zp 1305600] [zp 921, z, zp 921],
      mu := [z, z, zp 57369600],
      nu := [zp 24894796800, zp 18621388800, zp 63218227200, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 25769803776000,
      z1 := compactPDWitness 11 (zp 1) [zp 366630912000, zn 754706116351, zn 619775999, z, zp 42672000, z, zp 310467072000, z, zp 291803136000, z, zp 699104256000, zp 1553693184000, zp 2706432000, z, z, z, zn 638224895999, z, zn 600110591999, z, zn 1441994367743, zp 671458305024, z, zp 41193536064, z, zp 429004800000, z, zp 284285952000, z, zn 1313161097807, zp 608846367744, z, zp 600666399744, z, zp 809166336000, z, zp 655670784000, z, zp 2553096754, z, zp 26388480000, z, zp 17505792000, z, zn 80411347892, zp 592646751744, z, zp 798328320000, z, zp 646889472000, z, zp 537732096000, z, zp 429300096000, z, zn 247251455999, zp 1075464192000, z, zp 871432704000, z, zp 353075712000, z, z, zp 706151424000, z, zp 3896804352000] [zp 605493, zn 1246431, zp 9621, zn 1023, zp 148693, zp 805816, z, z, z, zp 780281, zp 70, zp 9130, zp 49436, z, zp 4142, z, z, z, zp 769808, z, zp 5768, zp 512751, zp 91845, zp 516089, z, zp 139, z, zp 5146, z, z, z, zp 1037020, z, zp 3796, z, zp 5571, zp 481926, zp 60027, zp 342329, z, zp 131, z, zp 1334, z, zp 4507, z, z, z, zp 840301, z, zp 3210, z, zp 2040, z, zp 4677, zp 1154603, zn 297368, zn 1573265, z, zn 547, z, zn 3252, z, zn 1098, z, zp 9033],
      z2 := compactPDWitness 3 (zp 1) [zp 5144064000, zn 2787839999, z, zp 1545216000, z, zp 16359936000] [zp 71657, zn 38904, zp 4725, z, z, zp 127870],
      z3 := compactPDWitness 2 (zp 1) [zp 12845568000, z, zp 26112000] [zp 113298, z, zp 4120],
      mu := [z, z, zp 1239552000],
      nu := [zp 388790784000, zp 428772864000, zp 2134706688000, zp 75052032000, z, z, z, z, z] },
    hi := {
      certScale := zp 5153960755200,
      z1 := compactPDWitness 11 (zp 1) [zp 74313830400, zn 151457860991, zn 148838399, z, zp 12508800, z, zp 48451276800, z, zp 51695308800, z, zp 138322022400, zp 308725555200, zp 789504000, z, z, z, zn 98488012799, z, zn 105187430399, z, zn 282848636159, zp 133348360704, z, zp 8166848544, z, zp 74260684800, z, zp 51138355200, z, zn 250690277807, zp 120913933824, z, zp 119277786624, z, zp 132918681600, z, zp 116017459200, z, zp 506934584, z, zp 4564070400, z, zp 3149721600, z, zn 15312718394, zp 117674010624, z, zp 131125862400, z, zp 114452582400, z, zp 73063219200, z, zp 62283955200, z, zn 49450291199, zp 146126438400, z, zp 127541452800, z, zp 55664640000, z, z, zp 111329280000, z, zp 727753420800] [zp 272603, zn 555599, zp 5734, zn 545, zp 84789, zp 355186, z, z, z, zp 347724, zp 46, zp 4446, zp 21932, z, zp 2111, z, z, z, zp 343024, z, zp 2622, zp 177736, zp 45702, zp 198439, z, zp 279, z, zp 2177, z, z, z, zp 382253, z, zp 1497, z, zp 2267, zp 189636, zp 30414, zp 137007, z, zp 460, z, zp 501, z, zp 2133, z, z, z, zp 333648, z, zp 1298, z, zp 726, z, zp 2128, zp 507413, zn 162236, zn 666290, z, zn 793, z, zn 1411, z, zn 807, z, zp 4008],
      z2 := compactPDWitness 3 (zp 1) [zp 2001715200, zn 811315199, z, zp 334848000, z, zp 3272294400] [zp 44720, zn 18141, zp 1977, z, z, zp 57188],
      z3 := compactPDWitness 2 (zp 1) [zp 2976153600, z, zp 5222400] [zp 54537, z, zp 1842],
      mu := [z, z, zp 297676800],
      nu := [zp 77758156800, zp 85754572800, zp 426941337600, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 24484608000, zn 28932786559, zp 2304000, z, zp 144000, z, zp 48384000, z, zp 92160000, z, zp 15473664000, zp 34281216000, zn 11519999, z, z, z, zn 59903999, z, zn 112895999, z, zn 18311562431, zp 10239685632, z, zp 12140352, z, zp 2317824000, z, zp 4707072000, z, zn 121789583, zp 2597806080, z, zp 2524078080, z, zp 1658880000, z, zp 3345408000, z, zp 38934522, z, zp 2304000, z, zp 6912000, z, zn 7611848, zp 2528686080, z, zp 1638144000, z, zp 3297024000, z, zp 565632000, z, zp 1069632000, z, z, zp 1131264000, z, zp 2158848000, z, zp 2209536000, z, z, zp 4419072000, z, zp 10045440000] [zp 156435, zn 184950, zp 7833, zp 15, zn 1122, zp 101122, z, z, z, zp 50843, zp 1, zp 22, zp 120, z, zp 5107, z, z, z, zp 49645, z, zp 7157, zp 309, zn 344, zp 22917, z, zn 86, z, zp 5231, z, z, z, zp 32628, z, zp 2562, z, zp 6876, zp 589, zn 501, zp 46543, z, zp 259, z, zp 509, z, zp 5434, z, z, z, zp 65799, z, zp 4250, z, zp 156, z, zp 7654, zp 98915, zn 2190, zn 1242, z, zn 1469, z, zn 570, z, zn 154, z, zp 15480],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 11520000, z, zp 1255680000, z, zp 147456000] [zp 5049, zp 2281, zp 35168, z, z, zp 11567],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 4607999],
      nu := [zp 1658880000, zp 6538752000, zp 5865785856000, z, zp 37852416000, z, zp 11419898112000, z, zp 1944546048000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 7833600, zn 13759, zp 460800, z, zp 28800, z, z, z, zp 460800, z, z, zp 7833600, zn 1382399, z, z, z, zn 921599, z, zn 921599, z, zn 2879, zp 2033551872, z, zp 837792, z, zp 1029427200, z, zp 1093939200, z, zp 343440, zp 515911680, z, zp 501166080, z, zp 731289600, z, zp 776448000, z, zp 7730712, z, zp 460800, z, zp 460800, z, zp 21465, zp 502087680, z, zp 720691200, z, zp 765849600, z, zp 530841600, z, zp 555840000, z, z, zp 1061683200, z, zp 1115596800, z, zp 598348800, z, z, zp 1196697600, z, zp 7833600] [zp 2288, zn 5, zp 2288, zp 201, zn 603, zp 45062, z, z, z, zp 22656, zp 13, z, zp 19, z, zp 2265, z, z, z, zp 22120, z, zp 3190, z, zn 402, zp 22839, z, zp 17, z, zp 2537, z, z, z, zp 32277, z, zp 2101, z, zp 3582, zp 201, zn 401, zp 24270, z, zp 4, z, zp 535, z, zp 2493, z, z, z, zp 34271, z, zp 2436, z, zp 1203, z, zp 3498, z, zn 0, zp 8, z, zp 9, z, zn 68, z, zn 59, z, zp 2286],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 1382400, z, zp 252518400, z, zp 29491200] [zp 2257, zp 612, zp 15793, z, z, zp 5172],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 921599],
      nu := [zp 331776000, zp 1307750400, zp 1173157171200, z, zp 7473254400, z, zp 2279467468800, z, zp 388608307200] } }
]
private theorem onsetA3D_batch5_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch5 = true := rfl

private def onsetA3D_batch6 : List CellPairCert := [
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 19968768000, zn 21794026719, zp 3456000, z, zp 216000, z, zp 108288000, z, zp 211968000, z, zp 8808192000, zp 23871744000, zn 9215999, z, z, z, zn 119807999, z, zn 235007999, z, zn 9630897839, zp 10239685632, z, zp 13292352, z, zp 3677184000, z, zp 7561728000, z, zn 124093583, zp 8056806912, z, zp 7910502912, z, zp 4631040000, z, zp 9494784000, z, zp 38934522, z, zp 4608000, z, zp 9216000, z, zn 7755848, zp 7842438912, z, zp 4571136000, z, zp 9365760000, z, zp 1365120000, z, zp 2726208000, z, z, zp 2730240000, z, zp 5472000000, z, zp 5644800000, z, z, zp 11289600000, z, zp 4156416000] [zp 141265, zn 154277, zp 7551, zp 24, zn 720, zp 101124, z, z, z, zp 89687, zp 2, zp 31, zp 132, z, zp 5086, z, z, z, zp 88201, z, zp 7066, zp 767, zn 204, zp 36361, z, zn 33, z, zp 5412, z, z, z, zp 51636, z, zp 2379, z, zp 6730, zp 1501, zn 464, zp 74773, z, zn 120, z, zp 1129, z, zp 6083, z, z, z, zp 105866, z, zp 4000, z, zn 588, z, zp 7255, zp 62352, zn 1496, zn 1252, z, zn 1501, z, zn 479, z, zn 34, z, zp 15788],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 9216000, z, zp 1253376000, z, zp 292608000] [zp 5048, zp 1826, zp 35162, z, z, zp 16701],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 6911999],
      nu := [zp 5144832000, zp 6538752000, zp 5194333440000, z, zp 37847808000, z, zp 13167076608000, z, zp 857931264000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 7833600, zp 216080, zp 460800, z, zp 28800, z, z, z, zp 460800, z, z, zp 7833600, zn 921599, z, z, z, zn 460799, z, zn 921599, z, zn 17999, zp 2033551872, z, zp 1298592, z, zp 1210982400, z, zp 2101248000, z, zp 573840, zp 1600042752, z, zp 1570781952, z, zp 1520640000, z, zp 2635776000, z, zp 7730712, z, zp 921600, z, zp 1382400, z, zp 35865, zp 1557169152, z, zp 1499904000, z, zp 2600294400, z, zp 731289600, z, zp 1255564800, z, z, zp 1462579200, z, zp 2515046400, z, zp 2186496000, z, z, zp 4372992000, z, zp 7833600] [zp 2319, zp 93, zp 2317, zp 199, zn 405, zp 45065, z, z, z, zp 39970, zp 12, z, zp 29, z, zp 2297, z, z, z, zp 39299, z, zp 3208, z, zn 198, zp 26870, z, zp 65, z, zp 2608, z, z, z, zp 38045, z, zp 1490, z, zp 3241, zp 199, zn 405, zp 46622, z, zp 17, z, zp 1056, z, zp 3017, z, z, z, zp 65944, z, zp 2726, z, zp 667, z, zp 3746, z, zn 7, zp 13, z, zp 15, z, zn 130, z, zn 150, z, zp 2311],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 921600, z, zp 251596800, z, zp 58521600] [zp 2257, zp 408, zp 15770, z, z, zp 7469],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 921599],
      nu := [zp 1028966400, zp 1307750400, zp 1038866688000, z, zp 7473715200, z, zp 2622990643200, z, zp 172062259200] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 16 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 25769803776000,
      z1 := compactPDWitness 11 (zp 1) [zp 251899392000, zn 251902074559, zn 3071999, z, zn 1727999, z, zn 122987519999, z, zp 298066944000, z, zp 51010560000, zp 251957760000, zn 1535999, z, z, z, zp 122996736000, z, zn 298093055999, z, zn 51003774671, zp 48874834944, z, zp 2780501184, z, zn 79378943999, z, zp 218864640000, z, zn 65892452207, zp 476336609280, z, zp 469930721280, z, zn 629847551999, z, zp 1599862272000, z, zp 185837574, z, zn 3879935999, z, zp 10911744000, z, zn 4018958582, zp 463662689280, z, zn 621384191999, z, zp 1578410496000, z, zp 420207360000, z, zn 1061136767999, z, zn 14782463999, zp 840414720000, z, zn 2122260479999, z, zp 2689850112000, z, z, zp 5379700224000, z, zp 139901952000] [zp 501887, zn 501909, zp 5954, zn 5, zn 773, zp 221055, z, z, z, zp 690165, zn 2, zn 289, zp 12577, z, zp 4335, z, z, z, zp 680896, z, zp 5864, zn 245049, zp 608, zn 359094, z, zp 146690, z, zp 457909, z, z, z, zn 912603, z, zp 762, z, zp 86942, zp 593892, zn 2107, zp 990099, z, zn 355184, z, zn 1109301, z, zp 11205, z, z, z, zp 2318086, z, zp 5878, z, zn 77862, z, zp 8351, zp 101638, zp 1529, zn 298072, z, zn 62107, z, zn 191747, z, zn 253, z, zp 9400],
      z2 := compactPDWitness 3 (zp 1) [zp 26112000, zp 3072000, z, zp 548352000, z, zp 12811776000] [zp 4121, zp 746, zp 23209, z, z, zp 113149],
      z3 := compactPDWitness 2 (zp 1) [zp 26112000, z, zp 26112000] [zp 4120, z, zp 4120],
      mu := [z, z, zp 6144000],
      nu := [zp 304174080000, zp 31209984000, zp 1208047104000, z, zp 53228544000, z, zp 307200000, zp 3072000, z] },
    hi := {
      certScale := zp 5153960755200,
      z1 := compactPDWitness 11 (zp 1) [zp 12974592000, zn 13184996959, zp 2918400, z, zn 124799, z, zn 25408511999, z, zp 58802688000, z, zp 9841766400, zp 13409587200, zn 6451199, z, z, z, zp 25846886400, z, zn 59819212799, z, zn 10004140079, zp 9706305024, z, zp 543360864, z, zn 17710694399, z, zp 46013337600, z, zn 13193557391, zp 94598138880, z, zp 93316807680, z, zn 137895014399, z, zp 333223526400, z, zp 36899304, z, zn 832204799, z, zp 2207539200, z, zn 803347544, zp 92063354880, z, zn 136062873599, z, zp 328753766400, z, zp 101316556800, z, zn 243618892799, z, zn 2956492799, zp 202633113600, z, zn 487235174399, z, zp 587600332800, z, z, zp 1175200665600, z, zp 28554547200] [zp 113898, zn 115760, zp 2688, zp 26, zn 1295, zp 98503, z, z, z, zp 307565, zn 0, zn 46, zp 5516, z, zp 2175, z, z, z, zp 303405, z, zp 2661, zn 223079, zp 8503, zn 179627, z, zp 72959, z, zp 117849, z, z, z, zn 448343, z, zn 12452, z, zp 38263, zp 516273, zn 20422, zp 466722, z, zn 168760, z, zn 272600, z, zp 4721, z, z, z, zp 1083424, z, zp 14163, z, zn 34297, z, zp 3854, zp 86408, zn 530, zn 133969, z, zn 29587, z, zn 47365, z, zp 49, z, zp 4382],
      z2 := compactPDWitness 3 (zp 1) [zp 5529600, zp 6758400, z, zp 126566400, z, zp 2562662400] [zp 1930, zp 3501, zp 10607, z, z, zp 50605],
      z3 := compactPDWitness 2 (zp 1) [zp 5222400, z, zp 5222400] [zp 1842, z, zp 1842],
      mu := [z, z, zn 5836799],
      nu := [zp 60834816000, zp 6241996800, zp 241609420800, z, zp 9960038400, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 16, cHi := qmk (zp 1) 8 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 15461882265600,
      z1 := compactPDWitness 11 (zp 1) [zp 339209625600, zn 342695636799, zp 2304000, z, zn 777599, z, zn 240594739199, z, zp 629767065600, z, zp 126649958400, zp 346249728000, zn 11059199, z, z, z, zp 243083059200, z, zn 636287385599, z, zn 127943254799, zp 83310197760, z, zp 5003213760, z, zn 23095295999, z, zp 132524236800, z, zn 151649788463, zp 280931079168, z, zp 277152058368, z, zn 304354713599, z, zp 885534105600, z, zp 316771710, z, zn 1328025599, z, zp 7805952000, z, zn 9141254594, zp 273456327168, z, zn 300526387199, z, zp 873895219200, z, zp 181339084800, z, zn 494572723199, z, zn 50136883199, zp 362678169600, z, zn 989137612799, z, zp 1409161420800, z, z, zp 2818322841600, z, zp 324699955200] [zp 582413, zn 588406, zp 4677, zp 4, zn 1866, zp 288620, z, z, z, zp 530024, zn 0, zn 167, zp 17334, z, zp 3338, z, z, z, zp 522904, z, zp 4724, zn 413099, zp 2583, zn 79996, z, zp 17530, z, zp 62997, z, z, z, zn 574227, z, zn 55097, z, zp 172916, zp 1081307, zn 8264, zp 459097, z, zn 45505, z, zn 164116, z, zp 9358, z, z, z, zp 1670742, z, zp 54431, z, zn 154712, z, zp 6342, zp 217457, zp 2182, zn 525418, z, zn 9901, z, zn 34435, z, zn 447, z, zp 7268],
      z2 := compactPDWitness 3 (zp 1) [zp 15667200, zp 11980800, z, zp 407347200, z, zp 7558041600] [zp 3211, zp 3731, zp 19700, z, z, zp 86906],
      z3 := compactPDWitness 2 (zp 1) [zp 15667200, z, zp 15667200] [zp 3191, z, zp 3191],
      mu := [z, z, zn 4607999],
      nu := [zp 179394048000, zp 53199360000, zp 753523200000, z, zp 17429299200, z, z, zp 65009664000, z] },
    hi := {
      certScale := zp 5153960755200,
      z1 := compactPDWitness 11 (zp 1) [zp 59644723200, zn 60725103199, z, z, z, z, zn 69970636799, z, zp 165985075200, z, zp 30643200000, zp 61835980800, zn 307199, z, z, z, zp 71244595200, z, zn 169007308799, z, zn 31200569999, zp 27575001600, z, zp 1657696800, z, zn 10474291199, z, zp 46430515200, z, zn 50640801455, zp 92985914880, z, zp 91724244480, z, zn 121857638399, z, zp 315400396800, z, zp 104828600, z, zn 629759999, z, zp 2791833600, z, zn 3044930474, zp 90494330880, z, zn 120444518399, z, zp 311352115200, z, zp 86076057600, z, zn 212377881599, z, zn 16712294399, zp 172152115200, z, zn 424753151999, z, zp 540158208000, z, z, zp 1080316416000, z, zp 108767846400] [zp 244219, zn 248649, zp 2746, z, zn 111, zp 166052, z, z, z, zp 304933, z, z, zp 9983, z, zp 1872, z, z, z, zp 300801, z, zp 3370, zn 286506, zp 1658, zn 63076, z, zn 32, z, zp 2532, z, z, z, zn 399620, z, zn 70668, z, zp 86369, zp 679656, zn 3981, zp 279611, z, zp 255, z, zn 3048, z, zp 4087, z, z, z, zp 1034326, z, zp 66957, z, zn 77378, z, zp 3647, zp 125474, zn 524, zn 304969, z, zn 225, z, zp 478, z, zn 1676, z, zp 3553],
      z2 := compactPDWitness 3 (zp 1) [zp 5222400, zp 307200, z, zp 131481600, z, zp 2523340800] [zp 1843, zp 167, zp 11385, z, z, zp 50215],
      z3 := compactPDWitness 2 (zp 1) [zp 5222400, z, zp 5222400] [zp 1842, z, zp 1842],
      mu := [z, z, z],
      nu := [zp 59798016000, zp 17733120000, zp 251174400000, z, zp 3890380800, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 1467224064000, zn 1506539953215, zp 14976000, z, zn 1367999, z, zn 595871999999, z, zp 1952699904000, z, zp 556116480000, zp 1546990848000, zn 32255999, z, z, z, zp 611861760000, z, zn 2005111295999, z, zn 571002787151, zp 326407117824, z, zp 19784124864, z, zn 39174911999, z, zp 398509056000, z, zn 616835397167, zp 736708939776, z, zp 726784459776, z, zn 568733183999, z, zp 2137780224000, z, zp 1241103054, z, zn 2260223999, z, zp 23779584000, z, zn 37505439242, zp 717107275776, z, zn 562622975999, z, zp 2110496256000, z, zp 250748928000, z, zn 853997759999, z, zn 155798783999, zp 501497856000, z, zn 1707975935999, z, zp 3128419584000, z, z, zp 6256839168000, z, zp 1380600576000] [zp 1211285, zn 1243753, zp 7428, zp 12, zn 2271, zp 571305, z, z, z, zp 858310, zn 0, zn 188, zp 34629, z, zp 5393, z, z, z, zp 846762, z, zp 9398, zn 491933, zp 2338, zn 68550, z, zp 21046, z, zp 59913, z, z, z, zn 662619, z, zn 164043, z, zp 188440, zp 1612090, zn 9306, zp 697470, z, zn 69161, z, zn 194726, z, zp 17906, z, z, z, zp 2490685, z, zp 157291, z, zn 168732, z, zp 10089, zp 459113, zp 2751, zn 1079694, z, zn 21447, z, zn 58665, z, zp 2356, z, zp 12140],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 34560000, z, zp 1232640000, z, zp 19848960000] [zp 5080, zp 6803, zp 34249, z, z, zp 140839],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 29951999],
      nu := [zp 470439936000, zp 208433664000, zp 2254143744000, z, zp 14199552000, z, z, z, z] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 280053504000, zn 287892821535, zn 20735999, z, zp 1929600, z, zn 122154854399, z, zp 388952524800, z, zp 108902246400, zp 295967692800, zp 47001600, z, z, z, zp 125573990400, z, zn 399819571199, z, zn 112002767279, zp 64822869504, z, zp 3933234144, z, zn 8625715199, z, zp 79885209600, z, zn 122683670351, zp 146306820096, z, zp 144321232896, z, zn 118519142399, z, zp 430450329600, z, zp 246429384, z, zn 524851199, z, zp 4851763200, z, zn 7443768644, zp 142386487296, z, zn 117254246399, z, zp 424942387200, z, zp 54441446400, z, zn 180305625599, z, zn 31159756799, zp 108882892800, z, zn 360607334399, z, zp 638750361600, z, z, zp 1277500723200, z, zp 274544640000] [zp 529198, zn 544016, zp 3293, zn 38, zp 7799, zp 254479, z, z, z, zp 382497, zp 4, zp 602, zp 15438, z, zp 2277, z, z, z, zp 377313, z, zp 4341, zn 230829, zn 423, zn 33917, z, zn 60, z, zp 2404, z, z, z, zn 309855, z, zn 78682, z, zp 81722, zp 734984, zp 7365, zp 313804, z, zp 118, z, zn 1003, z, zp 4172, z, z, z, zp 1125368, z, zp 75206, z, zn 73269, z, zp 4539, zp 205787, zn 15510, zn 481590, z, zn 255, z, zp 347, z, zn 2513, z, zp 4129],
      z2 := compactPDWitness 3 (zp 1) [zp 18892800, zn 50227199, z, zp 236390400, z, zp 3971174400] [zp 4018, zn 12500, zp 8796, z, z, zp 62995],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zp 41472000],
      nu := [zp 94087987200, zp 41686732800, zp 450828748800, z, z, z, z, z, z] } }
]
private theorem onsetA3D_batch6_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch6 = true := rfl

private def onsetA3D_batch7 : List CellPairCert := [
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 39168000, zn 362239, zp 5760000, z, zp 360000, z, zp 4608000, z, zp 4608000, z, z, zp 39168000, zn 16127999, z, z, z, zn 11519999, z, zn 11519999, z, zn 77183, zp 10239685632, z, zp 10988352, z, zp 7819776000, z, zp 8073216000, z, zn 167927183, zp 7165615104, z, zp 7030831104, z, zp 9243648000, z, zp 9580032000, z, zp 38934522, z, zp 9216000, z, zp 4608000, z, zn 9411848, zp 6974959104, z, zp 9110016000, z, zp 9457920000, z, zp 6035328000, z, zp 6176448000, z, zn 161279999, zp 12070656000, z, zp 12372480000, z, zp 6484608000, z, z, zp 12969216000, z, zp 366336000] [zp 5102, zn 70, zp 5101, zp 1129, zn 3145, zp 101071, z, z, z, zp 84572, zp 71, zp 1, zp 108, z, zp 5077, z, z, z, zp 83134, z, zp 7111, zp 903, zn 2245, zp 77289, z, zp 160, z, zp 6535, z, z, z, zp 109299, z, zp 3316, z, zp 10015, zp 903, zn 2245, zp 79797, z, zn 800, z, zp 507, z, zp 9860, z, z, z, zp 113276, z, zp 5740, z, zn 2745, z, zp 9170, z, zn 14, zn 1661, z, zn 1817, z, zn 4983, z, zp 13556, z, zp 11770],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 16128000, z, zp 1257984000, z, zp 269568000] [zp 5053, zp 3192, zp 35131, z, z, zp 15998],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 11519999],
      nu := [zp 4575744000, zp 6538752000, zp 4866407424000, z, zp 37794816000, z, zp 9519563520000, z, zp 4930887168000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 4320000000, zn 5390707839, zp 691200, z, zp 43200, z, zn 40089599, z, zp 4147200, z, zp 3231129600, zp 6747033600, zn 2764799, z, z, z, zp 49305600, z, zn 6451199, z, zn 4039378559, zp 2033551872, z, zp 1298592, z, zp 1031270400, z, zp 1451980800, z, zn 3135599, zp 1423056384, z, zp 1396099584, z, zp 1222502400, z, zp 1718784000, z, zp 7730712, z, zp 921600, z, zp 921600, z, zp 35865, zp 1384925184, z, zp 1205913600, z, zp 1695283200, z, zp 533145600, z, zp 739008000, z, zn 32255999, zp 1066291200, z, zp 1481932800, z, zp 1048320000, z, z, zp 2096640000, z, zp 2428876800] [zp 65707, zn 82040, zp 3703, zp 11, zn 513, zp 45064, z, z, z, zp 37690, zp 1, zp 15, zp 29, z, zp 2275, z, z, z, zp 37042, z, zp 3203, zn 609, zn 201, zp 22883, z, zp 115, z, zp 2560, z, z, z, zp 32436, z, zp 1378, z, zp 3121, zp 63, zn 343, zp 32217, z, zn 2, z, zp 694, z, zp 2692, z, z, z, zp 45604, z, zp 1882, z, zp 43, z, zp 3293, zp 49175, zn 1358, zn 96, z, zp 11, z, zn 124, z, zn 138, z, zp 2508],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 2764800, z, zp 251596800, z, zp 53913600] [zp 2259, zp 1224, zp 15728, z, z, zp 7154],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 1382399],
      nu := [zp 915148800, zp 1307750400, zp 973281484800, z, zp 7473715200, z, zp 1879704576000, z, zp 959119718400] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 12884901888000,
      z1 := compactPDWitness 11 (zp 1) [zp 895464192000, zn 955660268863, zn 74879999, z, zp 5304000, z, zp 2428416000, z, zp 657969408000, z, zp 411511296000, zp 1019929344000, zp 174336000, z, z, z, zn 2571263999, z, zn 702124799999, z, zn 439360893215, zp 175782472704, z, zp 10733732544, z, zp 38413056000, z, zp 158737920000, z, zn 334736164847, zp 283798287360, z, zp 279967119360, z, zp 39983616000, z, zp 594064896000, z, zp 668380534, z, zp 2345472000, z, zp 9701376000, z, zn 20437053902, zp 276247247360, z, zp 38827776000, z, zp 586664448000, z, zp 8414592000, z, zp 36487488000, z, zn 72030719999, zp 16829184000, z, zp 72981504000, z, zp 626939520000, z, z, zp 1253879040000, z, zp 826467072000] [zp 946287, zn 1009904, zp 4162, zn 78, zp 22684, zp 418645, z, z, z, zp 532723, zp 6, zp 1360, zp 25566, z, zp 2947, z, z, z, zp 525540, z, zp 7155, zp 2566, zp 4904, zp 91490, z, zn 71, z, zp 3033, z, z, z, zp 75055, z, zn 86190, z, zp 61341, zp 695317, zp 18939, zp 378276, z, zp 304, z, zp 541, z, zp 4278, z, z, z, zp 1115147, z, zp 85318, z, zn 54813, z, zp 6115, zp 434869, zn 44290, zn 797087, z, zn 429, z, zn 1177, z, zn 3014, z, zp 5424],
      z2 := compactPDWitness 3 (zp 1) [zp 82176000, zn 184319999, z, zp 505344000, z, zp 7662336000] [zp 8808, zn 20926, zp 7924, z, z, zp 87508],
      z3 := compactPDWitness 2 (zp 1) [zp 13056000, z, zp 13056000] [zp 2913, z, zp 2913],
      mu := [z, z, zp 149760000],
      nu := [zp 181224960000, zp 112249344000, zp 867230976000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 564873984000, zn 597867172831, zn 64281599, z, zp 4276800, z, zp 22880563200, z, zp 374875545600, z, zp 244119859200, zp 632804659200, zp 152985600, z, z, z, zn 24194764799, z, zn 396711014399, z, zn 258543234719, zp 104728637952, z, zp 6383107872, z, zp 28176537600, z, zp 85927219200, z, zn 197390049839, zp 169082887680, z, zp 166789946880, z, zp 42638745600, z, zp 327227904000, z, zp 398134392, z, zp 1718323200, z, zp 5250816000, z, zn 12026245634, zp 164552263680, z, zp 41824051200, z, zp 323028172800, z, zp 8517196800, z, zp 38320704000, z, zn 43218431999, zp 17034393600, z, zp 76645324800, z, zp 319415500800, z, z, zp 638831001600, z, zp 477471283200] [zp 751579, zn 795480, zp 3423, zn 85, zp 24820, zp 322661, z, z, z, zp 411194, zp 6, zp 1323, zp 19681, z, zp 2538, z, z, z, zp 405624, z, zp 4362, zp 30443, zp 6521, zp 86832, z, zp 231, z, zp 2329, z, z, z, zp 103695, z, zn 54354, z, zp 57660, zp 498784, zp 18147, zp 265045, z, zp 3010, z, zp 1156, z, zp 6272, z, z, z, zp 795800, z, zp 53378, z, zn 51573, z, zp 4675, zp 324809, zn 47805, zn 607993, z, zp 412, z, zn 744, z, zp 473, z, zp 5002],
      z2 := compactPDWitness 3 (zp 1) [zp 89395200, zn 161279999, z, zp 324864000, z, zp 4585881600] [zp 9316, zn 17311, zp 4748, z, z, zp 67700],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zp 128563200],
      nu := [zp 108734976000, zp 67349606400, zp 520338585600, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 17) 8, pHi := some (qmk (zp 35) 16), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 25769803776000,
      z1 := compactPDWitness 11 (zp 1) [zp 1016988672000, zn 1329131949823, zn 471551999, z, zp 33504000, z, zp 460721664000, z, zp 668259840000, z, zp 958225920000, zp 1737149952000, zp 1324032000, z, z, z, zn 601769471999, z, zn 873030143999, z, zn 1253730248063, zp 641203485696, z, zp 39327953856, z, zp 340316160000, z, zp 326080512000, z, zn 1237384621871, zp 713244496896, z, zp 703428688896, z, zp 741585408000, z, zp 924913152000, z, zp 2438058366, z, zp 20901888000, z, zp 20041728000, z, zn 75839406146, zp 694267152896, z, zp 729458688000, z, zp 914499072000, z, zp 389605632000, z, zp 476092800000, z, zn 222829055999, zp 779211264000, z, zp 952198656000, z, zp 605296896000, z, z, zp 1210593792000, z, zp 3289175040000] [zp 1008454, zn 1317988, zp 6802, zn 467, zp 104051, zp 793957, z, z, z, zp 844533, zp 33, zp 6438, zp 48690, z, zp 4182, z, z, z, zp 832920, z, zp 22421, zp 456859, zp 53804, zp 421851, z, zp 60, z, zp 4910, z, z, z, zp 878101, z, zn 86056, z, zp 27123, zp 662657, zp 50748, zp 404442, z, zp 130, z, zp 1411, z, zp 4758, z, z, z, zp 1095177, z, zp 102765, z, zn 23366, z, zp 8144, zp 950193, zn 203876, zn 1531223, z, zn 602, z, zn 3243, z, zn 1951, z, zp 8527],
      z2 := compactPDWitness 3 (zp 1) [zp 1336320000, zn 1387007999, z, zp 1494528000, z, zp 19631616000] [zp 36430, zn 38072, zp 5985, z, z, zp 140080],
      z3 := compactPDWitness 2 (zp 1) [zp 26112000, z, zp 26112000] [zp 4120, z, zp 4120],
      mu := [z, z, zp 943104000],
      nu := [zp 455456256000, zp 409453056000, zp 1237335552000, zp 41310720000, z, z, z, z, z] },
    hi := {
      certScale := zp 5153960755200,
      z1 := compactPDWitness 11 (zp 1) [zp 204017971200, zn 265638482303, zn 127641599, z, zp 8918400, z, zp 81414144000, z, zp 122488320000, z, zp 188552908800, zp 345887232000, zp 384614400, z, z, z, zn 105899519999, z, zn 159389183999, z, zn 245920440959, zp 127339900416, z, zp 7796695776, z, zp 63790387200, z, zp 60246528000, z, zn 239089103567, zp 141646895616, z, zp 139701551616, z, zp 134193254400, z, zp 169179955200, z, zp 484092936, z, zp 3914342400, z, zp 3702374400, z, zn 14622752204, zp 137851426816, z, zp 132024729600, z, zp 167219712000, z, zp 64504934400, z, zp 79129267200, z, zn 44565811199, zp 129009868800, z, zp 158261145600, z, zp 102132172800, z, z, zp 204264345600, z, zp 622752153600] [zp 451682, zn 588109, zp 3480, zn 282, zp 62772, zp 351280, z, z, z, zp 376358, zp 20, zp 3337, zp 21599, z, zp 2178, z, z, z, zp 371193, z, zp 8071, zp 180247, zp 30293, zp 176326, z, zp 583, z, zp 2353, z, z, z, zp 356558, z, zn 40533, z, zp 15225, zp 271183, zp 27646, zp 166784, z, zp 1121, z, zp 1296, z, zp 2513, z, z, z, zp 449519, z, zp 44757, z, zn 13404, z, zp 3532, zp 417447, zn 119540, zn 658924, z, zn 44, z, zn 1030, z, zn 110, z, zp 3949],
      z2 := compactPDWitness 3 (zp 1) [zp 510259200, zn 401510399, z, zp 324096000, z, zp 3890688000] [zp 22550, zn 17804, zp 2304, z, z, zp 62361],
      z3 := compactPDWitness 2 (zp 1) [zp 5222400, z, zp 5222400] [zp 1842, z, zp 1842],
      mu := [z, z, zp 255283200],
      nu := [zp 91091251200, zp 81890611200, zp 247467110400, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 6442450944000,
      z1 := compactPDWitness 11 (zp 1) [zp 90119424000, zn 184365540991, zn 163967999, z, zp 11256000, z, zp 76452480000, z, zp 71832576000, z, zp 170737152000, zp 377206656000, zp 713088000, z, z, z, zn 156195455999, z, zn 146822015999, z, zn 350081149823, zp 177884771328, z, zp 10916198208, z, zp 104338176000, z, zp 67092480000, z, zn 360444318383, zp 142390441728, z, zp 140476969728, z, zp 189595776000, z, zp 153431808000, z, zp 676374138, z, zp 6421248000, z, zp 4134528000, z, zn 22079825138, zp 138601849728, z, zp 187056384000, z, zp 151376640000, z, zp 126234432000, z, zp 100427040000, z, zn 66670847999, zp 252468864000, z, zp 204306816000, z, zp 82671552000, z, z, zp 165343104000, z, zp 1052632320000] [zp 300195, zn 614151, zp 4714, zn 545, zp 80107, zp 414084, z, z, z, zp 377344, zp 37, zp 4885, zp 25417, z, zp 2085, z, z, z, zp 372278, z, zp 2907, zp 254676, zp 45406, zp 243526, z, zp 59, z, zp 2489, z, z, z, zp 502448, z, zp 1943, z, zp 2927, zp 239286, zp 28830, zp 156765, z, zp 87, z, zp 574, z, zp 2224, z, z, z, zp 406610, z, zp 1522, z, zp 1105, z, zp 2372, zp 568753, zn 165530, zn 837688, z, zn 339, z, zn 1429, z, zn 658, z, zp 4805],
      z2 := compactPDWitness 3 (zp 1) [zp 1366656000, zn 734591999, z, zp 403200000, z, zp 3826944000] [zp 36938, zn 19886, zp 2330, z, z, zp 61844],
      z3 := compactPDWitness 2 (zp 1) [zp 3456000000, z, zp 6528000] [zp 58768, z, zp 2060],
      mu := [z, z, zp 327936000],
      nu := [zp 90926208000, zp 113591808000, zp 518254848000, zp 25564416000, z, z, z, z, z] },
    hi := {
      certScale := zp 3865470566400,
      z1 := compactPDWitness 11 (zp 1) [zp 54740736000, zn 110936300095, zn 119462399, z, zp 9813600, z, zp 35530444800, z, zp 38026828800, z, zp 101270707200, zp 224853811200, zp 633139200, z, z, z, zn 71812454399, z, zn 76942310399, z, zn 206006302079, zp 105981156864, z, zp 6491918304, z, zp 54654105600, z, zp 36334310400, z, zn 204965588591, zp 84834152064, z, zp 83685953664, z, zp 93322828800, z, zp 81278899200, z, zp 402895944, z, zp 3360614400, z, zp 2239948800, z, zn 12522831254, zp 82560996864, z, zp 92063923200, z, zp 80182425600, z, zp 51334732800, z, zp 43493817600, z, zn 40002508799, zp 102669465600, z, zp 89415936000, z, zp 38940019200, z, z, zp 77880038400, z, zp 582930432000] [zp 233965, zn 474157, zp 5123, zn 510, zp 76323, zp 316472, z, z, z, zp 291261, zp 42, zp 3882, zp 19577, z, zp 1804, z, z, z, zp 287323, z, zp 2266, zp 151862, zp 37949, zp 163791, z, zp 190, z, zp 1879, z, z, z, zp 320410, z, zp 1224, z, zp 2048, zp 162532, zp 24165, zp 109245, z, zp 335, z, zp 418, z, zp 1799, z, z, z, zp 279059, z, zp 1049, z, zp 709, z, zp 1817, zp 432846, zn 150010, zn 610781, z, zn 664, z, zn 1095, z, zn 543, z, zp 3645],
      z2 := compactPDWitness 3 (zp 1) [zp 1631232000, zn 650419199, z, zp 263808000, z, zp 2296396800] [zp 40372, zn 16110, zp 1704, z, z, zp 47907],
      z3 := compactPDWitness 2 (zp 1) [zp 2430259200, z, zp 3916800] [zp 49284, z, zp 1596],
      mu := [z, z, zp 238924800],
      nu := [zp 54555724800, zp 68155084800, zp 310952908800, z, z, z, z, z, z] } }
]
private theorem onsetA3D_batch7_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch7 = true := rfl

private def onsetA3D_batch8 : List CellPairCert := [
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 24436224000, zn 28874752639, zp 2304000, z, zp 144000, z, zp 48384000, z, zp 94464000, z, zp 15446016000, zp 34212096000, zn 11519999, z, z, z, zn 59903999, z, zn 115199999, z, zn 18280473407, zp 10239685632, z, zp 12140352, z, zp 2317824000, z, zp 4704768000, z, zn 124401455, zp 2597806080, z, zp 2524078080, z, zp 1661184000, z, zp 3343104000, z, zp 38934522, z, zp 2304000, z, zp 4608000, z, zn 7775090, zp 2528686080, z, zp 1640448000, z, zp 3297024000, z, zp 565632000, z, zp 1069632000, z, z, zp 1131264000, z, zp 2158848000, z, zp 2209536000, z, z, zp 4419072000, z, zp 10040832000] [zp 156279, zn 184764, zp 7804, zp 15, zn 1126, zp 101120, z, z, z, zp 50839, zp 1, zp 22, zp 120, z, zp 5069, z, z, z, zp 49649, z, zp 7104, zp 310, zn 345, zp 22918, z, zn 87, z, zp 5192, z, z, z, zp 32676, z, zp 2555, z, zp 6619, zp 604, zn 450, zp 46522, z, zn 192, z, zp 598, z, zp 5575, z, z, z, zp 65759, z, zp 4529, z, zn 216, z, zp 7813, zp 98836, zn 2434, zn 1271, z, zn 1510, z, zn 467, z, zn 302, z, zp 15774],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 11520000, z, zp 1255680000, z, zp 147456000] [zp 5049, zp 2281, zp 35168, z, z, zp 11567],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 4607999],
      nu := [zp 1658880000, zp 6538752000, zp 5865444864000, z, zp 38951424000, z, zp 11419349760000, z, zp 1944493056000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 7833600, zn 88639, zp 460800, z, zp 28800, z, z, z, z, z, z, zp 7833600, zn 1382399, z, z, z, zn 460799, z, zn 921599, z, zp 2880, zp 2033551872, z, zp 837792, z, zp 1029427200, z, zp 1093939200, z, zp 333360, zp 515911680, z, zp 501166080, z, zp 731289600, z, zp 776448000, z, zp 7730712, z, zp 460800, z, zp 460800, z, zp 20835, zp 502087680, z, zp 720691200, z, zp 765849600, z, zp 530841600, z, zp 555840000, z, z, zp 1061683200, z, zp 1115596800, z, zp 598348800, z, z, zp 1196697600, z, zp 7833600] [zp 2291, zn 38, zp 2291, zp 201, zn 599, zp 45062, z, z, z, zp 22657, zp 13, z, zp 19, z, zp 2269, z, z, z, zp 22120, z, zp 3196, z, zn 200, zp 22842, z, zp 16, z, zp 2541, z, z, z, zp 32277, z, zp 2105, z, zp 3587, z, zn 401, zp 24271, z, zp 5, z, zp 534, z, zp 2497, z, z, z, zp 34270, z, zp 2440, z, zp 1207, z, zp 3502, z, zp 1, zp 7, z, zp 9, z, zn 66, z, zn 57, z, zp 2290],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 1382400, z, zp 252518400, z, zp 29491200] [zp 2257, zp 612, zp 15793, z, z, zp 5172],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 921599],
      nu := [zp 331776000, zp 1307750400, zp 1173088972800, z, zp 7689830400, z, zp 2279334758400, z, zp 388585728000] } },
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 4294967296000,
      z1 := compactPDWitness 11 (zp 1) [zp 2213632000, zn 2415153439, zp 256000, z, zp 16000, z, zp 12032000, z, zp 24064000, z, zp 975616000, zp 2644224000, zn 1023999, z, z, z, zn 13567999, z, zn 26879999, z, zn 1066393679, zp 1137742848, z, zp 1348928, z, zp 409088000, z, zp 839936000, z, zn 14206383, zp 894799872, z, zp 878543872, z, zp 515072000, z, zp 1054464000, z, zp 4326058, z, zp 512000, z, zp 1024000, z, zn 887898, zp 870991872, z, zp 508416000, z, zp 1040128000, z, zp 151936000, z, zp 303296000, z, z, zp 303872000, z, zp 608768000, z, zp 626944000, z, z, zp 1253888000, z, zp 461824000] [zp 47034, zn 51348, zp 2459, zp 5, zn 302, zp 33708, z, z, z, zp 29889, z, zp 7, zp 40, z, zp 1698, z, z, z, zp 29393, z, zp 2362, zp 256, zn 175, zp 12135, z, zp 16, z, zp 1774, z, z, z, zp 17233, z, zp 799, z, zp 2197, zp 512, zn 246, zp 24916, z, zp 16, z, zp 436, z, zp 2047, z, z, z, zp 35279, z, zp 1335, z, zn 115, z, zp 2456, zp 20743, zn 515, zn 428, z, zn 514, z, zn 99, z, zp 6, z, zp 5422],
      z2 := compactPDWitness 3 (zp 1) [zp 4352000, zp 1024000, z, zp 139520000, z, zp 32512000] [zp 1683, zp 609, zp 11732, z, z, zp 5567],
      z3 := compactPDWitness 2 (zp 1) [zp 4352000, z, zp 4352000] [zp 1682, z, zp 1682],
      mu := [z, z, zn 511999],
      nu := [zp 571392000, zp 726528000, zp 577114880000, z, zp 4327168000, z, zp 1462937344000, z, zp 95327488000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 7833600, zn 207759, zp 460800, z, zp 28800, z, z, z, zp 460800, z, z, zp 7833600, zn 921599, z, z, z, zn 460799, z, zn 921599, z, zn 125999, zp 2033551872, z, zp 1298592, z, zp 1210521600, z, zp 2100787200, z, zp 563760, zp 1599326208, z, zp 1570065408, z, zp 1520179200, z, zp 2635315200, z, zp 7730712, z, zp 921600, z, zp 1382400, z, zp 35235, zp 1556471808, z, zp 1499443200, z, zp 2599833600, z, zp 731059200, z, zp 1255334400, z, z, zp 1462118400, z, zp 2514585600, z, zp 2186265600, z, z, zp 4372531200, z, zp 7833600] [zp 2298, zn 89, zp 2296, zp 201, zn 393, zp 45064, z, z, z, zp 39960, zp 13, z, zp 29, z, zp 2275, z, z, z, zp 39291, z, zp 3180, z, zn 200, zp 26860, z, zp 66, z, zp 2643, z, z, z, zp 38043, z, zp 1475, z, zp 3182, zp 201, zn 393, zp 46613, z, zp 17, z, zp 1216, z, zp 3042, z, z, z, zp 65949, z, zp 2703, z, zp 532, z, zp 3614, z, zn 54, zp 12, z, zp 15, z, zn 126, z, zn 140, z, zp 2289],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 921600, z, zp 251596800, z, zp 58521600] [zp 2257, zp 408, zp 15770, z, z, zp 7469],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 921599],
      nu := [zp 1028505600, zp 1307750400, zp 1038806784000, z, zp 7690291200, z, zp 2622838579200, z, zp 172052121600] } },
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 32 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 6442450944000,
      z1 := compactPDWitness 11 (zp 1) [zp 25920000000, zn 25919207759, zp 576000, z, zp 36000, z, zn 15624959999, z, zp 36655872000, z, zp 5999232000, zp 25931136000, zn 1151999, z, z, z, zp 15631104000, z, zn 36670463999, z, zn 6000240005, zp 29973390336, z, zp 1785016896, z, zn 18871679999, z, zp 50744832000, z, zn 57930811247, zp 110603397888, z, zp 109115589888, z, zn 161937791999, z, zp 386540160000, z, zp 113968306, z, zn 780287999, z, zp 2216832000, z, zn 3584782742, zp 107660565888, z, zn 159765887999, z, zp 381360384000, z, zp 119140224000, z, zn 283509407999, z, zn 5342207999, zp 238280448000, z, zn 567015551999, z, zp 675952704000, z, z, zp 1351905408000, z, zp 128306688000] [zp 160990, zn 160998, zp 2892, zp 4, zn 198, zp 173122, z, z, z, zp 332568, z, zp 12, zp 10311, z, zp 2341, z, z, z, zp 328100, z, zp 2911, zn 97054, zp 1836, zn 109003, z, zp 146803, z, zp 276192, z, z, z, zn 486931, z, zn 1131, z, zp 34268, zp 227690, zn 4367, zp 293107, z, zn 344044, z, zn 647904, z, zp 5359, z, z, z, zp 1162290, z, zp 4244, z, zn 30769, z, zp 4402, zp 37265, zn 237, zn 334625, z, zn 57477, z, zn 107759, z, zp 261, z, zp 5041],
      z2 := compactPDWitness 3 (zp 1) [zp 6528000, zp 1152000, z, zp 176640000, z, zp 2975616000] [zp 2061, zp 559, zp 13193, z, z, zp 54528],
      z3 := compactPDWitness 2 (zp 1) [zp 6528000, z, zp 6528000] [zp 2060, z, zp 2060],
      mu := [z, z, zn 1151999],
      nu := [zp 70627968000, zp 19140096000, zp 284217984000, zp 384000, zp 33408000, z, zp 213888000, zp 1920000, zp 768000] },
    hi := {
      certScale := zp 3865470566400,
      z1 := compactPDWitness 11 (zp 4) [zp 3115008000, zn 3160362679, zp 2764800, z, zn 57599, z, zn 9320601599, z, zp 21561753600, z, zp 3477196800, zp 3213849600, zn 6451199, z, z, z, zp 9483494400, z, zn 21938918399, z, zn 3530520269, zp 17857709568, z, zp 1058852448, z, zn 11936793599, z, zp 31498905600, z, zn 34129947311, zp 65895894144, z, zp 65003094144, z, zn 100107417599, z, zp 235724774400, z, zp 67887528, z, zn 484761599, z, zp 1351756800, z, zn 2110083434, zp 64130194944, z, zn 98769484799, z, zp 232556313600, z, zp 76420800000, z, zn 179407353599, z, zn 3205324799, zp 152841600000, z, zn 358812748799, z, zp 421961356800, z, z, zp 843922713600, z, zp 75146342400] [zp 223204, zn 226544, zp 8865, zp 198, zn 6578, zp 534472, z, z, z, zp 1026798, zn 3, zn 105, zp 31697, z, zp 7831, z, z, z, zp 1012906, z, zp 9222, zn 668131, zp 42150, zn 356574, z, zp 453009, z, zp 664961, z, z, z, zn 1559915, z, zn 28619, z, zp 106246, zp 1545619, zn 98117, zp 941174, z, zn 1048069, z, zn 1538918, z, zp 16350, z, z, z, zp 3673163, z, zp 36154, z, zn 95469, z, zp 13973, zp 249257, zn 2284, zn 1021837, z, zn 175154, z, zn 255153, z, zp 725, z, zp 15814],
      z2 := compactPDWitness 3 (zp 1) [zp 4377600, zp 6681600, z, zp 114508800, z, zp 1785600000] [zp 1728, zp 3866, zp 9908, z, z, zp 42240],
      z3 := compactPDWitness 2 (zp 1) [zp 3916800, z, zp 3916800] [zp 1596, z, zp 1596],
      mu := [z, z, zn 5529599],
      nu := [zp 42376780800, zp 11484057600, zp 170530790400, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 32, cHi := qmk (zp 1) 16 },
    sysScale := zp 4608000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 335121408000, zn 336965769279, zp 19584000, z, zp 1224000, z, zn 380404223999, z, zp 910616832000, z, zp 156172032000, zp 338897664000, zn 34559999, z, z, z, zp 382586112000, z, zn 915849215999, z, zn 157039110503, zp 224111287296, z, zp 13417131456, z, zn 82702079999, z, zp 305544960000, z, zn 438436410767, zp 665247624192, z, zp 656298888192, z, zn 903244031999, z, zp 2263516416000, z, zp 852141966, z, zn 3638015999, z, zp 15153408000, z, zn 26811094472, zp 647547336192, z, zn 891293183999, z, zp 2233329408000, z, zp 632974464000, z, zn 1554477119999, z, zn 87989759999, zp 1265948928000, z, zn 3108934655999, z, zp 3866994432000, z, z, zp 7733988864000, z, zp 961539840000] [zp 578886, zn 582093, zp 7172, zp 34, zn 2072, zp 473386, z, z, z, zp 815619, zp 2, zp 172, zp 28344, z, zp 5987, z, z, z, zp 804663, z, zp 7166, zn 657131, zp 10260, zn 174610, z, zp 218927, z, zp 350165, z, z, z, zn 1107432, z, zn 25408, z, zp 197184, zp 1573052, zn 25863, zp 645220, z, zn 523354, z, zn 837517, z, zp 13199, z, z, z, zp 2775212, z, zp 30410, z, zn 176479, z, zp 10158, zp 269780, zn 212, zn 926191, z, zn 93527, z, zn 148369, z, zp 188, z, zp 12371],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 34560000, z, zp 1179648000, z, zp 17897472000] [zp 5082, zp 6801, zp 33467, z, z, zp 133732],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 39167999],
      nu := [zp 424806912000, zp 143110656000, zp 1726935552000, z, zp 2304000, z, zp 2304000, zp 95351040000, z] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 28528588800, zn 28990184479, zp 5068800, z, zn 143999, z, zn 54623692799, z, zp 126357811200, z, zp 21111091200, zp 29474611200, zn 11059199, z, z, z, zp 55536998400, z, zn 128473343999, z, zn 21451777559, zp 44507414016, z, zp 2665130976, z, zn 18455039999, z, zp 63710668800, z, zn 86168357999, zp 132114949632, z, zp 130323820032, z, zn 192359116799, z, zp 465173452800, z, zp 169198536, z, zn 860313599, z, zp 3248640000, z, zn 5259037094, zp 128574892032, z, zn 189912729599, z, zp 459031449600, z, zp 144351820800, z, zn 342602380799, z, zn 17597951999, zp 288703641600, z, zn 685200844799, z, zp 822582374400, z, z, zp 1645164748800, z, zp 187679232000] [zp 168896, zn 171644, zp 3171, zp 30, zn 1862, zp 210953, z, z, z, zp 363473, zn 0, zn 45, zp 12633, z, zp 2643, z, z, z, zp 358552, z, zp 3573, zn 323414, zp 7697, zn 87369, z, zp 92159, z, zp 153511, z, z, z, zn 529225, z, zn 44150, z, zp 81681, zp 748138, zn 18699, zp 301741, z, zn 213269, z, zn 354900, z, zp 5748, z, z, z, zp 1279803, z, zp 43508, z, zn 73148, z, zp 4670, zp 124994, zp 901, zn 408480, z, zn 37240, z, zn 61471, z, zp 89, z, zp 5462],
      z2 := compactPDWitness 3 (zp 1) [zp 8294400, zp 11520000, z, zp 233164800, z, zp 3582259200] [zp 2366, zp 4869, zp 14379, z, z, zp 59829],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 10137599],
      nu := [zp 84961382400, zp 28622131200, zp 345387110400, z, z, z, z, z, z] } }
]
private theorem onsetA3D_batch8_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch8 = true := rfl

private def onsetA3D_batch9 : List CellPairCert := [
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 16, cHi := qmk (zp 1) 8 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 77309411328000,
      z1 := compactPDWitness 11 (zp 1) [zp 1283088384000, zn 1298638237119, zp 23040000, z, zn 3167999, z, zn 1127683583999, z, zp 2827874304000, z, zp 539315712000, zp 1314528768000, zn 69119999, z, z, z, zp 1141452288000, z, zn 2862438911999, z, zn 545803632431, zp 560916845568, z, zp 33902998848, z, zn 100035071999, z, zp 630853632000, z, zn 1105791686063, zp 1335185731584, z, zp 1317216835584, z, zn 1608463871999, z, zp 4369102848000, z, zp 2132783178, z, zn 5529599999, z, zp 36840960000, z, zn 67104317258, zp 1299660355584, z, zn 1588727807999, z, zp 4312203264000, z, zp 1053068544000, z, zn 2708129663999, z, zn 298814975999, zp 2106137088000, z, zn 5416220159999, z, zp 7218097920000, z, z, zp 14436195840000, z, zp 2418066432000] [zp 1132724, zn 1146473, zp 9995, zp 20, zn 4581, zp 748913, z, z, z, zp 1155491, zn 2, zn 320, zp 45268, z, zp 7594, z, z, z, zp 1139963, z, zp 10936, zn 995550, zp 7926, zn 133497, z, zp 67592, z, zp 198667, z, z, z, zn 1392016, z, zn 171901, z, zp 372624, zp 2496527, zn 23581, zp 842147, z, zn 168768, z, zn 496769, z, zp 19885, z, z, z, zp 3781165, z, zp 166083, z, zn 333372, z, zp 15500, zp 476123, zp 5911, zn 1476506, z, zn 34640, z, zn 98792, z, zn 88, z, zp 16760],
      z2 := compactPDWitness 3 (zp 1) [zp 78336000, zp 73728000, z, zp 2308608000, z, zp 35937792000] [zp 7195, zp 10247, zp 46659, z, z, zp 189503],
      z3 := compactPDWitness 2 (zp 1) [zp 78336000, z, zp 78336000] [zp 7136, z, zp 7136],
      mu := [z, z, zn 46079999],
      nu := [zp 852609024000, zp 358184448000, zp 3608759808000, z, z, z, z, zp 177463296000, z] },
    hi := {
      certScale := zp 15461882265600,
      z1 := compactPDWitness 11 (zp 1) [zp 166411468800, zn 169370378719, zn 921599, z, zn 57599, z, zn 203232153599, z, zp 483226214400, z, zp 88079155200, zp 172412006400, zp 1843200, z, z, z, zp 206864179200, z, zn 491860684799, z, zn 89655126479, zp 111395363328, z, zp 6741487008, z, zn 24487833599, z, zp 130999910400, z, zn 217474006607, zp 265161406464, z, zp 261563019264, z, zn 353041919999, z, zp 904224153600, z, zp 423478488, z, zn 1481932799, z, zp 7929446400, z, zn 13162578884, zp 258056331264, z, zn 348959231999, z, zp 892635033600, z, zp 253623859200, z, zn 619006233599, z, zn 59762995199, zp 507247718400, z, zn 1238004633599, z, zp 1557426124800, z, z, zp 3114852249600, z, zp 471262924800] [zp 407929, zn 415194, zp 4442, zn 1, zp 204, zp 333752, z, z, z, zp 514933, z, zn 12, zp 20199, z, zp 3222, z, z, z, zp 507955, z, zp 5728, zn 498203, zp 2721, zn 73375, z, zp 53, z, zp 4446, z, z, z, zn 685606, z, zn 122477, z, zp 148945, zp 1184583, zn 6149, zp 392519, z, zp 310, z, zn 5300, z, zp 6858, z, z, z, zp 1756002, z, zp 116013, z, zn 133389, z, zp 7105, zp 215918, zn 1602, zn 651601, z, zn 245, z, zp 60, z, zn 2323, z, zp 6681],
      z2 := compactPDWitness 3 (zp 1) [zp 15667200, zn 1843199, z, zp 441446400, z, zp 7196774400] [zp 3192, zn 577, zp 20872, z, z, zp 84801],
      z3 := compactPDWitness 2 (zp 1) [zp 15667200, z, zp 15667200] [zp 3191, z, zp 3191],
      mu := [z, z, zp 1843200],
      nu := [zp 170521804800, zp 71636889600, zp 721751961600, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 12884901888000,
      z1 := compactPDWitness 11 (zp 1) [zp 471850752000, zn 484848887743, zp 4992000, z, zn 455999, z, zn 200956415999, z, zp 649414656000, z, zp 181647360000, zp 498233856000, zn 11519999, z, z, z, zp 206499072000, z, zn 667332095999, z, zn 186644929967, zp 121156383744, z, zp 7362225984, z, zn 9503999999, z, zp 127971840000, z, zn 238272829871, zp 240660274176, z, zp 237416242176, z, zn 190232063999, z, zp 702263808000, z, zp 460674874, z, zn 562943999, z, zp 7729152000, z, zn 14494334546, zp 234257010176, z, zn 188276735999, z, zp 693388032000, z, zp 86888064000, z, zn 288375359999, z, zn 59195135999, zp 173776128000, z, zn 576744191999, z, zp 1034666112000, z, z, zp 2069332224000, z, zp 539101440000] [zp 686911, zn 705839, zp 4505, zp 7, zn 1418, zp 348066, z, z, z, zp 490567, zn 0, zn 103, zp 21151, z, zp 3027, z, z, z, zp 483963, z, zp 5739, zn 292550, zp 1127, zn 27293, z, zp 4722, z, zp 23008, z, z, z, zn 387779, z, zn 105546, z, zp 110719, zp 945413, zn 4904, zp 367625, z, zn 15363, z, zn 73091, z, zp 10249, z, z, z, zp 1431534, z, zp 100832, z, zn 99183, z, zp 5724, zp 264441, zp 1759, zn 684559, z, zn 4825, z, zn 21582, z, zp 1216, z, zp 7258],
      z2 := compactPDWitness 3 (zp 1) [zp 13056000, zp 12288000, z, zp 420096000, z, zp 6488064000] [zp 2935, zp 4186, zp 19953, z, z, zp 80521],
      z3 := compactPDWitness 2 (zp 1) [zp 13056000, z, zp 13056000] [zp 2913, z, zp 2913],
      mu := [z, z, zn 9983999],
      nu := [zp 153678336000, zp 77366784000, zp 736816896000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 2576980377600,
      z1 := compactPDWitness 11 (zp 4) [zp 91522560000, zn 94041465823, zn 10214399, z, zp 744000, z, zn 40629657599, z, zp 128798822400, z, zp 35604787200, zp 96635289600, zp 23193600, z, z, z, zp 41748326400, z, zn 132335155199, z, zn 36610589519, zp 24061069824, z, zp 1460655264, z, zn 2035507199, z, zp 25726924800, z, zn 46850816207, zp 47793962496, z, zp 47145079296, z, zn 38846054399, z, zp 140599756800, z, zp 91470104, z, zn 125491199, z, zp 1568256000, z, zn 2843083004, zp 46513309696, z, zn 38446233599, z, zp 138814156800, z, zp 18221721600, z, zn 59390476799, z, zn 11839027199, zp 36443443200, z, zn 118779647999, z, zp 208897228800, z, z, zp 417794457600, z, zp 105077452800] [zp 1210102, zn 1243418, zp 7805, zn 134, zp 26031, zp 619908, z, z, z, zp 874465, zp 10, zp 1567, zp 37634, z, zp 5554, z, z, z, zp 862609, z, zp 10269, zn 537205, zp 110, zn 52658, z, zn 3777, z, zp 12481, z, z, z, zn 710761, z, zn 197693, z, zp 197016, zp 1702981, zp 19998, zp 663551, z, zp 12936, z, zn 32602, z, zp 16337, z, z, z, zp 2572539, z, zp 188150, z, zn 176708, z, zp 10641, zp 470767, zn 52340, zn 1206932, z, zp 1790, z, zn 5463, z, zn 88, z, zp 11997],
      z2 := compactPDWitness 3 (zp 1) [zp 9676800, zn 24575999, z, zp 86323200, z, zp 1297766400] [zp 2968, zn 8278, zp 4112, z, z, zp 36013],
      z3 := compactPDWitness 2 (zp 1) [zp 2611200, z, zp 2611200] [zp 1303, z, zp 1303],
      mu := [z, z, zp 20428800],
      nu := [zp 30735667200, zp 15473356800, zp 147363379200, zp 153600, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 39168000, zn 409599, zp 4608000, z, zp 288000, z, zp 4608000, z, zp 4608000, z, z, zp 39168000, zn 16127999, z, z, z, zn 11519999, z, zn 11519999, z, zn 610559, zp 10239685632, z, zp 10988352, z, zp 7822080000, z, zp 8073216000, z, zn 173338415, zp 7165615104, z, zp 7030831104, z, zp 9245952000, z, zp 9580032000, z, zp 38934522, z, zp 9216000, z, zp 4608000, z, zn 9719090, zp 6974959104, z, zp 9112320000, z, zp 9457920000, z, zp 6037632000, z, zp 6177600000, z, zn 165887999, zp 12075264000, z, zp 12374784000, z, zp 6484608000, z, z, zp 12969216000, z, zp 387072000] [zp 5128, zn 79, zp 5127, zp 899, zn 3130, zp 101075, z, z, z, zp 84574, zp 56, zp 1, zp 108, z, zp 5104, z, z, z, zp 83132, z, zp 7148, zp 899, zn 2232, zp 77312, z, zp 157, z, zp 6471, z, z, z, zp 109324, z, zp 3352, z, zp 9972, zp 899, zn 2232, zp 79796, z, zn 798, z, zp 428, z, zp 9884, z, z, z, zp 113274, z, zp 5760, z, zn 2816, z, zp 9177, z, zn 118, zn 1718, z, zn 1867, z, zn 5097, z, zp 13918, z, zp 12167],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 16128000, z, zp 1257984000, z, zp 269568000] [zp 5053, zp 3192, zp 35131, z, z, zp 15998],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 9215999],
      nu := [zp 4575744000, zp 6538752000, zp 4866140160000, z, zp 38889216000, z, zp 9519040512000, z, zp 4930615296000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 4339353600, zn 5417631999, z, z, z, z, zn 41932799, z, zp 3686400, z, zp 3239884800, zp 6782976000, zn 2764799, z, z, z, zp 51148800, z, zn 6451199, z, zn 4051987199, zp 2033551872, z, zp 1298592, z, zp 1032192000, z, zp 1451520000, z, zn 3251663, zp 1423056384, z, zp 1396099584, z, zp 1223424000, z, zp 1718323200, z, zp 7730712, z, zp 460800, z, zp 921600, z, zp 35235, zp 1384925184, z, zp 1206835200, z, zp 1694822400, z, zp 533836800, z, zp 739468800, z, zn 33177599, zp 1067673600, z, zp 1482854400, z, zp 1047628800, z, z, zp 2095257600, z, zp 2431180800] [zp 65854, zn 82266, zp 3537, z, zn 781, zp 45059, z, z, z, zp 37689, z, z, zp 29, z, zp 2268, z, z, z, zp 37042, z, zp 3193, zn 636, zn 348, zp 22901, z, zn 87, z, zp 2500, z, z, z, zp 32461, z, zp 1379, z, zp 3079, zp 56, zn 521, zp 32204, z, zn 2, z, zp 721, z, zp 2670, z, z, z, zp 45592, z, zp 1874, z, zp 102, z, zp 3244, zp 49198, zn 1305, zn 94, z, zp 17, z, zn 53, z, zn 128, z, zp 2536],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 2764800, z, zp 251596800, z, zp 53913600] [zp 2259, zp 1224, zp 15728, z, z, zp 7154],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, z],
      nu := [zp 915148800, zp 1307750400, zp 973228032000, z, zp 7690291200, z, zp 1879548364800, z, zp 959041382400] } },
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 2675787264000, zn 2853634496191, zn 235007999, z, zp 17568000, z, zp 1509120000, z, zp 1975933440000, z, zp 1225619712000, zp 3043385856000, zp 552960000, z, z, z, zn 1545983999, z, zn 2107047167999, z, zn 1307694030047, zp 566545425408, z, zp 34618817088, z, zp 118729728000, z, zp 462055680000, z, zn 1109362577903, zp 824716836864, z, zp 813579300864, z, zp 109382400000, z, zp 1732633344000, z, zp 2154184818, z, zp 7255296000, z, zp 28258560000, z, zn 67777826678, zp 802773540864, z, zp 105979392000, z, zp 1711164672000, z, zp 24923520000, z, zp 97988544000, z, zn 231789311999, zp 49847040000, z, zp 195996672000, z, zp 1836330624000, z, z, zp 3672661248000, z, zp 2733419520000] [zp 1635779, zn 1744510, zp 7455, zn 143, zp 40557, zp 751590, z, z, z, zp 908132, zp 11, zp 2513, zp 45925, z, zp 5070, z, z, z, zp 895882, z, zp 12475, zp 923, zp 8511, zp 157512, z, zp 23, z, zp 5202, z, z, z, zp 120448, z, zn 154506, z, zp 107023, zp 1207946, zp 30548, zp 613353, z, zp 91, z, zp 656, z, zp 6900, z, z, z, zp 1907909, z, zp 152537, z, zn 95666, z, zp 10565, zp 749257, zn 81380, zn 1471485, z, zn 611, z, zn 2053, z, zn 4916, z, zp 9814],
      z2 := compactPDWitness 3 (zp 1) [zp 260352000, zn 585215999, z, zp 1580544000, z, zp 22275072000] [zp 15715, zn 37239, zp 13428, z, z, zp 149203],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zp 470016000],
      nu := [zp 526639104000, zp 361778688000, zp 2581187328000, zp 4608000, z, z, z, z, z] },
    hi := {
      certScale := zp 2576980377600,
      z1 := compactPDWitness 11 (zp 1) [zp 190101196800, zn 200812717343, zn 22732799, z, zp 1497600, z, zp 9631641600, z, zp 122876313600, z, zp 80886067200, zp 212133273600, zp 53299200, z, z, z, zn 10166630399, z, zn 129781862399, z, zn 85501830239, zp 37504390656, z, zp 2287499616, z, zp 10087987200, z, zp 26967552000, z, zn 72681982511, zp 54594920448, z, zp 53854722048, z, zp 15286425600, z, zp 103405056000, z, zp 142575976, z, zp 615782400, z, zp 1649356800, z, zn 4431558194, zp 53132034048, z, zp 15009024000, z, zp 102074112000, z, zp 3205017600, z, zp 13486041600, z, zn 15452620799, zp 6410035200, z, zp 26973388800, z, zp 98855500800, z, z, zp 197711001600, z, zp 175246694400] [zp 436005, zn 460573, zp 1915, zn 51, zp 15290, zp 193054, z, z, z, zp 233654, zp 3, zp 826, zp 11784, z, zp 1478, z, z, z, zp 230489, z, zp 2405, zp 22091, zp 4054, zp 51940, z, zp 217, z, zp 1396, z, z, z, zp 65423, z, zn 29261, z, zp 35675, zp 281823, zp 9750, zp 138993, z, zp 1687, z, zp 873, z, zp 3541, z, z, z, zp 442557, z, zp 28862, z, zn 31832, z, zp 2690, zp 185516, zn 30144, zn 374047, z, zp 231, z, zn 498, z, zp 369, z, zp 2888],
      z2 := compactPDWitness 3 (zp 1) [zp 31180800, zn 56217599, z, zp 113049600, z, zp 1480396800] [zp 5503, zn 10215, zp 2789, z, z, zp 38464],
      z3 := compactPDWitness 2 (zp 1) [zp 2611200, z, zp 2611200] [zp 1303, z, zp 1303],
      mu := [z, z, zp 45465600],
      nu := [zp 35109273600, zp 24118579200, zp 172079155200, zp 153600, z, z, z, z, z] } }
]
private theorem onsetA3D_batch9_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch9 = true := rfl

private def onsetA3D_batch10 : List CellPairCert := [
  { cell := { pLo := qmk (zp 35) 16, pHi := some (qmk (zp 9) 4), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 25769803776000,
      z1 := compactPDWitness 11 (zp 1) [zp 992581632000, zn 1293253503231, zn 511487999, z, zp 35616000, z, zp 448312320000, z, zp 652658688000, z, zp 930352128000, zp 1685076480000, zp 1420800000, z, z, z, zn 583772159999, z, zn 850053119999, z, zn 1213722663551, zp 697537391616, z, zp 42801974976, z, zp 331471872000, z, zp 304014336000, z, zn 1402505763407, zp 658741082112, z, zp 649640282112, z, zp 684641280000, z, zp 855779328000, z, zp 2652257686, z, zp 20370432000, z, zp 18699264000, z, zn 86000312132, zp 641213914112, z, zp 673102848000, z, zp 846448128000, z, zp 360259584000, z, zp 439523712000, z, zn 246518783999, zp 720519168000, z, zp 879060480000, z, zp 561982464000, z, z, zp 1123964928000, z, zp 3690200064000] [zp 996280, zn 1298082, zp 6969, zn 512, zp 108248, zp 828137, z, z, z, zp 811623, zp 36, zp 6659, zp 50814, z, zp 4145, z, z, z, zp 800421, z, zp 23058, zp 449986, zp 49876, zp 394022, z, zp 72, z, zp 4736, z, z, z, zp 843546, z, zn 90583, z, zp 27127, zp 655096, zp 45303, zp 361591, z, zp 49, z, zp 1114, z, zp 4653, z, z, z, zp 1054405, z, zp 107587, z, zn 23302, z, zp 8333, zp 933826, zn 220782, zn 1664128, z, zn 481, z, zn 2783, z, zn 1452, z, zp 8841],
      z2 := compactPDWitness 3 (zp 1) [zp 1443840000, zn 1488383999, z, zp 1588224000, z, zp 18201600000] [zp 37878, zn 39293, zp 5930, z, z, zp 134880],
      z3 := compactPDWitness 2 (zp 1) [zp 26112000, z, zp 26112000] [zp 4120, z, zp 4120],
      mu := [z, z, zp 1022976000],
      nu := [zp 420652032000, zp 445426176000, zp 1197851136000, zp 81652224000, z, z, z, z, z] },
    hi := {
      certScale := zp 15461882265600,
      z1 := compactPDWitness 11 (zp 1) [zp 596559974400, zn 774767954815, zn 415180799, z, zp 27504000, z, zp 235405209600, z, zp 355948646400, z, zp 548850585600, zp 1006264627200, zp 1257984000, z, z, z, zn 305418239999, z, zn 462015590399, z, zn 714218739839, zp 415582622208, z, zp 25450445088, z, zp 188633088000, z, zp 169383628800, z, zn 802700272655, zp 392468345856, z, zp 387067309056, z, zp 371191910400, z, zp 467157196800, z, zp 1579870968, z, zp 11580825600, z, zp 10417766400, z, zn 49105654784, zp 381952045056, z, zp 365031014400, z, zp 461893017600, z, zp 178691788800, z, zp 217544371200, z, zn 147911270399, zp 357383577600, z, zp 435096576000, z, zp 281675059200, z, z, zp 563350118400, z, zp 2053990195200] [zp 772370, zn 1003104, zp 6277, zn 537, zp 114518, zp 634400, z, z, z, zp 626469, zp 36, zp 5691, zp 39090, z, zp 3776, z, z, z, zp 617856, z, zp 14185, zp 304783, zp 49595, zp 288647, z, zp 1190, z, zp 3974, z, z, z, zp 592515, z, zn 74550, z, zp 27331, zp 460853, zp 42730, zp 259676, z, zp 1970, z, zp 2064, z, zp 4390, z, z, z, zp 745699, z, zp 81679, z, zn 23844, z, zp 6141, zp 710606, zn 224010, zn 1224251, z, zp 7, z, zn 1442, z, zn 360, z, zp 6886],
      z2 := compactPDWitness 3 (zp 1) [zp 1681920000, zn 1311436799, z, zp 1046937600, z, zp 10802073600] [zp 40947, zn 32027, zp 3983, z, z, zp 103908],
      z3 := compactPDWitness 2 (zp 1) [zp 15667200, z, zp 15667200] [zp 3191, z, zp 3191],
      mu := [z, z, zp 830361600],
      nu := [zp 252391219200, zp 267255705600, zp 718710681600, zp 921600, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 19) 8), mLo := qint (z), mHi := qmk (zp 1) 2, cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 524295936000, zn 1064749371903, zn 1066751999, z, zp 73872000, z, zp 445888512000, z, zp 418894848000, z, zp 985851648000, zp 2162506752000, zp 4582656000, z, z, z, zn 904303871999, z, zn 849968639999, z, zn 2007295653887, zp 1148883346944, z, zp 70527641184, z, zp 607385088000, z, zp 374863104000, z, zn 2410643970287, zp 787211011584, z, zp 776628739584, z, zp 1050782976000, z, zp 848775168000, z, zp 4368417699, z, zp 37405440000, z, zp 23122944000, z, zn 147730162742, zp 766265635584, z, zp 1036707840000, z, zp 837407232000, z, zp 701354880000, z, zp 555211584000, z, zn 436849919999, zp 1402709760000, z, zp 1133015040000, z, zp 457618176000, z, z, zp 915236352000, z, zp 6903793152000] [zp 724074, zn 1470497, zp 11451, zn 1472, zp 211006, zp 1050878, z, z, z, zp 887242, zp 102, zp 13101, zp 64483, z, zp 5126, z, z, z, zp 875329, z, zp 7231, zp 615805, zp 107928, zp 557171, z, zp 156, z, zp 6216, z, z, z, zp 1184325, z, zp 4679, z, zp 7052, zp 578525, zp 65549, zp 344363, z, zn 59, z, zp 1482, z, zp 5448, z, z, z, zp 956644, z, zp 3962, z, zp 2646, z, zp 5718, zp 1361534, zn 450895, zn 2201487, z, zn 800, z, zn 3137, z, zn 1530, z, zp 11610],
      z2 := compactPDWitness 3 (zp 1) [zp 8904960000, zn 4723199999, z, zp 2555136000, z, zp 21164544000] [zp 94294, zn 50089, zp 5699, z, z, zp 145434],
      z3 := compactPDWitness 2 (zp 1) [zp 22611456000, z, zp 39168000] [zp 150325, z, zp 5046],
      mu := [z, z, zp 2133504000],
      nu := [zp 502689024000, zp 733641984000, zp 2971570176000, zp 143294976000, z, z, z, z, z] },
    hi := {
      certScale := zp 2576980377600,
      z1 := compactPDWitness 11 (zp 4) [zp 35537510400, zn 71391958527, zn 83865599, z, zp 7200000, z, zp 22578124800, z, zp 24448051200, z, zp 65042688000, zp 143442278400, zp 450355200, z, z, z, zn 45233817599, z, zn 49039564799, z, zn 131244349439, zp 76054219008, z, zp 4660921488, z, zp 34952448000, z, zp 22177996800, z, zn 153210842159, zp 52112095488, z, zp 51406610688, z, zp 56343398400, z, zp 49304371200, z, zp 289126268, z, zp 2150860800, z, zp 1369190400, z, zn 9366353714, zp 50715737088, z, zp 55583385600, z, zp 48639283200, z, zp 30462028800, z, zp 25770201600, z, zn 29123327999, zp 60924057600, z, zp 53310412800, z, zp 23326464000, z, z, zp 46652928000, z, zp 427091712000] [zp 754047, zn 1514854, zp 16654, zn 1779, zp 270797, zp 1069355, z, z, z, zp 913115, zp 153, zp 13896, zp 66219, z, zp 5844, z, z, z, zp 900769, z, zp 7339, zp 479082, zp 119982, zp 493383, z, zp 312, z, zp 6110, z, z, z, zp 987273, z, zp 4009, z, zp 6840, zp 518759, zp 72785, zp 314265, z, zp 1012, z, zp 1447, z, zp 5906, z, z, z, zp 863932, z, zp 3455, z, zp 2272, z, zp 6078, zp 1380131, zn 553117, zn 2150020, z, zn 2279, z, zn 3458, z, zn 2167, z, zp 11946],
      z2 := compactPDWitness 3 (zp 1) [zp 1177651200, zn 462796799, z, zp 184934400, z, zp 1410969600] [zp 34303, zn 13490, zp 1411, z, z, zp 37551],
      z3 := compactPDWitness 2 (zp 1) [zp 1771315200, z, zp 2611200] [zp 42076, z, zp 1303],
      mu := [z, z, zp 167731200],
      nu := [zp 33512601600, zp 48909465600, zp 198104678400, z, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 37) 16), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qint (z), cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 12884901888000,
      z1 := compactPDWitness 11 (zp 1) [zp 8132352000, zn 9609993919, zp 1152000, z, zn 695999, z, zp 16896000, z, zp 32256000, z, zp 5139456000, zp 11384064000, zn 3071999, z, z, z, zn 19967999, z, zn 39167999, z, zn 6082105823, zp 3413228544, z, zp 4046784, z, zp 772608000, z, zp 1568256000, z, zn 42337775, zp 865935360, z, zp 841359360, z, zp 552960000, z, zp 1114368000, z, zp 12978174, z, zp 768000, z, zp 1536000, z, zn 2646110, zp 842895360, z, zp 546048000, z, zp 1099008000, z, zp 188544000, z, zp 356544000, z, z, zp 377088000, z, zp 719616000, z, zp 736512000, z, z, zp 1473024000, z, zp 3343872000] [zp 90157, zn 106590, zp 4288, zp 13, zn 398, zp 58387, z, z, z, zp 29359, zn 7, zn 191, zp 68, z, zp 2992, z, z, z, zp 28658, z, zp 4201, zp 187, zp 2, zp 13232, z, zn 42, z, zp 3070, z, z, z, zp 18834, z, zp 1499, z, zp 4015, zp 358, zn 240, zp 26858, z, zn 111, z, zp 351, z, zp 3296, z, z, z, zp 37957, z, zp 2680, z, zp 176, z, zp 4595, zp 57005, zn 1360, zn 746, z, zn 807, z, zn 270, z, zn 199, z, zp 9333],
      z2 := compactPDWitness 3 (zp 1) [zp 13056000, zp 3840000, z, zp 418560000, z, zp 49152000] [zp 2915, zp 1317, zp 20304, z, z, zp 6678],
      z3 := compactPDWitness 2 (zp 1) [zp 13056000, z, zp 13056000] [zp 2913, z, zp 2913],
      mu := [z, z, zn 2303999],
      nu := [zp 552960000, zp 2179584000, zp 1955035392000, z, zp 13350144000, z, zp 3806259456000, z, zp 648148992000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 7833600, zn 380959, zp 460800, z, zp 28800, z, z, z, zp 460800, z, z, zp 7833600, zn 1382399, z, z, z, zn 460799, z, zn 921599, z, zn 67679, zp 2033551872, z, zp 837792, z, zp 1029427200, z, zp 1093939200, z, zp 323280, zp 515911680, z, zp 501166080, z, zp 731289600, z, zp 776448000, z, zp 7730712, z, zp 460800, z, zp 460800, z, zp 20205, zp 502087680, z, zp 720691200, z, zp 765849600, z, zp 530841600, z, zp 555840000, z, z, zp 1061683200, z, zp 1115596800, z, zp 598118400, z, z, zp 1196236800, z, zp 7833600] [zp 2296, zn 165, zp 2290, zp 201, zn 588, zp 45062, z, z, z, zp 22657, zp 13, zp 1, zp 19, z, zp 2273, z, z, z, zp 22119, z, zp 3202, z, zn 200, zp 22842, z, zp 16, z, zp 2546, z, z, z, zp 32276, z, zp 2110, z, zp 3593, zp 201, zn 387, zp 24270, z, zp 4, z, zp 543, z, zp 2455, z, z, z, zp 34269, z, zp 2445, z, zp 1211, z, zp 3441, z, zn 29, zp 7, z, zp 9, z, zn 62, z, zn 57, z, zp 2294],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 1382400, z, zp 252518400, z, zp 29491200] [zp 2257, zp 612, zp 15793, z, z, zp 5172],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 921599],
      nu := [zp 331776000, zp 1307750400, zp 1173021235200, z, zp 7906406400, z, zp 2279202508800, z, zp 388563148800] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 37) 16), mLo := qmk (zp 3) 4, mHi := qmk (zp 7) 8, cLo := qint (z), cHi := qmk (zp 1) 8 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 19812096000, zn 21618856095, zp 2304000, z, zp 144000, z, zp 110592000, z, zp 223488000, z, zp 8743680000, zp 23671296000, zn 9215999, z, z, z, zn 122111999, z, zn 248831999, z, zn 9558039311, zp 10239685632, z, zp 12140352, z, zp 3679488000, z, zp 7559424000, z, zn 130469327, zp 8053198848, z, zp 7906894848, z, zp 4633344000, z, zp 9490176000, z, zp 38934522, z, zp 4608000, z, zp 9216000, z, zn 8154332, zp 7838926848, z, zp 4573440000, z, zp 9361152000, z, zp 1366272000, z, zp 2728512000, z, z, zp 2732544000, z, zp 5476608000, z, zp 5642496000, z, z, zp 11284992000, z, zp 4154112000] [zp 140710, zn 153640, zp 7270, zp 16, zn 921, zp 101124, z, z, z, zp 89668, zp 1, zp 22, zp 120, z, zp 5111, z, z, z, zp 88179, z, zp 7107, zp 786, zn 186, zp 36384, z, zp 46, z, zp 5386, z, z, z, zp 51672, z, zp 2396, z, zp 6633, zp 1588, zn 660, zp 74748, z, zp 47, z, zp 1393, z, zp 6128, z, z, z, zp 105837, z, zp 4017, z, zn 271, z, zp 7390, zp 62140, zn 1486, zn 1313, z, zn 1570, z, zn 230, z, zn 175, z, zp 16537],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 9216000, z, zp 1255680000, z, zp 292608000] [zp 5048, zp 1826, zp 35195, z, z, zp 16701],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 4607999],
      nu := [zp 5142528000, zp 6538752000, zp 5193729792000, z, zp 40043520000, z, zp 13165896960000, z, zp 857975040000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 7833600, zn 81615, zp 460800, z, zp 28800, z, z, z, zp 460800, z, z, zp 7833600, zn 921599, z, z, z, zn 460799, z, zn 921599, z, zp 72720, zp 2033551872, z, zp 1298592, z, zp 1210521600, z, zp 2100787200, z, zp 553680, zp 1599326208, z, zp 1570065408, z, zp 1520179200, z, zp 2635315200, z, zp 7730712, z, zp 921600, z, zp 1382400, z, zp 34605, zp 1556471808, z, zp 1499443200, z, zp 2599833600, z, zp 730828800, z, zp 1255104000, z, z, zp 1461657600, z, zp 2514124800, z, zp 2186265600, z, z, zp 4372531200, z, zp 7833600] [zp 2305, zn 34, zp 2304, zp 200, zn 396, zp 45065, z, z, z, zp 39960, zp 12, z, zp 29, z, zp 2282, z, z, z, zp 39291, z, zp 3190, z, zn 199, zp 26860, z, zp 65, z, zp 2608, z, z, z, zp 38042, z, zp 1480, z, zp 3117, zp 200, zn 396, zp 46613, z, zp 17, z, zp 1152, z, zp 3078, z, z, z, zp 65949, z, zp 2711, z, zp 404, z, zp 3641, z, zp 32, zp 13, z, zp 15, z, zn 126, z, zn 138, z, zp 2297],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 921600, z, zp 251596800, z, zp 58521600] [zp 2257, zp 408, zp 15770, z, z, zp 7469],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 921599],
      nu := [zp 1028505600, zp 1307750400, zp 1038745958400, z, zp 7906867200, z, zp 2622684672000, z, zp 172042444800] } }
]
private theorem onsetA3D_batch10_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch10 = true := rfl

private def onsetA3D_batch11 : List CellPairCert := [
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 37) 16), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qint (z), cHi := qmk (zp 1) 16 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 19327352832000,
      z1 := compactPDWitness 11 (zp 1) [zp 39664512000, zn 40275853359, zp 14976000, z, zn 215999, z, zn 88462079999, z, zp 206614656000, z, zp 33805440000, zp 40935168000, zn 33407999, z, z, z, zp 89925120000, z, zn 210037247999, z, zn 34326656531, zp 140433067008, z, zp 8449322688, z, zn 42845183999, z, zp 150289920000, z, zn 285934824431, zp 323217589248, z, zp 318867061248, z, zn 470757887999, z, zp 1135982592000, z, zp 533970918, z, zn 1641599999, z, zp 6855552000, z, zn 17576767826, zp 314617717248, z, zn 464716799999, z, zp 1121004288000, z, zp 350763264000, z, zn 834548255999, z, zn 43781759999, zp 701526528000, z, zn 1669086719999, z, zp 2003005440000, z, z, zp 4006010880000, z, zp 633148416000] [zp 199143, zn 202245, zp 5036, zp 75, zn 3613, zp 374718, z, z, z, zp 568517, zn 0, zn 43, zp 22548, z, zp 4366, z, z, z, zp 560876, z, zp 5460, zn 444212, zp 16856, zn 114087, z, zp 213280, z, zp 307641, z, z, z, zn 828045, z, zn 52382, z, zp 114524, zp 1037518, zn 40454, zp 400476, z, zn 498211, z, zn 718496, z, zp 9189, z, z, z, zp 1998152, z, zp 53036, z, zn 102568, z, zp 7705, zp 169754, zp 1080, zn 763090, z, zn 84823, z, zn 121443, z, zp 301, z, zp 8554],
      z2 := compactPDWitness 3 (zp 1) [zp 20736000, zp 34560000, z, zp 655488000, z, zp 8701056000] [zp 3760, zp 9192, zp 23757, z, z, zp 93244],
      z3 := compactPDWitness 2 (zp 1) [zp 19584000, z, zp 19584000] [zp 3568, z, zp 3568],
      mu := [z, z, zn 29951999],
      nu := [zp 206396928000, zp 89676288000, zp 813066624000, zp 9697536000, z, z, z, z, z] },
    hi := {
      certScale := zp 3865470566400,
      z1 := compactPDWitness 11 (zp 4) [zp 7460812800, zn 7577887959, zp 2995200, z, zn 43199, z, zn 17461324799, z, zp 40710067200, z, zp 6629299200, zp 7704345600, zn 6681599, z, z, z, zp 17755084800, z, zn 41396198399, z, zn 6733207979, zp 27889325568, z, zp 1678570848, z, zn 8463513599, z, zp 29750169600, z, zn 56830746959, zp 64189444608, z, zp 63319223808, z, zn 93767731199, z, zp 225873331200, z, zp 106023528, z, zn 336383999, z, zp 1387238400, z, zn 3488985404, zp 62469470208, z, zn 92557439999, z, zp 222875366400, z, zp 70090099200, z, zn 166448159999, z, zn 8756351999, zp 140180198400, z, zn 332894361599, z, zp 398769062400, z, z, zp 797538124800, z, zp 125843788800] [zp 345474, zn 350955, zp 8882, zp 139, zn 6554, zp 667956, z, z, z, zp 1013415, zn 1, zn 78, zp 40207, z, zp 7692, z, z, z, zp 999696, z, zp 9904, zn 808688, zp 30078, zn 202268, z, zp 357678, z, zp 545611, z, z, z, zn 1480422, z, zn 95427, z, zp 205189, zp 1885412, zn 72369, zp 711524, z, zn 833909, z, zn 1272134, z, zp 16452, z, z, z, zp 3566133, z, zp 96525, z, zn 183792, z, zp 13800, zp 307024, zp 2305, zn 1361345, z, zn 141333, z, zn 213869, z, zn 91, z, zp 15271],
      z2 := compactPDWitness 3 (zp 1) [zp 4147200, zp 6912000, z, zp 129024000, z, zp 1740441600] [zp 1682, zp 4109, zp 10527, z, z, zp 41703],
      z3 := compactPDWitness 2 (zp 1) [zp 3916800, z, zp 3916800] [zp 1596, z, zp 1596],
      mu := [z, z, zn 5990399],
      nu := [zp 41279385600, zp 17935257600, zp 162613324800, zp 3223296000, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 37) 16), mLo := qmk (zp 7) 8, mHi := qint (zp 1), cLo := qmk (zp 1) 16, cHi := qmk (zp 1) 8 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 77309411328000,
      z1 := compactPDWitness 11 (zp 1) [zp 834665472000, zn 849363178879, zp 41472000, z, zn 2015999, z, zn 972734975999, z, zp 2354609664000, z, zp 430649856000, zp 864460800000, zn 92159999, z, z, z, zp 989973504000, z, zn 2396367359999, z, zn 438175731167, zp 641968395264, z, zp 38911120704, z, zn 94708223999, z, zp 624807936000, z, zn 1300245711695, zp 1308298438656, z, zp 1290668230656, z, zn 1696919039999, z, zp 4411178496000, z, zp 2440966794, z, zn 5262335999, z, zp 36711936000, z, zn 79041221540, zp 1273488454656, z, zn 1677500927999, z, zp 4355057664000, z, zp 1192773888000, z, zn 2945305727999, z, zn 331034111999, zp 2385547776000, z, zn 5890572287999, z, zp 7514279424000, z, z, zp 15028558848000, z, zp 2865885696000] [zp 913587, zn 929700, zp 9580, zp 45, zn 5213, zp 801197, z, z, z, zp 1143798, zn 1, zn 213, zp 48565, z, zp 7626, z, z, z, zp 1128406, z, zp 12847, zn 1064742, zp 8435, zn 118092, z, zp 61935, z, zp 203027, z, z, z, zn 1483582, z, zn 266054, z, zp 337225, zp 2577324, zn 23546, zp 779544, z, zn 150257, z, zn 490356, z, zp 19651, z, z, z, zp 3856606, z, zp 252369, z, zn 301978, z, zp 15661, zp 471384, zp 7328, zn 1622856, z, zn 29481, z, zn 93663, z, zn 298, z, zp 17227],
      z2 := compactPDWitness 3 (zp 1) [zp 82944000, zp 96768000, z, zp 2423808000, z, zp 35260416000] [zp 7437, zp 13011, zp 47190, z, z, zp 187704],
      z3 := compactPDWitness 2 (zp 1) [zp 78336000, z, zp 78336000] [zp 7136, z, zp 7136],
      mu := [z, z, zn 82943999],
      nu := [zp 835439616000, zp 409941504000, zp 3459566592000, zp 2465280000, z, z, z, z, z] },
    hi := {
      certScale := zp 5153960755200,
      z1 := compactPDWitness 11 (zp 1) [zp 52931788800, zn 53852560959, zn 3532799, z, zp 393600, z, zn 65013657599, z, zp 156353126400, z, zp 28148428800, zp 54799257600, zp 7987200, z, z, z, zp 66149990400, z, zn 159083519999, z, zn 28649535839, zp 42497269248, z, zp 2577896928, z, zn 6140927999, z, zp 40845312000, z, zn 86486339471, zp 86607240192, z, zp 85431892992, z, zn 113634508799, z, zp 293097984000, z, zp 161556808, z, zn 373247999, z, zp 2479411200, z, zn 5246775704, zp 84286574592, z, zn 112322457599, z, zp 289341849600, z, zp 80754585600, z, zn 197968204799, z, zn 22068940799, zp 161509171200, z, zn 395933798399, z, zp 501177907200, z, z, zp 1002355814400, z, zp 190997299200] [zp 230065, zn 234074, zp 2544, zn 14, zp 1727, zp 206137, z, z, z, zp 294288, zp 2, zp 157, zp 12504, z, zp 1867, z, z, z, zp 290300, z, zp 3279, zn 282587, zp 1290, zn 29821, z, zn 30, z, zp 2462, z, z, z, zn 386132, z, zn 69511, z, zp 87043, zp 679603, zn 2157, zp 198215, z, zp 16, z, zn 2757, z, zp 3845, z, z, z, zp 995956, z, zp 65842, z, zn 77952, z, zp 3852, zp 122350, zn 4142, zn 419512, z, zn 305, z, zp 20, z, zn 1133, z, zp 4050],
      z2 := compactPDWitness 3 (zp 1) [zp 5529600, zn 8601599, z, zp 156364800, z, zp 2350694400] [zp 1940, zn 4432, zp 11617, z, z, zp 48466],
      z3 := compactPDWitness 2 (zp 1) [zp 5222400, z, zp 5222400] [zp 1842, z, zp 1842],
      mu := [z, z, zp 7065600],
      nu := [zp 55695974400, zp 27329433600, zp 230637772800, zp 2681856000, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 37) 16), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 8, cHi := qmk (zp 1) 4 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 25769803776000,
      z1 := compactPDWitness 11 (zp 1) [zp 915666432000, zn 941603354367, zn 55295999, z, zp 4224000, z, zn 400790015999, z, zp 1295436288000, z, zp 357886464000, zp 968326656000, zp 124416000, z, z, z, zp 412150272000, z, zn 1332100607999, z, zn 368171407295, zp 259220155392, z, zp 15773483712, z, zn 13771775999, z, zp 250387968000, z, zn 524000641967, zp 483047608320, z, zp 476534200320, z, zn 382238207999, z, zp 1408452096000, z, zp 985636982, z, zn 841727999, z, zp 15247872000, z, zn 31884914522, zp 470195128320, z, zn 378433535999, z, zp 1390763520000, z, zp 176191488000, z, zn 580363391999, z, zn 128762879999, zp 352382976000, z, zn 1160713727999, z, zp 2074820352000, z, z, zp 4149640704000, z, zp 1199169024000] [zp 956900, zn 984013, zp 5827, zn 57, zp 11594, zp 508996, z, z, z, zp 695010, zp 4, zp 745, zp 30972, z, zp 4143, z, z, z, zp 685651, z, zp 8336, zn 418841, zp 635, zn 27118, z, zn 100, z, zp 4283, z, z, z, zn 549974, z, zn 161071, z, zp 154782, zp 1353784, zp 7279, zp 491913, z, zp 178, z, zn 1432, z, zp 6820, z, z, z, zp 2026520, z, zp 153331, z, zn 138778, z, zp 8759, zp 374006, zn 24727, zn 1028872, z, zn 350, z, zp 122, z, zn 4025, z, zp 8528],
      z2 := compactPDWitness 3 (zp 1) [zp 46080000, zn 132095999, z, zp 855552000, z, zp 13026816000] [zp 6108, zn 21626, zp 19469, z, z, zp 114097],
      z3 := compactPDWitness 2 (zp 1) [zp 26112000, z, zp 26112000] [zp 4120, z, zp 4120],
      mu := [z, z, zp 110592000],
      nu := [zp 308459520000, zp 165530112000, zp 1453427712000, z, z, z, z, z, z] },
    hi := {
      certScale := zp 15461882265600,
      z1 := compactPDWitness 11 (zp 1) [zp 574247116800, zn 587633965183, zn 59903999, z, zp 4550400, z, zn 236900966399, z, zp 782103859200, z, zp 211562496000, zp 601364275200, zp 134553600, z, z, z, zp 242430566400, z, zn 800299007999, z, zn 216651568319, zp 154439594496, z, zp 9381985056, z, zn 4946227199, z, zp 142280294400, z, zn 312739012079, zp 287792732160, z, zp 283889295360, z, zn 218771251199, z, zp 825783091200, z, zp 587114616, z, zn 314265599, z, zp 8690688000, z, zn 18990898334, zp 280081244160, z, zn 216416563199, z, zp 815178240000, z, zp 97983129600, z, zn 327484339199, z, zn 77257727999, zp 195966259200, z, zn 654960844799, z, zp 1197284198400, z, z, zp 2394568396800, z, zp 711254016000] [zp 757788, zn 775459, zp 4571, zn 78, zp 16026, zp 392655, z, z, z, zp 536458, zp 6, zp 1019, zp 23852, z, zp 3468, z, z, z, zp 529192, z, zp 5686, zn 312621, zp 1050, zn 12702, z, zn 3019, z, zp 8602, z, z, z, zn 407806, z, zn 107063, z, zp 134879, zp 1032089, zp 9713, zp 362166, z, zp 10425, z, zn 24311, z, zp 10672, z, z, z, zp 1539324, z, zp 102191, z, zn 120653, z, zp 6759, zp 279184, zn 33951, zn 795031, z, zp 1509, z, zn 4346, z, zn 104, z, zp 7463],
      z2 := compactPDWitness 3 (zp 1) [zp 54374400, zn 142847999, z, zp 540979200, z, zp 7806873600] [zp 6995, zn 20419, zp 10888, z, z, zp 88326],
      z3 := compactPDWitness 2 (zp 1) [zp 15667200, z, zp 15667200] [zp 3191, z, zp 3191],
      mu := [z, z, zp 119808000],
      nu := [zp 185075712000, zp 99318067200, zp 872056627200, zp 7299993600, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 37) 16), mLo := qmk (zp 1) 2, mHi := qmk (zp 3) 4, cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 39168000, zn 1334079, zp 4608000, z, zp 288000, z, zp 4608000, z, zp 4608000, z, z, zp 39168000, zn 13823999, z, z, z, zn 11519999, z, zn 11519999, z, zn 1189727, zp 10239685632, z, zp 10988352, z, zp 7822080000, z, zp 8073216000, z, zn 178749647, zp 7165615104, z, zp 7030831104, z, zp 9243648000, z, zp 9577728000, z, zp 38934522, z, zp 9216000, z, zp 4608000, z, zn 10026332, zp 6974959104, z, zp 9110016000, z, zp 9455616000, z, zp 6037632000, z, zp 6176448000, z, zn 170495999, zp 12075264000, z, zp 12372480000, z, zp 6483456000, z, z, zp 12966912000, z, zp 405504000] [zp 5122, zn 259, zp 5116, zp 900, zn 2655, zp 101089, z, z, z, zp 84574, zp 56, zp 3, zp 108, z, zp 5098, z, z, z, zp 83133, z, zp 7140, zp 900, zn 2205, zp 77313, z, zp 157, z, zp 6463, z, z, z, zp 109297, z, zp 3340, z, zp 10262, zp 900, zn 2205, zp 79797, z, zn 799, z, zp 248, z, zp 9829, z, z, z, zp 113247, z, zp 5750, z, zn 2370, z, zp 9505, z, zn 232, zn 1773, z, zn 1928, z, zn 5186, z, zp 14326, z, zp 12390],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 13824000, z, zp 1257984000, z, zp 269568000] [zp 5051, zp 2737, zp 35169, z, z, zp 15997],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zn 9215999],
      nu := [zp 4575744000, zp 6538752000, zp 4865879808000, z, zp 39983616000, z, zp 9518531328000, z, zp 4930350336000] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 4352256000, zn 5431461279, zp 921600, z, zn 403199, z, zn 42393599, z, zp 4608000, z, zp 3258777600, zp 6796800000, zn 2303999, z, z, z, zp 52070400, z, zn 6451199, z, zn 4073577119, zp 2033551872, z, zp 1298592, z, zp 1031270400, z, zp 1451980800, z, zn 3367727, zp 1423056384, z, zp 1396099584, z, zp 1222502400, z, zp 1718323200, z, zp 7730712, z, zp 460800, z, zp 921600, z, zp 34605, zp 1384925184, z, zp 1205913600, z, zp 1695283200, z, zp 533145600, z, zp 739008000, z, zn 34099199, zp 1066291200, z, zp 1481932800, z, zp 1048320000, z, z, zp 2096640000, z, zp 2451916800] [zp 65953, zn 82352, zp 3503, zp 14, zn 328, zp 45067, z, z, z, zp 37691, zn 5, zn 143, zp 28, z, zp 2294, z, z, z, zp 37041, z, zp 3236, zn 642, zn 246, zp 22882, z, zn 92, z, zp 2578, z, z, z, zp 32435, z, zp 1392, z, zp 3144, zp 70, zn 198, zp 32217, z, zn 0, z, zp 707, z, zp 2718, z, z, z, zp 45590, z, zp 2042, z, zp 125, z, zp 3403, zp 49411, zn 1270, zn 98, z, zp 68, z, zn 144, z, zn 147, z, zp 2530],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, zp 2764800, z, zp 251596800, z, zp 53913600] [zp 2259, zp 1224, zp 15728, z, z, zp 7154],
      z3 := compactPDWitness 2 (zp 1) [zp 7833600, z, zp 7833600] [zp 2257, z, zp 2257],
      mu := [z, z, zn 1843199],
      nu := [zp 915148800, zp 1307750400, zp 973175961600, z, zp 7906867200, z, zp 1879418880000, z, zp 958946457600] } }
]
private theorem onsetA3D_batch11_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch11 = true := rfl

private def onsetA3D_batch12 : List CellPairCert := [
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 37) 16), mLo := qmk (zp 3) 4, mHi := qint (zp 1), cLo := qmk (zp 1) 4, cHi := qmk (zp 1) 2 },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 77309411328000,
      z1 := compactPDWitness 11 (zp 1) [zp 5211025920000, zn 5549368173823, zn 564479999, z, zp 38448000, z, zn 16897535999, z, zp 3886631424000, z, zp 2372410368000, zp 5909842944000, zp 1253376000, z, z, z, zp 18118656000, z, zn 4138624511999, z, zn 2527831587455, zp 1342235888640, z, zp 82134095040, z, zp 259176960000, z, zp 859447296000, z, zn 2762221800239, zp 1527358436352, z, zp 1506709988352, z, zp 180836352000, z, zp 3229152768000, z, zp 5103605190, z, zp 15860736000, z, zp 52646400000, z, zn 169003756034, zp 1486719908352, z, zp 174191616000, z, zp 3189689856000, z, zp 50178816000, z, zp 153440640000, z, zn 541039103999, zp 100357632000, z, zp 306920448000, z, zp 3449836800000, z, z, zp 6899673600000, z, zp 6763894272000] [zp 2282762, zn 2430988, zp 10467, zn 246, zp 62313, zp 1156861, z, z, z, zp 1235853, zp 17, zp 3912, zp 70787, z, zp 7195, z, z, z, zp 1219166, z, zp 18120, zn 7401, zp 11837, zp 223395, z, zp 157, z, zp 7249, z, z, z, zp 146325, z, zn 231948, z, zp 158495, zp 1702601, zp 36224, zp 741326, z, zp 2, z, zp 828, z, zp 9200, z, z, z, zp 2612894, z, zp 228384, z, zn 141569, z, zp 15226, zp 1039272, zn 131124, zn 2380401, z, zn 1051, z, zn 3137, z, zn 6414, z, zp 14911],
      z2 := compactPDWitness 3 (zp 1) [zp 589824000, zn 1327103999, z, zp 3511296000, z, zp 41296896000] [zp 23725, zn 55936, zp 18852, z, z, zp 203150],
      z3 := compactPDWitness 2 (zp 1) [zp 78336000, z, zp 78336000] [zp 7136, z, zp 7136],
      mu := [z, z, zp 1128960000],
      nu := [zp 975324672000, zp 857111040000, zp 4989551616000, zp 124941312000, z, z, z, z, z] },
    hi := {
      certScale := zp 5153960755200,
      z1 := compactPDWitness 11 (zp 1) [zp 375089664000, zn 395187472767, zn 51455999, z, zp 2928000, z, zp 23140147200, z, zp 235079270400, z, zp 156746342400, zp 416373350400, zp 119808000, z, z, z, zn 24363724799, z, zn 247646207999, z, zn 165278897279, zp 88853844480, z, zp 5425570080, z, zp 22902681600, z, zp 49168588800, z, zn 177442919663, zp 101108657664, z, zp 99737931264, z, zp 31774003200, z, zp 186827673600, z, zp 337785080, z, zp 1399603200, z, zp 3013632000, z, zn 10830934574, zp 98399422464, z, zp 31217356800, z, zp 184421990400, z, zp 7338393600, z, zp 27190656000, z, zn 36069273599, zp 14676787200, z, zp 54383923200, z, zp 174622003200, z, z, zp 349244006400, z, zp 419803238400] [zp 612444, zn 645262, zp 2753, zn 83, zp 23830, zp 297127, z, z, z, zp 317973, zp 5, zp 1121, zp 18170, z, zp 2157, z, z, z, zp 313668, z, zp 3201, zp 37783, zp 5963, zp 76613, z, zp 307, z, zp 1975, z, z, z, zp 99927, z, zn 39495, z, zp 55945, zp 383838, zp 10921, zp 164713, z, zp 3098, z, zp 1412, z, zp 5254, z, z, z, zp 587558, z, zp 38740, z, zn 50026, z, zp 3803, zp 255936, zn 48360, zn 593244, z, zp 673, z, zn 459, z, zp 771, z, zp 4300],
      z2 := compactPDWitness 3 (zp 1) [zp 68505600, zn 125951999, z, zp 255590400, z, zp 2741452800] [zp 8167, zn 15421, zp 3993, z, z, zp 52342],
      z3 := compactPDWitness 2 (zp 1) [zp 5222400, z, zp 5222400] [zp 1842, z, zp 1842],
      mu := [z, z, zp 102912000],
      nu := [zp 65021644800, zp 57140736000, zp 332636774400, zp 1156300800, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 9) 4, pHi := some (qmk (zp 37) 16), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qmk (zp 1) 2, cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 77309411328000,
      z1 := compactPDWitness 11 (zp 1) [zp 2827883520000, zn 3670487516415, zn 1725695999, z, zp 113328000, z, zp 1272913920000, z, zp 1861917696000, z, zp 2634227712000, zp 4764367872000, zp 4704768000, z, z, z, zn 1651226111999, z, zn 2415896063999, z, zn 3424383720575, zp 2344512771072, z, zp 143937744192, z, zp 965666304000, z, zp 827274240000, z, zn 4910205922127, zp 1768990482432, z, zp 1744402194432, z, zp 1839453696000, z, zp 2302405632000, z, zp 8914578762, z, zp 59387904000, z, zp 50936832000, z, zn 301259682692, zp 1721922834432, z, zp 1806999552000, z, zp 2278600704000, z, zp 971465472000, z, zp 1179621504000, z, zn 837683711999, zp 1942930944000, z, zp 2359282176000, z, zp 1518743808000, z, z, zp 3037487616000, z, zp 12731222016000] [zp 1681623, zn 2182704, zp 11888, zn 1025, zp 207343, zp 1517068, z, z, z, zp 1330024, zp 67, zp 12374, zp 93188, z, zp 7160, z, z, z, zp 1311557, z, zp 41418, zp 756955, zp 82781, zp 625733, z, zp 267, z, zp 7965, z, z, z, zp 1383023, z, zn 166917, z, zp 47867, zp 1107214, zp 69499, zp 536562, z, zp 175, z, zp 1518, z, zp 7934, z, z, z, zp 1731101, z, zp 197113, z, zn 41108, z, zp 14441, zp 1566479, zn 439315, zn 3175539, z, zn 1069, z, zn 3950, z, zn 2125, z, zp 16266],
      z2 := compactPDWitness 3 (zp 1) [zp 4829184000, zn 4925951999, z, zp 5188608000, z, zp 49176576000] [zp 69291, zn 71089, zp 10339, z, z, zp 221695],
      z3 := compactPDWitness 2 (zp 1) [zp 78336000, z, zp 78336000] [zp 7136, z, zp 7136],
      mu := [z, z, zp 3451392000],
      nu := [zp 1129623552000, zp 1497134592000, zp 3379603968000, zp 412065792000, z, z, z, z, z] },
    hi := {
      certScale := zp 5153960755200,
      z1 := compactPDWitness 11 (zp 1) [zp 188547686400, zn 244015715711, zn 155596799, z, zp 9936000, z, zp 73916006400, z, zp 112354406400, z, zp 172586803200, zp 315820339200, zp 468787200, z, z, z, zn 95560703999, z, zn 145329561599, z, zn 223898762879, zp 155202952704, z, zp 9507723744, z, zp 62180044800, z, zp 51737702400, z, zn 308110610831, zp 117104308224, z, zp 115486746624, z, zp 111141273600, z, zp 139341926400, z, zp 590016584, z, zp 3820032000, z, zp 3186585600, z, zn 18855523064, zp 113966465024, z, zp 109216358400, z, zp 137844940800, z, zp 53948313600, z, zp 64840320000, z, zn 55845580799, zp 107896627200, z, zp 129683251200, z, zp 84279552000, z, z, zp 168559104000, z, zp 769107456000] [zp 434219, zn 561964, zp 3752, zn 357, zp 71274, zp 387455, z, z, z, zp 342203, zp 23, zp 3427, zp 23908, z, zp 2220, z, z, z, zp 337481, z, zp 8458, zp 170228, zp 26975, zp 155679, z, zp 741, z, zp 2262, z, z, z, zp 324782, z, zn 46269, z, zp 16448, zp 258751, zp 21118, zp 129887, z, zp 1302, z, zp 1146, z, zp 2519, z, z, z, zp 407191, z, zp 50335, z, zn 14360, z, zp 3560, zp 397465, zn 143218, zn 768503, z, z, z, zn 928, z, zn 105, z, zp 4068],
      z2 := compactPDWitness 3 (zp 1) [zp 633446400, zn 488447999, z, zp 384921600, z, zp 3235123200] [zp 25132, zn 19434, zp 2321, z, z, zp 56862],
      z3 := compactPDWitness 2 (zp 1) [zp 5222400, z, zp 5222400] [zp 1842, z, zp 1842],
      mu := [z, z, zp 311193600],
      nu := [zp 75308236800, zp 99808972800, zp 225306931200, zp 307200, z, z, z, z, z] } },
  { cell := { pLo := qmk (zp 37) 16, pHi := some (qmk (zp 19) 8), mLo := qmk (zp 1) 2, mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 39168000, zn 63999, z, z, z, z, zn 20735999, z, zp 46080000, z, zp 6912000, zp 39168000, zn 2303999, z, z, z, zp 20736000, z, zn 48383999, z, zn 2303999, zp 2812579697664, z, zp 173108983104, z, zp 389756160000, z, zp 10054656000, z, zn 6398131250159, zp 40287642624, z, zp 39687450624, z, zp 12920832000, z, zp 77200128000, z, zp 10694317194, z, zp 24150528000, z, zp 244224000, z, zn 393859439774, zp 39215706624, z, zp 10162944000, z, zp 78478848000, z, zp 80232192000, z, zn 58961087999, z, zn 896560127999, zp 160464384000, z, zn 117902591999, z, zp 139197312000, z, z, zp 278394624000, z, zp 14558630400000] [zp 5134, zn 11, zp 5134, z, zn 448, zp 1677071, z, z, z, zp 200686, z, z, zp 103221, z, zp 5189, z, z, z, zp 197759, z, zp 9709, zn 4038, zp 4029, zp 232404, z, zp 31131, z, zp 158764, z, z, z, zp 64383, z, zn 264642, z, zp 293718, zp 8975, zn 9401, zp 5993, z, zn 72141, z, zn 365534, z, zp 12626, z, z, z, zp 384681, z, zp 247669, z, zn 262583, z, zp 10567, zp 1346, zn 444, zn 3815062, z, zn 12463, z, zn 60018, z, zp 671, z, zp 12237],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, zp 2304000, z, zp 5354496000, z, zp 1200384000] [zp 5046, zp 457, zp 73079, z, z, zp 34448],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, z],
      nu := [zp 25726464000, zp 1796027904000, z, zp 1229594112000, z, z, z, zp 4608000, z] },
    hi := {
      certScale := zp 7730941132800,
      z1 := compactPDWitness 11 (zp 1) [zp 7446528000, zn 7437478399, zp 16358400, z, zp 1022400, z, zp 3225600, z, zn 2764799, z, zn 33638399, zp 7443763200, z, z, z, z, zn 921599, z, zp 2764800, z, zn 230399, zp 558564678144, z, zp 34313325984, z, zp 86183424000, z, zp 477849600, z, zn 1162772956943, zp 8000930304, z, zp 7878818304, z, zp 12660480000, z, zp 4089600000, z, zp 2123428824, z, zp 5310720000, z, zp 192614400, z, zn 71384504624, zp 7786543104, z, zp 12766464000, z, zp 3786854400, z, zp 13340390400, z, zp 419673600, z, zn 179312025599, zp 26680780800, z, zp 843724800, z, zp 3447705600, z, z, zp 6895411200, z, zp 2420890214400] [zp 86278, zn 86202, zp 3191, zp 190, zp 5123, zp 747353, z, z, z, zp 89434, zp 12, zp 320, zp 45911, z, zp 3596, z, z, z, zp 88097, z, zp 4786, zp 37, zp 721, zp 115313, z, zp 4544, z, zp 4414, z, z, z, zp 141563, z, zp 61685, z, zp 53227, zn 31, zp 1, zp 639, z, zp 45395, z, zp 31647, z, zp 19557, z, z, z, zp 45728, z, zn 50489, z, zn 47252, z, zp 4431, zn 389, zn 10605, zn 1555782, z, zp 12907, z, zp 8963, z, zp 6401, z, zp 5066],
      z2 := compactPDWitness 3 (zp 1) [zp 7833600, z, z, zp 1193932800, z, zp 244224000] [zp 2257, z, zp 34514, z, z, zp 15540],
      z3 := compactPDWitness 2 (zp 1) [zp 8294400, z, zp 7833600] [zp 2356, z, zp 2257],
      mu := [z, z, zn 32716799],
      nu := [zp 5145292800, zp 359205580800, z, zp 53301196800, zp 460800, z, zp 13895884800, zp 460800, z] } },
  { cell := { pLo := qmk (zp 19) 8, pHi := some (qmk (zp 5) 2), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 38654705664000,
      z1 := compactPDWitness 11 (zp 1) [zp 39168000, zn 319999, zn 2303999, z, zn 143999, z, zn 2303999, z, zp 6912000, z, zp 4608000, zp 39168000, z, z, z, z, zp 2304000, z, zn 6911999, z, z, zp 2740703454720, z, zp 168674317920, z, zp 381097728000, z, zp 8891136000, z, zn 6380656249679, zp 34983788544, z, zp 34471148544, z, zp 12948480000, z, zp 66272256000, z, zp 10421020995, z, zp 23645952000, z, zp 145152000, z, zn 392763490604, zp 34052972544, z, zp 11473920000, z, zp 66546432000, z, zp 82123776000, z, zn 59759423999, z, zn 897119999999, zp 164247552000, z, zn 119499263999, z, zp 127949184000, z, z, zp 255898368000, z, zp 14858456832000] [zp 5141, zn 61, zp 5141, zn 447, zn 4, zp 1655503, z, z, z, zp 187005, zn 27, z, zp 101887, z, zp 5226, z, z, z, zp 184332, z, zp 7864, zn 447, zp 443, zp 230200, z, zp 36640, z, zp 166661, z, z, z, zp 69241, z, zn 163965, z, zp 364082, zp 1344, zn 1327, zp 5371, z, zn 76924, z, zn 349067, z, zp 11741, z, z, z, zp 354387, z, zp 155327, z, zn 325665, z, zp 10532, zp 896, zp 11, zn 3854209, z, zn 13292, z, zn 56352, z, zp 530, z, zp 12628],
      z2 := compactPDWitness 3 (zp 1) [zp 39168000, z, z, zp 5239296000, z, zp 1025280000] [zp 5046, z, zp 72288, z, z, zp 31805],
      z3 := compactPDWitness 2 (zp 1) [zp 39168000, z, zp 39168000] [zp 5046, z, zp 5046],
      mu := [z, z, zp 4608000],
      nu := [zp 22339584000, zp 1750129920000, z, zp 1041857280000, z, z, z, z, z] },
    hi := {
      certScale := zp 2576980377600,
      z1 := compactPDWitness 11 (zp 4) [zp 2472038400, zn 2469542399, z, z, z, z, z, z, zn 153599, z, z, zp 2472038400, z, z, z, z, z, z, z, z, z, zp 181430135040, z, zp 11143850640, z, zp 27976089600, z, zp 90931200, z, zn 387999651599, zp 2315870208, z, zp 2280619008, z, zp 4067020800, z, zp 827136000, z, zp 689721340, z, zp 1723084800, z, zp 48230400, z, zn 23820108224, zp 2253815808, z, zp 4075008000, z, zp 759705600, z, zp 4324838400, z, zp 89894400, z, zn 59807999999, zp 8649676800, z, zp 181094400, z, zp 690585600, z, z, zp 1381171200, z, zp 829830604800] [zp 198843, zn 198712, zp 7209, z, z, zp 1703781, z, z, z, zp 192458, z, z, zp 104651, z, zp 8358, z, z, z, zp 189600, z, zp 9955, z, z, zp 262720, z, zp 9039, z, zp 8939, z, z, z, zp 338112, z, zp 109908, z, zp 109458, zn 11, zn 340, zp 854, z, zp 81638, z, zp 53255, z, zp 39162, z, z, z, zp 68764, z, zn 88630, z, zn 96942, z, zp 10145, z, z, zn 3643657, z, zp 22638, z, zp 14516, z, zp 12518, z, zp 12209],
      z2 := compactPDWitness 3 (zp 1) [zp 2611200, z, z, zp 391065600, z, zp 70502400] [zp 1303, z, zp 19752, z, z, zp 8342],
      z3 := compactPDWitness 2 (zp 1) [zp 2611200, z, zp 2611200] [zp 1303, z, zp 1303],
      mu := [z, z, z],
      nu := [zp 1489305600, zp 116675328000, z, zp 8593766400, z, z, zp 4683571200, z, z] } }
]
private theorem onsetA3D_batch12_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch12 = true := rfl

private def onsetA3D_batch13 : List CellPairCert := [
  { cell := { pLo := qmk (zp 5) 2, pHi := some (qint (zp 3)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 19327352832000,
      z1 := compactPDWitness 11 (zp 1) [zp 21722112000, zn 21702559999, zn 575999, z, zn 35999, z, zn 1151999, z, zp 1152000, z, zp 1152000, zp 21722112000, z, z, z, z, zp 1152000, z, zn 1151999, z, z, zp 1280498305536, z, zp 78801960096, z, zp 182792448000, z, z, z, zn 3119643249983, zp 8406789120, z, zp 8274885120, z, zp 20921472000, z, zp 12672000, z, zp 4868859381, z, zp 11249280000, z, z, z, zn 191985589403, zp 8183109120, z, zp 20641536000, z, zp 12672000, z, zp 26113536000, z, zn 287999, z, zn 445337855999, zp 52227072000, z, zp 9216000, z, zp 19584000, z, z, zp 39168000, z, zp 7600437504000] [zp 147363, zn 147272, zp 5143, zn 3, zn 111, zp 1131588, z, z, z, zp 91654, z, zn 6, zp 69638, z, zp 3610, z, z, z, zp 90284, z, zp 5060, zn 7, z, zp 161536, z, zp 45, z, zp 3643, z, z, z, zp 228266, z, zp 6487, z, zp 8571, zp 8, z, z, z, z, z, zn 78, z, zp 3640, z, z, z, zp 138, z, zp 37, z, zn 2634, z, zp 5087, zp 8, zp 224, zn 2756870, z, zn 433, z, zn 921, z, zn 19, z, zp 9511],
      z2 := compactPDWitness 3 (zp 1) [zp 19584000, z, z, zp 2458368000, z, zp 263808000] [zp 3568, z, zp 49513, z, z, zp 16030],
      z3 := compactPDWitness 2 (zp 1) [zp 19584000, z, zp 19584000] [zp 3568, z, zp 3568],
      mu := [z, z, zp 1152000],
      nu := [zp 5368320000, zp 817687296000, z, zp 67713408000, z, z, zp 28669824000, z, z] },
    hi := {
      certScale := zp 966367641600,
      z1 := compactPDWitness 11 (zp 4) [zp 885024000, zn 884014399, zn 28799, z, zn 1799, z, z, z, zn 57599, z, zp 57600, zp 885024000, z, z, z, z, z, z, zp 57600, z, z, zp 63575187264, z, zp 3905366004, z, zp 9475891200, z, zp 57600, z, zn 149390146511, zp 417386880, z, zp 410762880, z, zp 1084435200, z, zp 921600, z, zp 241686219, z, zp 582393600, z, zp 288000, z, zn 9176840864, zp 406202880, z, zp 1069977600, z, zp 691200, z, zp 1413475200, z, zp 100800, z, zn 22266892799, zp 2826950400, z, zp 691200, z, zp 1065600, z, z, zp 2131200, z, zp 351046137600] [zp 118977, zn 118882, zp 4730, zn 3, zn 96, zp 1008562, z, z, z, zp 81690, z, zn 5, zp 61955, z, zp 4853, z, z, z, zp 80453, z, zp 4644, z, z, zp 150327, z, zp 974, z, zp 3384, z, z, z, zp 212401, z, zp 6748, z, zp 8167, zn 7, z, zp 1, z, zp 938, z, zp 166, z, zp 3343, z, z, z, zp 181, z, zn 745, z, zn 2723, z, zp 4596, zp 8, zp 195, zn 2369949, z, zp 346, z, zn 857, z, zp 593, z, zp 8314],
      z2 := compactPDWitness 3 (zp 1) [zp 979200, z, z, zp 136166400, z, zp 13248000] [zp 798, z, zp 11654, z, z, zp 3592],
      z3 := compactPDWitness 2 (zp 1) [zp 979200, z, zp 979200] [zp 798, z, zp 798],
      mu := [z, z, zp 57600],
      nu := [zp 268416000, zp 40884364800, z, z, zp 4285900800, z, zp 1784160000, z, z] } },
  { cell := { pLo := qint (zp 3), pHi := some (qint (zp 4)), mLo := qint (z), mHi := qint (zp 1), cLo := qint (z), cHi := qint (zp 1) },
    sysScale := zp 2304000,
    lo := {
      certScale := zp 12884901888000,
      z1 := compactPDWitness 11 (zp 1) [zp 8078592000, zn 8065343999, z, z, z, z, z, z, z, z, z, zp 8078592000, z, z, z, z, z, z, z, z, z, zp 585820905984, z, zp 36018222624, z, zp 88498176000, z, z, z, zn 1798073195903, zp 4104774144, z, zp 4036806144, z, zp 10460160000, z, zp 8448000, z, zp 2227476289, z, zp 5441280000, z, z, z, zn 110554524023, zp 3995558144, z, zp 10319616000, z, zp 7680000, z, zp 13382400000, z, zn 191999, z, zn 271635455999, zp 26764800000, z, zp 6144000, z, zp 13056000, z, z, zp 26112000, z, zp 5519000064000] [zp 89857, zn 89756, zp 4245, z, z, zp 765387, z, z, z, zp 64035, z, z, zp 47059, z, zp 2951, z, z, z, zp 63040, z, zp 4155, z, z, zp 115625, z, zp 26, z, zp 2987, z, z, z, zp 163349, z, zp 5304, z, zp 7027, z, z, z, z, z, z, zn 63, z, zp 2970, z, z, z, zp 132, z, zn 152, z, zn 2076, z, zp 4186, z, z, zn 2349234, z, zn 741, z, zn 1353, z, zn 28, z, zp 9345],
      z2 := compactPDWitness 3 (zp 1) [zp 13056000, z, z, zp 1191168000, z, zp 135936000] [zp 2913, z, zp 34447, z, z, zp 11462],
      z3 := compactPDWitness 2 (zp 1) [zp 13056000, z, zp 13056000] [zp 2913, z, zp 2913],
      mu := [z, z, z],
      nu := [zp 2621184000, zp 374087424000, z, z, z, z, zp 16101120000, z, z] },
    hi := {
      certScale := zp 1932735283200,
      z1 := compactPDWitness 11 (zp 1) [zp 1463155200, zn 1461212799, zn 115199, z, zn 7199, z, zn 115199, z, zp 230400, z, zp 230400, zp 1463155200, z, z, z, z, zp 115200, z, zn 230399, z, z, zp 87255891648, z, zp 5355803628, z, zp 13585766400, z, z, z, zn 261684848735, zp 611391168, z, zp 601138368, z, zp 1605312000, z, zp 1728000, z, zp 331710333, z, zp 834163200, z, zp 460800, z, zn 16062446069, zp 595008768, z, zp 1584115200, z, zp 1267200, z, zp 2117376000, z, zp 86400, z, zn 40745318399, zp 4234752000, z, zp 1152000, z, zp 2131200, z, z, zp 4262400, z, zp 784825344000] [zp 38243, zn 38208, zp 1614, zn 2, zn 70, zp 295390, z, z, z, zp 24713, z, zn 3, zp 18131, z, zp 1526, z, z, z, zp 24324, z, zp 1642, zn 2, z, zp 45993, z, zp 168, z, zp 1177, z, z, z, zp 64957, z, zp 2481, z, zp 2920, zp 6, z, z, z, zp 302, z, zp 30, z, zp 1183, z, z, z, zp 70, z, zn 263, z, zn 935, z, zp 1635, zp 6, zp 143, zn 885895, z, zn 0, z, zn 522, z, zp 14, z, zp 3541],
      z2 := compactPDWitness 3 (zp 1) [zp 1958400, z, z, zp 195379200, z, zp 20505600] [zp 1128, z, zp 13953, z, z, zp 4452],
      z3 := compactPDWitness 2 (zp 1) [zp 1958400, z, zp 1958400] [zp 1128, z, zp 1128],
      mu := [z, z, zp 230400],
      nu := [zp 393177600, zp 56113113600, z, z, zp 6450854400, z, zp 1863936000, z, z] } }
]
private theorem onsetA3D_batch13_valid : checkTransverseCellBatch onsetA3DSpec onsetA3D_batch13 = true := rfl

def onsetA3DCerts : List CellPairCert := onsetA3D_batch0 ++ onsetA3D_batch1 ++ onsetA3D_batch2 ++ onsetA3D_batch3 ++ onsetA3D_batch4 ++ onsetA3D_batch5 ++ onsetA3D_batch6 ++ onsetA3D_batch7 ++ onsetA3D_batch8 ++ onsetA3D_batch9 ++ onsetA3D_batch10 ++ onsetA3D_batch11 ++ onsetA3D_batch12 ++ onsetA3D_batch13

theorem onsetA3DCerts_valid : checkTransverseCellBatch onsetA3DSpec onsetA3DCerts = true :=
  (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append (checkTransverseCellBatch_append onsetA3D_batch0_valid onsetA3D_batch1_valid) onsetA3D_batch2_valid) onsetA3D_batch3_valid) onsetA3D_batch4_valid) onsetA3D_batch5_valid) onsetA3D_batch6_valid) onsetA3D_batch7_valid) onsetA3D_batch8_valid) onsetA3D_batch9_valid) onsetA3D_batch10_valid) onsetA3D_batch11_valid) onsetA3D_batch12_valid) onsetA3D_batch13_valid)

def onsetA3DTree : CoverTree :=
  (.splitP (qint (zp 4)) (.splitP (qint (zp 2)) (.splitM (qmk (zp 1) 2) (.splitC (qmk (zp 1) 2) (.leaf 1) (.leaf 2)) (.splitC (qmk (zp 1) 2) (.splitM (qmk (zp 3) 4) (.leaf 3) (.splitC (qmk (zp 1) 4) (.splitP (qint (zp 1)) (.leaf 4) (.splitM (qmk (zp 7) 8) (.leaf 5) (.splitC (qmk (zp 1) 8) (.leaf 6) (.leaf 7)))) (.splitP (qint (zp 1)) (.leaf 8) (.leaf 9)))) (.splitP (qint (zp 1)) (.leaf 10) (.splitM (qmk (zp 3) 4) (.leaf 11) (.leaf 12))))) (.splitP (qint (zp 3)) (.splitP (qmk (zp 5) 2) (.splitP (qmk (zp 9) 4) (.splitP (qmk (zp 17) 8) (.splitM (qmk (zp 1) 2) (.leaf 13) (.splitC (qmk (zp 1) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 14) (.splitM (qmk (zp 7) 8) (.leaf 15) (.splitC (qmk (zp 1) 8) (.splitC (qmk (zp 1) 16) (.leaf 16) (.leaf 17)) (.leaf 18)))) (.splitM (qmk (zp 3) 4) (.leaf 19) (.leaf 20))) (.leaf 21))) (.splitP (qmk (zp 35) 16) (.splitM (qmk (zp 1) 2) (.leaf 22) (.splitC (qmk (zp 1) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 23) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 24) (.splitC (qmk (zp 1) 16) (.leaf 25) (.leaf 26))) (.leaf 27))) (.splitM (qmk (zp 3) 4) (.leaf 28) (.leaf 29))) (.leaf 30))) (.splitM (qmk (zp 1) 2) (.leaf 31) (.splitC (qmk (zp 1) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 32) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 33) (.splitC (qmk (zp 1) 16) (.splitC (qmk (zp 1) 32) (.leaf 34) (.leaf 35)) (.leaf 36))) (.leaf 37))) (.splitM (qmk (zp 3) 4) (.leaf 38) (.leaf 39))) (.leaf 40))))) (.splitP (qmk (zp 19) 8) (.splitM (qmk (zp 1) 2) (.leaf 41) (.splitP (qmk (zp 37) 16) (.splitC (qmk (zp 1) 2) (.splitC (qmk (zp 1) 4) (.splitM (qmk (zp 3) 4) (.leaf 42) (.splitC (qmk (zp 1) 8) (.splitM (qmk (zp 7) 8) (.leaf 43) (.splitC (qmk (zp 1) 16) (.leaf 44) (.leaf 45))) (.leaf 46))) (.splitM (qmk (zp 3) 4) (.leaf 47) (.leaf 48))) (.leaf 49)) (.leaf 50))) (.leaf 51))) (.leaf 52)) (.leaf 53))) (.leaf 0))

theorem onsetA3D_spec_ok : checkIntervalSpecB onsetA3DSpec = true := rfl
theorem onsetA3D_cover_ok : checkCoverTreeB (onsetA3DCerts.map CellPairCert.cell) fullParameterDomainBox onsetA3DTree = true := rfl

theorem onsetA3D_excludes_all_cells {x : ℝ}
    (hxLo : ((onsetA3DSpec.xLo : ℚ) : ℝ) ≤ x)
    (hxHi : x ≤ ((onsetA3DSpec.xHi : ℚ) : ℝ)) :
    TransverseIntervalCertified onsetA3DSpec onsetA3DCerts x :=
  certified_transverse_interval_of_batch onsetA3D_spec_ok onsetA3D_cover_ok onsetA3DCerts_valid hxLo hxHi

end TruthMines.ThreeDimDirichletEigenvalueRatios

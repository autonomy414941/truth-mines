import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_bxc4_p0 : List (List Int) := [
  [
    Int.ofNat 3296360599717, Int.negSucc 6034679730490, Int.ofNat 4333742018427, Int.negSucc 1726650403985, Int.negSucc 905154252396, Int.ofNat 2414386492385, Int.negSucc 2299188340302, Int.ofNat 1108342565739,
    Int.ofNat 117295953389, Int.negSucc 708046247204, Int.ofNat 677609485963, Int.negSucc 396799238131, Int.ofNat 160744071727, Int.negSucc 46405742301, Int.ofNat 10011620325, Int.negSucc 1755409809,
    Int.ofNat 89252185, Int.ofNat 164641774, Int.negSucc 73533839, Int.negSucc 12242344, Int.ofNat 31840352, Int.negSucc 10052366, Int.negSucc 11568627, Int.ofNat 8594229,
    Int.ofNat 2543909, Int.negSucc 4311898, Int.ofNat 423173, Int.ofNat 2107958, Int.negSucc 1277057, Int.negSucc 891960, Int.ofNat 1471634, Int.negSucc 185851,
    Int.negSucc 992347, Int.ofNat 672680, Int.ofNat 231171, Int.negSucc 522827, Int.ofNat 237027, Int.ofNat 192338, Int.negSucc 305856, Int.ofNat 185,
    Int.ofNat 194169, Int.negSucc 42813, Int.negSucc 85390, Int.ofNat 37380, Int.ofNat 26509, Int.negSucc 22949, Int.negSucc 5082, Int.ofNat 7968,
    Int.negSucc 151, Int.negSucc 2241, Int.ofNat 1834, Int.ofNat 820, Int.negSucc 1244, Int.ofNat 275, Int.ofNat 108, Int.negSucc 225,
    Int.ofNat 56, Int.negSucc 6, Int.negSucc 11, Int.ofNat 8, Int.ofNat 5, Int.negSucc 0, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2072851557773, Int.negSucc 4212125251876, Int.ofNat 3726470185632, Int.negSucc 1683150859136, Int.negSucc 1529225205435, Int.ofNat 4080211223395, Int.negSucc 4435712704433, Int.ofNat 2780561085540,
    Int.negSucc 614868844775, Int.negSucc 732337468127, Int.ofNat 991834292970, Int.negSucc 665526129209, Int.ofNat 294145875998, Int.negSucc 89517389221, Int.ofNat 19471205965, Int.negSucc 3946936966,
    Int.ofNat 1068532940, Int.negSucc 125347470, Int.negSucc 170742369, Int.ofNat 97335338, Int.ofNat 37347172, Int.negSucc 56870059, Int.negSucc 314675, Int.ofNat 25683201,
    Int.negSucc 7768541, Int.negSucc 8509518, Int.ofNat 6779936, Int.ofNat 2239459, Int.negSucc 4805071, Int.negSucc 894, Int.ofNat 3514055, Int.negSucc 1624504,
    Int.negSucc 1820263, Int.ofNat 2081797, Int.ofNat 63936, Int.negSucc 1356878, Int.ofNat 805613, Int.ofNat 460143, Int.negSucc 805601, Int.ofNat 19720,
    Int.ofNat 469460, Int.negSucc 119377, Int.negSucc 187070, Int.ofNat 85145, Int.ofNat 60208, Int.negSucc 51718, Int.negSucc 14405, Int.ofNat 23809,
    Int.negSucc 4610, Int.negSucc 4439, Int.ofNat 5225, Int.ofNat 347, Int.negSucc 1741, Int.ofNat 49, Int.ofNat 584, Int.negSucc 639,
    Int.ofNat 125, Int.ofNat 71, Int.negSucc 122, Int.ofNat 89, Int.negSucc 27, Int.ofNat 16, Int.negSucc 0, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 200745715130, Int.negSucc 386763906706, Int.ofNat 1569216353956, Int.negSucc 1084695383141, Int.negSucc 1423078167478, Int.ofNat 4086985342502, Int.negSucc 4819389330177, Int.ofNat 3325790030155,
    Int.negSucc 1021572217148, Int.negSucc 573205797220, Int.ofNat 1002793039632, Int.negSucc 725825741729, Int.ofNat 337448005304, Int.negSucc 107178887868, Int.ofNat 24010133848, Int.negSucc 4908954856,
    Int.ofNat 1481299950, Int.negSucc 315192284, Int.negSucc 163404505, Int.ofNat 139892734, Int.ofNat 24906671, Int.negSucc 69618972, Int.ofNat 8431311, Int.ofNat 28585909,
    Int.negSucc 12389066, Int.negSucc 8422520, Int.ofNat 8885282, Int.ofNat 1505229, Int.negSucc 5637321, Int.ofNat 676212, Int.ofNat 3738029, Int.negSucc 2110272,
    Int.negSucc 1755558, Int.ofNat 2359061, Int.negSucc 89343, Int.negSucc 1459427, Int.ofNat 925241, Int.ofNat 472839, Int.negSucc 870659, Int.ofNat 37633,
    Int.ofNat 493695, Int.negSucc 136863, Int.negSucc 189704, Int.ofNat 90436, Int.ofNat 61226, Int.negSucc 54185, Int.negSucc 14964, Int.ofNat 26272,
    Int.negSucc 6301, Int.negSucc 4078, Int.ofNat 5581, Int.negSucc 151, Int.negSucc 1403, Int.negSucc 149, Int.ofNat 687, Int.negSucc 669,
    Int.ofNat 112, Int.ofNat 101, Int.negSucc 147, Int.ofNat 105, Int.negSucc 36, Int.ofNat 19, Int.negSucc 1, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2694380857279, Int.negSucc 4784602846612, Int.ofNat 2909668915430, Int.negSucc 9289187621, Int.negSucc 2836070735013, Int.ofNat 4201129623179, Int.negSucc 3515652519707, Int.ofNat 1578020980496,
    Int.ofNat 217138569502, Int.negSucc 1030114149953, Int.ofNat 956414807804, Int.negSucc 547654298014, Int.ofNat 216803945996, Int.negSucc 61196572486, Int.ofNat 13175015622, Int.negSucc 2414429224,
    Int.ofNat 99390684, Int.ofNat 270483829, Int.negSucc 116233531, Int.negSucc 23325604, Int.ofNat 55333393, Int.negSucc 18055703, Int.negSucc 20151967, Int.ofNat 15603869,
    Int.ofNat 4202206, Int.negSucc 7795081, Int.ofNat 1013486, Int.ofNat 3825805, Int.negSucc 2577556, Int.negSucc 1509983, Int.ofNat 2860495, Int.negSucc 583548,
    Int.negSucc 1808020, Int.ofNat 1420870, Int.ofNat 308019, Int.negSucc 1001386, Int.ofNat 543443, Int.ofNat 302877, Int.negSucc 617490, Int.ofNat 61975,
    Int.ofNat 373331, Int.negSucc 115987, Int.negSucc 158045, Int.ofNat 86047, Int.ofNat 45718, Int.negSucc 49747, Int.negSucc 6113, Int.ofNat 16860,
    Int.negSucc 2318, Int.negSucc 3957, Int.ofNat 4251, Int.ofNat 1090, Int.negSucc 2538, Int.ofNat 766, Int.ofNat 154, Int.negSucc 515,
    Int.ofNat 196, Int.negSucc 48, Int.negSucc 23, Int.ofNat 32, Int.negSucc 1, Int.ofNat 5, Int.ofNat 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5422206951316, Int.negSucc 10107326190335, Int.ofNat 7608294392366, Int.negSucc 3274701078796, Int.negSucc 1614765428368, Int.ofNat 4855833882059, Int.negSucc 5119991601470, Int.ofNat 3072230733062,
    Int.negSucc 596676510368, Int.negSucc 856311242421, Int.ofNat 1087571557815, Int.negSucc 705161957832, Int.ofNat 301679673148, Int.negSucc 88655386260, Int.ofNat 18757061603, Int.negSucc 3746776445,
    Int.ofNat 823140331, Int.ofNat 72373294, Int.negSucc 213439000, Int.ofNat 67617038, Int.ofNat 54935747, Int.negSucc 52356349, Int.negSucc 7848433, Int.ofNat 26312314,
    Int.negSucc 4604242, Int.negSucc 9727524, Int.ofNat 5674172, Int.ofNat 3088729, Int.negSucc 4662225, Int.negSucc 317505, Int.ofNat 3548921, Int.negSucc 1578249,
    Int.negSucc 1784761, Int.ofNat 2029441, Int.ofNat 39978, Int.negSucc 1244693, Int.ofNat 770148, Int.ofNat 346304, Int.negSucc 742084, Int.ofNat 90081,
    Int.ofNat 420350, Int.negSucc 149005, Int.negSucc 162820, Int.ofNat 96582, Int.ofNat 46863, Int.negSucc 53921, Int.negSucc 7566, Int.ofNat 21803,
    Int.negSucc 5368, Int.negSucc 3665, Int.ofNat 5204, Int.ofNat 64, Int.negSucc 1937, Int.ofNat 435, Int.ofNat 339, Int.negSucc 574,
    Int.ofNat 171, Int.ofNat 13, Int.negSucc 78, Int.ofNat 67, Int.negSucc 19, Int.ofNat 12, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1188816675443, Int.negSucc 3099488434286, Int.ofNat 4185870682643, Int.negSucc 3680208014770, Int.ofNat 1055992151191, Int.ofNat 2129665110740, Int.negSucc 3823325603119, Int.ofNat 3354495338244,
    Int.negSucc 1685128777575, Int.ofNat 193603501505, Int.ofNat 462730730575, Int.negSucc 458991121763, Int.ofNat 242633181080, Int.negSucc 82850991405, Int.ofNat 19314905990, Int.negSucc 4232860526,
    Int.ofNat 1526224252, Int.negSucc 391728910, Int.negSucc 158782440, Int.ofNat 158237235, Int.ofNat 14263794, Int.negSucc 71485618, Int.ofNat 14251742, Int.ofNat 27664407,
    Int.negSucc 14597865, Int.negSucc 7530043, Int.ofNat 9541722, Int.ofNat 900871, Int.negSucc 5867174, Int.ofNat 1253004, Int.ofNat 3626238, Int.negSucc 2572116,
    Int.negSucc 1397588, Int.ofNat 2508006, Int.negSucc 394468, Int.negSucc 1350959, Int.ofNat 1040296, Int.ofNat 295262, Int.negSucc 856382, Int.ofNat 165547,
    Int.ofNat 447389, Int.negSucc 197883, Int.negSucc 156582, Int.ofNat 111936, Int.ofNat 43394, Int.negSucc 60460, Int.negSucc 5942, Int.ofNat 27103,
    Int.negSucc 10044, Int.negSucc 2813, Int.ofNat 6504, Int.negSucc 1248, Int.negSucc 1431, Int.ofNat 273, Int.ofNat 514, Int.negSucc 738,
    Int.ofNat 248, Int.ofNat 33, Int.negSucc 137, Int.ofNat 123, Int.negSucc 54, Int.ofNat 29, Int.negSucc 6, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1668679007609, Int.ofNat 2972633087415, Int.negSucc 2266737444453, Int.ofNat 1912316859140, Int.negSucc 2087609405513, Int.ofNat 2294058405035, Int.negSucc 1979685906229, Int.ofNat 1139606889236,
    Int.negSucc 244735596068, Int.negSucc 276825330334, Int.ofNat 368906742426, Int.negSucc 242613224934, Int.ofNat 105553440058, Int.negSucc 32644460775, Int.ofNat 8004145805, Int.negSucc 1915525521,
    Int.ofNat 371890505, Int.ofNat 49954991, Int.negSucc 83574998, Int.ofNat 17067016, Int.ofNat 35920286, Int.negSucc 28402272, Int.negSucc 8662850, Int.ofNat 17142569,
    Int.negSucc 1235400, Int.negSucc 7088592, Int.ofNat 3324115, Int.ofNat 2713041, Int.negSucc 3545305, Int.negSucc 350840, Int.ofNat 2935792, Int.negSucc 1471423,
    Int.negSucc 1360005, Int.ofNat 1785054, Int.negSucc 139218, Int.negSucc 948150, Int.ofNat 738979, Int.ofNat 117270, Int.negSucc 630392, Int.ofNat 211205,
    Int.ofNat 328587, Int.negSucc 192591, Int.negSucc 117075, Int.ofNat 110173, Int.ofNat 24828, Int.negSucc 56422, Int.ofNat 3574, Int.ofNat 18964,
    Int.negSucc 7779, Int.negSucc 1821, Int.ofNat 5286, Int.negSucc 645, Int.negSucc 2066, Int.ofNat 977, Int.ofNat 21, Int.negSucc 559,
    Int.ofNat 302, Int.negSucc 92, Int.negSucc 26, Int.ofNat 57, Int.negSucc 23, Int.ofNat 17, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1999962342840, Int.negSucc 3368015851200, Int.ofNat 1597496916626, Int.ofNat 814678141657, Int.negSucc 2945003013584, Int.ofNat 3865519878554, Int.negSucc 3304930312529, Int.ofNat 1853533034221,
    Int.negSucc 454214328755, Int.negSucc 302792422880, Int.ofNat 431093066209, Int.negSucc 270802697174, Int.ofNat 106748504097, Int.negSucc 27761699576, Int.ofNat 5684633889, Int.negSucc 1534399812,
    Int.ofNat 219520193, Int.ofNat 257889330, Int.negSucc 167825802, Int.ofNat 1209327, Int.ofNat 55526455, Int.negSucc 28406964, Int.negSucc 13435100, Int.ofNat 18353651,
    Int.ofNat 271129, Int.negSucc 7973132, Int.ofNat 2748535, Int.ofNat 3160666, Int.negSucc 3365927, Int.negSucc 440419, Int.ofNat 2774587, Int.negSucc 1451687,
    Int.negSucc 1183361, Int.ofNat 1673646, Int.negSucc 205922, Int.negSucc 794038, Int.ofNat 692201, Int.negSucc 2328, Int.negSucc 544808, Int.ofNat 270210,
    Int.ofNat 265677, Int.negSucc 211533, Int.negSucc 87366, Int.ofNat 115468, Int.ofNat 10564, Int.negSucc 55632, Int.ofNat 9401, Int.ofNat 16653,
    Int.negSucc 8197, Int.negSucc 1313, Int.ofNat 5346, Int.negSucc 903, Int.negSucc 2230, Int.ofNat 1314, Int.negSucc 173, Int.negSucc 528,
    Int.ofNat 354, Int.negSucc 139, Int.ofNat 0, Int.ofNat 48, Int.negSucc 22, Int.ofNat 17, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p1 : List (List Int) := [
  [
    Int.ofNat 2283595355355, Int.negSucc 4732876707678, Int.ofNat 4678910886471, Int.negSucc 3436069190028, Int.ofNat 873867476361, Int.ofNat 1913499500240, Int.negSucc 3513276206338, Int.ofNat 3384864217455,
    Int.negSucc 2140084256744, Int.ofNat 819745862167, Int.negSucc 53365474437, Int.negSucc 158313272688, Int.ofNat 112176582667, Int.negSucc 39891577614, Int.ofNat 8746778308, Int.negSucc 2538982125,
    Int.ofNat 1422559831, Int.negSucc 338920331, Int.negSucc 216584579, Int.ofNat 169744613, Int.ofNat 19566032, Int.negSucc 75718651, Int.ofNat 16469475, Int.ofNat 28637438,
    Int.negSucc 15957756, Int.negSucc 7702153, Int.ofNat 10111879, Int.ofNat 602378, Int.negSucc 6145659, Int.ofNat 1949769, Int.ofNat 3324468, Int.negSucc 3082548,
    Int.negSucc 771616, Int.ofNat 2505676, Int.negSucc 784590, Int.negSucc 1043474, Int.ofNat 1054512, Int.negSucc 4579, Int.negSucc 697368, Int.ofNat 336497,
    Int.ofNat 302237, Int.negSucc 264978, Int.negSucc 74796, Int.ofNat 127542, Int.ofNat 5705, Int.negSucc 59766, Int.ofNat 9227, Int.ofNat 23940,
    Int.negSucc 14505, Int.ofNat 189, Int.ofNat 6913, Int.negSucc 3061, Int.negSucc 958, Int.ofNat 759, Int.ofNat 103, Int.negSucc 649,
    Int.ofNat 358, Int.negSucc 60, Int.negSucc 93, Int.ofNat 120, Int.negSucc 64, Int.ofNat 37, Int.negSucc 11, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2216098435957, Int.ofNat 3602182166324, Int.negSucc 1509199340207, Int.negSucc 798303420510, Int.ofNat 2124721759823, Int.negSucc 1881946000315, Int.ofNat 509444271731, Int.ofNat 921468255301,
    Int.negSucc 1583284875933, Int.ofNat 1404432764886, Int.negSucc 846046713664, Int.ofNat 361288618037, Int.negSucc 107448346375, Int.ofNat 21542726473, Int.negSucc 3179121227, Int.ofNat 292839384,
    Int.ofNat 351641981, Int.negSucc 279835281, Int.ofNat 26684620, Int.ofNat 61275700, Int.negSucc 17625315, Int.negSucc 22501338, Int.ofNat 12129479, Int.ofNat 8055360,
    Int.negSucc 7113232, Int.negSucc 1782975, Int.ofNat 4016240, Int.negSucc 67152, Int.negSucc 2915745, Int.ofNat 1294857, Int.ofNat 1705741, Int.negSucc 2136732,
    Int.negSucc 98461, Int.ofNat 1594029, Int.negSucc 808800, Int.negSucc 420778, Int.ofNat 794745, Int.negSucc 312858, Int.negSucc 425607, Int.ofNat 432158,
    Int.ofNat 135734, Int.negSucc 268673, Int.negSucc 10423, Int.ofNat 123171, Int.negSucc 21334, Int.negSucc 53940, Int.ofNat 21961, Int.ofNat 14965,
    Int.negSucc 13715, Int.ofNat 2220, Int.ofNat 5647, Int.negSucc 2818, Int.negSucc 1409, Int.ofNat 1461, Int.negSucc 364, Int.negSucc 545,
    Int.ofNat 480, Int.negSucc 209, Int.ofNat 6, Int.ofNat 75, Int.negSucc 50, Int.ofNat 34, Int.negSucc 12, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3079678489046, Int.ofNat 6084375102690, Int.negSucc 5437533532806, Int.ofNat 3640315368780, Int.negSucc 1054812980640, Int.negSucc 1047722881399, Int.ofNat 1660586068886, Int.negSucc 932005055728,
    Int.negSucc 161311679654, Int.ofNat 788288963151, Int.negSucc 796521339684, Int.ofNat 498728885113, Int.negSucc 215828776581, Int.ofNat 63752868046, Int.negSucc 11719644150, Int.ofNat 1457556167,
    Int.negSucc 702156198, Int.ofNat 411527814, Int.negSucc 26291668, Int.negSucc 91469082, Int.ofNat 40303191, Int.ofNat 9007631, Int.negSucc 17486415, Int.ofNat 5042891,
    Int.ofNat 5879429, Int.negSucc 4483102, Int.negSucc 924344, Int.ofNat 2522165, Int.negSucc 1359913, Int.negSucc 258426, Int.ofNat 1236594, Int.negSucc 1133437,
    Int.negSucc 83387, Int.ofNat 893127, Int.negSucc 516478, Int.negSucc 36263, Int.ofNat 415779, Int.negSucc 444356, Int.negSucc 132855, Int.ofNat 430519,
    Int.negSucc 17236, Int.negSucc 237210, Int.ofNat 46054, Int.ofNat 104857, Int.negSucc 44172, Int.negSucc 40558, Int.ofNat 28824, Int.ofNat 5852,
    Int.negSucc 10773, Int.ofNat 3273, Int.ofNat 4302, Int.negSucc 2635, Int.negSucc 1451, Int.ofNat 1848, Int.negSucc 818, Int.negSucc 276,
    Int.ofNat 443, Int.negSucc 279, Int.ofNat 92, Int.ofNat 17, Int.negSucc 21, Int.ofNat 21, Int.negSucc 8, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1058648252457, Int.ofNat 2109317634870, Int.negSucc 1889208340805, Int.ofNat 1246502453826, Int.negSucc 482007394304, Int.ofNat 208443335147, Int.negSucc 638530410043, Int.ofNat 1322778428340,
    Int.negSucc 1648298552678, Int.ofNat 1423150191200, Int.negSucc 908875580118, Int.ofNat 443902673300, Int.negSucc 169767484723, Int.ofNat 51101172405, Int.negSucc 10597875313, Int.ofNat 36235926,
    Int.ofNat 893344417, Int.negSucc 52819574, Int.negSucc 240320442, Int.ofNat 112950295, Int.ofNat 19218516, Int.negSucc 51593786, Int.ofNat 16707519, Int.ofNat 17131843,
    Int.negSucc 13072876, Int.negSucc 3457385, Int.ofNat 6952172, Int.negSucc 856726, Int.negSucc 3689075, Int.ofNat 2469570, Int.ofNat 1188431, Int.negSucc 2618901,
    Int.ofNat 659760, Int.ofNat 1420791, Int.negSucc 1125215, Int.negSucc 95401, Int.ofNat 679148, Int.negSucc 494899, Int.negSucc 187087, Int.ofNat 475982,
    Int.negSucc 34946, Int.negSucc 260281, Int.ofNat 75629, Int.ofNat 100528, Int.negSucc 53140, Int.negSucc 36684, Int.ofNat 28659, Int.ofNat 9269,
    Int.negSucc 14809, Int.ofNat 4737, Int.ofNat 4950, Int.negSucc 4214, Int.negSucc 258, Int.ofNat 1266, Int.negSucc 557, Int.negSucc 355,
    Int.ofNat 423, Int.negSucc 199, Int.ofNat 10, Int.ofNat 78, Int.negSucc 56, Int.ofNat 37, Int.negSucc 14, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2901390466612, Int.ofNat 5037613580440, Int.negSucc 2709087906119, Int.negSucc 719157512675, Int.ofNat 3697673151706, Int.negSucc 4456601533055, Int.ofNat 2657085374206, Int.ofNat 209683758932,
    Int.negSucc 2218455592982, Int.ofNat 2581103974289, Int.negSucc 1838567573837, Int.ofNat 921996325407, Int.negSucc 337902126163, Int.ofNat 93683224505, Int.negSucc 21100009022, Int.ofNat 3337525142,
    Int.ofNat 594562584, Int.negSucc 643510164, Int.ofNat 75446668, Int.ofNat 119820675, Int.negSucc 70699811, Int.negSucc 8260743, Int.ofNat 30727279, Int.negSucc 6476849,
    Int.negSucc 10149614, Int.ofNat 5046074, Int.ofNat 2717109, Int.negSucc 3011587, Int.negSucc 788511, Int.ofNat 2478275, Int.negSucc 556248, Int.negSucc 1842845,
    Int.ofNat 1438981, Int.ofNat 555495, Int.negSucc 1175585, Int.ofNat 446415, Int.ofNat 410023, Int.negSucc 688000, Int.ofNat 81014, Int.ofNat 485598,
    Int.negSucc 189438, Int.negSucc 224570, Int.ofNat 137756, Int.ofNat 72986, Int.negSucc 73604, Int.negSucc 21569, Int.ofNat 34295, Int.ofNat 1807,
    Int.negSucc 14252, Int.ofNat 7221, Int.ofNat 3494, Int.negSucc 4630, Int.ofNat 358, Int.ofNat 1248, Int.negSucc 799, Int.negSucc 192,
    Int.ofNat 421, Int.negSucc 253, Int.ofNat 57, Int.ofNat 57, Int.negSucc 53, Int.ofNat 38, Int.negSucc 16, Int.ofNat 6,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5332806775100, Int.ofNat 10161115375599, Int.negSucc 7904243100567, Int.ofNat 3121128663450, Int.ofNat 2791751765902, Int.negSucc 6697967844222, Int.ofNat 6574551429031, Int.negSucc 3366942166613,
    Int.negSucc 170777285502, Int.ofNat 2007857144440, Int.negSucc 2018346677848, Int.ofNat 1218632941720, Int.negSucc 503405571012, Int.ofNat 145031235724, Int.negSucc 30609495586, Int.ofNat 6549583169,
    Int.negSucc 1788117526, Int.ofNat 86329830, Int.ofNat 332715748, Int.negSucc 158528083, Int.negSucc 38854588, Int.ofNat 68166438, Int.negSucc 9035604, Int.negSucc 22022242,
    Int.ofNat 10926314, Int.ofNat 5187458, Int.negSucc 6597156, Int.negSucc 519198, Int.ofNat 3063601, Int.ofNat 175031, Int.negSucc 2076662, Int.ofNat 133875,
    Int.ofNat 1652730, Int.negSucc 879151, Int.negSucc 665386, Int.ofNat 1136680, Int.negSucc 217200, Int.negSucc 845931, Int.ofNat 521424, Int.ofNat 417051,
    Int.negSucc 399788, Int.negSucc 130227, Int.ofNat 199068, Int.ofNat 27706, Int.negSucc 93489, Int.ofNat 2311, Int.ofNat 39544, Int.negSucc 13872,
    Int.negSucc 6450, Int.ofNat 8028, Int.ofNat 112, Int.negSucc 2908, Int.negSucc 68, Int.ofNat 1616, Int.negSucc 1279, Int.ofNat 154,
    Int.ofNat 347, Int.negSucc 342, Int.ofNat 184, Int.negSucc 37, Int.negSucc 2, Int.ofNat 15, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3830376325309, Int.ofNat 7645533172704, Int.negSucc 6793527434877, Int.ofNat 3969046139006, Int.ofNat 234518976498, Int.negSucc 3530265087882, Int.ofNat 4110725790305, Int.negSucc 2306079254116,
    Int.negSucc 31327221464, Int.ofNat 1359260446997, Int.negSucc 1438847073346, Int.ofNat 906668508838, Int.negSucc 392045561928, Int.ofNat 117172622383, Int.negSucc 23182571389, Int.ofNat 3405738310,
    Int.negSucc 1101587774, Int.ofNat 502927933, Int.negSucc 9464706, Int.negSucc 105518404, Int.ofNat 21590164, Int.ofNat 17302266, Int.negSucc 1593912, Int.negSucc 4541643,
    Int.ofNat 6782, Int.ofNat 1887219, Int.negSucc 1015717, Int.negSucc 1263575, Int.ofNat 1271834, Int.ofNat 1213891, Int.negSucc 1893960, Int.negSucc 293676,
    Int.ofNat 1759361, Int.negSucc 759196, Int.negSucc 677071, Int.ofNat 1016221, Int.negSucc 279896, Int.negSucc 674622, Int.ofNat 565096, Int.ofNat 278489,
    Int.negSucc 409156, Int.negSucc 61017, Int.ofNat 203825, Int.negSucc 11282, Int.negSucc 87430, Int.ofNat 20332, Int.ofNat 28853, Int.negSucc 13654,
    Int.negSucc 4476, Int.ofNat 7614, Int.negSucc 472, Int.negSucc 3386, Int.ofNat 1212, Int.ofNat 663, Int.negSucc 982, Int.ofNat 290,
    Int.ofNat 126, Int.negSucc 184, Int.ofNat 111, Int.negSucc 14, Int.negSucc 7, Int.ofNat 14, Int.negSucc 7, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3038697939213, Int.ofNat 5683285497987, Int.negSucc 4099613253133, Int.ofNat 1026946179777, Int.ofNat 2445915800931, Int.negSucc 4313622988934, Int.ofNat 3552864311101, Int.negSucc 1115893678491,
    Int.negSucc 1101059254313, Int.ofNat 1955727472196, Int.negSucc 1626675649409, Int.ofNat 909015441272, Int.negSucc 366596829022, Int.ofNat 108853514401, Int.negSucc 23432421348, Int.ofNat 2735603876,
    Int.ofNat 514567366, Int.negSucc 247391926, Int.negSucc 79217224, Int.ofNat 98501657, Int.negSucc 51859837, Int.negSucc 3454659, Int.ofNat 35901802, Int.negSucc 15288487,
    Int.negSucc 11513224, Int.ofNat 10455958, Int.ofNat 1001066, Int.negSucc 5499134, Int.ofNat 2079965, Int.ofNat 2686785, Int.negSucc 3026186, Int.negSucc 354667,
    Int.ofNat 2391890, Int.negSucc 1042714, Int.negSucc 851455, Int.ofNat 1135681, Int.negSucc 288927, Int.negSucc 614847, Int.ofNat 587511, Int.ofNat 183134,
    Int.negSucc 415727, Int.ofNat 3776, Int.ofNat 200241, Int.negSucc 47274, Int.negSucc 76253, Int.ofNat 32784, Int.ofNat 21565, Int.negSucc 14891,
    Int.negSucc 2797, Int.ofNat 8219, Int.negSucc 2092, Int.negSucc 3033, Int.ofNat 2006, Int.negSucc 118, Int.negSucc 643, Int.ofNat 290,
    Int.ofNat 36, Int.negSucc 105, Int.ofNat 69, Int.ofNat 3, Int.negSucc 15, Int.ofNat 17, Int.negSucc 8, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p2 : List (List Int) := [
  [
    Int.negSucc 3791659593485, Int.ofNat 7228136030219, Int.negSucc 5453142557294, Int.ofNat 1450896031586, Int.ofNat 3648259785006, Int.negSucc 7067897723758, Int.ofNat 6912736059096, Int.negSucc 3918008953677,
    Int.ofNat 523254514048, Int.ofNat 1382808343254, Int.negSucc 1601936554152, Int.ofNat 1011502806476, Int.negSucc 429353723927, Int.ofNat 128756965021, Int.negSucc 29730792993, Int.ofNat 6587054920,
    Int.negSucc 1122193386, Int.negSucc 350023901, Int.ofNat 374089544, Int.negSucc 79397843, Int.negSucc 102195712, Int.ofNat 93478066, Int.ofNat 5852127, Int.negSucc 46044566,
    Int.ofNat 14070994, Int.ofNat 15218453, Int.negSucc 12060901, Int.negSucc 3193155, Int.ofNat 7666092, Int.negSucc 680438, Int.negSucc 4772251, Int.ofNat 2487673,
    Int.ofNat 2145913, Int.negSucc 2725944, Int.ofNat 47227, Int.ofNat 1695666, Int.negSucc 1007342, Int.negSucc 578998, Int.ofNat 950451, Int.negSucc 6744,
    Int.negSucc 528990, Int.ofNat 143405, Int.ofNat 202812, Int.negSucc 102064, Int.negSucc 69511, Int.ofNat 56445, Int.ofNat 16003, Int.negSucc 27846,
    Int.ofNat 8020, Int.ofNat 6791, Int.negSucc 5680, Int.negSucc 360, Int.ofNat 1383, Int.negSucc 55, Int.negSucc 904, Int.ofNat 639,
    Int.negSucc 126, Int.negSucc 133, Int.ofNat 177, Int.negSucc 96, Int.ofNat 44, Int.negSucc 11, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1607159198174, Int.ofNat 3501772230567, Int.negSucc 3654750341376, Int.ofNat 2451615433017, Int.ofNat 226448221137, Int.negSucc 3005741965492, Int.ofNat 4272152719629, Int.negSucc 3603279728744,
    Int.ofNat 1913339891787, Int.negSucc 430138145648, Int.negSucc 263786716208, Int.ofNat 328566393907, Int.negSucc 175217156845, Int.ofNat 56169737101, Int.negSucc 12484851093, Int.ofNat 3970745424,
    Int.negSucc 1975320451, Int.ofNat 380696805, Int.ofNat 288009604, Int.negSucc 210563238, Int.negSucc 312796, Int.ofNat 71805360, Int.negSucc 27463720, Int.negSucc 18519846,
    Int.ofNat 17411927, Int.ofNat 2133281, Int.negSucc 8722895, Int.ofNat 1138151, Int.ofNat 4739988, Int.negSucc 1820195, Int.negSucc 2838722, Int.ofNat 2545115,
    Int.ofNat 903124, Int.negSucc 2233897, Int.ofNat 607394, Int.ofNat 1048173, Int.negSucc 1052430, Int.negSucc 79044, Int.ofNat 784593, Int.negSucc 270303,
    Int.negSucc 370736, Int.ofNat 239685, Int.ofNat 116297, Int.negSucc 132560, Int.negSucc 27268, Int.ofNat 64010, Int.negSucc 5048, Int.negSucc 23697,
    Int.ofNat 14389, Int.ofNat 2616, Int.negSucc 6642, Int.ofNat 1341, Int.ofNat 1491, Int.negSucc 1016, Int.negSucc 330, Int.ofNat 685,
    Int.negSucc 397, Int.ofNat 74, Int.ofNat 97, Int.negSucc 95, Int.ofNat 62, Int.negSucc 27, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1128534381029, Int.negSucc 1990006661175, Int.ofNat 1193991034404, Int.negSucc 48962139497, Int.negSucc 931974758828, Int.ofNat 1192447860888, Int.negSucc 645639106718, Int.negSucc 222286106954,
    Int.ofNat 805968436341, Int.negSucc 870992745393, Int.ofNat 600809387943, Int.negSucc 292985729035, Int.ofNat 103367459393, Int.negSucc 27426404068, Int.ofNat 6540932801, Int.negSucc 1616583139,
    Int.ofNat 91131859, Int.ofNat 244181378, Int.negSucc 133613215, Int.ofNat 30011963, Int.ofNat 9603370, Int.negSucc 26168855, Int.ofNat 19372723, Int.ofNat 2566796,
    Int.negSucc 11633674, Int.ofNat 3540299, Int.ofNat 3354202, Int.negSucc 3255951, Int.ofNat 967384, Int.ofNat 1025500, Int.negSucc 1833140, Int.ofNat 925556,
    Int.ofNat 750902, Int.negSucc 1141863, Int.ofNat 272831, Int.ofNat 355975, Int.negSucc 526814, Int.ofNat 262878, Int.ofNat 335025, Int.negSucc 371592,
    Int.negSucc 111335, Int.ofNat 237467, Int.ofNat 10242, Int.negSucc 122769, Int.ofNat 18995, Int.ofNat 51688, Int.negSucc 22899, Int.negSucc 9682,
    Int.ofNat 12715, Int.negSucc 598, Int.negSucc 5210, Int.ofNat 1446, Int.ofNat 1865, Int.negSucc 1960, Int.ofNat 465, Int.ofNat 411,
    Int.negSucc 481, Int.ofNat 261, Int.negSucc 47, Int.negSucc 20, Int.ofNat 31, Int.negSucc 18, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1894163663992, Int.negSucc 3661563085820, Int.ofNat 3089276179771, Int.negSucc 1888893718181, Int.ofNat 452652018809, Int.ofNat 429735758009, Int.negSucc 344357915159, Int.negSucc 352321516242,
    Int.ofNat 954138622753, Int.negSucc 1063096784916, Int.ofNat 779605387752, Int.negSucc 411790937779, Int.ofNat 158908884937, Int.negSucc 43497369904, Int.ofNat 7855690947, Int.negSucc 1071708230,
    Int.ofNat 467169058, Int.negSucc 292513728, Int.ofNat 73503406, Int.ofNat 51050491, Int.negSucc 82826611, Int.ofNat 42329848, Int.ofNat 20546993, Int.negSucc 34677718,
    Int.ofNat 4602648, Int.ofNat 13739909, Int.negSucc 7197949, Int.negSucc 2949793, Int.ofNat 5143892, Int.negSucc 1485798, Int.negSucc 2355794, Int.ofNat 2659387,
    Int.ofNat 4162, Int.negSucc 1719560, Int.ofNat 899212, Int.ofNat 325546, Int.negSucc 689819, Int.ofNat 395477, Int.ofNat 257338, Int.negSucc 443779,
    Int.negSucc 8609, Int.ofNat 259781, Int.negSucc 61620, Int.negSucc 112602, Int.ofNat 48026, Int.ofNat 40484, Int.negSucc 27495, Int.negSucc 8725,
    Int.ofNat 16372, Int.negSucc 3243, Int.negSucc 6061, Int.ofNat 3720, Int.ofNat 483, Int.negSucc 1623, Int.ofNat 541, Int.ofNat 333,
    Int.negSucc 434, Int.ofNat 217, Int.negSucc 1, Int.negSucc 60, Int.ofNat 56, Int.negSucc 31, Int.ofNat 13, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3447490547271, Int.negSucc 6328263225750, Int.ofNat 4441944776522, Int.negSucc 1352907958282, Int.negSucc 1679358373309, Int.ofNat 2921089732661, Int.negSucc 1812896997579, Int.negSucc 456266602278,
    Int.ofNat 2142949254941, Int.negSucc 2443441170048, Int.ofNat 1763163520725, Int.negSucc 909584520555, Int.ofNat 346254704333, Int.negSucc 97387302379, Int.ofNat 19112855511, Int.negSucc 1448261682,
    Int.negSucc 636020966, Int.ofNat 75474014, Int.ofNat 226437517, Int.negSucc 162759860, Int.ofNat 17813762, Int.ofNat 75012152, Int.negSucc 57004693, Int.negSucc 11216401,
    Int.ofNat 30683497, Int.negSucc 6187133, Int.negSucc 10001865, Int.ofNat 6186479, Int.ofNat 2091927, Int.negSucc 4353359, Int.ofNat 901685, Int.ofNat 2580343,
    Int.negSucc 1946750, Int.negSucc 691604, Int.ofNat 1471626, Int.negSucc 509145, Int.negSucc 505012, Int.ofNat 754724, Int.negSucc 74241, Int.negSucc 508036,
    Int.ofNat 214106, Int.ofNat 224007, Int.negSucc 162556, Int.negSucc 70571, Int.ofNat 80434, Int.ofNat 18833, Int.negSucc 35874, Int.ofNat 941,
    Int.ofNat 17373, Int.negSucc 8436, Int.negSucc 4024, Int.ofNat 4897, Int.negSucc 832, Int.negSucc 1308, Int.ofNat 743, Int.ofNat 198,
    Int.negSucc 447, Int.ofNat 274, Int.negSucc 32, Int.negSucc 62, Int.ofNat 68, Int.negSucc 41, Int.ofNat 19, Int.negSucc 7,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5608442113941, Int.negSucc 10647349515097, Int.ofNat 8074093866554, Int.negSucc 2624706825170, Int.negSucc 4009796272066, Int.ofNat 8157223166269, Int.negSucc 7569399485060, Int.ofNat 3528855190286,
    Int.ofNat 656351479922, Int.negSucc 2679600280594, Int.ofNat 2533467383675, Int.negSucc 1495711870208, Int.ofNat 616517641596, Int.negSucc 182047500209, Int.ofNat 39804889288, Int.negSucc 7034359994,
    Int.ofNat 741085441, Int.ofNat 360100539, Int.negSucc 285295590, Int.ofNat 10035103, Int.ofNat 152705502, Int.negSucc 96160895, Int.negSucc 36602775, Int.ofNat 63248312,
    Int.negSucc 8879209, Int.negSucc 23221923, Int.ofNat 12952958, Int.ofNat 4882589, Int.negSucc 7587804, Int.negSucc 89502, Int.ofNat 4308027, Int.negSucc 1276584,
    Int.negSucc 2357862, Int.ofNat 1906929, Int.ofNat 550442, Int.negSucc 1658188, Int.ofNat 564925, Int.ofNat 959576, Int.negSucc 785562, Int.negSucc 350174,
    Int.ofNat 531024, Int.ofNat 48755, Int.negSucc 249472, Int.ofNat 15353, Int.ofNat 104968, Int.negSucc 23512, Int.negSucc 38226, Int.ofNat 24313,
    Int.ofNat 4590, Int.negSucc 10233, Int.ofNat 1280, Int.ofNat 2725, Int.negSucc 771, Int.negSucc 1452, Int.ofNat 1382, Int.negSucc 352,
    Int.negSucc 274, Int.ofNat 373, Int.negSucc 203, Int.ofNat 64, Int.ofNat 0, Int.negSucc 13, Int.ofNat 9, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3382292393688, Int.negSucc 6750539091035, Int.ofNat 5843479175812, Int.negSucc 2806125086778, Int.negSucc 1759762508828, Int.ofNat 5379332514679, Int.negSucc 5998700639455, Int.ofNat 3859913338223,
    Int.negSucc 970496492645, Int.negSucc 868694966195, Int.ofNat 1262663582516, Int.negSucc 860003538818, Int.ofNat 381141584570, Int.negSucc 115746473440, Int.ofNat 25669529830, Int.negSucc 5868354011,
    Int.ofNat 1747240230, Int.negSucc 122880062, Int.negSucc 373207766, Int.ofNat 233650404, Int.ofNat 27225493, Int.negSucc 120436204, Int.ofNat 46431973, Int.ofNat 31593996,
    Int.negSucc 32492354, Int.negSucc 367780, Int.ofNat 13101757, Int.negSucc 3199823, Int.negSucc 4683495, Int.ofNat 1627405, Int.ofNat 2670426, Int.negSucc 1581026,
    Int.negSucc 1436130, Int.ofNat 1808955, Int.negSucc 44982, Int.negSucc 1261964, Int.ofNat 867178, Int.ofNat 486210, Int.negSucc 850760, Int.negSucc 14536,
    Int.ofNat 489764, Int.negSucc 114181, Int.negSucc 208438, Int.ofNat 89251, Int.ofNat 74634, Int.negSucc 53368, Int.negSucc 13651, Int.ofNat 26481,
    Int.negSucc 5781, Int.negSucc 7354, Int.ofNat 4035, Int.ofNat 1229, Int.negSucc 1878, Int.ofNat 96, Int.ofNat 854, Int.negSucc 649,
    Int.ofNat 188, Int.ofNat 96, Int.negSucc 127, Int.ofNat 80, Int.negSucc 33, Int.ofNat 10, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1674480577033, Int.negSucc 3352926394259, Int.ofNat 2965434039389, Int.negSucc 1602250044494, Int.negSucc 496415232092, Int.ofNat 2225431624870, Int.negSucc 2631694757528, Int.ofNat 1773557654558,
    Int.negSucc 519092229420, Int.negSucc 318051539615, Int.ofNat 528918403952, Int.negSucc 375423195662, Int.ofNat 171391976312, Int.negSucc 52829323195, Int.ofNat 10947694790, Int.negSucc 1918611390,
    Int.ofNat 664849837, Int.negSucc 279118621, Int.ofNat 23349459, Int.ofNat 70274789, Int.negSucc 59766759, Int.ofNat 19221927, Int.ofNat 12289167, Int.negSucc 20623568,
    Int.ofNat 7294514, Int.ofNat 5754840, Int.negSucc 5382245, Int.ofNat 1591527, Int.negSucc 118243, Int.negSucc 1726590, Int.ofNat 2543806, Int.negSucc 429247,
    Int.negSucc 1812047, Int.ofNat 1357117, Int.ofNat 258156, Int.negSucc 859301, Int.ofNat 558288, Int.ofNat 141508, Int.negSucc 567016, Int.ofNat 180016,
    Int.ofNat 301372, Int.negSucc 191649, Int.negSucc 113816, Int.ofNat 119249, Int.ofNat 25900, Int.negSucc 55905, Int.ofNat 7642, Int.ofNat 18293,
    Int.negSucc 9027, Int.negSucc 4579, Int.ofNat 4870, Int.ofNat 174, Int.negSucc 2357, Int.ofNat 1289, Int.ofNat 66, Int.negSucc 472,
    Int.ofNat 332, Int.negSucc 91, Int.negSucc 10, Int.ofNat 29, Int.negSucc 17, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p3 : List (List Int) := [
  [
    Int.negSucc 619952124399, Int.ofNat 1137534222083, Int.negSucc 914607147819, Int.ofNat 770158298100, Int.negSucc 866161955652, Int.ofNat 1165568824651, Int.negSucc 1429578094500, Int.ofNat 1419442196389,
    Int.negSucc 1105841782713, Int.ofNat 666879631189, Int.negSucc 305871669325, Int.ofNat 103810470214, Int.negSucc 25016100099, Int.ofNat 3792703938, Int.ofNat 92763430, Int.negSucc 332330152,
    Int.ofNat 28949916, Int.ofNat 91814117, Int.negSucc 13757929, Int.negSucc 72252076, Int.ofNat 66681133, Int.ofNat 4951719, Int.negSucc 49981511, Int.ofNat 24139701,
    Int.ofNat 16229714, Int.negSucc 18861467, Int.ofNat 1533241, Int.ofNat 7559674, Int.negSucc 5795853, Int.negSucc 155517, Int.ofNat 4171118, Int.negSucc 2865002,
    Int.negSucc 1214510, Int.ofNat 2555929, Int.negSucc 593069, Int.negSucc 1015370, Int.ofNat 916763, Int.negSucc 57362, Int.negSucc 562819, Int.ofNat 358106,
    Int.ofNat 193538, Int.negSucc 276200, Int.negSucc 21739, Int.ofNat 137795, Int.negSucc 16785, Int.negSucc 56615, Int.ofNat 22322, Int.ofNat 18994,
    Int.negSucc 18463, Int.negSucc 553, Int.ofNat 7565, Int.negSucc 3128, Int.negSucc 1374, Int.ofNat 1639, Int.negSucc 187, Int.negSucc 578,
    Int.ofNat 509, Int.negSucc 157, Int.negSucc 48, Int.ofNat 94, Int.negSucc 67, Int.ofNat 34, Int.negSucc 13, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2888195341655, Int.ofNat 5199250725457, Int.negSucc 3463076276485, Int.ofNat 947730979545, Int.ofNat 1201247259686, Int.negSucc 1749780147521, Int.ofNat 552783149388, Int.ofNat 1255000655666,
    Int.negSucc 2340768731005, Int.ofNat 2263575871609, Int.negSucc 1503053278729, Int.ofNat 731385790367, Int.negSucc 265791214482, Int.ofNat 72169244857, Int.negSucc 13654767499, Int.ofNat 682847889,
    Int.ofNat 633969111, Int.ofNat 3970602, Int.negSucc 248354756, Int.ofNat 94815972, Int.ofNat 73946613, Int.negSucc 97304993, Int.ofNat 11694205, Int.ofNat 48626785,
    Int.negSucc 26540612, Int.negSucc 11855912, Int.ofNat 15920137, Int.negSucc 2001295, Int.negSucc 6120153, Int.ofNat 4764555, Int.ofNat 659818, Int.negSucc 3731723,
    Int.ofNat 1695215, Int.ofNat 1521826, Int.negSucc 1761005, Int.ofNat 169946, Int.ofNat 879202, Int.negSucc 714037, Int.negSucc 171883, Int.ofNat 565190,
    Int.negSucc 113108, Int.negSucc 285537, Int.ofNat 133786, Int.ofNat 103275, Int.negSucc 74635, Int.negSucc 31155, Int.ofNat 39748, Int.ofNat 4364,
    Int.negSucc 22122, Int.ofNat 7690, Int.ofNat 5598, Int.negSucc 5537, Int.ofNat 549, Int.ofNat 1504, Int.negSucc 703, Int.negSucc 299,
    Int.ofNat 534, Int.negSucc 271, Int.ofNat 17, Int.ofNat 82, Int.negSucc 77, Int.ofNat 45, Int.negSucc 20, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6921676176009, Int.ofNat 13212561845068, Int.negSucc 10218797167357, Int.ofNat 3696155534518, Int.ofNat 4371668219553, Int.negSucc 9513725218761, Int.ofNat 8937279901597, Int.negSucc 4143233340640,
    Int.negSucc 871648971950, Int.ofNat 3296778854235, Int.negSucc 3104401495661, Int.ofNat 1833556871643, Int.negSucc 756615054288, Int.ofNat 222916127065, Int.negSucc 48019963127, Int.ofNat 8310815690,
    Int.negSucc 1068756813, Int.negSucc 198461718, Int.ofNat 203719298, Int.ofNat 18066332, Int.negSucc 126086758, Int.ofNat 42500590, Int.ofNat 62399354, Int.negSucc 47898765,
    Int.negSucc 12448424, Int.ofNat 26629961, Int.negSucc 6793726, Int.negSucc 8611917, Int.ofNat 7942054, Int.ofNat 1016829, Int.negSucc 5436824, Int.ofNat 1629903,
    Int.ofNat 2876945, Int.negSucc 2451571, Int.negSucc 587139, Int.ofNat 2043668, Int.negSucc 677282, Int.negSucc 1153371, Int.ofNat 896074, Int.ofNat 413189,
    Int.negSucc 606854, Int.negSucc 59625, Int.ofNat 280304, Int.negSucc 12950, Int.negSucc 116424, Int.ofNat 25868, Int.ofNat 46374, Int.negSucc 28568,
    Int.negSucc 6623, Int.ofNat 11442, Int.negSucc 1253, Int.negSucc 2982, Int.ofNat 376, Int.ofNat 1953, Int.negSucc 1597, Int.ofNat 316,
    Int.ofNat 437, Int.negSucc 471, Int.ofNat 247, Int.negSucc 66, Int.negSucc 7, Int.ofNat 20, Int.negSucc 13, Int.ofNat 6,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2643148524055, Int.ofNat 5321193836474, Int.negSucc 4663127939983, Int.ofNat 2185597761024, Int.ofNat 1681614438940, Int.negSucc 4853797400422, Int.ofNat 5510527285273, Int.negSucc 3749462579262,
    Int.ofNat 1230935398748, Int.ofNat 469717862448, Int.negSucc 938256607747, Int.ofNat 680487338884, Int.negSucc 310386551977, Int.ofNat 95886287652, Int.negSucc 21498108817, Int.ofNat 4901880381,
    Int.negSucc 1394103067, Int.ofNat 34031980, Int.ofNat 325546611, Int.negSucc 143618790, Int.negSucc 88864627, Int.ofNat 118856608, Int.negSucc 8356480, Int.negSucc 55046731,
    Int.ofNat 27232192, Int.ofNat 11996792, Int.negSucc 15860253, Int.ofNat 1399663, Int.ofNat 5697908, Int.negSucc 2262152, Int.negSucc 2148739, Int.ofNat 1920520,
    Int.ofNat 708767, Int.negSucc 1662504, Int.ofNat 477303, Int.ofNat 981835, Int.negSucc 1018444, Int.negSucc 255341, Int.ofNat 855519, Int.negSucc 126792,
    Int.negSucc 461411, Int.ofNat 171790, Int.ofNat 192715, Int.negSucc 114081, Int.negSucc 62895, Int.ofNat 67449, Int.ofNat 4212, Int.negSucc 28608,
    Int.ofNat 8476, Int.ofNat 7005, Int.negSucc 4901, Int.negSucc 1386, Int.ofNat 2717, Int.negSucc 760, Int.negSucc 726, Int.ofNat 875,
    Int.negSucc 396, Int.ofNat 21, Int.ofNat 104, Int.negSucc 90, Int.ofNat 47, Int.negSucc 19, Int.ofNat 5, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 967478380787, Int.ofNat 2022766226591, Int.negSucc 1944344844219, Int.ofNat 1144921262669, Int.ofNat 331768679904, Int.negSucc 1713851441731, Int.ofNat 2207815397324, Int.negSucc 1708086385537,
    Int.ofNat 774526283168, Int.negSucc 42793613958, Int.negSucc 243606002788, Int.ofNat 218604057608, Int.negSucc 108651244921, Int.ofNat 34786206419, Int.negSucc 7622141494, Int.ofNat 1755467941,
    Int.negSucc 696249011, Int.ofNat 159792272, Int.ofNat 104030431, Int.negSucc 112370829, Int.ofNat 20196509, Int.ofNat 39829801, Int.negSucc 31725814, Int.ofNat 1506457,
    Int.ofNat 10801435, Int.negSucc 6014203, Int.ofNat 252159, Int.negSucc 413416, Int.ofNat 426469, Int.ofNat 2189444, Int.negSucc 2552050, Int.negSucc 240855,
    Int.ofNat 2075325, Int.negSucc 987599, Int.negSucc 547892, Int.ofNat 696819, Int.negSucc 313744, Int.negSucc 77083, Int.ofNat 392807, Int.negSucc 210618,
    Int.negSucc 208444, Int.ofNat 209106, Int.ofNat 64010, Int.negSucc 120804, Int.negSucc 557, Int.ofNat 53552, Int.negSucc 15614, Int.negSucc 18037,
    Int.ofNat 12575, Int.ofNat 2659, Int.negSucc 6029, Int.ofNat 1486, Int.ofNat 1621, Int.negSucc 1381, Int.ofNat 229, Int.ofNat 351,
    Int.negSucc 310, Int.ofNat 115, Int.ofNat 1, Int.negSucc 30, Int.ofNat 22, Int.negSucc 11, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2321547425698, Int.negSucc 4357584423568, Int.ofNat 3306662564190, Int.negSucc 1421307851042, Int.negSucc 559127421756, Int.ofNat 1471654950562, Int.negSucc 868549218727, Int.negSucc 524582515327,
    Int.ofNat 1567641256272, Int.negSucc 1715026446635, Int.ofNat 1223372705977, Int.negSucc 626902449143, Int.ofNat 235900507548, Int.negSucc 65029712674, Int.ofNat 13033695554, Int.negSucc 1848733241,
    Int.ofNat 123416471, Int.ofNat 44745924, Int.negSucc 39050027, Int.ofNat 11372288, Int.ofNat 18386212, Int.negSucc 22561183, Int.ofNat 8345919, Int.ofNat 6822741,
    Int.negSucc 12227526, Int.ofNat 5808495, Int.ofNat 1984477, Int.negSucc 5368818, Int.ofNat 4891062, Int.negSucc 327593, Int.negSucc 4256159, Int.ofNat 3380508,
    Int.ofNat 1028586, Int.negSucc 2654158, Int.ofNat 753879, Int.ofNat 828741, Int.negSucc 840617, Int.ofNat 236161, Int.ofNat 361351, Int.negSucc 436940,
    Int.negSucc 25732, Int.ofNat 279763, Int.negSucc 62063, Int.negSucc 124865, Int.ofNat 54206, Int.ofNat 47418, Int.negSucc 38269, Int.negSucc 10604,
    Int.ofNat 20625, Int.negSucc 3096, Int.negSucc 6998, Int.ofNat 3681, Int.ofNat 1415, Int.negSucc 2147, Int.ofNat 541, Int.ofNat 610,
    Int.negSucc 672, Int.ofNat 293, Int.negSucc 4, Int.negSucc 89, Int.ofNat 78, Int.negSucc 43, Int.ofNat 19, Int.negSucc 6,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5551670132708, Int.negSucc 10397233555299, Int.ofNat 7764584842348, Int.negSucc 2915507401264, Int.negSucc 2463976695917, Int.ofNat 5450102910432, Int.negSucc 4591018985307, Int.ofNat 1277955625058,
    Int.ofNat 1763899029935, Int.negSucc 2898578828135, Int.ofNat 2374333276770, Int.negSucc 1316798092598, Int.ofNat 524884757541, Int.negSucc 151523660574, Int.ofNat 31162040528, Int.negSucc 4117171397,
    Int.ofNat 101698692, Int.ofNat 19794774, Int.ofNat 51040203, Int.ofNat 2827756, Int.negSucc 26318353, Int.ofNat 13725264, Int.ofNat 8835306, Int.negSucc 20794850,
    Int.ofNat 6403968, Int.ofNat 10263271, Int.negSucc 9826403, Int.ofNat 2025295, Int.ofNat 4365271, Int.negSucc 6209045, Int.ofNat 1464601, Int.ofNat 4068909,
    Int.negSucc 3284679, Int.negSucc 817672, Int.ofNat 2117746, Int.negSucc 806975, Int.negSucc 519771, Int.ofNat 886014, Int.negSucc 259858, Int.negSucc 474739,
    Int.ofNat 357499, Int.ofNat 168970, Int.negSucc 233169, Int.negSucc 25358, Int.ofNat 107941, Int.negSucc 11268, Int.negSucc 42697, Int.ofNat 11718,
    Int.ofNat 18427, Int.negSucc 12452, Int.negSucc 3225, Int.ofNat 6955, Int.negSucc 2351, Int.negSucc 1122, Int.ofNat 1264, Int.negSucc 216,
    Int.negSucc 336, Int.ofNat 293, Int.negSucc 88, Int.negSucc 32, Int.ofNat 56, Int.negSucc 39, Int.ofNat 19, Int.negSucc 7,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5730940632126, Int.negSucc 11140245531212, Int.ofNat 8935671812153, Int.negSucc 3288195727242, Int.negSucc 4306348276485, Int.ofNat 9618990031294, Int.negSucc 9629952344144, Int.ofNat 5334953452590,
    Int.negSucc 387821823866, Int.negSucc 2352432805811, Int.ofNat 2579581188001, Int.negSucc 1614300012304, Int.ofNat 686721515992, Int.negSucc 205393339536, Int.ofNat 45023139278, Int.negSucc 8768293302,
    Int.ofNat 1708531234, Int.ofNat 79277085, Int.negSucc 335190818, Int.ofNat 85688969, Int.ofNat 111232026, Int.negSucc 72363090, Int.negSucc 40687095, Int.ofNat 46530527,
    Int.ofNat 10039133, Int.negSucc 28639199, Int.ofNat 7620528, Int.ofNat 13426454, Int.negSucc 13253136, Int.negSucc 2093230, Int.ofNat 10676032, Int.negSucc 3849529,
    Int.negSucc 5153500, Int.ofNat 4847780, Int.ofNat 679964, Int.negSucc 3154681, Int.ofNat 1181906, Int.ofNat 1273162, Int.negSucc 1258584, Int.negSucc 200244,
    Int.ofNat 740690, Int.negSucc 140226, Int.negSucc 288298, Int.ofNat 121008, Int.ofNat 97959, Int.negSucc 73683, Int.negSucc 27807, Int.ofNat 46955,
    Int.negSucc 10429, Int.negSucc 12050, Int.ofNat 8651, Int.negSucc 510, Int.negSucc 1205, Int.negSucc 456, Int.ofNat 1273, Int.negSucc 722,
    Int.negSucc 20, Int.ofNat 322, Int.negSucc 275, Int.ofNat 141, Int.negSucc 49, Int.ofNat 9, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p4 : List (List Int) := [
  [
    Int.negSucc 601837868228, Int.ofNat 740103474938, Int.ofNat 234838986239, Int.negSucc 791376611708, Int.ofNat 238380888820, Int.ofNat 1254093371910, Int.negSucc 2748677065601, Int.ofNat 3324729094158,
    Int.negSucc 2802263900058, Int.ofNat 1728302454639, Int.negSucc 774549262180, Int.ofNat 240722690397, Int.negSucc 47452028521, Int.ofNat 5279100162, Int.ofNat 478697494, Int.negSucc 1674582397,
    Int.ofNat 1192262566, Int.negSucc 174540821, Int.negSucc 244795003, Int.ofNat 141197861, Int.ofNat 48436092, Int.negSucc 90055979, Int.ofNat 6555196, Int.ofNat 49023959,
    Int.negSucc 22555499, Int.negSucc 16289180, Int.ofNat 19930606, Int.negSucc 2556503, Int.negSucc 10222391, Int.ofNat 8061730, Int.ofNat 2260514, Int.negSucc 6617242,
    Int.ofNat 1707580, Int.ofNat 3218407, Int.negSucc 2502223, Int.negSucc 609760, Int.ofNat 1786015, Int.negSucc 541183, Int.negSucc 838038, Int.ofNat 668831,
    Int.ofNat 227318, Int.negSucc 399104, Int.negSucc 17507, Int.ofNat 188401, Int.negSucc 29070, Int.negSucc 86591, Int.ofNat 43603, Int.ofNat 21354,
    Int.negSucc 25869, Int.ofNat 2247, Int.ofNat 7545, Int.negSucc 2415, Int.negSucc 2713, Int.ofNat 2522, Int.negSucc 195, Int.negSucc 1061,
    Int.ofNat 936, Int.negSucc 373, Int.negSucc 2, Int.ofNat 115, Int.negSucc 95, Int.ofNat 52, Int.negSucc 22, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6833467158600, Int.ofNat 13022418099735, Int.negSucc 10113881604134, Int.ofNat 3959243564771, Int.ofNat 3537674168545, Int.negSucc 8259373401662, Int.ofNat 7708017149969, Int.negSucc 3341228452425,
    Int.negSucc 1152272611514, Int.ofNat 3238715690351, Int.negSucc 2949787954996, Int.ofNat 1720029970851, Int.negSucc 705409271560, Int.ofNat 207048691301, Int.negSucc 44169959137, Int.ofNat 7382635002,
    Int.negSucc 936525207, Int.negSucc 110078180, Int.ofNat 160175936, Int.negSucc 27223998, Int.negSucc 63454328, Int.ofNat 30997270, Int.ofNat 29535609, Int.negSucc 22983208,
    Int.negSucc 10539127, Int.ofNat 17083656, Int.negSucc 3212696, Int.negSucc 8567014, Int.ofNat 7976306, Int.ofNat 1424140, Int.negSucc 6253874, Int.ofNat 1847422,
    Int.ofNat 2884095, Int.negSucc 2390716, Int.negSucc 472987, Int.ofNat 1821279, Int.negSucc 574056, Int.negSucc 1049083, Int.ofNat 720009, Int.ofNat 450468,
    Int.negSucc 477452, Int.negSucc 150557, Int.ofNat 241302, Int.ofNat 43524, Int.negSucc 120105, Int.ofNat 3244, Int.ofNat 51845, Int.negSucc 15149,
    Int.negSucc 15538, Int.ofNat 8953, Int.ofNat 4512, Int.negSucc 5544, Int.ofNat 175, Int.ofNat 2681, Int.negSucc 1897, Int.ofNat 259,
    Int.ofNat 516, Int.negSucc 484, Int.ofNat 216, Int.negSucc 33, Int.negSucc 28, Int.ofNat 29, Int.negSucc 16, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3019875344739, Int.ofNat 5903027993789, Int.negSucc 4827635000599, Int.ofNat 1956666461235, Int.ofNat 1969964440011, Int.negSucc 4761751825475, Int.ofNat 4829866861434, Int.negSucc 2663776321887,
    Int.ofNat 142744617922, Int.ofNat 1252056736006, Int.negSucc 1355432909239, Int.ofNat 846000268803, Int.negSucc 359219112249, Int.ofNat 106757432749, Int.negSucc 23024170548, Int.ofNat 4533247880,
    Int.negSucc 1048680012, Int.ofNat 37142299, Int.ofNat 202573255, Int.negSucc 86658618, Int.negSucc 56531298, Int.ofNat 62195887, Int.ofNat 9037733, Int.negSucc 35995568,
    Int.ofNat 10404633, Int.ofNat 13443952, Int.negSucc 12756337, Int.ofNat 456579, Int.ofNat 6457484, Int.negSucc 3837926, Int.negSucc 1511448, Int.ofNat 2525716,
    Int.negSucc 146869, Int.negSucc 1178334, Int.ofNat 537509, Int.ofNat 522948, Int.negSucc 656533, Int.negSucc 169981, Int.ofNat 570291, Int.negSucc 8944,
    Int.negSucc 372423, Int.ofNat 72420, Int.ofNat 191857, Int.negSucc 77081, Int.negSucc 72911, Int.ofNat 50654, Int.ofNat 17764, Int.negSucc 24210,
    Int.negSucc 1116, Int.ofNat 10342, Int.negSucc 3317, Int.negSucc 2732, Int.ofNat 2707, Int.negSucc 542, Int.negSucc 567, Int.ofNat 502,
    Int.negSucc 149, Int.negSucc 34, Int.ofNat 55, Int.negSucc 24, Int.ofNat 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3291079796789, Int.ofNat 6446501650665, Int.negSucc 5368970112556, Int.ofNat 2453303440901, Int.ofNat 1637257688098, Int.negSucc 4742119457053, Int.ofNat 5173730078033, Int.negSucc 3246770466617,
    Int.ofNat 739678137212, Int.ofNat 815456839480, Int.negSucc 1119862234666, Int.ofNat 753543371131, Int.negSucc 334136136467, Int.ofNat 102379165898, Int.negSucc 22336420746, Int.ofNat 4214254284,
    Int.negSucc 938904151, Int.ofNat 82469332, Int.ofNat 145996935, Int.negSucc 88204870, Int.negSucc 27903948, Int.ofNat 54766028, Int.negSucc 6555862, Int.negSucc 22331459,
    Int.ofNat 12554573, Int.ofNat 2153287, Int.negSucc 5872025, Int.ofNat 2031807, Int.ofNat 801873, Int.ofNat 54435, Int.negSucc 830254, Int.negSucc 341858,
    Int.ofNat 1424946, Int.negSucc 616531, Int.negSucc 752676, Int.ofNat 823539, Int.negSucc 93941, Int.negSucc 373649, Int.ofNat 396028, Int.negSucc 43174,
    Int.negSucc 276881, Int.ofNat 162127, Int.ofNat 103061, Int.negSucc 114400, Int.negSucc 25367, Int.ofNat 63009, Int.negSucc 4432, Int.negSucc 28680,
    Int.ofNat 13092, Int.ofNat 5657, Int.negSucc 6561, Int.ofNat 633, Int.ofNat 1701, Int.negSucc 651, Int.negSucc 475, Int.ofNat 575,
    Int.negSucc 212, Int.negSucc 50, Int.ofNat 111, Int.negSucc 76, Int.ofNat 34, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4023329849750, Int.negSucc 7465970358293, Int.ofNat 5470819224230, Int.negSucc 2097219909118, Int.negSucc 1311864917820, Int.ofNat 2811045638678, Int.negSucc 1717810276113, Int.negSucc 694283396251,
    Int.ofNat 2498150209157, Int.negSucc 2787222894371, Int.ofNat 1998612661106, Int.negSucc 1026455505872, Int.ofNat 387649022512, Int.negSucc 107729760753, Int.ofNat 21580927481, Int.negSucc 2607588883,
    Int.negSucc 125952412, Int.ofNat 76648252, Int.ofNat 54957802, Int.negSucc 35758294, Int.negSucc 3168114, Int.ofNat 20107286, Int.negSucc 8355892, Int.negSucc 6540833,
    Int.ofNat 3519779, Int.ofNat 1828188, Int.ofNat 83153, Int.negSucc 2830312, Int.ofNat 2129162, Int.ofNat 1230738, Int.negSucc 3451719, Int.ofNat 1823063,
    Int.ofNat 1621043, Int.negSucc 2530296, Int.ofNat 373274, Int.ofNat 1285052, Int.negSucc 874007, Int.negSucc 63472, Int.ofNat 474362, Int.negSucc 345402,
    Int.negSucc 77326, Int.ofNat 271369, Int.negSucc 57740, Int.negSucc 140604, Int.ofNat 68596, Int.ofNat 58863, Int.negSucc 52887, Int.negSucc 12284,
    Int.ofNat 28600, Int.negSucc 4851, Int.negSucc 9849, Int.ofNat 5506, Int.ofNat 1882, Int.negSucc 3219, Int.ofNat 939, Int.ofNat 796,
    Int.negSucc 972, Int.ofNat 459, Int.negSucc 36, Int.negSucc 114, Int.ofNat 108, Int.negSucc 62, Int.ofNat 27, Int.negSucc 10,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 8815987823511, Int.negSucc 16737123411208, Int.ofNat 12888699324024, Int.negSucc 4972581154781, Int.negSucc 4552711378127, Int.ofNat 10532151532154, Int.negSucc 9868875460828, Int.ofNat 4400828752685,
    Int.ofNat 1256806834248, Int.negSucc 3925361035562, Int.ofNat 3622881719197, Int.negSucc 2125462744425, Int.ofNat 875600537649, Int.negSucc 257695167406, Int.ofNat 54502064275, Int.negSucc 8609463852,
    Int.ofNat 974748816, Int.ofNat 49842587, Int.negSucc 117601398, Int.ofNat 47093579, Int.ofNat 41933856, Int.negSucc 38621032, Int.negSucc 12776405, Int.ofNat 18650813,
    Int.negSucc 1077825, Int.negSucc 3979486, Int.ofNat 2034490, Int.ofNat 681960, Int.negSucc 384214, Int.negSucc 2708534, Int.ofNat 1871793, Int.ofNat 2321902,
    Int.negSucc 3148422, Int.ofNat 61476, Int.ofNat 2125958, Int.negSucc 1388576, Int.negSucc 399193, Int.ofNat 1156945, Int.negSucc 461234, Int.negSucc 504061,
    Int.ofNat 509099, Int.ofNat 107667, Int.negSucc 316292, Int.ofNat 37712, Int.ofNat 142150, Int.negSucc 53103, Int.negSucc 49075, Int.ofNat 33317,
    Int.ofNat 14359, Int.negSucc 19792, Int.ofNat 961, Int.ofNat 8158, Int.negSucc 4409, Int.negSucc 729, Int.ofNat 1904, Int.negSucc 798,
    Int.negSucc 160, Int.ofNat 359, Int.negSucc 195, Int.ofNat 34, Int.ofNat 28, Int.negSucc 31, Int.ofNat 18, Int.negSucc 8,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2382663558515, Int.negSucc 5173980494487, Int.ofNat 5083599189007, Int.negSucc 2346894461734, Int.negSucc 2905066822380, Int.ofNat 7760005208620, Int.negSucc 9228469527305, Int.ofNat 6961449079973,
    Int.negSucc 3147927491564, Int.ofNat 228247385995, Int.ofNat 904123463062, Int.negSucc 814904373808, Int.ofNat 401334218143, Int.negSucc 128613760126, Int.ofNat 30283813137, Int.negSucc 8051467204,
    Int.ofNat 2602163090, Int.negSucc 83890167, Int.negSucc 550558032, Int.ofNat 208571277, Int.ofNat 146724676, Int.negSucc 152076167, Int.negSucc 18268647, Int.ofNat 77710591,
    Int.negSucc 13996502, Int.negSucc 30908819, Int.ofNat 16406790, Int.ofNat 10649962, Int.negSucc 14468467, Int.negSucc 1254957, Int.ofNat 11309542, Int.negSucc 4752834,
    Int.negSucc 5642656, Int.ofNat 6271733, Int.ofNat 492239, Int.negSucc 4101822, Int.ofNat 1607700, Int.ofNat 1523259, Int.negSucc 1526227, Int.negSucc 82095,
    Int.ofNat 791320, Int.negSucc 312325, Int.negSucc 234278, Int.ofNat 217388, Int.ofNat 48020, Int.negSucc 121148, Int.ofNat 10052, Int.ofNat 65434,
    Int.negSucc 39780, Int.negSucc 6941, Int.ofNat 18619, Int.negSucc 7269, Int.negSucc 1438, Int.ofNat 1681, Int.ofNat 588, Int.negSucc 1320,
    Int.ofNat 694, Int.ofNat 18, Int.negSucc 299, Int.ofNat 269, Int.negSucc 155, Int.ofNat 69, Int.negSucc 25, Int.ofNat 7,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12367055830297, Int.ofNat 23481046867853, Int.negSucc 17987739073780, Int.ofNat 6618564742311, Int.ofNat 6929453499148, Int.negSucc 15053506470749, Int.ofNat 13397845945386, Int.negSucc 4987135537165,
    Int.negSucc 3234261506713, Int.ofNat 6735023797826, Int.negSucc 5828021823045, Int.ofNat 3316114429184, Int.negSucc 1338515723552, Int.ofNat 388566848058, Int.negSucc 82300320992, Int.ofNat 13558196179,
    Int.negSucc 1585731695, Int.negSucc 243121461, Int.ofNat 269867008, Int.negSucc 23972551, Int.negSucc 118649394, Int.ofNat 50573838, Int.ofNat 48642934, Int.negSucc 34139568,
    Int.negSucc 12407548, Int.ofNat 16757644, Int.negSucc 590114, Int.negSucc 8164414, Int.ofNat 2554758, Int.ofNat 6423632, Int.negSucc 4202711, Int.negSucc 4139287,
    Int.ofNat 5315719, Int.ofNat 347339, Int.negSucc 3846936, Int.ofNat 1873359, Int.ofNat 1518565, Int.negSucc 2014452, Int.ofNat 26291, Int.ofNat 1190787,
    Int.negSucc 490139, Int.negSucc 431781, Int.ofNat 340641, Int.ofNat 138058, Int.negSucc 195584, Int.negSucc 30727, Int.ofNat 117462, Int.negSucc 34893,
    Int.negSucc 32554, Int.ofNat 24153, Int.ofNat 2279, Int.negSucc 6826, Int.negSucc 1294, Int.ofNat 5244, Int.negSucc 2942, Int.negSucc 298,
    Int.ofNat 1505, Int.negSucc 1133, Int.ofNat 443, Int.negSucc 36, Int.negSucc 83, Int.ofNat 73, Int.negSucc 39, Int.ofNat 16,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p5 : List (List Int) := [
  [
    Int.negSucc 5745513566446, Int.ofNat 11552779659375, Int.negSucc 10117058605855, Int.ofNat 4770582510613, Int.ofNat 3616025084355, Int.negSucc 10615777373206, Int.ofNat 12268637307092, Int.negSucc 8648578419923,
    Int.ofNat 3226801791615, Int.ofNat 582901682061, Int.negSucc 1781274946073, Int.ofNat 1367162261583, Int.negSucc 640311753632, Int.ofNat 201285112008, Int.negSucc 45268374225, Int.ofNat 9894414965,
    Int.negSucc 2738984537, Int.ofNat 189968652, Int.ofNat 512311973, Int.negSucc 254180787, Int.negSucc 116326252, Int.ofNat 165497850, Int.ofNat 1065009, Int.negSucc 78997493,
    Int.ofNat 23892927, Int.ofNat 27198047, Int.negSucc 21114454, Int.negSucc 6093357, Int.ofNat 15538985, Int.negSucc 1768634, Int.negSucc 10739079, Int.ofNat 6088824,
    Int.ofNat 4692551, Int.negSucc 6645410, Int.ofNat 283456, Int.ofNat 4280919, Int.negSucc 2282954, Int.negSucc 1565855, Int.ofNat 1987261, Int.ofNat 44814,
    Int.negSucc 1005008, Int.ofNat 291586, Int.ofNat 393952, Int.negSucc 245439, Int.negSucc 127693, Int.ofNat 169946, Int.negSucc 8799, Int.negSucc 68227,
    Int.ofNat 30707, Int.ofNat 11818, Int.negSucc 12712, Int.negSucc 1971, Int.ofNat 6878, Int.negSucc 2632, Int.negSucc 1625, Int.ofNat 2408,
    Int.negSucc 1281, Int.ofNat 205, Int.ofNat 227, Int.negSucc 242, Int.ofNat 140, Int.negSucc 60, Int.ofNat 20, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 12277896869762, Int.negSucc 23248232326529, Int.ofNat 17840103648396, Int.negSucc 7040180108647, Int.negSucc 5641697162724, Int.ofNat 13269265777153, Int.negSucc 11934783664588, Int.ofNat 4426811601662,
    Int.ofNat 2947482461321, Int.negSucc 6085184312291, Int.ofNat 5262181213468, Int.negSucc 2997694901837, Int.ofNat 1213570476639, Int.negSucc 353648751347, Int.ofNat 74500929770, Int.negSucc 11541993007,
    Int.ofNat 1074927879, Int.ofNat 168870829, Int.negSucc 135473816, Int.ofNat 15233981, Int.ofNat 64897442, Int.negSucc 29908827, Int.negSucc 29712054, Int.ofNat 19345873,
    Int.ofNat 8091350, Int.negSucc 8949574, Int.ofNat 406919, Int.ofNat 4193953, Int.negSucc 1560620, Int.negSucc 3902290, Int.ofNat 2566693, Int.ofNat 2868194,
    Int.negSucc 3359641, Int.negSucc 449364, Int.ofNat 2611518, Int.negSucc 1281074, Int.negSucc 1076556, Int.ofNat 1507937, Int.negSucc 12365, Int.negSucc 927639,
    Int.ofNat 302634, Int.ofNat 432539, Int.negSucc 257624, Int.negSucc 180286, Int.ofNat 184194, Int.ofNat 39153, Int.negSucc 99233, Int.ofNat 13047,
    Int.ofNat 37592, Int.negSucc 15850, Int.negSucc 11902, Int.ofNat 11987, Int.negSucc 87, Int.negSucc 5468, Int.ofNat 3520, Int.negSucc 218,
    Int.negSucc 1143, Int.ofNat 926, Int.negSucc 348, Int.ofNat 4, Int.ofNat 89, Int.negSucc 72, Int.ofNat 37, Int.negSucc 15,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4597626998523, Int.negSucc 9239039333816, Int.ofNat 7997977199225, Int.negSucc 3471261385741, Int.negSucc 3494474627615, Int.ofNat 9082322762610, Int.negSucc 10039803587882, Int.ofNat 6652515852170,
    Int.negSucc 2009779225619, Int.negSucc 1040123769772, Int.ofNat 1812346792378, Int.negSucc 1281729043750, Int.ofNat 578306256069, Int.negSucc 177789330953, Int.ofNat 39595438388, Int.negSucc 8697062685,
    Int.ofNat 2373510663, Int.negSucc 119085596, Int.negSucc 462098370, Int.ofNat 204363970, Int.ofNat 115234533, Int.negSucc 138560860, Int.negSucc 9419112, Int.ofNat 68373854,
    Int.negSucc 16899258, Int.negSucc 25003060, Int.ofNat 17177630, Int.ofNat 6252751, Int.negSucc 12873287, Int.ofNat 805805, Int.ofNat 8770012, Int.negSucc 4289198,
    Int.negSucc 4123053, Int.ofNat 5030158, Int.ofNat 175842, Int.negSucc 3440106, Int.ofNat 1547619, Int.ofNat 1413842, Int.negSucc 1454406, Int.negSucc 247500,
    Int.ofNat 843550, Int.negSucc 136493, Int.negSucc 381513, Int.ofNat 187668, Int.ofNat 121434, Int.negSucc 128336, Int.negSucc 8800, Int.ofNat 57718,
    Int.negSucc 17141, Int.negSucc 17078, Int.ofNat 13624, Int.ofNat 1126, Int.negSucc 6126, Int.ofNat 2885, Int.ofNat 657, Int.negSucc 1524,
    Int.ofNat 859, Int.negSucc 151, Int.negSucc 136, Int.ofNat 146, Int.negSucc 82, Int.ofNat 33, Int.negSucc 10, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8777369566440, Int.ofNat 16560996415158, Int.negSucc 12587103263182, Int.ofNat 4859681414870, Int.ofNat 4016049663184, Int.negSucc 9141199009991, Int.ofNat 7905594531408, Int.negSucc 2460566865811,
    Int.negSucc 2675557345357, Int.ofNat 4689624871728, Int.negSucc 3908805348590, Int.ofNat 2185778512121, Int.negSucc 874136471663, Int.ofNat 252553845475, Int.negSucc 52811183954, Int.ofNat 7985096839,
    Int.negSucc 631255189, Int.negSucc 139593315, Int.ofNat 72212566, Int.ofNat 4378381, Int.negSucc 42912589, Int.ofNat 12399919, Int.ofNat 22730773, Int.negSucc 9696977,
    Int.negSucc 7917872, Int.ofNat 5314551, Int.ofNat 1017992, Int.negSucc 3045557, Int.ofNat 595367, Int.ofNat 2866156, Int.negSucc 1414941, Int.negSucc 2241805,
    Int.ofNat 2118910, Int.ofNat 570728, Int.negSucc 1766604, Int.ofNat 690018, Int.ofNat 808588, Int.negSucc 905182, Int.negSucc 155779, Int.ofNat 655952,
    Int.negSucc 110388, Int.negSucc 363439, Int.ofNat 167245, Int.ofNat 143095, Int.negSucc 115006, Int.negSucc 44200, Int.ofNat 65718, Int.ofNat 5946,
    Int.negSucc 36396, Int.ofNat 12770, Int.ofNat 10150, Int.negSucc 10049, Int.ofNat 1081, Int.ofNat 3017, Int.negSucc 1816, Int.negSucc 189,
    Int.ofNat 847, Int.negSucc 541, Int.ofNat 115, Int.ofNat 87, Int.negSucc 110, Int.ofNat 71, Int.negSucc 34, Int.ofNat 13,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3725531885792, Int.ofNat 7558285999670, Int.negSucc 6647444729013, Int.ofNat 2891199039466, Int.ofNat 3047706664468, Int.negSucc 7868076726376, Int.ofNat 8711518664650, Int.negSucc 5786203891823,
    Int.ofNat 1757784324247, Int.ofNat 896146918176, Int.negSucc 1571967552664, Int.ofNat 1113016176515, Int.negSucc 502205740225, Int.ofNat 154422583583, Int.negSucc 34636369480, Int.ofNat 7843108554,
    Int.negSucc 2183914934, Int.ofNat 83833292, Int.ofNat 437710920, Int.negSucc 178215167, Int.negSucc 113392560, Int.ofNat 124197392, Int.ofNat 12654974, Int.negSucc 62800326,
    Int.ofNat 13689558, Int.ofNat 24107350, Int.negSucc 15385404, Int.negSucc 6273828, Int.ofNat 11392876, Int.negSucc 414303, Int.negSucc 7505686, Int.ofNat 3392580,
    Int.ofNat 3562558, Int.negSucc 4002513, Int.negSucc 394064, Int.ofNat 2779214, Int.negSucc 949983, Int.negSucc 1325763, Int.ofNat 1058236, Int.ofNat 355271,
    Int.negSucc 678952, Int.ofNat 55803, Int.ofNat 288182, Int.negSucc 94026, Int.negSucc 114827, Int.ofNat 78205, Int.ofNat 34272, Int.negSucc 57104,
    Int.ofNat 14642, Int.ofNat 14317, Int.negSucc 11727, Int.ofNat 1050, Int.ofNat 2313, Int.negSucc 330, Int.negSucc 1353, Int.ofNat 1198,
    Int.negSucc 350, Int.negSucc 195, Int.ofNat 302, Int.negSucc 209, Int.ofNat 102, Int.negSucc 39, Int.ofNat 11, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 7252102777440, Int.negSucc 13896425471003, Int.ofNat 10892345220392, Int.negSucc 4227331653380, Int.negSucc 4035711077220, Int.ofNat 9230061670190, Int.negSucc 8497127499538, Int.ofNat 3492320479135,
    Int.ofNat 1586177419341, Int.negSucc 3877908351548, Int.ofNat 3460669555778, Int.negSucc 1998786504431, Int.ofNat 813846044887, Int.negSucc 237332300297, Int.ofNat 50720127482, Int.negSucc 8925447429,
    Int.ofNat 1343063896, Int.ofNat 132531629, Int.negSucc 255594469, Int.ofNat 46676360, Int.ofNat 95219469, Int.negSucc 53786269, Int.negSucc 31563243, Int.ofNat 33014345,
    Int.ofNat 5106508, Int.negSucc 16230476, Int.ofNat 3944004, Int.ofNat 6759098, Int.negSucc 4720744, Int.negSucc 2982671, Int.ofNat 3955339, Int.ofNat 937900,
    Int.negSucc 3097917, Int.ofNat 721020, Int.ofNat 1765406, Int.negSucc 1298477, Int.negSucc 672306, Int.ofNat 1137886, Int.ofNat 29790, Int.negSucc 688806,
    Int.ofNat 190937, Int.ofNat 280245, Int.negSucc 121382, Int.negSucc 135379, Int.ofNat 90090, Int.ofNat 58844, Int.negSucc 78017, Int.ofNat 11097,
    Int.ofNat 23711, Int.negSucc 11711, Int.negSucc 3602, Int.ofNat 3224, Int.ofNat 2814, Int.negSucc 4497, Int.ofNat 2143, Int.ofNat 310,
    Int.negSucc 1136, Int.ofNat 853, Int.negSucc 362, Int.ofNat 67, Int.ofNat 30, Int.negSucc 36, Int.ofNat 20, Int.negSucc 8,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1007567505830, Int.negSucc 2117614981534, Int.ofNat 2066256863993, Int.negSucc 1244512549555, Int.negSucc 388228993110, Int.ofNat 2070733946512, Int.negSucc 2881955688008, Int.ofNat 2534481011172,
    Int.negSucc 1512784911245, Int.ofNat 539356196769, Int.negSucc 8365320637, Int.negSucc 123661800311, Int.ofNat 82688665230, Int.negSucc 29598144792, Int.ofNat 6782600140, Int.negSucc 1667799935,
    Int.ofNat 719552557, Int.negSucc 164992925, Int.negSucc 111283163, Int.ofNat 105073734, Int.ofNat 4593051, Int.negSucc 53086270, Int.ofNat 16432605, Int.ofNat 20617584,
    Int.negSucc 14988352, Int.negSucc 3922364, Int.ofNat 8940395, Int.negSucc 1704902, Int.negSucc 4774895, Int.ofNat 2862696, Int.ofNat 2285110, Int.negSucc 2944555,
    Int.negSucc 203774, Int.ofNat 2128301, Int.negSucc 905881, Int.negSucc 1097309, Int.ofNat 1121115, Int.ofNat 267291, Int.negSucc 774758, Int.ofNat 110108,
    Int.ofNat 339278, Int.negSucc 95292, Int.negSucc 176546, Int.ofNat 95948, Int.ofNat 75259, Int.negSucc 90393, Int.ofNat 13254, Int.ofNat 24669,
    Int.negSucc 10908, Int.negSucc 5049, Int.ofNat 3037, Int.ofNat 4563, Int.negSucc 6268, Int.ofNat 2963, Int.ofNat 328, Int.negSucc 1457,
    Int.ofNat 1119, Int.negSucc 491, Int.ofNat 106, Int.ofNat 26, Int.negSucc 39, Int.ofNat 23, Int.negSucc 10, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5601623391568, Int.ofNat 10788946605783, Int.negSucc 8682420889323, Int.ofNat 3895878384894, Int.ofNat 2230410713787, Int.negSucc 6410746510347, Int.ofNat 6449054031547, Int.negSucc 3258623925790,
    Int.negSucc 318635489707, Int.ofNat 2167834107679, Int.negSucc 2147801380436, Int.ofNat 1301554806939, Int.negSucc 546808551783, Int.ofNat 162598290471, Int.negSucc 34651534461, Int.ofNat 5930069138,
    Int.negSucc 1014182422, Int.ofNat 42798175, Int.ofNat 156292001, Int.negSucc 83762906, Int.negSucc 36343197, Int.ofNat 53268232, Int.ofNat 1524524, Int.negSucc 24773601,
    Int.ofNat 7486903, Int.ofNat 8072121, Int.negSucc 7304858, Int.negSucc 1088520, Int.ofNat 4787567, Int.negSucc 799724, Int.negSucc 2779088, Int.ofNat 1435621,
    Int.ofNat 1136660, Int.negSucc 1445709, Int.negSucc 104490, Int.ofNat 1110562, Int.negSucc 377149, Int.negSucc 610851, Int.ofNat 415599, Int.ofNat 200226,
    Int.negSucc 193894, Int.negSucc 106594, Int.ofNat 108823, Int.ofNat 58910, Int.negSucc 86862, Int.ofNat 6928, Int.ofNat 27595, Int.negSucc 4634,
    Int.negSucc 11654, Int.ofNat 2957, Int.ofNat 8161, Int.negSucc 8132, Int.ofNat 2275, Int.ofNat 1570, Int.negSucc 1900, Int.ofNat 850,
    Int.negSucc 84, Int.negSucc 120, Int.ofNat 68, Int.ofNat 0, Int.negSucc 24, Int.ofNat 20, Int.negSucc 11, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p6 : List (List Int) := [
  [
    Int.ofNat 2298437088085, Int.negSucc 4384367854476, Int.ofNat 3457052289188, Int.negSucc 1538618206366, Int.negSucc 762369615113, Int.ofNat 2185513594697, Int.negSucc 2001283489179, Int.ofNat 695721876565,
    Int.ofNat 597384957370, Int.negSucc 1136268416215, Int.ofNat 969240591545, Int.negSucc 549637221596, Int.ofNat 222285408606, Int.negSucc 64968542781, Int.ofNat 13895449556, Int.negSucc 2274842236,
    Int.ofNat 234251127, Int.ofNat 57036948, Int.negSucc 42965092, Int.negSucc 2498099, Int.ofNat 20586567, Int.negSucc 6289004, Int.negSucc 8950897, Int.ofNat 5550433,
    Int.ofNat 2658134, Int.negSucc 3573769, Int.ofNat 231346, Int.ofNat 1794416, Int.negSucc 760803, Int.negSucc 936853, Int.ofNat 763291, Int.ofNat 369452,
    Int.negSucc 630388, Int.negSucc 5151, Int.ofNat 480662, Int.negSucc 204326, Int.negSucc 292173, Int.ofNat 269572, Int.ofNat 60842, Int.negSucc 115841,
    Int.negSucc 41272, Int.ofNat 51744, Int.ofNat 59436, Int.negSucc 78432, Int.ofNat 4568, Int.ofNat 35952, Int.negSucc 16153, Int.negSucc 6291,
    Int.ofNat 3317, Int.ofNat 6986, Int.negSucc 7493, Int.ofNat 1115, Int.ofNat 3337, Int.negSucc 3334, Int.ofNat 1389, Int.ofNat 61,
    Int.negSucc 479, Int.ofNat 347, Int.negSucc 139, Int.ofNat 23, Int.ofNat 12, Int.negSucc 13, Int.ofNat 7, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1913644333405, Int.negSucc 3633995266815, Int.ofNat 2864877146740, Int.negSucc 1358262048559, Int.negSucc 425219461625, Int.ofNat 1570993723797, Int.negSucc 1539084620654, Int.ofNat 653389602691,
    Int.ofNat 282450321131, Int.negSucc 716081712633, Int.ofNat 647320639444, Int.negSucc 378652622956, Int.ofNat 156242303693, Int.negSucc 45669666461, Int.ofNat 9124715077, Int.negSucc 1183890038,
    Int.ofNat 163664071, Int.negSucc 82253449, Int.ofNat 6311723, Int.ofNat 37921608, Int.negSucc 15751796, Int.negSucc 12844408, Int.ofNat 11560101, Int.ofNat 1723782,
    Int.negSucc 6625871, Int.ofNat 2239249, Int.ofNat 2860021, Int.negSucc 2442652, Int.negSucc 956864, Int.ofNat 1765752, Int.negSucc 62289, Int.negSucc 1031206,
    Int.ofNat 551842, Int.ofNat 468120, Int.negSucc 636733, Int.negSucc 135058, Int.ofNat 543646, Int.negSucc 137160, Int.negSucc 208539, Int.ofNat 95308,
    Int.ofNat 36268, Int.ofNat 23344, Int.negSucc 73968, Int.ofNat 27885, Int.ofNat 20488, Int.negSucc 24135, Int.ofNat 15060, Int.negSucc 13598,
    Int.ofNat 11515, Int.negSucc 3756, Int.negSucc 3863, Int.ofNat 6411, Int.negSucc 4831, Int.ofNat 2249, Int.negSucc 476, Int.negSucc 283,
    Int.ofNat 436, Int.negSucc 353, Int.ofNat 225, Int.negSucc 123, Int.ofNat 58, Int.negSucc 24, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2670980504604, Int.ofNat 5055214299052, Int.negSucc 3985554979766, Int.ofNat 1998221739278, Int.ofNat 266872354588, Int.negSucc 1658321990592, Int.ofNat 1560033892065, Int.negSucc 450010885997,
    Int.negSucc 645380907927, Int.ofNat 1075166947152, Int.negSucc 893361790215, Int.ofNat 502768140566, Int.negSucc 203217055421, Int.ofNat 59011718705, Int.negSucc 11842743035, Int.ofNat 1443460645,
    Int.negSucc 91257585, Int.ofNat 62346420, Int.negSucc 23704940, Int.negSucc 27157931, Int.ofNat 18166397, Int.ofNat 7516284, Int.negSucc 10605539, Int.ofNat 287942,
    Int.ofNat 5584207, Int.negSucc 2652767, Int.negSucc 2294578, Int.ofNat 2320848, Int.ofNat 724230, Int.negSucc 1609319, Int.ofNat 167305, Int.ofNat 934002,
    Int.negSucc 609574, Int.negSucc 354567, Int.ofNat 552536, Int.ofNat 140007, Int.negSucc 490909, Int.ofNat 111122, Int.ofNat 218393, Int.negSucc 150482,
    Int.ofNat 21299, Int.negSucc 11822, Int.ofNat 24540, Int.negSucc 8283, Int.negSucc 10676, Int.ofNat 23320, Int.negSucc 30284, Int.ofNat 24123,
    Int.negSucc 7201, Int.negSucc 6823, Int.ofNat 10377, Int.negSucc 7062, Int.ofNat 3064, Int.negSucc 899, Int.ofNat 110, Int.ofNat 181,
    Int.negSucc 319, Int.ofNat 338, Int.negSucc 268, Int.ofNat 169, Int.negSucc 88, Int.ofNat 39, Int.negSucc 14, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1164577202285, Int.negSucc 2208649819218, Int.ofNat 1781157798830, Int.negSucc 1015685076021, Int.ofNat 149986067874, Int.ofNat 406885955357, Int.negSucc 436766663695, Int.ofNat 102006998607,
    Int.ofNat 244648278760, Int.negSucc 377311916627, Int.ofNat 309664524797, Int.negSucc 174460930501, Int.ofNat 71132719391, Int.negSucc 20923755921, Int.ofNat 4188672424, Int.negSucc 438767077,
    Int.negSucc 4702812, Int.negSucc 24637313, Int.ofNat 17371481, Int.ofNat 8904116, Int.negSucc 9701099, Int.negSucc 1797060, Int.ofNat 4925913, Int.negSucc 457594,
    Int.negSucc 2541736, Int.ofNat 1189464, Int.ofNat 1005089, Int.negSucc 929168, Int.negSucc 371171, Int.ofNat 666010, Int.ofNat 46787, Int.negSucc 525278,
    Int.ofNat 267269, Int.ofNat 194415, Int.negSucc 185656, Int.negSucc 145310, Int.ofNat 202054, Int.ofNat 39493, Int.negSucc 174980, Int.ofNat 102646,
    Int.negSucc 10055, Int.negSucc 9693, Int.ofNat 1377, Int.negSucc 6267, Int.ofNat 21585, Int.negSucc 30271, Int.ofNat 23456, Int.negSucc 6915,
    Int.negSucc 6605, Int.ofNat 10456, Int.negSucc 7468, Int.ofNat 3346, Int.negSucc 928, Int.ofNat 56, Int.ofNat 192, Int.negSucc 291,
    Int.ofNat 316, Int.negSucc 269, Int.ofNat 183, Int.negSucc 103, Int.ofNat 49, Int.negSucc 20, Int.ofNat 7, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 319143070836, Int.negSucc 585079588639, Int.ofNat 404649994143, Int.negSucc 105506120332, Int.negSucc 186000580743, Int.ofNat 294440099317, Int.negSucc 165850638824, Int.negSucc 74203906883,
    Int.ofNat 245862449191, Int.negSucc 269424869906, Int.ofNat 191066405643, Int.negSucc 97117784031, Int.ofNat 36149297618, Int.negSucc 9765421849, Int.ofNat 1831643002, Int.negSucc 189591132,
    Int.negSucc 2309171, Int.negSucc 10133554, Int.ofNat 8591431, Int.ofNat 2189831, Int.negSucc 4077691, Int.ofNat 760507, Int.ofNat 1779404, Int.negSucc 1511796,
    Int.negSucc 396183, Int.ofNat 1068549, Int.negSucc 88725, Int.negSucc 592621, Int.ofNat 216061, Int.ofNat 324154, Int.negSucc 370086, Int.ofNat 46626,
    Int.ofNat 198878, Int.negSucc 71867, Int.negSucc 167499, Int.ofNat 115479, Int.ofNat 107947, Int.negSucc 165906, Int.ofNat 62299, Int.ofNat 13877,
    Int.negSucc 16050, Int.ofNat 5362, Int.negSucc 13770, Int.ofNat 28870, Int.negSucc 30748, Int.ofNat 15187, Int.ofNat 4428, Int.negSucc 13665,
    Int.ofNat 11217, Int.negSucc 4975, Int.ofNat 923, Int.ofNat 385, Int.negSucc 575, Int.ofNat 597, Int.negSucc 555, Int.ofNat 403,
    Int.negSucc 213, Int.ofNat 71, Int.negSucc 3, Int.negSucc 14, Int.ofNat 12, Int.negSucc 6, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 877208532312, Int.ofNat 1638452371865, Int.negSucc 1253341555515, Int.ofNat 617179142264, Int.ofNat 32440444563, Int.negSucc 359031324889, Int.ofNat 238500812129, Int.ofNat 124057230194,
    Int.negSucc 408175088724, Int.ofNat 455844982665, Int.negSucc 329631333277, Int.ofNat 171333005801, Int.negSucc 65549886582, Int.ofNat 18245611371, Int.negSucc 3443928098, Int.ofNat 294441764,
    Int.ofNat 28306115, Int.ofNat 26515874, Int.negSucc 22789659, Int.negSucc 6476619, Int.ofNat 11056676, Int.negSucc 607067, Int.negSucc 5070829, Int.ofNat 2318391,
    Int.ofNat 1941881, Int.negSucc 2046344, Int.negSucc 392755, Int.ofNat 1200728, Int.negSucc 49877, Int.negSucc 763041, Int.ofNat 406115, Int.ofNat 265225,
    Int.negSucc 394312, Int.negSucc 27265, Int.ofNat 285143, Int.negSucc 26743, Int.negSucc 251268, Int.ofNat 162613, Int.ofNat 39003, Int.negSucc 76208,
    Int.ofNat 19753, Int.negSucc 5344, Int.ofNat 30510, Int.negSucc 40029, Int.ofNat 18828, Int.ofNat 10772, Int.negSucc 24670, Int.ofNat 19016,
    Int.negSucc 6435, Int.negSucc 1426, Int.ofNat 2912, Int.negSucc 1901, Int.ofNat 1156, Int.negSucc 930, Int.ofNat 708, Int.negSucc 359,
    Int.ofNat 52, Int.ofNat 100, Int.negSucc 121, Int.ofNat 85, Int.negSucc 45, Int.ofNat 20, Int.negSucc 7, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 746217755428, Int.negSucc 1399694475230, Int.ofNat 1097823085927, Int.negSucc 607832681908, Int.ofNat 109211826425, Int.ofNat 152018176407, Int.negSucc 88347993913, Int.negSucc 149692049341,
    Int.ofNat 332039274998, Int.negSucc 348441085903, Int.ofNat 246250720893, Int.negSucc 126716999194, Int.ofNat 48311285905, Int.negSucc 13421261802, Int.ofNat 2489523064, Int.negSucc 181668071,
    Int.negSucc 26647493, Int.negSucc 24727984, Int.ofNat 18390466, Int.ofNat 6718044, Int.negSucc 9340989, Int.negSucc 273017, Int.ofNat 4483789, Int.negSucc 1338460,
    Int.negSucc 2043074, Int.ofNat 1522154, Int.ofNat 562248, Int.negSucc 910044, Int.negSucc 148584, Int.ofNat 636896, Int.negSucc 169018, Int.negSucc 350272,
    Int.ofNat 303601, Int.ofNat 79625, Int.negSucc 180724, Int.negSucc 80995, Int.ofNat 219510, Int.negSucc 62455, Int.negSucc 93025, Int.ofNat 82588,
    Int.negSucc 26975, Int.ofNat 22816, Int.negSucc 35349, Int.ofNat 20301, Int.ofNat 11789, Int.negSucc 30919, Int.ofNat 26772, Int.negSucc 11030,
    Int.negSucc 1190, Int.ofNat 4890, Int.negSucc 3743, Int.ofNat 2165, Int.negSucc 1468, Int.ofNat 1107, Int.negSucc 637, Int.ofNat 152,
    Int.ofNat 145, Int.negSucc 225, Int.ofNat 180, Int.negSucc 107, Int.ofNat 51, Int.negSucc 21, Int.ofNat 7, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 133141966046, Int.ofNat 256952061594, Int.negSucc 229468863537, Int.ofNat 187370376659, Int.negSucc 139183699846, Int.ofNat 95205269590, Int.negSucc 61680589221, Int.ofNat 38850534949,
    Int.negSucc 23860753187, Int.ofNat 14052846636, Int.negSucc 7786351500, Int.ofNat 3941014016, Int.negSucc 1694211925, Int.ofNat 527158342, Int.negSucc 70905096, Int.negSucc 19285435,
    Int.ofNat 3815853, Int.ofNat 6406385, Int.negSucc 2029255, Int.negSucc 2397950, Int.ofNat 1603041, Int.ofNat 780650, Int.negSucc 927165, Int.negSucc 358377,
    Int.ofNat 715595, Int.negSucc 94896, Int.negSucc 273426, Int.ofNat 62492, Int.ofNat 179587, Int.negSucc 95781, Int.negSucc 126596, Int.ofNat 180162,
    Int.negSucc 49179, Int.negSucc 33102, Int.negSucc 38703, Int.ofNat 102040, Int.negSucc 34883, Int.negSucc 63295, Int.ofNat 80828, Int.negSucc 46816,
    Int.ofNat 26297, Int.negSucc 20825, Int.ofNat 5103, Int.ofNat 19048, Int.negSucc 31102, Int.ofNat 23462, Int.negSucc 7541, Int.negSucc 3109,
    Int.ofNat 5324, Int.negSucc 3590, Int.ofNat 2044, Int.negSucc 1479, Int.ofNat 1137, Int.negSucc 618, Int.ofNat 98, Int.ofNat 197,
    Int.negSucc 257, Int.ofNat 194, Int.negSucc 111, Int.ofNat 52, Int.negSucc 20, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p7 : List (List Int) := [
  [
    Int.negSucc 169061713361, Int.ofNat 312472315489, Int.negSucc 228970174460, Int.ofNat 96341817874, Int.ofNat 28195612888, Int.negSucc 71848571244, Int.ofNat 17614307471, Int.ofNat 76670485442,
    Int.negSucc 135877571995, Int.ofNat 131673845413, Int.negSucc 88350060143, Int.ofNat 43454595389, Int.negSucc 15832142403, Int.ofNat 4215022816, Int.negSucc 773129819, Int.ofNat 69978539,
    Int.ofNat 4422133, Int.ofNat 4656478, Int.negSucc 3888952, Int.negSucc 1076156, Int.ofNat 1726153, Int.negSucc 77242, Int.negSucc 928832, Int.ofNat 541944,
    Int.ofNat 285613, Int.negSucc 367584, Int.negSucc 82869, Int.ofNat 218724, Int.ofNat 21021, Int.negSucc 195162, Int.ofNat 145165, Int.negSucc 9147,
    Int.negSucc 34333, Int.negSucc 42217, Int.ofNat 79518, Int.ofNat 5229, Int.negSucc 89875, Int.ofNat 79863, Int.negSucc 31597, Int.ofNat 10297,
    Int.negSucc 5669, Int.negSucc 7753, Int.ofNat 25034, Int.negSucc 29120, Int.ofNat 16786, Int.negSucc 198, Int.negSucc 8225, Int.ofNat 7098,
    Int.negSucc 2868, Int.ofNat 554, Int.negSucc 355, Int.ofNat 531, Int.negSucc 277, Int.negSucc 130, Int.ofNat 324, Int.negSucc 276,
    Int.ofNat 142, Int.negSucc 41, Int.negSucc 3, Int.ofNat 12, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 20535003853, Int.negSucc 39599172405, Int.ofNat 35815235540, Int.negSucc 32003051724, Int.ofNat 31365576814, Int.negSucc 34749187526, Int.ofNat 38524288729, Int.negSucc 37452189040,
    Int.ofNat 29830669341, Int.negSucc 18889509272, Int.ofNat 9325599625, Int.negSucc 3513579896, Int.ofNat 979650349, Int.negSucc 189455559, Int.ofNat 19460697, Int.ofNat 409534,
    Int.ofNat 1119660, Int.negSucc 896075, Int.negSucc 277008, Int.ofNat 344002, Int.ofNat 100616, Int.negSucc 285302, Int.ofNat 130899, Int.ofNat 96750,
    Int.negSucc 117171, Int.negSucc 2816, Int.ofNat 22250, Int.ofNat 69148, Int.negSucc 118735, Int.ofNat 83975, Int.negSucc 28800, Int.ofNat 5881,
    Int.negSucc 15329, Int.ofNat 8332, Int.ofNat 37836, Int.negSucc 73094, Int.ofNat 59177, Int.negSucc 24936, Int.ofNat 4450, Int.ofNat 5615,
    Int.negSucc 16688, Int.ofNat 25005, Int.negSucc 22562, Int.ofNat 10538, Int.ofNat 1964, Int.negSucc 7420, Int.ofNat 5926, Int.negSucc 2454,
    Int.ofNat 602, Int.negSucc 403, Int.ofNat 483, Int.negSucc 219, Int.negSucc 151, Int.ofNat 320, Int.negSucc 269, Int.ofNat 140,
    Int.negSucc 41, Int.negSucc 3, Int.ofNat 13, Int.negSucc 9, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 6559614767, Int.ofNat 12950302673, Int.negSucc 12480733696, Int.ofNat 11798302713, Int.negSucc 10936821040, Int.ofNat 9760745114, Int.negSucc 8064205808, Int.ofNat 5879585108,
    Int.negSucc 3618477781, Int.ofNat 1808404096, Int.negSucc 707262149, Int.ofNat 207403716, Int.negSucc 42551602, Int.ofNat 4960349, Int.negSucc 107790, Int.ofNat 282350,
    Int.negSucc 229475, Int.negSucc 26727, Int.ofNat 37508, Int.ofNat 56540, Int.negSucc 67745, Int.ofNat 4894, Int.ofNat 60809, Int.negSucc 72819,
    Int.ofNat 49060, Int.negSucc 49662, Int.ofNat 74889, Int.negSucc 78890, Int.ofNat 51206, Int.negSucc 18389, Int.negSucc 3211, Int.ofNat 15622,
    Int.negSucc 29967, Int.ofNat 49615, Int.negSucc 56992, Int.ofNat 39984, Int.negSucc 13625, Int.negSucc 4445, Int.ofNat 14231, Int.negSucc 20598,
    Int.ofNat 21961, Int.negSucc 15920, Int.ofNat 5400, Int.ofNat 3392, Int.negSucc 6478, Int.ofNat 4820, Int.negSucc 2072, Int.ofNat 641,
    Int.negSucc 433, Int.ofNat 416, Int.negSucc 146, Int.negSucc 178, Int.ofNat 314, Int.negSucc 257, Int.ofNat 133, Int.negSucc 39,
    Int.negSucc 3, Int.ofNat 13, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1310417677, Int.negSucc 2566412972, Int.ofNat 2407236955, Int.negSucc 2154072813, Int.ofNat 1820991950, Int.negSucc 1426849820, Int.ofNat 1006409029, Int.negSucc 616155657,
    Int.ofNat 314607422, Int.negSucc 128340577, Int.ofNat 39797846, Int.negSucc 8741154, Int.ofNat 1174451, Int.negSucc 89658, Int.ofNat 80674, Int.negSucc 60051,
    Int.negSucc 662, Int.ofNat 15362, Int.negSucc 8789, Int.ofNat 22877, Int.negSucc 49357, Int.ofNat 69669, Int.negSucc 74194, Int.ofNat 66954,
    Int.negSucc 61354, Int.ofNat 56986, Int.negSucc 43014, Int.ofNat 18226, Int.ofNat 6572, Int.negSucc 24869, Int.ofNat 36954, Int.negSucc 44177,
    Int.ofNat 46282, Int.negSucc 39165, Int.ofNat 21406, Int.negSucc 1230, Int.negSucc 12402, Int.ofNat 18731, Int.negSucc 20204, Int.ofNat 17110,
    Int.negSucc 9905, Int.ofNat 1578, Int.ofNat 4107, Int.negSucc 5484, Int.ofNat 3846, Int.negSucc 1741, Int.ofNat 658, Int.negSucc 431,
    Int.ofNat 330, Int.negSucc 64, Int.negSucc 206, Int.ofNat 304, Int.negSucc 239, Int.ofNat 122, Int.negSucc 35, Int.negSucc 4,
    Int.ofNat 12, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 179436519, Int.ofNat 347996684, Int.negSucc 316699979, Int.ofNat 268817258, Int.negSucc 210282777, Int.ofNat 148666369, Int.negSucc 92380637, Int.ofNat 48685684,
    Int.negSucc 20842154, Int.ofNat 6874651, Int.negSucc 1625901, Int.ofNat 242021, Int.negSucc 15182, Int.negSucc 3440, Int.ofNat 17107, Int.negSucc 37254,
    Int.ofNat 48888, Int.negSucc 54653, Int.ofNat 62450, Int.negSucc 69266, Int.ofNat 70529, Int.negSucc 64846, Int.ofNat 53651, Int.negSucc 39918,
    Int.ofNat 24585, Int.negSucc 6426, Int.negSucc 13069, Int.ofNat 29443, Int.negSucc 39606, Int.ofNat 43416, Int.negSucc 41184, Int.ofNat 33376,
    Int.negSucc 20727, Int.ofNat 5140, Int.ofNat 8837, Int.negSucc 17009, Int.ofNat 19089, Int.negSucc 16885, Int.ofNat 11715, Int.negSucc 5017,
    Int.negSucc 949, Int.ofNat 4243, Int.negSucc 4520, Int.ofNat 3035, Int.negSucc 1459, Int.ofNat 639, Int.negSucc 391, Int.ofNat 230,
    Int.ofNat 17, Int.negSucc 230, Int.ofNat 288, Int.negSucc 216, Int.ofNat 108, Int.negSucc 30, Int.negSucc 5, Int.ofNat 12,
    Int.negSucc 9, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 18755220, Int.negSucc 36029793, Int.ofNat 31854003, Int.negSucc 25729144, Int.ofNat 18728412, Int.negSucc 12024608, Int.ofNat 6601953, Int.negSucc 2969250,
    Int.ofNat 1024419, Int.negSucc 232912, Int.ofNat 1817, Int.ofNat 43844, Int.negSucc 53061, Int.ofNat 58643, Int.negSucc 64358, Int.ofNat 66468,
    Int.negSucc 65909, Int.ofNat 62814, Int.negSucc 57393, Int.ofNat 48197, Int.negSucc 35929, Int.ofNat 21420, Int.negSucc 6049, Int.negSucc 8817,
    Int.ofNat 22477, Int.negSucc 33336, Int.ofNat 39804, Int.negSucc 40723, Int.ofNat 36524, Int.negSucc 28129, Int.ofNat 16873, Int.negSucc 4582,
    Int.negSucc 6659, Int.ofNat 14587, Int.negSucc 17680, Int.ofNat 16344, Int.negSucc 12197, Int.ofNat 6773, Int.negSucc 1465, Int.negSucc 2373,
    Int.ofNat 3986, Int.negSucc 3647, Int.ofNat 2380, Int.negSucc 1213, Int.ofNat 580, Int.negSucc 317, Int.ofNat 124, Int.ofNat 92,
    Int.negSucc 245, Int.ofNat 267, Int.negSucc 190, Int.ofNat 92, Int.negSucc 24, Int.negSucc 6, Int.ofNat 12, Int.negSucc 8,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1554213, Int.ofNat 2953933, Int.negSucc 2529732, Int.ofNat 1930151, Int.negSucc 1288163, Int.ofNat 723435, Int.negSucc 317423, Int.ofNat 81238,
    Int.ofNat 22761, Int.negSucc 56614, Int.ofNat 62577, Int.negSucc 62669, Int.ofNat 60208, Int.negSucc 56844, Int.ofNat 51257, Int.negSucc 43918,
    Int.ofNat 34933, Int.negSucc 24356, Int.ofNat 12859, Int.negSucc 486, Int.negSucc 11183, Int.ofNat 21940, Int.negSucc 30195, Int.ofNat 35797,
    Int.negSucc 37714, Int.ofNat 35911, Int.negSucc 30381, Int.ofNat 22061, Int.negSucc 12161, Int.ofNat 2087, Int.ofNat 6696, Int.negSucc 12930,
    Int.ofNat 15814, Int.negSucc 15232, Int.ofNat 11990, Int.negSucc 7451, Int.ofNat 2871, Int.ofNat 807, Int.negSucc 2968, Int.ofNat 3509,
    Int.negSucc 2892, Int.ofNat 1854, Int.negSucc 984, Int.ofNat 481, Int.negSucc 218, Int.ofNat 21, Int.ofNat 151, Int.negSucc 249,
    Int.ofNat 240, Int.negSucc 162, Int.ofNat 75, Int.negSucc 17, Int.negSucc 7, Int.ofNat 11, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 82073, Int.negSucc 150862, Int.ofNat 117111, Int.negSucc 70200, Int.ofNat 24604, Int.ofNat 12452, Int.negSucc 33848, Int.ofNat 43744,
    Int.negSucc 43781, Int.ofNat 41345, Int.negSucc 35675, Int.ofNat 30524, Int.negSucc 23021, Int.ofNat 16061, Int.negSucc 7271, Int.negSucc 838,
    Int.ofNat 9672, Int.negSucc 17489, Int.ofNat 24585, Int.negSucc 30066, Int.ofNat 33387, Int.negSucc 34567, Int.ofNat 32859, Int.negSucc 29008,
    Int.ofNat 22696, Int.negSucc 15122, Int.ofNat 6750, Int.ofNat 1117, Int.negSucc 7708, Int.ofNat 12187, Int.negSucc 14164, Int.ofNat 13653,
    Int.negSucc 11119, Int.ofNat 7403, Int.negSucc 3491, Int.ofNat 189, Int.ofNat 2027, Int.negSucc 3011, Int.ofNat 2942, Int.negSucc 2253,
    Int.ofNat 1421, Int.negSucc 762, Int.ofNat 353, Int.negSucc 107, Int.negSucc 67, Int.ofNat 192, Int.negSucc 240, Int.ofNat 209,
    Int.negSucc 132, Int.ofNat 58, Int.negSucc 11, Int.negSucc 7, Int.ofNat 10, Int.negSucc 7, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc4_p8 : List (List Int) := [
  [
    Int.ofNat 4258, Int.negSucc 8170, Int.ofNat 10629, Int.negSucc 11355, Int.ofNat 13136, Int.negSucc 11841, Int.ofNat 10676, Int.negSucc 6825,
    Int.ofNat 3454, Int.ofNat 1526, Int.negSucc 5956, Int.ofNat 11174, Int.negSucc 16000, Int.ofNat 20687, Int.negSucc 24987, Int.ofNat 28159,
    Int.negSucc 30754, Int.ofNat 31435, Int.negSucc 31245, Int.ofNat 28848, Int.negSucc 25438, Int.ofNat 20245, Int.negSucc 14351, Int.ofNat 7761,
    Int.negSucc 1329, Int.negSucc 4419, Int.ofNat 8928, Int.negSucc 11739, Int.ofNat 12731, Int.negSucc 11950, Int.ofNat 9772, Int.negSucc 6743,
    Int.ofNat 3510, Int.negSucc 670, Int.negSucc 1375, Int.ofNat 2483, Int.negSucc 2731, Int.ofNat 2366, Int.negSucc 1711, Int.ofNat 1051,
    Int.negSucc 544, Int.ofNat 212, Int.negSucc 2, Int.negSucc 134, Int.ofNat 211, Int.negSucc 221, Int.ofNat 174, Int.negSucc 104,
    Int.ofNat 43, Int.negSucc 6, Int.negSucc 8, Int.ofNat 9, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7317, Int.negSucc 16293, Int.ofNat 15171, Int.negSucc 17407, Int.ofNat 16930, Int.negSucc 19779, Int.ofNat 19896, Int.negSucc 23061,
    Int.ofNat 23452, Int.negSucc 26392, Int.ofNat 26653, Int.negSucc 28732, Int.ofNat 28411, Int.negSucc 28963, Int.ofNat 27603, Int.negSucc 26129,
    Int.ofNat 23426, Int.negSucc 19867, Int.ofNat 15884, Int.negSucc 10844, Int.ofNat 6191, Int.negSucc 926, Int.negSucc 3266, Int.ofNat 7218,
    Int.negSucc 9688, Int.ofNat 11184, Int.negSucc 11218, Int.ofNat 10167, Int.negSucc 8174, Int.ofNat 5667, Int.negSucc 3053, Int.ofNat 727,
    Int.ofNat 1025, Int.negSucc 2073, Int.ofNat 2444, Int.negSucc 2289, Int.ofNat 1819, Int.negSucc 1246, Int.ofNat 729, Int.negSucc 339,
    Int.ofNat 79, Int.ofNat 83, Int.negSucc 176, Int.ofNat 210, Int.negSucc 193, Int.ofNat 140, Int.negSucc 78, Int.ofNat 29,
    Int.negSucc 1, Int.negSucc 8, Int.ofNat 8, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 12686, Int.ofNat 25653, Int.negSucc 25378, Int.ofNat 25671, Int.negSucc 25312, Int.ofNat 25538, Int.negSucc 24922, Int.ofNat 24901,
    Int.negSucc 23803, Int.ofNat 23293, Int.negSucc 21502, Int.ofNat 20264, Int.negSucc 17664, Int.ofNat 15556, Int.negSucc 12224, Int.ofNat 9317,
    Int.negSucc 5601, Int.ofNat 2276, Int.ofNat 1216, Int.negSucc 4272, Int.ofNat 6808, Int.negSucc 8798, Int.ofNat 9790, Int.negSucc 10156,
    Int.ofNat 9477, Int.negSucc 8269, Int.ofNat 6412, Int.negSucc 4373, Int.ofNat 2287, Int.negSucc 468, Int.negSucc 930, Int.ofNat 1810,
    Int.negSucc 2178, Int.ofNat 2124, Int.negSucc 1789, Int.ofNat 1321, Int.negSucc 848, Int.ofNat 451, Int.negSucc 159, Int.negSucc 31,
    Int.ofNat 142, Int.negSucc 192, Int.ofNat 194, Int.negSucc 159, Int.ofNat 107, Int.negSucc 55, Int.ofNat 18, Int.ofNat 1,
    Int.negSucc 8, Int.ofNat 7, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8043, Int.negSucc 14926, Int.ofNat 15727, Int.negSucc 14227, Int.ofNat 14619, Int.negSucc 12787, Int.ofNat 12695, Int.negSucc 10547,
    Int.ofNat 9894, Int.negSucc 7498, Int.ofNat 6252, Int.negSucc 3752, Int.ofNat 1992, Int.ofNat 377, Int.negSucc 2410, Int.ofNat 4347,
    Int.negSucc 6242, Int.ofNat 7438, Int.negSucc 8704, Int.ofNat 8945, Int.negSucc 9197, Int.ofNat 8466, Int.negSucc 7644, Int.ofNat 6191,
    Int.negSucc 4662, Int.ofNat 2975, Int.negSucc 1391, Int.ofNat 32, Int.ofNat 1011, Int.negSucc 1669, Int.ofNat 1958, Int.negSucc 1929,
    Int.ofNat 1673, Int.negSucc 1295, Int.ofNat 886, Int.negSucc 516, Int.ofNat 223, Int.negSucc 17, Int.negSucc 109, Int.ofNat 171,
    Int.negSucc 186, Int.ofNat 166, Int.negSucc 125, Int.ofNat 77, Int.negSucc 36, Int.ofNat 9, Int.ofNat 3, Int.negSucc 7,
    Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1099, Int.ofNat 1088, Int.negSucc 1884, Int.ofNat 467, Int.negSucc 957, Int.negSucc 723, Int.ofNat 516, Int.negSucc 2366,
    Int.ofNat 2404, Int.negSucc 4262, Int.ofNat 4478, Int.negSucc 6116, Int.ofNat 6405, Int.negSucc 7562, Int.ofNat 7774, Int.negSucc 8225,
    Int.ofNat 8189, Int.negSucc 7838, Int.ofNat 7414, Int.negSucc 6365, Int.ofNat 5530, Int.negSucc 4091, Int.ofNat 2998, Int.negSucc 1586,
    Int.ofNat 543, Int.ofNat 475, Int.negSucc 1150, Int.ofNat 1602, Int.negSucc 1773, Int.ofNat 1724, Int.negSucc 1509, Int.ofNat 1196,
    Int.negSucc 850, Int.ofNat 525, Int.negSucc 254, Int.ofNat 52, Int.ofNat 79, Int.negSucc 150, Int.ofNat 174, Int.negSucc 164,
    Int.ofNat 133, Int.negSucc 92, Int.ofNat 52, Int.negSucc 22, Int.ofNat 3, Int.ofNat 5, Int.negSucc 6, Int.ofNat 5,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2747, Int.ofNat 5595, Int.negSucc 5604, Int.ofNat 5818, Int.negSucc 5903, Int.ofNat 6205, Int.negSucc 6309, Int.ofNat 6641,
    Int.negSucc 6687, Int.ofNat 6965, Int.negSucc 6867, Int.ofNat 6988, Int.negSucc 6673, Int.ofNat 6540, Int.negSucc 5971, Int.ofNat 5529,
    Int.negSucc 4732, Int.ofNat 4002, Int.negSucc 3076, Int.ofNat 2177, Int.negSucc 1279, Int.ofNat 414, Int.ofNat 287, Int.negSucc 909,
    Int.ofNat 1292, Int.negSucc 1550, Int.ofNat 1593, Int.negSucc 1515, Int.ofNat 1312, Int.negSucc 1049, Int.ofNat 759, Int.negSucc 484,
    Int.ofNat 248, Int.negSucc 65, Int.negSucc 59, Int.ofNat 131, Int.negSucc 160, Int.ofNat 157, Int.negSucc 133, Int.ofNat 99,
    Int.negSucc 63, Int.ofNat 33, Int.negSucc 11, Int.negSucc 0, Int.ofNat 5, Int.negSucc 5, Int.ofNat 4, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2987, Int.negSucc 5379, Int.ofNat 5936, Int.negSucc 5309, Int.ofNat 5807, Int.negSucc 5145, Int.ofNat 5541, Int.negSucc 4843,
    Int.ofNat 5082, Int.negSucc 4356, Int.ofNat 4379, Int.negSucc 3649, Int.ofNat 3418, Int.negSucc 2722, Int.ofNat 2248, Int.negSucc 1635,
    Int.ofNat 995, Int.negSucc 507, Int.negSucc 154, Int.ofNat 486, Int.negSucc 1009, Int.ofNat 1171, Int.negSucc 1439, Int.ofNat 1433,
    Int.negSucc 1432, Int.ofNat 1284, Int.negSucc 1101, Int.ofNat 871, Int.negSucc 631, Int.ofNat 406, Int.negSucc 210, Int.ofNat 56,
    Int.ofNat 51, Int.negSucc 117, Int.ofNat 146, Int.negSucc 147, Int.ofNat 129, Int.negSucc 100, Int.ofNat 69, Int.negSucc 40,
    Int.ofNat 18, Int.negSucc 4, Int.negSucc 2, Int.ofNat 5, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1582, Int.ofNat 2639, Int.negSucc 3089, Int.ofNat 2491, Int.negSucc 2864, Int.ofNat 2197, Int.negSucc 2482, Int.ofNat 1765,
    Int.negSucc 1947, Int.ofNat 1217, Int.negSucc 1278, Int.ofNat 593, Int.negSucc 526, Int.negSucc 44, Int.ofNat 224, Int.negSucc 618,
    Int.ofNat 860, Int.negSucc 1045, Int.ofNat 1273, Int.negSucc 1263, Int.ofNat 1395, Int.negSucc 1246, Int.ofNat 1238, Int.negSucc 1021,
    Int.ofNat 891, Int.negSucc 669, Int.ofNat 490, Int.negSucc 306, Int.ofNat 153, Int.negSucc 31, Int.negSucc 55, Int.ofNat 109,
    Int.negSucc 133, Int.ofNat 135, Int.negSucc 120, Int.ofNat 96, Int.negSucc 69, Int.ofNat 44, Int.negSucc 23, Int.ofNat 9,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc4_p9 : List (List Int) := [
  [
    Int.ofNat 277, Int.negSucc 458, Int.ofNat 506, Int.negSucc 357, Int.ofNat 363, Int.negSucc 163, Int.ofNat 138, Int.ofNat 101,
    Int.negSucc 146, Int.ofNat 407, Int.negSucc 458, Int.ofNat 709, Int.negSucc 753, Int.ofNat 956, Int.negSucc 980, Int.ofNat 1102,
    Int.negSucc 1093, Int.ofNat 1114, Int.negSucc 1064, Int.ofNat 987, Int.negSucc 895, Int.ofNat 752, Int.negSucc 629, Int.ofNat 465,
    Int.negSucc 335, Int.ofNat 195, Int.negSucc 88, Int.negSucc 3, Int.ofNat 65, Int.negSucc 104, Int.ofNat 122, Int.negSucc 121,
    Int.ofNat 109, Int.negSucc 89, Int.ofNat 66, Int.negSucc 44, Int.ofNat 26, Int.negSucc 12, Int.ofNat 2, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 320, Int.negSucc 444, Int.ofNat 656, Int.negSucc 479, Int.ofNat 699, Int.negSucc 544, Int.ofNat 759, Int.negSucc 626,
    Int.ofNat 817, Int.negSucc 709, Int.ofNat 853, Int.negSucc 770, Int.ofNat 846, Int.negSucc 788, Int.ofNat 785, Int.negSucc 746,
    Int.ofNat 668, Int.negSucc 637, Int.ofNat 508, Int.negSucc 471, Int.ofNat 327, Int.negSucc 276, Int.ofNat 152, Int.negSucc 95,
    Int.ofNat 9, Int.ofNat 37, Int.negSucc 80, Int.ofNat 102, Int.negSucc 111, Int.ofNat 108, Int.negSucc 96, Int.ofNat 79,
    Int.negSucc 60, Int.ofNat 41, Int.negSucc 25, Int.ofNat 13, Int.negSucc 4, Int.negSucc 0, Int.ofNat 2, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 377, Int.ofNat 530, Int.negSucc 752, Int.ofNat 527, Int.negSucc 743, Int.ofNat 520, Int.negSucc 722, Int.ofNat 505,
    Int.negSucc 680, Int.ofNat 479, Int.negSucc 611, Int.ofNat 438, Int.negSucc 510, Int.ofNat 380, Int.negSucc 384, Int.ofNat 303,
    Int.negSucc 245, Int.ofNat 209, Int.negSucc 113, Int.ofNat 107, Int.negSucc 6, Int.ofNat 11, Int.ofNat 65, Int.negSucc 61,
    Int.ofNat 99, Int.negSucc 96, Int.ofNat 102, Int.negSucc 93, Int.ofNat 82, Int.negSucc 67, Int.ofNat 52, Int.negSucc 36,
    Int.ofNat 23, Int.negSucc 13, Int.ofNat 5, Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 231, Int.negSucc 348, Int.ofNat 457, Int.negSucc 335, Int.ofNat 437, Int.negSucc 309, Int.ofNat 402, Int.negSucc 270,
    Int.ofNat 350, Int.negSucc 222, Int.ofNat 281, Int.negSucc 166, Int.ofNat 198, Int.negSucc 107, Int.ofNat 109, Int.negSucc 49,
    Int.ofNat 23, Int.ofNat 3, Int.negSucc 45, Int.ofNat 46, Int.negSucc 88, Int.ofNat 75, Int.negSucc 102, Int.ofNat 85,
    Int.negSucc 92, Int.ofNat 76, Int.negSucc 69, Int.ofNat 55, Int.negSucc 42, Int.ofNat 30, Int.negSucc 20, Int.ofNat 11,
    Int.negSucc 5, Int.ofNat 1, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 92, Int.ofNat 174, Int.negSucc 180, Int.ofNat 164, Int.negSucc 166, Int.ofNat 143, Int.negSucc 143, Int.ofNat 114,
    Int.negSucc 111, Int.ofNat 78, Int.negSucc 74, Int.ofNat 38, Int.negSucc 34, Int.ofNat 0, Int.ofNat 5, Int.negSucc 33,
    Int.ofNat 40, Int.negSucc 58, Int.ofNat 63, Int.negSucc 70, Int.ofNat 73, Int.negSucc 70, Int.ofNat 68, Int.negSucc 59,
    Int.ofNat 52, Int.negSucc 42, Int.ofNat 33, Int.negSucc 23, Int.ofNat 15, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17, Int.negSucc 72, Int.ofNat 33, Int.negSucc 67, Int.ofNat 26, Int.negSucc 56, Int.ofNat 16, Int.negSucc 41,
    Int.ofNat 4, Int.negSucc 22, Int.negSucc 7, Int.negSucc 1, Int.negSucc 19, Int.ofNat 18, Int.negSucc 28, Int.ofNat 35,
    Int.negSucc 35, Int.ofNat 45, Int.negSucc 37, Int.ofNat 47, Int.negSucc 36, Int.ofNat 41, Int.negSucc 29, Int.ofNat 29,
    Int.negSucc 20, Int.ofNat 16, Int.negSucc 10, Int.ofNat 6, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7, Int.ofNat 25, Int.ofNat 15, Int.ofNat 23, Int.ofNat 17, Int.ofNat 19, Int.ofNat 19, Int.ofNat 14,
    Int.ofNat 21, Int.ofNat 6, Int.ofNat 23, Int.negSucc 2, Int.ofNat 22, Int.negSucc 11, Int.ofNat 20, Int.negSucc 18,
    Int.ofNat 17, Int.negSucc 22, Int.ofNat 14, Int.negSucc 22, Int.ofNat 10, Int.negSucc 17, Int.ofNat 7, Int.negSucc 10,
    Int.ofNat 4, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9, Int.negSucc 7, Int.negSucc 19, Int.negSucc 7, Int.negSucc 19, Int.negSucc 6, Int.negSucc 19, Int.negSucc 4,
    Int.negSucc 18, Int.negSucc 2, Int.negSucc 16, Int.ofNat 0, Int.negSucc 13, Int.ofNat 3, Int.negSucc 9, Int.ofNat 6,
    Int.negSucc 5, Int.ofNat 7, Int.negSucc 2, Int.ofNat 7, Int.negSucc 0, Int.ofNat 5, Int.ofNat 0, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_bxc4_M : List (List Int) := st_LHA_bxc4_p0 ++ st_LHA_bxc4_p1 ++ st_LHA_bxc4_p2 ++ st_LHA_bxc4_p3 ++ st_LHA_bxc4_p4 ++ st_LHA_bxc4_p5 ++ st_LHA_bxc4_p6 ++ st_LHA_bxc4_p7 ++ st_LHA_bxc4_p8 ++ st_LHA_bxc4_p9
def st_LHA_bxc4 : List (List Int) × Nat := (st_LHA_bxc4_M, 5253895343520546)
private theorem cert_LHA_bxc4_s0 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 0 (st_LHA_bxc4).1 5251303852634866 = true := by decide +kernel
private theorem cert_LHA_bxc4_s1 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 16 (st_LHA_bxc4).1 251187581799 = true := by decide +kernel
private theorem cert_LHA_bxc4_s2 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 32 (st_LHA_bxc4).1 1448127296 = true := by decide +kernel
private theorem cert_LHA_bxc4_s3 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 48 (st_LHA_bxc4).1 14845966 = true := by decide +kernel
private theorem cert_LHA_bxc4_s4 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 64 (st_LHA_bxc4).1 1297 = true := by decide +kernel
private theorem cert_LHA_bxc4_sj :
    bsCheckConv80Join (bsPrepBCx false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) st_LHA_bxc4 5251303852634866 251187581799 1448127296 14845966 1297 = true := by decide +kernel

theorem cert_LHA_bxc4 :
    bTube2DEq (fStageBCxChunk false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_bxc4 = true :=
  cert_fStageBCxChunk_split5 false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs st_LHA_bxc4
    5251303852634866 251187581799 1448127296 14845966 1297 cert_LHA_bxc4_s0 cert_LHA_bxc4_s1 cert_LHA_bxc4_s2 cert_LHA_bxc4_s3 cert_LHA_bxc4_s4 cert_LHA_bxc4_sj

end TruthMines.UnconditionalPrimeGaps

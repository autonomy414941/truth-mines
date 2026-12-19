import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_C2b0

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_ccc5_p0 : List (List Int) := [
  [
    Int.ofNat 55464886597, Int.negSucc 103133971936, Int.ofNat 82119299253, Int.negSucc 54034879611, Int.ofNat 26371361233, Int.negSucc 5214945980, Int.negSucc 6592647082, Int.ofNat 9727328783,
    Int.negSucc 7243469636, Int.ofNat 2799689356, Int.ofNat 847436728, Int.negSucc 2512839822, Int.ofNat 2386953633, Int.negSucc 1347411725, Int.ofNat 264849677, Int.ofNat 385873902,
    Int.negSucc 553616575, Int.ofNat 427721647, Int.negSucc 226040241, Int.ofNat 77794102, Int.negSucc 10133213, Int.negSucc 4553143, Int.ofNat 1258747, Int.ofNat 1438962,
    Int.negSucc 510310, Int.negSucc 1177756, Int.ofNat 1294189, Int.negSucc 482165, Int.negSucc 491728, Int.ofNat 608100, Int.negSucc 396554, Int.negSucc 5608,
    Int.ofNat 194107, Int.negSucc 136308, Int.ofNat 124389, Int.ofNat 73635, Int.negSucc 4903, Int.ofNat 75954, Int.negSucc 5768, Int.negSucc 45131,
    Int.negSucc 20887, Int.negSucc 70101, Int.negSucc 57700, Int.ofNat 5470, Int.negSucc 10550, Int.ofNat 40790, Int.ofNat 77487, Int.ofNat 16611,
    Int.ofNat 11203, Int.ofNat 6520, Int.negSucc 48468, Int.negSucc 61953, Int.ofNat 26456, Int.ofNat 79699, Int.negSucc 13284, Int.negSucc 119049,
    Int.negSucc 77754, Int.ofNat 53275, Int.ofNat 115278, Int.ofNat 74246, Int.ofNat 5964, Int.negSucc 45965, Int.negSucc 72363, Int.negSucc 54403,
    Int.negSucc 110, Int.ofNat 44203, Int.ofNat 46043, Int.ofNat 17571, Int.negSucc 8987, Int.negSucc 17461, Int.negSucc 12311, Int.negSucc 4153,
    Int.ofNat 684, Int.ofNat 1981, Int.ofNat 1572, Int.ofNat 839, Int.ofNat 360, Int.ofNat 124, Int.ofNat 37, Int.ofNat 9
],
  [
    Int.ofNat 45812972733, Int.negSucc 86389383833, Int.ofNat 72061353576, Int.negSucc 52281279698, Int.ofNat 31655496665, Int.negSucc 14239082082, Int.ofNat 2407390488, Int.ofNat 3501755031,
    Int.negSucc 4769126930, Int.ofNat 3423065626, Int.negSucc 1355396147, Int.negSucc 228760193, Int.ofNat 922248289, Int.negSucc 888097126, Int.ofNat 515488691, Int.negSucc 139384804,
    Int.negSucc 77995225, Int.ofNat 133556594, Int.negSucc 98536355, Int.ofNat 45864919, Int.negSucc 11725086, Int.ofNat 205842, Int.ofNat 213312, Int.ofNat 676516,
    Int.ofNat 234718, Int.negSucc 1857572, Int.ofNat 1905079, Int.negSucc 952062, Int.negSucc 660639, Int.ofNat 1080884, Int.negSucc 906104, Int.ofNat 119025,
    Int.ofNat 385726, Int.negSucc 340333, Int.ofNat 284033, Int.ofNat 167210, Int.negSucc 36429, Int.ofNat 146733, Int.ofNat 11671, Int.negSucc 102297,
    Int.negSucc 54727, Int.negSucc 119153, Int.negSucc 124690, Int.ofNat 5254, Int.negSucc 8212, Int.ofNat 75254, Int.ofNat 154557, Int.ofNat 35730,
    Int.ofNat 20394, Int.ofNat 12742, Int.negSucc 98939, Int.negSucc 120474, Int.ofNat 52784, Int.ofNat 157218, Int.negSucc 24474, Int.negSucc 241486,
    Int.negSucc 154622, Int.ofNat 111627, Int.ofNat 227811, Int.ofNat 147540, Int.ofNat 13246, Int.negSucc 94570, Int.negSucc 144708, Int.negSucc 107018,
    Int.negSucc 465, Int.ofNat 88863, Int.ofNat 92357, Int.ofNat 34294, Int.negSucc 18109, Int.negSucc 34834, Int.negSucc 24684, Int.negSucc 8121,
    Int.ofNat 1389, Int.ofNat 3954, Int.ofNat 3160, Int.ofNat 1653, Int.ofNat 726, Int.ofNat 242, Int.ofNat 76, Int.ofNat 18
],
  [
    Int.negSucc 66693902509, Int.ofNat 122464766225, Int.negSucc 93296869046, Int.ofNat 55139003232, Int.negSucc 19035402651, Int.negSucc 6453304640, Int.ofNat 17964141793, Int.negSucc 17478762660,
    Int.ofNat 10271031676, Int.negSucc 2003629981, Int.negSucc 3538588705, Int.ofNat 5244913225, Int.negSucc 4078155957, Int.ofNat 1807554859, Int.ofNat 116193644, Int.negSucc 1066886233,
    Int.ofNat 1147282169, Int.negSucc 787356104, Int.ofNat 380861201, Int.negSucc 117719664, Int.ofNat 9792906, Int.ofNat 10180410, Int.negSucc 3615237, Int.negSucc 1497094,
    Int.ofNat 1861630, Int.negSucc 1415984, Int.ofNat 1092855, Int.negSucc 901170, Int.negSucc 265120, Int.ofNat 881500, Int.negSucc 1019490, Int.ofNat 283549,
    Int.ofNat 367966, Int.negSucc 411971, Int.ofNat 325953, Int.ofNat 192160, Int.negSucc 73103, Int.ofNat 143465, Int.ofNat 37247, Int.negSucc 121405,
    Int.negSucc 64504, Int.negSucc 100618, Int.negSucc 130689, Int.ofNat 791, Int.ofNat 1808, Int.ofNat 76693, Int.ofNat 149543, Int.ofNat 35952,
    Int.ofNat 23355, Int.ofNat 6117, Int.negSucc 101012, Int.negSucc 113572, Int.ofNat 52418, Int.ofNat 156172, Int.negSucc 26208, Int.negSucc 246779,
    Int.negSucc 149841, Int.ofNat 119059, Int.ofNat 226662, Int.ofNat 144570, Int.ofNat 10744, Int.negSucc 96488, Int.negSucc 144757, Int.negSucc 105841,
    Int.ofNat 2300, Int.ofNat 90089, Int.ofNat 91087, Int.ofNat 33568, Int.negSucc 18928, Int.negSucc 35170, Int.negSucc 24078, Int.negSucc 8032,
    Int.ofNat 1552, Int.ofNat 4014, Int.ofNat 3077, Int.ofNat 1675, Int.ofNat 685, Int.ofNat 249, Int.ofNat 69, Int.ofNat 19
],
  [
    Int.negSucc 108876966377, Int.ofNat 203975325554, Int.negSucc 166611472789, Int.ofNat 116008210854, Int.negSucc 64921974270, Int.ofNat 24004782010, Int.ofNat 1310499474, Int.negSucc 11425485291,
    Int.ofNat 10887916311, Int.negSucc 5587493700, Int.ofNat 275683751, Int.ofNat 2658415382, Int.negSucc 3036942917, Int.ofNat 1917783310, Int.negSucc 524621179, Int.negSucc 396252502,
    Int.ofNat 692134037, Int.negSucc 573442518, Int.ofNat 324897707, Int.negSucc 126139429, Int.ofNat 26191588, Int.ofNat 3425114, Int.negSucc 3991183, Int.ofNat 106561,
    Int.ofNat 1466798, Int.negSucc 1813750, Int.ofNat 1389895, Int.negSucc 894748, Int.negSucc 344272, Int.ofNat 879543, Int.negSucc 972335, Int.ofNat 287543,
    Int.ofNat 327886, Int.negSucc 381356, Int.ofNat 343529, Int.ofNat 157375, Int.negSucc 61402, Int.ofNat 157169, Int.ofNat 8293, Int.negSucc 114376,
    Int.negSucc 57196, Int.negSucc 116288, Int.negSucc 119640, Int.ofNat 5137, Int.negSucc 286, Int.ofNat 84084, Int.ofNat 147529, Int.ofNat 33846,
    Int.ofNat 20263, Int.ofNat 3228, Int.negSucc 101567, Int.negSucc 113784, Int.ofNat 61598, Int.ofNat 155093, Int.negSucc 39425, Int.negSucc 246068,
    Int.negSucc 141840, Int.ofNat 125122, Int.ofNat 229429, Int.ofNat 138831, Int.ofNat 5292, Int.negSucc 98260, Int.negSucc 146101, Int.negSucc 102583,
    Int.ofNat 6700, Int.ofNat 90925, Int.ofNat 90438, Int.ofNat 31556, Int.negSucc 20478, Int.negSucc 34961, Int.negSucc 23729, Int.negSucc 7570,
    Int.ofNat 1803, Int.ofNat 3987, Int.ofNat 3071, Int.ofNat 1617, Int.ofNat 670, Int.ofNat 236, Int.ofNat 66, Int.ofNat 18
],
  [
    Int.negSucc 50337202712, Int.ofNat 98921320921, Int.negSucc 93414605044, Int.ofNat 83702056080, Int.negSucc 69792545080, Int.ofNat 52728814053, Int.negSucc 34639103230, Int.ofNat 18169523539,
    Int.negSucc 5575412582, Int.negSucc 2045181525, Int.ofNat 5001997090, Int.negSucc 4669295413, Int.ofNat 2795316528, Int.negSucc 828636797, Int.negSucc 444308351, Int.ofNat 892235175,
    Int.negSucc 777948374, Int.ofNat 457368855, Int.negSucc 177284928, Int.ofNat 26576582, Int.ofNat 17615384, Int.negSucc 12246074, Int.ofNat 267770, Int.ofNat 3237421,
    Int.negSucc 662165, Int.negSucc 2327676, Int.ofNat 2433829, Int.negSucc 1127977, Int.negSucc 632674, Int.ofNat 1047836, Int.negSucc 887995, Int.ofNat 208913,
    Int.ofNat 283434, Int.negSucc 285417, Int.ofNat 329043, Int.ofNat 97675, Int.negSucc 10819, Int.ofNat 155288, Int.negSucc 31549, Int.negSucc 98357,
    Int.negSucc 50892, Int.negSucc 134675, Int.negSucc 110883, Int.ofNat 19819, Int.negSucc 6385, Int.ofNat 89571, Int.ofNat 153462, Int.ofNat 22869,
    Int.ofNat 18017, Int.ofNat 3119, Int.negSucc 108007, Int.negSucc 108995, Int.ofNat 72376, Int.ofNat 151001, Int.negSucc 53827, Int.negSucc 247639,
    Int.negSucc 129038, Int.ofNat 134139, Int.ofNat 229878, Int.ofNat 134140, Int.negSucc 3203, Int.negSucc 103245, Int.negSucc 144326, Int.negSucc 98890,
    Int.ofNat 11140, Int.ofNat 94095, Int.ofNat 88559, Int.ofNat 28240, Int.negSucc 21678, Int.negSucc 35194, Int.negSucc 23112, Int.negSucc 6795,
    Int.ofNat 1972, Int.ofNat 4049, Int.ofNat 3020, Int.ofNat 1544, Int.ofNat 653, Int.ofNat 214, Int.ofNat 65, Int.ofNat 15
],
  [
    Int.ofNat 62720095302, Int.negSucc 112266379469, Int.ofNat 77253629721, Int.negSucc 31989558332, Int.negSucc 9702554501, Int.ofNat 37150484127, Int.negSucc 46295123028, Int.ofNat 39938004782,
    Int.negSucc 25173129745, Int.ofNat 9668361043, Int.ofNat 1332944275, Int.negSucc 6163182156, Int.ofNat 6062990804, Int.negSucc 3549738621, Int.ofNat 878267047, Int.ofNat 761782814,
    Int.negSucc 1233205370, Int.ofNat 981961431, Int.negSucc 527369347, Int.ofNat 182813309, Int.negSucc 21925248, Int.negSucc 14093065, Int.ofNat 5454159, Int.ofNat 2856912,
    Int.negSucc 2091549, Int.negSucc 1776665, Int.ofNat 2791665, Int.negSucc 1549575, Int.negSucc 519794, Int.ofNat 1120667, Int.negSucc 947677, Int.ofNat 244071,
    Int.ofNat 264887, Int.negSucc 261795, Int.ofNat 338494, Int.ofNat 65370, Int.ofNat 11211, Int.ofNat 150359, Int.negSucc 57948, Int.negSucc 86625,
    Int.negSucc 56035, Int.negSucc 142133, Int.negSucc 98552, Int.ofNat 23828, Int.negSucc 1838, Int.ofNat 96161, Int.ofNat 151730, Int.ofNat 17320,
    Int.ofNat 13545, Int.negSucc 880, Int.negSucc 112658, Int.negSucc 102722, Int.ofNat 85447, Int.ofNat 144543, Int.negSucc 71605, Int.negSucc 248614,
    Int.negSucc 113738, Int.ofNat 147620, Int.ofNat 229810, Int.ofNat 124770, Int.negSucc 11678, Int.negSucc 108410, Int.negSucc 144319, Int.negSucc 92663,
    Int.ofNat 17633, Int.ofNat 96370, Int.ofNat 86644, Int.ofNat 24279, Int.negSucc 23746, Int.negSucc 35000, Int.negSucc 22369, Int.negSucc 5917,
    Int.ofNat 2290, Int.ofNat 4043, Int.ofNat 2979, Int.ofNat 1447, Int.ofNat 629, Int.ofNat 191, Int.ofNat 62, Int.ofNat 12
],
  [
    Int.ofNat 121754562708, Int.negSucc 230033726735, Int.ofNat 192888668162, Int.negSucc 140823027399, Int.ofNat 85215114116, Int.negSucc 36604265640, Int.ofNat 1890043987, Int.ofNat 16894580746,
    Int.negSucc 22041055661, Int.ofNat 18376869370, Int.negSucc 11123670378, Int.ofNat 4251190879, Int.ofNat 232446063, Int.negSucc 2080507379, Int.ofNat 2086900844, Int.negSucc 1297337641,
    Int.ofNat 489766681, Int.negSucc 5335600, Int.negSucc 151990258, Int.ofNat 126821892, Int.negSucc 56610485, Int.ofNat 10522435, Int.ofNat 3420220, Int.negSucc 2036513,
    Int.negSucc 425238, Int.negSucc 412283, Int.ofNat 1650149, Int.negSucc 1807246, Int.ofNat 232390, Int.ofNat 845614, Int.negSucc 1164244, Int.ofNat 521755,
    Int.ofNat 220435, Int.negSucc 343659, Int.ofNat 397262, Int.ofNat 79709, Int.negSucc 19226, Int.ofNat 130760, Int.negSucc 35106, Int.negSucc 102026,
    Int.negSucc 79860, Int.negSucc 115839, Int.negSucc 97406, Int.ofNat 18789, Int.ofNat 17067, Int.ofNat 102035, Int.ofNat 142454, Int.ofNat 12166,
    Int.ofNat 15264, Int.negSucc 12915, Int.negSucc 119375, Int.negSucc 85137, Int.ofNat 93217, Int.ofNat 134253, Int.negSucc 85695, Int.negSucc 254172,
    Int.negSucc 94469, Int.ofNat 167436, Int.ofNat 225605, Int.ofNat 113049, Int.negSucc 21059, Int.negSucc 114802, Int.negSucc 143019, Int.negSucc 85749,
    Int.ofNat 25750, Int.ofNat 99450, Int.ofNat 82865, Int.ofNat 20132, Int.negSucc 25988, Int.negSucc 35193, Int.negSucc 20902, Int.negSucc 5133,
    Int.ofNat 2668, Int.ofNat 4114, Int.ofNat 2818, Int.ofNat 1407, Int.ofNat 559, Int.ofNat 183, Int.ofNat 51, Int.ofNat 12
],
  [
    Int.ofNat 63441300135, Int.negSucc 128176904656, Int.ofNat 130090780399, Int.negSucc 127907037830, Int.ofNat 117029053008, Int.negSucc 95844533851, Int.ofNat 66965534061, Int.negSucc 36221186133,
    Int.ofNat 10085064541, Int.ofNat 7003736497, Int.negSucc 14073727924, Int.ofNat 13317206137, Int.negSucc 8516551811, Int.ofNat 3221544487, Int.ofNat 438622580, Int.negSucc 1956641769,
    Int.ofNat 1912185197, Int.negSucc 1206282465, Int.ofNat 515381689, Int.negSucc 112769376, Int.negSucc 25256028, Int.ofNat 30483235, Int.negSucc 7571878, Int.negSucc 3104613,
    Int.ofNat 2296952, Int.negSucc 490910, Int.ofNat 580206, Int.negSucc 1509857, Int.ofNat 750641, Int.ofNat 394273, Int.negSucc 1168475, Int.ofNat 782882,
    Int.ofNat 79700, Int.negSucc 369688, Int.ofNat 483482, Int.ofNat 47008, Int.negSucc 48507, Int.ofNat 145555, Int.negSucc 45178, Int.negSucc 117786,
    Int.negSucc 80581, Int.negSucc 109914, Int.negSucc 88528, Int.ofNat 20022, Int.ofNat 30697, Int.ofNat 111890, Int.ofNat 128761, Int.ofNat 10546,
    Int.ofNat 12435, Int.negSucc 28125, Int.negSucc 118467, Int.negSucc 72148, Int.ofNat 104473, Int.ofNat 124669, Int.negSucc 110297, Int.negSucc 253101,
    Int.negSucc 69373, Int.ofNat 184781, Int.ofNat 222926, Int.ofNat 97234, Int.negSucc 32857, Int.negSucc 118984, Int.negSucc 143160, Int.negSucc 76716,
    Int.ofNat 36470, Int.ofNat 100655, Int.ofNat 78928, Int.ofNat 15522, Int.negSucc 29147, Int.negSucc 34615, Int.negSucc 19395, Int.negSucc 4266,
    Int.ofNat 3195, Int.ofNat 4059, Int.ofNat 2695, Int.ofNat 1328, Int.ofNat 493, Int.ofNat 172, Int.ofNat 40, Int.ofNat 12
]
]

private def st_LHA_ccc5_p1 : List (List Int) := [
  [
    Int.negSucc 47814210073, Int.ofNat 82194621736, Int.negSucc 46585668434, Int.ofNat 891302695, Int.ofNat 40397898896, Int.negSucc 66003718816, Int.ofNat 71571574503, Int.negSucc 60083754920,
    Int.ofNat 39295799246, Int.negSucc 17823082668, Int.ofNat 1832334270, Int.ofNat 6414171138, Int.negSucc 8040044050, Int.ofNat 5882033048, Int.negSucc 2745373617, Int.ofNat 368068112,
    Int.ofNat 741546528, Int.negSucc 877198476, Int.ofNat 577873049, Int.negSucc 248866531, Int.ofNat 55156502, Int.ofNat 10699207, Int.negSucc 13652070, Int.ofNat 3516119,
    Int.ofNat 1313702, Int.negSucc 1933246, Int.ofNat 1329136, Int.negSucc 1303456, Int.ofNat 531330, Int.ofNat 253962, Int.negSucc 926383, Int.ofNat 790117,
    Int.negSucc 97173, Int.negSucc 220072, Int.ofNat 497637, Int.negSucc 59374, Int.ofNat 13692, Int.ofNat 141729, Int.negSucc 97991, Int.negSucc 99822,
    Int.negSucc 78344, Int.negSucc 121289, Int.negSucc 73745, Int.ofNat 35976, Int.ofNat 34319, Int.ofNat 117720, Int.ofNat 127238, Int.negSucc 2785,
    Int.ofNat 6467, Int.negSucc 34275, Int.negSucc 123363, Int.negSucc 55882, Int.ofNat 119621, Int.ofNat 106781, Int.negSucc 136604, Int.negSucc 246990,
    Int.negSucc 39280, Int.ofNat 201427, Int.ofNat 216199, Int.ofNat 82270, Int.negSucc 46948, Int.negSucc 126254, Int.negSucc 138634, Int.negSucc 65967,
    Int.ofNat 45642, Int.ofNat 103536, Int.ofNat 73797, Int.ofNat 9041, Int.negSucc 31283, Int.negSucc 34099, Int.negSucc 17850, Int.negSucc 2957,
    Int.ofNat 3504, Int.ofNat 4047, Int.ofNat 2561, Int.ofNat 1205, Int.ofNat 450, Int.ofNat 144, Int.ofNat 36, Int.ofNat 9
],
  [
    Int.negSucc 106826207898, Int.ofNat 203121436698, Int.negSucc 173498877592, Int.ofNat 130286528316, Int.negSucc 81331538489, Int.ofNat 35058435645, Int.ofNat 1499280112, Int.negSucc 24303043852,
    Int.ofNat 33018843531, Int.negSucc 30568370962, Int.ofNat 21728244870, Int.negSucc 11356167178, Int.ofNat 2956875008, Int.ofNat 1946997313, Int.negSucc 3573961629, Int.ofNat 3111386312,
    Int.negSucc 1872825865, Int.ofNat 758470445, Int.negSucc 115722158, Int.negSucc 102938854, Int.ofNat 96572092, Int.negSucc 35024971, Int.negSucc 3120193, Int.ofNat 9795898,
    Int.negSucc 3514683, Int.negSucc 2107673, Int.ofNat 2873848, Int.negSucc 1764912, Int.ofNat 232015, Int.ofNat 388377, Int.negSucc 707321, Int.ofNat 657497,
    Int.negSucc 201548, Int.negSucc 23268, Int.ofNat 445830, Int.negSucc 159852, Int.ofNat 103095, Int.ofNat 121511, Int.negSucc 164219, Int.negSucc 65918,
    Int.negSucc 74809, Int.negSucc 142818, Int.negSucc 48106, Int.ofNat 53309, Int.ofNat 34324, Int.ofNat 125312, Int.ofNat 122837, Int.negSucc 15722,
    Int.negSucc 2329, Int.negSucc 41154, Int.negSucc 123622, Int.negSucc 39968, Int.ofNat 135181, Int.ofNat 85445, Int.negSucc 167772, Int.negSucc 233731,
    Int.negSucc 3809, Int.ofNat 215490, Int.ofNat 207684, Int.ofNat 64160, Int.negSucc 62702, Int.negSucc 131826, Int.negSucc 133347, Int.negSucc 53346,
    Int.ofNat 56174, Int.ofNat 104906, Int.ofNat 67813, Int.ofNat 2034, Int.negSucc 33608, Int.negSucc 32937, Int.negSucc 16239, Int.negSucc 1522,
    Int.ofNat 3819, Int.ofNat 3943, Int.ofNat 2456, Int.ofNat 1038, Int.ofNat 425, Int.ofNat 107, Int.ofNat 36, Int.ofNat 5
],
  [
    Int.negSucc 67821907444, Int.ofNat 138236955081, Int.negSucc 143343461592, Int.ofNat 144488528932, Int.negSucc 135127263273, Int.ofNat 112442346345, Int.negSucc 79110795870, Int.ofNat 42202445770,
    Int.negSucc 9984559129, Int.negSucc 11538452465, Int.ofNat 20630606490, Int.negSucc 19646652229, Int.ofNat 13188476029, Int.negSucc 5807141699, Int.ofNat 409352831, Int.ofNat 2145321399,
    Int.negSucc 2467167482, Int.ofNat 1703366013, Int.negSucc 799377836, Int.ofNat 209504706, Int.ofNat 26100833, Int.negSucc 53479315, Int.ofNat 18952017, Int.ofNat 4492652,
    Int.negSucc 6932740, Int.ofNat 806936, Int.ofNat 2717233, Int.negSucc 2706638, Int.ofNat 810833, Int.ofNat 366870, Int.negSucc 796837, Int.ofNat 708150,
    Int.negSucc 221123, Int.ofNat 50871, Int.ofNat 382526, Int.negSucc 177475, Int.ofNat 159896, Int.ofNat 48112, Int.negSucc 170467, Int.negSucc 36233,
    Int.negSucc 112515, Int.negSucc 123769, Int.negSucc 23047, Int.ofNat 50556, Int.ofNat 51170, Int.ofNat 131459, Int.ofNat 108898, Int.negSucc 28903,
    Int.negSucc 5659, Int.negSucc 51584, Int.negSucc 126941, Int.negSucc 11061, Int.ofNat 144223, Int.ofNat 52362, Int.negSucc 189447, Int.negSucc 217955,
    Int.ofNat 32507, Int.ofNat 233622, Int.ofNat 192080, Int.ofNat 42447, Int.negSucc 76617, Int.negSucc 137931, Int.negSucc 125556, Int.negSucc 38764,
    Int.ofNat 66489, Int.ofNat 105967, Int.ofNat 59825, Int.negSucc 5255, Int.negSucc 35310, Int.negSucc 31879, Int.negSucc 14026, Int.negSucc 186,
    Int.ofNat 4049, Int.ofNat 3896, Int.ofNat 2238, Int.ofNat 924, Int.ofNat 367, Int.ofNat 85, Int.ofNat 31, Int.ofNat 2
],
  [
    Int.ofNat 24034073301, Int.negSucc 37192074909, Int.ofNat 8318680269, Int.ofNat 28797247863, Int.negSucc 62231404697, Int.ofNat 82333203328, Int.negSucc 84881762811, Int.ofNat 71798887793,
    Int.negSucc 49439987709, Int.ofNat 25545284268, Int.negSucc 6312333763, Int.negSucc 5260979498, Int.ofNat 9421454417, Int.negSucc 8499136048, Int.ofNat 5366665633, Int.negSucc 2245715523,
    Int.ofNat 225256674, Int.ofNat 591852258, Int.negSucc 622680997, Int.ofNat 358278657, Int.negSucc 114423261, Int.negSucc 4952505, Int.ofNat 26344235, Int.negSucc 10842969,
    Int.negSucc 2646986, Int.ofNat 3987452, Int.negSucc 181739, Int.negSucc 2681394, Int.ofNat 2098475, Int.negSucc 355351, Int.negSucc 875539, Int.ofNat 1033491,
    Int.negSucc 322509, Int.ofNat 7291, Int.ofNat 397860, Int.negSucc 141510, Int.ofNat 114836, Int.ofNat 2654, Int.negSucc 131062, Int.negSucc 57593,
    Int.negSucc 137121, Int.negSucc 82546, Int.negSucc 9339, Int.ofNat 41752, Int.ofNat 78495, Int.ofNat 137963, Int.ofNat 76587, Int.negSucc 29352,
    Int.negSucc 6714, Int.negSucc 77071, Int.negSucc 114283, Int.ofNat 19711, Int.ofNat 140970, Int.ofNat 21673, Int.negSucc 211815, Int.negSucc 196734,
    Int.ofNat 75081, Int.ofNat 247116, Int.ofNat 173398, Int.ofNat 16233, Int.negSucc 91130, Int.negSucc 138409, Int.negSucc 118661, Int.negSucc 23250,
    Int.ofNat 80082, Int.ofNat 103117, Int.ofNat 50290, Int.negSucc 11169, Int.negSucc 37881, Int.negSucc 30007, Int.negSucc 11302, Int.ofNat 705,
    Int.ofNat 4481, Int.ofNat 3718, Int.ofNat 1986, Int.ofNat 848, Int.ofNat 280, Int.ofNat 81, Int.ofNat 18, Int.ofNat 3
],
  [
    Int.ofNat 78324119694, Int.negSucc 150130869583, Int.ofNat 131081114356, Int.negSucc 101285947984, Int.ofNat 64343097857, Int.negSucc 25710510977, Int.negSucc 8226562097, Int.ofNat 31939041968,
    Int.negSucc 42582576717, Int.ofNat 40920016335, Int.negSucc 30809094065, Int.ofNat 17520655620, Int.negSucc 5726646148, Int.negSucc 1899695162, Int.ofNat 4987637619, Int.negSucc 4792212296,
    Int.ofNat 3108907047, Int.negSucc 1371429812, Int.ofNat 268881389, Int.ofNat 156413960, Int.negSucc 176128972, Int.ofNat 73224297, Int.negSucc 181199, Int.negSucc 16739671,
    Int.ofNat 6402051, Int.ofNat 2296461, Int.negSucc 2581146, Int.negSucc 1066235, Int.ofNat 2461279, Int.negSucc 1308886, Int.negSucc 425335, Int.ofNat 1198545,
    Int.negSucc 590118, Int.ofNat 118949, Int.ofNat 417966, Int.negSucc 201147, Int.ofNat 119467, Int.negSucc 22716, Int.negSucc 133058, Int.negSucc 61110,
    Int.negSucc 148409, Int.negSucc 50933, Int.ofNat 3470, Int.ofNat 42862, Int.ofNat 103764, Int.ofNat 132028, Int.ofNat 52832, Int.negSucc 32489,
    Int.negSucc 17135, Int.negSucc 91059, Int.negSucc 100220, Int.ofNat 48665, Int.ofNat 137234, Int.negSucc 19243, Int.negSucc 229847, Int.negSucc 163232,
    Int.ofNat 118223, Int.ofNat 255287, Int.ofNat 148169, Int.negSucc 10302, Int.negSucc 103278, Int.negSucc 140152, Int.negSucc 107800, Int.negSucc 4305,
    Int.ofNat 90379, Int.ofNat 99256, Int.ofNat 40299, Int.negSucc 18334, Int.negSucc 39143, Int.negSucc 27629, Int.negSucc 8729, Int.ofNat 1801,
    Int.ofNat 4701, Int.ofNat 3511, Int.ofNat 1737, Int.ofNat 751, Int.ofNat 207, Int.ofNat 74, Int.ofNat 9, Int.ofNat 4
],
  [
    Int.ofNat 58921947026, Int.negSucc 120477749232, Int.ofNat 125868028535, Int.negSucc 127888325286, Int.ofNat 120237598140, Int.negSucc 99992167367, Int.ofNat 69371073687, Int.negSucc 34863000127,
    Int.ofNat 4347576588, Int.ofNat 16190290792, Int.negSucc 24714947237, Int.ofNat 23197723777, Int.negSucc 16004711085, Int.ofNat 7704715242, Int.negSucc 1398217247, Int.negSucc 1840737520,
    Int.ofNat 2524749895, Int.negSucc 1845662439, Int.ofNat 879336490, Int.negSucc 204385289, Int.negSucc 73999803, Int.ofNat 98395304, Int.negSucc 41982583, Int.ofNat 149053,
    Int.ofNat 8852474, Int.negSucc 3363829, Int.negSucc 1179367, Int.ofNat 473799, Int.ofNat 1349306, Int.negSucc 1615028, Int.ofNat 428607, Int.ofNat 853924,
    Int.negSucc 802183, Int.ofNat 446311, Int.ofNat 298142, Int.negSucc 299055, Int.ofNat 198555, Int.negSucc 57543, Int.negSucc 170673, Int.negSucc 47786,
    Int.negSucc 132263, Int.negSucc 43496, Int.ofNat 16602, Int.ofNat 65687, Int.ofNat 112256, Int.ofNat 118960, Int.ofNat 37164, Int.negSucc 39562,
    Int.negSucc 31936, Int.negSucc 99304, Int.negSucc 77708, Int.ofNat 72149, Int.ofNat 125139, Int.negSucc 59506, Int.negSucc 245635, Int.negSucc 119147,
    Int.ofNat 165753, Int.ofNat 250832, Int.ofNat 118583, Int.negSucc 34007, Int.negSucc 117373, Int.negSucc 139132, Int.negSucc 92150, Int.ofNat 14643,
    Int.ofNat 99170, Int.ofNat 93571, Int.ofNat 29177, Int.negSucc 25486, Int.negSucc 39488, Int.negSucc 24548, Int.negSucc 6391, Int.ofNat 3009,
    Int.ofNat 4761, Int.ofNat 3202, Int.ofNat 1564, Int.ofNat 589, Int.ofNat 181, Int.ofNat 48, Int.ofNat 9, Int.ofNat 2
],
  [
    Int.negSucc 1943428858, Int.negSucc 3535103129, Int.ofNat 23229884737, Int.negSucc 48437791168, Int.ofNat 70698784043, Int.negSucc 82869801921, Int.ofNat 81500696402, Int.negSucc 67680673656,
    Int.ofNat 46158540281, Int.negSucc 23237252821, Int.ofNat 4421581557, Int.ofNat 7237219690, Int.negSucc 11561273241, Int.ofNat 10523985184, Int.negSucc 6927448084, Int.ofNat 3174456379,
    Int.negSucc 597729757, Int.negSucc 552053013, Int.ofNat 692270796, Int.negSucc 406206507, Int.ofNat 109828704, Int.ofNat 37693571, Int.negSucc 57614638, Int.ofNat 27062174,
    Int.negSucc 1664886, Int.negSucc 5513983, Int.ofNat 2544078, Int.negSucc 37692, Int.ofNat 173635, Int.negSucc 1054444, Int.ofNat 959716, Int.ofNat 220956,
    Int.negSucc 700689, Int.ofNat 745481, Int.ofNat 33606, Int.negSucc 321300, Int.ofNat 314703, Int.negSucc 152190, Int.negSucc 204350, Int.ofNat 11738,
    Int.negSucc 142923, Int.negSucc 40833, Int.ofNat 55511, Int.ofNat 74301, Int.ofNat 114239, Int.ofNat 108215, Int.ofNat 20264, Int.negSucc 50409,
    Int.negSucc 47842, Int.negSucc 95978, Int.negSucc 56785, Int.ofNat 92445, Int.ofNat 110854, Int.negSucc 110488, Int.negSucc 249130, Int.negSucc 59969,
    Int.ofNat 204291, Int.ofNat 239124, Int.ofNat 86169, Int.negSucc 60134, Int.negSucc 127611, Int.negSucc 135221, Int.negSucc 74080, Int.ofNat 35250,
    Int.ofNat 104973, Int.ofNat 85743, Int.ofNat 17358, Int.negSucc 32465, Int.negSucc 38434, Int.negSucc 21239, Int.negSucc 4022, Int.ofNat 4141,
    Int.ofNat 4603, Int.ofNat 2924, Int.ofNat 1346, Int.ofNat 452, Int.ofNat 154, Int.ofNat 26, Int.ofNat 9, Int.ofNat 0
],
  [
    Int.negSucc 52904051944, Int.ofNat 101868812318, Int.negSucc 89737394038, Int.ofNat 69140410761, Int.negSucc 41295392045, Int.ofNat 9938174533, Int.ofNat 19095494152, Int.negSucc 39773184831,
    Int.ofNat 48290711007, Int.negSucc 44639301780, Int.ofNat 32452600088, Int.negSucc 17258435138, Int.ofNat 4144022627, Int.ofNat 3984496863, Int.negSucc 6842846727, Int.ofNat 6014654087,
    Int.negSucc 3663134023, Int.ofNat 1463071119, Int.negSucc 160312722, Int.negSucc 277189410, Int.ofNat 233404379, Int.negSucc 72691676, Int.negSucc 25075998, Int.ofNat 39743693,
    Int.negSucc 18767399, Int.ofNat 540557, Int.ofNat 4023237, Int.negSucc 2089230, Int.ofNat 405383, Int.negSucc 456315, Int.ofNat 871790, Int.negSucc 182595,
    Int.negSucc 374268, Int.ofNat 794893, Int.negSucc 244459, Int.negSucc 178763, Int.ofNat 331138, Int.negSucc 296358, Int.negSucc 123097, Int.ofNat 18220,
    Int.negSucc 178120, Int.ofNat 25503, Int.ofNat 60415, Int.ofNat 75534, Int.ofNat 133227, Int.ofNat 81515, Int.negSucc 21, Int.negSucc 58443,
    Int.negSucc 55874, Int.negSucc 95948, Int.negSucc 32131, Int.ofNat 119682, Int.ofNat 71360, Int.negSucc 157984, Int.negSucc 227955, Int.negSucc 4938,
    Int.ofNat 240191, Int.ofNat 221974, Int.ofNat 42854, Int.negSucc 80751, Int.negSucc 134360, Int.negSucc 130779, Int.negSucc 50098, Int.ofNat 54804,
    Int.ofNat 107015, Int.ofNat 76626, Int.ofNat 4349, Int.negSucc 38464, Int.negSucc 36022, Int.negSucc 17734, Int.negSucc 1726, Int.ofNat 5134,
    Int.ofNat 4277, Int.ofNat 2620, Int.ofNat 1149, Int.ofNat 302, Int.ofNat 149, Int.negSucc 3, Int.ofNat 15, Int.negSucc 3
]
]

private def st_LHA_ccc5_p2 : List (List Int) := [
  [
    Int.negSucc 43743053225, Int.ofNat 91201883446, Int.negSucc 99661696013, Int.ofNat 106237923208, Int.negSucc 103874240793, Int.ofNat 88795176728, Int.negSucc 62475158945, Int.ofNat 30971550348,
    Int.negSucc 2138120390, Int.negSucc 17712579822, Int.ofNat 26058899496, Int.negSucc 24444714188, Int.ofNat 17019396661, Int.negSucc 8353447962, Int.ofNat 1676145535, Int.ofNat 1813754328,
    Int.negSucc 2585290506, Int.ofNat 1874843519, Int.negSucc 840098342, Int.ofNat 123451383, Int.ofNat 149804817, Int.negSucc 139913017, Int.ofNat 46631480, Int.ofNat 15394947,
    Int.negSucc 27427364, Int.ofNat 14155708, Int.negSucc 1286385, Int.negSucc 3247441, Int.ofNat 2432321, Int.negSucc 834517, Int.ofNat 462221, Int.negSucc 127638,
    Int.ofNat 23808, Int.ofNat 491888, Int.negSucc 369843, Int.ofNat 91283, Int.ofNat 143873, Int.negSucc 345599, Int.negSucc 21444, Int.negSucc 15237,
    Int.negSucc 176991, Int.ofNat 66487, Int.ofNat 101096, Int.ofNat 45395, Int.ofNat 140924, Int.ofNat 84526, Int.negSucc 59783, Int.negSucc 41971,
    Int.negSucc 57553, Int.negSucc 110131, Int.ofNat 15909, Int.ofNat 123760, Int.ofNat 26040, Int.negSucc 191969, Int.negSucc 205589, Int.ofNat 68555,
    Int.ofNat 260134, Int.ofNat 188602, Int.ofNat 13499, Int.negSucc 112768, Int.negSucc 139679, Int.negSucc 106622, Int.negSucc 34986, Int.ofNat 70789,
    Int.ofNat 115389, Int.ofNat 58897, Int.negSucc 9955, Int.negSucc 38554, Int.negSucc 35465, Int.negSucc 13884, Int.ofNat 1801, Int.ofNat 4567,
    Int.ofNat 4424, Int.ofNat 2287, Int.ofNat 737, Int.ofNat 388, Int.ofNat 9, Int.ofNat 42, Int.negSucc 7, Int.ofNat 3
],
  [
    Int.ofNat 4857143466, Int.negSucc 6073784829, Int.negSucc 4162706174, Int.ofNat 18927070810, Int.negSucc 34877513487, Int.ofNat 47955760535, Int.negSucc 54483533208, Int.ofNat 52474349936,
    Int.negSucc 42497804592, Int.ofNat 27557899754, Int.negSucc 11927727545, Int.negSucc 511716550, Int.ofNat 7625439419, Int.negSucc 9458132069, Int.ofNat 7686710326, Int.negSucc 4527696592,
    Int.ofNat 1731055029, Int.negSucc 96420225, Int.negSucc 430579575, Int.ofNat 329082069, Int.negSucc 77010008, Int.negSucc 72200895, Int.ofNat 84870268, Int.negSucc 34768215,
    Int.negSucc 8495196, Int.ofNat 20195374, Int.negSucc 11807252, Int.ofNat 1119336, Int.ofNat 3348115, Int.negSucc 2488152, Int.ofNat 848824, Int.ofNat 228744,
    Int.negSucc 111909, Int.ofNat 252049, Int.negSucc 226906, Int.ofNat 149672, Int.negSucc 32347, Int.negSucc 336769, Int.ofNat 109055, Int.negSucc 110282,
    Int.negSucc 171211, Int.ofNat 199301, Int.ofNat 24704, Int.ofNat 55748, Int.ofNat 191275, Int.ofNat 630, Int.negSucc 60706, Int.negSucc 34191,
    Int.negSucc 81136, Int.negSucc 86807, Int.ofNat 43969, Int.ofNat 133583, Int.negSucc 38541, Int.negSucc 226595, Int.negSucc 138642, Int.ofNat 119460,
    Int.ofNat 274328, Int.ofNat 160107, Int.negSucc 47596, Int.negSucc 121559, Int.negSucc 127695, Int.negSucc 106671, Int.negSucc 4520, Int.ofNat 94677,
    Int.ofNat 102765, Int.ofNat 45502, Int.negSucc 18768, Int.negSucc 44484, Int.negSucc 30334, Int.negSucc 9026, Int.ofNat 2556, Int.ofNat 5560,
    Int.ofNat 3859, Int.ofNat 1795, Int.ofNat 713, Int.ofNat 184, Int.ofNat 50, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22588713398, Int.negSucc 44113207630, Int.ofNat 40509106360, Int.negSucc 33529126811, Int.ofNat 22840854925, Int.negSucc 9413560904, Int.negSucc 4390450392, Int.ofNat 15582641391,
    Int.negSucc 21768145230, Int.ofNat 22154687675, Int.negSucc 17806032819, Int.ofNat 11057277228, Int.negSucc 4450929097, Int.negSucc 232476809, Int.ofNat 2422313241, Int.negSucc 2592515598,
    Int.ofNat 1715382523, Int.negSucc 692754711, Int.ofNat 27070832, Int.ofNat 198934520, Int.negSucc 149860811, Int.ofNat 28444630, Int.ofNat 44403925, Int.negSucc 49536581,
    Int.ofNat 20494950, Int.ofNat 5342696, Int.negSucc 13536260, Int.ofNat 8679647, Int.negSucc 1056861, Int.negSucc 2613317, Int.ofNat 2671864, Int.negSucc 802719,
    Int.negSucc 204572, Int.ofNat 583248, Int.negSucc 329201, Int.ofNat 37754, Int.negSucc 78659, Int.negSucc 160916, Int.negSucc 22992, Int.negSucc 133820,
    Int.ofNat 27155, Int.ofNat 83215, Int.ofNat 56007, Int.ofNat 125847, Int.ofNat 104188, Int.negSucc 9432, Int.negSucc 69368, Int.negSucc 36076,
    Int.negSucc 92058, Int.negSucc 61467, Int.ofNat 95521, Int.ofNat 81987, Int.negSucc 85096, Int.negSucc 217476, Int.negSucc 106314, Int.ofNat 201041,
    Int.ofNat 275207, Int.ofNat 84746, Int.negSucc 66083, Int.negSucc 132302, Int.negSucc 138462, Int.negSucc 72168, Int.ofNat 21765, Int.ofNat 99090,
    Int.ofNat 101221, Int.ofNat 27611, Int.negSucc 32565, Int.negSucc 42168, Int.negSucc 26191, Int.negSucc 5602, Int.ofNat 4891, Int.ofNat 5181,
    Int.ofNat 3421, Int.ofNat 1525, Int.ofNat 447, Int.ofNat 171, Int.ofNat 12, Int.ofNat 10, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 25253098233, Int.negSucc 51465486466, Int.ofNat 53059145116, Int.negSucc 52234881210, Int.ofNat 46097332452, Int.negSucc 33796946508, Int.ofNat 17287651192, Int.negSucc 545381535,
    Int.negSucc 12245972751, Int.ofNat 18513233472, Int.negSucc 18180559683, Int.ofNat 13312026440, Int.negSucc 6883323853, Int.ofNat 1435738989, Int.ofNat 1739973788, Int.negSucc 2658606310,
    Int.ofNat 2134997899, Int.negSucc 1133496243, Int.ofNat 313742663, Int.ofNat 92579315, Int.negSucc 163445132, Int.ofNat 82752814, Int.ofNat 3514466, Int.negSucc 38912681,
    Int.ofNat 30843149, Int.negSucc 8991427, Int.negSucc 5989380, Int.ofNat 9257156, Int.negSucc 5207413, Int.ofNat 607866, Int.ofNat 2052815, Int.negSucc 1833377,
    Int.ofNat 840618, Int.ofNat 235114, Int.negSucc 582922, Int.ofNat 268943, Int.negSucc 112853, Int.negSucc 274832, Int.ofNat 46516, Int.negSucc 33168,
    Int.negSucc 58299, Int.ofNat 151110, Int.ofNat 106049, Int.ofNat 40720, Int.ofNat 125660, Int.negSucc 39516, Int.negSucc 99537, Int.negSucc 20586,
    Int.negSucc 92696, Int.negSucc 22789, Int.ofNat 98280, Int.ofNat 62590, Int.negSucc 135241, Int.negSucc 233551, Int.negSucc 3482, Int.ofNat 249984,
    Int.ofNat 231489, Int.ofNat 51731, Int.negSucc 108880, Int.negSucc 149606, Int.negSucc 108542, Int.negSucc 54059, Int.ofNat 39947, Int.ofNat 117200,
    Int.ofNat 86015, Int.ofNat 5599, Int.negSucc 37674, Int.negSucc 40919, Int.negSucc 22060, Int.negSucc 671, Int.ofNat 5792, Int.ofNat 4591,
    Int.ofNat 3263, Int.ofNat 1006, Int.ofNat 316, Int.ofNat 170, Int.negSucc 50, Int.ofNat 40, Int.negSucc 16, Int.ofNat 6
],
  [
    Int.ofNat 17515853267, Int.negSucc 38322889139, Int.ofNat 46953366885, Int.negSucc 57579089863, Int.ofNat 65830987120, Int.negSucc 67796334216, Int.ofNat 61441818459, Int.negSucc 47421198140,
    Int.ofNat 28883827951, Int.negSucc 10295980993, Int.negSucc 4233020567, Int.ofNat 12376814819, Int.negSucc 14152252715, Int.ofNat 11456604331, Int.negSucc 6939248723, Int.ofNat 2833952519,
    Int.negSucc 286651490, Int.negSucc 656372835, Int.ofNat 590414813, Int.negSucc 204163008, Int.negSucc 74095398, Int.ofNat 136441562, Int.negSucc 70189662, Int.negSucc 7408119,
    Int.ofNat 37683098, Int.negSucc 26458527, Int.ofNat 4206072, Int.ofNat 8278500, Int.negSucc 7920552, Int.ofNat 2857962, Int.ofNat 1151818, Int.negSucc 1689947,
    Int.ofNat 928751, Int.negSucc 76978, Int.negSucc 305007, Int.ofNat 162546, Int.negSucc 288475, Int.negSucc 46191, Int.ofNat 42827, Int.negSucc 196105,
    Int.ofNat 177861, Int.ofNat 125085, Int.negSucc 24096, Int.ofNat 190549, Int.ofNat 41165, Int.negSucc 131051, Int.negSucc 20630, Int.negSucc 50569,
    Int.negSucc 102649, Int.ofNat 45650, Int.ofNat 106005, Int.negSucc 1649, Int.negSucc 190685, Int.negSucc 174533, Int.ofNat 71624, Int.ofNat 272540,
    Int.ofNat 216892, Int.negSucc 30162, Int.negSucc 148111, Int.negSucc 111435, Int.negSucc 107649, Int.negSucc 46021, Int.ofNat 89640, Int.ofNat 116615,
    Int.ofNat 53600, Int.negSucc 220, Int.negSucc 43095, Int.negSucc 44829, Int.negSucc 10483, Int.ofNat 2078, Int.ofNat 3967, Int.ofNat 6608,
    Int.ofNat 1528, Int.ofNat 787, Int.ofNat 574, Int.negSucc 259, Int.ofNat 199, Int.negSucc 91, Int.ofNat 37, Int.negSucc 13
],
  [
    Int.negSucc 29069839960, Int.ofNat 58076303615, Int.negSucc 56270010039, Int.ofNat 49089017883, Int.negSucc 33728912409, Int.ofNat 10808139817, Int.ofNat 15007389361, Int.negSucc 36808321513,
    Int.ofNat 48627531112, Int.negSucc 48165514473, Int.ofNat 37589766030, Int.negSucc 22150482303, Int.ofNat 7577343681, Int.ofNat 2262641732, Int.negSucc 6368870172, Int.ofNat 6099167473,
    Int.negSucc 3799044094, Int.ofNat 1467403756, Int.negSucc 85817800, Int.negSucc 319152781, Int.ofNat 194051273, Int.ofNat 15753652, Int.negSucc 100722045, Int.ofNat 66159365,
    Int.negSucc 1367526, Int.negSucc 30644310, Int.ofNat 24045629, Int.negSucc 3588347, Int.negSucc 8202449, Int.ofNat 7784086, Int.negSucc 1632175, Int.negSucc 2166870,
    Int.ofNat 2292181, Int.negSucc 622449, Int.negSucc 634237, Int.ofNat 484820, Int.negSucc 307039, Int.negSucc 96203, Int.negSucc 69034, Int.ofNat 78290,
    Int.ofNat 137152, Int.negSucc 63261, Int.ofNat 279309, Int.ofNat 9362, Int.negSucc 83674, Int.ofNat 34120, Int.negSucc 148126, Int.negSucc 33861,
    Int.negSucc 10341, Int.ofNat 35094, Int.ofNat 86163, Int.negSucc 57725, Int.negSucc 196377, Int.negSucc 130268, Int.ofNat 152236, Int.ofNat 314068,
    Int.ofNat 111650, Int.negSucc 80161, Int.negSucc 114333, Int.negSucc 152612, Int.negSucc 94544, Int.ofNat 32777, Int.ofNat 81747, Int.ofNat 96496,
    Int.ofNat 63370, Int.negSucc 28752, Int.negSucc 56083, Int.negSucc 24244, Int.negSucc 11159, Int.ofNat 2337, Int.ofNat 9507, Int.ofNat 2186,
    Int.ofNat 2191, Int.ofNat 919, Int.negSucc 329, Int.ofNat 362, Int.negSucc 173, Int.ofNat 75, Int.negSucc 26, Int.ofNat 8
],
  [
    Int.negSucc 28227445916, Int.ofNat 58506431480, Int.negSucc 63818353258, Int.ofNat 70047688265, Int.negSucc 73944349426, Int.ofNat 72363563746, Int.negSucc 63484849079, Int.ofNat 47750459280,
    Int.negSucc 27985842516, Int.ofNat 8482632989, Int.ofNat 6618210454, Int.negSucc 14883124662, Int.ofNat 16318838456, Int.negSucc 12984795900, Int.ofNat 7792012238, Int.negSucc 3196273687,
    Int.ofNat 418383082, Int.ofNat 562463782, Int.negSucc 472085345, Int.ofNat 92392577, Int.ofNat 129104074, Int.negSucc 123900831, Int.ofNat 21176195, Int.ofNat 48849126,
    Int.negSucc 47908356, Int.ofNat 10629816, Int.ofNat 17620832, Int.negSucc 19120265, Int.ofNat 5662050, Int.ofNat 5906599, Int.negSucc 7175240, Int.ofNat 2415566,
    Int.ofNat 1922330, Int.negSucc 2642782, Int.ofNat 713255, Int.ofNat 622072, Int.negSucc 1002595, Int.ofNat 147192, Int.ofNat 319276, Int.negSucc 244018,
    Int.ofNat 111042, Int.ofNat 274847, Int.negSucc 3555, Int.negSucc 40020, Int.ofNat 86005, Int.negSucc 150227, Int.negSucc 116399, Int.ofNat 54936,
    Int.negSucc 52045, Int.ofNat 68813, Int.ofNat 75231, Int.negSucc 103761, Int.negSucc 234577, Int.negSucc 36225, Int.ofNat 259516, Int.ofNat 239441,
    Int.ofNat 68353, Int.negSucc 95467, Int.negSucc 188355, Int.negSucc 108579, Int.negSucc 27283, Int.ofNat 7770, Int.ofNat 104411, Int.ofNat 118826,
    Int.ofNat 11043, Int.negSucc 42932, Int.negSucc 37838, Int.negSucc 30852, Int.negSucc 4132, Int.ofNat 9787, Int.ofNat 3629, Int.ofNat 3992,
    Int.ofNat 1661, Int.negSucc 188, Int.ofNat 455, Int.negSucc 159, Int.ofNat 56, Int.negSucc 9, Int.negSucc 1, Int.ofNat 2
],
  [
    Int.ofNat 13886877181, Int.negSucc 27235651895, Int.ofNat 25024834943, Int.negSucc 19856465489, Int.ofNat 10927414187, Int.ofNat 1043577916, Int.negSucc 13637473441, Int.ofNat 23600333515,
    Int.negSucc 28286462109, Int.ofNat 26857161439, Int.negSucc 20587680883, Int.ofNat 12164516287, Int.negSucc 4429517643, Int.negSucc 745349782, Int.ofNat 2926529545, Int.negSucc 2855416311,
    Int.ofNat 1750406478, Int.negSucc 636178573, Int.ofNat 1841104, Int.ofNat 154308496, Int.negSucc 71486804, Int.negSucc 27266036, Int.ofNat 50014021, Int.negSucc 17167051,
    Int.negSucc 16825462, Int.ofNat 23229069, Int.negSucc 8025028, Int.negSucc 7327699, Int.ofNat 11198318, Int.negSucc 4890019, Int.negSucc 2161349, Int.ofNat 4506937,
    Int.negSucc 2372228, Int.negSucc 750726, Int.ofNat 1637838, Int.negSucc 963808, Int.negSucc 544776, Int.ofNat 900219, Int.negSucc 462685, Int.negSucc 141898,
    Int.ofNat 676439, Int.negSucc 291556, Int.ofNat 109746, Int.ofNat 195469, Int.negSucc 280604, Int.negSucc 41774, Int.negSucc 26041, Int.negSucc 49153,
    Int.ofNat 30289, Int.ofNat 128409, Int.negSucc 5078, Int.negSucc 196567, Int.negSucc 161337, Int.ofNat 79262, Int.ofNat 256056, Int.ofNat 237252,
    Int.negSucc 7694, Int.negSucc 194044, Int.negSucc 121240, Int.negSucc 71879, Int.negSucc 64621, Int.ofNat 70698, Int.ofNat 137850, Int.ofNat 58962,
    Int.negSucc 997, Int.negSucc 35751, Int.negSucc 53245, Int.negSucc 17702, Int.ofNat 6313, Int.ofNat 3592, Int.ofNat 6472, Int.ofNat 3197,
    Int.negSucc 23, Int.ofNat 762, Int.negSucc 150, Int.ofNat 13, Int.ofNat 36, Int.negSucc 30, Int.ofNat 15, Int.negSucc 6
]
]

private def st_LHA_ccc5_p3 : List (List Int) := [
  [
    Int.ofNat 7267067831, Int.negSucc 15248118951, Int.ofNat 16859860013, Int.negSucc 18074700204, Int.ofNat 17547327620, Int.negSucc 14619409249, Int.ofNat 9676487402, Int.negSucc 3963472797,
    Int.negSucc 1010987085, Int.ofNat 4132725435, Int.negSucc 5079295020, Int.ofNat 4298526641, Int.negSucc 2664746301, Int.ofNat 1032772988, Int.ofNat 72527234, Int.negSucc 537030506,
    Int.ofNat 534227390, Int.negSucc 331527643, Int.ofNat 133000059, Int.negSucc 23966967, Int.negSucc 5242335, Int.negSucc 432480, Int.ofNat 6070265, Int.negSucc 1606847,
    Int.negSucc 6059400, Int.ofNat 9252728, Int.negSucc 5643310, Int.negSucc 113373, Int.ofNat 4063838, Int.negSucc 3914921, Int.ofNat 1593325, Int.ofNat 694818,
    Int.negSucc 1547827, Int.ofNat 783666, Int.negSucc 23843, Int.negSucc 668224, Int.ofNat 298096, Int.ofNat 117022, Int.negSucc 396042, Int.ofNat 493818,
    Int.ofNat 95241, Int.negSucc 201590, Int.ofNat 428287, Int.negSucc 280775, Int.negSucc 148742, Int.ofNat 89224, Int.negSucc 214667, Int.ofNat 91425,
    Int.ofNat 94461, Int.ofNat 45164, Int.negSucc 63650, Int.negSucc 182756, Int.negSucc 98989, Int.ofNat 142633, Int.ofNat 315159, Int.ofNat 141610,
    Int.negSucc 121071, Int.negSucc 137260, Int.negSucc 124402, Int.negSucc 107380, Int.ofNat 30846, Int.ofNat 100567, Int.ofNat 83633, Int.ofNat 67554,
    Int.negSucc 11476, Int.negSucc 69570, Int.negSucc 31901, Int.negSucc 5277, Int.negSucc 877, Int.ofNat 10437, Int.ofNat 4794, Int.ofNat 471,
    Int.ofNat 1611, Int.negSucc 332, Int.ofNat 61, Int.ofNat 83, Int.negSucc 79, Int.ofNat 45, Int.negSucc 20, Int.ofNat 7
],
  [
    Int.ofNat 6022665655, Int.negSucc 12522987786, Int.ofNat 13552648977, Int.negSucc 14129049989, Int.ofNat 13155918821, Int.negSucc 10030984790, Int.ofNat 5013209170, Int.ofNat 807137563,
    Int.negSucc 5941041792, Int.ofNat 9119822300, Int.negSucc 9805661406, Int.ofNat 8340501591, Int.negSucc 5696837424, Int.ofNat 2983787988, Int.negSucc 990015645, Int.negSucc 32532413,
    Int.ofNat 284883585, Int.negSucc 163490887, Int.ofNat 1642183, Int.ofNat 53408667, Int.negSucc 17129428, Int.negSucc 33394332, Int.ofNat 46686717, Int.negSucc 23023791,
    Int.negSucc 7344379, Int.ofNat 20874768, Int.negSucc 14441807, Int.ofNat 1304829, Int.ofNat 6834491, Int.negSucc 6275972, Int.ofNat 1659370, Int.ofNat 1669690,
    Int.negSucc 2088555, Int.ofNat 465774, Int.ofNat 391075, Int.negSucc 538714, Int.negSucc 136770, Int.ofNat 424510, Int.negSucc 122159, Int.negSucc 24464,
    Int.ofNat 413286, Int.negSucc 132823, Int.ofNat 17233, Int.negSucc 4508, Int.negSucc 190862, Int.negSucc 72382, Int.negSucc 17644, Int.ofNat 59910,
    Int.ofNat 57374, Int.ofNat 93751, Int.negSucc 122916, Int.negSucc 211167, Int.negSucc 9075, Int.ofNat 262557, Int.ofNat 256970, Int.ofNat 41372,
    Int.negSucc 117299, Int.negSucc 197073, Int.negSucc 122046, Int.ofNat 7286, Int.ofNat 19997, Int.ofNat 75005, Int.ofNat 135405, Int.ofNat 26967,
    Int.negSucc 62880, Int.negSucc 37942, Int.negSucc 27240, Int.negSucc 11544, Int.ofNat 14413, Int.ofNat 5823, Int.ofNat 1579, Int.ofNat 3289,
    Int.negSucc 725, Int.ofNat 212, Int.ofNat 176, Int.negSucc 194, Int.ofNat 119, Int.negSucc 54, Int.ofNat 20, Int.negSucc 6
],
  [
    Int.ofNat 12233133750, Int.negSucc 24674784768, Int.ofNat 25478395060, Int.negSucc 27143161284, Int.ofNat 29449780425, Int.negSucc 31358599383, Int.ofNat 31290961138, Int.negSucc 27958360395,
    Int.ofNat 21210459422, Int.negSucc 12328917437, Int.ofNat 3522805914, Int.ofNat 3078748264, Int.negSucc 6354007455, Int.ofNat 6520759439, Int.negSucc 4780142590, Int.ofNat 2568753617,
    Int.negSucc 897188339, Int.ofNat 86369983, Int.ofNat 75427012, Int.ofNat 20019054, Int.negSucc 91384534, Int.ofNat 62707226, Int.ofNat 8758366, Int.negSucc 49113598,
    Int.ofNat 38384033, Int.negSucc 3403518, Int.negSucc 19949598, Int.ofNat 19362176, Int.negSucc 4823409, Int.negSucc 7027652, Int.ofNat 8561223, Int.negSucc 3329708,
    Int.negSucc 2012869, Int.ofNat 3013920, Int.negSucc 1339947, Int.negSucc 714116, Int.ofNat 970732, Int.negSucc 43039, Int.negSucc 597408, Int.ofNat 742019,
    Int.ofNat 141174, Int.negSucc 543986, Int.ofNat 569284, Int.negSucc 307663, Int.negSucc 373823, Int.ofNat 283121, Int.negSucc 183290, Int.ofNat 45443,
    Int.ofNat 233548, Int.negSucc 33033, Int.negSucc 231311, Int.negSucc 107236, Int.ofNat 124332, Int.ofNat 260489, Int.ofNat 219471, Int.negSucc 28322,
    Int.negSucc 234705, Int.negSucc 137212, Int.negSucc 26279, Int.negSucc 53085, Int.ofNat 51441, Int.ofNat 157460, Int.ofNat 64061, Int.negSucc 18973,
    Int.negSucc 31335, Int.negSucc 54211, Int.negSucc 26104, Int.ofNat 12563, Int.ofNat 5832, Int.ofNat 4328, Int.ofNat 4879, Int.negSucc 549,
    Int.ofNat 351, Int.ofNat 213, Int.negSucc 209, Int.ofNat 106, Int.negSucc 33, Int.ofNat 4, Int.ofNat 2, Int.negSucc 2
],
  [
    Int.negSucc 9728408242, Int.ofNat 19897029627, Int.negSucc 20337189236, Int.ofNat 18733804615, Int.negSucc 13309966280, Int.ofNat 3911364720, Int.ofNat 7545249671, Int.negSucc 17824946248,
    Int.ofNat 23879357037, Int.negSucc 24255477952, Int.ofNat 19645584691, Int.negSucc 12373463013, Int.ofNat 5192351552, Int.negSucc 101580377, Int.negSucc 2251814977, Int.ofNat 2419825361,
    Int.negSucc 1516068560, Int.ofNat 536466848, Int.ofNat 16954101, Int.negSucc 128430075, Int.ofNat 27657305, Int.ofNat 67134449, Int.negSucc 71381118, Int.ofNat 18056322,
    Int.ofNat 28527833, Int.negSucc 35172989, Int.ofNat 13159917, Int.ofNat 9761084, Int.negSucc 16142303, Int.ofNat 8002706, Int.ofNat 2531682, Int.negSucc 6954429,
    Int.ofNat 4245634, Int.ofNat 163131, Int.negSucc 2654132, Int.ofNat 1923650, Int.negSucc 116709, Int.negSucc 819140, Int.ofNat 799733, Int.ofNat 162643,
    Int.negSucc 376218, Int.ofNat 254698, Int.ofNat 83897, Int.negSucc 509221, Int.ofNat 100563, Int.ofNat 49811, Int.negSucc 199305, Int.ofNat 257193,
    Int.ofNat 91616, Int.negSucc 149029, Int.negSucc 132664, Int.negSucc 28197, Int.ofNat 162428, Int.ofNat 314790, Int.ofNat 117599, Int.negSucc 179872,
    Int.negSucc 164824, Int.negSucc 92177, Int.negSucc 90923, Int.ofNat 33650, Int.ofNat 122581, Int.ofNat 80197, Int.ofNat 51260, Int.negSucc 6103,
    Int.negSucc 74009, Int.negSucc 41644, Int.ofNat 1361, Int.ofNat 2562, Int.ofNat 8624, Int.ofNat 6515, Int.ofNat 211, Int.ofNat 765,
    Int.ofNat 121, Int.negSucc 136, Int.ofNat 56, Int.negSucc 2, Int.negSucc 12, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1
],
  [
    Int.negSucc 15675860742, Int.ofNat 32029659161, Int.negSucc 33767829485, Int.ofNat 35693574272, Int.negSucc 36486048818, Int.ofNat 34737015114, Int.negSucc 29542021512, Int.ofNat 21062605619,
    Int.negSucc 10707742642, Int.ofNat 714358200, Int.ofNat 6725238807, Int.negSucc 10356070425, Int.ofNat 10290811132, Int.negSucc 7780573183, Int.ofNat 4503667535, Int.negSucc 1805231630,
    Int.ofNat 273993618, Int.ofNat 214615887, Int.negSucc 142565612, Int.negSucc 35307020, Int.ofNat 98889907, Int.negSucc 48513674, Int.negSucc 22375532, Int.ofNat 47965746,
    Int.negSucc 26291946, Int.negSucc 6319819, Int.ofNat 20774842, Int.negSucc 13602068, Int.negSucc 792444, Int.ofNat 8352581, Int.negSucc 6559745, Int.ofNat 338187,
    Int.ofNat 3368511, Int.negSucc 3236446, Int.ofNat 700703, Int.ofNat 1266308, Int.negSucc 1482865, Int.ofNat 834005, Int.ofNat 230029, Int.negSucc 425924,
    Int.ofNat 430495, Int.negSucc 219620, Int.negSucc 80108, Int.negSucc 73280, Int.negSucc 160995, Int.ofNat 77070, Int.negSucc 12970, Int.ofNat 101134,
    Int.ofNat 80661, Int.negSucc 115189, Int.negSucc 157750, Int.ofNat 44912, Int.ofNat 299267, Int.ofNat 239749, Int.negSucc 31584, Int.negSucc 162491,
    Int.negSucc 192340, Int.negSucc 106987, Int.ofNat 39516, Int.ofNat 43284, Int.ofNat 65781, Int.ofNat 131812, Int.ofNat 26169, Int.negSucc 77047,
    Int.negSucc 41971, Int.negSucc 23258, Int.negSucc 10304, Int.ofNat 17754, Int.ofNat 6427, Int.ofNat 646, Int.ofNat 3553, Int.negSucc 1276,
    Int.ofNat 312, Int.ofNat 190, Int.negSucc 281, Int.ofNat 204, Int.negSucc 111, Int.ofNat 51, Int.negSucc 19, Int.ofNat 6
],
  [
    Int.ofNat 610492992, Int.negSucc 1612017651, Int.ofNat 1975930070, Int.negSucc 507527940, Int.negSucc 4165624764, Int.ofNat 11726943466, Int.negSucc 19967356815, Int.ofNat 25794260891,
    Int.negSucc 26837241796, Int.ofNat 22663879680, Int.negSucc 14923653222, Int.ofNat 6417506481, Int.ofNat 279082754, Int.negSucc 3854036730, Int.ofNat 4486955924, Int.negSucc 3333490035,
    Int.ofNat 1716550845, Int.negSucc 510180984, Int.negSucc 36176892, Int.ofNat 109071135, Int.negSucc 12125772, Int.negSucc 53764537, Int.ofNat 44462570, Int.negSucc 3388756,
    Int.negSucc 21068843, Int.ofNat 17518098, Int.negSucc 1921422, Int.negSucc 7847232, Int.ofNat 6571738, Int.negSucc 713677, Int.negSucc 3266437, Int.ofNat 2667887,
    Int.negSucc 369562, Int.negSucc 1315668, Int.ofNat 1277175, Int.negSucc 365548, Int.negSucc 143320, Int.ofNat 452625, Int.negSucc 176767, Int.ofNat 232213,
    Int.negSucc 169451, Int.negSucc 31700, Int.ofNat 6744, Int.negSucc 344132, Int.ofNat 124013, Int.ofNat 47068, Int.negSucc 63027, Int.ofNat 184055,
    Int.negSucc 9251, Int.negSucc 217823, Int.negSucc 42546, Int.ofNat 214458, Int.ofNat 271738, Int.ofNat 136581, Int.negSucc 91388, Int.negSucc 264494,
    Int.negSucc 129158, Int.ofNat 25951, Int.negSucc 34356, Int.ofNat 53454, Int.ofNat 174849, Int.ofNat 45681, Int.negSucc 40700, Int.negSucc 25123,
    Int.negSucc 60551, Int.negSucc 27298, Int.ofNat 24876, Int.ofNat 3702, Int.ofNat 3102, Int.ofNat 7090, Int.negSucc 2960, Int.ofNat 976,
    Int.ofNat 313, Int.negSucc 595, Int.ofNat 431, Int.negSucc 222, Int.ofNat 91, Int.negSucc 30, Int.ofNat 8, Int.negSucc 1
],
  [
    Int.ofNat 10846728645, Int.negSucc 22324006539, Int.ofNat 23730589167, Int.negSucc 24675095848, Int.ofNat 23729096912, Int.negSucc 19959686761, Int.ofNat 13437065454, Int.negSucc 5322216714,
    Int.negSucc 2537156127, Int.ofNat 8331423467, Int.negSucc 10996952580, Int.ofNat 10569120073, Int.negSucc 8031248265, Int.ofNat 4779475772, Int.negSucc 2005923998, Int.ofNat 309290194,
    Int.ofNat 336771702, Int.negSucc 329940122, Int.ofNat 114182359, Int.ofNat 38884072, Int.negSucc 65154949, Int.ofNat 23610355, Int.ofNat 14448769, Int.negSucc 20599763,
    Int.ofNat 7296764, Int.ofNat 4092589, Int.negSucc 4920553, Int.negSucc 98245, Int.ofNat 2842605, Int.negSucc 1597515, Int.negSucc 1374633, Int.ofNat 2144732,
    Int.negSucc 956437, Int.negSucc 734935, Int.ofNat 1212640, Int.negSucc 318604, Int.negSucc 293494, Int.ofNat 591422, Int.ofNat 46137, Int.negSucc 409082,
    Int.ofNat 220272, Int.negSucc 13935, Int.negSucc 500478, Int.ofNat 260122, Int.ofNat 29781, Int.negSucc 159811, Int.ofNat 266185, Int.negSucc 44290,
    Int.negSucc 155178, Int.negSucc 56177, Int.ofNat 74387, Int.ofNat 213740, Int.ofNat 265452, Int.ofNat 37471, Int.negSucc 254631, Int.negSucc 169816,
    Int.negSucc 34938, Int.negSucc 80487, Int.ofNat 59508, Int.ofNat 165440, Int.ofNat 41967, Int.ofNat 25244, Int.ofNat 11455, Int.negSucc 95667,
    Int.negSucc 48098, Int.ofNat 24806, Int.negSucc 1107, Int.ofNat 6094, Int.ofNat 11782, Int.negSucc 3972, Int.ofNat 971, Int.ofNat 987,
    Int.negSucc 1082, Int.ofNat 553, Int.negSucc 149, Int.negSucc 16, Int.ofNat 44, Int.negSucc 30, Int.ofNat 14, Int.negSucc 5
],
  [
    Int.ofNat 3238934148, Int.negSucc 6370716025, Int.ofNat 6408518351, Int.negSucc 7352452246, Int.ofNat 9652945366, Int.negSucc 12881015218, Int.ofNat 15748106826, Int.negSucc 16744269801,
    Int.ofNat 14991585356, Int.negSucc 10765320478, Int.ofNat 5367559177, Int.negSucc 458479590, Int.negSucc 2726666074, Int.ofNat 3836323330, Int.negSucc 3345886149, Int.ofNat 2127809686,
    Int.negSucc 957225038, Int.ofNat 228503406, Int.ofNat 47489821, Int.negSucc 59728192, Int.ofNat 2815515, Int.ofNat 25842826, Int.negSucc 18283539, Int.ofNat 2514924,
    Int.ofNat 3361665, Int.negSucc 724230, Int.negSucc 1783867, Int.negSucc 92078, Int.ofNat 2870885, Int.negSucc 3377428, Int.ofNat 551558, Int.ofNat 2147259,
    Int.negSucc 2695182, Int.ofNat 1008322, Int.ofNat 1213490, Int.negSucc 1715345, Int.ofNat 1123410, Int.ofNat 300938, Int.negSucc 905333, Int.ofNat 642980,
    Int.negSucc 243193, Int.negSucc 356115, Int.ofNat 157933, Int.negSucc 16890, Int.negSucc 51338, Int.ofNat 142406, Int.ofNat 89597, Int.negSucc 156527,
    Int.negSucc 32615, Int.negSucc 88212, Int.ofNat 121538, Int.ofNat 330770, Int.ofNat 171151, Int.negSucc 163712, Int.negSucc 200990, Int.negSucc 136190,
    Int.negSucc 104268, Int.ofNat 89946, Int.ofNat 111053, Int.ofNat 11715, Int.ofNat 111268, Int.ofNat 53813, Int.negSucc 121128, Int.negSucc 53796,
    Int.ofNat 11166, Int.negSucc 16436, Int.ofNat 15547, Int.ofNat 15792, Int.negSucc 5958, Int.ofNat 3099, Int.ofNat 682, Int.negSucc 1473,
    Int.ofNat 910, Int.negSucc 313, Int.ofNat 20, Int.ofNat 52, Int.negSucc 41, Int.ofNat 20, Int.negSucc 7, Int.ofNat 2
]
]

private def st_LHA_ccc5_p4 : List (List Int) := [
  [
    Int.negSucc 3073375369, Int.ofNat 6564715033, Int.negSucc 7457840376, Int.ofNat 7955952963, Int.negSucc 7190990415, Int.ofNat 4817238106, Int.negSucc 1245549366, Int.negSucc 2527101029,
    Int.ofNat 5387668244, Int.negSucc 6607902880, Int.ofNat 6121575890, Int.negSucc 4460140904, Int.ofNat 2432762166, Int.negSucc 743733407, Int.negSucc 250967781, Int.ofNat 572669712,
    Int.negSucc 472262009, Int.ofNat 236853927, Int.negSucc 52178005, Int.negSucc 26602262, Int.ofNat 30886682, Int.negSucc 11427641, Int.negSucc 1349657, Int.ofNat 3307520,
    Int.negSucc 2011043, Int.ofNat 2243420, Int.negSucc 3581664, Int.ofNat 2839760, Int.negSucc 260822, Int.negSucc 2497357, Int.ofNat 2766106, Int.negSucc 931934,
    Int.negSucc 1372090, Int.ofNat 2355504, Int.negSucc 1289055, Int.negSucc 246161, Int.ofNat 1652348, Int.negSucc 1545262, Int.ofNat 691464, Int.ofNat 242410,
    Int.negSucc 1078148, Int.ofNat 793638, Int.negSucc 529050, Int.ofNat 16482, Int.ofNat 489931, Int.negSucc 290059, Int.ofNat 218432, Int.negSucc 124307,
    Int.negSucc 246795, Int.ofNat 26191, Int.ofNat 339457, Int.ofNat 257696, Int.negSucc 51380, Int.negSucc 175814, Int.negSucc 223644, Int.negSucc 134230,
    Int.ofNat 103338, Int.ofNat 42663, Int.negSucc 5112, Int.ofNat 179786, Int.ofNat 70923, Int.negSucc 109856, Int.negSucc 34336, Int.negSucc 25314,
    Int.negSucc 37948, Int.ofNat 30041, Int.ofNat 15103, Int.negSucc 6009, Int.ofNat 7178, Int.negSucc 1207, Int.negSucc 1128, Int.ofNat 1150,
    Int.negSucc 611, Int.ofNat 217, Int.negSucc 55, Int.ofNat 14, Int.negSucc 8, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1
],
  [
    Int.negSucc 809104274, Int.ofNat 1584059071, Int.negSucc 1534082220, Int.ofNat 1575932474, Int.negSucc 1757627476, Int.ofNat 1990908073, Int.negSucc 2074773680, Int.ofNat 1818524956,
    Int.negSucc 1172238996, Int.ofNat 280187501, Int.ofNat 587910179, Int.negSucc 1173508296, Int.ofNat 1354211569, Int.negSucc 1178478983, Int.ofNat 811587664, Int.negSucc 433548084,
    Int.ofNat 160678556, Int.negSucc 20386153, Int.negSucc 21306396, Int.ofNat 16221333, Int.negSucc 1886253, Int.negSucc 6514792, Int.ofNat 8157959, Int.negSucc 6509761,
    Int.ofNat 3533348, Int.negSucc 382703, Int.negSucc 2288940, Int.ofNat 3147826, Int.negSucc 2368376, Int.ofNat 418945, Int.ofNat 937786, Int.negSucc 1278190,
    Int.ofNat 639193, Int.ofNat 338585, Int.negSucc 565609, Int.ofNat 625346, Int.ofNat 77398, Int.negSucc 444179, Int.ofNat 538630, Int.negSucc 577980,
    Int.negSucc 139862, Int.ofNat 329559, Int.negSucc 592494, Int.ofNat 615807, Int.ofNat 60890, Int.negSucc 239685, Int.ofNat 357286, Int.negSucc 418142,
    Int.negSucc 122999, Int.ofNat 265005, Int.ofNat 256919, Int.ofNat 83362, Int.negSucc 97437, Int.negSucc 263376, Int.negSucc 172120, Int.ofNat 53922,
    Int.negSucc 6133, Int.ofNat 23889, Int.ofNat 193933, Int.ofNat 55104, Int.negSucc 52958, Int.ofNat 2314, Int.negSucc 71939, Int.negSucc 60473,
    Int.ofNat 38250, Int.ofNat 12443, Int.negSucc 2933, Int.ofNat 10693, Int.negSucc 2265, Int.negSucc 886, Int.ofNat 953, Int.negSucc 386,
    Int.ofNat 85, Int.negSucc 70, Int.ofNat 113, Int.negSucc 110, Int.ofNat 75, Int.negSucc 40, Int.ofNat 17, Int.negSucc 6
],
  [
    Int.negSucc 1951054850, Int.ofNat 4143639965, Int.negSucc 4690038240, Int.ofNat 5102867302, Int.negSucc 4914654616, Int.ofNat 3881445766, Int.negSucc 2119736165, Int.ofNat 67145467,
    Int.ofNat 1714258305, Int.negSucc 2780330559, Int.ofNat 2977867849, Int.negSucc 2466010402, Int.ofNat 1600620466, Int.negSucc 752497000, Int.ofNat 161969880, Int.ofNat 113799071,
    Int.negSucc 156110758, Int.ofNat 94893273, Int.negSucc 30111010, Int.ofNat 1090225, Int.negSucc 299335, Int.ofNat 5506074, Int.negSucc 4132510, Int.negSucc 2537748,
    Int.ofNat 6951236, Int.negSucc 5667687, Int.ofNat 588441, Int.ofNat 3227101, Int.negSucc 3693773, Int.ofNat 1489061, Int.ofNat 581562, Int.negSucc 985727,
    Int.ofNat 278886, Int.ofNat 658841, Int.negSucc 370442, Int.negSucc 234663, Int.ofNat 940064, Int.negSucc 923460, Int.ofNat 176518, Int.ofNat 261857,
    Int.negSucc 765199, Int.ofNat 518966, Int.negSucc 159946, Int.ofNat 82010, Int.ofNat 283844, Int.negSucc 151883, Int.ofNat 75562, Int.negSucc 213752,
    Int.negSucc 31637, Int.ofNat 170394, Int.ofNat 246705, Int.ofNat 5936, Int.negSucc 259661, Int.negSucc 207132, Int.negSucc 51511, Int.negSucc 26957,
    Int.ofNat 85654, Int.ofNat 159418, Int.ofNat 18996, Int.ofNat 24781, Int.ofNat 49091, Int.negSucc 107531, Int.negSucc 83095, Int.ofNat 34106,
    Int.ofNat 9345, Int.ofNat 1118, Int.ofNat 13643, Int.negSucc 551, Int.negSucc 2000, Int.ofNat 427, Int.ofNat 893, Int.negSucc 898,
    Int.ofNat 238, Int.ofNat 257, Int.negSucc 374, Int.ofNat 280, Int.negSucc 153, Int.ofNat 67, Int.negSucc 24, Int.ofNat 7
],
  [
    Int.negSucc 3327717771, Int.ofNat 6122327091, Int.negSucc 5018997206, Int.ofNat 4467907694, Int.negSucc 5372926569, Int.ofNat 7698927556, Int.negSucc 10372506977, Int.ofNat 11880039557,
    Int.negSucc 11153324394, Int.ofNat 8178901979, Int.negSucc 3968252607, Int.negSucc 28448580, Int.ofNat 2667373734, Int.negSucc 3569751955, Int.ofNat 3105511844, Int.negSucc 2015024639,
    Int.ofNat 966948256, Int.negSucc 300179965, Int.ofNat 23213667, Int.ofNat 24725090, Int.negSucc 4744831, Int.negSucc 5204742, Int.negSucc 1275848, Int.ofNat 5599469,
    Int.negSucc 725333, Int.negSucc 6722519, Int.ofNat 7888715, Int.negSucc 2388720, Int.negSucc 3801945, Int.ofNat 5547546, Int.negSucc 2604148, Int.negSucc 1043737,
    Int.ofNat 2472688, Int.negSucc 1090087, Int.negSucc 739999, Int.ofNat 1454878, Int.negSucc 539343, Int.negSucc 826039, Int.ofNat 1270877, Int.negSucc 937673,
    Int.negSucc 245355, Int.ofNat 887654, Int.negSucc 816689, Int.ofNat 522637, Int.ofNat 321974, Int.negSucc 485624, Int.ofNat 289195, Int.negSucc 203319,
    Int.negSucc 129275, Int.ofNat 376713, Int.ofNat 129504, Int.negSucc 250633, Int.negSucc 229967, Int.negSucc 142916, Int.negSucc 49121, Int.ofNat 138436,
    Int.ofNat 108230, Int.negSucc 17362, Int.ofNat 103847, Int.ofNat 85699, Int.negSucc 125179, Int.negSucc 85749, Int.ofNat 13887, Int.negSucc 5070,
    Int.ofNat 11719, Int.ofNat 16697, Int.ofNat 148, Int.negSucc 1134, Int.negSucc 1043, Int.ofNat 2048, Int.negSucc 1326, Int.ofNat 40,
    Int.ofNat 655, Int.negSucc 664, Int.ofNat 400, Int.negSucc 169, Int.ofNat 49, Int.negSucc 6, Int.negSucc 2, Int.ofNat 2
],
  [
    Int.ofNat 4314404379, Int.negSucc 8683544403, Int.ofNat 8777932988, Int.negSucc 8690483474, Int.ofNat 8063851692, Int.negSucc 6517388405, Int.ofNat 3870300291, Int.negSucc 352490552,
    Int.negSucc 3356988299, Int.ofNat 6353538354, Int.negSucc 7896202703, Int.ofNat 7747540046, Int.negSucc 6258980644, Int.ofNat 4162054474, Int.negSucc 2203663235, Int.ofNat 842434184,
    Int.negSucc 155287989, Int.negSucc 51414837, Int.ofNat 41305690, Int.ofNat 1092748, Int.negSucc 12377455, Int.ofNat 3521134, Int.ofNat 1089277, Int.ofNat 3118030,
    Int.negSucc 6738578, Int.ofNat 2837267, Int.ofNat 5055093, Int.negSucc 8903581, Int.ofNat 5501586, Int.ofNat 1495185, Int.negSucc 5743812, Int.ofNat 4817016,
    Int.negSucc 582253, Int.negSucc 2555521, Int.ofNat 2847303, Int.negSucc 826394, Int.negSucc 1150451, Int.ofNat 1414790, Int.negSucc 675454, Int.negSucc 600079,
    Int.ofNat 907212, Int.negSucc 382857, Int.negSucc 53699, Int.ofNat 625242, Int.negSucc 376399, Int.negSucc 55093, Int.ofNat 156753, Int.negSucc 238269,
    Int.ofNat 226576, Int.ofNat 258256, Int.negSucc 223680, Int.negSucc 236886, Int.negSucc 179144, Int.negSucc 87540, Int.ofNat 131605, Int.ofNat 67958,
    Int.negSucc 5516, Int.ofNat 150963, Int.ofNat 75896, Int.negSucc 95747, Int.negSucc 57776, Int.negSucc 38980, Int.negSucc 21382, Int.ofNat 31156,
    Int.ofNat 8923, Int.ofNat 5476, Int.ofNat 4358, Int.negSucc 8210, Int.ofNat 5572, Int.negSucc 937, Int.negSucc 2106, Int.ofNat 2488,
    Int.negSucc 1446, Int.ofNat 401, Int.ofNat 116, Int.negSucc 219, Int.ofNat 158, Int.negSucc 81, Int.ofNat 33, Int.negSucc 11
],
  [
    Int.ofNat 4222848145, Int.negSucc 8098858784, Int.ofNat 7412198536, Int.negSucc 7184165133, Int.ofNat 8052118418, Int.negSucc 9962609609, Int.ofNat 12085809539, Int.negSucc 13239288534,
    Int.ofNat 12550945431, Int.negSucc 9945795713, Int.ofNat 6173284602, Int.negSucc 2394317036, Int.negSucc 395226628, Int.ofNat 1766831082, Int.negSucc 1907440234, Int.ofNat 1363019018,
    Int.negSucc 689867929, Int.ofNat 217385247, Int.negSucc 10408529, Int.negSucc 25291871, Int.ofNat 6305046, Int.ofNat 4629746, Int.negSucc 1685471, Int.negSucc 812791,
    Int.negSucc 3627809, Int.ofNat 8578190, Int.negSucc 6981806, Int.negSucc 633693, Int.ofNat 7525122, Int.negSucc 7958836, Int.ofNat 3002045, Int.ofNat 2974957,
    Int.negSucc 4973860, Int.ofNat 3102831, Int.ofNat 234993, Int.negSucc 2265481, Int.ofNat 1650741, Int.negSucc 289077, Int.negSucc 982343, Int.ofNat 973788,
    Int.negSucc 47792, Int.negSucc 430774, Int.ofNat 747388, Int.negSucc 319193, Int.negSucc 236622, Int.ofNat 327577, Int.negSucc 271201, Int.ofNat 188671,
    Int.ofNat 254062, Int.negSucc 131152, Int.negSucc 212122, Int.negSucc 200171, Int.negSucc 131001, Int.ofNat 67409, Int.ofNat 47084, Int.ofNat 60802,
    Int.ofNat 148415, Int.ofNat 31253, Int.negSucc 22829, Int.negSucc 19805, Int.negSucc 100929, Int.negSucc 30776, Int.ofNat 38262, Int.negSucc 3300,
    Int.ofNat 21349, Int.ofNat 6171, Int.negSucc 16808, Int.ofNat 12407, Int.negSucc 2732, Int.negSucc 3995, Int.ofNat 5028, Int.negSucc 2899,
    Int.ofNat 702, Int.ofNat 370, Int.negSucc 547, Int.ofNat 377, Int.negSucc 189, Int.ofNat 76, Int.negSucc 25, Int.ofNat 7
],
  [
    Int.negSucc 3937453672, Int.ofNat 7904261470, Int.negSucc 7912803079, Int.ofNat 7689321306, Int.negSucc 6972347076, Int.ofNat 5574722993, Int.negSucc 3509831650, Int.ofNat 1053491792,
    Int.ofNat 1313154927, Int.negSucc 3075494658, Int.ofNat 3895405961, Int.negSucc 3748609662, Int.ofNat 2913811017, Int.negSucc 1824240094, Int.ofNat 869577576, Int.negSucc 256954134,
    Int.negSucc 11102653, Int.ofNat 57727688, Int.negSucc 23628318, Int.negSucc 5943690, Int.ofNat 10422395, Int.negSucc 4470685, Int.ofNat 2046784, Int.negSucc 4280712,
    Int.ofNat 4224605, Int.ofNat 882951, Int.negSucc 7098318, Int.ofNat 8770050, Int.negSucc 4030983, Int.negSucc 2661220, Int.ofNat 6761457, Int.negSucc 5484548,
    Int.ofNat 1312239, Int.ofNat 2355516, Int.negSucc 3468908, Int.ofNat 1897477, Int.negSucc 163037, Int.negSucc 978685, Int.ofNat 814925, Int.negSucc 122478,
    Int.negSucc 3239, Int.ofNat 72527, Int.ofNat 315408, Int.negSucc 402677, Int.ofNat 39627, Int.ofNat 147655, Int.negSucc 281072, Int.ofNat 401642,
    Int.ofNat 56073, Int.negSucc 147798, Int.negSucc 247890, Int.negSucc 177534, Int.negSucc 1714, Int.ofNat 32770, Int.ofNat 145033, Int.ofNat 120569,
    Int.negSucc 28439, Int.ofNat 63648, Int.ofNat 20012, Int.negSucc 149740, Int.negSucc 34705, Int.ofNat 26595, Int.negSucc 15490, Int.ofNat 43817,
    Int.ofNat 3924, Int.negSucc 23042, Int.ofNat 19911, Int.negSucc 6494, Int.negSucc 4593, Int.ofNat 7244, Int.negSucc 4481, Int.ofNat 1183,
    Int.ofNat 504, Int.negSucc 800, Int.ofNat 543, Int.negSucc 259, Int.ofNat 95, Int.negSucc 27, Int.ofNat 5, Int.negSucc 0
],
  [
    Int.negSucc 2023793483, Int.ofNat 4105206916, Int.negSucc 4310506708, Int.ofNat 4706562259, Int.negSucc 5235645398, Int.ofNat 5675882686, Int.negSucc 5705039478, Int.ofNat 5069261885,
    Int.negSucc 3752238016, Int.ofNat 2024655999, Int.negSucc 335230869, Int.negSucc 897111802, Int.ofNat 1463666009, Int.negSucc 1424695584, Int.ofNat 1027708091, Int.negSucc 557049586,
    Int.ofNat 204747000, Int.negSucc 27043497, Int.negSucc 20534885, Int.ofNat 12275654, Int.negSucc 58303, Int.negSucc 1455837, Int.negSucc 1043366, Int.negSucc 244235,
    Int.ofNat 4729372, Int.negSucc 6948062, Int.ofNat 4015326, Int.ofNat 1919367, Int.negSucc 5816131, Int.ofNat 5309981, Int.negSucc 1202863, Int.negSucc 2691485,
    Int.ofNat 4090520, Int.negSucc 2640395, Int.negSucc 78731, Int.ofNat 1779259, Int.negSucc 2289249, Int.ofNat 1261564, Int.negSucc 94994, Int.negSucc 595442,
    Int.ofNat 1089717, Int.negSucc 669958, Int.ofNat 404917, Int.negSucc 143391, Int.negSucc 387500, Int.ofNat 326646, Int.negSucc 205045, Int.ofNat 336535,
    Int.ofNat 107585, Int.negSucc 307200, Int.negSucc 242643, Int.negSucc 24718, Int.ofNat 21041, Int.ofNat 188753, Int.ofNat 93826, Int.negSucc 62736,
    Int.ofNat 132756, Int.ofNat 38678, Int.negSucc 163615, Int.negSucc 25311, Int.negSucc 13804, Int.negSucc 24659, Int.ofNat 73501, Int.negSucc 7296,
    Int.negSucc 23043, Int.ofNat 29230, Int.negSucc 15523, Int.negSucc 2083, Int.ofNat 9490, Int.negSucc 7450, Int.ofNat 2799, Int.ofNat 209,
    Int.negSucc 1080, Int.ofNat 868, Int.negSucc 459, Int.ofNat 186, Int.negSucc 60, Int.ofNat 16, Int.negSucc 3, Int.ofNat 0
]
]

private def st_LHA_ccc5_p5 : List (List Int) := [
  [
    Int.negSucc 96015509, Int.negSucc 297201692, Int.ofNat 1362797636, Int.negSucc 2062341607, Int.ofNat 1528616457, Int.ofNat 452754880, Int.negSucc 3269953272, Int.ofNat 5804663907,
    Int.negSucc 7035351789, Int.ofNat 6549299173, Int.negSucc 4687882716, Int.ofNat 2286480256, Int.negSucc 214572162, Int.negSucc 1008869974, Int.ofNat 1340081285, Int.negSucc 1078724068,
    Int.ofNat 617671167, Int.negSucc 238384083, Int.ofNat 39569951, Int.ofNat 16129997, Int.negSucc 9814509, Int.negSucc 965748, Int.negSucc 28931, Int.ofNat 4963185,
    Int.negSucc 5021134, Int.negSucc 61782, Int.ofNat 4748121, Int.negSucc 5122876, Int.ofNat 2019678, Int.ofNat 1547486, Int.negSucc 2608042, Int.ofNat 1575490,
    Int.ofNat 334260, Int.negSucc 1494949, Int.ofNat 1135613, Int.negSucc 380991, Int.negSucc 797092, Int.ofNat 1176812, Int.negSucc 876211, Int.ofNat 458732,
    Int.ofNat 530523, Int.negSucc 851778, Int.ofNat 762528, Int.negSucc 583297, Int.negSucc 192640, Int.ofNat 510723, Int.negSucc 335770, Int.ofNat 353467,
    Int.negSucc 99638, Int.negSucc 303704, Int.negSucc 22454, Int.ofNat 15524, Int.ofNat 175347, Int.ofNat 70737, Int.negSucc 40582, Int.ofNat 168116,
    Int.ofNat 19943, Int.negSucc 132054, Int.negSucc 5721, Int.negSucc 76883, Int.negSucc 24551, Int.ofNat 97392, Int.negSucc 26229, Int.negSucc 9007,
    Int.ofNat 35025, Int.negSucc 30288, Int.ofNat 6508, Int.ofNat 9814, Int.negSucc 11676, Int.ofNat 6253, Int.negSucc 1101, Int.negSucc 1177,
    Int.ofNat 1373, Int.negSucc 867, Int.ofNat 405, Int.negSucc 153, Int.ofNat 48, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0
],
  [
    Int.ofNat 3135915392, Int.negSucc 5914786069, Int.ofNat 5133449777, Int.negSucc 4566322242, Int.ofNat 4682640265, Int.negSucc 5373730286, Int.ofNat 5964716602, Int.negSucc 5647003772,
    Int.ofNat 4024548331, Int.negSucc 1397794362, Int.negSucc 1393695285, Int.ofNat 3440924771, Int.negSucc 4229919290, Int.ofNat 3827822130, Int.negSucc 2731678951, Int.ofNat 1535549504,
    Int.negSucc 642600131, Int.ofNat 164500559, Int.negSucc 2503, Int.negSucc 15801479, Int.ofNat 613007, Int.ofNat 2998925, Int.ofNat 1178672, Int.negSucc 2067500,
    Int.negSucc 1532962, Int.ofNat 4281347, Int.negSucc 2864402, Int.negSucc 445534, Int.ofNat 2513552, Int.negSucc 1795006, Int.ofNat 70431, Int.ofNat 810270,
    Int.negSucc 576883, Int.negSucc 337232, Int.ofNat 457490, Int.negSucc 205581, Int.negSucc 247347, Int.ofNat 504454, Int.negSucc 196774, Int.ofNat 86923,
    Int.ofNat 103497, Int.negSucc 228448, Int.ofNat 114261, Int.negSucc 196766, Int.ofNat 80263, Int.ofNat 104151, Int.negSucc 104024, Int.ofNat 26935,
    Int.negSucc 119157, Int.negSucc 29169, Int.ofNat 5119, Int.ofNat 125810, Int.ofNat 58091, Int.ofNat 30143, Int.ofNat 171331, Int.negSucc 32458,
    Int.negSucc 67904, Int.ofNat 20878, Int.negSucc 144927, Int.negSucc 16415, Int.ofNat 103353, Int.negSucc 47293, Int.ofNat 21730, Int.ofNat 33401,
    Int.negSucc 49221, Int.ofNat 21528, Int.ofNat 7691, Int.negSucc 17096, Int.ofNat 11514, Int.negSucc 3134, Int.negSucc 1466, Int.ofNat 2268,
    Int.negSucc 1488, Int.ofNat 653, Int.negSucc 195, Int.ofNat 27, Int.ofNat 10, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 501690354, Int.negSucc 996889934, Int.ofNat 1023551488, Int.negSucc 1201953094, Int.ofNat 1664048013, Int.negSucc 2471734439, Int.ofNat 3542251070, Int.negSucc 4632364384,
    Int.ofNat 5409132470, Int.negSucc 5589256635, Int.ofNat 5074305006, Int.negSucc 4004770852, Int.ofNat 2695213631, Int.negSucc 1490301259, Int.ofNat 621942616, Int.negSucc 145870504,
    Int.negSucc 27051090, Int.ofNat 40941810, Int.negSucc 12831831, Int.negSucc 3053898, Int.ofNat 2380002, Int.ofNat 1709443, Int.negSucc 1220100, Int.negSucc 1612198,
    Int.ofNat 2776461, Int.negSucc 1005527, Int.negSucc 910045, Int.ofNat 1153221, Int.negSucc 71150, Int.negSucc 761389, Int.ofNat 167282, Int.ofNat 677976,
    Int.negSucc 1058688, Int.ofNat 303119, Int.ofNat 665963, Int.negSucc 910148, Int.ofNat 507773, Int.ofNat 306845, Int.negSucc 603924, Int.ofNat 356556,
    Int.ofNat 33865, Int.negSucc 353569, Int.ofNat 229399, Int.ofNat 20133, Int.negSucc 187027, Int.ofNat 176717, Int.negSucc 100902, Int.negSucc 167028,
    Int.ofNat 94941, Int.negSucc 45902, Int.ofNat 86353, Int.ofNat 79311, Int.ofNat 95465, Int.ofNat 154396, Int.negSucc 86222, Int.negSucc 2281,
    Int.ofNat 45625, Int.negSucc 191673, Int.negSucc 4564, Int.ofNat 78615, Int.negSucc 61977, Int.ofNat 71290, Int.ofNat 17483, Int.negSucc 69210,
    Int.ofNat 45505, Int.negSucc 281, Int.negSucc 23014, Int.ofNat 19861, Int.negSucc 7064, Int.negSucc 1684, Int.ofNat 3841, Int.negSucc 2642,
    Int.ofNat 1080, Int.negSucc 207, Int.negSucc 76, Int.ofNat 98, Int.negSucc 58, Int.ofNat 25, Int.negSucc 9, Int.ofNat 2
],
  [
    Int.negSucc 2817679977, Int.ofNat 5729189166, Int.negSucc 5945429411, Int.ofNat 6114464702, Int.negSucc 6034096796, Int.ofNat 5554765357, Int.negSucc 4647546715, Int.ofNat 3423263823,
    Int.negSucc 2097900204, Int.ofNat 914987427, Int.negSucc 61198428, Int.negSucc 392238039, Int.ofNat 496211142, Int.negSucc 382914083, Int.ofNat 199570130, Int.negSucc 51827935,
    Int.negSucc 20228838, Int.ofNat 30297753, Int.negSucc 13738732, Int.negSucc 708109, Int.ofNat 3817421, Int.ofNat 28119, Int.negSucc 3003528, Int.ofNat 2571825,
    Int.negSucc 410407, Int.negSucc 655631, Int.ofNat 222821, Int.ofNat 316141, Int.negSucc 42840, Int.negSucc 887007, Int.ofNat 1008603, Int.negSucc 187422,
    Int.negSucc 1138577, Int.ofNat 1558531, Int.negSucc 729573, Int.negSucc 624758, Int.ofNat 1624160, Int.negSucc 1311805, Int.ofNat 333121, Int.ofNat 700225,
    Int.negSucc 1177544, Int.ofNat 717825, Int.negSucc 162056, Int.negSucc 329460, Int.ofNat 502219, Int.negSucc 237517, Int.negSucc 55700, Int.negSucc 25708,
    Int.negSucc 110151, Int.ofNat 74694, Int.ofNat 136643, Int.ofNat 126281, Int.ofNat 112995, Int.negSucc 113153, Int.ofNat 57715, Int.ofNat 52139,
    Int.negSucc 204703, Int.ofNat 9019, Int.ofNat 19246, Int.negSucc 58838, Int.ofNat 131609, Int.negSucc 19215, Int.negSucc 79018, Int.ofNat 76200,
    Int.negSucc 19770, Int.negSucc 24495, Int.ofNat 30831, Int.negSucc 14899, Int.negSucc 111, Int.ofNat 5560, Int.negSucc 4552, Int.ofNat 2060,
    Int.negSucc 427, Int.negSucc 174, Int.ofNat 240, Int.negSucc 154, Int.ofNat 74, Int.negSucc 29, Int.ofNat 10, Int.negSucc 3
],
  [
    Int.negSucc 184409845, Int.ofNat 84607473, Int.ofNat 503422817, Int.negSucc 790160547, Int.ofNat 266021068, Int.ofNat 1101388573, Int.negSucc 2797293844, Int.ofNat 4044081619,
    Int.negSucc 4245307280, Int.ofNat 3306754650, Int.negSucc 1650718772, Int.negSucc 49598137, Int.ofNat 1227198742, Int.negSucc 1656187197, Int.ofNat 1464533091, Int.negSucc 970927694,
    Int.ofNat 480528873, Int.negSucc 158065644, Int.ofNat 17634773, Int.ofNat 9942515, Int.negSucc 16077, Int.negSucc 6742937, Int.ofNat 4024724, Int.ofNat 690158,
    Int.negSucc 1930869, Int.ofNat 942343, Int.negSucc 370040, Int.ofNat 1160969, Int.negSucc 1836070, Int.ofNat 986638, Int.ofNat 547765, Int.negSucc 1789703,
    Int.ofNat 1218563, Int.ofNat 211589, Int.negSucc 1309631, Int.ofNat 1387727, Int.negSucc 17002, Int.negSucc 1083015, Int.ofNat 1511636, Int.negSucc 985483,
    Int.negSucc 379551, Int.ofNat 1058950, Int.negSucc 1133881, Int.ofNat 656202, Int.ofNat 277019, Int.negSucc 663734, Int.ofNat 384302, Int.negSucc 251682,
    Int.negSucc 45254, Int.ofNat 192271, Int.ofNat 126823, Int.ofNat 44468, Int.negSucc 99495, Int.ofNat 125769, Int.ofNat 22058, Int.negSucc 194985,
    Int.ofNat 30617, Int.negSucc 61166, Int.negSucc 36031, Int.ofNat 183962, Int.negSucc 72922, Int.negSucc 64078, Int.ofNat 103028, Int.negSucc 53992,
    Int.negSucc 13340, Int.ofNat 40750, Int.negSucc 28252, Int.ofNat 6192, Int.ofNat 5949, Int.negSucc 7361, Int.ofNat 4335, Int.negSucc 1425,
    Int.negSucc 55, Int.ofNat 456, Int.negSucc 388, Int.ofNat 227, Int.negSucc 107, Int.ofNat 43, Int.negSucc 15, Int.ofNat 4
],
  [
    Int.ofNat 1426809421, Int.negSucc 2900082676, Int.ofNat 3038710189, Int.negSucc 3230515066, Int.ofNat 3333778141, Int.negSucc 3104901996, Int.ofNat 2311578690, Int.negSucc 903759068,
    Int.negSucc 882552948, Int.ofNat 2583125979, Int.negSucc 3711821496, Int.ofNat 3992954001, Int.negSucc 3480234743, Int.ofNat 2496665894, Int.negSucc 1450252161, Int.ofNat 643621901,
    Int.negSucc 182785136, Int.ofNat 5788157, Int.ofNat 18976999, Int.negSucc 1735464, Int.negSucc 6357205, Int.ofNat 1727279, Int.ofNat 4180435, Int.negSucc 4582440,
    Int.ofNat 2082698, Int.negSucc 321091, Int.ofNat 213368, Int.negSucc 151911, Int.negSucc 1255094, Int.ofNat 2468015, Int.negSucc 2565460, Int.ofNat 704136,
    Int.ofNat 1458028, Int.negSucc 2273900, Int.ofNat 1686858, Int.ofNat 56851, Int.negSucc 1067514, Int.ofNat 1046738, Int.negSucc 389432, Int.negSucc 502523,
    Int.ofNat 591158, Int.negSucc 144767, Int.negSucc 267989, Int.ofNat 516712, Int.negSucc 304833, Int.negSucc 226005, Int.ofNat 338045, Int.negSucc 137365,
    Int.negSucc 15996, Int.ofNat 127760, Int.negSucc 12910, Int.negSucc 67678, Int.ofNat 207745, Int.negSucc 41701, Int.negSucc 192732, Int.ofNat 73285,
    Int.negSucc 131362, Int.negSucc 15572, Int.ofNat 210338, Int.negSucc 120668, Int.negSucc 21986, Int.ofNat 109999, Int.negSucc 95850, Int.ofNat 15722,
    Int.ofNat 42231, Int.negSucc 45003, Int.ofNat 19591, Int.ofNat 2182, Int.negSucc 10009, Int.ofNat 8338, Int.negSucc 4014, Int.ofNat 791,
    Int.ofNat 608, Int.negSucc 819, Int.ofNat 581, Int.negSucc 312, Int.ofNat 138, Int.negSucc 52, Int.ofNat 17, Int.negSucc 5
],
  [
    Int.ofNat 1842764895, Int.negSucc 3073817406, Int.ofNat 1702063466, Int.negSucc 661698745, Int.ofNat 965269713, Int.negSucc 2885245293, Int.ofNat 5746999158, Int.negSucc 8291341150,
    Int.ofNat 9360859988, Int.negSucc 8491525171, Int.ofNat 6081790306, Int.negSucc 3098133283, Int.ofNat 544036906, Int.ofNat 984516339, Int.negSucc 1444310569, Int.ofNat 1191489366,
    Int.negSucc 688707815, Int.ofNat 268070928, Int.negSucc 47074507, Int.negSucc 13765765, Int.ofNat 5696211, Int.ofNat 7363440, Int.negSucc 6732440, Int.ofNat 126896,
    Int.ofNat 3139395, Int.negSucc 2470854, Int.ofNat 1088637, Int.negSucc 1407595, Int.ofNat 1760381, Int.negSucc 737452, Int.negSucc 1427976, Int.ofNat 3049363,
    Int.negSucc 2438860, Int.ofNat 426632, Int.ofNat 1592469, Int.negSucc 2246117, Int.ofNat 1323153, Int.negSucc 22215, Int.negSucc 818586, Int.ofNat 948172,
    Int.negSucc 383875, Int.negSucc 32226, Int.ofNat 78435, Int.negSucc 134052, Int.negSucc 39504, Int.ofNat 67468, Int.ofNat 273161, Int.negSucc 201794,
    Int.negSucc 16930, Int.negSucc 1851, Int.negSucc 50236, Int.ofNat 277272, Int.negSucc 118456, Int.negSucc 205166, Int.ofNat 139899, Int.negSucc 177076,
    Int.negSucc 14928, Int.ofNat 207415, Int.negSucc 145270, Int.ofNat 39584, Int.ofNat 89908, Int.negSucc 136150, Int.ofNat 61015, Int.ofNat 31476,
    Int.negSucc 61785, Int.ofNat 39484, Int.negSucc 6664, Int.negSucc 11665, Int.ofNat 13774, Int.negSucc 8160, Int.ofNat 2358, Int.ofNat 719,
    Int.negSucc 1446, Int.ofNat 1106, Int.negSucc 602, Int.ofNat 260, Int.negSucc 93, Int.ofNat 27, Int.negSucc 6, Int.ofNat 1
],
  [
    Int.negSucc 3901316899, Int.ofNat 7068972601, Int.negSucc 5424853513, Int.ofNat 4137386471, Int.negSucc 4260231845, Int.ofNat 5850794071, Int.negSucc 7872668665, Int.ofNat 8841521296,
    Int.negSucc 7755334739, Int.ofNat 4694460666, Int.negSucc 734027119, Int.negSucc 2703702217, Int.ofNat 4605348963, Int.negSucc 4772954487, Int.ofNat 3726993150, Int.negSucc 2270668475,
    Int.ofNat 1046531094, Int.negSucc 320055585, Int.ofNat 30877665, Int.ofNat 19927817, Int.negSucc 2710085, Int.negSucc 6001267, Int.negSucc 242275, Int.ofNat 5971180,
    Int.negSucc 5129526, Int.ofNat 1295943, Int.ofNat 760203, Int.negSucc 895662, Int.ofNat 1359858, Int.negSucc 2358021, Int.ofNat 2826130, Int.negSucc 1412186,
    Int.negSucc 1021175, Int.ofNat 2493776, Int.negSucc 2247653, Int.ofNat 587172, Int.ofNat 907326, Int.negSucc 1147410, Int.ofNat 664944, Int.ofNat 149007,
    Int.negSucc 476596, Int.ofNat 110514, Int.ofNat 88464, Int.negSucc 182162, Int.ofNat 150600, Int.ofNat 262651, Int.negSucc 247122, Int.negSucc 23522,
    Int.ofNat 48535, Int.negSucc 81843, Int.ofNat 291087, Int.negSucc 166810, Int.negSucc 217838, Int.ofNat 209694, Int.negSucc 197391, Int.negSucc 33164,
    Int.ofNat 173470, Int.negSucc 137317, Int.ofNat 116723, Int.ofNat 33504, Int.negSucc 166314, Int.ofNat 125301, Int.ofNat 1041, Int.negSucc 76395,
    Int.ofNat 69073, Int.negSucc 23484, Int.negSucc 12571, Int.ofNat 22437, Int.negSucc 14924, Int.ofNat 4419, Int.ofNat 1561, Int.negSucc 2847,
    Int.ofNat 1980, Int.negSucc 901, Int.ofNat 266, Int.negSucc 23, Int.negSucc 28, Int.ofNat 23, Int.negSucc 11, Int.ofNat 4
]
]

private def st_LHA_ccc5_p6 : List (List Int) := [
  [
    Int.ofNat 1358923580, Int.negSucc 2406993972, Int.ofNat 1703681480, Int.negSucc 1101173819, Int.ofNat 935391296, Int.negSucc 1076138116, Int.ofNat 990256105, Int.negSucc 135135697,
    Int.negSucc 1607854913, Int.ofNat 3784784030, Int.negSucc 5605854036, Int.ofNat 6396479874, Int.negSucc 5953005223, Int.ofNat 4594490044, Int.negSucc 2923027856, Int.ofNat 1487115374,
    Int.negSucc 559885892, Int.ofNat 121826159, Int.ofNat 6721303, Int.negSucc 11659501, Int.negSucc 320357, Int.ofNat 380080, Int.ofNat 3548741, Int.negSucc 3136261,
    Int.negSucc 549567, Int.ofNat 3141766, Int.negSucc 3075846, Int.ofNat 2102078, Int.negSucc 1344008, Int.ofNat 581334, Int.ofNat 785106, Int.negSucc 2316868,
    Int.ofNat 2658219, Int.negSucc 1424086, Int.negSucc 466355, Int.ofNat 1725268, Int.negSucc 1469873, Int.ofNat 440005, Int.ofNat 370186, Int.negSucc 569933,
    Int.ofNat 72063, Int.ofNat 257233, Int.negSucc 89644, Int.negSucc 108026, Int.ofNat 404264, Int.negSucc 345030, Int.negSucc 71909, Int.ofNat 253974,
    Int.negSucc 162642, Int.ofNat 255416, Int.negSucc 164993, Int.negSucc 218170, Int.ofNat 269539, Int.negSucc 213701, Int.negSucc 66551, Int.ofNat 134452,
    Int.negSucc 98804, Int.ofNat 184580, Int.negSucc 52936, Int.negSucc 167457, Int.ofNat 196952, Int.negSucc 58177, Int.negSucc 76230, Int.ofNat 107604,
    Int.negSucc 55711, Int.negSucc 7628, Int.ofNat 35052, Int.negSucc 27470, Int.ofNat 8946, Int.ofNat 3079, Int.negSucc 5833, Int.ofNat 3893,
    Int.negSucc 1484, Int.ofNat 149, Int.ofNat 250, Int.negSucc 234, Int.ofNat 132, Int.negSucc 57, Int.ofNat 21, Int.negSucc 6
],
  [
    Int.ofNat 2459109739, Int.negSucc 4720418005, Int.ofNat 4271361402, Int.negSucc 3924037983, Int.ofNat 4040420093, Int.negSucc 4774002483, Int.ofNat 5951118607, Int.negSucc 7121122044,
    Int.ofNat 7757491512, Int.negSucc 7507333677, Int.ofNat 6355972854, Int.negSucc 4621458150, Int.ofNat 2789980998, Int.negSucc 1292986655, Int.ofNat 346394933, Int.ofNat 76388542,
    Int.negSucc 155424213, Int.ofNat 93705568, Int.negSucc 25727946, Int.negSucc 3198201, Int.ofNat 3782610, Int.ofNat 1049658, Int.negSucc 693575, Int.negSucc 2751324,
    Int.ofNat 4413865, Int.negSucc 3189172, Int.ofNat 1020494, Int.ofNat 366731, Int.negSucc 1058262, Int.ofNat 1641026, Int.negSucc 1970615, Int.ofNat 1554587,
    Int.negSucc 137703, Int.negSucc 1158035, Int.ofNat 1541321, Int.negSucc 752392, Int.negSucc 464968, Int.ofNat 869911, Int.negSucc 551349, Int.negSucc 250551,
    Int.ofNat 718792, Int.negSucc 372030, Int.negSucc 81506, Int.ofNat 462088, Int.negSucc 464273, Int.ofNat 39641, Int.ofNat 253310, Int.negSucc 229396,
    Int.ofNat 266064, Int.negSucc 125546, Int.negSucc 204245, Int.ofNat 311995, Int.negSucc 252367, Int.negSucc 95199, Int.ofNat 122861, Int.negSucc 59432,
    Int.ofNat 221712, Int.negSucc 136753, Int.negSucc 136058, Int.ofNat 250708, Int.negSucc 136783, Int.negSucc 49628, Int.ofNat 143152, Int.negSucc 103406,
    Int.ofNat 9783, Int.ofNat 47406, Int.negSucc 46190, Int.ofNat 18158, Int.ofNat 3777, Int.negSucc 10117, Int.ofNat 7155, Int.negSucc 2694,
    Int.ofNat 97, Int.ofNat 669, Int.negSucc 584, Int.ofNat 327, Int.negSucc 143, Int.ofNat 52, Int.negSucc 16, Int.ofNat 4
],
  [
    Int.negSucc 3529021116, Int.ofNat 6652404551, Int.negSucc 5720414583, Int.ofNat 4918307502, Int.negSucc 4815341444, Int.ofNat 5490472210, Int.negSucc 6455703770, Int.ofNat 6950182860,
    Int.negSucc 6402744592, Int.ofNat 4763063326, Int.negSucc 2509770478, Int.ofNat 362913958, Int.ofNat 1094157481, Int.negSucc 1657697819, Int.ofNat 1503721710, Int.negSucc 1002797250,
    Int.ofNat 496038172, Int.negSucc 162987401, Int.ofNat 17692915, Int.ofNat 12828564, Int.negSucc 5447672, Int.negSucc 393815, Int.negSucc 983078, Int.ofNat 2802784,
    Int.negSucc 1515682, Int.negSucc 1165363, Int.ofNat 2622735, Int.negSucc 2394614, Int.ofNat 1601291, Int.negSucc 833340, Int.ofNat 133408, Int.ofNat 811468,
    Int.negSucc 1385446, Int.ofNat 1183571, Int.negSucc 270351, Int.negSucc 673305, Int.ofNat 718765, Int.negSucc 143041, Int.negSucc 589501, Int.ofNat 714054,
    Int.negSucc 93129, Int.negSucc 542079, Int.ofNat 834214, Int.negSucc 510235, Int.negSucc 113696, Int.ofNat 503420, Int.negSucc 523720, Int.ofNat 322033,
    Int.negSucc 1449, Int.negSucc 214670, Int.ofNat 340616, Int.negSucc 303322, Int.negSucc 113949, Int.ofNat 146816, Int.negSucc 36857, Int.ofNat 223141,
    Int.negSucc 196730, Int.negSucc 77895, Int.ofNat 272387, Int.negSucc 223440, Int.ofNat 7056, Int.ofNat 166745, Int.negSucc 163508, Int.ofNat 42435,
    Int.ofNat 56331, Int.negSucc 70108, Int.ofNat 32491, Int.ofNat 3061, Int.negSucc 15337, Int.ofNat 11548, Int.negSucc 4391, Int.ofNat 54,
    Int.ofNat 1209, Int.negSucc 1015, Int.ofNat 547, Int.negSucc 227, Int.ofNat 76, Int.negSucc 21, Int.ofNat 4, Int.negSucc 0
],
  [
    Int.ofNat 1837972325, Int.negSucc 3366302502, Int.ofNat 2649651031, Int.negSucc 2005370575, Int.ofNat 1822701842, Int.negSucc 2109701260, Int.ofNat 2477583249, Int.negSucc 2409192077,
    Int.ofNat 1613618765, Int.negSucc 224021841, Int.negSucc 1284416187, Int.ofNat 2376923200, Int.negSucc 2746338540, Int.ofNat 2430021781, Int.negSucc 1721802336, Int.ofNat 971719789,
    Int.negSucc 415064393, Int.ofNat 113830041, Int.negSucc 5276662, Int.negSucc 9505301, Int.ofNat 1555385, Int.ofNat 1981949, Int.negSucc 786952, Int.ofNat 229254,
    Int.negSucc 1353660, Int.ofNat 2223956, Int.negSucc 1689066, Int.ofNat 376545, Int.ofNat 609737, Int.negSucc 929648, Int.ofNat 892884, Int.negSucc 574317,
    Int.ofNat 87736, Int.ofNat 533944, Int.negSucc 826459, Int.ofNat 421921, Int.ofNat 304249, Int.negSucc 937725, Int.ofNat 797599, Int.negSucc 53961,
    Int.negSucc 617808, Int.ofNat 887436, Int.negSucc 446407, Int.negSucc 195724, Int.ofNat 522705, Int.negSucc 554203, Int.ofNat 245351, Int.ofNat 161394,
    Int.negSucc 279359, Int.ofNat 374174, Int.negSucc 328916, Int.negSucc 145094, Int.ofNat 201100, Int.negSucc 27267, Int.ofNat 186864, Int.negSucc 224345,
    Int.ofNat 3360, Int.ofNat 253281, Int.negSucc 310847, Int.ofNat 98296, Int.ofNat 171041, Int.negSucc 236181, Int.ofNat 95314, Int.ofNat 59483,
    Int.negSucc 100892, Int.ofNat 54116, Int.ofNat 554, Int.negSucc 22338, Int.ofNat 17788, Int.negSucc 6664, Int.negSucc 246, Int.ofNat 2124,
    Int.negSucc 1632, Int.ofNat 784, Int.negSucc 262, Int.ofNat 52, Int.ofNat 3, Int.negSucc 8, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 271250847, Int.negSucc 657949113, Int.ofNat 924038293, Int.negSucc 1165490882, Int.ofNat 1253272425, Int.negSucc 1209523643, Int.ofNat 1189710554, Int.negSucc 1357538216,
    Int.ofNat 1748179836, Int.negSucc 2224746860, Int.ofNat 2556806943, Int.negSucc 2561375916, Int.ofNat 2207120541, Int.negSucc 1618427270, Int.ofNat 992014843, Int.negSucc 490534459,
    Int.ofNat 181295910, Int.negSucc 40174585, Int.negSucc 57627, Int.ofNat 1622798, Int.ofNat 1972502, Int.negSucc 2099796, Int.ofNat 814405, Int.negSucc 374832,
    Int.ofNat 338001, Int.negSucc 27543, Int.negSucc 649287, Int.ofNat 975237, Int.negSucc 654827, Int.ofNat 73266, Int.ofNat 540566, Int.negSucc 752810,
    Int.ofNat 663042, Int.negSucc 234126, Int.negSucc 530238, Int.ofNat 1048134, Int.negSucc 1164885, Int.ofNat 532237, Int.ofNat 522295, Int.negSucc 1165723,
    Int.ofNat 1249099, Int.negSucc 552681, Int.negSucc 384954, Int.ofNat 814106, Int.negSucc 843538, Int.ofNat 399501, Int.ofNat 236841, Int.negSucc 425990,
    Int.ofNat 424473, Int.negSucc 286238, Int.negSucc 207852, Int.ofNat 260845, Int.negSucc 12827, Int.ofNat 124776, Int.negSucc 227113, Int.ofNat 96075,
    Int.ofNat 198641, Int.negSucc 388901, Int.ofNat 218180, Int.ofNat 149835, Int.negSucc 315695, Int.ofNat 170970, Int.ofNat 51996, Int.negSucc 137985,
    Int.ofNat 85814, Int.negSucc 5781, Int.negSucc 31307, Int.ofNat 27068, Int.negSucc 10324, Int.negSucc 696, Int.ofNat 3659, Int.negSucc 2675,
    Int.ofNat 1154, Int.negSucc 270, Int.negSucc 35, Int.ofNat 76, Int.negSucc 47, Int.ofNat 21, Int.negSucc 7, Int.ofNat 2
],
  [
    Int.negSucc 1210398689, Int.ofNat 2400869937, Int.negSucc 2349440962, Int.ofNat 2290400993, Int.negSucc 2254543796, Int.ofNat 2264046153, Int.negSucc 2312075585, Int.ofNat 2354127801,
    Int.negSucc 2319873724, Int.ofNat 2147634444, Int.negSucc 1819686448, Int.ofNat 1378889472, Int.negSucc 911109336, Int.ofNat 506960418, Int.negSucc 222811989, Int.ofNat 65729194,
    Int.negSucc 3899939, Int.negSucc 7244378, Int.ofNat 2632822, Int.ofNat 941096, Int.negSucc 981797, Int.negSucc 134136, Int.ofNat 406192, Int.negSucc 144379,
    Int.negSucc 88714, Int.ofNat 128374, Int.negSucc 182224, Int.ofNat 511718, Int.negSucc 688948, Int.ofNat 625320, Int.negSucc 162780, Int.negSucc 521225,
    Int.ofNat 1023328, Int.negSucc 1354717, Int.ofNat 1086927, Int.negSucc 362415, Int.negSucc 593626, Int.ofNat 1491371, Int.negSucc 1558652, Int.ofNat 930917,
    Int.ofNat 140422, Int.negSucc 1155766, Int.ofNat 1306811, Int.negSucc 844447, Int.ofNat 60972, Int.ofNat 680558, Int.negSucc 771946, Int.ofNat 423713,
    Int.negSucc 89874, Int.negSucc 290962, Int.ofNat 281098, Int.ofNat 32803, Int.ofNat 60043, Int.negSucc 235412, Int.ofNat 192009, Int.ofNat 133021,
    Int.negSucc 458401, Int.ofNat 350545, Int.ofNat 108624, Int.negSucc 394322, Int.ofNat 263692, Int.ofNat 31704, Int.negSucc 177413, Int.ofNat 126926,
    Int.negSucc 17689, Int.negSucc 40881, Int.ofNat 39348, Int.negSucc 15962, Int.negSucc 843, Int.ofNat 5695, Int.negSucc 4215, Int.ofNat 1752,
    Int.negSucc 308, Int.negSucc 166, Int.ofNat 192, Int.negSucc 113, Int.ofNat 50, Int.negSucc 18, Int.ofNat 5, Int.negSucc 1
],
  [
    Int.ofNat 979295233, Int.negSucc 1900758538, Int.ofNat 1760643597, Int.negSucc 1615283172, Int.ofNat 1533433898, Int.negSucc 1527982524, Int.ofNat 1545941310, Int.negSucc 1500774222,
    Int.ofNat 1326704749, Int.negSucc 1019366711, Int.ofNat 639325193, Int.negSucc 279172168, Int.ofNat 16605247, Int.ofNat 117516734, Int.negSucc 142731636, Int.ofNat 106496704,
    Int.negSucc 56206415, Int.ofNat 19495171, Int.negSucc 2653611, Int.negSucc 1120801, Int.ofNat 390033, Int.ofNat 130748, Int.ofNat 375169, Int.negSucc 871449,
    Int.ofNat 1085914, Int.negSucc 886138, Int.ofNat 674562, Int.negSucc 350160, Int.negSucc 227942, Int.ofNat 794060, Int.negSucc 1399157, Int.ofNat 1456466,
    Int.negSucc 1115778, Int.ofNat 369945, Int.ofNat 660070, Int.negSucc 1325760, Int.ofNat 1654462, Int.negSucc 1197061, Int.ofNat 171084, Int.ofNat 743886,
    Int.negSucc 1403962, Int.ofNat 1189858, Int.negSucc 400999, Int.negSucc 313548, Int.ofNat 826362, Int.negSucc 744615, Int.ofNat 174560, Int.ofNat 103561,
    Int.negSucc 268611, Int.ofNat 219666, Int.ofNat 116906, Int.ofNat 23742, Int.negSucc 283778, Int.ofNat 287170, Int.ofNat 87537, Int.negSucc 532205,
    Int.ofNat 480357, Int.ofNat 62169, Int.negSucc 470335, Int.ofNat 365350, Int.ofNat 1135, Int.negSucc 216582, Int.ofNat 175319, Int.negSucc 35431,
    Int.negSucc 49935, Int.ofNat 54081, Int.negSucc 23711, Int.negSucc 357, Int.ofNat 8020, Int.negSucc 6186, Int.ofNat 2589, Int.negSucc 405,
    Int.negSucc 312, Int.ofNat 335, Int.negSucc 194, Int.ofNat 85, Int.negSucc 30, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 437782512, Int.ofNat 826241439, Int.negSucc 708434534, Int.ofNat 590690055, Int.negSucc 532329914, Int.ofNat 541639622, Int.negSucc 571518861, Int.ofNat 551835582,
    Int.negSucc 437780600, Int.ofNat 238436397, Int.negSucc 11582671, Int.negSucc 171700552, Int.ofNat 264326326, Int.negSucc 263015082, Int.ofNat 199849233, Int.negSucc 119027768,
    Int.ofNat 53515886, Int.negSucc 15542613, Int.ofNat 661935, Int.ofNat 2117859, Int.negSucc 1290621, Int.ofNat 827149, Int.negSucc 749354, Int.ofNat 623053,
    Int.negSucc 86490, Int.negSucc 585181, Int.ofNat 1060590, Int.negSucc 1432823, Int.ofNat 1407957, Int.negSucc 1208186, Int.ofNat 586814, Int.ofNat 261390,
    Int.negSucc 1024229, Int.ofNat 1611588, Int.negSucc 1514827, Int.ofNat 956035, Int.negSucc 8886, Int.negSucc 1002997, Int.ofNat 1421511, Int.negSucc 1290151,
    Int.ofNat 509060, Int.ofNat 480836, Int.negSucc 990447, Int.ofNat 984505, Int.negSucc 446059, Int.negSucc 268246, Int.ofNat 483272, Int.negSucc 345084,
    Int.ofNat 40506, Int.ofNat 202695, Int.ofNat 56341, Int.negSucc 390304, Int.ofNat 366943, Int.ofNat 94666, Int.negSucc 624740, Int.ofNat 592313,
    Int.ofNat 30168, Int.negSucc 546269, Int.ofNat 467195, Int.negSucc 34036, Int.negSucc 254907, Int.ofNat 228967, Int.negSucc 58494, Int.negSucc 58149,
    Int.ofNat 71228, Int.negSucc 33823, Int.ofNat 906, Int.ofNat 10697, Int.negSucc 8715, Int.ofNat 3735, Int.negSucc 568, Int.negSucc 496,
    Int.ofNat 521, Int.negSucc 299, Int.ofNat 127, Int.negSucc 43, Int.ofNat 12, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc5_p7 : List (List Int) := [
  [
    Int.ofNat 91349995, Int.negSucc 145716874, Int.ofNat 59903263, Int.ofNat 17308380, Int.negSucc 37821344, Int.negSucc 3106967, Int.ofNat 63791535, Int.negSucc 85748962,
    Int.ofNat 33551446, Int.ofNat 82464459, Int.negSucc 214101493, Int.ofNat 305924830, Int.negSucc 325803581, Int.ofNat 278034531, Int.negSucc 193246631, Int.ofNat 107888691,
    Int.negSucc 45581596, Int.ofNat 12064547, Int.ofNat 129255, Int.negSucc 1752644, Int.ofNat 585639, Int.ofNat 253823, Int.negSucc 679396, Int.ofNat 992873,
    Int.negSucc 1469382, Int.ofNat 1684267, Int.negSucc 1592641, Int.ofNat 1151390, Int.negSucc 426834, Int.negSucc 279467, Int.ofNat 1040651, Int.negSucc 1442948,
    Int.ofNat 1492146, Int.negSucc 1106076, Int.ofNat 288762, Int.ofNat 455061, Int.negSucc 1067197, Int.ofNat 1161793, Int.negSucc 721437, Int.ofNat 150927,
    Int.ofNat 483275, Int.negSucc 690695, Int.ofNat 449391, Int.negSucc 128051, Int.negSucc 203084, Int.ofNat 243427, Int.ofNat 61695, Int.negSucc 165063,
    Int.ofNat 68387, Int.ofNat 192149, Int.negSucc 540744, Int.ofNat 398801, Int.ofNat 182092, Int.negSucc 742531, Int.ofNat 668056, Int.ofNat 35173,
    Int.negSucc 626713, Int.ofNat 558353, Int.negSucc 64185, Int.negSucc 293206, Int.ofNat 284471, Int.negSucc 84779, Int.negSucc 65618, Int.ofNat 90432,
    Int.negSucc 46232, Int.ofNat 2969, Int.ofNat 13826, Int.negSucc 11950, Int.ofNat 5261, Int.negSucc 773, Int.negSucc 773, Int.ofNat 793,
    Int.negSucc 442, Int.ofNat 177, Int.negSucc 51, Int.ofNat 9, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 92076288, Int.negSucc 198962530, Int.ofNat 232059532, Int.negSucc 257733392, Int.ofNat 256340389, Int.negSucc 228959052, Int.ofNat 197232411, Int.negSucc 186637275,
    Int.ofNat 208264276, Int.negSucc 250048315, Int.ofNat 285376194, Int.negSucc 289499864, Int.ofNat 254420283, Int.negSucc 190841398, Int.ofNat 120137634, Int.negSucc 61486034,
    Int.ofNat 24034783, Int.negSucc 6283609, Int.ofNat 932262, Int.negSucc 824489, Int.ofNat 1505594, Int.negSucc 1799546, Int.ofNat 1623904, Int.negSucc 1375424,
    Int.ofNat 992940, Int.negSucc 420989, Int.negSucc 212654, Int.ofNat 896515, Int.negSucc 1275789, Int.ofNat 1429983, Int.negSucc 1209113, Int.ofNat 686780,
    Int.negSucc 72507, Int.negSucc 608581, Int.ofNat 943807, Int.negSucc 954393, Int.ofNat 616474, Int.negSucc 21373, Int.negSucc 375812, Int.ofNat 559678,
    Int.negSucc 377862, Int.negSucc 37354, Int.ofNat 263391, Int.negSucc 265512, Int.negSucc 1932, Int.ofNat 366967, Int.negSucc 361112, Int.ofNat 23162,
    Int.ofNat 429624, Int.negSucc 680453, Int.ofNat 337532, Int.ofNat 360972, Int.negSucc 873911, Int.ofNat 686007, Int.ofNat 95959, Int.negSucc 714552,
    Int.ofNat 626870, Int.negSucc 77244, Int.negSucc 333613, Int.ofNat 337122, Int.negSucc 110249, Int.negSucc 72930, Int.ofNat 110612, Int.negSucc 60198,
    Int.ofNat 5781, Int.ofNat 17255, Int.negSucc 15844, Int.ofNat 7205, Int.negSucc 1049, Int.negSucc 1153, Int.ofNat 1173, Int.negSucc 639,
    Int.ofNat 235, Int.negSucc 51, Int.negSucc 3, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 140501356, Int.ofNat 280579624, Int.negSucc 278441147, Int.ofNat 273170159, Int.negSucc 264540548, Int.ofNat 254452669, Int.negSucc 245307833, Int.ofNat 237457614,
    Int.negSucc 227756862, Int.ofNat 210950894, Int.negSucc 183266479, Int.ofNat 145302347, Int.negSucc 102658498, Int.ofNat 62981668, Int.negSucc 32649963, Int.ofNat 13801079,
    Int.negSucc 4872536, Int.ofNat 1987334, Int.negSucc 1687922, Int.ofNat 1771637, Int.negSucc 1556296, Int.ofNat 1105233, Int.negSucc 511861, Int.negSucc 30851,
    Int.ofNat 637426, Int.negSucc 1094324, Int.ofNat 1406346, Int.negSucc 1439724, Int.ofNat 1161362, Int.negSucc 731885, Int.ofNat 110540, Int.ofNat 396206,
    Int.negSucc 775918, Int.ofNat 888432, Int.negSucc 669378, Int.ofNat 357327, Int.ofNat 48465, Int.negSucc 266626, Int.ofNat 246715, Int.negSucc 143298,
    Int.negSucc 47230, Int.ofNat 50713, Int.ofNat 141364, Int.negSucc 308463, Int.ofNat 376629, Int.negSucc 146020, Int.negSucc 365469, Int.ofNat 699130,
    Int.negSucc 646013, Int.ofNat 145120, Int.ofNat 613379, Int.negSucc 984226, Int.ofNat 623622, Int.ofNat 219944, Int.negSucc 805525, Int.ofNat 660978,
    Int.negSucc 62581, Int.negSucc 378422, Int.ofNat 382264, Int.negSucc 129863, Int.negSucc 81577, Int.ofNat 130593, Int.negSucc 74349, Int.ofNat 8926,
    Int.ofNat 20746, Int.negSucc 20120, Int.ofNat 9496, Int.negSucc 1459, Int.negSucc 1561, Int.ofNat 1628, Int.negSucc 891, Int.ofNat 317,
    Int.negSucc 54, Int.negSucc 20, Int.ofNat 24, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 92877071, Int.negSucc 184444659, Int.ofNat 180363152, Int.negSucc 173683430, Int.ofNat 164402653, Int.negSucc 152880674, Int.ofNat 139057886, Int.negSucc 122986002,
    Int.ofNat 104412662, Int.negSucc 83894246, Int.ofNat 62525132, Int.negSucc 42455332, Int.ofNat 25635582, Int.negSucc 13527778, Int.ofNat 6138175, Int.negSucc 2514352,
    Int.ofNat 1131416, Int.negSucc 649035, Int.ofNat 369789, Int.ofNat 47529, Int.negSucc 427921, Int.ofNat 822460, Int.negSucc 1040471, Int.ofNat 1167264,
    Int.negSucc 1128182, Int.ofNat 906869, Int.negSucc 600211, Int.ofNat 141868, Int.ofNat 223834, Int.negSucc 551389, Int.ofNat 687790, Int.negSucc 616168,
    Int.ofNat 457058, Int.negSucc 135903, Int.negSucc 64894, Int.ofNat 181987, Int.negSucc 170033, Int.negSucc 7245, Int.ofNat 52249, Int.negSucc 42428,
    Int.negSucc 135753, Int.ofNat 410986, Int.negSucc 453980, Int.ofNat 278330, Int.ofNat 161678, Int.negSucc 700605, Int.ofNat 849719, Int.negSucc 522176,
    Int.negSucc 170364, Int.ofNat 886403, Int.negSucc 1022312, Int.ofNat 464083, Int.ofNat 398653, Int.negSucc 885229, Int.ofNat 649154, Int.negSucc 13959,
    Int.negSucc 427501, Int.ofNat 415321, Int.negSucc 139062, Int.negSucc 93182, Int.ofNat 149516, Int.negSucc 87302, Int.ofNat 11701, Int.ofNat 24322,
    Int.negSucc 24573, Int.ofNat 11991, Int.negSucc 1966, Int.negSucc 1986, Int.ofNat 2146, Int.negSucc 1193, Int.ofNat 421, Int.negSucc 61,
    Int.negSucc 39, Int.ofNat 41, Int.negSucc 23, Int.ofNat 9, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 38660929, Int.ofNat 76400209, Int.negSucc 73699776, Int.ofNat 69296856, Int.negSucc 63390758, Int.ofNat 56202882, Int.negSucc 48043624, Int.ofNat 39287307,
    Int.negSucc 30393809, Int.ofNat 21958730, Int.negSucc 14532862, Int.ofNat 8649057, Int.negSucc 4435606, Int.ofNat 1852943, Int.negSucc 404923, Int.negSucc 276757,
    Int.ofNat 697990, Int.negSucc 963997, Int.ofNat 1220813, Int.negSucc 1370022, Int.ofNat 1408622, Int.negSucc 1322659, Int.ofNat 1076715, Int.negSucc 770084,
    Int.ofNat 337424, Int.ofNat 58737, Int.negSucc 451261, Int.ofNat 714633, Int.negSucc 825621, Int.ofNat 809963, Int.negSucc 618253, Int.ofNat 402776,
    Int.negSucc 145698, Int.negSucc 46848, Int.ofNat 141690, Int.negSucc 214297, Int.ofNat 230307, Int.negSucc 301805, Int.ofNat 409977, Int.negSucc 456136,
    Int.ofNat 412517, Int.negSucc 144465, Int.negSucc 308748, Int.ofNat 730332, Int.negSucc 948503, Int.ofNat 727513, Int.negSucc 71207, Int.negSucc 665089,
    Int.ofNat 1102727, Int.negSucc 937802, Int.ofNat 207655, Int.ofNat 605557, Int.negSucc 931110, Int.ofNat 582408, Int.ofNat 68762, Int.negSucc 477248,
    Int.ofNat 431538, Int.negSucc 134152, Int.negSucc 108889, Int.ofNat 166421, Int.negSucc 97607, Int.ofNat 13298, Int.ofNat 28058, Int.negSucc 28971,
    Int.ofNat 14498, Int.negSucc 2500, Int.negSucc 2426, Int.ofNat 2708, Int.negSucc 1535, Int.ofNat 546, Int.negSucc 73, Int.negSucc 61,
    Int.ofNat 61, Int.negSucc 34, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 11114438, Int.negSucc 21816861, Int.ofNat 20757140, Int.negSucc 18971073, Int.ofNat 16732724, Int.negSucc 14039555, Int.ofNat 11238881, Int.negSucc 8363431,
    Int.ofNat 5779174, Int.negSucc 3484665, Int.ofNat 1756818, Int.negSucc 466667, Int.negSucc 294783, Int.ofNat 760731, Int.negSucc 963269, Int.ofNat 1055328,
    Int.negSucc 1080184, Int.ofNat 1012131, Int.negSucc 939863, Int.ofNat 727595, Int.negSucc 559057, Int.ofNat 269177, Int.negSucc 64349, Int.negSucc 170241,
    Int.ofNat 331265, Int.negSucc 397224, Int.ofNat 463692, Int.negSucc 367001, Int.ofNat 362387, Int.negSucc 254933, Int.ofNat 235697, Int.negSucc 247456,
    Int.ofNat 190883, Int.negSucc 216279, Int.ofNat 21752, Int.ofNat 177842, Int.negSucc 453531, Int.ofNat 756591, Int.negSucc 737107, Int.ofNat 567094,
    Int.negSucc 38630, Int.negSucc 642685, Int.ofNat 1052624, Int.negSucc 1146466, Int.ofNat 658614, Int.ofNat 264494, Int.negSucc 960794, Int.ofNat 1246568,
    Int.negSucc 841015, Int.negSucc 119201, Int.ofNat 798518, Int.negSucc 917963, Int.ofNat 457828, Int.ofNat 178199, Int.negSucc 520315, Int.ofNat 426427,
    Int.negSucc 113076, Int.negSucc 128811, Int.ofNat 180140, Int.negSucc 103890, Int.ofNat 12952, Int.ofNat 32025, Int.negSucc 33066, Int.ofNat 16786,
    Int.negSucc 2964, Int.negSucc 2887, Int.ofNat 3292, Int.negSucc 1900, Int.ofNat 685, Int.negSucc 88, Int.negSucc 84, Int.ofNat 84,
    Int.negSucc 48, Int.ofNat 21, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1954057, Int.ofNat 3793646, Int.negSucc 3497647, Int.ofNat 3010398, Int.negSucc 2423124, Int.ofNat 1740902, Int.negSucc 1088459, Int.ofNat 450531,
    Int.ofNat 36772, Int.negSucc 445145, Int.ofNat 649255, Int.negSucc 789591, Int.ofNat 752142, Int.negSucc 711012, Int.ofNat 548267, Int.negSucc 416156,
    Int.ofNat 211605, Int.negSucc 32221, Int.negSucc 155675, Int.ofNat 332889, Int.negSucc 433961, Int.ofNat 536921, Int.negSucc 503472, Int.ofNat 481165,
    Int.negSucc 340438, Int.ofNat 210297, Int.negSucc 72539, Int.negSucc 69031, Int.ofNat 89405, Int.negSucc 139700, Int.ofNat 59769, Int.negSucc 24403,
    Int.ofNat 13781, Int.negSucc 13117, Int.ofNat 169905, Int.negSucc 251180, Int.ofNat 352858, Int.negSucc 332425, Int.ofNat 73197, Int.ofNat 195124,
    Int.negSucc 562225, Int.ofNat 728974, Int.negSucc 523578, Int.ofNat 120479, Int.ofNat 489688, Int.negSucc 942968, Int.ofNat 837607, Int.negSucc 373257,
    Int.negSucc 346579, Int.ofNat 928357, Int.negSucc 826402, Int.ofNat 282197, Int.ofNat 299473, Int.negSucc 546665, Int.ofNat 396678, Int.negSucc 76058,
    Int.negSucc 151681, Int.ofNat 189267, Int.negSucc 105022, Int.ofNat 10107, Int.ofNat 36225, Int.negSucc 36599, Int.ofNat 18619, Int.negSucc 3249,
    Int.negSucc 3380, Int.ofNat 3874, Int.negSucc 2266, Int.ofNat 827, Int.negSucc 104, Int.negSucc 109, Int.ofNat 109, Int.negSucc 64,
    Int.ofNat 28, Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 30499, Int.negSucc 72723, Int.negSucc 3259, Int.ofNat 44467, Int.negSucc 153198, Int.ofNat 200530, Int.negSucc 286857, Int.ofNat 288044,
    Int.negSucc 307463, Int.ofNat 239268, Int.negSucc 184377, Int.ofNat 66517, Int.ofNat 35556, Int.negSucc 158526, Int.ofNat 271430, Int.negSucc 357362,
    Int.ofNat 450684, Int.negSucc 470598, Int.ofNat 519007, Int.negSucc 465143, Int.ofNat 455358, Int.negSucc 355724, Int.ofNat 297211, Int.negSucc 209799,
    Int.ofNat 128314, Int.negSucc 98180, Int.ofNat 11350, Int.negSucc 14666, Int.negSucc 85982, Int.ofNat 139264, Int.negSucc 257190, Int.ofNat 402655,
    Int.negSucc 463458, Int.ofNat 542665, Int.negSucc 401221, Int.ofNat 172389, Int.ofNat 179878, Int.negSucc 615081, Int.ofNat 834112, Int.negSucc 883218,
    Int.ofNat 558765, Int.ofNat 62455, Int.negSucc 662334, Int.ofNat 1112311, Int.negSucc 1092671, Int.ofNat 524168, Int.ofNat 190097, Int.negSucc 849564,
    Int.ofNat 1060187, Int.negSucc 651645, Int.ofNat 73925, Int.ofNat 412202, Int.negSucc 545913, Int.ofNat 341393, Int.negSucc 25976, Int.negSucc 174821,
    Int.ofNat 192265, Int.negSucc 100287, Int.ofNat 4560, Int.ofNat 40529, Int.negSucc 39303, Int.ofNat 19776, Int.negSucc 3254, Int.negSucc 3911,
    Int.ofNat 4428, Int.negSucc 2610, Int.ofNat 961, Int.negSucc 119, Int.negSucc 135, Int.ofNat 136, Int.negSucc 80, Int.ofNat 37,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_ccc5_p8 : List (List Int) := [
  [
    Int.negSucc 72916, Int.ofNat 173390, Int.negSucc 154298, Int.ofNat 194459, Int.negSucc 185434, Int.ofNat 245636, Int.negSucc 249002, Int.ofNat 331457,
    Int.negSucc 342526, Int.ofNat 436245, Int.negSucc 440558, Int.ofNat 520822, Int.negSucc 500482, Int.ofNat 537045, Int.negSucc 482293, Int.ofNat 451941,
    Int.negSucc 370987, Int.ofNat 271944, Int.negSucc 194960, Int.ofNat 59908, Int.negSucc 29681, Int.negSucc 77442, Int.ofNat 37260, Int.negSucc 56905,
    Int.negSucc 16521, Int.ofNat 81064, Int.negSucc 84515, Int.ofNat 138753, Int.ofNat 13996, Int.negSucc 82745, Int.ofNat 316493, Int.negSucc 476495,
    Int.ofNat 522924, Int.negSucc 534967, Int.ofNat 199798, Int.ofNat 117389, Int.negSucc 562237, Int.ofNat 913028, Int.negSucc 850584, Int.ofNat 630525,
    Int.ofNat 22228, Int.negSucc 713492, Int.ofNat 1060928, Int.negSucc 1112524, Int.ofNat 556972, Int.ofNat 315409, Int.negSucc 828677, Int.ofNat 1046103,
    Int.negSucc 659308, Int.negSucc 138338, Int.ofNat 494496, Int.negSucc 510399, Int.ofNat 263220, Int.ofNat 31716, Int.negSucc 194515, Int.ofNat 187748,
    Int.negSucc 89551, Int.negSucc 3450, Int.ofNat 44646, Int.negSucc 40922, Int.ofNat 20083, Int.negSucc 2906, Int.negSucc 4483, Int.ofNat 4924,
    Int.negSucc 2905, Int.ofNat 1074, Int.negSucc 127, Int.negSucc 163, Int.ofNat 164, Int.negSucc 98, Int.ofNat 45, Int.negSucc 17,
    Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 174003, Int.negSucc 344450, Int.ofNat 350489, Int.negSucc 350807, Int.ofNat 356849, Int.negSucc 361060, Int.ofNat 362687, Int.negSucc 368319,
    Int.ofNat 358561, Int.negSucc 360301, Int.ofNat 331154, Int.negSucc 322477, Int.ofNat 269093, Int.negSucc 245464, Int.ofNat 171485, Int.negSucc 133648,
    Int.ofNat 54896, Int.negSucc 10728, Int.negSucc 46735, Int.ofNat 84119, Int.negSucc 96101, Int.ofNat 115932, Int.negSucc 81132, Int.ofNat 84885,
    Int.negSucc 39556, Int.ofNat 42426, Int.negSucc 42878, Int.ofNat 56627, Int.negSucc 120196, Int.ofNat 126346, Int.negSucc 178550, Int.ofNat 130416,
    Int.negSucc 54834, Int.negSucc 59299, Int.ofNat 248058, Int.negSucc 331171, Int.ofNat 396516, Int.negSucc 300084, Int.ofNat 51933, Int.ofNat 193632,
    Int.negSucc 482484, Int.ofNat 558368, Int.negSucc 388798, Int.ofNat 82639, Int.ofNat 352471, Int.negSucc 626938, Int.ofNat 538491, Int.negSucc 254392,
    Int.negSucc 193057, Int.ofNat 528218, Int.negSucc 438107, Int.ofNat 168880, Int.ofNat 89641, Int.negSucc 206729, Int.ofNat 174860, Int.negSucc 73375,
    Int.negSucc 13229, Int.ofNat 48140, Int.negSucc 41234, Int.ofNat 19438, Int.negSucc 2173, Int.negSucc 5081, Int.ofNat 5335, Int.negSucc 3127,
    Int.ofNat 1151, Int.negSucc 125, Int.negSucc 191, Int.ofNat 190, Int.negSucc 115, Int.ofNat 54, Int.negSucc 21, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 28404, Int.ofNat 33022, Int.negSucc 47425, Int.ofNat 13740, Int.negSucc 20291, Int.negSucc 22338, Int.ofNat 21154, Int.negSucc 69384,
    Int.ofNat 69879, Int.negSucc 116780, Int.ofNat 113941, Int.negSucc 148473, Int.ofNat 136913, Int.negSucc 145807, Int.ofNat 122769, Int.negSucc 96488,
    Int.ofNat 66638, Int.negSucc 8954, Int.negSucc 12025, Int.ofNat 75842, Int.negSucc 64851, Int.ofNat 91770, Int.negSucc 34850, Int.negSucc 9861,
    Int.ofNat 91842, Int.negSucc 191761, Int.ofNat 231663, Int.negSucc 297139, Int.ofNat 219444, Int.negSucc 142518, Int.negSucc 45554, Int.ofNat 255647,
    Int.negSucc 401311, Int.ofNat 535245, Int.negSucc 441055, Int.ofNat 262795, Int.ofNat 50799, Int.negSucc 426288, Int.ofNat 609051, Int.negSucc 672342,
    Int.ofNat 423124, Int.ofNat 32007, Int.negSucc 434519, Int.ofNat 748159, Int.negSucc 708451, Int.ofNat 308066, Int.ofNat 110003, Int.negSucc 507495,
    Int.ofNat 608805, Int.negSucc 334373, Int.ofNat 68664, Int.ofNat 139718, Int.negSucc 208047, Int.ofNat 153659, Int.negSucc 53053, Int.negSucc 23695,
    Int.ofNat 50494, Int.negSucc 40091, Int.ofNat 17831, Int.negSucc 1083, Int.negSucc 5674, Int.ofNat 5632, Int.negSucc 3257, Int.ofNat 1185,
    Int.negSucc 110, Int.negSucc 220, Int.ofNat 215, Int.negSucc 130, Int.ofNat 62, Int.negSucc 24, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 104263, Int.ofNat 224950, Int.negSucc 217509, Int.ofNat 244051, Int.negSucc 241968, Int.ofNat 276931, Int.negSucc 274139, Int.ofNat 312305,
    Int.negSucc 300530, Int.ofNat 332650, Int.negSucc 302784, Int.ofNat 316376, Int.negSucc 262073, Int.ofNat 244987, Int.negSucc 168752, Int.ofNat 116258,
    Int.negSucc 35865, Int.negSucc 40640, Int.ofNat 91414, Int.negSucc 160400, Int.ofNat 145082, Int.negSucc 165110, Int.ofNat 74860, Int.negSucc 23945,
    Int.negSucc 90638, Int.ofNat 180205, Int.negSucc 214999, Int.ofNat 254942, Int.negSucc 131372, Int.ofNat 46569, Int.ofNat 170203, Int.negSucc 329759,
    Int.ofNat 414759, Int.negSucc 454053, Int.ofNat 238412, Int.negSucc 21113, Int.negSucc 310785, Int.ofNat 579969, Int.negSucc 580622, Int.ofNat 477023,
    Int.negSucc 61534, Int.negSucc 387039, Int.ofNat 633913, Int.negSucc 717401, Int.ofNat 401137, Int.ofNat 120154, Int.negSucc 421623, Int.ofNat 598677,
    Int.negSucc 411511, Int.negSucc 25199, Int.ofNat 174742, Int.negSucc 196574, Int.ofNat 125367, Int.negSucc 30503, Int.negSucc 33550, Int.ofNat 51207,
    Int.negSucc 37450, Int.ofNat 15356, Int.ofNat 283, Int.negSucc 6215, Int.ofNat 5790, Int.negSucc 3281, Int.ofNat 1167, Int.negSucc 80,
    Int.negSucc 249, Int.ofNat 237, Int.negSucc 144, Int.ofNat 69, Int.negSucc 28, Int.ofNat 9, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 77295, Int.negSucc 153499, Int.ofNat 156997, Int.negSucc 158905, Int.ofNat 162970, Int.negSucc 167233, Int.ofNat 168802, Int.negSucc 173566,
    Int.ofNat 168664, Int.negSucc 171067, Int.ofNat 155763, Int.negSucc 152599, Int.ofNat 124934, Int.negSucc 113992, Int.ofNat 76665, Int.negSucc 58516,
    Int.ofNat 20947, Int.negSucc 153, Int.negSucc 22829, Int.ofNat 38829, Int.negSucc 34466, Int.ofNat 39955, Int.negSucc 10243, Int.ofNat 7444,
    Int.ofNat 22186, Int.negSucc 21600, Int.ofNat 13532, Int.ofNat 1375, Int.negSucc 59170, Int.ofNat 79972, Int.negSucc 137495, Int.ofNat 130901,
    Int.negSucc 101880, Int.ofNat 42313, Int.ofNat 85592, Int.negSucc 160655, Int.ofNat 246410, Int.negSucc 237810, Int.ofNat 125360, Int.ofNat 5341,
    Int.negSucc 206332, Int.ofNat 309626, Int.negSucc 282218, Int.ofNat 166445, Int.ofNat 72165, Int.negSucc 269940, Int.ofNat 286940, Int.negSucc 212901,
    Int.ofNat 7557, Int.ofNat 189946, Int.negSucc 172554, Int.ofNat 92358, Int.negSucc 8027, Int.negSucc 41500, Int.ofNat 49915, Int.negSucc 33415,
    Int.ofNat 12204, Int.ofNat 1799, Int.negSucc 6648, Int.ofNat 5789, Int.negSucc 3193, Int.ofNat 1096, Int.negSucc 35, Int.negSucc 278,
    Int.ofNat 255, Int.negSucc 154, Int.ofNat 74, Int.negSucc 30, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 22933, Int.negSucc 56163, Int.ofNat 47888, Int.negSucc 60370, Int.ofNat 53267, Int.negSucc 67212, Int.ofNat 59797, Int.negSucc 73273,
    Int.ofNat 63487, Int.negSucc 73105, Int.ofNat 58650, Int.negSucc 59851, Int.ofNat 39180, Int.negSucc 27676, Int.ofNat 1832, Int.ofNat 23387,
    Int.negSucc 48549, Int.ofNat 81281, Int.negSucc 94233, Int.ofNat 118871, Int.negSucc 105891, Int.ofNat 101679, Int.negSucc 56788, Int.ofNat 12015,
    Int.ofNat 49830, Int.negSucc 118376, Int.ofNat 157207, Int.negSucc 198138, Int.ofNat 170285, Int.negSucc 128869, Int.ofNat 33231, Int.ofNat 83072,
    Int.negSucc 173679, Int.ofNat 259182, Int.negSucc 243204, Int.ofNat 177124, Int.negSucc 44823, Int.negSucc 133279, Int.ofNat 238398, Int.negSucc 298985,
    Int.ofNat 227595, Int.negSucc 51150, Int.negSucc 117752, Int.ofNat 273297, Int.negSucc 295449, Int.ofNat 164127, Int.negSucc 14346, Int.negSucc 151163,
    Int.ofNat 218163, Int.negSucc 138486, Int.ofNat 57864, Int.ofNat 12041, Int.negSucc 46492, Int.ofNat 46489, Int.negSucc 28242, Int.ofNat 8647,
    Int.ofNat 3306, Int.negSucc 6914, Int.ofNat 5619, Int.negSucc 2996, Int.ofNat 977, Int.ofNat 21, Int.negSucc 304, Int.ofNat 268,
    Int.negSucc 161, Int.ofNat 78, Int.negSucc 32, Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 74854, Int.ofNat 158086, Int.negSucc 152156, Int.ofNat 163441, Int.negSucc 158068, Int.ofNat 171134, Int.negSucc 163096, Int.ofNat 175014,
    Int.negSucc 160065, Int.ofNat 166116, Int.negSucc 139992, Int.ofNat 134475, Int.negSucc 95074, Int.ofNat 73548, Int.negSucc 24289, Int.negSucc 12624,
    Int.ofNat 59625, Int.negSucc 102200, Int.ofNat 126490, Int.negSucc 155169, Int.ofNat 136186, Int.negSucc 128966, Int.ofNat 63275, Int.negSucc 12807,
    Int.negSucc 68538, Int.ofNat 136795, Int.negSucc 171915, Int.ofNat 201715, Int.negSucc 141251, Int.ofNat 86912, Int.ofNat 40591, Int.negSucc 150446,
    Int.ofNat 224473, Int.negSucc 274154, Int.ofNat 189398, Int.negSucc 86337, Int.negSucc 87510, Int.ofNat 251143, Int.negSucc 290388, Int.ofNat 278930,
    Int.negSucc 103422, Int.negSucc 114901, Int.ofNat 256368, Int.negSucc 340570, Int.ofNat 233275, Int.negSucc 8980, Int.negSucc 132406, Int.ofNat 246389,
    Int.negSucc 199357, Int.ofNat 25416, Int.ofNat 27743, Int.negSucc 47922, Int.ofNat 41094, Int.negSucc 22323, Int.ofNat 5003, Int.ofNat 4643,
    Int.negSucc 6966, Int.ofNat 5284, Int.negSucc 2704, Int.ofNat 819, Int.ofNat 85, Int.negSucc 325, Int.ofNat 275, Int.negSucc 164,
    Int.ofNat 80, Int.negSucc 33, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 54734, Int.negSucc 111765, Int.ofNat 110564, Int.negSucc 114270, Int.ofNat 112925, Int.negSucc 117394, Int.ofNat 113803, Int.negSucc 117400,
    Int.ofNat 108851, Int.negSucc 109092, Int.ofNat 92985, Int.negSucc 87124, Int.ofNat 62419, Int.negSucc 48721, Int.ofNat 17993, Int.ofNat 2384,
    Int.negSucc 31251, Int.ofNat 52662, Int.negSucc 67232, Int.ofNat 80021, Int.negSucc 68909, Int.ofNat 63898, Int.negSucc 27136, Int.ofNat 3783,
    Int.ofNat 38311, Int.negSucc 65454, Int.ofNat 77522, Int.negSucc 83671, Int.ofNat 43242, Int.negSucc 14731, Int.negSucc 52431, Int.ofNat 93722,
    Int.negSucc 116125, Int.ofNat 118943, Int.negSucc 51924, Int.negSucc 7431, Int.ofNat 98292, Int.negSucc 157812, Int.ofNat 143464, Int.negSucc 105202,
    Int.negSucc 15333, Int.ofNat 123584, Int.negSucc 169461, Int.ofNat 171445, Int.negSucc 67988, Int.negSucc 65798, Int.ofNat 119961, Int.negSucc 144765,
    Int.ofNat 74583, Int.ofNat 37828, Int.negSucc 45742, Int.ofNat 34177, Int.negSucc 16143, Int.ofNat 1591, Int.ofNat 5671, Int.negSucc 6778,
    Int.ofNat 4801, Int.negSucc 2338, Int.ofNat 635, Int.ofNat 152, Int.negSucc 341, Int.ofNat 276, Int.negSucc 163, Int.ofNat 79,
    Int.negSucc 33, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_ccc5_p9 : List (List Int) := [
  [
    Int.negSucc 8967, Int.ofNat 16082, Int.negSucc 17953, Int.ofNat 16173, Int.negSucc 17911, Int.ofNat 16195, Int.negSucc 17549, Int.ofNat 15889,
    Int.negSucc 16553, Int.ofNat 15022, Int.negSucc 14741, Int.ofNat 13567, Int.negSucc 12305, Int.ofNat 11875, Int.negSucc 9966, Int.ofNat 10647,
    Int.negSucc 8774, Int.ofNat 10470, Int.negSucc 9303, Int.ofNat 10879, Int.negSucc 10356, Int.ofNat 9490, Int.negSucc 8247, Int.ofNat 2568,
    Int.ofNat 1492, Int.negSucc 11638, Int.ofNat 18907, Int.negSucc 27775, Int.ofNat 33916, Int.negSucc 31936, Int.ofNat 28590, Int.negSucc 11158,
    Int.negSucc 5698, Int.ofNat 27685, Int.negSucc 46515, Int.ofNat 49858, Int.negSucc 46918, Int.ofNat 21290, Int.ofNat 9908, Int.negSucc 38889,
    Int.ofNat 62280, Int.negSucc 55311, Int.ofNat 30603, Int.ofNat 6827, Int.negSucc 46722, Int.ofNat 59738, Int.negSucc 44163, Int.ofNat 14675,
    Int.ofNat 23152, Int.negSucc 40455, Int.ofNat 26404, Int.negSucc 10208, Int.negSucc 1314, Int.ofNat 6293, Int.negSucc 6350, Int.ofNat 4200,
    Int.negSucc 1926, Int.ofNat 439, Int.ofNat 214, Int.negSucc 349, Int.ofNat 270, Int.negSucc 158, Int.ofNat 77, Int.negSucc 32,
    Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20087, Int.ofNat 42889, Int.negSucc 40465, Int.ofNat 43567, Int.negSucc 40965, Int.ofNat 44135, Int.negSucc 40558, Int.ofNat 43009,
    Int.negSucc 37431, Int.ofNat 37931, Int.negSucc 29383, Int.ofNat 26503, Int.negSucc 14653, Int.ofNat 7411, Int.ofNat 6565, Int.negSucc 17644,
    Int.ofNat 30261, Int.negSucc 42045, Int.ofNat 47641, Int.negSucc 54262, Int.ofNat 47215, Int.negSucc 42279, Int.ofNat 21631, Int.negSucc 3270,
    Int.negSucc 22475, Int.ofNat 46147, Int.negSucc 59575, Int.ofNat 70778, Int.negSucc 56671, Int.ofNat 40083, Int.negSucc 3359, Int.negSucc 34092,
    Int.ofNat 62021, Int.negSucc 84912, Int.ofNat 71122, Int.negSucc 46147, Int.negSucc 306, Int.ofNat 53296, Int.negSucc 76561, Int.ofNat 86867,
    Int.negSucc 52505, Int.negSucc 4330, Int.ofNat 48541, Int.negSucc 85159, Int.ofNat 74460, Int.negSucc 25255, Int.negSucc 12457, Int.ofNat 51180,
    Int.negSucc 53654, Int.ofNat 18534, Int.negSucc 4970, Int.negSucc 3517, Int.ofNat 6470, Int.negSucc 5710, Int.ofNat 3523, Int.negSucc 1496,
    Int.ofNat 248, Int.ofNat 267, Int.negSucc 348, Int.ofNat 258, Int.negSucc 149, Int.ofNat 72, Int.negSucc 30, Int.ofNat 11,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 23843, Int.negSucc 49443, Int.ofNat 47876, Int.negSucc 49936, Int.ofNat 48042, Int.negSucc 50092, Int.ofNat 46994, Int.negSucc 48273,
    Int.ofNat 42862, Int.negSucc 42236, Int.ofNat 33498, Int.negSucc 29749, Int.ofNat 17411, Int.negSucc 9857, Int.negSucc 4704, Int.ofNat 15269,
    Int.negSucc 28287, Int.ofNat 38771, Int.negSucc 44421, Int.ofNat 49624, Int.negSucc 42524, Int.ofNat 37407, Int.negSucc 17364, Int.ofNat 1411,
    Int.ofNat 22236, Int.negSucc 41057, Int.ofNat 51132, Int.negSucc 58029, Int.ofNat 41643, Int.negSucc 26095, Int.negSucc 8326, Int.ofNat 37410,
    Int.negSucc 57665, Int.ofNat 70676, Int.negSucc 49743, Int.ofNat 24479, Int.ofNat 19011, Int.negSucc 59242, Int.ofNat 68860, Int.negSucc 67156,
    Int.ofNat 24865, Int.ofNat 26121, Int.negSucc 57930, Int.ofNat 77685, Int.negSucc 51293, Int.negSucc 242, Int.ofNat 28833, Int.negSucc 53568,
    Int.ofNat 40504, Int.negSucc 760, Int.negSucc 4927, Int.ofNat 6224, Int.negSucc 4913, Int.ofNat 2817, Int.negSucc 1080, Int.ofNat 76,
    Int.ofNat 307, Int.negSucc 338, Int.ofNat 241, Int.negSucc 137, Int.ofNat 66, Int.negSucc 28, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14345, Int.ofNat 29286, Int.negSucc 28738, Int.ofNat 29451, Int.negSucc 28655, Int.ofNat 29313, Int.negSucc 27767, Int.ofNat 27970,
    Int.negSucc 25045, Int.ofNat 24219, Int.negSucc 19357, Int.ofNat 16927, Int.negSucc 10014, Int.ofNat 5739, Int.ofNat 2391, Int.negSucc 7961,
    Int.ofNat 15148, Int.negSucc 20332, Int.ofNat 23347, Int.negSucc 25564, Int.ofNat 21584, Int.negSucc 18608, Int.ofNat 7830, Int.ofNat 81,
    Int.negSucc 12253, Int.ofNat 20783, Int.negSucc 25078, Int.ofNat 27251, Int.negSucc 17492, Int.ofNat 9342, Int.ofNat 8630, Int.negSucc 21518,
    Int.ofNat 29898, Int.negSucc 33499, Int.ofNat 19646, Int.negSucc 5843, Int.negSucc 16782, Int.ofNat 34146, Int.negSucc 34668, Int.ofNat 29621,
    Int.negSucc 3931, Int.negSucc 21591, Int.ofNat 34541, Int.negSucc 39459, Int.ofNat 19756, Int.ofNat 8813, Int.negSucc 21012, Int.ofNat 29678,
    Int.negSucc 17316, Int.negSucc 5561, Int.ofNat 5629, Int.negSucc 4026, Int.ofNat 2129, Int.negSucc 702, Int.negSucc 67, Int.ofNat 329,
    Int.negSucc 319, Int.ofNat 219, Int.negSucc 123, Int.ofNat 59, Int.negSucc 25, Int.ofNat 9, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4231, Int.negSucc 8390, Int.ofNat 8452, Int.negSucc 8389, Int.ofNat 8361, Int.negSucc 8266, Int.ofNat 8011, Int.negSucc 7796,
    Int.ofNat 7146, Int.negSucc 6695, Int.ofNat 5508, Int.negSucc 4731, Int.ofNat 2993, Int.negSucc 1900, Int.negSucc 148, Int.ofNat 1367,
    Int.negSucc 3150, Int.ofNat 4103, Int.negSucc 4818, Int.ofNat 5038, Int.negSucc 4066, Int.ofNat 3319, Int.negSucc 875, Int.negSucc 478,
    Int.ofNat 2921, Int.negSucc 3886, Int.ofNat 4160, Int.negSucc 3725, Int.ofNat 857, Int.ofNat 874, Int.negSucc 4721, Int.ofNat 5980,
    Int.negSucc 6338, Int.ofNat 5026, Int.negSucc 99, Int.negSucc 3318, Int.ofNat 8216, Int.negSucc 9650, Int.ofNat 6862, Int.negSucc 3025,
    Int.negSucc 4985, Int.ofNat 9944, Int.negSucc 10532, Int.ofNat 8160, Int.negSucc 12, Int.negSucc 7420, Int.ofNat 8532, Int.negSucc 7841,
    Int.ofNat 1635, Int.ofNat 4791, Int.negSucc 3125, Int.ofNat 1500, Int.negSucc 382, Int.negSucc 175, Int.ofNat 334, Int.negSucc 293,
    Int.ofNat 194, Int.negSucc 107, Int.ofNat 51, Int.negSucc 22, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1318, Int.negSucc 2905, Int.ofNat 2647, Int.negSucc 2933, Int.ofNat 2654, Int.negSucc 2933, Int.ofNat 2579, Int.negSucc 2791,
    Int.ofNat 2292, Int.negSucc 2344, Int.ofNat 1638, Int.negSucc 1416, Int.ofNat 486, Int.ofNat 86, Int.negSucc 1149, Int.ofNat 2032,
    Int.negSucc 2964, Int.ofNat 3901, Int.negSucc 4276, Int.ofNat 4774, Int.negSucc 4157, Int.ofNat 3662, Int.negSucc 1955, Int.ofNat 275,
    Int.ofNat 1903, Int.negSucc 4096, Int.ofNat 5396, Int.negSucc 6534, Int.ofNat 5647, Int.negSucc 4261, Int.ofNat 1320, Int.ofNat 2171,
    Int.negSucc 4885, Int.ofNat 7400, Int.negSucc 7022, Int.ofNat 5269, Int.negSucc 1723, Int.negSucc 3136, Int.ofNat 5909, Int.negSucc 7711,
    Int.ofNat 6021, Int.negSucc 1622, Int.negSucc 2347, Int.ofNat 6278, Int.negSucc 6826, Int.ofNat 3678, Int.negSucc 577, Int.negSucc 3049,
    Int.ofNat 4356, Int.negSucc 2277, Int.ofNat 960, Int.negSucc 129, Int.negSucc 246, Int.ofNat 323, Int.negSucc 261, Int.ofNat 168,
    Int.negSucc 91, Int.ofNat 43, Int.negSucc 18, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2774, Int.ofNat 5779, Int.negSucc 5547, Int.ofNat 5788, Int.negSucc 5495, Int.ofNat 5710, Int.negSucc 5257, Int.ofNat 5358,
    Int.negSucc 4621, Int.ofNat 4479, Int.negSucc 3351, Int.ofNat 2832, Int.negSucc 1299, Int.ofNat 339, Int.ofNat 1416, Int.negSucc 2700,
    Int.ofNat 4217, Int.negSucc 5432, Int.ofNat 6013, Int.negSucc 6520, Int.ofNat 5533, Int.negSucc 4727, Int.ofNat 2167, Int.negSucc 14,
    Int.negSucc 2987, Int.ofNat 5468, Int.negSucc 6833, Int.ofNat 7767, Int.negSucc 5892, Int.ofNat 3907, Int.ofNat 315, Int.negSucc 4174,
    Int.ofNat 6968, Int.negSucc 8977, Int.ofNat 6934, Int.negSucc 4066, Int.negSucc 1062, Int.ofNat 6280, Int.negSucc 8042, Int.ofNat 8524,
    Int.negSucc 4183, Int.negSucc 1727, Int.ofNat 5748, Int.negSucc 8772, Int.ofNat 6559, Int.negSucc 1058, Int.negSucc 2226, Int.ofNat 5489,
    Int.negSucc 4651, Int.ofNat 528, Int.ofNat 52, Int.negSucc 282, Int.ofNat 299, Int.negSucc 226, Int.ofNat 141, Int.negSucc 76,
    Int.ofNat 36, Int.negSucc 15, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2262, Int.negSucc 4662, Int.ofNat 4516, Int.negSucc 4656, Int.ofNat 4454, Int.negSucc 4568, Int.ofNat 4233, Int.negSucc 4255,
    Int.ofNat 3689, Int.negSucc 3525, Int.ofNat 2648, Int.negSucc 2206, Int.ofNat 1011, Int.negSucc 256, Int.negSucc 1107, Int.ofNat 2070,
    Int.negSucc 3237, Int.ofNat 4108, Int.negSucc 4537, Int.ofNat 4852, Int.negSucc 4073, Int.ofNat 3427, Int.negSucc 1469, Int.negSucc 105,
    Int.ofNat 2337, Int.negSucc 4060, Int.ofNat 4979, Int.negSucc 5524, Int.ofNat 3989, Int.negSucc 2491, Int.negSucc 680, Int.ofNat 3340,
    Int.negSucc 5216, Int.ofNat 6396, Int.negSucc 4569, Int.ofNat 2359, Int.ofNat 1482, Int.negSucc 5025, Int.ofNat 5900, Int.negSucc 5851,
    Int.ofNat 2237, Int.ofNat 2071, Int.negSucc 4723, Int.ofNat 6459, Int.negSucc 4218, Int.negSucc 47, Int.ofNat 2226, Int.negSucc 4266,
    Int.ofNat 3100, Int.ofNat 168, Int.negSucc 288, Int.ofNat 265, Int.negSucc 190, Int.ofNat 115, Int.negSucc 61, Int.ofNat 29,
    Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LHA_ccc5_M : List (List Int) := st_LHA_ccc5_p0 ++ st_LHA_ccc5_p1 ++ st_LHA_ccc5_p2 ++ st_LHA_ccc5_p3 ++ st_LHA_ccc5_p4 ++ st_LHA_ccc5_p5 ++ st_LHA_ccc5_p6 ++ st_LHA_ccc5_p7 ++ st_LHA_ccc5_p8 ++ st_LHA_ccc5_p9
def st_LHA_ccc5 : List (List Int) × Nat := (st_LHA_ccc5_M, 147168695191572)
private theorem cert_LHA_ccc5_s0 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 0 (st_LHA_ccc5).1 2683713208199 = true := by decide +kernel
private theorem cert_LHA_ccc5_s1 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 16 (st_LHA_ccc5).1 18291485041 = true := by decide +kernel
private theorem cert_LHA_ccc5_s2 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 32 (st_LHA_ccc5).1 94409771 = true := by decide +kernel
private theorem cert_LHA_ccc5_s3 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 48 (st_LHA_ccc5).1 33702301 = true := by decide +kernel
private theorem cert_LHA_ccc5_s4 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 64 (st_LHA_ccc5).1 6511257 = true := by decide +kernel
private theorem cert_LHA_ccc5_sj :
    bsCheckConv80Join (bsPrepC2 false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_LHA_ccc5 2683713208199 18291485041 94409771 33702301 6511257 = true := by decide +kernel

theorem cert_LHA_ccc5 :
    bTube2DEq (fStageC2Chunk false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_ccc5 = true :=
  cert_fStageC2Chunk_split5 false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs st_LHA_ccc5
    2683713208199 18291485041 94409771 33702301 6511257 cert_LHA_ccc5_s0 cert_LHA_ccc5_s1 cert_LHA_ccc5_s2 cert_LHA_ccc5_s3 cert_LHA_ccc5_s4 cert_LHA_ccc5_sj

end TruthMines.UnconditionalPrimeGaps

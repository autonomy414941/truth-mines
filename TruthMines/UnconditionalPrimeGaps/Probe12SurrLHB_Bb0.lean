import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_bxc4_p0 : List (List Int) := [
  [
    Int.ofNat 84287563412, Int.negSucc 146708166353, Int.ofNat 90503382920, Int.negSucc 23307464547, Int.negSucc 29304477875, Int.ofNat 51496839330, Int.negSucc 43030813272, Int.ofNat 16644281304,
    Int.ofNat 10453132020, Int.negSucc 25545945736, Int.ofNat 25124962695, Int.negSucc 13891686602, Int.ofNat 17466521, Int.ofNat 9857784772, Int.negSucc 13229066530, Int.ofNat 11371379840,
    Int.negSucc 7248641419, Int.ofNat 3425614980, Int.negSucc 1071549078, Int.ofNat 113485906, Int.ofNat 63648810, Int.negSucc 9331756, Int.negSucc 23548678, Int.ofNat 8683199,
    Int.ofNat 9517497, Int.negSucc 9238177, Int.negSucc 248436, Int.ofNat 4962576, Int.negSucc 2511173, Int.negSucc 1303710, Int.ofNat 2039307, Int.negSucc 289924,
    Int.negSucc 1134070, Int.ofNat 893607, Int.ofNat 198541, Int.negSucc 781642, Int.ofNat 478674, Int.ofNat 161161, Int.negSucc 446749, Int.ofNat 250628,
    Int.ofNat 66101, Int.negSucc 206146, Int.ofNat 94272, Int.ofNat 49066, Int.negSucc 58705, Int.negSucc 1267, Int.ofNat 54088, Int.negSucc 12945,
    Int.negSucc 63009, Int.ofNat 59714, Int.ofNat 5266, Int.negSucc 79356, Int.ofNat 69977, Int.ofNat 22863, Int.negSucc 86159, Int.ofNat 64375,
    Int.ofNat 46592, Int.negSucc 108326, Int.negSucc 6185, Int.ofNat 80047, Int.negSucc 3944, Int.negSucc 3452, Int.ofNat 9817, Int.negSucc 48751,
    Int.negSucc 22569, Int.ofNat 29416, Int.ofNat 8785, Int.ofNat 6848, Int.ofNat 12208, Int.negSucc 9127, Int.negSucc 3218, Int.negSucc 1218,
    Int.negSucc 3510, Int.ofNat 1520, Int.negSucc 704, Int.ofNat 635, Int.negSucc 7, Int.ofNat 112, Int.ofNat 15, Int.ofNat 11
],
  [
    Int.ofNat 56978529924, Int.negSucc 102473912058, Int.ofNat 72753353039, Int.negSucc 36563237049, Int.ofNat 6854511670, Int.ofNat 8218173000, Int.negSucc 8228496745, Int.negSucc 810393516,
    Int.ofNat 10653326120, Int.negSucc 15241303078, Int.ofNat 12991451909, Int.negSucc 6257947497, Int.negSucc 1032679307, Int.ofNat 5826293025, Int.negSucc 7156331186, Int.ofNat 5884482065,
    Int.negSucc 3609436752, Int.ofNat 1626325342, Int.negSucc 468757604, Int.ofNat 36086248, Int.ofNat 21300168, Int.ofNat 11430506, Int.negSucc 18293911, Int.ofNat 669685,
    Int.ofNat 11570076, Int.negSucc 8340381, Int.negSucc 1053831, Int.ofNat 5841703, Int.negSucc 4121508, Int.ofNat 188003, Int.ofNat 1956163, Int.negSucc 1690350,
    Int.ofNat 560182, Int.ofNat 158579, Int.negSucc 237635, Int.ofNat 156772, Int.negSucc 186662, Int.ofNat 287201, Int.negSucc 254353, Int.ofNat 11928,
    Int.ofNat 258205, Int.negSucc 390290, Int.ofNat 226579, Int.ofNat 87695, Int.negSucc 315349, Int.ofNat 315298, Int.negSucc 39959, Int.negSucc 217290,
    Int.ofNat 263020, Int.negSucc 100670, Int.negSucc 150276, Int.ofNat 191009, Int.negSucc 44292, Int.negSucc 73811, Int.ofNat 93622, Int.negSucc 13973,
    Int.negSucc 12112, Int.negSucc 7742, Int.negSucc 86086, Int.ofNat 48883, Int.ofNat 125654, Int.negSucc 17768, Int.negSucc 66236, Int.negSucc 31760,
    Int.negSucc 35744, Int.ofNat 10938, Int.ofNat 49394, Int.ofNat 16320, Int.ofNat 3159, Int.ofNat 139, Int.negSucc 13478, Int.negSucc 4325,
    Int.negSucc 1794, Int.negSucc 1645, Int.ofNat 1578, Int.negSucc 249, Int.ofNat 636, Int.negSucc 16, Int.ofNat 108, Int.negSucc 0
],
  [
    Int.negSucc 139451088071, Int.ofNat 237786057844, Int.negSucc 132457246911, Int.ofNat 7603932166, Int.ofNat 88065572302, Int.negSucc 124837420757, Int.ofNat 103068289042, Int.negSucc 47849096022,
    Int.negSucc 7567541882, Int.ofNat 38995970764, Int.negSucc 40143714393, Int.ofNat 20401868750, Int.ofNat 4438714507, Int.negSucc 21763518387, Int.ofNat 26963136276, Int.negSucc 22583248179,
    Int.ofNat 14253876464, Int.negSucc 6742546774, Int.ofNat 2146114535, Int.negSucc 249121044, Int.negSucc 136872972, Int.ofNat 51130826, Int.ofNat 22699777, Int.negSucc 16611155,
    Int.negSucc 4354501, Int.ofNat 5325785, Int.ofNat 2864965, Int.negSucc 4287792, Int.negSucc 855339, Int.ofNat 3997316, Int.negSucc 1896670, Int.negSucc 1703563,
    Int.ofNat 2550617, Int.negSucc 523362, Int.negSucc 1428393, Int.ofNat 1433153, Int.ofNat 2242, Int.negSucc 1084386, Int.ofNat 848040, Int.ofNat 87020,
    Int.negSucc 713751, Int.ofNat 523786, Int.ofNat 69433, Int.negSucc 390480, Int.ofNat 239833, Int.ofNat 78133, Int.negSucc 162633, Int.ofNat 23724,
    Int.ofNat 122950, Int.negSucc 54194, Int.negSucc 155483, Int.ofNat 131494, Int.ofNat 64447, Int.negSucc 161278, Int.ofNat 102693, Int.ofNat 83199,
    Int.negSucc 153107, Int.ofNat 24249, Int.ofNat 38497, Int.negSucc 80672, Int.ofNat 114067, Int.ofNat 94897, Int.negSucc 138855, Int.negSucc 62372,
    Int.ofNat 36015, Int.negSucc 20954, Int.ofNat 30671, Int.ofNat 50942, Int.negSucc 16961, Int.negSucc 510, Int.negSucc 3406, Int.negSucc 13531,
    Int.ofNat 2996, Int.negSucc 2727, Int.ofNat 1102, Int.ofNat 490, Int.ofNat 114, Int.ofNat 249, Int.negSucc 5, Int.ofNat 40
],
  [
    Int.negSucc 156118451057, Int.ofNat 285861886605, Int.negSucc 215552712603, Int.ofNat 123915758556, Int.negSucc 37793404535, Int.negSucc 22229933662, Int.ofNat 48372950326, Int.negSucc 45830218595,
    Int.ofNat 27586904519, Int.negSucc 7294483612, Int.negSucc 6147408161, Int.ofNat 10338662312, Int.negSucc 7774057031, Int.ofNat 2724585685, Int.ofNat 1417158619, Int.negSucc 3265651070,
    Int.ofNat 3135012762, Int.negSucc 2066785962, Int.ofNat 976004114, Int.negSucc 287987359, Int.ofNat 7628396, Int.ofNat 39455734, Int.negSucc 13804579, Int.negSucc 6981742,
    Int.ofNat 9570189, Int.negSucc 4112327, Int.negSucc 738821, Int.ofNat 2631262, Int.negSucc 2412251, Int.ofNat 1161387, Int.ofNat 208273, Int.negSucc 988101,
    Int.ofNat 942136, Int.negSucc 347928, Int.negSucc 147793, Int.ofNat 275099, Int.negSucc 115080, Int.negSucc 10786, Int.negSucc 45937, Int.ofNat 131230,
    Int.negSucc 114331, Int.negSucc 62374, Int.ofNat 195385, Int.negSucc 157915, Int.negSucc 14648, Int.ofNat 175320, Int.negSucc 125462, Int.negSucc 21201,
    Int.ofNat 124071, Int.negSucc 92213, Int.negSucc 66973, Int.ofNat 95695, Int.negSucc 569, Int.negSucc 51712, Int.ofNat 43675, Int.ofNat 25565,
    Int.negSucc 25824, Int.negSucc 31466, Int.negSucc 43594, Int.ofNat 34290, Int.ofNat 105695, Int.ofNat 8978, Int.negSucc 78335, Int.negSucc 46245,
    Int.negSucc 14766, Int.ofNat 9024, Int.ofNat 40590, Int.ofNat 24824, Int.negSucc 381, Int.negSucc 3173, Int.negSucc 9365, Int.negSucc 6593,
    Int.negSucc 1171, Int.negSucc 962, Int.ofNat 790, Int.ofNat 347, Int.ofNat 287, Int.ofNat 136, Int.ofNat 42, Int.ofNat 20
],
  [
    Int.ofNat 20616560868, Int.negSucc 16039096259, Int.negSucc 46207215188, Int.ofNat 112944669748, Int.negSucc 150233409887, Int.ofNat 140439708199, Int.negSucc 89845359107, Int.ofNat 22891974575,
    Int.ofNat 32225410308, Int.negSucc 57603819025, Int.ofNat 51900455344, Int.negSucc 27057414921, Int.negSucc 667831433, Int.ofNat 19299251093, Int.negSucc 25058781579, Int.ofNat 21042233171,
    Int.negSucc 13087760433, Int.ofNat 5966154194, Int.negSucc 1715392562, Int.ofNat 73459824, Int.ofNat 163279737, Int.negSucc 20689561, Int.negSucc 50456947, Int.ofNat 20561369,
    Int.ofNat 16957461, Int.negSucc 18047947, Int.ofNat 210643, Int.ofNat 9252905, Int.negSucc 4947409, Int.negSucc 2491844, Int.ofNat 4356540, Int.negSucc 1239807,
    Int.negSucc 1758730, Int.ofNat 1875198, Int.negSucc 210048, Int.negSucc 896315, Int.ofNat 645385, Int.ofNat 184763, Int.negSucc 514622, Int.ofNat 146006,
    Int.ofNat 303781, Int.negSucc 380017, Int.ofNat 28199, Int.ofNat 294661, Int.negSucc 256568, Int.ofNat 14654, Int.ofNat 210609, Int.negSucc 176737,
    Int.negSucc 31426, Int.ofNat 141272, Int.negSucc 100363, Int.negSucc 57918, Int.ofNat 134082, Int.negSucc 28743, Int.negSucc 97196, Int.ofNat 120969,
    Int.ofNat 35976, Int.negSucc 172162, Int.negSucc 1871, Int.ofNat 131967, Int.ofNat 12442, Int.negSucc 7331, Int.negSucc 6181, Int.negSucc 86004,
    Int.negSucc 33177, Int.ofNat 51510, Int.ofNat 21799, Int.ofNat 14862, Int.ofNat 17764, Int.negSucc 16030, Int.negSucc 6837, Int.negSucc 3051,
    Int.negSucc 5525, Int.ofNat 2348, Int.negSucc 922, Int.ofNat 1070, Int.ofNat 35, Int.ofNat 195, Int.ofNat 28, Int.ofNat 19
],
  [
    Int.ofNat 169684879186, Int.negSucc 295807366290, Int.ofNat 183149556208, Int.negSucc 46464053878, Int.negSucc 64098424117, Int.ofNat 116050679036, Int.negSucc 106313853538, Int.ofNat 57274150267,
    Int.negSucc 1496570986, Int.negSucc 35167989473, Int.ofNat 43267599322, Int.negSucc 29071551899, Int.ofNat 6595876120, Int.ofNat 11549406492, Int.negSucc 19498609095, Int.ofNat 18236263851,
    Int.negSucc 12311691980, Int.ofNat 6160982245, Int.negSucc 2100508487, Int.ofNat 311713632, Int.ofNat 94466027, Int.negSucc 30839208, Int.negSucc 33643979, Int.ofNat 18110476,
    Int.ofNat 12922490, Int.negSucc 16719867, Int.ofNat 2115785, Int.ofNat 7991286, Int.negSucc 6344782, Int.ofNat 200846, Int.ofNat 2741996, Int.negSucc 1624209,
    Int.negSucc 199622, Int.ofNat 513250, Int.ofNat 241808, Int.negSucc 614778, Int.ofNat 144864, Int.ofNat 558625, Int.negSucc 730833, Int.ofNat 268394,
    Int.ofNat 314042, Int.negSucc 576667, Int.ofNat 341707, Int.ofNat 75400, Int.negSucc 321430, Int.ofNat 313335, Int.negSucc 55947, Int.negSucc 163185,
    Int.ofNat 194286, Int.negSucc 101087, Int.negSucc 69049, Int.ofNat 119780, Int.negSucc 44341, Int.negSucc 11692, Int.ofNat 28424, Int.negSucc 6156,
    Int.ofNat 41406, Int.negSucc 73545, Int.negSucc 84785, Int.ofNat 122343, Int.ofNat 87900, Int.negSucc 56817, Int.negSucc 32504, Int.negSucc 37440,
    Int.negSucc 47893, Int.ofNat 36237, Int.ofNat 45834, Int.ofNat 4414, Int.ofNat 10863, Int.negSucc 5661, Int.negSucc 13984, Int.negSucc 1049,
    Int.negSucc 3841, Int.ofNat 77, Int.ofNat 956, Int.negSucc 36, Int.ofNat 558, Int.negSucc 31, Int.ofNat 105, Int.negSucc 7
],
  [
    Int.ofNat 133373483399, Int.negSucc 265000596017, Int.ofNat 255542188600, Int.negSucc 229244589319, Int.ofNat 180118655507, Int.negSucc 112072375991, Int.ofNat 39474545681, Int.ofNat 19088197222,
    Int.negSucc 49911523130, Int.ofNat 50510232878, Int.negSucc 29690028059, Int.ofNat 1981859227, Int.ofNat 19727793645, Int.negSucc 29165306769, Int.ofNat 27235900070, Int.negSucc 19083773609,
    Int.ofNat 10201672267, Int.negSucc 3872988515, Int.ofNat 735106001, Int.ofNat 187553171, Int.negSucc 169488250, Int.ofNat 15575114, Int.ofNat 27624552, Int.negSucc 4270467,
    Int.negSucc 9687149, Int.ofNat 844971, Int.ofNat 8396130, Int.negSucc 5269280, Int.negSucc 3376327, Int.ofNat 6623019, Int.negSucc 2811068, Int.negSucc 2181664,
    Int.ofNat 3408481, Int.negSucc 1143185, Int.negSucc 1145502, Int.ofNat 1375351, Int.negSucc 95120, Int.negSucc 873383, Int.ofNat 587762, Int.ofNat 286126,
    Int.negSucc 742731, Int.ofNat 359070, Int.ofNat 322811, Int.negSucc 554034, Int.ofNat 202131, Int.ofNat 283875, Int.negSucc 359658, Int.ofNat 49430,
    Int.ofNat 262099, Int.negSucc 228230, Int.negSucc 103833, Int.ofNat 237877, Int.negSucc 65121, Int.negSucc 131558, Int.ofNat 172682, Int.ofNat 2983,
    Int.negSucc 142428, Int.ofNat 59741, Int.ofNat 1254, Int.negSucc 51113, Int.ofNat 137461, Int.ofNat 41871, Int.negSucc 144238, Int.negSucc 34161,
    Int.ofNat 28487, Int.negSucc 16599, Int.ofNat 42992, Int.ofNat 38680, Int.negSucc 20756, Int.ofNat 3525, Int.negSucc 8180, Int.negSucc 10791,
    Int.ofNat 4017, Int.negSucc 3834, Int.ofNat 2468, Int.negSucc 387, Int.ofNat 530, Int.ofNat 27, Int.ofNat 60, Int.ofNat 9
],
  [
    Int.negSucc 58118464154, Int.ofNat 76249537304, Int.ofNat 24544892320, Int.negSucc 138807870925, Int.ofNat 215586321958, Int.negSucc 225211250544, Int.ofNat 171117287295, Int.negSucc 83664596750,
    Int.ofNat 1593866288, Int.ofNat 47260123923, Int.negSucc 55926913170, Int.ofNat 35865091243, Int.negSucc 6397910673, Int.negSucc 16431826124, Int.ofNat 25798022280, Int.negSucc 23532594838,
    Int.ofNat 15655759963, Int.negSucc 7752024821, Int.ofNat 2611586805, Int.negSucc 358614110, Int.negSucc 159211206, Int.ofNat 80527801, Int.ofNat 15118756, Int.negSucc 19125100,
    Int.negSucc 2962684, Int.ofNat 5841012, Int.ofNat 3107175, Int.negSucc 5396926, Int.negSucc 786320, Int.ofNat 5736340, Int.negSucc 4010529, Int.negSucc 1056345,
    Int.ofNat 3787260, Int.negSucc 2435608, Int.negSucc 323809, Int.ofNat 1628300, Int.negSucc 957964, Int.negSucc 232701, Int.ofNat 546355, Int.negSucc 60609,
    Int.negSucc 396803, Int.ofNat 235486, Int.ofNat 270544, Int.negSucc 471440, Int.ofNat 141682, Int.ofNat 340011, Int.negSucc 408892, Int.ofNat 59927,
    Int.ofNat 322471, Int.negSucc 332883, Int.negSucc 59730, Int.ofNat 304127, Int.negSucc 163496, Int.negSucc 94106, Int.ofNat 221755, Int.negSucc 82187,
    Int.negSucc 111970, Int.ofNat 108954, Int.negSucc 63956, Int.negSucc 34647, Int.ofNat 183791, Int.negSucc 9089, Int.negSucc 153025, Int.ofNat 2956,
    Int.ofNat 12492, Int.negSucc 20893, Int.ofNat 59659, Int.ofNat 26682, Int.negSucc 22148, Int.ofNat 8274, Int.negSucc 12717, Int.negSucc 8338,
    Int.ofNat 4017, Int.negSucc 4243, Int.ofNat 3004, Int.negSucc 716, Int.ofNat 664, Int.negSucc 37, Int.ofNat 74, Int.ofNat 3
]
]

private def st_LHB_bxc4_p1 : List (List Int) := [
  [
    Int.negSucc 177766362989, Int.ofNat 330540126460, Int.negSucc 261743743894, Int.ofNat 165830222292, Int.negSucc 65006261162, Int.negSucc 19508225724, Int.ofNat 73363581240, Int.negSucc 92380980963,
    Int.ofNat 82260246081, Int.negSucc 55079858221, Int.ofNat 24220033667, Int.ofNat 167074541, Int.negSucc 13505028822, Int.ofNat 16507869722, Int.negSucc 13027569019, Int.ofNat 7436249297,
    Int.negSucc 2774979935, Int.ofNat 185511260, Int.ofNat 620435107, Int.negSucc 494833487, Int.ofNat 166438110, Int.ofNat 24815520, Int.negSucc 53923989, Int.ofNat 16743526,
    Int.ofNat 11059286, Int.negSucc 12375016, Int.ofNat 2633019, Int.ofNat 3094830, Int.negSucc 2335605, Int.negSucc 244006, Int.ofNat 1056611, Int.negSucc 188359,
    Int.negSucc 628633, Int.ofNat 570726, Int.negSucc 1733, Int.negSucc 332557, Int.ofNat 255807, Int.negSucc 19326, Int.negSucc 96628, Int.ofNat 29172,
    Int.ofNat 16451, Int.negSucc 10632, Int.negSucc 49710, Int.ofNat 64017, Int.ofNat 19542, Int.negSucc 55277, Int.ofNat 57268, Int.negSucc 2453,
    Int.negSucc 61088, Int.ofNat 39176, Int.negSucc 15962, Int.negSucc 34439, Int.ofNat 73061, Int.negSucc 15141, Int.negSucc 52690, Int.ofNat 87240,
    Int.negSucc 4531, Int.negSucc 134924, Int.ofNat 23658, Int.ofNat 118146, Int.ofNat 18290, Int.negSucc 22281, Int.negSucc 38943, Int.negSucc 68000,
    Int.negSucc 6796, Int.ofNat 46271, Int.ofNat 23596, Int.ofNat 14814, Int.ofNat 5940, Int.negSucc 14371, Int.negSucc 6051, Int.negSucc 3818,
    Int.negSucc 2888, Int.ofNat 1629, Int.negSucc 377, Int.ofNat 877, Int.ofNat 8, Int.ofNat 171, Int.ofNat 6, Int.ofNat 18
],
  [
    Int.negSucc 104612566519, Int.ofNat 228744819352, Int.negSucc 272844899306, Int.ofNat 306996122848, Int.negSucc 297579184621, Int.ofNat 232000871688, Int.negSucc 125996161941, Int.ofNat 14642981866,
    Int.ofNat 66406343455, Int.negSucc 97940973162, Int.ofNat 83437942095, Int.negSucc 43018786753, Int.ofNat 708687962, Int.ofNat 26925471558, Int.negSucc 35365251938, Int.ofNat 29647901593,
    Int.negSucc 18342494791, Int.ofNat 8261764906, Int.negSucc 2267169690, Int.negSucc 27762463, Int.ofNat 325028169, Int.negSucc 78044789, Int.negSucc 62742810, Int.ofNat 42147900,
    Int.ofNat 9774785, Int.negSucc 21116549, Int.ofNat 4465484, Int.ofNat 7491011, Int.negSucc 5193793, Int.negSucc 1419910, Int.ofNat 3246594, Int.negSucc 621779,
    Int.negSucc 1555114, Int.ofNat 1060738, Int.ofNat 558786, Int.negSucc 1099690, Int.ofNat 257835, Int.ofNat 725660, Int.negSucc 794949, Int.ofNat 76622,
    Int.ofNat 542725, Int.negSucc 561720, Int.ofNat 78834, Int.ofNat 326484, Int.negSucc 303624, Int.ofNat 77476, Int.ofNat 138541, Int.negSucc 143483,
    Int.ofNat 2366, Int.ofNat 31480, Int.negSucc 16935, Int.negSucc 8759, Int.ofNat 27156, Int.ofNat 25259, Int.negSucc 61690, Int.ofNat 42179,
    Int.ofNat 62373, Int.negSucc 156024, Int.negSucc 28568, Int.ofNat 195006, Int.ofNat 14119, Int.negSucc 93728, Int.ofNat 697, Int.negSucc 47009,
    Int.negSucc 41663, Int.ofNat 67858, Int.ofNat 32524, Int.negSucc 7799, Int.ofNat 17157, Int.negSucc 15825, Int.negSucc 10981, Int.ofNat 2153,
    Int.negSucc 5992, Int.ofNat 3036, Int.negSucc 579, Int.ofNat 717, Int.ofNat 148, Int.ofNat 67, Int.ofNat 44, Int.ofNat 0
],
  [
    Int.ofNat 55386770428, Int.negSucc 77433800766, Int.negSucc 8687158035, Int.ofNat 112384451238, Int.negSucc 193238677746, Int.ofNat 223103743557, Int.negSucc 196540738733, Int.ofNat 129992819024,
    Int.negSucc 51541824104, Int.negSucc 12539902294, Int.ofNat 47688339904, Int.negSucc 53644801084, Int.ofNat 40328087868, Int.negSucc 20645984084, Int.ofNat 4395621412, Int.ofNat 4341149441,
    Int.negSucc 6351429868, Int.ofNat 4691984114, Int.negSucc 2257675467, Int.ofNat 591607494, Int.ofNat 65566048, Int.negSucc 120852377, Int.ofNat 17242208, Int.ofNat 32845245,
    Int.negSucc 17482066, Int.negSucc 8563182, Int.ofNat 13921192, Int.negSucc 3910647, Int.negSucc 4988138, Int.ofNat 5603833, Int.negSucc 1485670, Int.negSucc 1580631,
    Int.ofNat 1675227, Int.negSucc 336557, Int.negSucc 410185, Int.ofNat 167076, Int.ofNat 332912, Int.negSucc 366677, Int.negSucc 86374, Int.ofNat 462752,
    Int.negSucc 435207, Int.ofNat 18481, Int.ofNat 361763, Int.negSucc 366642, Int.ofNat 85701, Int.ofNat 238292, Int.negSucc 273487, Int.ofNat 50497,
    Int.ofNat 156230, Int.negSucc 186305, Int.negSucc 2267, Int.ofNat 138365, Int.negSucc 69519, Int.negSucc 42040, Int.ofNat 84243, Int.ofNat 5588,
    Int.negSucc 70932, Int.negSucc 35672, Int.ofNat 25150, Int.ofNat 70676, Int.ofNat 51209, Int.negSucc 34983, Int.negSucc 78650, Int.negSucc 35426,
    Int.ofNat 13212, Int.ofNat 28669, Int.ofNat 32444, Int.ofNat 14350, Int.negSucc 8432, Int.negSucc 6086, Int.negSucc 8485, Int.negSucc 4392,
    Int.ofNat 786, Int.negSucc 1037, Int.ofNat 1536, Int.negSucc 196, Int.ofNat 450, Int.negSucc 42, Int.ofNat 67, Int.negSucc 6
],
  [
    Int.ofNat 139510256839, Int.negSucc 275508611264, Int.ofNat 259175431014, Int.negSucc 217838574404, Int.ofNat 144696220124, Int.negSucc 47881923612, Int.negSucc 49493756073, Int.ofNat 119468073053,
    Int.negSucc 143218034953, Int.ofNat 120222288173, Int.negSucc 67389820151, Int.ofNat 9489250021, Int.ofNat 32824789101, Int.negSucc 50680876632, Int.ofNat 47317732791, Int.negSucc 32740336332,
    Int.ofNat 17017170709, Int.negSucc 6003027359, Int.ofNat 744813002, Int.ofNat 593257262, Int.negSucc 351328817, Int.negSucc 15303602, Int.ofNat 94762949, Int.negSucc 18664055,
    Int.negSucc 32693370, Int.ofNat 19124958, Int.ofNat 10162628, Int.negSucc 15725952, Int.ofNat 1583515, Int.ofNat 9728288, Int.negSucc 7807555, Int.negSucc 727562,
    Int.ofNat 5633292, Int.negSucc 3855590, Int.negSucc 353838, Int.ofNat 2385213, Int.negSucc 1416296, Int.negSucc 380052, Int.ofNat 869482, Int.negSucc 130474,
    Int.negSucc 589724, Int.ofNat 413957, Int.ofNat 338565, Int.negSucc 680547, Int.ofNat 249947, Int.ofNat 441430, Int.negSucc 609395, Int.ofNat 132601,
    Int.ofNat 439456, Int.negSucc 507536, Int.negSucc 15236, Int.ofNat 438321, Int.negSucc 301643, Int.negSucc 100281, Int.ofNat 347563, Int.negSucc 177602,
    Int.negSucc 176237, Int.ofNat 211968, Int.negSucc 50855, Int.negSucc 67354, Int.ofNat 202396, Int.negSucc 48224, Int.negSucc 190398, Int.ofNat 49931,
    Int.ofNat 37617, Int.negSucc 33036, Int.ofNat 67748, Int.ofNat 18603, Int.negSucc 37381, Int.ofNat 15283, Int.negSucc 14884, Int.negSucc 7256,
    Int.ofNat 7448, Int.negSucc 6166, Int.ofNat 4585, Int.negSucc 1653, Int.ofNat 988, Int.negSucc 235, Int.ofNat 114, Int.negSucc 20
],
  [
    Int.ofNat 74092049547, Int.negSucc 173818411807, Int.ofNat 234408590851, Int.negSucc 290493102854, Int.ofNat 302118155097, Int.negSucc 251094335241, Int.ofNat 150124996763, Int.negSucc 34637041959,
    Int.negSucc 56483641691, Int.ofNat 99457097016, Int.negSucc 93731125918, Int.ofNat 57306435001, Int.negSucc 14335565314, Int.negSucc 16892728518, Int.ofNat 29688424647, Int.negSucc 27464090171,
    Int.ofNat 18147825546, Int.negSucc 8747736015, Int.ofNat 2701455813, Int.negSucc 151985553, Int.negSucc 323111641, Int.ofNat 127696863, Int.ofNat 29758264, Int.negSucc 34450944,
    Int.negSucc 6209630, Int.ofNat 16420998, Int.negSucc 844266, Int.negSucc 10265388, Int.ofNat 6320738, Int.ofNat 2667867, Int.negSucc 5832324, Int.ofNat 2524053,
    Int.ofNat 1616262, Int.negSucc 2506816, Int.ofNat 829898, Int.ofNat 757894, Int.negSucc 829460, Int.negSucc 27321, Int.ofNat 497022, Int.negSucc 214073,
    Int.negSucc 335976, Int.ofNat 451434, Int.negSucc 44972, Int.negSucc 363573, Int.ofNat 379645, Int.negSucc 424, Int.negSucc 311495, Int.ofNat 255744,
    Int.ofNat 33218, Int.negSucc 253198, Int.ofNat 132116, Int.ofNat 108005, Int.negSucc 142709, Int.ofNat 24566, Int.ofNat 103852, Int.negSucc 67383,
    Int.negSucc 66700, Int.ofNat 21724, Int.ofNat 16508, Int.ofNat 54440, Int.ofNat 62191, Int.negSucc 61347, Int.negSucc 96715, Int.negSucc 2310,
    Int.ofNat 27050, Int.ofNat 17735, Int.ofNat 36060, Int.ofNat 10457, Int.negSucc 17461, Int.negSucc 2002, Int.negSucc 8371, Int.negSucc 4533,
    Int.ofNat 2826, Int.negSucc 1891, Int.ofNat 1979, Int.negSucc 394, Int.ofNat 425, Int.negSucc 47, Int.ofNat 46, Int.negSucc 3
],
  [
    Int.negSucc 53078270039, Int.ofNat 87103508130, Int.negSucc 35512628581, Int.negSucc 33524354725, Int.ofNat 99884406036, Int.negSucc 144661015288, Int.ofNat 156250307087, Int.negSucc 134014409315,
    Int.ofNat 87908002542, Int.negSucc 34097411600, Int.negSucc 11510370844, Int.ofNat 38901577392, Int.negSucc 46364739035, Int.ofNat 39081833407, Int.negSucc 25250346373, Int.ofNat 12045301574,
    Int.negSucc 3290714192, Int.negSucc 622838741, Int.ofNat 1315018233, Int.negSucc 733778457, Int.ofNat 130467010, Int.ofNat 103533807, Int.negSucc 81308380, Int.ofNat 9412282,
    Int.ofNat 15595345, Int.negSucc 4290790, Int.negSucc 6129726, Int.ofNat 2583386, Int.ofNat 5136780, Int.negSucc 6382378, Int.ofNat 1404936, Int.ofNat 3322228,
    Int.negSucc 3665965, Int.ofNat 976994, Int.ofNat 1260947, Int.negSucc 1340247, Int.ofNat 151155, Int.ofNat 587731, Int.negSucc 288472, Int.negSucc 392756,
    Int.ofNat 521467, Int.negSucc 19605, Int.negSucc 509284, Int.ofNat 495892, Int.ofNat 43278, Int.negSucc 441618, Int.ofNat 357220, Int.ofNat 49731,
    Int.negSucc 361364, Int.ofNat 216166, Int.ofNat 102190, Int.negSucc 223016, Int.ofNat 126874, Int.ofNat 77300, Int.negSucc 162043, Int.ofNat 86642,
    Int.ofNat 43100, Int.negSucc 186475, Int.ofNat 78708, Int.ofNat 195926, Int.negSucc 81643, Int.negSucc 96959, Int.ofNat 16714, Int.negSucc 45993,
    Int.negSucc 4706, Int.ofNat 79491, Int.ofNat 9258, Int.negSucc 12101, Int.ofNat 14223, Int.negSucc 22961, Int.negSucc 4108, Int.ofNat 2882,
    Int.negSucc 6020, Int.ofNat 5114, Int.negSucc 2083, Int.ofNat 1501, Int.negSucc 378, Int.ofNat 219, Int.negSucc 42, Int.ofNat 19
],
  [
    Int.negSucc 104548444906, Int.ofNat 217057314041, Int.negSucc 230726960394, Int.ofNat 226643037234, Int.negSucc 184766834567, Int.ofNat 103500936068, Int.negSucc 3207793003, Int.negSucc 83804983835,
    Int.ofNat 130166603943, Int.negSucc 126751773782, Int.ofNat 85146990586, Int.negSucc 29289985358, Int.negSucc 17471043885, Int.ofNat 42208886322, Int.negSucc 44803117998, Int.ofNat 33662240685,
    Int.negSucc 18942410393, Int.ofNat 7493358416, Int.negSucc 1416258527, Int.negSucc 502196784, Int.ofNat 465332458, Int.negSucc 69490045, Int.negSucc 91884026, Int.ofNat 54510290,
    Int.ofNat 5996177, Int.negSucc 16061352, Int.negSucc 620442, Int.ofNat 7975543, Int.negSucc 922090, Int.negSucc 6238202, Int.ofNat 4942217, Int.ofNat 981517,
    Int.negSucc 4111273, Int.ofNat 2392431, Int.ofNat 812320, Int.negSucc 1986691, Int.ofNat 784617, Int.ofNat 758110, Int.negSucc 995119, Int.ofNat 86117,
    Int.ofNat 689137, Int.negSucc 601224, Int.negSucc 79111, Int.ofNat 541800, Int.negSucc 320223, Int.negSucc 125650, Int.ofNat 317846, Int.negSucc 140596,
    Int.negSucc 182547, Int.ofNat 183889, Int.ofNat 44892, Int.negSucc 152594, Int.ofNat 93349, Int.ofNat 64267, Int.negSucc 143248, Int.ofNat 80499,
    Int.ofNat 44458, Int.negSucc 198184, Int.ofNat 100914, Int.ofNat 216862, Int.negSucc 129314, Int.negSucc 108232, Int.ofNat 51274, Int.negSucc 52093,
    Int.negSucc 7301, Int.ofNat 93717, Int.negSucc 1470, Int.negSucc 16969, Int.ofNat 17391, Int.negSucc 24851, Int.negSucc 3330, Int.ofNat 3975,
    Int.negSucc 5945, Int.ofNat 4823, Int.negSucc 1639, Int.ofNat 1076, Int.negSucc 160, Int.ofNat 93, Int.ofNat 3, Int.ofNat 0
],
  [
    Int.negSucc 49274098040, Int.ofNat 119730626455, Int.negSucc 171827011552, Int.ofNat 226451031904, Int.negSucc 252852527548, Int.ofNat 233111590350, Int.negSucc 170022063994, Int.ofNat 84233486624,
    Int.negSucc 3238347379, Int.negSucc 51264687088, Int.ofNat 71226351357, Int.negSucc 62455707052, Int.ofNat 38736017655, Int.negSucc 14088005581, Int.negSucc 2730306714, Int.ofNat 9636157183,
    Int.negSucc 9264417408, Int.ofNat 5767650743, Int.negSucc 2346831135, Int.ofNat 360381499, Int.ofNat 277382569, Int.negSucc 223469473, Int.ofNat 36984319, Int.ofNat 48755630,
    Int.negSucc 38262374, Int.ofNat 4706388, Int.ofNat 10275510, Int.negSucc 7442025, Int.ofNat 1492896, Int.ofNat 366149, Int.ofNat 112082, Int.ofNat 265339,
    Int.negSucc 1584989, Int.ofNat 2118481, Int.negSucc 1026412, Int.negSucc 697168, Int.ofNat 1651110, Int.negSucc 1364750, Int.ofNat 334240, Int.ofNat 517559,
    Int.negSucc 847686, Int.ofNat 687270, Int.negSucc 237564, Int.negSucc 190091, Int.ofNat 512764, Int.negSucc 516456, Int.ofNat 169298, Int.ofNat 237594,
    Int.negSucc 454499, Int.ofNat 289425, Int.ofNat 72921, Int.negSucc 292401, Int.ofNat 257917, Int.negSucc 23985, Int.negSucc 162586, Int.ofNat 196594,
    Int.negSucc 120171, Int.negSucc 143227, Int.ofNat 260022, Int.ofNat 43185, Int.negSucc 156404, Int.ofNat 24993, Int.negSucc 28412, Int.negSucc 76047,
    Int.ofNat 78896, Int.ofNat 53298, Int.negSucc 25069, Int.ofNat 17122, Int.negSucc 3123, Int.negSucc 26346, Int.ofNat 8541, Int.negSucc 4444,
    Int.negSucc 2221, Int.ofNat 5009, Int.negSucc 3109, Int.ofNat 2326, Int.negSucc 954, Int.ofNat 457, Int.negSucc 148, Int.ofNat 51
]
]

private def st_LHB_bxc4_p2 : List (List Int) := [
  [
    Int.ofNat 55631600930, Int.negSucc 111772582321, Int.ofNat 106998551093, Int.negSucc 83441201383, Int.ofNat 32602337701, Int.ofNat 39116831169, Int.negSucc 110335986184, Int.ofNat 154995299129,
    Int.negSucc 156418962489, Int.ofNat 116184486062, Int.negSucc 52636414367, Int.negSucc 9277409174, Int.ofNat 50146675812, Int.negSucc 63344589538, Int.ofNat 54535041978, Int.negSucc 35531493761,
    Int.ofNat 17188393052, Int.negSucc 5218355375, Int.ofNat 24755229, Int.ofNat 904967424, Int.negSucc 335539157, Int.negSucc 150780469, Int.ofNat 201666275, Int.negSucc 54335998,
    Int.negSucc 44510628, Int.ofNat 42233812, Int.negSucc 4691710, Int.negSucc 10773370, Int.ofNat 1251314, Int.ofNat 9111270, Int.negSucc 6539695, Int.negSucc 3193235,
    Int.ofNat 8755907, Int.negSucc 6131469, Int.negSucc 56050, Int.ofNat 3843006, Int.negSucc 3558962, Int.ofNat 1276022, Int.ofNat 283788, Int.negSucc 586850,
    Int.ofNat 598122, Int.negSucc 890248, Int.ofNat 1103307, Int.negSucc 469429, Int.negSucc 808823, Int.ofNat 1578164, Int.negSucc 1010427, Int.negSucc 441219,
    Int.ofNat 1428343, Int.negSucc 1095628, Int.negSucc 219794, Int.ofNat 1181958, Int.negSucc 858427, Int.negSucc 185622, Int.ofNat 869802, Int.negSucc 621559,
    Int.negSucc 255715, Int.ofNat 662206, Int.negSucc 243955, Int.negSucc 207106, Int.ofNat 377764, Int.negSucc 189391, Int.negSucc 253873, Int.ofNat 240183,
    Int.ofNat 20475, Int.negSucc 99879, Int.ofNat 123020, Int.negSucc 15801, Int.negSucc 70575, Int.ofNat 55306, Int.negSucc 33367, Int.negSucc 2380,
    Int.ofNat 17134, Int.negSucc 16422, Int.ofNat 12167, Int.negSucc 6274, Int.ofNat 3023, Int.negSucc 1154, Int.ofNat 414, Int.negSucc 125
],
  [
    Int.ofNat 64211277148, Int.negSucc 139911229220, Int.ofNat 165857645667, Int.negSucc 185635458735, Int.ofNat 178411714198, Int.negSucc 135104428386, Int.ofNat 63684866156, Int.ofNat 14771311767,
    Int.negSucc 76523231754, Int.ofNat 106016874664, Int.negSucc 101535953136, Int.ofNat 73576487293, Int.negSucc 38017486176, Int.ofNat 8457894655, Int.ofNat 8428684683, Int.negSucc 13137809655,
    Int.ofNat 10384184289, Int.negSucc 5408596510, Int.ofNat 1557925259, Int.ofNat 207512780, Int.negSucc 464120315, Int.ofNat 167966368, Int.ofNat 66454687, Int.negSucc 93861500,
    Int.ofNat 22020919, Int.ofNat 28266347, Int.negSucc 23688025, Int.negSucc 4764808, Int.ofNat 21319816, Int.negSucc 16289775, Int.ofNat 1178644, Int.ofNat 9750423,
    Int.negSucc 11075135, Int.ofNat 5849524, Int.ofNat 180576, Int.negSucc 3435336, Int.ofNat 3777552, Int.negSucc 2694364, Int.ofNat 1338318, Int.ofNat 13745,
    Int.negSucc 1531569, Int.ofNat 2571887, Int.negSucc 2147591, Int.ofNat 250333, Int.ofNat 1996145, Int.negSucc 2692657, Int.ofNat 1156144, Int.ofNat 1144895,
    Int.negSucc 2286050, Int.ofNat 1365724, Int.ofNat 626729, Int.negSucc 1697377, Int.ofNat 1064910, Int.ofNat 348695, Int.negSucc 1116366, Int.ofNat 733864,
    Int.ofNat 147413, Int.negSucc 768867, Int.ofNat 612051, Int.ofNat 257904, Int.negSucc 637431, Int.ofNat 167694, Int.ofNat 211098, Int.negSucc 305310,
    Int.ofNat 119796, Int.ofNat 179109, Int.negSucc 160308, Int.ofNat 33524, Int.ofNat 54898, Int.negSucc 93338, Int.ofNat 46209, Int.negSucc 4807,
    Int.negSucc 18207, Int.ofNat 23096, Int.negSucc 16236, Int.ofNat 9584, Int.negSucc 4427, Int.ofNat 1837, Int.negSucc 646, Int.ofNat 206
],
  [
    Int.ofNat 36341834258, Int.negSucc 75966006041, Int.ofNat 85614929567, Int.negSucc 100271112984, Int.ofNat 116006777404, Int.negSucc 126145530814, Int.ofNat 123431677910, Int.negSucc 103754162149,
    Int.ofNat 69097907640, Int.negSucc 27553891727, Int.negSucc 9971932010, Int.ofNat 34561747272, Int.negSucc 42879220886, Int.ofNat 37707862059, Int.negSucc 25550202804, Int.ofNat 13045971439,
    Int.negSucc 4284575822, Int.ofNat 119860372, Int.ofNat 792556099, Int.negSucc 360728791, Int.negSucc 108567682, Int.ofNat 200965509, Int.negSucc 61585868, Int.negSucc 64085663,
    Int.ofNat 76970888, Int.negSucc 21179394, Int.negSucc 27027744, Int.ofNat 35346414, Int.negSucc 17688281, Int.negSucc 712809, Int.ofNat 8505241, Int.negSucc 8128054,
    Int.ofNat 5676835, Int.negSucc 3489138, Int.ofNat 1111011, Int.ofNat 1529666, Int.negSucc 3655244, Int.ofNat 3971734, Int.negSucc 2357231, Int.negSucc 268705,
    Int.ofNat 2645676, Int.negSucc 3340878, Int.ofNat 1963346, Int.ofNat 580405, Int.negSucc 2599967, Int.ofNat 2604026, Int.negSucc 643819, Int.negSucc 1564762,
    Int.ofNat 2240688, Int.negSucc 1103925, Int.negSucc 771459, Int.ofNat 1754761, Int.negSucc 1023276, Int.negSucc 427561, Int.ofNat 1191846, Int.negSucc 825398,
    Int.negSucc 264651, Int.ofNat 918867, Int.negSucc 466226, Int.negSucc 244151, Int.ofNat 541275, Int.negSucc 339002, Int.negSucc 252340, Int.ofNat 392295,
    Int.negSucc 61871, Int.negSucc 133468, Int.ofNat 185209, Int.negSucc 62799, Int.negSucc 75412, Int.ofNat 85459, Int.negSucc 55170, Int.ofNat 7128,
    Int.ofNat 19484, Int.negSucc 22479, Int.ofNat 17326, Int.negSucc 9604, Int.ofNat 4620, Int.negSucc 1845, Int.ofNat 658, Int.negSucc 204
],
  [
    Int.negSucc 19673034325, Int.ofNat 34646949223, Int.negSucc 19604208391, Int.negSucc 6918780470, Int.ofNat 42663647666, Int.negSucc 79819812003, Int.ofNat 106754463476, Int.negSucc 113194788813,
    Int.ofNat 95737213444, Int.negSucc 60088018722, Int.ofNat 18519477945, Int.ofNat 15922663487, Int.negSucc 35042981918, Int.ofNat 37983836939, Int.negSucc 29812392939, Int.ofNat 17745162452,
    Int.negSucc 7494766211, Int.ofNat 1515701067, Int.ofNat 607191083, Int.negSucc 609368593, Int.ofNat 81163524, Int.ofNat 199191835, Int.negSucc 163763390, Int.ofNat 27182334,
    Int.ofNat 47798235, Int.negSucc 42019560, Int.ofNat 10956861, Int.ofNat 3092583, Int.ofNat 1643686, Int.negSucc 7157097, Int.ofNat 3333493, Int.ofNat 5302031,
    Int.negSucc 9887780, Int.ofNat 7074017, Int.negSucc 735643, Int.negSucc 3837502, Int.ofNat 4675142, Int.negSucc 3007663, Int.ofNat 936566, Int.ofNat 662159,
    Int.negSucc 1924941, Int.ofNat 2458228, Int.negSucc 1660526, Int.negSucc 280911, Int.ofNat 2244669, Int.negSucc 2462717, Int.ofNat 588247, Int.ofNat 1599038,
    Int.negSucc 2311362, Int.ofNat 977246, Int.ofNat 1158401, Int.negSucc 1911219, Int.ofNat 781437, Int.ofNat 799732, Int.negSucc 1341322, Int.ofNat 571977,
    Int.ofNat 509790, Int.negSucc 930399, Int.ofNat 491749, Int.ofNat 467848, Int.negSucc 783414, Int.ofNat 84134, Int.ofNat 406369, Int.negSucc 341370,
    Int.ofNat 44145, Int.ofNat 254515, Int.negSucc 190727, Int.negSucc 2572, Int.ofNat 95938, Int.negSucc 109409, Int.ofNat 45150, Int.ofNat 6566,
    Int.negSucc 27326, Int.ofNat 27828, Int.negSucc 17965, Int.ofNat 9681, Int.negSucc 4223, Int.ofNat 1627, Int.negSucc 540, Int.ofNat 160
],
  [
    Int.negSucc 74485468350, Int.ofNat 176366926645, Int.negSucc 237676447753, Int.ofNat 283486747765, Int.negSucc 267021864270, Int.ofNat 173482398828, Int.negSucc 29603451045, Int.negSucc 111322807083,
    Int.ofNat 198419989214, Int.negSucc 208281138366, Int.ofNat 152595999771, Int.negSucc 66814896775, Int.negSucc 10696552933, Int.ofNat 56110917166, Int.negSucc 66050837825, Int.ofNat 52124642091,
    Int.negSucc 30324746580, Int.ofNat 12341412823, Int.negSucc 2437241539, Int.negSucc 780387959, Int.ofNat 716391834, Int.negSucc 27542598, Int.negSucc 235827317, Int.ofNat 125217461,
    Int.ofNat 25085846, Int.negSucc 56217551, Int.ofNat 9862767, Int.ofNat 25757611, Int.negSucc 19826485, Int.negSucc 4068518, Int.ofNat 16528885, Int.negSucc 11285086,
    Int.ofNat 70507, Int.ofNat 5775860, Int.negSucc 4490931, Int.ofNat 932592, Int.ofNat 569701, Int.negSucc 10308, Int.negSucc 485807, Int.negSucc 398167,
    Int.ofNat 1738585, Int.negSucc 1647663, Int.negSucc 57136, Int.ofNat 1898386, Int.negSucc 2091881, Int.ofNat 352566, Int.ofNat 1558108, Int.negSucc 1905389,
    Int.ofNat 552131, Int.ofNat 1086077, Int.negSucc 1480881, Int.ofNat 516148, Int.ofNat 693547, Int.negSucc 999957, Int.ofNat 369900, Int.ofNat 344958,
    Int.negSucc 652056, Int.ofNat 378964, Int.ofNat 326443, Int.negSucc 497688, Int.ofNat 55035, Int.ofNat 177458, Int.negSucc 231941, Int.ofNat 79134,
    Int.ofNat 162579, Int.negSucc 107217, Int.ofNat 8013, Int.ofNat 44419, Int.negSucc 65158, Int.ofNat 18257, Int.ofNat 6805, Int.negSucc 15793,
    Int.ofNat 13908, Int.negSucc 6392, Int.ofNat 2493, Int.negSucc 261, Int.negSucc 200, Int.ofNat 220, Int.negSucc 116, Int.ofNat 48
],
  [
    Int.negSucc 23593706303, Int.ofNat 34094097489, Int.negSucc 10125624817, Int.ofNat 8879485313, Int.negSucc 54499992942, Int.ofNat 139355857581, Int.negSucc 223942226473, Int.ofNat 259561678475,
    Int.negSucc 218196031000, Int.ofNat 109587724641, Int.ofNat 24757257451, Int.negSucc 135140581656, Int.ofNat 188885832135, Int.negSucc 182534552624, Int.ofNat 136688493651, Int.negSucc 80210135294,
    Int.ofNat 35009624934, Int.negSucc 9262929423, Int.negSucc 229396294, Int.ofNat 1197265230, Int.negSucc 17428388, Int.negSucc 500568361, Int.ofNat 234797167, Int.ofNat 103593157,
    Int.negSucc 145794824, Int.ofNat 5853444, Int.ofNat 83759849, Int.negSucc 48928264, Int.negSucc 30553367, Int.ofNat 62924209, Int.negSucc 33786228, Int.negSucc 11616112,
    Int.ofNat 31347957, Int.negSucc 20684586, Int.ofNat 997078, Int.ofNat 8539165, Int.negSucc 6040301, Int.ofNat 663587, Int.ofNat 177285, Int.ofNat 2502504,
    Int.negSucc 3117973, Int.negSucc 460167, Int.ofNat 4900022, Int.negSucc 5235434, Int.ofNat 593129, Int.ofNat 4495052, Int.negSucc 5192636, Int.ofNat 1164412,
    Int.ofNat 3406293, Int.negSucc 4204756, Int.ofNat 1029615, Int.ofNat 2496259, Int.negSucc 2964621, Int.ofNat 601603, Int.ofNat 1761374, Int.negSucc 2006432,
    Int.ofNat 222239, Int.ofNat 1480224, Int.negSucc 1137798, Int.negSucc 282986, Int.ofNat 896591, Int.negSucc 521827, Int.negSucc 293915, Int.ofNat 586717,
    Int.negSucc 137509, Int.negSucc 220053, Int.ofNat 261759, Int.negSucc 90322, Int.negSucc 104937, Int.ofNat 135388, Int.negSucc 80767, Int.ofNat 11501,
    Int.ofNat 29071, Int.negSucc 34932, Int.ofNat 26456, Int.negSucc 15081, Int.ofNat 7209, Int.negSucc 2937, Int.ofNat 1050, Int.negSucc 331
],
  [
    Int.ofNat 49068645776, Int.negSucc 107576298294, Int.ofNat 128726267645, Int.negSucc 143730301166, Int.ofNat 133247697184, Int.negSucc 86796336725, Int.ofNat 9128348489, Int.ofNat 80660427087,
    Int.negSucc 157001096188, Int.ofNat 198825281666, Int.negSucc 198156072235, Int.ofNat 162211303744, Int.negSucc 108520757485, Int.ofNat 56238648527, Int.negSucc 18420562516, Int.negSucc 1224521792,
    Int.ofNat 6601288706, Int.negSucc 4719015838, Int.ofNat 1468425605, Int.ofNat 332378229, Int.negSucc 530817987, Int.ofNat 99672453, Int.ofNat 170353321, Int.negSucc 113087841,
    Int.negSucc 51939226, Int.ofNat 113202625, Int.negSucc 46730939, Int.negSucc 46413117, Int.ofNat 79324591, Int.negSucc 45976241, Int.negSucc 5725586, Int.ofNat 32615779,
    Int.negSucc 27365172, Int.ofNat 8514437, Int.ofNat 4291906, Int.negSucc 5686315, Int.ofNat 2296758, Int.negSucc 1444563, Int.ofNat 3933459, Int.negSucc 5152638,
    Int.ofNat 1570207, Int.ofNat 4602243, Int.negSucc 7614807, Int.ofNat 4299090, Int.ofNat 2674566, Int.negSucc 6972393, Int.ofNat 4815999, Int.ofNat 1171222,
    Int.negSucc 5295882, Int.ofNat 4165284, Int.ofNat 560921, Int.negSucc 3859014, Int.ofNat 2907122, Int.ofNat 444141, Int.negSucc 2615432, Int.ofNat 1834327,
    Int.ofNat 482456, Int.negSucc 1695945, Int.ofNat 1062508, Int.ofNat 448641, Int.negSucc 1230192, Int.ofNat 434595, Int.ofNat 532799, Int.negSucc 588636,
    Int.ofNat 144611, Int.ofNat 307317, Int.negSucc 323855, Int.ofNat 51957, Int.ofNat 128858, Int.negSucc 164661, Int.ofNat 87647, Int.negSucc 3461,
    Int.negSucc 36883, Int.ofNat 42284, Int.negSucc 29939, Int.ofNat 16750, Int.negSucc 7750, Int.ofNat 3093, Int.negSucc 1078, Int.ofNat 333
],
  [
    Int.ofNat 30996523139, Int.negSucc 59960155715, Int.ofNat 57444626572, Int.negSucc 62315886154, Int.ofNat 80148422349, Int.negSucc 108661160313, Int.ofNat 137224196277, Int.negSucc 152009505831,
    Int.ofNat 143561388651, Int.negSucc 112051347697, Int.ofNat 67136497087, Int.negSucc 22849012194, Int.negSucc 9153122617, Int.ofNat 24122987414, Int.negSucc 24567985828, Int.ofNat 17129097941,
    Int.negSucc 8459668050, Int.ofNat 2474986413, Int.ofNat 90119518, Int.negSucc 432633950, Int.ofNat 66673037, Int.ofNat 142699279, Int.negSucc 70403480, Int.negSucc 67071705,
    Int.ofNat 99064134, Int.negSucc 28616996, Int.negSucc 49908893, Int.ofNat 70106513, Int.negSucc 36885491, Int.negSucc 6338731, Int.ofNat 26701293, Int.negSucc 21453870,
    Int.ofNat 6847955, Int.ofNat 2403003, Int.negSucc 3148944, Int.ofNat 585621, Int.negSucc 452091, Int.ofNat 3187863, Int.negSucc 5168674, Int.ofNat 3240564,
    Int.ofNat 1999451, Int.negSucc 6077848, Int.ofNat 5328889, Int.negSucc 336360, Int.negSucc 4662953, Int.ofNat 5294756, Int.negSucc 1433240, Int.negSucc 3026277,
    Int.ofNat 4208587, Int.negSucc 1579064, Int.negSucc 1898880, Int.ofNat 2982057, Int.negSucc 1193779, Int.negSucc 1198401, Int.ofNat 1885172, Int.negSucc 810990,
    Int.negSucc 678718, Int.ofNat 1341548, Int.negSucc 498284, Int.negSucc 702446, Int.ofNat 737798, Int.negSucc 114223, Int.negSucc 396104, Int.ofNat 431568,
    Int.ofNat 13616, Int.negSucc 253057, Int.ofNat 176428, Int.negSucc 15175, Int.negSucc 111621, Int.ofNat 103496, Int.negSucc 43272, Int.negSucc 6287,
    Int.ofNat 28382, Int.negSucc 26244, Int.ofNat 17243, Int.negSucc 8843, Int.ofNat 3823, Int.negSucc 1414, Int.ofNat 456, Int.negSucc 129
]
]

private def st_LHB_bxc4_p3 : List (List Int) := [
  [
    Int.negSucc 29957749818, Int.ofNat 58959873076, Int.negSucc 56582848772, Int.ofNat 53975904446, Int.negSucc 52335105907, Int.ofNat 52104929741, Int.negSucc 52585342412, Int.ofNat 52169205767,
    Int.negSucc 49139737714, Int.ofNat 42617055537, Int.negSucc 33114895528, Int.ofNat 22374867022, Int.negSucc 12570202682, Int.ofNat 5345707508, Int.negSucc 1226193036, Int.negSucc 342092211,
    Int.ofNat 457546895, Int.negSucc 131351504, Int.negSucc 83006964, Int.ofNat 88542867, Int.negSucc 13360637, Int.negSucc 23355806, Int.ofNat 5285124, Int.ofNat 18671226,
    Int.negSucc 10904231, Int.negSucc 20657076, Int.ofNat 43049500, Int.negSucc 35541738, Int.ofNat 6410915, Int.ofNat 20406509, Int.negSucc 27637902, Int.ofNat 16392174,
    Int.negSucc 313782, Int.negSucc 8531072, Int.ofNat 7574649, Int.negSucc 2712735, Int.ofNat 132490, Int.negSucc 824506, Int.ofNat 1732783, Int.ofNat 53059,
    Int.negSucc 3345016, Int.ofNat 4531653, Int.negSucc 1869968, Int.negSucc 2645201, Int.ofNat 4876919, Int.negSucc 2776956, Int.negSucc 1503690, Int.ofNat 3955892,
    Int.negSucc 2680070, Int.negSucc 707361, Int.ofNat 2935450, Int.negSucc 2104787, Int.negSucc 449531, Int.ofNat 1990543, Int.negSucc 1461445, Int.negSucc 295570,
    Int.ofNat 1498113, Int.negSucc 861730, Int.negSucc 470213, Int.ofNat 876374, Int.negSucc 414068, Int.negSucc 367722, Int.ofNat 578029, Int.negSucc 75460,
    Int.negSucc 253546, Int.ofNat 241622, Int.negSucc 51619, Int.negSucc 122395, Int.ofNat 118000, Int.negSucc 49529, Int.negSucc 10240, Int.ofNat 33803,
    Int.negSucc 27378, Int.ofNat 15295, Int.negSucc 5814, Int.ofNat 1400, Int.ofNat 44, Int.negSucc 253, Int.ofNat 163, Int.negSucc 72
],
  [
    Int.ofNat 33605356235, Int.negSucc 57991344147, Int.ofNat 37834362440, Int.negSucc 23863845211, Int.ofNat 30484457391, Int.negSucc 58720920829, Int.ofNat 94560711459, Int.negSucc 117250261295,
    Int.ofNat 111778718579, Int.negSucc 77398297892, Int.ofNat 27253388811, Int.ofNat 19709064642, Int.negSucc 48805285792, Int.ofNat 55644936726, Int.negSucc 45623307869, Int.ofNat 28696239642,
    Int.negSucc 13502247337, Int.ofNat 4128441285, Int.negSucc 314672749, Int.negSucc 312507892, Int.ofNat 1161081, Int.ofNat 156242615, Int.negSucc 57546061, Int.negSucc 51694024,
    Int.ofNat 39965085, Int.ofNat 35698775, Int.negSucc 70875311, Int.ofNat 35463195, Int.ofNat 24275368, Int.negSucc 53308225, Int.ofNat 37915292, Int.negSucc 3668006,
    Int.negSucc 18904294, Int.ofNat 19326625, Int.negSucc 7597955, Int.negSucc 1535122, Int.ofNat 2590237, Int.ofNat 166536, Int.negSucc 429905, Int.negSucc 2921199,
    Int.ofNat 5493731, Int.negSucc 3394560, Int.negSucc 2161191, Int.ofNat 6209024, Int.negSucc 4875621, Int.negSucc 589415, Int.ofNat 4893903, Int.negSucc 4450019,
    Int.ofNat 307495, Int.ofNat 3484930, Int.negSucc 3442877, Int.ofNat 251741, Int.ofNat 2386735, Int.negSucc 2250853, Int.ofNat 96482, Int.ofNat 1655749,
    Int.negSucc 1352007, Int.negSucc 102765, Int.ofNat 1089646, Int.negSucc 849278, Int.negSucc 312982, Int.ofNat 790427, Int.negSucc 242993, Int.negSucc 264159,
    Int.ofNat 369769, Int.negSucc 105556, Int.negSucc 158658, Int.ofNat 160263, Int.negSucc 59851, Int.negSucc 32176, Int.ofNat 57963, Int.negSucc 36596,
    Int.ofNat 11569, Int.ofNat 3360, Int.negSucc 6854, Int.ofNat 5356, Int.negSucc 2981, Int.ofNat 1340, Int.negSucc 509, Int.ofNat 167
],
  [
    Int.negSucc 41021702450, Int.ofNat 83642831948, Int.negSucc 87188502841, Int.ofNat 89091355443, Int.negSucc 84235579065, Int.ofNat 67867858354, Int.negSucc 38260885488, Int.negSucc 1213005159,
    Int.ofNat 42224415232, Int.negSucc 74402695167, Int.ofNat 89772781892, Int.negSucc 86279597778, Int.ofNat 68377355895, Int.negSucc 44451556625, Int.ofNat 22732198241, Int.negSucc 8056688019,
    Int.ofNat 989845205, Int.ofNat 823684945, Int.negSucc 421132764, Int.negSucc 139581961, Int.ofNat 203484530, Int.ofNat 7415494, Int.negSucc 131620075, Int.ofNat 66150607,
    Int.ofNat 62494622, Int.negSucc 110812157, Int.ofNat 54590831, Int.ofNat 31485975, Int.negSucc 71170537, Int.ofNat 49552865, Int.negSucc 3721372, Int.negSucc 24779928,
    Int.ofNat 23472269, Int.negSucc 7104377, Int.negSucc 4450545, Int.ofNat 3993749, Int.ofNat 1904563, Int.negSucc 3915287, Int.negSucc 502381, Int.ofNat 6240338,
    Int.negSucc 6778845, Int.ofNat 1296722, Int.ofNat 5208331, Int.negSucc 7023800, Int.ofNat 2798981, Int.ofNat 3071723, Int.negSucc 5350378, Int.ofNat 2802509,
    Int.ofNat 1610568, Int.negSucc 3642257, Int.ofNat 1965494, Int.ofNat 972023, Int.negSucc 2232542, Int.ofNat 1155979, Int.ofNat 608753, Int.negSucc 1326199,
    Int.ofNat 743400, Int.ofNat 499913, Int.negSucc 997669, Int.ofNat 175456, Int.ofNat 492575, Int.negSucc 396931, Int.ofNat 28589, Int.ofNat 288594,
    Int.negSucc 189125, Int.negSucc 44062, Int.ofNat 110791, Int.negSucc 83219, Int.ofNat 5713, Int.ofNat 32358, Int.negSucc 28318, Int.ofNat 14176,
    Int.negSucc 1888, Int.negSucc 2230, Int.ofNat 2398, Int.negSucc 1362, Int.ofNat 563, Int.negSucc 174, Int.ofNat 38, Int.negSucc 3
],
  [
    Int.negSucc 16503606566, Int.ofNat 26914127852, Int.negSucc 15312714083, Int.ofNat 13132168343, Int.negSucc 31924484580, Int.ofNat 70073834273, Int.negSucc 111849201230, Int.ofNat 136032417806,
    Int.negSucc 128310764274, Int.ofNat 89388360727, Int.negSucc 34074502759, Int.negSucc 17298283653, Int.ofNat 49253571426, Int.negSucc 57280505768, Int.ofNat 47183555426, Int.negSucc 29573794314,
    Int.ofNat 13685700401, Int.negSucc 3937721917, Int.ofNat 96889269, Int.ofNat 378553041, Int.ofNat 67567379, Int.negSucc 243467516, Int.ofNat 69247531, Int.ofNat 125177517,
    Int.negSucc 140842592, Int.ofNat 27123236, Int.ofNat 71972048, Int.negSucc 80340685, Int.ofNat 24950326, Int.ofNat 27188071, Int.negSucc 37786509, Int.ofNat 15528915,
    Int.ofNat 9295650, Int.negSucc 16424508, Int.ofNat 7032507, Int.ofNat 5184212, Int.negSucc 9230620, Int.ofNat 4315349, Int.ofNat 3048928, Int.negSucc 6187587,
    Int.ofNat 3801227, Int.ofNat 795869, Int.negSucc 3607577, Int.ofNat 2984369, Int.negSucc 508885, Int.negSucc 1473372, Int.ofNat 1839787, Int.negSucc 863250,
    Int.negSucc 281680, Int.ofNat 841115, Int.negSucc 756656, Int.ofNat 237642, Int.ofNat 313982, Int.negSucc 579147, Int.ofNat 333371, Int.ofNat 196431,
    Int.negSucc 301260, Int.ofNat 184935, Int.negSucc 106255, Int.negSucc 243868, Int.ofNat 280386, Int.ofNat 35492, Int.negSucc 161938, Int.ofNat 168464,
    Int.ofNat 1943, Int.negSucc 151781, Int.ofNat 98230, Int.ofNat 3895, Int.negSucc 82476, Int.ofNat 85406, Int.negSucc 38611, Int.negSucc 4670,
    Int.ofNat 26803, Int.negSucc 27939, Int.ofNat 19978, Int.negSucc 11324, Int.ofNat 5388, Int.negSucc 2212, Int.ofNat 796, Int.negSucc 254
],
  [
    Int.ofNat 29994931599, Int.negSucc 72022946663, Int.ofNat 99714648495, Int.negSucc 122739921935, Int.ofNat 120644526705, Int.negSucc 84612178904, Int.ofNat 22536834737, Int.ofNat 45100445597,
    Int.negSucc 95674613446, Int.ofNat 115040010777, Int.negSucc 102771992139, Int.ofNat 70115443138, Int.negSucc 32911459887, Int.ofNat 3994988358, Int.ofNat 11113083496, Int.negSucc 14001276857,
    Int.ofNat 10067918444, Int.negSucc 4715397894, Int.ofNat 1056996303, Int.ofNat 324731802, Int.negSucc 301175232, Int.negSucc 63325553, Int.ofNat 206850919, Int.negSucc 101100342,
    Int.negSucc 54641432, Int.ofNat 113205315, Int.negSucc 67656262, Int.negSucc 8091315, Int.ofNat 49343330, Int.negSucc 42221160, Int.ofNat 10884079, Int.ofNat 14461523,
    Int.negSucc 20125159, Int.ofNat 10431651, Int.ofNat 2174952, Int.negSucc 8109960, Int.ofNat 6103583, Int.negSucc 536303, Int.negSucc 3238867, Int.ofNat 3161349,
    Int.negSucc 903508, Int.negSucc 1082465, Int.ofNat 1489895, Int.negSucc 779489, Int.ofNat 38067, Int.ofNat 335248, Int.negSucc 513037, Int.ofNat 549326,
    Int.negSucc 281198, Int.negSucc 183936, Int.ofNat 582861, Int.negSucc 580494, Int.ofNat 10579, Int.ofNat 506718, Int.negSucc 495686, Int.ofNat 203651,
    Int.ofNat 353204, Int.negSucc 609058, Int.ofNat 68883, Int.ofNat 359368, Int.negSucc 354017, Int.ofNat 74586, Int.ofNat 316664, Int.negSucc 252459,
    Int.negSucc 50252, Int.ofNat 191988, Int.negSucc 145856, Int.negSucc 22351, Int.ofNat 120187, Int.negSucc 106435, Int.ofNat 43183, Int.ofNat 13798,
    Int.negSucc 36924, Int.ofNat 35079, Int.negSucc 23532, Int.ofNat 12674, Int.negSucc 5754, Int.ofNat 2259, Int.negSucc 778, Int.ofNat 237
],
  [
    Int.ofNat 17763159728, Int.negSucc 15875985629, Int.negSucc 26980246971, Int.ofNat 56183058796, Int.negSucc 40343450661, Int.negSucc 23718430270, Int.ofNat 107212420323, Int.negSucc 166606219170,
    Int.ofNat 169718541422, Int.negSucc 113607250184, Int.ofNat 24008708580, Int.ofNat 61174323929, Int.negSucc 112416127509, Int.ofNat 120812983011, Int.negSucc 97015174339, Int.ofNat 60685676534,
    Int.negSucc 28757959333, Int.ofNat 9080603745, Int.negSucc 914653016, Int.negSucc 601660411, Int.ofNat 46450282, Int.ofNat 296743361, Int.negSucc 124442738, Int.negSucc 122735742,
    Int.ofNat 159833139, Int.negSucc 42477692, Int.negSucc 58211787, Int.ofNat 64769650, Int.negSucc 16236289, Int.negSucc 20982233, Int.ofNat 22325682, Int.negSucc 4891058,
    Int.negSucc 7467705, Int.ofNat 7525790, Int.negSucc 2101872, Int.negSucc 1363301, Int.ofNat 1548232, Int.negSucc 1026439, Int.ofNat 1455957, Int.negSucc 1711472,
    Int.ofNat 493685, Int.ofNat 1699979, Int.negSucc 3000932, Int.ofNat 1792933, Int.ofNat 959283, Int.negSucc 2761396, Int.ofNat 2195779, Int.ofNat 200376,
    Int.negSucc 2110884, Int.ofNat 1821998, Int.negSucc 60937, Int.negSucc 1344074, Int.ofNat 1264970, Int.negSucc 121942, Int.negSucc 825404, Int.ofNat 897172,
    Int.negSucc 20807, Int.negSucc 743224, Int.ofNat 352917, Int.ofNat 201768, Int.negSucc 277221, Int.ofNat 149319, Int.ofNat 115294, Int.negSucc 150156,
    Int.ofNat 28810, Int.ofNat 27416, Int.negSucc 60111, Int.ofNat 38647, Int.negSucc 9973, Int.negSucc 5085, Int.ofNat 13135, Int.negSucc 12183,
    Int.ofNat 8871, Int.negSucc 5156, Int.ofNat 2511, Int.negSucc 1024, Int.ofNat 346, Int.negSucc 93, Int.ofNat 17, Int.negSucc 0
],
  [
    Int.negSucc 11160797366, Int.ofNat 13966139210, Int.ofNat 4413953702, Int.negSucc 18085275167, Int.ofNat 16105112325, Int.negSucc 496585668, Int.negSucc 14316664103, Int.ofNat 11445227310,
    Int.ofNat 16469890748, Int.negSucc 61728782439, Int.ofNat 106012954258, Int.negSucc 131194329926, Int.ofNat 129043063969, Int.negSucc 104054755656, Int.ofNat 68888919288, Int.negSucc 36562977160,
    Int.ofNat 14570333012, Int.negSucc 3609917827, Int.ofNat 117885339, Int.ofNat 156836789, Int.ofNat 103193772, Int.negSucc 74064205, Int.negSucc 80981628, Int.ofNat 109828941,
    Int.negSucc 13379749, Int.negSucc 69213217, Int.ofNat 60860368, Int.ofNat 1201294, Int.negSucc 43304047, Int.ofNat 35704884, Int.negSucc 2488583, Int.negSucc 20274645,
    Int.ofNat 19265595, Int.negSucc 5601155, Int.negSucc 4562429, Int.ofNat 5839478, Int.negSucc 2721958, Int.ofNat 1186192, Int.negSucc 2060381, Int.ofNat 2020251,
    Int.ofNat 728906, Int.negSucc 4286408, Int.ofNat 4897944, Int.negSucc 1222459, Int.negSucc 3655032, Int.ofNat 5306032, Int.negSucc 2333880, Int.negSucc 2356910,
    Int.ofNat 4487660, Int.negSucc 2373203, Int.negSucc 1534726, Int.ofNat 3295297, Int.negSucc 1774664, Int.negSucc 1006297, Int.ofNat 2393882, Int.negSucc 1100593,
    Int.negSucc 1027262, Int.ofNat 1447657, Int.negSucc 420256, Int.negSucc 729817, Int.ofNat 876706, Int.negSucc 20094, Int.negSucc 509048, Int.ofNat 364614,
    Int.ofNat 19749, Int.negSucc 262662, Int.ofNat 186784, Int.negSucc 12164, Int.negSucc 90252, Int.ofNat 94740, Int.negSucc 46227, Int.ofNat 2710,
    Int.ofNat 17671, Int.negSucc 19416, Int.ofNat 13621, Int.negSucc 7486, Int.ofNat 3443, Int.negSucc 1367, Int.ofNat 477, Int.negSucc 147
],
  [
    Int.negSucc 34509390544, Int.ofNat 73190971961, Int.negSucc 83084002151, Int.ofNat 92665648082, Int.negSucc 96622659368, Int.ofNat 93709777871, Int.negSucc 86965853669, Int.ofNat 80901302238,
    Int.negSucc 77977221866, Int.ofNat 76991748607, Int.negSucc 74317570693, Int.ofNat 66763143384, Int.negSucc 53840761048, Int.ofNat 37978295365, Int.negSucc 22874761655, Int.ofNat 11408729953,
    Int.negSucc 4487050804, Int.ofNat 1267428092, Int.negSucc 195578436, Int.negSucc 24673601, Int.ofNat 49920886, Int.negSucc 47783796, Int.ofNat 15066387, Int.ofNat 32838318,
    Int.negSucc 51836987, Int.ofNat 25197460, Int.ofNat 18609784, Int.negSucc 40690172, Int.ofNat 28665482, Int.negSucc 678017, Int.negSucc 18415129, Int.ofNat 18928292,
    Int.negSucc 8140259, Int.negSucc 1635630, Int.ofNat 4797262, Int.negSucc 3676532, Int.ofNat 2725339, Int.negSucc 3236167, Int.ofNat 2982942, Int.negSucc 19191,
    Int.negSucc 4290442, Int.ofNat 6187464, Int.negSucc 3405125, Int.negSucc 2306367, Int.ofNat 6156651, Int.negSucc 4771564, Int.negSucc 370706, Int.ofNat 4706345,
    Int.negSucc 4556491, Int.ofNat 445668, Int.ofNat 3305440, Int.negSucc 3422237, Int.ofNat 527928, Int.ofNat 2241130, Int.negSucc 2271730, Int.ofNat 266483,
    Int.ofNat 1421337, Int.negSucc 1507189, Int.ofNat 14404, Int.ofNat 1125776, Int.negSucc 705290, Int.negSucc 181971, Int.ofNat 609012, Int.negSucc 347585,
    Int.negSucc 151198, Int.ofNat 310571, Int.negSucc 176374, Int.negSucc 26730, Int.ofNat 127909, Int.negSucc 107024, Int.ofNat 43222, Int.ofNat 7012,
    Int.negSucc 26370, Int.ofNat 24878, Int.negSucc 16297, Int.ofNat 8547, Int.negSucc 3783, Int.ofNat 1451, Int.negSucc 489, Int.ofNat 146
]
]

private def st_LHB_bxc4_p4 : List (List Int) := [
  [
    Int.ofNat 37038420629, Int.negSucc 83611647183, Int.ofNat 104655079695, Int.negSucc 119729089584, Int.ofNat 113423290794, Int.negSucc 82898606454, Int.ofNat 39928299374, Int.negSucc 3538264676,
    Int.negSucc 11399008398, Int.ofNat 2112966045, Int.ofNat 22030078714, Int.negSucc 46296870288, Int.ofNat 59053410847, Int.negSucc 56757516331, Int.ofNat 43490668940, Int.negSucc 26723054954,
    Int.ofNat 12721194242, Int.negSucc 4178898572, Int.ofNat 531516480, Int.ofNat 270890116, Int.negSucc 97020816, Int.negSucc 87915176, Int.ofNat 85714244, Int.negSucc 11996493,
    Int.negSucc 29734356, Int.ofNat 29203906, Int.negSucc 16475583, Int.ofNat 8515789, Int.negSucc 2994195, Int.negSucc 4501260, Int.ofNat 11200120, Int.negSucc 12057671,
    Int.ofNat 6700027, Int.ofNat 526861, Int.negSucc 5186058, Int.ofNat 6306644, Int.negSucc 5144882, Int.ofNat 2901848, Int.ofNat 194878, Int.negSucc 3763138,
    Int.ofNat 5827625, Int.negSucc 4475077, Int.negSucc 124064, Int.ofNat 4910320, Int.negSucc 5916684, Int.ofNat 2282731, Int.ofNat 2916692, Int.negSucc 5285946,
    Int.ofNat 2981592, Int.ofNat 1484781, Int.negSucc 3963790, Int.ofNat 2582336, Int.ofNat 756691, Int.negSucc 2669216, Int.ofNat 1955214, Int.ofNat 383864,
    Int.negSucc 2063607, Int.ofNat 1219038, Int.ofNat 611513, Int.negSucc 1249463, Int.ofNat 584168, Int.ofNat 485335, Int.negSucc 747962, Int.ofNat 208037,
    Int.ofNat 287783, Int.negSucc 377407, Int.ofNat 139297, Int.ofNat 102216, Int.negSucc 172079, Int.ofNat 115359, Int.negSucc 28796, Int.negSucc 24442,
    Int.ofNat 38208, Int.negSucc 30500, Int.ofNat 18151, Int.negSucc 8841, Int.ofNat 3668, Int.negSucc 1324, Int.ofNat 421, Int.negSucc 119
],
  [
    Int.negSucc 19143758547, Int.ofNat 43376440735, Int.negSucc 53661189092, Int.ofNat 58194158908, Int.negSucc 48974538796, Int.ofNat 27925258425, Int.negSucc 6593375994, Int.negSucc 1257647815,
    Int.negSucc 11196649939, Int.ofNat 39326271782, Int.negSucc 69946972241, Int.ofNat 89179684951, Int.negSucc 89836677629, Int.ofNat 73971915145, Int.negSucc 49987821617, Int.ofNat 27130268701,
    Int.negSucc 11094913940, Int.ofNat 2817349365, Int.negSucc 40896183, Int.negSucc 209459607, Int.negSucc 52520776, Int.ofNat 109186183, Int.negSucc 9852748, Int.negSucc 54515657,
    Int.ofNat 35904345, Int.ofNat 3273402, Int.negSucc 11707768, Int.negSucc 4109947, Int.ofNat 13274245, Int.negSucc 3505151, Int.negSucc 12196044, Int.ofNat 17277424,
    Int.negSucc 8771973, Int.negSucc 3714216, Int.ofNat 10314401, Int.negSucc 8936898, Int.ofNat 3613411, Int.ofNat 1113001, Int.negSucc 3727188, Int.ofNat 4639456,
    Int.negSucc 3998344, Int.ofNat 1453206, Int.ofNat 2290289, Int.negSucc 4922849, Int.ofNat 4158566, Int.negSucc 117595, Int.negSucc 3926555, Int.ofNat 4586202,
    Int.negSucc 1466741, Int.negSucc 2674151, Int.ofNat 4027242, Int.negSucc 1626999, Int.negSucc 1761027, Int.ofNat 3108643, Int.negSucc 1367477, Int.negSucc 1434792,
    Int.ofNat 2172538, Int.negSucc 756744, Int.negSucc 1040232, Int.ofNat 1498762, Int.negSucc 269320, Int.negSucc 843492, Int.ofNat 784105, Int.negSucc 60747,
    Int.negSucc 486889, Int.ofNat 422993, Int.negSucc 60487, Int.negSucc 194132, Int.ofNat 222329, Int.negSucc 114893, Int.ofNat 6125, Int.ofNat 47117,
    Int.negSucc 52267, Int.ofNat 36835, Int.negSucc 20216, Int.ofNat 9232, Int.negSucc 3620, Int.ofNat 1241, Int.negSucc 376, Int.ofNat 101
],
  [
    Int.ofNat 27204572898, Int.negSucc 44100726827, Int.ofNat 20242845233, Int.ofNat 278284430, Int.negSucc 1040410851, Int.negSucc 23945124393, Int.ofNat 66498693532, Int.negSucc 108704894829,
    Int.ofNat 132507779984, Int.negSucc 128691836116, Int.ofNat 100396693353, Int.negSucc 59982951851, Int.ofNat 21935635224, Int.ofNat 3797053353, Int.negSucc 14738719384, Int.ofNat 14549940784,
    Int.negSucc 9299756444, Int.ofNat 3961046472, Int.negSucc 806338586, Int.negSucc 218993323, Int.ofNat 169294435, Int.ofNat 45578260, Int.negSucc 84662384, Int.ofNat 11174415,
    Int.ofNat 34723694, Int.negSucc 14868711, Int.negSucc 21825078, Int.ofNat 27830789, Int.negSucc 3357263, Int.negSucc 21243611, Int.ofNat 24255416, Int.negSucc 9036453,
    Int.negSucc 7425815, Int.ofNat 13209853, Int.negSucc 8891685, Int.ofNat 1973223, Int.ofNat 2085871, Int.negSucc 3037368, Int.ofNat 3117813, Int.negSucc 3339431,
    Int.ofNat 2397277, Int.ofNat 502300, Int.negSucc 3859662, Int.ofNat 4895446, Int.negSucc 2026534, Int.negSucc 2583295, Int.ofNat 4960474, Int.negSucc 3172473,
    Int.negSucc 1234459, Int.ofNat 4174341, Int.negSucc 3050611, Int.negSucc 561383, Int.ofNat 3111421, Int.negSucc 2359259, Int.negSucc 355965, Int.ofNat 2077711,
    Int.negSucc 1720873, Int.negSucc 239782, Int.ofNat 1661155, Int.negSucc 977361, Int.negSucc 423554, Int.ofNat 989227, Int.negSucc 485016, Int.negSucc 310314,
    Int.ofNat 537003, Int.negSucc 256291, Int.negSucc 95793, Int.ofNat 240958, Int.negSucc 178716, Int.ofNat 55761, Int.ofNat 28464, Int.negSucc 54411,
    Int.ofNat 45752, Int.negSucc 28052, Int.ofNat 13982, Int.negSucc 5928, Int.ofNat 2192, Int.negSucc 718, Int.ofNat 210, Int.negSucc 55
],
  [
    Int.negSucc 34758805888, Int.ofNat 49527201377, Int.negSucc 4632302506, Int.negSucc 30418444777, Int.ofNat 25330139680, Int.ofNat 24638000253, Int.negSucc 94768251546, Int.ofNat 146156275134,
    Int.negSucc 149294096404, Int.ofNat 100509833973, Int.negSucc 21881806747, Int.negSucc 53286627689, Int.ofNat 98792550149, Int.negSucc 106571534379, Int.ofNat 85880700832, Int.negSucc 54006921137,
    Int.ofNat 25871895604, Int.negSucc 8410116696, Int.ofNat 1017044497, Int.ofNat 514455948, Int.negSucc 140640593, Int.negSucc 159212248, Int.ofNat 85564298, Int.ofNat 46070072,
    Int.negSucc 46141786, Int.negSucc 24014068, Int.ofNat 48376898, Int.negSucc 7023561, Int.negSucc 40320409, Int.ofNat 43959812, Int.negSucc 10593568, Int.negSucc 21388499,
    Int.ofNat 27124630, Int.negSucc 11803612, Int.negSucc 4256439, Int.ofNat 8816861, Int.negSucc 4581649, Int.ofNat 357718, Int.negSucc 829130, Int.ofNat 2833730,
    Int.negSucc 1699514, Int.negSucc 2633023, Int.ofNat 6080320, Int.negSucc 4384127, Int.negSucc 1492789, Int.ofNat 6039507, Int.negSucc 5220440, Int.negSucc 83601,
    Int.ofNat 4847421, Int.negSucc 4699620, Int.ofNat 374287, Int.ofNat 3513120, Int.negSucc 3434770, Int.ofNat 437691, Int.ofNat 2276687, Int.negSucc 2622570,
    Int.ofNat 260949, Int.ofNat 1964116, Int.negSucc 1543450, Int.negSucc 230739, Int.ofNat 1249363, Int.negSucc 752139, Int.negSucc 296587, Int.ofNat 653333,
    Int.negSucc 329986, Int.negSucc 105746, Int.ofNat 269550, Int.negSucc 177213, Int.ofNat 32977, Int.ofNat 46670, Int.negSucc 56225, Int.ofNat 35856,
    Int.negSucc 15598, Int.ofNat 4479, Int.negSucc 434, Int.negSucc 392, Int.ofNat 304, Int.negSucc 135, Int.ofNat 44, Int.negSucc 11
],
  [
    Int.ofNat 8133261137, Int.negSucc 394676611, Int.negSucc 34976293957, Int.ofNat 62110398620, Int.negSucc 58169689934, Int.ofNat 22152293837, Int.ofNat 23665683536, Int.negSucc 48399547561,
    Int.ofNat 32651922705, Int.ofNat 19675334205, Int.negSucc 84829893300, Int.ofNat 134128308892, Int.negSucc 149690402274, Int.ofNat 131517435442, Int.negSucc 93530658363, Int.ofNat 53372351221,
    Int.negSucc 23284446170, Int.ofNat 6718296761, Int.negSucc 550311060, Int.negSucc 412337809, Int.ofNat 24888039, Int.ofNat 150407638, Int.negSucc 47328264, Int.negSucc 37069261,
    Int.ofNat 11992624, Int.ofNat 27724266, Int.negSucc 9410874, Int.negSucc 38133819, Int.ofNat 52910132, Int.negSucc 19606051, Int.negSucc 24235590, Int.ofNat 39551362,
    Int.negSucc 22017245, Int.negSucc 4128283, Int.ofNat 15611197, Int.negSucc 10369525, Int.ofNat 711245, Int.ofNat 2396732, Int.ofNat 1013343, Int.negSucc 3172320,
    Int.negSucc 98673, Int.ofNat 5588093, Int.negSucc 6938904, Int.ofNat 1548118, Int.ofNat 5749918, Int.negSucc 7796455, Int.ofNat 2883327, Int.ofNat 4189060,
    Int.negSucc 6979416, Int.ofNat 3105686, Int.ofNat 3093792, Int.negSucc 5275731, Int.ofNat 2425880, Int.ofNat 1987433, Int.negSucc 4040594, Int.ofNat 1734779,
    Int.ofNat 1923625, Int.negSucc 2769947, Int.ofNat 685563, Int.ofNat 1594599, Int.negSucc 1598148, Int.negSucc 3338, Int.ofNat 991125, Int.negSucc 716245,
    Int.negSucc 57700, Int.ofNat 447040, Int.negSucc 316887, Int.ofNat 35338, Int.ofNat 120980, Int.negSucc 120363, Int.ofNat 56226, Int.negSucc 3972,
    Int.negSucc 16727, Int.ofNat 16894, Int.negSucc 10643, Int.ofNat 5188, Int.negSucc 2093, Int.ofNat 721, Int.negSucc 215, Int.ofNat 56
],
  [
    Int.ofNat 31684822170, Int.negSucc 68382514548, Int.ofNat 79330676157, Int.negSucc 87260070352, Int.ofNat 85654194987, Int.negSucc 75893255667, Int.ofNat 66542523808, Int.negSucc 67001827215,
    Int.ofNat 80361330103, Int.negSucc 100735987267, Int.ofNat 116816924104, Int.negSucc 118839030401, Int.ofNat 104075524946, Int.negSucc 77559215912, Int.ofNat 48338904302, Int.negSucc 24359557707,
    Int.ofNat 9224720738, Int.negSucc 2136514102, Int.ofNat 22167458, Int.ofNat 104845863, Int.ofNat 66644813, Int.negSucc 72270348, Int.ofNat 5714327, Int.ofNat 17790441,
    Int.negSucc 7917328, Int.ofNat 12891089, Int.negSucc 33909271, Int.ofNat 38556155, Int.negSucc 12355830, Int.negSucc 23140489, Int.ofNat 37273751, Int.negSucc 23065445,
    Int.negSucc 1791951, Int.ofNat 15566192, Int.negSucc 12334489, Int.ofNat 2403639, Int.ofNat 2659018, Int.negSucc 267220, Int.negSucc 3264124, Int.ofNat 1448122,
    Int.ofNat 4339078, Int.negSucc 7689842, Int.ofNat 4303237, Int.ofNat 3721413, Int.negSucc 8719914, Int.ofNat 5842792, Int.ofNat 1807584, Int.negSucc 7415981,
    Int.ofNat 6043030, Int.ofNat 775520, Int.negSucc 5838641, Int.ofNat 4778550, Int.ofNat 325653, Int.negSucc 4313542, Int.ofNat 3497704, Int.ofNat 420459,
    Int.negSucc 3176868, Int.ofNat 2343078, Int.ofNat 796803, Int.negSucc 2306301, Int.ofNat 1021977, Int.ofNat 798300, Int.negSucc 1239461, Int.ofNat 394563,
    Int.ofNat 435561, Int.negSucc 550007, Int.ofNat 208653, Int.ofNat 108242, Int.negSucc 194234, Int.ofNat 123761, Int.negSucc 30025, Int.negSucc 21780,
    Int.ofNat 32357, Int.negSucc 24024, Int.ofNat 13234, Int.negSucc 5954, Int.ofNat 2279, Int.negSucc 759, Int.ofNat 223, Int.negSucc 58
],
  [
    Int.negSucc 47292896360, Int.ofNat 91521155969, Int.negSucc 84304518396, Int.ofNat 77693419967, Int.negSucc 76371927102, Int.ofNat 82033235029, Int.negSucc 92083549165, Int.ofNat 100737844837,
    Int.negSucc 101927803701, Int.ofNat 92394574736, Int.negSucc 73271143135, Int.ofNat 49368599706, Int.negSucc 26731549294, Int.ofNat 9931804907, Int.negSucc 534606319, Int.negSucc 2710793025,
    Int.ofNat 2455697198, Int.negSucc 1164439893, Int.ofNat 215213986, Int.ofNat 104038605, Int.negSucc 67274423, Int.negSucc 17187348, Int.ofNat 36018340, Int.negSucc 21239490,
    Int.ofNat 19324024, Int.negSucc 28978847, Int.ofNat 24172526, Int.ofNat 1541547, Int.negSucc 28244198, Int.ofNat 33625528, Int.negSucc 16267695, Int.negSucc 5933364,
    Int.ofNat 15919316, Int.negSucc 10782126, Int.ofNat 857434, Int.ofNat 3114960, Int.negSucc 110519, Int.negSucc 3799600, Int.ofNat 2339575, Int.ofNat 3871911,
    Int.negSucc 8032490, Int.ofNat 5553728, Int.ofNat 2248130, Int.negSucc 8669985, Int.ofNat 7459893, Int.negSucc 41258, Int.negSucc 6810281, Int.ofNat 7398513,
    Int.negSucc 1443362, Int.negSucc 5060601, Int.ofNat 6030097, Int.negSucc 1442114, Int.negSucc 3493142, Int.ofNat 4248352, Int.negSucc 1288381, Int.negSucc 2378952,
    Int.ofNat 3307840, Int.negSucc 595739, Int.negSucc 2080526, Int.ofNat 1917117, Int.ofNat 44056, Int.negSucc 1326797, Int.ofNat 908584, Int.ofNat 127906,
    Int.negSucc 610797, Int.ofNat 413083, Int.negSucc 17071, Int.negSucc 189457, Int.ofNat 174193, Int.negSucc 74164, Int.negSucc 3206, Int.ofNat 31908,
    Int.negSucc 29881, Int.ofNat 18718, Int.negSucc 9296, Int.ofNat 3890, Int.negSucc 1415, Int.ofNat 456, Int.negSucc 132, Int.ofNat 34
],
  [
    Int.ofNat 33142801878, Int.negSucc 60899401850, Int.ofNat 48502562731, Int.negSucc 37748831092, Int.ofNat 36136682555, Int.negSucc 44747469161, Int.ofNat 57341495110, Int.negSucc 64290384030,
    Int.ofNat 58570628079, Int.negSucc 39870608104, Int.ofNat 14429692717, Int.ofNat 8828872611, Int.negSucc 23090084417, Int.ofNat 26478702950, Int.negSucc 21744981345, Int.ofNat 13723303156,
    Int.negSucc 6531371393, Int.ofNat 2080670108, Int.negSucc 230995744, Int.negSucc 123791279, Int.ofNat 11939739, Int.ofNat 67029858, Int.negSucc 48573914, Int.ofNat 13878856,
    Int.negSucc 4661555, Int.ofNat 3779501, Int.ofNat 9085991, Int.negSucc 26056670, Int.ofNat 28472014, Int.negSucc 11791747, Int.negSucc 8992228, Int.ofNat 17353049,
    Int.negSucc 10998646, Int.negSucc 80952, Int.ofNat 4402964, Int.negSucc 759672, Int.negSucc 3831393, Int.ofNat 3050181, Int.ofNat 3304129, Int.negSucc 8357365,
    Int.ofNat 6416852, Int.ofNat 1303144, Int.negSucc 8542643, Int.ofNat 8657030, Int.negSucc 1456551, Int.negSucc 6313636, Int.ofNat 8161535, Int.negSucc 3102418,
    Int.negSucc 4023749, Int.ofNat 6708747, Int.negSucc 2974469, Int.negSucc 2528351, Int.ofNat 4548475, Int.negSucc 2595135, Int.negSucc 1359416, Int.ofNat 3635712,
    Int.negSucc 1802384, Int.negSucc 1418932, Int.ofNat 2415299, Int.negSucc 772288, Int.negSucc 1120179, Int.ofNat 1268517, Int.negSucc 239571, Int.negSucc 547891,
    Int.ofNat 551434, Int.negSucc 147184, Int.negSucc 148320, Int.ofNat 191546, Int.negSucc 101669, Int.ofNat 13345, Int.ofNat 25826, Int.negSucc 28523,
    Int.ofNat 18558, Int.negSucc 9247, Int.ofNat 3834, Int.negSucc 1383, Int.ofNat 449, Int.negSucc 135, Int.ofNat 38, Int.negSucc 10
]
]

private def st_LHB_bxc4_p5 : List (List Int) := [
  [
    Int.negSucc 9538556052, Int.ofNat 14927901953, Int.negSucc 5441018315, Int.negSucc 2647239738, Int.ofNat 3694762035, Int.ofNat 2780727507, Int.negSucc 11709835297, Int.ofNat 15914004945,
    Int.negSucc 10859063793, Int.negSucc 2533727793, Int.ofNat 18681060237, Int.negSucc 30850728404, Int.ofNat 34871031839, Int.negSucc 30796812031, Int.ofNat 21962152776, Int.negSucc 12564919226,
    Int.ofNat 5510902807, Int.negSucc 1622478640, Int.ofNat 169272878, Int.ofNat 64632241, Int.ofNat 19058274, Int.negSucc 53594934, Int.ofNat 20715521, Int.ofNat 12116190,
    Int.negSucc 19718025, Int.ofNat 17530211, Int.negSucc 17516990, Int.ofNat 15467444, Int.negSucc 5620602, Int.negSucc 7864616, Int.ofNat 14137298, Int.negSucc 9856897,
    Int.ofNat 1069479, Int.ofNat 3497302, Int.negSucc 1020932, Int.negSucc 2860548, Int.ofNat 2422865, Int.ofNat 2920520, Int.negSucc 8005733, Int.ofNat 6724129,
    Int.ofNat 626027, Int.negSucc 8064177, Int.ofNat 9372593, Int.negSucc 2981617, Int.negSucc 5562766, Int.ofNat 8770151, Int.negSucc 4696109, Int.negSucc 2647157,
    Int.ofNat 7055975, Int.negSucc 4709034, Int.negSucc 1281623, Int.ofNat 4799202, Int.negSucc 3841607, Int.negSucc 262924, Int.ofNat 3621123, Int.negSucc 2892399,
    Int.negSucc 433792, Int.ofNat 2638964, Int.negSucc 1699670, Int.negSucc 671121, Int.ofNat 1577182, Int.negSucc 711420, Int.negSucc 414988, Int.ofNat 703410,
    Int.negSucc 306951, Int.negSucc 105650, Int.ofNat 222641, Int.negSucc 134606, Int.ofNat 23421, Int.ofNat 28880, Int.negSucc 32003, Int.ofNat 18507,
    Int.negSucc 7166, Int.ofNat 1727, Int.negSucc 42, Int.negSucc 199, Int.ofNat 119, Int.negSucc 44, Int.ofNat 12, Int.negSucc 2
],
  [
    Int.negSucc 5990502929, Int.ofNat 14166726127, Int.negSucc 19093329130, Int.ofNat 23075278589, Int.negSucc 23091702557, Int.ofNat 18992792359, Int.negSucc 13603715167, Int.ofNat 10716216684,
    Int.negSucc 12484511813, Int.ofNat 18050106644, Int.negSucc 24220335698, Int.ofNat 27538966310, Int.negSucc 26255876592, Int.ofNat 20997722271, Int.negSucc 13985540623, Int.ofNat 7582895504,
    Int.negSucc 3172303678, Int.ofNat 893158384, Int.negSucc 90708365, Int.negSucc 30542191, Int.negSucc 5946850, Int.ofNat 12286136, Int.ofNat 10286367, Int.negSucc 24605081,
    Int.ofNat 21229293, Int.negSucc 11557741, Int.ofNat 3490143, Int.ofNat 2203495, Int.negSucc 6703484, Int.ofNat 8387992, Int.negSucc 5770039, Int.ofNat 1591211,
    Int.ofNat 610969, Int.ofNat 605672, Int.negSucc 2366611, Int.ofNat 712996, Int.ofNat 3938332, Int.negSucc 7758678, Int.ofNat 6372806, Int.ofNat 671524,
    Int.negSucc 7847535, Int.ofNat 9472817, Int.negSucc 4039044, Int.negSucc 4621032, Int.ofNat 9073674, Int.negSucc 5992585, Int.negSucc 1217512, Int.ofNat 6831752,
    Int.negSucc 6192730, Int.ofNat 322454, Int.ofNat 4697952, Int.negSucc 4937216, Int.ofNat 920091, Int.ofNat 3150587, Int.negSucc 3638292, Int.ofNat 865196,
    Int.ofNat 2308711, Int.negSucc 2587939, Int.ofNat 193063, Int.ofNat 1637623, Int.negSucc 1317329, Int.negSucc 66336, Int.ofNat 812404, Int.negSucc 553357,
    Int.ofNat 5525, Int.ofNat 255857, Int.negSucc 200613, Int.ofNat 54040, Int.ofNat 32147, Int.negSucc 44464, Int.ofNat 25697, Int.negSucc 7900,
    Int.negSucc 365, Int.ofNat 2118, Int.negSucc 1542, Int.ofNat 754, Int.negSucc 291, Int.ofNat 93, Int.negSucc 25, Int.ofNat 5
],
  [
    Int.ofNat 10209577926, Int.negSucc 21256684485, Int.ofNat 23068144903, Int.negSucc 24278449633, Int.ofNat 23624045153, Int.negSucc 21090655262, Int.ofNat 17918481876, Int.negSucc 15699913917,
    Int.ofNat 15270854220, Int.negSucc 16185494810, Int.ofNat 17092782634, Int.negSucc 16660005656, Int.ofNat 14374045468, Int.negSucc 10724705278, Int.ofNat 6776464229, Int.negSucc 3514872465,
    Int.ofNat 1408929486, Int.negSucc 374270508, Int.ofNat 25787864, Int.ofNat 25246204, Int.negSucc 11864257, Int.ofNat 9343297, Int.negSucc 14821970, Int.ofNat 14056536,
    Int.negSucc 6407406, Int.negSucc 1390783, Int.ofNat 5450015, Int.negSucc 5620805, Int.ofNat 4197578, Int.negSucc 2447529, Int.ofNat 1480230, Int.negSucc 1964674,
    Int.ofNat 2645618, Int.negSucc 2116480, Int.negSucc 1111058, Int.ofNat 5729484, Int.negSucc 7901110, Int.ofNat 5385191, Int.ofNat 1528185, Int.negSucc 8210236,
    Int.ofNat 9274885, Int.negSucc 4015410, Int.negSucc 4198773, Int.ofNat 9129215, Int.negSucc 6714258, Int.negSucc 384492, Int.ofNat 6442891, Int.negSucc 6934674,
    Int.ofNat 1748052, Int.ofNat 4159640, Int.negSucc 5625528, Int.ofNat 1988882, Int.ofNat 2379205, Int.negSucc 3847300, Int.ofNat 2071720, Int.ofNat 1435558,
    Int.negSucc 3046224, Int.ofNat 1274220, Int.ofNat 1248344, Int.negSucc 1821964, Int.ofNat 509305, Int.ofNat 731918, Int.negSucc 813000, Int.ofNat 221238,
    Int.ofNat 231646, Int.negSucc 278115, Int.ofNat 117587, Int.ofNat 17105, Int.negSucc 56609, Int.ofNat 39643, Int.negSucc 14251, Int.ofNat 28,
    Int.ofNat 3829, Int.negSucc 3145, Int.ofNat 1694, Int.negSucc 717, Int.ofNat 253, Int.negSucc 76, Int.ofNat 20, Int.negSucc 4
],
  [
    Int.negSucc 8077381375, Int.ofNat 16368550334, Int.negSucc 16764632361, Int.ofNat 16797225428, Int.negSucc 16042383075, Int.ofNat 14524923229, Int.negSucc 12706217549, Int.ofNat 11154426265,
    Int.negSucc 10158267743, Int.ofNat 9564150274, Int.negSucc 8933176639, Int.ofNat 7870536802, Int.negSucc 6285228896, Int.ofNat 4416308658, Int.negSucc 2655519757, Int.ofNat 1315327446,
    Int.negSucc 499164993, Int.ofNat 117331061, Int.ofNat 4439802, Int.negSucc 19200525, Int.ofNat 11661819, Int.negSucc 7174215, Int.ofNat 5188291, Int.negSucc 1745969,
    Int.negSucc 2054139, Int.ofNat 4167840, Int.negSucc 4085188, Int.ofNat 2867516, Int.negSucc 2452145, Int.ofNat 2842775, Int.negSucc 3706258, Int.ofNat 3384908,
    Int.negSucc 701790, Int.negSucc 3518717, Int.ofNat 7581025, Int.negSucc 8100021, Int.ofNat 3879598, Int.ofNat 3079036, Int.negSucc 8946829, Int.ofNat 9166315,
    Int.negSucc 3391694, Int.negSucc 4379477, Int.ofNat 9040784, Int.negSucc 7006656, Int.ofNat 1823, Int.ofNat 6139082, Int.negSucc 7057760, Int.ofNat 2655030,
    Int.ofNat 3404367, Int.negSucc 5888381, Int.ofNat 2886255, Int.ofNat 1555033, Int.negSucc 3723156, Int.ofNat 2930603, Int.ofNat 389225, Int.negSucc 2995341,
    Int.ofNat 2222809, Int.ofNat 507863, Int.negSucc 2030302, Int.ofNat 1154438, Int.ofNat 427833, Int.negSucc 980650, Int.ofNat 499020, Int.ofNat 123827,
    Int.negSucc 330245, Int.ofNat 200465, Int.negSucc 21906, Int.negSucc 58849, Int.ofNat 54946, Int.negSucc 25131, Int.ofNat 3665, Int.ofNat 4201,
    Int.negSucc 4502, Int.ofNat 2742, Int.negSucc 1274, Int.ofNat 490, Int.negSucc 161, Int.ofNat 46, Int.negSucc 11, Int.ofNat 2
],
  [
    Int.ofNat 4631781185, Int.negSucc 9276204917, Int.ofNat 9243401937, Int.negSucc 9011215153, Int.ofNat 8467739796, Int.negSucc 7639176927, Int.ofNat 6680619453, Int.negSucc 5775189538,
    Int.ofNat 5019941591, Int.negSucc 4383872765, Int.ofNat 3759366793, Int.negSucc 3058548982, Int.ofNat 2281562667, Int.negSucc 1512768914, Int.ofNat 863351473, Int.negSucc 404906898,
    Int.ofNat 142287414, Int.negSucc 26496365, Int.negSucc 6711770, Int.ofNat 8167595, Int.negSucc 3634267, Int.ofNat 643039, Int.ofNat 815063, Int.negSucc 2098303,
    Int.ofNat 2731765, Int.negSucc 3191149, Int.ofNat 3267901, Int.negSucc 3638379, Int.ofNat 4096703, Int.negSucc 3586295, Int.ofNat 1769334, Int.ofNat 2013827,
    Int.negSucc 6013694, Int.ofNat 8180012, Int.negSucc 6786561, Int.ofNat 1281290, Int.ofNat 5298880, Int.negSucc 9435169, Int.ofNat 8326070, Int.negSucc 1935554,
    Int.negSucc 5385869, Int.ofNat 9035366, Int.negSucc 6773737, Int.negSucc 91365, Int.ofNat 6186220, Int.negSucc 7108252, Int.ofNat 3110043, Int.ofNat 2705000,
    Int.negSucc 5852697, Int.ofNat 3665014, Int.ofNat 772128, Int.negSucc 3547770, Int.ofNat 3490717, Int.negSucc 518805, Int.negSucc 2617913, Int.ofNat 2851492,
    Int.negSucc 368298, Int.negSucc 1909720, Int.ofNat 1720502, Int.negSucc 45380, Int.negSucc 1005496, Int.ofNat 783076, Int.negSucc 58445, Int.negSucc 337733,
    Int.ofNat 285790, Int.negSucc 80612, Int.negSucc 47995, Int.ofNat 67636, Int.negSucc 38420, Int.ofNat 10015, Int.ofNat 3104, Int.negSucc 5392,
    Int.ofNat 3767, Int.negSucc 1911, Int.ofNat 789, Int.negSucc 278, Int.ofNat 85, Int.negSucc 23, Int.ofNat 5, Int.negSucc 1
],
  [
    Int.negSucc 2133108042, Int.ofNat 4243596166, Int.negSucc 4158920156, Int.ofNat 3978487379, Int.negSucc 3681542919, Int.ofNat 3285599048, Int.negSucc 2840428678, Int.ofNat 2403020574,
    Int.negSucc 2006488844, Int.ofNat 1652436485, Int.negSucc 1322566437, Int.ofNat 1004012223, Int.negSucc 702139214, Int.ofNat 438889280, Int.negSucc 236495886, Int.ofNat 103951395,
    Int.negSucc 32942413, Int.ofNat 3862439, Int.ofNat 3078830, Int.negSucc 2474184, Int.ofNat 431934, Int.ofNat 789861, Int.negSucc 1884062, Int.ofNat 2895802,
    Int.negSucc 3931875, Int.ofNat 4932894, Int.negSucc 5152034, Int.ofNat 4637311, Int.negSucc 2471706, Int.negSucc 909947, Int.ofNat 4816615, Int.negSucc 7844552,
    Int.ofNat 7887776, Int.negSucc 4647041, Int.negSucc 1256630, Int.ofNat 7055170, Int.negSucc 9337827, Int.ofNat 6868798, Int.negSucc 457436, Int.negSucc 6194059,
    Int.ofNat 8723757, Int.negSucc 5972542, Int.negSucc 388818, Int.ofNat 6141439, Int.negSucc 7017715, Int.ofNat 3141431, Int.ofNat 2274070, Int.negSucc 5663536,
    Int.ofNat 4295433, Int.ofNat 72670, Int.negSucc 3460027, Int.ofNat 3889596, Int.negSucc 1152179, Int.negSucc 2138459, Int.ofNat 3126611, Int.negSucc 1190215,
    Int.negSucc 1514676, Int.ofNat 2112898, Int.negSucc 613667, Int.negSucc 874141, Int.ofNat 1030725, Int.negSucc 297707, Int.negSucc 293008, Int.ofNat 362090,
    Int.negSucc 154203, Int.negSucc 23558, Int.ofNat 75890, Int.negSucc 52891, Int.ofNat 18590, Int.ofNat 642, Int.negSucc 5807, Int.ofNat 4747,
    Int.negSucc 2615, Int.ofNat 1149, Int.negSucc 427, Int.ofNat 138, Int.negSucc 39, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 824454016, Int.negSucc 1632765905, Int.ofNat 1581541048, Int.negSucc 1490291271, Int.ofNat 1358436691, Int.negSucc 1194759080, Int.ofNat 1015374577, Int.negSucc 837796164,
    Int.ofNat 673496308, Int.negSucc 526754695, Int.ofNat 396361230, Int.negSucc 281808513, Int.ofNat 184323049, Int.negSucc 107742097, Int.ofNat 53658579, Int.negSucc 21149603,
    Int.ofNat 5045730, Int.ofNat 468120, Int.negSucc 908848, Int.negSucc 437899, Int.ofNat 2200340, Int.negSucc 3691877, Int.ofNat 5163639, Int.negSucc 5964389,
    Int.ofNat 6146475, Int.negSucc 5062059, Int.ofNat 2657738, Int.ofNat 728598, Int.negSucc 4654433, Int.ofNat 7510185, Int.negSucc 8363099, Int.ofNat 6199281,
    Int.negSucc 1291295, Int.negSucc 4348025, Int.ofNat 8598334, Int.negSucc 8885583, Int.ofNat 4787047, Int.ofNat 1562357, Int.negSucc 7244996, Int.ofNat 8612715,
    Int.negSucc 4964114, Int.negSucc 1153804, Int.ofNat 6378459, Int.negSucc 7092948, Int.ofNat 3044449, Int.ofNat 2274986, Int.negSucc 5615986, Int.ofNat 4693179,
    Int.negSucc 438856, Int.negSucc 3460536, Int.ofNat 4207146, Int.negSucc 1508624, Int.negSucc 1727972, Int.ofNat 3113588, Int.negSucc 1825454, Int.negSucc 947354,
    Int.ofNat 2285139, Int.negSucc 1196509, Int.negSucc 597656, Int.ofNat 1207728, Int.negSucc 571973, Int.negSucc 193434, Int.ofNat 419588, Int.negSucc 238024,
    Int.ofNat 14800, Int.ofNat 78196, Int.negSucc 67723, Int.ofNat 29227, Int.negSucc 3227, Int.negSucc 5714, Int.ofNat 5685, Int.negSucc 3401,
    Int.ofNat 1579, Int.negSucc 614, Int.ofNat 207, Int.negSucc 61, Int.ofNat 16, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 272561286, Int.ofNat 537792465, Int.negSucc 516005364, Int.ofNat 479512661, Int.negSucc 430214861, Int.ofNat 371448841, Int.negSucc 308751239, Int.ofNat 247101557,
    Int.negSucc 190633934, Int.ofNat 141142807, Int.negSucc 99401021, Int.ofNat 65413143, Int.negSucc 39218084, Int.ofNat 20769961, Int.negSucc 9271390, Int.ofNat 3674537,
    Int.negSucc 1939099, Int.ofNat 2710757, Int.negSucc 4267527, Int.ofNat 6062072, Int.negSucc 7296509, Int.ofNat 7757473, Int.negSucc 7193237, Int.ofNat 5278870,
    Int.negSucc 2379802, Int.negSucc 1511137, Int.ofNat 5280898, Int.negSucc 8181555, Int.ofNat 9116375, Int.negSucc 7278746, Int.ofNat 3181446, Int.ofNat 2457062,
    Int.negSucc 7293323, Int.ofNat 9387961, Int.negSucc 7744105, Int.ofNat 2442605, Int.ofNat 3718766, Int.negSucc 7993774, Int.ofNat 8157879, Int.negSucc 3781413,
    Int.negSucc 2201613, Int.ofNat 6528752, Int.negSucc 6787751, Int.ofNat 2674765, Int.ofNat 2617185, Int.negSucc 5570611, Int.ofNat 4589223, Int.negSucc 615711,
    Int.negSucc 3487120, Int.ofNat 4434942, Int.negSucc 1664228, Int.negSucc 1464273, Int.ofNat 2937177, Int.negSucc 2222954, Int.negSucc 333209, Int.ofNat 2248059,
    Int.negSucc 1719160, Int.negSucc 213985, Int.ofNat 1293289, Int.negSucc 853884, Int.negSucc 43766, Int.ofNat 450031, Int.negSucc 325907, Int.ofNat 66404,
    Int.ofNat 73046, Int.negSucc 81853, Int.ofNat 41699, Int.negSucc 8626, Int.negSucc 4995, Int.ofNat 6544, Int.negSucc 4274, Int.ofNat 2093,
    Int.negSucc 847, Int.ofNat 295, Int.negSucc 91, Int.ofNat 25, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc4_p6 : List (List Int) := [
  [
    Int.ofNat 77360039, Int.negSucc 152119170, Int.ofNat 144736801, Int.negSucc 132674752, Int.ofNat 117105362, Int.negSucc 99043894, Int.ofNat 80419424, Int.negSucc 62451661,
    Int.ofNat 46620731, Int.negSucc 33285908, Int.ofNat 22971952, Int.negSucc 15373847, Int.ofNat 10474943, Int.negSucc 7747137, Int.ofNat 6754497, Int.negSucc 6900160,
    Int.ofNat 7447152, Int.negSucc 8044044, Int.ofNat 7958591, Int.negSucc 7258963, Int.ofNat 5428129, Int.negSucc 2855961, Int.negSucc 483357, Int.ofNat 4009548,
    Int.negSucc 7005143, Int.ofNat 8965157, Int.negSucc 8826908, Int.ofNat 6733679, Int.negSucc 2531511, Int.negSucc 2589497, Int.ofNat 7076208, Int.negSucc 9600714,
    Int.ofNat 8534472, Int.negSucc 4449764, Int.negSucc 1512255, Int.ofNat 6930814, Int.negSucc 8956183, Int.ofNat 7047767, Int.negSucc 1693381, Int.negSucc 4338068,
    Int.ofNat 7449933, Int.negSucc 6525551, Int.ofNat 1983140, Int.ofNat 3483529, Int.negSucc 5952237, Int.ofNat 4461296, Int.negSucc 571733, Int.negSucc 3510447,
    Int.ofNat 4520327, Int.negSucc 1712188, Int.negSucc 1338122, Int.ofNat 2732007, Int.negSucc 2413797, Int.ofNat 213413, Int.ofNat 2066080, Int.negSucc 2131776,
    Int.ofNat 218747, Int.ofNat 1287520, Int.negSucc 1116224, Int.ofNat 142573, Int.ofNat 449478, Int.negSucc 410823, Int.ofNat 128739, Int.ofNat 59632,
    Int.negSucc 94071, Int.ofNat 55510, Int.negSucc 15564, Int.negSucc 3525, Int.ofNat 7247, Int.negSucc 5215, Int.ofNat 2694, Int.negSucc 1133,
    Int.ofNat 408, Int.negSucc 129, Int.ofNat 36, Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20228912, Int.ofNat 39739965, Int.negSucc 37756637, Int.ofNat 34573534, Int.negSucc 30639097, Int.ofNat 26197485, Int.negSucc 21893336, Int.ofNat 17876030,
    Int.negSucc 14715915, Int.ofNat 12191485, Int.negSucc 10693084, Int.ofNat 9641788, Int.negSucc 9331274, Int.ofNat 8986239, Int.negSucc 8858647, Int.ofNat 8194162,
    Int.negSucc 7211985, Int.ofNat 5470330, Int.negSucc 3131858, Int.ofNat 341294, Int.ofNat 2830952, Int.negSucc 5565741, Int.ofNat 7901141, Int.negSucc 8698056,
    Int.ofNat 8164677, Int.negSucc 5744652, Int.ofNat 1940802, Int.ofNat 2360099, Int.negSucc 6464242, Int.ofNat 8509725, Int.negSucc 8304338, Int.ofNat 5207518,
    Int.negSucc 233680, Int.negSucc 4598072, Int.ofNat 7936521, Int.negSucc 7636218, Int.ofNat 4154048, Int.ofNat 965704, Int.negSucc 5704357, Int.ofNat 7046854,
    Int.negSucc 4769253, Int.ofNat 292384, Int.ofNat 4308569, Int.negSucc 5778628, Int.ofNat 3585622, Int.ofNat 170264, Int.negSucc 3586556, Int.ofNat 4370701,
    Int.negSucc 1712191, Int.negSucc 1303923, Int.ofNat 2602200, Int.negSucc 2476693, Int.ofNat 612337, Int.ofNat 1834296, Int.negSucc 2417839, Int.ofNat 635852,
    Int.ofNat 1211670, Int.negSucc 1338185, Int.ofNat 345752, Int.ofNat 419915, Int.negSucc 486492, Int.ofNat 197647, Int.ofNat 38322, Int.negSucc 103360,
    Int.ofNat 69954, Int.negSucc 23876, Int.negSucc 1238, Int.ofNat 7716, Int.negSucc 6186, Int.ofNat 3375, Int.negSucc 1475, Int.ofNat 548,
    Int.negSucc 178, Int.ofNat 51, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8476161, Int.negSucc 16915614, Int.ofNat 16342687, Int.negSucc 15757145, Int.ofNat 14763931, Int.negSucc 13901941, Int.ofNat 12813739, Int.negSucc 11956519,
    Int.ofNat 10974140, Int.negSucc 10149700, Int.ofNat 9166131, Int.negSucc 8099256, Int.ofNat 6789257, Int.negSucc 5116491, Int.ofNat 3217698, Int.negSucc 826001,
    Int.negSucc 1536575, Int.ofNat 4192601, Int.negSucc 6294638, Int.ofNat 8106559, Int.negSucc 8760557, Int.ofNat 8398488, Int.negSucc 6671563, Int.ofNat 3674456,
    Int.negSucc 56247, Int.negSucc 3978620, Int.ofNat 6972727, Int.negSucc 8660230, Int.ofNat 8014689, Int.negSucc 5153363, Int.ofNat 901152, Int.ofNat 3924591,
    Int.negSucc 7140085, Int.ofNat 7980751, Int.negSucc 5800067, Int.ofNat 1215563, Int.ofNat 3443335, Int.negSucc 6610384, Int.ofNat 6563395, Int.negSucc 3213124,
    Int.negSucc 1185577, Int.ofNat 4798059, Int.negSucc 5593615, Int.ofNat 2935340, Int.ofNat 788856, Int.negSucc 3540601, Int.ofNat 4189156, Int.negSucc 1747886,
    Int.negSucc 1338121, Int.ofNat 2602200, Int.negSucc 2487437, Int.ofNat 820181, Int.ofNat 1648479, Int.negSucc 2588071, Int.ofNat 978606, Int.ofNat 1101785,
    Int.negSucc 1508537, Int.ofNat 543136, Int.ofNat 369066, Int.negSucc 548614, Int.ofNat 267960, Int.ofNat 10749, Int.negSucc 109154, Int.ofNat 84235,
    Int.negSucc 33215, Int.ofNat 1841, Int.ofNat 7891, Int.negSucc 7144, Int.ofNat 4119, Int.negSucc 1869, Int.ofNat 715, Int.negSucc 238,
    Int.ofNat 70, Int.negSucc 18, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5088978, Int.ofNat 10172900, Int.negSucc 9824799, Int.ofNat 9481664, Int.negSucc 8786688, Int.ofNat 8131543, Int.negSucc 7093844, Int.ofNat 6127804,
    Int.negSucc 4722131, Int.ofNat 3410956, Int.negSucc 1617436, Int.negSucc 34111, Int.ofNat 2105089, Int.negSucc 3908668, Int.ofNat 5866421, Int.negSucc 7332782,
    Int.ofNat 8466000, Int.negSucc 8859666, Int.ofNat 8365950, Int.negSucc 7066109, Int.ofNat 4628896, Int.negSucc 1770035, Int.negSucc 1742136, Int.ofNat 4762842,
    Int.negSucc 7180764, Int.ofNat 8135306, Int.negSucc 7289467, Int.ofNat 4954908, Int.negSucc 1092698, Int.negSucc 2734950, Int.ofNat 5945471, Int.negSucc 7212438,
    Int.ofNat 5958240, Int.negSucc 2944614, Int.negSucc 1342440, Int.ofNat 4726376, Int.negSucc 5989336, Int.ofNat 4852201, Int.negSucc 1276994, Int.negSucc 2392474,
    Int.ofNat 4587113, Int.negSucc 4551985, Int.ofNat 1769942, Int.ofNat 1533456, Int.negSucc 3444027, Int.ofNat 3641382, Int.negSucc 1375157, Int.negSucc 1523661,
    Int.ofNat 2732010, Int.negSucc 2476694, Int.ofNat 820181, Int.ofNat 1578126, Int.negSucc 2664828, Int.ofNat 1202340, Int.ofNat 998694, Int.negSucc 1625186,
    Int.ofNat 712877, Int.ofNat 308834, Int.negSucc 595411, Int.ofNat 334232, Int.negSucc 20356, Int.negSucc 111463, Int.ofNat 97585, Int.negSucc 43092,
    Int.ofNat 5583, Int.ofNat 7744, Int.negSucc 8046, Int.ofNat 4902, Int.negSucc 2307, Int.ofNat 908, Int.negSucc 310, Int.ofNat 94,
    Int.negSucc 25, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1161692, Int.ofNat 2528909, Int.negSucc 2693625, Int.ofNat 3253144, Int.negSucc 3759578, Int.ofNat 4607799, Int.negSucc 5376515, Int.ofNat 6383454,
    Int.negSucc 7263671, Int.ofNat 8205940, Int.negSucc 8943530, Int.ofNat 9479424, Int.negSucc 9704801, Int.ofNat 9405293, Int.negSucc 8705033, Int.ofNat 7210212,
    Int.negSucc 5341715, Int.ofNat 2667131, Int.ofNat 107174, Int.negSucc 3232716, Int.ofNat 5893932, Int.negSucc 7990450, Int.ofNat 8984959, Int.negSucc 8500928,
    Int.ofNat 6741477, Int.negSucc 3456249, Int.negSucc 288085, Int.ofNat 4185262, Int.negSucc 6978290, Int.ofNat 7956326, Int.negSucc 6935573, Int.ofNat 3709193,
    Int.ofNat 322276, Int.negSucc 4237059, Int.ofNat 6545418, Int.negSucc 6202024, Int.ofNat 3755221, Int.ofNat 210287, Int.negSucc 3765531, Int.ofNat 5227612,
    Int.negSucc 4412411, Int.ofNat 1426264, Int.ofNat 1987324, Int.negSucc 3768484, Int.ofNat 3570594, Int.negSucc 1381030, Int.negSucc 1537495, Int.ofNat 2942139,
    Int.negSucc 2413800, Int.ofNat 612338, Int.ofNat 1648479, Int.negSucc 2664828, Int.ofNat 1279920, Int.ofNat 937205, Int.negSucc 1691836, Int.ofNat 836754,
    Int.ofNat 252804, Int.negSucc 627437, Int.ofNat 391399, Int.negSucc 51532, Int.negSucc 110880, Int.ofNat 109357, Int.negSucc 52913, Int.ofNat 9757,
    Int.ofNat 7294, Int.negSucc 8852, Int.ofNat 5694, Int.negSucc 2776, Int.ofNat 1124, Int.negSucc 393, Int.ofNat 121, Int.negSucc 33,
    Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4339234, Int.negSucc 8761311, Int.ofNat 8693743, Int.negSucc 8779999, Int.ofNat 8670722, Int.negSucc 8679631, Int.ofNat 8408449, Int.negSucc 8197476,
    Int.ofNat 7598656, Int.negSucc 6988123, Int.ofNat 5895029, Int.negSucc 4728963, Int.ofNat 3063812, Int.negSucc 1322772, Int.negSucc 768188, Int.ofNat 2819400,
    Int.negSucc 4839571, Int.ofNat 6557914, Int.negSucc 7677964, Int.ofNat 8168378, Int.negSucc 7559809, Int.ofNat 6168853, Int.negSucc 3682330, Int.ofNat 745452,
    Int.ofNat 2451445, Int.negSucc 5218792, Int.ofNat 6879925, Int.negSucc 7223997, Int.ofNat 5716412, Int.negSucc 2983513, Int.negSucc 577334, Int.ofNat 3914390,
    Int.negSucc 5855560, Int.ofNat 6061256, Int.negSucc 4061772, Int.ofNat 786579, Int.ofNat 2519470, Int.negSucc 4838328, Int.ofNat 4810437, Int.negSucc 2831628,
    Int.negSucc 163140, Int.ofNat 3057968, Int.negSucc 3981743, Int.ofNat 2870602, Int.negSucc 564536, Int.negSucc 2119797, Int.ofNat 3173518, Int.negSucc 2150592,
    Int.ofNat 213413, Int.ofNat 1834296, Int.negSucc 2588071, Int.ofNat 1202340, Int.ofNat 937205, Int.negSucc 1713344, Int.ofNat 901964, Int.ofNat 213382,
    Int.negSucc 646730, Int.ofNat 435272, Int.negSucc 79083, Int.negSucc 108454, Int.ofNat 119081, Int.negSucc 62048, Int.ofNat 14050, Int.ofNat 6603,
    Int.negSucc 9537, Int.ofNat 6464, Int.negSucc 3259, Int.ofNat 1354, Int.negSucc 485, Int.ofNat 153, Int.negSucc 43, Int.ofNat 11,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1126823, Int.ofNat 2113355, Int.negSucc 1967387, Int.ofNat 1542922, Int.negSucc 1096823, Int.ofNat 384956, Int.ofNat 371597, Int.negSucc 1351681,
    Int.ofNat 2388343, Int.negSucc 3548636, Int.ofNat 4740086, Int.negSucc 5870460, Int.ofNat 6943877, Int.negSucc 7683827, Int.ofNat 8212856, Int.negSucc 8105885,
    Int.ofNat 7619232, Int.negSucc 6311892, Int.ofNat 4566708, Int.negSucc 2148318, Int.negSucc 494751, Int.ofNat 3187205, Int.negSucc 5563698, Int.ofNat 7054158,
    Int.negSucc 7601530, Int.ofNat 6637551, Int.negSucc 4580978, Int.ofNat 1475239, Int.ofNat 1926001, Int.negSucc 4767082, Int.ofNat 6531248, Int.negSucc 6326740,
    Int.ofNat 4478849, Int.negSucc 1284840, Int.negSucc 2269446, Int.ofNat 4735831, Int.negSucc 5596608, Int.ofNat 4200542, Int.negSucc 1240605, Int.negSucc 1872996,
    Int.ofNat 4152411, Int.negSucc 4272991, Int.ofNat 2365164, Int.ofNat 315153, Int.negSucc 2747658, Int.ofNat 3397305, Int.negSucc 1982877, Int.negSucc 236390,
    Int.ofNat 2066082, Int.negSucc 2417839, Int.ofNat 978606, Int.ofNat 998694, Int.negSucc 1691836, Int.ofNat 901964, Int.ofNat 199210, Int.negSucc 655623,
    Int.ofNat 462807, Int.negSucc 99625, Int.negSucc 105455, Int.ofNat 126479, Int.negSucc 69888, Int.ofNat 18101, Int.ofNat 5772, Int.negSucc 10086,
    Int.ofNat 7179, Int.negSucc 3733, Int.ofNat 1591, Int.negSucc 582, Int.ofNat 187, Int.negSucc 54, Int.ofNat 14, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2547636, Int.ofNat 5185863, Int.negSucc 5215157, Int.ofNat 5418644, Int.negSucc 5535993, Int.ofNat 5803697, Int.negSucc 5934281, Int.ofNat 6167532,
    Int.negSucc 6187962, Int.ofNat 6233824, Int.negSucc 5978601, Int.ofNat 5647540, Int.negSucc 4947652, Int.ofNat 4075902, Int.negSucc 2847567, Int.ofNat 1416431,
    Int.ofNat 207119, Int.negSucc 1925209, Int.ofNat 3485130, Int.negSucc 4860458, Int.ofNat 5626317, Int.negSucc 5854892, Int.ofNat 5184586, Int.negSucc 3817956,
    Int.ofNat 1773165, Int.ofNat 630166, Int.negSucc 2869903, Int.ofNat 4645191, Int.negSucc 5293153, Int.ofNat 4785694, Int.negSucc 3050081, Int.ofNat 486059,
    Int.ofNat 2079210, Int.negSucc 4078717, Int.ofNat 4641095, Int.negSucc 3648639, Int.ofNat 1476921, Int.ofNat 1270286, Int.negSucc 3273718, Int.ofNat 3875302,
    Int.negSucc 2868576, Int.ofNat 513215, Int.ofNat 1790667, Int.negSucc 3070559, Int.ofNat 2835547, Int.negSucc 995402, Int.negSucc 1129448, Int.ofNat 2293580,
    Int.negSucc 2131778, Int.ofNat 635853, Int.ofNat 1101785, Int.negSucc 1625186, Int.ofNat 836754, Int.ofNat 213382, Int.negSucc 655623, Int.ofNat 472186,
    Int.negSucc 110588, Int.negSucc 103081, Int.ofNat 131428, Int.negSucc 75902, Int.ofNat 21540, Int.ofNat 4930, Int.negSucc 10499, Int.ofNat 7809,
    Int.negSucc 4177, Int.ofNat 1822, Int.negSucc 680, Int.ofNat 223, Int.negSucc 65, Int.ofNat 17, Int.negSucc 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc4_p7 : List (List Int) := [
  [
    Int.ofNat 2146616, Int.negSucc 4223663, Int.ofNat 4155986, Int.negSucc 3946629, Int.ofNat 3716436, Int.negSucc 3340034, Int.ofNat 2901898, Int.negSucc 2320931,
    Int.ofNat 1630815, Int.negSucc 826694, Int.negSucc 118443, Int.ofNat 1100079, Int.negSucc 2206742, Int.ofNat 3204462, Int.negSucc 4231199, Int.ofNat 4941976,
    Int.negSucc 5500185, Int.ofNat 5535603, Int.negSucc 5209834, Int.ofNat 4286950, Int.negSucc 2908802, Int.ofNat 1150675, Int.ofNat 871582, Int.negSucc 2717527,
    Int.ofNat 4312700, Int.negSucc 5077729, Int.ofNat 5033266, Int.negSucc 3947637, Int.ofNat 2007655, Int.ofNat 304391, Int.negSucc 2662229, Int.ofNat 4181145,
    Int.negSucc 4631162, Int.ofNat 3715421, Int.negSucc 1611402, Int.negSucc 816535, Int.ofNat 3023658, Int.negSucc 3976067, Int.ofNat 3368258, Int.negSucc 1580200,
    Int.negSucc 904456, Int.ofNat 2749715, Int.negSucc 3206605, Int.ofNat 2264288, Int.negSucc 171347, Int.negSucc 1719546, Int.ofNat 2416093, Int.negSucc 1808899,
    Int.ofNat 218747, Int.ofNat 1211670, Int.negSucc 1508537, Int.ofNat 712877, Int.ofNat 252804, Int.negSucc 646730, Int.ofNat 462807, Int.negSucc 110588,
    Int.negSucc 102187, Int.ofNat 133900, Int.negSucc 79681, Int.ofNat 24042, Int.ofNat 4208, Int.negSucc 10787, Int.ofNat 8326, Int.negSucc 4566,
    Int.ofNat 2034, Int.negSucc 775, Int.ofNat 259, Int.negSucc 77, Int.ofNat 20, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 356038, Int.negSucc 793109, Int.ofNat 847586, Int.negSucc 1062846, Int.ofNat 1246427, Int.negSucc 1583856, Int.ofNat 1876291, Int.negSucc 2301212,
    Int.ofNat 2654611, Int.negSucc 3092463, Int.ofNat 3415239, Int.negSucc 3737965, Int.ofNat 3888717, Int.negSucc 3922353, Int.ofNat 3733661, Int.negSucc 3310335,
    Int.ofNat 2662517, Int.negSucc 1729580, Int.ofNat 671581, Int.ofNat 572541, Int.negSucc 1714697, Int.ofNat 2762341, Int.negSucc 3417601, Int.ofNat 3624687,
    Int.negSucc 3274351, Int.ofNat 2323312, Int.negSucc 1001623, Int.negSucc 600907, Int.ofNat 2013877, Int.negSucc 2999385, Int.ofNat 3256672, Int.negSucc 2617407,
    Int.ofNat 1341106, Int.ofNat 374439, Int.negSucc 1899124, Int.ofNat 2744408, Int.negSucc 2692191, Int.ofNat 1578932, Int.ofNat 19992, Int.negSucc 1536356,
    Int.ofNat 2407816, Int.negSucc 2078354, Int.ofNat 896617, Int.ofNat 613925, Int.negSucc 1810332, Int.ofNat 1872239, Int.negSucc 987358, Int.negSucc 265868,
    Int.ofNat 1287522, Int.negSucc 1338186, Int.ofNat 543136, Int.ofNat 308834, Int.negSucc 627437, Int.ofNat 435272, Int.negSucc 99625, Int.negSucc 103081,
    Int.ofNat 133900, Int.negSucc 80970, Int.ofNat 25358, Int.ofNat 3721, Int.negSucc 10966, Int.ofNat 8711, Int.negSucc 4880, Int.ofNat 2216,
    Int.negSucc 859, Int.ofNat 292, Int.negSucc 88, Int.ofNat 24, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1467354, Int.ofNat 2916675, Int.negSucc 2922514, Int.ofNat 2890489, Int.negSucc 2865643, Int.ofNat 2798057, Int.negSucc 2704791, Int.ofNat 2562924,
    Int.negSucc 2349533, Int.ofNat 2085801, Int.negSucc 1701316, Int.ofNat 1278465, Int.negSucc 702025, Int.ofNat 126384, Int.ofNat 589735, Int.negSucc 1227423,
    Int.ofNat 1918138, Int.negSucc 2419590, Int.ofNat 2811033, Int.negSucc 2909904, Int.ofNat 2719283, Int.negSucc 2222444, Int.ofNat 1368417, Int.negSucc 370652,
    Int.negSucc 807123, Int.ofNat 1793630, Int.negSucc 2549729, Int.ofNat 2795408, Int.negSucc 2449514, Int.ofNat 1610204, Int.negSucc 294126, Int.negSucc 1015178,
    Int.ofNat 2116007, Int.negSucc 2597560, Int.ofNat 2250774, Int.negSucc 1278448, Int.negSucc 193976, Int.ofNat 1503717, Int.negSucc 2215798, Int.ofNat 2107058,
    Int.negSucc 1062352, Int.negSucc 320354, Int.ofNat 1486387, Int.negSucc 1978756, Int.ofNat 1426108, Int.negSucc 312115, Int.negSucc 803255, Int.ofNat 1397714,
    Int.negSucc 1116226, Int.ofNat 345752, Int.ofNat 369066, Int.negSucc 595411, Int.ofNat 391399, Int.negSucc 79083, Int.negSucc 105455, Int.ofNat 131428,
    Int.negSucc 79681, Int.ofNat 25358, Int.ofNat 3550, Int.negSucc 11051, Int.ofNat 8948, Int.negSucc 5100, Int.ofNat 2355, Int.negSucc 928,
    Int.ofNat 321, Int.negSucc 99, Int.ofNat 27, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 767907, Int.negSucc 1473098, Int.ofNat 1452264, Int.negSucc 1305104, Int.ofNat 1192702, Int.negSucc 953437, Int.ofNat 736517, Int.negSucc 399060,
    Int.ofNat 70609, Int.ofNat 354538, Int.negSucc 777450, Int.ofNat 1243184, Int.negSucc 1697249, Int.ofNat 2102466, Int.negSucc 2463320, Int.ofNat 2655049,
    Int.negSucc 2751294, Int.ofNat 2569537, Int.negSucc 2249723, Int.ofNat 1627426, Int.negSucc 881815, Int.negSucc 31027, Int.ofNat 951499, Int.negSucc 1740243,
    Int.ofNat 2337399, Int.negSucc 2486386, Int.ofNat 2285433, Int.negSucc 1577458, Int.ofNat 587668, Int.ofNat 526092, Int.negSucc 1563333, Int.ofNat 2120316,
    Int.negSucc 2202421, Int.ofNat 1604393, Int.negSucc 552569, Int.negSucc 587746, Int.ofNat 1601491, Int.negSucc 1917061, Int.ofNat 1577181, Int.negSucc 673320,
    Int.negSucc 548940, Int.ofNat 1350397, Int.negSucc 1571702, Int.ofNat 1103049, Int.negSucc 42818, Int.negSucc 776573, Int.ofNat 1139050, Int.negSucc 909110,
    Int.ofNat 142573, Int.ofNat 419915, Int.negSucc 548614, Int.ofNat 334232, Int.negSucc 51532, Int.negSucc 108454, Int.ofNat 126479, Int.negSucc 75902,
    Int.ofNat 24042, Int.ofNat 3721, Int.negSucc 11051, Int.ofNat 9027, Int.negSucc 5213, Int.ofNat 2442, Int.negSucc 978, Int.ofNat 343,
    Int.negSucc 107, Int.ofNat 30, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 213909, Int.negSucc 450691, Int.ofNat 470838, Int.negSucc 536901, Int.ofNat 595908, Int.negSucc 700418, Int.ofNat 788221, Int.negSucc 917882,
    Int.ofNat 1014518, Int.negSucc 1142444, Int.ofNat 1214195, Int.negSucc 1296748, Int.ofNat 1296726, Int.negSucc 1278065, Int.ofNat 1157459, Int.negSucc 988755,
    Int.ofNat 723474, Int.negSucc 399125, Int.ofNat 27397, Int.ofNat 374277, Int.negSucc 726382, Int.ofNat 1033185, Int.negSucc 1179031, Int.ofNat 1191684,
    Int.negSucc 994018, Int.ofNat 638688, Int.negSucc 163512, Int.negSucc 362449, Int.ofNat 790212, Int.negSucc 1066829, Int.ofNat 1063839, Int.negSucc 795521,
    Int.ofNat 317904, Int.ofNat 266708, Int.negSucc 739487, Int.ofNat 982415, Int.negSucc 887361, Int.ofNat 462102, Int.ofNat 97809, Int.negSucc 618332,
    Int.ofNat 864496, Int.negSucc 705789, Int.ofNat 266821, Int.ofNat 293459, Int.negSucc 693640, Int.ofNat 697137, Int.negSucc 387241, Int.negSucc 78276,
    Int.ofNat 449479, Int.negSucc 486493, Int.ofNat 267960, Int.negSucc 20356, Int.negSucc 110880, Int.ofNat 119081, Int.negSucc 69888, Int.ofNat 21540,
    Int.ofNat 4208, Int.negSucc 10966, Int.ofNat 8948, Int.negSucc 5213, Int.ofNat 2472, Int.negSucc 1003, Int.ofNat 357, Int.negSucc 113,
    Int.ofNat 32, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 514248, Int.ofNat 1004138, Int.negSucc 1012722, Int.ofNat 972462, Int.negSucc 958540, Int.ofNat 895994, Int.negSucc 846672, Int.ofNat 751207,
    Int.negSucc 650299, Int.ofNat 511435, Int.negSucc 346080, Int.ofNat 161406, Int.ofNat 66454, Int.negSucc 280117, Int.ofNat 539103, Int.negSucc 735355,
    Int.ofNat 954488, Int.negSucc 1057691, Int.ofNat 1135549, Int.negSucc 1065380, Int.ofNat 914407, Int.negSucc 640728, Int.ofNat 264778, Int.ofNat 128170,
    Int.negSucc 567610, Int.ofNat 867833, Int.negSucc 1084424, Int.ofNat 1058642, Int.negSucc 835578, Int.ofNat 442909, Int.ofNat 103444, Int.negSucc 568136,
    Int.ofNat 949273, Int.negSucc 1032926, Int.ofNat 812824, Int.negSucc 388534, Int.negSucc 225191, Int.ofNat 682926, Int.negSucc 915196, Int.ofNat 814394,
    Int.negSucc 334741, Int.negSucc 191655, Int.ofNat 644704, Int.negSucc 818886, Int.ofNat 544322, Int.negSucc 144844, Int.negSucc 284219, Int.ofNat 530372,
    Int.negSucc 410823, Int.ofNat 197647, Int.ofNat 10749, Int.negSucc 111463, Int.ofNat 109357, Int.negSucc 62048, Int.ofNat 18101, Int.ofNat 4930,
    Int.negSucc 10787, Int.ofNat 8711, Int.negSucc 5100, Int.ofNat 2442, Int.negSucc 1003, Int.ofNat 362, Int.negSucc 117, Int.ofNat 34,
    Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 287406, Int.negSucc 543681, Int.ofNat 542762, Int.negSucc 479365, Int.ofNat 443335, Int.negSucc 345099, Int.ofNat 269002, Int.negSucc 134223,
    Int.ofNat 15163, Int.ofNat 151335, Int.negSucc 307487, Int.ofNat 486963, Int.negSucc 657277, Int.ofNat 810859, Int.negSucc 949540, Int.ofNat 1019458,
    Int.negSucc 1062328, Int.ofNat 988998, Int.negSucc 877291, Int.ofNat 636540, Int.negSucc 361453, Int.ofNat 10274, Int.ofNat 341270, Int.negSucc 647155,
    Int.ofNat 891842, Int.negSucc 957635, Int.ofNat 908440, Int.negSucc 647005, Int.ofNat 283915, Int.ofNat 144456, Int.negSucc 563202, Int.ofNat 798726,
    Int.negSucc 880213, Int.ofNat 679092, Int.negSucc 298543, Int.negSucc 139313, Int.ofNat 575572, Int.negSucc 737400, Int.ofNat 672374, Int.negSucc 360223,
    Int.negSucc 125199, Int.ofNat 460670, Int.negSucc 624877, Int.ofNat 512301, Int.negSucc 118104, Int.negSucc 185916, Int.ofNat 391331, Int.negSucc 383962,
    Int.ofNat 128738, Int.ofNat 38323, Int.negSucc 109154, Int.ofNat 97585, Int.negSucc 52913, Int.ofNat 14050, Int.ofNat 5772, Int.negSucc 10499,
    Int.ofNat 8326, Int.negSucc 4880, Int.ofNat 2355, Int.negSucc 978, Int.ofNat 357, Int.negSucc 117, Int.ofNat 34, Int.negSucc 9,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 10277, Int.ofNat 8959, Int.negSucc 4347, Int.negSucc 23654, Int.ofNat 44008, Int.negSucc 87953, Int.ofNat 122615, Int.negSucc 179902,
    Int.ofNat 224802, Int.negSucc 288410, Int.ofNat 334680, Int.negSucc 390970, Int.ofNat 423522, Int.negSucc 452009, Int.ofNat 450998, Int.negSucc 428919,
    Int.ofNat 376649, Int.negSucc 290498, Int.ofNat 184392, Int.negSucc 46472, Int.negSucc 86788, Int.ofNat 226913, Int.negSucc 328853, Int.ofNat 395476,
    Int.negSucc 400115, Int.ofNat 336833, Int.negSucc 222302, Int.ofNat 53734, Int.ofNat 112732, Int.negSucc 262482, Int.ofNat 346431, Int.negSucc 338098,
    Int.ofNat 251485, Int.negSucc 82511, Int.negSucc 97301, Int.ofNat 242966, Int.negSucc 313341, Int.ofNat 255328, Int.negSucc 122794, Int.negSucc 57585,
    Int.ofNat 212808, Int.negSucc 249460, Int.ofNat 192459, Int.negSucc 45131, Int.negSucc 125873, Int.ofNat 191251, Int.negSucc 175396, Int.ofNat 75103,
    Int.ofNat 59633, Int.negSucc 103360, Int.ofNat 84235, Int.negSucc 43092, Int.ofNat 9757, Int.ofNat 6603, Int.negSucc 10086, Int.ofNat 7809,
    Int.negSucc 4566, Int.ofNat 2216, Int.negSucc 928, Int.ofNat 343, Int.negSucc 113, Int.ofNat 34, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc4_p8 : List (List Int) := [
  [
    Int.negSucc 100284, Int.ofNat 195126, Int.negSucc 199229, Int.ofNat 192572, Int.negSucc 193805, Int.ofNat 184750, Int.negSucc 180201, Int.ofNat 166506,
    Int.negSucc 152241, Int.ofNat 131209, Int.negSucc 103363, Int.ofNat 73133, Int.negSucc 30123, Int.negSucc 8194, Int.ofNat 62392, Int.negSucc 102201,
    Int.ofNat 154962, Int.negSucc 182976, Int.ofNat 213160, Int.negSucc 212386, Int.ofNat 197752, Int.negSucc 157018, Int.ofNat 90334, Int.negSucc 18227,
    Int.negSucc 75148, Int.ofNat 142452, Int.negSucc 204111, Int.ofNat 216941, Int.negSucc 190578, Int.ofNat 126367, Int.negSucc 18028, Int.negSucc 79714,
    Int.ofNat 175849, Int.negSucc 214541, Int.ofNat 190776, Int.negSucc 120468, Int.negSucc 7331, Int.ofNat 112771, Int.negSucc 184795, Int.ofNat 190490,
    Int.negSucc 104736, Int.negSucc 2422, Int.ofNat 113911, Int.negSucc 179267, Int.ofNat 143923, Int.negSucc 74759, Int.negSucc 21289, Int.ofNat 96221,
    Int.negSucc 94071, Int.ofNat 69954, Int.negSucc 33215, Int.ofNat 5583, Int.ofNat 7294, Int.negSucc 9537, Int.ofNat 7179, Int.negSucc 4177,
    Int.ofNat 2034, Int.negSucc 859, Int.ofNat 321, Int.negSucc 107, Int.ofNat 32, Int.negSucc 9, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 83130, Int.negSucc 156602, Int.ofNat 158742, Int.negSucc 141608, Int.ofNat 135180, Int.negSucc 109851, Int.ofNat 93082, Int.negSucc 58866,
    Int.ofNat 30197, Int.ofNat 12188, Int.negSucc 52393, Int.ofNat 98939, Int.negSucc 146058, Int.ofNat 187698, Int.negSucc 230779, Int.ofNat 253234,
    Int.negSucc 275179, Int.ofNat 262582, Int.negSucc 245278, Int.ofNat 189093, Int.negSucc 124867, Int.ofNat 35976, Int.ofNat 58350, Int.negSucc 142950,
    Int.ofNat 221103, Int.negSucc 249994, Int.ofNat 255684, Int.negSucc 198663, Int.ofNat 111641, Int.ofNat 346, Int.negSucc 123078, Int.ofNat 199636,
    Int.negSucc 245887, Int.ofNat 210624, Int.negSucc 120439, Int.ofNat 5084, Int.ofNat 130005, Int.negSucc 194044, Int.ofNat 203286, Int.negSucc 137407,
    Int.ofNat 4162, Int.ofNat 98574, Int.negSucc 171153, Int.ofNat 169226, Int.negSucc 72554, Int.negSucc 7702, Int.ofNat 83121, Int.negSucc 108654,
    Int.ofNat 55509, Int.negSucc 23876, Int.ofNat 1841, Int.ofNat 7744, Int.negSucc 8852, Int.ofNat 6464, Int.negSucc 3733, Int.ofNat 1822,
    Int.negSucc 775, Int.ofNat 292, Int.negSucc 99, Int.ofNat 30, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 34080, Int.ofNat 62047, Int.negSucc 62557, Int.ofNat 50831, Int.negSucc 45394, Int.ofNat 27863, Int.negSucc 16006, Int.negSucc 7152,
    Int.ofNat 25407, Int.negSucc 52732, Int.ofNat 75851, Int.negSucc 103506, Int.ofNat 127285, Int.negSucc 148341, Int.ofNat 165311, Int.negSucc 170434,
    Int.ofNat 170986, Int.negSucc 151741, Int.ofNat 128172, Int.negSucc 83208, Int.ofNat 36486, Int.ofNat 21844, Int.negSucc 76007, Int.ofNat 120769,
    Int.negSucc 153521, Int.ofNat 155073, Int.negSucc 140016, Int.ofNat 90045, Int.negSucc 28792, Int.negSucc 40650, Int.ofNat 104579, Int.negSucc 134839,
    Int.ofNat 141554, Int.negSucc 100841, Int.ofNat 36180, Int.ofNat 34103, Int.negSucc 102151, Int.ofNat 119985, Int.negSucc 104926, Int.ofNat 50177,
    Int.ofNat 29688, Int.negSucc 78059, Int.ofNat 101506, Int.negSucc 79364, Int.ofNat 12939, Int.ofNat 29096, Int.negSucc 59932, Int.ofNat 57211,
    Int.negSucc 15564, Int.negSucc 1238, Int.ofNat 7891, Int.negSucc 8046, Int.ofNat 5694, Int.negSucc 3259, Int.ofNat 1591, Int.negSucc 680,
    Int.ofNat 259, Int.negSucc 88, Int.ofNat 27, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2223, Int.negSucc 2679, Int.ofNat 2404, Int.ofNat 1429, Int.negSucc 3702, Int.ofNat 9554, Int.negSucc 13678, Int.ofNat 21236,
    Int.negSucc 26756, Int.ofNat 35153, Int.negSucc 41034, Int.ofNat 48564, Int.negSucc 52986, Int.ofNat 57060, Int.negSucc 57556, Int.ofNat 55243,
    Int.negSucc 49490, Int.ofNat 38944, Int.negSucc 26320, Int.ofNat 8872, Int.ofNat 7742, Int.negSucc 26043, Int.ofNat 39705, Int.negSucc 49276,
    Int.ofNat 51579, Int.negSucc 44796, Int.ofNat 31995, Int.negSucc 11049, Int.negSucc 9918, Int.ofNat 30012, Int.negSucc 42845, Int.ofNat 43886,
    Int.negSucc 35738, Int.ofNat 15439, Int.ofNat 7192, Int.negSucc 27035, Int.ofNat 39374, Int.negSucc 34608, Int.ofNat 20670, Int.ofNat 1647,
    Int.negSucc 23379, Int.ofNat 30463, Int.negSucc 27273, Int.ofNat 11011, Int.ofNat 11210, Int.negSucc 20215, Int.ofNat 22035, Int.negSucc 12611,
    Int.negSucc 3525, Int.ofNat 7716, Int.negSucc 7144, Int.ofNat 4902, Int.negSucc 2776, Int.ofNat 1354, Int.negSucc 582, Int.ofNat 223,
    Int.negSucc 77, Int.ofNat 24, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8154, Int.negSucc 15785, Int.ofNat 16217, Int.negSucc 15621, Int.ofNat 15823, Int.negSucc 15069, Int.ofNat 14785, Int.negSucc 13697,
    Int.ofNat 12584, Int.negSucc 10943, Int.ofNat 8653, Int.negSucc 6295, Int.ofNat 2670, Int.ofNat 339, Int.negSucc 4990, Int.ofNat 8151,
    Int.negSucc 12771, Int.ofNat 15032, Int.negSucc 17801, Int.ofNat 17781, Int.negSucc 16731, Int.ofNat 13473, Int.negSucc 7874, Int.ofNat 1994,
    Int.ofNat 6081, Int.negSucc 11690, Int.ofNat 17220, Int.negSucc 18448, Int.ofNat 16412, Int.negSucc 11218, Int.ofNat 1880, Int.ofNat 6368,
    Int.negSucc 14960, Int.ofNat 18575, Int.negSucc 16830, Int.ofNat 11221, Int.negSucc 98, Int.negSucc 9051, Int.ofNat 15691, Int.negSucc 16817,
    Int.ofNat 9614, Int.negSucc 588, Int.negSucc 9330, Int.ofNat 15761, Int.negSucc 13199, Int.ofNat 7955, Int.ofNat 43, Int.negSucc 6949,
    Int.ofNat 7247, Int.negSucc 6186, Int.ofNat 4119, Int.negSucc 2307, Int.ofNat 1124, Int.negSucc 485, Int.ofNat 187, Int.negSucc 65,
    Int.ofNat 20, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7610, Int.ofNat 14194, Int.negSucc 14517, Int.ofNat 12800, Int.negSucc 12314, Int.ofNat 9850, Int.negSucc 8379, Int.ofNat 5117,
    Int.negSucc 2501, Int.negSucc 1479, Int.ofNat 5224, Int.negSucc 9539, Int.ofNat 14003, Int.negSucc 17804, Int.ofNat 21973, Int.negSucc 23941,
    Int.ofNat 26194, Int.negSucc 24872, Int.ofNat 23442, Int.negSucc 18059, Int.ofNat 12103, Int.negSucc 3687, Int.negSucc 5338, Int.ofNat 13334,
    Int.negSucc 21089, Int.ofNat 23853, Int.negSucc 24815, Int.ofNat 19468, Int.negSucc 11322, Int.ofNat 668, Int.ofNat 11447, Int.negSucc 18955,
    Int.ofNat 24083, Int.negSucc 21067, Int.ofNat 12676, Int.negSucc 1747, Int.negSucc 11863, Int.ofNat 18437, Int.negSucc 20145, Int.ofNat 14405,
    Int.negSucc 1428, Int.negSucc 8616, Int.ofNat 16507, Int.negSucc 17357, Int.ofNat 8388, Int.negSucc 1249, Int.negSucc 6398, Int.ofNat 9748,
    Int.negSucc 5214, Int.ofNat 3375, Int.negSucc 1869, Int.ofNat 908, Int.negSucc 393, Int.ofNat 153, Int.negSucc 54, Int.ofNat 17,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4493, Int.negSucc 8217, Int.ofNat 8396, Int.negSucc 7043, Int.ofNat 6575, Int.negSucc 4612, Int.ofNat 3411, Int.negSucc 840,
    Int.negSucc 1145, Int.ofNat 4195, Int.negSucc 6862, Int.ofNat 10012, Int.negSucc 12962, Int.ofNat 15489, Int.negSucc 17920, Int.ofNat 18802,
    Int.negSucc 19575, Int.ofNat 17819, Int.negSucc 15861, Int.ofNat 11155, Int.negSucc 6234, Int.negSucc 273, Int.ofNat 6707, Int.negSucc 12164,
    Int.ofNat 16863, Int.negSucc 17821, Int.ofNat 17255, Int.negSucc 12266, Int.ofNat 5687, Int.ofNat 2279, Int.negSucc 10477, Int.ofNat 14916,
    Int.negSucc 17225, Int.ofNat 13674, Int.negSucc 6810, Int.negSucc 1286, Int.ofNat 10359, Int.negSucc 13768, Int.ofNat 13609, Int.negSucc 8337,
    Int.negSucc 1161, Int.ofNat 7619, Int.negSucc 12032, Int.ofNat 11186, Int.negSucc 4030, Int.negSucc 798, Int.ofNat 5466, Int.negSucc 6683,
    Int.ofNat 2694, Int.negSucc 1475, Int.ofNat 715, Int.negSucc 310, Int.ofNat 121, Int.negSucc 43, Int.ofNat 14, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2088, Int.ofNat 3759, Int.negSucc 3841, Int.ofNat 3091, Int.negSucc 2813, Int.ofNat 1721, Int.negSucc 1048, Int.negSucc 372,
    Int.ofNat 1448, Int.negSucc 3110, Int.ofNat 4510, Int.negSucc 6184, Int.ofNat 7667, Int.negSucc 8940, Int.ofNat 10063, Int.negSucc 10376,
    Int.ofNat 10546, Int.negSucc 9390, Int.ofNat 8096, Int.negSucc 5375, Int.ofNat 2599, Int.ofNat 964, Int.negSucc 4346, Int.ofNat 7145,
    Int.negSucc 9385, Int.ofNat 9603, Int.negSucc 8958, Int.ofNat 6003, Int.negSucc 2329, Int.negSucc 1964, Int.ofNat 6158, Int.negSucc 8239,
    Int.ofNat 9087, Int.negSucc 6830, Int.ofNat 2976, Int.ofNat 1367, Int.negSucc 5975, Int.ofNat 7415, Int.negSucc 6962, Int.ofNat 3865,
    Int.ofNat 1204, Int.negSucc 4405, Int.ofNat 6406, Int.negSucc 5571, Int.ofNat 1599, Int.ofNat 853, Int.negSucc 3102, Int.ofNat 3431,
    Int.negSucc 1133, Int.ofNat 548, Int.negSucc 238, Int.ofNat 94, Int.negSucc 33, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc4_p9 : List (List Int) := [
  [
    Int.ofNat 818, Int.negSucc 1453, Int.ofNat 1485, Int.negSucc 1149, Int.ofNat 1020, Int.negSucc 530, Int.ofNat 227, Int.ofNat 407,
    Int.negSucc 881, Int.ofNat 1617, Int.negSucc 2220, Int.ofNat 2949, Int.negSucc 3569, Int.ofNat 4102, Int.negSucc 4541, Int.ofNat 4631,
    Int.negSucc 4635, Int.ofNat 4065, Int.negSucc 3428, Int.ofNat 2178, Int.negSucc 922, Int.negSucc 660, Int.ofNat 2121, Int.negSucc 3310,
    Int.ofNat 4211, Int.negSucc 4221, Int.ofNat 3841, Int.negSucc 2466, Int.ofNat 814, Int.ofNat 1073, Int.negSucc 2853, Int.ofNat 3679,
    Int.negSucc 3940, Int.ofNat 2851, Int.negSucc 1114, Int.negSucc 789, Int.ofNat 2736, Int.negSucc 3257, Int.ofNat 2956, Int.negSucc 1524,
    Int.negSucc 690, Int.ofNat 2018, Int.negSucc 2794, Int.ofNat 2322, Int.negSucc 545, Int.negSucc 486, Int.ofNat 1402, Int.negSucc 1457,
    Int.ofNat 408, Int.negSucc 178, Int.ofNat 70, Int.negSucc 25, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 280, Int.ofNat 490, Int.negSucc 501, Int.ofNat 373, Int.negSucc 322, Int.ofNat 135, Int.negSucc 19, Int.negSucc 222,
    Int.ofNat 401, Int.negSucc 679, Int.ofNat 903, Int.negSucc 1175, Int.ofNat 1400, Int.negSucc 1593, Int.ofNat 1743, Int.negSucc 1763,
    Int.ofNat 1744, Int.negSucc 1513, Int.ofNat 1254, Int.negSucc 768, Int.ofNat 286, Int.ofNat 314, Int.negSucc 857, Int.ofNat 1293,
    Int.negSucc 1609, Int.ofNat 1589, Int.negSucc 1419, Int.ofNat 881, Int.negSucc 249, Int.negSucc 461, Int.ofNat 1114, Int.negSucc 1401,
    Int.ofNat 1469, Int.negSucc 1032, Int.ofNat 366, Int.ofNat 348, Int.negSucc 1060, Int.ofNat 1225, Int.negSucc 1085, Int.ofNat 526,
    Int.ofNat 303, Int.negSucc 781, Int.ofNat 1046, Int.negSucc 840, Int.ofNat 163, Int.ofNat 211, Int.negSucc 537, Int.ofNat 534,
    Int.negSucc 129, Int.ofNat 51, Int.negSucc 18, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 85, Int.negSucc 147, Int.ofNat 150, Int.negSucc 107, Int.ofNat 90, Int.negSucc 27, Int.negSucc 10, Int.ofNat 91,
    Int.negSucc 150, Int.ofNat 243, Int.negSucc 316, Int.ofNat 406, Int.negSucc 478, Int.ofNat 540, Int.negSucc 585, Int.ofNat 588,
    Int.negSucc 577, Int.ofNat 496, Int.negSucc 405, Int.ofNat 241, Int.negSucc 78, Int.negSucc 120, Int.ofNat 299, Int.negSucc 440,
    Int.ofNat 538, Int.negSucc 526, Int.ofNat 462, Int.negSucc 279, Int.ofNat 67, Int.ofNat 167, Int.negSucc 379, Int.ofNat 467,
    Int.negSucc 482, Int.ofNat 331, Int.negSucc 107, Int.negSucc 128, Int.ofNat 358, Int.negSucc 405, Int.ofNat 351, Int.negSucc 162,
    Int.negSucc 111, Int.ofNat 263, Int.negSucc 344, Int.ofNat 269, Int.negSucc 43, Int.negSucc 77, Int.ofNat 179, Int.negSucc 172,
    Int.ofNat 36, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 23, Int.ofNat 39, Int.negSucc 40, Int.ofNat 28, Int.negSucc 22, Int.ofNat 4, Int.ofNat 7, Int.negSucc 31,
    Int.ofNat 49, Int.negSucc 76, Int.ofNat 97, Int.negSucc 124, Int.ofNat 144, Int.negSucc 162, Int.ofNat 175, Int.negSucc 175,
    Int.ofNat 170, Int.negSucc 145, Int.ofNat 117, Int.negSucc 68, Int.ofNat 19, Int.ofNat 39, Int.negSucc 92, Int.ofNat 133,
    Int.negSucc 160, Int.ofNat 155, Int.negSucc 135, Int.ofNat 79, Int.negSucc 16, Int.negSucc 52, Int.ofNat 114, Int.negSucc 139,
    Int.ofNat 141, Int.negSucc 95, Int.ofNat 28, Int.ofNat 40, Int.negSucc 107, Int.ofNat 119, Int.negSucc 102, Int.ofNat 45,
    Int.ofNat 35, Int.negSucc 79, Int.ofNat 101, Int.negSucc 77, Int.ofNat 10, Int.ofNat 24, Int.negSucc 53, Int.ofNat 50,
    Int.negSucc 9, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 5, Int.negSucc 9, Int.ofNat 10, Int.negSucc 6, Int.ofNat 5, Int.negSucc 0, Int.negSucc 2, Int.ofNat 9,
    Int.negSucc 14, Int.ofNat 21, Int.negSucc 27, Int.ofNat 34, Int.negSucc 39, Int.ofNat 44, Int.negSucc 47, Int.ofNat 47,
    Int.negSucc 45, Int.ofNat 38, Int.negSucc 30, Int.ofNat 17, Int.negSucc 4, Int.negSucc 11, Int.ofNat 25, Int.negSucc 36,
    Int.ofNat 43, Int.negSucc 41, Int.ofNat 35, Int.negSucc 20, Int.ofNat 3, Int.ofNat 14, Int.negSucc 31, Int.ofNat 37,
    Int.negSucc 37, Int.ofNat 24, Int.negSucc 6, Int.negSucc 11, Int.ofNat 29, Int.negSucc 31, Int.ofNat 26, Int.negSucc 11,
    Int.negSucc 9, Int.ofNat 21, Int.negSucc 26, Int.ofNat 20, Int.negSucc 2, Int.negSucc 6, Int.ofNat 14, Int.negSucc 13,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 2,
    Int.ofNat 3, Int.negSucc 5, Int.ofNat 6, Int.negSucc 8, Int.ofNat 9, Int.negSucc 10, Int.ofNat 11, Int.negSucc 11,
    Int.ofNat 11, Int.negSucc 9, Int.ofNat 7, Int.negSucc 4, Int.ofNat 0, Int.ofNat 2, Int.negSucc 6, Int.ofNat 8,
    Int.negSucc 10, Int.ofNat 10, Int.negSucc 8, Int.ofNat 4, Int.negSucc 0, Int.negSucc 3, Int.ofNat 7, Int.negSucc 9,
    Int.ofNat 9, Int.negSucc 5, Int.ofNat 1, Int.ofNat 2, Int.negSucc 7, Int.ofNat 7, Int.negSucc 6, Int.ofNat 2,
    Int.ofNat 2, Int.negSucc 5, Int.ofNat 6, Int.negSucc 4, Int.ofNat 0, Int.ofNat 1, Int.negSucc 3, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LHB_bxc4_M : List (List Int) := st_LHB_bxc4_p0 ++ st_LHB_bxc4_p1 ++ st_LHB_bxc4_p2 ++ st_LHB_bxc4_p3 ++ st_LHB_bxc4_p4 ++ st_LHB_bxc4_p5 ++ st_LHB_bxc4_p6 ++ st_LHB_bxc4_p7 ++ st_LHB_bxc4_p8 ++ st_LHB_bxc4_p9
def st_LHB_bxc4 : List (List Int) × Nat := (st_LHB_bxc4_M, 153967235569)
private theorem cert_LHB_bxc4_s0 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 0 (st_LHB_bxc4).1 823 = true := by decide +kernel
private theorem cert_LHB_bxc4_s1 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 16 (st_LHB_bxc4).1 722 = true := by decide +kernel
private theorem cert_LHB_bxc4_s2 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 32 (st_LHB_bxc4).1 715 = true := by decide +kernel
private theorem cert_LHB_bxc4_s3 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 48 (st_LHB_bxc4).1 689 = true := by decide +kernel
private theorem cert_LHB_bxc4_s4 :
    bsCheckConv80Slice (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 64 (st_LHB_bxc4).1 721 = true := by decide +kernel
private theorem cert_LHB_bxc4_sj :
    bsCheckConv80Join (bsPrepBCx false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) st_LHB_bxc4 823 722 715 689 721 = true := by decide +kernel

theorem cert_LHB_bxc4 :
    bTube2DEq (fStageBCxChunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs)
      st_LHB_bxc4 = true :=
  cert_fStageBCxChunk_split5 false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs st_LHB_bxc4
    823 722 715 689 721 cert_LHB_bxc4_s0 cert_LHB_bxc4_s1 cert_LHB_bxc4_s2 cert_LHB_bxc4_s3 cert_LHB_bxc4_s4 cert_LHB_bxc4_sj

end TruthMines.UnconditionalPrimeGaps

import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_Ba2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_bxc3_p0 : List (List Int) := [
  [
    Int.ofNat 1852250180771, Int.negSucc 3176810772888, Int.ofNat 1822590361512, Int.negSucc 209839230395, Int.negSucc 1040894004105, Int.ofNat 1548036664086, Int.negSucc 1309973333767, Int.ofNat 638883328184,
    Int.ofNat 47461431860, Int.negSucc 442758287353, Int.ofNat 464088781210, Int.negSucc 225423222222, Int.negSucc 77839113834, Int.ofNat 288540654423, Int.negSucc 348636330540, Int.ofNat 289387255068,
    Int.negSucc 181144909633, Int.ofNat 84098602210, Int.negSucc 25145728391, Int.ofNat 1687158417, Int.ofNat 1874497699, Int.ofNat 323652923, Int.negSucc 1444990134, Int.ofNat 678868575,
    Int.ofNat 472202310, Int.negSucc 866775985, Int.ofNat 461965635, Int.ofNat 156859870, Int.negSucc 460925061, Int.ofNat 329729041, Int.ofNat 3206444, Int.negSucc 228019888,
    Int.ofNat 207168994, Int.negSucc 31690126, Int.negSucc 111618633, Int.ofNat 116685893, Int.negSucc 22974606, Int.negSucc 58430822, Int.ofNat 61005952, Int.negSucc 8651837,
    Int.negSucc 33270541, Int.ofNat 29918029, Int.ofNat 466554, Int.negSucc 19774275, Int.ofNat 13136430, Int.ofNat 4094863, Int.negSucc 11431648, Int.ofNat 4705995,
    Int.ofNat 4671093, Int.negSucc 6031380, Int.ofNat 650927, Int.ofNat 3588538, Int.negSucc 2718492, Int.negSucc 699085, Int.ofNat 2363898, Int.negSucc 1060907,
    Int.negSucc 1081510, Int.ofNat 1525194, Int.negSucc 36230, Int.negSucc 1180409, Int.ofNat 536672, Int.ofNat 558525, Int.negSucc 496987, Int.negSucc 24727,
    Int.ofNat 237333, Int.negSucc 213498, Int.negSucc 3759, Int.ofNat 159993, Int.negSucc 91696, Int.negSucc 3257, Int.ofNat 36764, Int.negSucc 42045,
    Int.ofNat 19245, Int.negSucc 752, Int.negSucc 4188, Int.ofNat 5682, Int.negSucc 3263, Int.ofNat 1770, Int.negSucc 708, Int.ofNat 262
],
  [
    Int.ofNat 1029218524623, Int.negSucc 1904701257780, Int.ofNat 1493750996749, Int.negSucc 954917809772, Int.ofNat 442950399616, Int.negSucc 78229493480, Int.negSucc 91797179096, Int.ofNat 95415078935,
    Int.negSucc 8001622093, Int.negSucc 89499800724, Int.ofNat 143751785640, Int.negSucc 141071447094, Int.ofNat 98697390391, Int.negSucc 45488637487, Int.ofNat 4413796870, Int.ofNat 15570280492,
    Int.negSucc 17854890549, Int.ofNat 11367246324, Int.negSucc 4072874499, Int.negSucc 117835381, Int.ofNat 1029273916, Int.negSucc 260974515, Int.negSucc 612702535, Int.ofNat 856605834,
    Int.negSucc 517525135, Int.negSucc 3843998, Int.ofNat 343797285, Int.negSucc 366460030, Int.ofNat 162098605, Int.ofNat 72974401, Int.negSucc 181728144, Int.ofNat 133665417,
    Int.negSucc 11233463, Int.negSucc 76421915, Int.ofNat 77911536, Int.negSucc 21179214, Int.negSucc 31072381, Int.ofNat 39930218, Int.negSucc 13710489, Int.negSucc 13753291,
    Int.ofNat 19468964, Int.negSucc 6538210, Int.negSucc 7080336, Int.ofNat 9260644, Int.negSucc 2373243, Int.negSucc 4062472, Int.ofNat 4313491, Int.negSucc 421998,
    Int.negSucc 2472378, Int.ofNat 1926327, Int.ofNat 412475, Int.negSucc 1534874, Int.ofNat 670269, Int.ofNat 694825, Int.negSucc 920828, Int.negSucc 136355,
    Int.ofNat 753619, Int.negSucc 28631, Int.negSucc 447873, Int.negSucc 51911, Int.ofNat 109488, Int.ofNat 135236, Int.ofNat 146473, Int.negSucc 90019,
    Int.negSucc 187903, Int.ofNat 13242, Int.ofNat 80251, Int.ofNat 8108, Int.ofNat 11513, Int.negSucc 6044, Int.negSucc 22545, Int.ofNat 2230,
    Int.negSucc 298, Int.ofNat 1158, Int.ofNat 2925, Int.negSucc 74, Int.ofNat 745, Int.negSucc 70, Int.ofNat 78, Int.negSucc 9
],
  [
    Int.negSucc 2878694783354, Int.ofNat 4872184477785, Int.negSucc 2603844020333, Int.negSucc 87514314340, Int.ofNat 2155949343352, Int.negSucc 2963355296219, Int.ofNat 2515320744928, Int.negSucc 1344825097705,
    Int.ofNat 157164869390, Int.ofNat 536155181630, Int.negSucc 602181806355, Int.ofNat 236751299254, Int.ofNat 232813513014, Int.negSucc 548070678616, Int.ofNat 618032896025, Int.negSucc 498889446343,
    Int.ofNat 308157741091, Int.negSucc 143173620279, Int.ofNat 44773813761, Int.negSucc 5696015428, Int.negSucc 1133158109, Int.negSucc 1052551030, Int.ofNat 1654859963, Int.ofNat 139239750,
    Int.negSucc 1796549635, Int.ofNat 1772414800, Int.negSucc 463104897, Int.negSucc 835288121, Int.ofNat 1200697208, Int.negSucc 633185428, Int.negSucc 204589770, Int.ofNat 637486687,
    Int.negSucc 469485834, Int.ofNat 6696122, Int.ofNat 305776456, Int.negSucc 271236375, Int.ofNat 30009717, Int.ofNat 150606829, Int.negSucc 138315221, Int.ofNat 10102818,
    Int.ofNat 80846707, Int.negSucc 65171208, Int.negSucc 6019707, Int.ofNat 46194369, Int.negSucc 27400406, Int.negSucc 11955380, Int.ofNat 26229108, Int.negSucc 9156635,
    Int.negSucc 12015227, Int.ofNat 13896400, Int.negSucc 517378, Int.negSucc 9137469, Int.ofNat 6200386, Int.ofNat 2454574, Int.negSucc 6077063, Int.ofNat 1862178,
    Int.ofNat 3335779, Int.negSucc 3004348, Int.negSucc 608792, Int.ofNat 2091067, Int.negSucc 946198, Int.negSucc 671099, Int.ofNat 1261424, Int.negSucc 244671,
    Int.negSucc 764744, Int.ofNat 474147, Int.ofNat 98953, Int.negSucc 262348, Int.ofNat 213524, Int.negSucc 37109, Int.negSucc 92560, Int.ofNat 78915,
    Int.negSucc 41385, Int.ofNat 10396, Int.ofNat 8384, Int.negSucc 7876, Int.ofNat 6187, Int.negSucc 2912, Int.ofNat 1291, Int.negSucc 453
],
  [
    Int.negSucc 2887741084254, Int.ofNat 5282339237571, Int.negSucc 3972988584029, Int.ofNat 2280533544207, Int.negSucc 710939056612, Int.negSucc 361230789918, Int.ofNat 812543874338, Int.negSucc 761564581191,
    Int.ofNat 458252515897, Int.negSucc 145325496407, Int.negSucc 36652345055, Int.ofNat 68210934289, Int.negSucc 8755303694, Int.negSucc 65588426450, Int.ofNat 106347220015, Int.negSucc 104239795588,
    Int.ofNat 75741789088, Int.negSucc 42594668466, Int.ofNat 18324044815, Int.negSucc 5695307032, Int.ofNat 1117680099, Int.negSucc 25310305, Int.negSucc 279638068, Int.ofNat 520394814,
    Int.negSucc 552137793, Int.ofNat 276790605, Int.ofNat 114859880, Int.negSucc 345586368, Int.ofNat 296674119, Int.negSucc 68046080, Int.negSucc 139215515, Int.ofNat 188595233,
    Int.negSucc 90124567, Int.negSucc 42103176, Int.ofNat 100006257, Int.negSucc 62689270, Int.negSucc 10890329, Int.ofNat 50420694, Int.negSucc 34816465, Int.negSucc 4308316,
    Int.ofNat 25758439, Int.negSucc 16954334, Int.negSucc 3812039, Int.ofNat 13516367, Int.negSucc 7146017, Int.negSucc 3681368, Int.ofNat 7092056, Int.negSucc 2328862,
    Int.negSucc 3177783, Int.ofNat 3566541, Int.negSucc 32168, Int.negSucc 2377955, Int.ofNat 1465781, Int.ofNat 818562, Int.negSucc 1596469, Int.ofNat 173221,
    Int.ofNat 1116595, Int.negSucc 465499, Int.negSucc 508289, Int.ofNat 289535, Int.negSucc 10435, Int.negSucc 19112, Int.ofNat 307095, Int.negSucc 94230,
    Int.negSucc 293962, Int.ofNat 85640, Int.ofNat 103305, Int.negSucc 48209, Int.ofNat 39022, Int.ofNat 429, Int.negSucc 43763, Int.ofNat 18791,
    Int.negSucc 5285, Int.negSucc 1021, Int.ofNat 7248, Int.negSucc 3714, Int.ofNat 2887, Int.negSucc 1127, Int.ofNat 509, Int.negSucc 165
],
  [
    Int.ofNat 375156812920, Int.negSucc 211160262784, Int.negSucc 1124706240785, Int.ofNat 2569302875173, Int.negSucc 3403838131241, Int.ofNat 3250412102098, Int.negSucc 2231692838476, Int.ofNat 850649193521,
    Int.ofNat 309493580835, Int.negSucc 876317584220, Int.ofNat 816863099528, Int.negSucc 369369905616, Int.negSucc 140538788745, Int.ofNat 474097790929, Int.negSucc 557283569006, Int.ofNat 452875756567,
    Int.negSucc 277213864440, Int.ofNat 124502668661, Int.negSucc 34214981573, Int.negSucc 123547412, Int.ofNat 4047792139, Int.ofNat 230016551, Int.negSucc 2318653488, Int.ofNat 1219296209,
    Int.ofNat 590697298, Int.negSucc 1275667384, Int.ofNat 726070907, Int.ofNat 187162304, Int.negSucc 659578247, Int.ofNat 489878558, Int.negSucc 9142950, Int.negSucc 325819736,
    Int.ofNat 303748141, Int.negSucc 50655403, Int.negSucc 160538003, Int.ofNat 170852214, Int.negSucc 34994126, Int.negSucc 84621332, Int.ofNat 89259447, Int.negSucc 12997930,
    Int.negSucc 48399523, Int.ofNat 43595674, Int.ofNat 763321, Int.negSucc 28803953, Int.ofNat 18918334, Int.ofNat 6176289, Int.negSucc 16602124, Int.ofNat 6568623,
    Int.ofNat 6994465, Int.negSucc 8642081, Int.ofNat 691203, Int.ofNat 5278712, Int.negSucc 3796949, Int.negSucc 1156581, Int.ofNat 3395398, Int.negSucc 1452145,
    Int.negSucc 1573746, Int.ofNat 2234384, Int.negSucc 71602, Int.negSucc 1824422, Int.ofNat 817500, Int.ofNat 942850, Int.negSucc 744969, Int.negSucc 112961,
    Int.ofNat 349775, Int.negSucc 302230, Int.negSucc 5447, Int.ofNat 252847, Int.negSucc 136464, Int.negSucc 15462, Int.ofNat 56940, Int.negSucc 64283,
    Int.ofNat 28530, Int.ofNat 720, Int.negSucc 6911, Int.ofNat 9186, Int.negSucc 5089, Int.ofNat 2755, Int.negSucc 1090, Int.ofNat 401
],
  [
    Int.ofNat 3255469782889, Int.negSucc 5697342652481, Int.ofNat 3581482883346, Int.negSucc 979687472977, Int.negSucc 1187633680599, Int.ofNat 2301914974444, Int.negSucc 2264819596397, Int.ofNat 1443275077678,
    Int.negSucc 410743044689, Int.negSucc 350124506628, Int.ofNat 629367153539, Int.negSucc 495377841406, Int.ofNat 169648961174, Int.ofNat 128587087889, Int.negSucc 281298666485, Int.ofNat 284798932239,
    Int.negSucc 202670426779, Int.ofNat 106166386934, Int.negSucc 37605158722, Int.ofNat 5218658741, Int.ofNat 2655021111, Int.negSucc 953393501, Int.negSucc 1187376630, Int.ofNat 1262598617,
    Int.negSucc 230681451, Int.negSucc 541863210, Int.ofNat 576356731, Int.negSucc 166230846, Int.negSucc 205207519, Int.ofNat 281601663, Int.negSucc 116589774, Int.negSucc 79435485,
    Int.ofNat 144361391, Int.negSucc 70729605, Int.negSucc 35498614, Int.ofNat 75053438, Int.negSucc 36373733, Int.negSucc 20647269, Int.ofNat 38885779, Int.negSucc 15001206,
    Int.negSucc 14392073, Int.ofNat 19645912, Int.negSucc 3784574, Int.negSucc 10303614, Int.ofNat 9059306, Int.ofNat 1007398, Int.negSucc 6752882, Int.ofNat 3513893,
    Int.ofNat 2483236, Int.negSucc 3851595, Int.ofNat 685847, Int.ofNat 2153532, Int.negSucc 1843811, Int.negSucc 247766, Int.ofNat 1446100, Int.negSucc 928241,
    Int.negSucc 449020, Int.ofNat 1241648, Int.negSucc 359279, Int.negSucc 1005198, Int.ofNat 607282, Int.ofNat 538959, Int.negSucc 401649, Int.negSucc 71978,
    Int.ofNat 112261, Int.negSucc 172017, Int.ofNat 52371, Int.ofNat 139215, Int.negSucc 81686, Int.negSucc 4705, Int.ofNat 20053, Int.negSucc 35222,
    Int.ofNat 17798, Int.negSucc 72, Int.negSucc 2412, Int.ofNat 5175, Int.negSucc 2751, Int.ofNat 1637, Int.negSucc 652, Int.ofNat 250
],
  [
    Int.ofNat 2373834002072, Int.negSucc 4833597418631, Int.ofNat 4956576804295, Int.negSucc 4808019922115, Int.ofNat 4127715558178, Int.negSucc 2902129136690, Int.ofNat 1407994175216, Int.negSucc 76621058829,
    Int.negSucc 729458939217, Int.ofNat 888398713004, Int.negSucc 546236206122, Int.ofNat 4378017319, Int.ofNat 447477657971, Int.negSucc 653310655225, Int.ofNat 615556626503, Int.negSucc 437403747301,
    Int.ofNat 237960342648, Int.negSucc 92619826787, Int.ofNat 19112415560, Int.ofNat 2581482091, Int.negSucc 1624865099, Int.negSucc 2161253002, Int.ofNat 2125824352, Int.ofNat 325122308,
    Int.negSucc 2116449208, Int.ofNat 1931563923, Int.negSucc 456037138, Int.negSucc 903942183, Int.ofNat 1251460709, Int.negSucc 645958372, Int.negSucc 213561488, Int.ofNat 647446200,
    Int.negSucc 472316633, Int.ofNat 5903767, Int.ofNat 305049839, Int.negSucc 268852694, Int.ofNat 29290505, Int.ofNat 148277043, Int.negSucc 135373357, Int.ofNat 9598852,
    Int.ofNat 78798738, Int.negSucc 63130216, Int.negSucc 5994122, Int.ofNat 44651592, Int.negSucc 26351906, Int.negSucc 11553604, Int.ofNat 25200417, Int.negSucc 8788621,
    Int.negSucc 11471139, Int.ofNat 13315293, Int.negSucc 585351, Int.negSucc 8692403, Int.ofNat 5995687, Int.ofNat 2250180, Int.negSucc 5827736, Int.ofNat 1875148,
    Int.ofNat 3196445, Int.negSucc 2928712, Int.negSucc 625086, Int.ofNat 2006616, Int.negSucc 824397, Int.negSucc 611207, Int.ofNat 1130622, Int.negSucc 268673,
    Int.negSucc 693224, Int.ofNat 464383, Int.ofNat 90140, Int.negSucc 242336, Int.ofNat 194365, Int.negSucc 42505, Int.negSucc 80157, Int.ofNat 72124,
    Int.negSucc 38276, Int.ofNat 11666, Int.ofNat 5856, Int.negSucc 6038, Int.ofNat 4922, Int.negSucc 2346, Int.ofNat 1034, Int.negSucc 363
],
  [
    Int.negSucc 1400095224706, Int.ofNat 2018742522644, Int.negSucc 38849098668, Int.negSucc 2238242454824, Int.ofNat 3838422644813, Int.negSucc 4184963451884, Int.ofNat 3322219735325, Int.negSucc 1801255318206,
    Int.ofNat 334485485843, Int.ofNat 562372418648, Int.negSucc 754049056500, Int.ofNat 440367139964, Int.ofNat 37156849686, Int.negSucc 397043585771, Int.ofNat 523094957608, Int.negSucc 452034820514,
    Int.ofNat 292225905213, Int.negSucc 141511254355, Int.ofNat 46583407955, Int.negSucc 6583073365, Int.negSucc 1478544828, Int.negSucc 514015293, Int.ofNat 1638769862, Int.negSucc 349720006,
    Int.negSucc 1230207195, Int.ofNat 1513762159, Int.negSucc 604890975, Int.negSucc 476781396, Int.ofNat 901811559, Int.negSucc 563768349, Int.negSucc 68343240, Int.ofNat 450300913,
    Int.negSucc 376342743, Int.ofNat 41270577, Int.ofNat 214506483, Int.negSucc 213415466, Int.ofNat 38456470, Int.ofNat 108356030, Int.negSucc 111215720, Int.ofNat 16037253,
    Int.ofNat 59946016, Int.negSucc 54656242, Int.ofNat 439358, Int.ofNat 35054716, Int.negSucc 24491648, Int.negSucc 6163402, Int.ofNat 20269919, Int.negSucc 9310875,
    Int.negSucc 7555827, Int.ofNat 11029657, Int.negSucc 1795134, Int.negSucc 6264431, Int.ofNat 5153791, Int.ofNat 1119947, Int.negSucc 4449059, Int.ofNat 1758731,
    Int.ofNat 2314937, Int.negSucc 2296059, Int.negSucc 448134, Int.ofNat 1476033, Int.negSucc 588138, Int.negSucc 402345, Int.ofNat 847297, Int.negSucc 235365,
    Int.negSucc 559942, Int.ofNat 361702, Int.ofNat 106119, Int.negSucc 197741, Int.ofNat 140597, Int.negSucc 16791, Int.negSucc 81264, Int.ofNat 62733,
    Int.negSucc 26540, Int.ofNat 2873, Int.ofNat 11203, Int.negSucc 8986, Int.ofNat 6278, Int.negSucc 2949, Int.ofNat 1262, Int.negSucc 445
]
]

private def st_LHB_bxc3_p1 : List (List Int) := [
  [
    Int.negSucc 3310248104929, Int.ofNat 6264095546636, Int.negSucc 5257587463489, Int.ofNat 3782335943447, Int.negSucc 2112655770243, Int.ofNat 562140109242, Int.ofNat 594513721678, Int.negSucc 1200185628354,
    Int.ofNat 1259387307003, Int.negSucc 923294797459, Int.ofNat 420122316286, Int.ofNat 36159661456, Int.negSucc 316091706971, Int.ofNat 396202639985, Int.negSucc 332397450428, Int.ofNat 209397360374,
    Int.negSucc 96046924916, Int.ofNat 24727461657, Int.ofNat 4755594956, Int.negSucc 8703168922, Int.ofNat 3871627831, Int.ofNat 203428329, Int.negSucc 1192696153, Int.ofNat 421450366,
    Int.ofNat 384686021, Int.negSucc 504192740, Int.ofNat 131720831, Int.ofNat 244816623, Int.negSucc 325482753, Int.ofNat 134836967, Int.ofNat 106399458, Int.negSucc 200594925,
    Int.ofNat 114372684, Int.ofNat 35851312, Int.negSucc 112565269, Int.ofNat 74538961, Int.ofNat 13140659, Int.negSucc 61420182, Int.ofNat 40842073, Int.ofNat 8740666,
    Int.negSucc 33776777, Int.ofNat 19483096, Int.ofNat 8156131, Int.negSucc 18590817, Int.ofNat 7538543, Int.ofNat 7050239, Int.negSucc 9798067, Int.ofNat 1735983,
    Int.ofNat 5459025, Int.negSucc 4505698, Int.negSucc 771485, Int.ofNat 3384261, Int.negSucc 1615271, Int.negSucc 1207537, Int.ofNat 1795565, Int.negSucc 400847,
    Int.negSucc 903319, Int.ofNat 1058712, Int.negSucc 44339, Int.negSucc 1039068, Int.ofNat 497039, Int.ofNat 675571, Int.negSucc 435099, Int.negSucc 205924,
    Int.ofNat 187245, Int.negSucc 109311, Int.ofNat 1654, Int.ofNat 144120, Int.negSucc 72530, Int.negSucc 22946, Int.ofNat 28263, Int.negSucc 31586,
    Int.ofNat 14733, Int.ofNat 1679, Int.negSucc 2549, Int.ofNat 4194, Int.negSucc 2035, Int.ofNat 1114, Int.negSucc 415, Int.ofNat 148
],
  [
    Int.negSucc 1538166337980, Int.ofNat 3529864925114, Int.negSucc 4599263365838, Int.ofNat 5581873451440, Int.negSucc 5770932078185, Int.ofNat 4852229502952, Int.negSucc 3060971738169, Int.ofNat 1028037234686,
    Int.ofNat 567045892329, Int.negSucc 1321914211566, Int.ofNat 1244623250971, Int.negSucc 659871881508, Int.negSucc 14450833207, Int.ofNat 474547363781, Int.negSucc 621757716517, Int.ofNat 527555162676,
    Int.negSucc 332548703774, Int.ofNat 154005216583, Int.negSucc 44526060293, Int.ofNat 617959063, Int.ofNat 6004565832, Int.negSucc 1403038188, Int.negSucc 1548942563, Int.ofNat 1003951539,
    Int.ofNat 542818941, Int.negSucc 1092162783, Int.ofNat 491336856, Int.ofNat 369596997, Int.negSucc 712025781, Int.ofNat 416711692, Int.ofNat 111036708, Int.negSucc 404524649,
    Int.ofNat 303785074, Int.ofNat 1605938, Int.negSucc 210869818, Int.ofNat 183951107, Int.negSucc 14508089, Int.negSucc 110824564, Int.ofNat 98313319, Int.negSucc 3734803,
    Int.negSucc 61538666, Int.ofNat 47786396, Int.ofNat 6164784, Int.negSucc 35551154, Int.ofNat 20192196, Int.ofNat 9809496, Int.negSucc 20064382, Int.ofNat 6490798,
    Int.ofNat 9524843, Int.negSucc 10299397, Int.negSucc 5834, Int.ofNat 6879834, Int.negSucc 4357629, Int.negSucc 1915451, Int.ofNat 4241444, Int.negSucc 1427601,
    Int.negSucc 2066633, Int.ofNat 2495730, Int.negSucc 67631, Int.negSucc 2038938, Int.ofNat 1107447, Int.ofNat 1022860, Int.negSucc 1043625, Int.negSucc 100463,
    Int.ofNat 489037, Int.negSucc 348384, Int.ofNat 1769, Int.ofNat 278769, Int.negSucc 183506, Int.negSucc 5347, Int.ofNat 66982, Int.negSucc 72584,
    Int.ofNat 36797, Int.negSucc 2286, Int.negSucc 6886, Int.ofNat 9394, Int.negSucc 5673, Int.ofNat 2988, Int.negSucc 1229, Int.ofNat 447
],
  [
    Int.ofNat 1674802262326, Int.negSucc 2797705772339, Int.ofNat 1340942599941, Int.ofNat 507394677275, Int.negSucc 2130754650774, Int.ofNat 3050074348747, Int.negSucc 3087594247571, Int.ofNat 2390577075238,
    Int.negSucc 1322008210465, Int.ofNat 284775779996, Int.ofNat 434207784017, Int.negSucc 737855094709, Int.ofNat 698343533762, Int.negSucc 475359402238, Int.ofNat 225669424427, Int.negSucc 45650601756,
    Int.negSucc 39642178825, Int.ofNat 53451975388, Int.negSucc 34223573140, Int.ofNat 11698020099, Int.ofNat 1086558807, Int.negSucc 3955672776, Int.ofNat 1905409991, Int.ofNat 585494376,
    Int.negSucc 1564961052, Int.ofNat 1117815819, Int.negSucc 146579907, Int.negSucc 545261904, Int.ofNat 640240831, Int.negSucc 290658148, Int.negSucc 126331307, Int.ofNat 309082246,
    Int.negSucc 208820846, Int.negSucc 6796642, Int.ofNat 137525383, Int.negSucc 112907843, Int.ofNat 7785742, Int.ofNat 63160993, Int.negSucc 53173442, Int.ofNat 1048026,
    Int.ofNat 31793383, Int.negSucc 22883089, Int.negSucc 4189308, Int.ofNat 17121240, Int.negSucc 8630899, Int.negSucc 5454730, Int.ofNat 9278884, Int.negSucc 2378646,
    Int.negSucc 4771611, Int.ofNat 4761003, Int.ofNat 209561, Int.negSucc 3459626, Int.ofNat 2171623, Int.ofNat 1050598, Int.negSucc 2405930, Int.ofNat 671657,
    Int.ofNat 1551320, Int.negSucc 1179930, Int.negSucc 598929, Int.ofNat 793445, Int.negSucc 32530, Int.negSucc 163885, Int.ofNat 307089, Int.negSucc 189754,
    Int.negSucc 263111, Int.ofNat 206582, Int.ofNat 62365, Int.negSucc 76709, Int.ofNat 59220, Int.negSucc 33380, Int.negSucc 23039, Int.ofNat 22290,
    Int.negSucc 12615, Int.ofNat 8878, Int.negSucc 1060, Int.ofNat 775, Int.ofNat 212, Int.negSucc 51, Int.ofNat 41, Int.negSucc 8
],
  [
    Int.ofNat 2747837561311, Int.negSucc 5579942957859, Int.ofNat 5658662207532, Int.negSucc 5338339743748, Int.ofNat 4303224791485, Int.negSucc 2576455763869, Int.ofNat 568222421643, Int.ofNat 1119631648715,
    Int.negSucc 2003848562496, Int.ofNat 1952168803246, Int.negSucc 1210494357864, Int.ofNat 234884135813, Int.ofNat 549777244358, Int.negSucc 923086462976, Int.ofNat 901031313463, Int.negSucc 648460239632,
    Int.ofNat 352461869802, Int.negSucc 133014269519, Int.ofNat 21400863998, Int.ofNat 10400262186, Int.negSucc 6391131857, Int.negSucc 2321404291, Int.ofNat 4447164234, Int.negSucc 1504868434,
    Int.negSucc 1697456585, Int.ofNat 2513750987, Int.negSucc 1239961299, Int.negSucc 464405277, Int.ofNat 1264843314, Int.negSucc 909940703, Int.ofNat 28645452, Int.ofNat 576708680,
    Int.negSucc 548414804, Int.ofNat 110586510, Int.ofNat 263359680, Int.negSucc 295609752, Int.ofNat 72357047, Int.ofNat 133569236, Int.negSucc 150603871, Int.ofNat 28377852,
    Int.ofNat 76148549, Int.negSucc 73583284, Int.ofNat 2655342, Int.ofNat 45880096, Int.negSucc 33086486, Int.negSucc 7666983, Int.ofNat 27056522, Int.negSucc 12741437,
    Int.negSucc 9915360, Int.ofNat 14874090, Int.negSucc 2724711, Int.negSucc 8245803, Int.ofNat 7126010, Int.ofNat 1138808, Int.negSucc 5919541, Int.ofNat 2780411,
    Int.ofNat 2865229, Int.negSucc 3437667, Int.negSucc 370491, Int.ofNat 2230473, Int.negSucc 852259, Int.negSucc 662072, Int.ofNat 1043485, Int.negSucc 309713,
    Int.negSucc 634468, Int.ofNat 520016, Int.ofNat 89352, Int.negSucc 276878, Int.ofNat 185067, Int.negSucc 29958, Int.negSucc 90488, Int.ofNat 83020,
    Int.negSucc 36887, Int.ofNat 6395, Int.ofNat 10830, Int.negSucc 10254, Int.ofNat 7015, Int.negSucc 3441, Int.ofNat 1448, Int.negSucc 517
],
  [
    Int.ofNat 783285879134, Int.negSucc 2054980136225, Int.ofNat 3248118995563, Int.negSucc 4478652087788, Int.ofNat 5043428232554, Int.negSucc 4566490512675, Int.ofNat 3167246849878, Int.negSucc 1360314534285,
    Int.negSucc 229827523155, Int.ofNat 1165287652574, Int.negSucc 1348918716786, Int.ofNat 986432753972, Int.negSucc 418473751492, Int.negSucc 61821669091, Int.ofNat 312905500102, Int.negSucc 344882323559,
    Int.ofNat 251398016711, Int.negSucc 131751643612, Int.ofNat 44878273473, Int.negSucc 3787788204, Int.negSucc 5548467102, Int.ofNat 2314271165, Int.ofNat 1370685753, Int.negSucc 1971451671,
    Int.ofNat 674249199, Int.ofNat 575878916, Int.negSucc 897404288, Int.ofNat 480280374, Int.ofNat 84752845, Int.negSucc 363478298, Int.ofNat 281456193, Int.negSucc 32702658,
    Int.negSucc 143299781, Int.ofNat 142746701, Int.negSucc 30650238, Int.negSucc 63236914, Int.ofNat 68534126, Int.negSucc 13021637, Int.negSucc 32745886, Int.ofNat 31781068,
    Int.negSucc 2038637, Int.negSucc 18527707, Int.ofNat 13784091, Int.ofNat 2525368, Int.negSucc 10378735, Int.ofNat 5084932, Int.ofNat 3438867, Int.negSucc 5487850,
    Int.ofNat 1123033, Int.ofNat 3012064, Int.negSucc 2518801, Int.negSucc 561296, Int.ofNat 2078347, Int.negSucc 862476, Int.negSucc 1132849, Int.ofNat 1279830,
    Int.ofNat 378745, Int.negSucc 1034101, Int.negSucc 10106, Int.ofNat 468961, Int.negSucc 108807, Int.ofNat 63402, Int.ofNat 153539, Int.negSucc 279207,
    Int.negSucc 120957, Int.ofNat 207742, Int.ofNat 18120, Int.negSucc 59074, Int.ofNat 45783, Int.negSucc 28840, Int.negSucc 24352, Int.ofNat 25840,
    Int.negSucc 10509, Int.ofNat 3406, Int.ofNat 4623, Int.negSucc 4000, Int.ofNat 3037, Int.negSucc 1541, Int.ofNat 684, Int.negSucc 256
],
  [
    Int.negSucc 1656085401426, Int.ofNat 3048719465303, Int.negSucc 2294837958868, Int.ofNat 1170350056897, Int.ofNat 109077283542, Int.negSucc 1255353241794, Int.ofNat 1985927585045, Int.negSucc 2130522214646,
    Int.ofNat 1708014498293, Int.negSucc 922676853597, Int.ofNat 74820846259, Int.ofNat 567457922021, Int.negSucc 867531482410, Int.ofNat 844588355593, Int.negSucc 624250056058, Int.ofNat 355746713667,
    Int.negSucc 144382728478, Int.ofNat 26965423860, Int.ofNat 12885747010, Int.negSucc 12225714220, Int.ofNat 2060146289, Int.ofNat 3099691399, Int.negSucc 2126815097, Int.negSucc 781708263,
    Int.ofNat 2216960359, Int.negSucc 1527613245, Int.negSucc 74605287, Int.ofNat 1161573330, Int.negSucc 1134794809, Int.ofNat 341338190, Int.ofNat 445116346, Int.negSucc 673567366,
    Int.ofNat 343864003, Int.ofNat 133818691, Int.negSucc 352456254, Int.ofNat 223443387, Int.ofNat 39953253, Int.negSucc 179276050, Int.ofNat 119235456, Int.ofNat 21631025,
    Int.negSucc 93267656, Int.ofNat 55719486, Int.ofNat 19584924, Int.negSucc 49668930, Int.ofNat 21770929, Int.ofNat 17288516, Int.negSucc 25958940, Int.ofNat 5694707,
    Int.ofNat 13719634, Int.negSucc 12384947, Int.negSucc 1414127, Int.ofNat 9054539, Int.negSucc 4738988, Int.negSucc 3196338, Int.ofNat 5230421, Int.negSucc 955859,
    Int.negSucc 2928577, Int.ofNat 2440420, Int.ofNat 374516, Int.negSucc 2103009, Int.ofNat 1075166, Int.ofNat 1098955, Int.negSucc 1220981, Int.negSucc 161979,
    Int.ofNat 654240, Int.negSucc 327240, Int.negSucc 58223, Int.ofNat 290444, Int.negSucc 195543, Int.negSucc 11880, Int.ofNat 79628, Int.negSucc 72506,
    Int.ofNat 37067, Int.negSucc 2802, Int.negSucc 6554, Int.ofNat 8095, Int.negSucc 4924, Int.ofNat 2444, Int.negSucc 982, Int.ofNat 340
],
  [
    Int.negSucc 2044860289112, Int.ofNat 4407686378697, Int.negSucc 5095795582322, Int.ofNat 5527628716696, Int.negSucc 5117903172102, Int.ofNat 3697426232819, Int.negSucc 1629653418698, Int.negSucc 388673894559,
    Int.ofNat 1702063016156, Int.negSucc 2013542193996, Int.ofNat 1474492980274, Int.negSucc 533768359242, Int.negSucc 328181014107, Int.ofNat 815992379521, Int.negSucc 888138805597, Int.ofNat 685266846716,
    Int.negSucc 398902043262, Int.ofNat 167023603798, Int.negSucc 38272457393, Int.negSucc 5770056138, Int.ofNat 7239642816, Int.ofNat 497794547, Int.negSucc 3326805708, Int.ofNat 1116478651,
    Int.ofNat 1744317215, Int.negSucc 2452118685, Int.ofNat 1119211082, Int.ofNat 629550376, Int.negSucc 1418074660, Int.ofNat 983419122, Int.negSucc 1019012, Int.negSucc 664747566,
    Int.ofNat 628933578, Int.negSucc 137998343, Int.negSucc 288253683, Int.ofNat 338625609, Int.negSucc 98662825, Int.negSucc 135348892, Int.ofNat 168208298, Int.negSucc 42727459,
    Int.negSucc 74141854, Int.ofNat 80037675, Int.negSucc 8737765, Int.negSucc 44898475, Int.ofNat 35394914, Int.ofNat 5712154, Int.negSucc 26986530, Int.ofNat 13529434,
    Int.ofNat 9691310, Int.negSucc 15028103, Int.ofNat 2694391, Int.ofNat 8345684, Int.negSucc 7007959, Int.negSucc 1336762, Int.ofNat 5654913, Int.negSucc 2485913,
    Int.negSucc 2319514, Int.ofNat 3102333, Int.negSucc 441165, Int.negSucc 2045914, Int.ofNat 1632425, Int.ofNat 746665, Int.negSucc 1423349, Int.ofNat 135623,
    Int.ofNat 618808, Int.negSucc 440996, Int.ofNat 36247, Int.ofNat 274371, Int.negSucc 236264, Int.ofNat 21725, Int.ofNat 75154, Int.negSucc 80729,
    Int.ofNat 45854, Int.negSucc 6529, Int.negSucc 7167, Int.ofNat 9880, Int.negSucc 6538, Int.ofNat 3390, Int.negSucc 1434, Int.ofNat 520
],
  [
    Int.ofNat 102640350632, Int.ofNat 55840697537, Int.negSucc 751477102660, Int.ofNat 1645000843483, Int.negSucc 2425201576062, Int.ofNat 2810098879062, Int.negSucc 2647332013032, Int.ofNat 1971137892450,
    Int.negSucc 987501949002, Int.negSucc 10213552386, Int.ofNat 757966972419, Int.negSucc 1115628930461, Int.ofNat 1097866823910, Int.negSucc 835289977946, Int.ofNat 495758473544, Int.negSucc 210590411789,
    Int.ofNat 38310949668, Int.ofNat 28585790795, Int.negSucc 31530013281, Int.ofNat 12907578110, Int.ofNat 1972877055, Int.negSucc 6198659720, Int.ofNat 3397678581, Int.ofNat 670636316,
    Int.negSucc 2627351915, Int.ofNat 2088845399, Int.negSucc 368629689, Int.negSucc 1023550527, Int.ofNat 1308303524, Int.negSucc 645919935, Int.negSucc 235162882, Int.ofNat 666092421,
    Int.negSucc 482379131, Int.ofNat 12746873, Int.ofNat 297945956, Int.negSucc 265449279, Int.ofNat 35305244, Int.ofNat 134832156, Int.negSucc 124923237, Int.ofNat 10908200,
    Int.ofNat 67833087, Int.negSucc 53178503, Int.negSucc 6555106, Int.ofNat 37278021, Int.negSucc 19512980, Int.negSucc 11888640, Int.ofNat 20595138, Int.negSucc 4883109,
    Int.negSucc 11120994, Int.ofNat 10396727, Int.ofNat 1025358, Int.negSucc 7850121, Int.ofNat 4528219, Int.ofNat 2487986, Int.negSucc 5102369, Int.ofNat 1611181,
    Int.ofNat 3016120, Int.negSucc 3048992, Int.negSucc 746424, Int.ofNat 2398476, Int.negSucc 522629, Int.negSucc 961250, Int.ofNat 805615, Int.negSucc 126132,
    Int.negSucc 509514, Int.ofNat 454886, Int.ofNat 66073, Int.negSucc 253742, Int.ofNat 154271, Int.negSucc 38504, Int.negSucc 53530, Int.ofNat 63301,
    Int.negSucc 33402, Int.ofNat 13910, Int.negSucc 508, Int.negSucc 2047, Int.ofNat 1949, Int.negSucc 1035, Int.ofNat 436, Int.negSucc 152
]
]

private def st_LHB_bxc3_p2 : List (List Int) := [
  [
    Int.ofNat 1234938633203, Int.negSucc 2516210266311, Int.ofNat 2548436274488, Int.negSucc 2326542512158, Int.ofNat 1662601998699, Int.negSucc 583360440865, Int.negSucc 641140324919, Int.ofNat 1622903699118,
    Int.negSucc 2054788003526, Int.ofNat 1860434147284, Int.negSucc 1212502977978, Int.ofNat 423350202887, Int.ofNat 214754164933, Int.negSucc 547374079587, Int.ofNat 582866542343, Int.negSucc 435849265572,
    Int.ofNat 240989322639, Int.negSucc 89175911285, Int.ofNat 9201223070, Int.ofNat 14161106604, Int.negSucc 10318907551, Int.ofNat 1634767770, Int.ofNat 2726025231, Int.negSucc 2733539537,
    Int.ofNat 1185052437, Int.ofNat 7186094, Int.negSucc 436840794, Int.ofNat 415637282, Int.negSucc 265212686, Int.ofNat 119644995, Int.negSucc 4590169, Int.negSucc 74245092,
    Int.ofNat 108298745, Int.negSucc 93883463, Int.ofNat 40289500, Int.ofNat 25108740, Int.negSucc 65633551, Int.ofNat 58256670, Int.negSucc 13099339, Int.negSucc 31581506,
    Int.ofNat 42353459, Int.negSucc 18090807, Int.negSucc 13737175, Int.ofNat 25000145, Int.negSucc 12173549, Int.negSucc 6525297, Int.ofNat 13292460, Int.negSucc 6159489,
    Int.negSucc 3782578, Int.ofNat 6580799, Int.negSucc 2341562, Int.negSucc 2342062, Int.ofNat 3023703, Int.negSucc 687651, Int.negSucc 1544921, Int.ofNat 1568856,
    Int.ofNat 329343, Int.negSucc 1358556, Int.ofNat 80364, Int.ofNat 854883, Int.negSucc 73857, Int.negSucc 336916, Int.ofNat 82099, Int.negSucc 19383,
    Int.negSucc 134016, Int.ofNat 149012, Int.ofNat 93576, Int.negSucc 125435, Int.ofNat 12987, Int.ofNat 35508, Int.negSucc 57410, Int.ofNat 35486,
    Int.negSucc 22, Int.negSucc 12536, Int.ofNat 15948, Int.negSucc 11089, Int.ofNat 6253, Int.negSucc 2886, Int.ofNat 1147, Int.negSucc 398
],
  [
    Int.ofNat 1179759949727, Int.negSucc 2542469497868, Int.ofNat 2959471457294, Int.negSucc 3291932519019, Int.ofNat 3219073771787, Int.negSucc 2600770230459, Int.ofNat 1554833160055, Int.negSucc 392397618356,
    Int.negSucc 541189767080, Int.ofNat 1024976744291, Int.negSucc 1038474110743, Int.ofNat 730708988830, Int.negSucc 319016575242, Int.negSucc 16935261975, Int.ofNat 193858610046, Int.negSucc 222436476404,
    Int.ofNat 164926255013, Int.negSucc 87005946556, Int.ofNat 28731958166, Int.negSucc 307645333, Int.negSucc 6463487152, Int.ofNat 4084238498, Int.negSucc 923572223, Int.negSucc 303681452,
    Int.ofNat 191743071, Int.ofNat 60652282, Int.ofNat 37056642, Int.negSucc 295391148, Int.ofNat 385041200, Int.negSucc 212897915, Int.negSucc 63505104, Int.ofNat 233165050,
    Int.negSucc 209551777, Int.ofNat 62980327, Int.ofNat 72015079, Int.negSucc 110724483, Int.ofNat 62671527, Int.ofNat 6200636, Int.negSucc 40531368, Int.ofNat 32137395,
    Int.negSucc 6705869, Int.negSucc 9762536, Int.ofNat 10716499, Int.negSucc 4797002, Int.ofNat 300924, Int.ofNat 1318433, Int.negSucc 2008663, Int.ofNat 2493888,
    Int.negSucc 1521080, Int.negSucc 814071, Int.ofNat 2340090, Int.negSucc 1617714, Int.negSucc 398078, Int.ofNat 1591070, Int.negSucc 1215936, Int.negSucc 16597,
    Int.ofNat 1254052, Int.negSucc 1219804, Int.negSucc 478125, Int.ofNat 1315108, Int.negSucc 131609, Int.negSucc 620282, Int.ofNat 308487, Int.negSucc 59071,
    Int.negSucc 191717, Int.ofNat 274013, Int.negSucc 5721, Int.negSucc 134346, Int.ofNat 87426, Int.negSucc 40434, Int.negSucc 14812, Int.ofNat 34855,
    Int.negSucc 22216, Int.ofNat 12882, Int.negSucc 3517, Int.ofNat 317, Int.ofNat 618, Int.negSucc 513, Int.ofNat 272, Int.negSucc 114
],
  [
    Int.ofNat 60595240773, Int.negSucc 289943241525, Int.ofNat 751279051430, Int.negSucc 1374710154216, Int.ofNat 1964500801481, Int.negSucc 2308215095612, Int.ofNat 2249962663684, Int.negSucc 1759615174818,
    Int.ofNat 957953117632, Int.negSucc 74967751038, Int.negSucc 643811284992, Int.ofNat 1035979259126, Int.negSucc 1075615720432, Int.ofNat 858891377983, Int.negSucc 538761185599, Int.ofNat 250199383983,
    Int.negSucc 64152866398, Int.negSucc 15842077005, Int.ofNat 26456915695, Int.negSucc 10789851939, Int.negSucc 3164977392, Int.ofNat 6670969058, Int.negSucc 3100335813, Int.negSucc 1312092691,
    Int.ofNat 2983552086, Int.negSucc 1880463515, Int.negSucc 163390932, Int.ofNat 1421750873, Int.negSucc 1313333967, Int.ofNat 353590422, Int.ofNat 535794469, Int.negSucc 763228623,
    Int.ofNat 377440145, Int.ofNat 146027166, Int.negSucc 374495175, Int.ofNat 235364549, Int.ofNat 34740367, Int.negSucc 172315152, Int.ofNat 112430244, Int.ofNat 19963120,
    Int.negSucc 81718813, Int.ofNat 43457403, Int.ofNat 21899341, Int.negSucc 41027794, Int.ofNat 11268769, Int.ofNat 20419396, Int.negSucc 20696184, Int.negSucc 1408483,
    Int.ofNat 16112041, Int.negSucc 9386874, Int.negSucc 5696339, Int.ofNat 10607152, Int.negSucc 3061015, Int.negSucc 5820014, Int.ofNat 6329516, Int.ofNat 359239,
    Int.negSucc 4915316, Int.ofNat 2499115, Int.ofNat 1748183, Int.negSucc 2572994, Int.ofNat 704287, Int.ofNat 1336143, Int.negSucc 1463758, Int.negSucc 123392,
    Int.ofNat 950473, Int.negSucc 451839, Int.negSucc 142963, Int.ofNat 356585, Int.negSucc 248662, Int.ofNat 8765, Int.ofNat 101227, Int.negSucc 91255,
    Int.ofNat 50007, Int.negSucc 10747, Int.negSucc 4387, Int.ofNat 7101, Int.negSucc 4841, Int.ofNat 2438, Int.negSucc 1002, Int.ofNat 350
],
  [
    Int.negSucc 1343643015159, Int.ofNat 2952832469957, Int.negSucc 3488297609075, Int.ofNat 3690646107302, Int.negSucc 3034181663951, Int.ofNat 1447125658107, Int.ofNat 600721426843, Int.negSucc 2347384732024,
    Int.ofNat 3154996592856, Int.negSucc 2831597367136, Int.ofNat 1681148553707, Int.negSucc 289014488217, Int.negSucc 796745499078, Int.ofNat 1297800053978, Int.negSucc 1250116457882, Int.ofNat 887354076116,
    Int.negSucc 470125899593, Int.ofNat 164691672096, Int.negSucc 13538135846, Int.negSucc 24029091872, Int.ofNat 11534950103, Int.ofNat 5571036349, Int.negSucc 10428436049, Int.ofNat 5428211085,
    Int.ofNat 1351724349, Int.negSucc 4571614776, Int.ofNat 3579352142, Int.negSucc 634456985, Int.negSucc 1655091682, Int.ofNat 2026338606, Int.negSucc 890035812, Int.negSucc 460390792,
    Int.ofNat 993104017, Int.negSucc 596571512, Int.negSucc 107415919, Int.ofNat 463518158, Int.negSucc 311050703, Int.negSucc 41416642, Int.ofNat 223831100, Int.negSucc 141390655,
    Int.negSucc 35998102, Int.ofNat 113984143, Int.negSucc 56801832, Int.negSucc 33138535, Int.ofNat 58514472, Int.negSucc 18137795, Int.negSucc 25763184, Int.ofNat 28914876,
    Int.negSucc 1859285, Int.negSucc 17655558, Int.ofNat 12272771, Int.ofNat 3642000, Int.negSucc 10263573, Int.ofNat 3995071, Int.ofNat 4444504, Int.negSucc 5120566,
    Int.negSucc 91541, Int.ofNat 3078399, Int.negSucc 1672602, Int.negSucc 804433, Int.ofNat 1718722, Int.negSucc 396324, Int.negSucc 1037370, Int.ofNat 609688,
    Int.ofNat 299952, Int.negSucc 390313, Int.ofNat 118610, Int.ofNat 114666, Int.negSucc 169901, Int.ofNat 43209, Int.ofNat 47657, Int.negSucc 54151,
    Int.ofNat 30400, Int.negSucc 973, Int.negSucc 10549, Int.ofNat 11116, Int.negSucc 7312, Int.ofNat 3746, Int.negSucc 1597, Int.ofNat 584
],
  [
    Int.negSucc 685725524424, Int.ofNat 1517564574664, Int.negSucc 1906451695731, Int.ofNat 2392317056999, Int.negSucc 2753739238388, Int.ofNat 2754486817062, Int.negSucc 2241331509560, Int.ofNat 1235374263288,
    Int.ofNat 43679091427, Int.negSucc 1251604913263, Int.ofNat 2063420467734, Int.negSucc 2310810537117, Int.ofNat 2038778256729, Int.negSucc 1456963974182, Int.ofNat 823451517710, Int.negSucc 331313489825,
    Int.ofNat 53667744234, Int.ofNat 41373695263, Int.negSucc 34808650458, Int.ofNat 1457385100, Int.ofNat 18164419283, Int.negSucc 16879518512, Int.ofNat 4895192026, Int.ofNat 5805984030,
    Int.negSucc 9289230351, Int.ofNat 6162757438, Int.negSucc 512688258, Int.negSucc 3551773547, Int.ofNat 4119797904, Int.negSucc 1927280194, Int.negSucc 775476615, Int.ofNat 2042977802,
    Int.negSucc 1463123692, Int.ofNat 48648460, Int.ofNat 887275768, Int.negSucc 806928483, Int.ofNat 131037964, Int.ofNat 389342894, Int.negSucc 387608105, Int.ofNat 61078048,
    Int.ofNat 188956451, Int.negSucc 172929663, Int.ofNat 5959426, Int.ofNat 100820170, Int.negSucc 70387940, Int.negSucc 16332953, Int.ofNat 54775711, Int.negSucc 24037521,
    Int.negSucc 20427442, Int.ofNat 27727823, Int.negSucc 3572943, Int.negSucc 15676542, Int.ofNat 11984476, Int.ofNat 2997152, Int.negSucc 10056625, Int.ofNat 4160126,
    Int.ofNat 4626306, Int.negSucc 5835764, Int.negSucc 155805, Int.ofNat 4352925, Int.negSucc 1849690, Int.negSucc 1922929, Int.ofNat 1888718, Int.ofNat 25270,
    Int.negSucc 1038130, Int.ofNat 726122, Int.ofNat 141591, Int.negSucc 521993, Int.ofNat 283475, Int.ofNat 18771, Int.negSucc 148811, Int.ofNat 127691,
    Int.negSucc 48361, Int.negSucc 2095, Int.ofNat 19553, Int.negSucc 17201, Int.ofNat 10174, Int.negSucc 4753, Int.ofNat 1857, Int.negSucc 624
],
  [
    Int.ofNat 560273604716, Int.negSucc 1272801422247, Int.ofNat 1550032145620, Int.negSucc 1545318873765, Int.ofNat 927434229564, Int.ofNat 295094263791, Int.negSucc 1729743322346, Int.ofNat 2803894743336,
    Int.negSucc 3080734892093, Int.ofNat 2487310541286, Int.negSucc 1326232847673, Int.ofNat 87931789525, Int.ofNat 803902034855, Int.negSucc 1164524818865, Int.ofNat 1064909950969, Int.negSucc 723111500424,
    Int.ofNat 361125768592, Int.negSucc 110276009015, Int.negSucc 4786893950, Int.ofNat 26039447784, Int.negSucc 9654689466, Int.negSucc 6916361653, Int.ofNat 11315504912, Int.negSucc 6762496293,
    Int.ofNat 376763444, Int.ofNat 3327594174, Int.negSucc 3546596721, Int.ofNat 1703424334, Int.ofNat 313857569, Int.negSucc 1286069591, Int.ofNat 1051843378, Int.negSucc 240303555,
    Int.negSucc 376651618, Int.ofNat 446272778, Int.negSucc 147797570, Int.negSucc 128085022, Int.ofNat 164779481, Int.negSucc 34214896, Int.negSucc 71565914, Int.ofNat 59513186,
    Int.ofNat 13298146, Int.negSucc 49314832, Int.ofNat 20680720, Int.ofNat 23483676, Int.negSucc 31418816, Int.ofNat 4621843, Int.ofNat 19861179, Int.negSucc 17531714,
    Int.negSucc 2052118, Int.ofNat 13817185, Int.negSucc 7890267, Int.negSucc 4097385, Int.ofNat 8010606, Int.negSucc 2743159, Int.negSucc 3489961, Int.ofNat 4522855,
    Int.negSucc 707802, Int.negSucc 3192127, Int.ofNat 2503361, Int.ofNat 1185362, Int.negSucc 2158875, Int.ofNat 229093, Int.ofNat 976094, Int.negSucc 744156,
    Int.negSucc 26392, Int.ofNat 551089, Int.negSucc 339897, Int.negSucc 103660, Int.ofNat 236602, Int.negSucc 156870, Int.ofNat 26788, Int.ofNat 54128,
    Int.negSucc 58643, Int.ofNat 37904, Int.negSucc 16321, Int.ofNat 4549, Int.negSucc 223, Int.negSucc 628, Int.ofNat 465, Int.negSucc 219
],
  [
    Int.ofNat 786477797385, Int.negSucc 1754802026824, Int.ofNat 2176384142819, Int.negSucc 2535483772563, Int.ofNat 2520481998317, Int.negSucc 1982440146455, Int.ofNat 1015914937574, Int.ofNat 90163956719,
    Int.negSucc 996103654974, Int.ofNat 1466311034846, Int.negSucc 1455829701110, Int.ofNat 1095933166897, Int.negSucc 603766320102, Int.ofNat 175059522948, Int.ofNat 85383763650, Int.negSucc 173156616340,
    Int.ofNat 147493547051, Int.negSucc 80919584845, Int.ofNat 23804201142, Int.ofNat 5523347320, Int.negSucc 11534761157, Int.ofNat 6574508616, Int.negSucc 438630964, Int.negSucc 2741864327,
    Int.ofNat 2921033608, Int.negSucc 1559849194, Int.ofNat 39428497, Int.ofNat 842271740, Int.negSucc 890020112, Int.ofNat 384364973, Int.ofNat 171028262, Int.negSucc 390786079,
    Int.ofNat 233951374, Int.ofNat 51848599, Int.negSucc 193817473, Int.ofNat 119663010, Int.ofNat 38789969, Int.negSucc 115657289, Int.ofNat 65238862, Int.ofNat 30488709,
    Int.negSucc 71805663, Int.ofNat 36606575, Int.ofNat 21369314, Int.negSucc 42860706, Int.ofNat 19160010, Int.ofNat 14382466, Int.negSucc 24166315, Int.ofNat 8855981,
    Int.ofNat 9605506, Int.negSucc 13143252, Int.ofNat 3162751, Int.ofNat 6438029, Int.negSucc 6761090, Int.ofNat 539231, Int.ofNat 4409904, Int.negSucc 3362307,
    Int.negSucc 1106120, Int.ofNat 2735024, Int.negSucc 736299, Int.negSucc 923803, Int.ofNat 1096216, Int.negSucc 363023, Int.negSucc 681458, Int.ofNat 674250,
    Int.ofNat 106832, Int.negSucc 396698, Int.ofNat 221632, Int.ofNat 17275, Int.negSucc 180826, Int.ofNat 158063, Int.negSucc 54325, Int.negSucc 17234,
    Int.ofNat 48931, Int.negSucc 44790, Int.ofNat 29927, Int.negSucc 16205, Int.ofNat 7490, Int.negSucc 3034, Int.ofNat 1092, Int.negSucc 353
],
  [
    Int.negSucc 178237264321, Int.ofNat 374767321007, Int.negSucc 372323629899, Int.ofNat 230827250944, Int.ofNat 111248401083, Int.negSucc 572219791605, Int.ofNat 945209020199, Int.negSucc 1014748226263,
    Int.ofNat 692336859263, Int.negSucc 77869284704, Int.negSucc 592386337586, Int.ofNat 1073014993770, Int.negSucc 1229021451785, Int.ofNat 1080043594061, Int.negSucc 757779565518, Int.ofNat 418384796031,
    Int.negSucc 167836311115, Int.ofNat 35449363214, Int.ofNat 6721628189, Int.negSucc 5485757912, Int.negSucc 3512815452, Int.ofNat 5707736440, Int.negSucc 1843365340, Int.negSucc 2459729542,
    Int.ofNat 3681455924, Int.negSucc 1969323237, Int.negSucc 548445617, Int.ofNat 1945490496, Int.negSucc 1648366207, Int.ofNat 356821934, Int.ofNat 775082492, Int.negSucc 1022985509,
    Int.ofNat 474886744, Int.ofNat 234412964, Int.negSucc 529926917, Int.ofNat 320218851, Int.ofNat 64966323, Int.negSucc 257206541, Int.ofNat 165039360, Int.ofNat 32308967,
    Int.negSucc 126460825, Int.ofNat 70833960, Int.ofNat 29637746, Int.negSucc 64013883, Int.ofNat 23303514, Int.ofNat 26045577, Int.negSucc 32074280, Int.ofNat 2798812,
    Int.ofNat 20081628, Int.negSucc 14334533, Int.negSucc 4774555, Int.ofNat 12796708, Int.negSucc 5069157, Int.negSucc 5717646, Int.ofNat 7731440, Int.negSucc 717998,
    Int.negSucc 5730566, Int.ofNat 3706031, Int.ofNat 2385232, Int.negSucc 3491846, Int.ofNat 199710, Int.ofNat 1839075, Int.negSucc 1274242, Int.negSucc 315900,
    Int.ofNat 1066972, Int.negSucc 431037, Int.negSucc 340259, Int.ofNat 432353, Int.negSucc 164894, Int.negSucc 88695, Int.ofNat 163070, Int.negSucc 97603,
    Int.ofNat 21321, Int.ofNat 20622, Int.negSucc 27965, Int.ofNat 20258, Int.negSucc 11011, Int.ofNat 4903, Int.negSucc 1860, Int.ofNat 613
]
]

private def st_LHB_bxc3_p3 : List (List Int) := [
  [
    Int.negSucc 168043455649, Int.ofNat 522903172111, Int.negSucc 931189735482, Int.ofNat 1206670953081, Int.negSucc 1031010992601, Int.ofNat 337631121390, Int.ofNat 633778804833, Int.negSucc 1472606156765,
    Int.ofNat 1828499906400, Int.negSucc 1592309406727, Int.ofNat 926611402013, Int.negSucc 148552585087, Int.negSucc 446142415714, Int.ofNat 711485103716, Int.negSucc 674742059143, Int.ofNat 470081737163,
    Int.negSucc 242724741705, Int.ofNat 82027709156, Int.negSucc 7098861870, Int.negSucc 8225511362, Int.ofNat 319032877, Int.ofNat 6889468777, Int.negSucc 6425183258, Int.ofNat 1538632604,
    Int.ofNat 2650014081, Int.negSucc 3677225524, Int.ofNat 2100017959, Int.ofNat 157227256, Int.negSucc 1485621716, Int.ofNat 1399564248, Int.negSucc 441089070, Int.negSucc 469003243,
    Int.ofNat 729743155, Int.negSucc 372222593, Int.negSucc 136268942, Int.ofNat 360816067, Int.negSucc 221222294, Int.negSucc 49234486, Int.ofNat 184191483, Int.negSucc 116519226,
    Int.negSucc 27422064, Int.ofNat 97569238, Int.negSucc 57162107, Int.negSucc 19976122, Int.ofNat 51720137, Int.negSucc 25523217, Int.negSucc 14465705, Int.ofNat 26880331,
    Int.negSucc 9706820, Int.negSucc 10300079, Int.ofNat 12921784, Int.negSucc 2363407, Int.negSucc 6433369, Int.ofNat 5952487, Int.ofNat 469229, Int.negSucc 4400816,
    Int.ofNat 1817264, Int.ofNat 1924877, Int.negSucc 1610052, Int.negSucc 254198, Int.ofNat 821435, Int.negSucc 423543, Int.negSucc 322730, Int.ofNat 455248,
    Int.ofNat 89908, Int.negSucc 266156, Int.ofNat 35320, Int.ofNat 98117, Int.negSucc 90230, Int.ofNat 5907, Int.ofNat 57548, Int.negSucc 49062,
    Int.ofNat 18024, Int.ofNat 6999, Int.negSucc 15343, Int.ofNat 13122, Int.negSucc 8014, Int.ofNat 3930, Int.negSucc 1623, Int.ofNat 579
],
  [
    Int.negSucc 119938569987, Int.ofNat 244987274045, Int.negSucc 267317156631, Int.ofNat 314135360011, Int.negSucc 366193224246, Int.ofNat 367935377937, Int.negSucc 252546905212, Int.negSucc 10537748680,
    Int.ofNat 380383714422, Int.negSucc 751188355620, Int.ofNat 1001225340231, Int.negSucc 1054133348147, Int.ofNat 914287443095, Int.negSucc 656769007078, Int.ofNat 382758627092, Int.negSucc 170563797051,
    Int.ofNat 49548834909, Int.negSucc 4869841489, Int.ofNat 1379216481, Int.negSucc 7834161202, Int.ofNat 8820029993, Int.negSucc 3332553962, Int.negSucc 3233164260, Int.ofNat 6277802765,
    Int.negSucc 4922429291, Int.ofNat 1227536238, Int.ofNat 2015954184, Int.negSucc 3096219055, Int.ofNat 2022318970, Int.negSucc 59987181, Int.negSucc 1321025958, Int.ofNat 1406238021,
    Int.negSucc 521211422, Int.negSucc 434861000, Int.ofNat 762423640, Int.negSucc 421685702, Int.negSucc 117244786, Int.ofNat 376532282, Int.negSucc 247767454, Int.negSucc 31430067,
    Int.ofNat 181477487, Int.negSucc 124952238, Int.negSucc 15450974, Int.ofNat 87881252, Int.negSucc 55195341, Int.negSucc 12940779, Int.ofNat 42180724, Int.negSucc 20851980,
    Int.negSucc 11544113, Int.ofNat 19164309, Int.negSucc 4715248, Int.negSucc 8163080, Int.ofNat 7365356, Int.ofNat 979648, Int.negSucc 5118841, Int.ofNat 1542715,
    Int.ofNat 2613460, Int.negSucc 1957093, Int.negSucc 742134, Int.ofNat 1811700, Int.negSucc 464263, Int.negSucc 1337970, Int.ofNat 963877, Int.ofNat 554975,
    Int.negSucc 849918, Int.ofNat 157856, Int.ofNat 376079, Int.negSucc 400508, Int.ofNat 85989, Int.ofNat 160825, Int.negSucc 181218, Int.ofNat 92741,
    Int.negSucc 3963, Int.negSucc 35658, Int.ofNat 37359, Int.negSucc 24898, Int.ofNat 12889, Int.negSucc 5538, Int.ofNat 2038, Int.negSucc 654
],
  [
    Int.negSucc 236807186533, Int.ofNat 468872535406, Int.negSucc 471975509876, Int.ofNat 517746845133, Int.negSucc 620926217933, Int.ofNat 749065839820, Int.negSucc 829709284634, Int.ofNat 790117730423,
    Int.negSucc 603361060935, Int.ofNat 309468584422, Int.ofNat 2467888065, Int.negSucc 239227515073, Int.ofNat 347209841650, Int.negSucc 330452249137, Int.ofNat 237036800160, Int.negSucc 127280349103,
    Int.ofNat 44585243086, Int.negSucc 3247348205, Int.negSucc 5795138863, Int.ofNat 394463845, Int.ofNat 5372569329, Int.negSucc 6086889231, Int.ofNat 3007668270, Int.ofNat 476269961,
    Int.negSucc 2178128987, Int.ofNat 1944946776, Int.negSucc 798948367, Int.negSucc 211332353, Int.ofNat 613533237, Int.negSucc 490552137, Int.ofNat 166522217, Int.ofNat 82894016,
    Int.negSucc 157447560, Int.ofNat 104545832, Int.negSucc 22464618, Int.negSucc 23809127, Int.ofNat 28482837, Int.negSucc 16814196, Int.ofNat 8574732, Int.negSucc 4487813,
    Int.negSucc 2505306, Int.ofNat 10835013, Int.negSucc 12328235, Int.ofNat 3890623, Int.ofNat 7767407, Int.negSucc 11575802, Int.ofNat 4585340, Int.ofNat 5168087,
    Int.negSucc 8599945, Int.ofNat 3673700, Int.ofNat 3730802, Int.negSucc 6085670, Int.ofNat 2104124, Int.ofNat 3032272, Int.negSucc 3912306, Int.ofNat 498364,
    Int.ofNat 2211187, Int.negSucc 1711933, Int.ofNat 206218, Int.ofNat 1056166, Int.negSucc 1340294, Int.negSucc 10905, Int.ofNat 1026756, Int.negSucc 531799,
    Int.negSucc 214206, Int.ofNat 447258, Int.negSucc 265819, Int.negSucc 70521, Int.ofNat 211201, Int.negSucc 142864, Int.ofNat 35748, Int.ofNat 33727,
    Int.negSucc 47247, Int.ofNat 33920, Int.negSucc 17430, Int.ofNat 6836, Int.negSucc 2014, Int.ofNat 377, Int.ofNat 9, Int.negSucc 45
],
  [
    Int.ofNat 333220873468, Int.negSucc 789496641741, Int.ofNat 1046157509714, Int.negSucc 1179098643794, Int.ofNat 970483428642, Int.negSucc 402260033241, Int.negSucc 316297134257, Int.ofNat 868696260484,
    Int.negSucc 1015101285365, Int.ofNat 720858741713, Int.negSucc 157093287677, Int.negSucc 411244740690, Int.ofNat 768729743775, Int.negSucc 838786963262, Int.ofNat 682448050075, Int.negSucc 430115904659,
    Int.ofNat 201155225736, Int.negSucc 56561666279, Int.negSucc 2889115895, Int.ofNat 9608894106, Int.ofNat 1156387116, Int.negSucc 8415913105, Int.ofNat 7113279953, Int.negSucc 1287234055,
    Int.negSucc 3522060649, Int.ofNat 4534996919, Int.negSucc 2345702274, Int.negSucc 644640650, Int.ofNat 2271371424, Int.negSucc 1888312312, Int.ofNat 366812559, Int.ofNat 900010105,
    Int.negSucc 1105360391, Int.ofNat 447652496, Int.ofNat 300708108, Int.negSucc 547094231, Int.ofNat 280227385, Int.ofNat 103581110, Int.negSucc 252816799, Int.ofNat 134388591,
    Int.ofNat 49711236, Int.negSucc 116175944, Int.ofNat 52660045, Int.ofNat 32687696, Int.negSucc 53392069, Int.ofNat 15520779, Int.ofNat 22637342, Int.negSucc 23951180,
    Int.ofNat 741646, Int.ofNat 14442234, Int.negSucc 9304915, Int.negSucc 3392788, Int.ofNat 8183140, Int.negSucc 2600755, Int.negSucc 4098187, Int.ofNat 3602135,
    Int.ofNat 889811, Int.negSucc 2240959, Int.ofNat 662976, Int.ofNat 797741, Int.negSucc 1008838, Int.negSucc 61803, Int.ofNat 727926, Int.negSucc 174766,
    Int.negSucc 306418, Int.ofNat 203996, Int.ofNat 15880, Int.negSucc 135259, Int.ofNat 93040, Int.ofNat 10432, Int.negSucc 52209, Int.ofNat 43503,
    Int.negSucc 16437, Int.negSucc 2605, Int.ofNat 8864, Int.negSucc 7737, Int.ofNat 4683, Int.negSucc 2266, Int.ofNat 924, Int.negSucc 326
],
  [
    Int.ofNat 51831839347, Int.negSucc 211910893105, Int.ofNat 474355052792, Int.negSucc 732516129911, Int.ofNat 805105759731, Int.negSucc 574744311072, Int.ofNat 48599602427, Int.ofNat 636946950912,
    Int.negSucc 1271971332782, Int.ofNat 1663086423889, Int.negSucc 1713598777263, Int.ofNat 1454920933752, Int.negSucc 1017589506617, Int.ofNat 562767991327, Int.negSucc 213226534382, Int.ofNat 16855713206,
    Int.ofNat 47560595753, Int.negSucc 36652963381, Int.ofNat 5519874374, Int.ofNat 13848383794, Int.negSucc 14552240672, Int.ofNat 4519081991, Int.ofNat 5550368238, Int.negSucc 9446021327,
    Int.ofNat 6878695355, Int.negSucc 1290218204, Int.negSucc 3278545238, Int.ofNat 4538073591, Int.negSucc 2730659681, Int.negSucc 145615447, Int.ofNat 1972740785, Int.negSucc 1895454542,
    Int.ofNat 573411656, Int.ofNat 667489734, Int.negSucc 968064680, Int.ofNat 437868972, Int.ofNat 221499950, Int.negSucc 445730115, Int.ofNat 216526921, Int.ofNat 103274880,
    Int.negSucc 206142363, Int.ofNat 83236647, Int.ofNat 69766789, Int.negSucc 98577745, Int.ofNat 21187254, Int.ofNat 49811912, Int.negSucc 47152971, Int.negSucc 2733552,
    Int.ofNat 33898488, Int.negSucc 19872855, Int.negSucc 10003226, Int.ofNat 19815265, Int.negSucc 6227664, Int.negSucc 9504595, Int.ofNat 10414078, Int.negSucc 126695,
    Int.negSucc 7130382, Int.ofNat 4698448, Int.ofNat 2357371, Int.negSucc 4732266, Int.ofNat 714131, Int.ofNat 2612871, Int.negSucc 1656172, Int.negSucc 516003,
    Int.ofNat 1223108, Int.negSucc 527731, Int.negSucc 352942, Int.ofNat 535572, Int.negSucc 220450, Int.negSucc 74213, Int.ofNat 168284, Int.negSucc 116233,
    Int.ofNat 38863, Int.ofNat 6152, Int.negSucc 18143, Int.ofNat 14490, Int.negSucc 8059, Int.ofNat 3583, Int.negSucc 1340, Int.ofNat 432
],
  [
    Int.negSucc 147573323577, Int.ofNat 574646612540, Int.negSucc 1173696283468, Int.ofNat 1544217149551, Int.negSucc 1220656946915, Int.ofNat 159481805095, Int.ofNat 1203755723352, Int.negSucc 2210412427783,
    Int.ofNat 2368212084350, Int.negSucc 1620529972980, Int.ofNat 342317203287, Int.ofNat 902090998670, Int.negSucc 1664254179742, Int.ofNat 1797572017526, Int.negSucc 1447953789997, Int.ofNat 902759096811,
    Int.negSucc 417545863864, Int.ofNat 117533645527, Int.ofNat 1772212152, Int.negSucc 13097533448, Int.negSucc 8486657378, Int.ofNat 20631857136, Int.negSucc 15016754642, Int.ofNat 1326906848,
    Int.ofNat 8925292631, Int.negSucc 10610699101, Int.ofNat 5511160506, Int.ofNat 1172934828, Int.negSucc 4907542593, Int.ofNat 4300252350, Int.negSucc 1109494557, Int.negSucc 1719092725,
    Int.ofNat 2355899467, Int.negSucc 1071569222, Int.negSucc 540395264, Int.ofNat 1146994322, Int.negSucc 627722617, Int.negSucc 205069478, Int.ofNat 556606291, Int.negSucc 305995898,
    Int.negSucc 114889402, Int.ofNat 278878350, Int.negSucc 132489893, Int.negSucc 80317206, Int.ofNat 140604059, Int.negSucc 48383830, Int.negSucc 55677249, Int.ofNat 69202769,
    Int.negSucc 10846054, Int.negSucc 36761708, Int.ofNat 30456443, Int.ofNat 3413758, Int.negSucc 21165858, Int.ofNat 11496716, Int.ofNat 6099525, Int.negSucc 11641873,
    Int.ofNat 3307568, Int.ofNat 6331374, Int.negSucc 5762984, Int.negSucc 1475601, Int.ofNat 4219225, Int.negSucc 1101055, Int.negSucc 1764710, Int.ofNat 1622240,
    Int.ofNat 36633, Int.negSucc 981855, Int.ofNat 595527, Int.ofNat 118090, Int.negSucc 387376, Int.ofNat 260625, Int.negSucc 40164, Int.negSucc 75915,
    Int.ofNat 84212, Int.negSucc 50050, Int.ofNat 19157, Int.negSucc 3565, Int.negSucc 1217, Int.ofNat 1539, Int.negSucc 885, Int.ofNat 377
],
  [
    Int.ofNat 180760497852, Int.negSucc 336128134255, Int.ofNat 250599474941, Int.negSucc 103450155017, Int.negSucc 48863667673, Int.ofNat 79355856978, Int.ofNat 150748601166, Int.negSucc 691694216003,
    Int.ofNat 1437584462725, Int.negSucc 2150913260482, Int.ofNat 2574228412013, Int.negSucc 2560657872479, Int.ofNat 2141918691206, Int.negSucc 1496924336349, Int.ofNat 849880122775, Int.negSucc 365319825970,
    Int.ofNat 96925010697, Int.negSucc 3105667178, Int.ofNat 1309832525, Int.negSucc 20245084450, Int.ofNat 24622866468, Int.negSucc 11672868904, Int.negSucc 6015703332, Int.ofNat 16312594720,
    Int.negSucc 15077422192, Int.ofNat 5943382623, Int.ofNat 3943650541, Int.negSucc 8763477267, Int.ofNat 7022836878, Int.negSucc 1530209830, Int.negSucc 3225550243, Int.ofNat 4356249524,
    Int.negSucc 2172189534, Int.negSucc 789427450, Int.ofNat 2155730264, Int.negSucc 1443078495, Int.negSucc 109667832, Int.ofNat 1007376178, Int.negSucc 764824295, Int.negSucc 12443443,
    Int.ofNat 485881367, Int.negSucc 364654518, Int.negSucc 29528962, Int.ofNat 247362429, Int.negSucc 158425427, Int.negSucc 42152251, Int.ofNat 128423760, Int.negSucc 60702774,
    Int.negSucc 40986107, Int.ofNat 64758677, Int.negSucc 15619378, Int.negSucc 30569437, Int.ofNat 29628154, Int.ofNat 596818, Int.negSucc 20572294, Int.ofNat 12436588,
    Int.ofNat 7346945, Int.negSucc 12389362, Int.ofNat 1393594, Int.ofNat 6987492, Int.negSucc 4498583, Int.negSucc 1758369, Int.ofNat 3787336, Int.negSucc 1099652,
    Int.negSucc 1605732, Int.ofNat 1597055, Int.negSucc 202101, Int.negSucc 703972, Int.ofNat 679656, Int.negSucc 230200, Int.negSucc 102783, Int.ofNat 189906,
    Int.negSucc 138207, Int.ofNat 65469, Int.negSucc 20179, Int.ofNat 2089, Int.ofNat 2042, Int.negSucc 1716, Int.ofNat 840, Int.negSucc 316
],
  [
    Int.negSucc 251454352123, Int.ofNat 183085087124, Int.ofNat 520506700089, Int.negSucc 1014462836995, Int.ofNat 772296482452, Int.ofNat 302783687063, Int.negSucc 1793883613231, Int.ofNat 3009882884333,
    Int.negSucc 3382002458673, Int.ofNat 2764854914534, Int.negSucc 1473541841886, Int.ofNat 68959678892, Int.ofNat 949130626403, Int.negSucc 1356322846738, Int.ofNat 1231009240006, Int.negSucc 827969153510,
    Int.ofNat 407589438584, Int.negSucc 122281738211, Int.negSucc 2503204029, Int.ofNat 19699486324, Int.ofNat 2553032836, Int.negSucc 20158368952, Int.ofNat 20145721182, Int.negSucc 8668536438,
    Int.negSucc 3567119646, Int.ofNat 9728473315, Int.negSucc 8712942932, Int.ofNat 3442475205, Int.ofNat 1900232918, Int.negSucc 4326719417, Int.ofNat 3348562745, Int.negSucc 654771656,
    Int.negSucc 1480207287, Int.ofNat 1836009841, Int.negSucc 792658822, Int.negSucc 407259446, Int.ofNat 833148759, Int.negSucc 459280111, Int.negSucc 117499525, Int.ofNat 362724895,
    Int.negSucc 211217845, Int.negSucc 53388829, Int.ofNat 162480470, Int.negSucc 84471853, Int.negSucc 35946446, Int.ofNat 74308499, Int.negSucc 29226673, Int.negSucc 25195628,
    Int.ofNat 34170486, Int.negSucc 6496779, Int.negSucc 16395095, Int.ofNat 14290527, Int.ofNat 828116, Int.negSucc 9858682, Int.ofNat 5619789, Int.ofNat 3517013,
    Int.negSucc 5379405, Int.ofNat 564040, Int.ofNat 2747133, Int.negSucc 1988138, Int.negSucc 501070, Int.ofNat 1623935, Int.negSucc 528568, Int.negSucc 630852,
    Int.ofNat 577943, Int.negSucc 85705, Int.negSucc 188284, Int.ofNat 186347, Int.negSucc 80587, Int.ofNat 22570, Int.negSucc 3104, Int.negSucc 9454,
    Int.ofNat 21750, Int.negSucc 27407, Int.ofNat 24378, Int.negSucc 16825, Int.ofNat 9482, Int.negSucc 4502, Int.ofNat 1838, Int.negSucc 654
]
]

private def st_LHB_bxc3_p4 : List (List Int) := [
  [
    Int.negSucc 94359160649, Int.ofNat 351989602644, Int.negSucc 691306238988, Int.ofNat 875351185293, Int.negSucc 660177918043, Int.ofNat 99920671760, Int.ofNat 460782780380, Int.negSucc 608795112313,
    Int.ofNat 138780421968, Int.ofNat 808439087697, Int.negSucc 1830807215210, Int.ofNat 2501482969761, Int.negSucc 2594257892204, Int.ofNat 2165076005821, Int.negSucc 1468386520061, Int.ofNat 790952743557,
    Int.negSucc 315131080346, Int.ofNat 76513226633, Int.negSucc 7477066017, Int.ofNat 12655849519, Int.negSucc 24495554143, Int.ofNat 18931080104, Int.negSucc 1731878642, Int.negSucc 12912230502,
    Int.ofNat 16565748360, Int.negSucc 10020881154, Int.negSucc 176513030, Int.ofNat 7172521300, Int.negSucc 7794537423, Int.ofNat 3498455901, Int.ofNat 1593686810, Int.negSucc 3947020877,
    Int.ofNat 2831182258, Int.negSucc 128665944, Int.negSucc 1698447020, Int.ofNat 1595966769, Int.negSucc 309974009, Int.negSucc 737321137, Int.ofNat 791737626, Int.negSucc 171085436,
    Int.negSucc 355820034, Int.ofNat 373228007, Int.negSucc 54548192, Int.negSucc 190599902, Int.ofNat 167272867, Int.ofNat 1880673, Int.negSucc 105261846, Int.ofNat 69263901,
    Int.ofNat 21017731, Int.negSucc 56811309, Int.ofNat 22456150, Int.ofNat 21523102, Int.negSucc 27725033, Int.ofNat 3203002, Int.ofNat 16297227, Int.negSucc 11431150,
    Int.negSucc 4035700, Int.ofNat 9521933, Int.negSucc 2856433, Int.negSucc 4653967, Int.ofNat 4374144, Int.ofNat 754647, Int.negSucc 2968220, Int.ofNat 1070455,
    Int.ofNat 1010623, Int.negSucc 1180028, Int.ofNat 209157, Int.ofNat 488371, Int.negSucc 454526, Int.ofNat 114348, Int.ofNat 115862, Int.negSucc 147975,
    Int.ofNat 83606, Int.negSucc 20795, Int.negSucc 8699, Int.ofNat 13646, Int.negSucc 9469, Int.ofNat 4796, Int.negSucc 1972, Int.ofNat 687
],
  [
    Int.ofNat 529745281848, Int.negSucc 904865756604, Int.ofNat 552621984238, Int.negSucc 270722695938, Int.ofNat 322375349786, Int.negSucc 805770162816, Int.ofNat 1587546196998, Int.negSucc 2365926556276,
    Int.ofNat 2823554707375, Int.negSucc 2781507461838, Int.ofNat 2272012167764, Int.negSucc 1500283662011, Int.ofNat 729864378751, Int.negSucc 161882102212, Int.negSucc 130554175876, Int.ofNat 193368577166,
    Int.negSucc 132207602448, Int.ofNat 46823303723, Int.ofNat 6924802745, Int.negSucc 19356306269, Int.ofNat 7160512765, Int.ofNat 8890710330, Int.negSucc 16546210597, Int.ofNat 13842172404,
    Int.negSucc 5126533524, Int.negSucc 3645003611, Int.ofNat 8129895456, Int.negSucc 7131455801, Int.ofNat 2546882815, Int.ofNat 2147671262, Int.negSucc 4149771948, Int.ofNat 2951562956,
    Int.negSucc 233616095, Int.negSucc 1736260642, Int.ofNat 1829683079, Int.negSucc 586267726, Int.negSucc 639785503, Int.ofNat 934442398, Int.negSucc 397489305, Int.negSucc 250475574,
    Int.ofNat 449175190, Int.negSucc 201026627, Int.negSucc 120893396, Int.ofNat 213896267, Int.negSucc 83971190, Int.negSucc 69744506, Int.ofNat 101116756, Int.negSucc 27488527,
    Int.negSucc 43448380, Int.ofNat 45631331, Int.negSucc 3322849, Int.negSucc 25582016, Int.ofNat 18319705, Int.ofNat 3913361, Int.negSucc 13713572, Int.ofNat 6485396,
    Int.ofNat 4882687, Int.negSucc 7364245, Int.ofNat 723460, Int.ofNat 4189234, Int.negSucc 2378426, Int.negSucc 1025061, Int.ofNat 1799517, Int.negSucc 553404,
    Int.negSucc 636409, Int.ofNat 701410, Int.negSucc 146467, Int.negSucc 232507, Int.ofNat 267859, Int.negSucc 132772, Int.ofNat 7843, Int.ofNat 48870,
    Int.negSucc 55565, Int.ofNat 42151, Int.negSucc 26316, Int.ofNat 14357, Int.negSucc 6975, Int.ofNat 3031, Int.negSucc 1179, Int.ofNat 410
],
  [
    Int.negSucc 353400287578, Int.ofNat 480575143035, Int.ofNat 16222332472, Int.negSucc 368523338324, Int.ofNat 226816952171, Int.ofNat 436873865326, Int.negSucc 1292343263247, Int.ofNat 1853276862558,
    Int.negSucc 1774946800161, Int.ofNat 1050845815767, Int.ofNat 5375750496, Int.negSucc 957483137834, Int.ofNat 1482294171415, Int.negSucc 1502255787043, Int.ofNat 1162426187188, Int.negSucc 701769597315,
    Int.ofNat 316692327930, Int.negSucc 91275084949, Int.ofNat 7793379999, Int.negSucc 1743051591, Int.ofNat 14523048870, Int.negSucc 17476749971, Int.ofNat 8441637480, Int.ofNat 3380979708,
    Int.negSucc 9977237731, Int.ofNat 9262416725, Int.negSucc 3939418881, Int.negSucc 1705540852, Int.ofNat 4537633470, Int.negSucc 3863350461, Int.ofNat 1166450287, Int.ofNat 1291790994,
    Int.negSucc 2051415184, Int.ofNat 1189057483, Int.ofNat 149497824, Int.negSucc 862379222, Int.ofNat 671829740, Int.negSucc 63648537, Int.negSucc 338265178, Int.ofNat 307228790,
    Int.negSucc 46608062, Int.negSucc 136860585, Int.ofNat 124605199, Int.negSucc 12980302, Int.negSucc 57792217, Int.ofNat 44679823, Int.ofNat 2257328, Int.negSucc 24201205,
    Int.ofNat 12183493, Int.ofNat 5382504, Int.negSucc 8085639, Int.ofNat 837900, Int.ofNat 3203669, Int.negSucc 1191595, Int.negSucc 1302279, Int.ofNat 1297792,
    Int.ofNat 724302, Int.negSucc 1924466, Int.negSucc 148748, Int.ofNat 2026283, Int.negSucc 564584, Int.negSucc 1308250, Int.ofNat 1006249, Int.ofNat 314385,
    Int.negSucc 891190, Int.ofNat 369970, Int.ofNat 339970, Int.negSucc 471761, Int.ofNat 162186, Int.ofNat 138994, Int.negSucc 213811, Int.ofNat 127134,
    Int.negSucc 18795, Int.negSucc 39189, Int.ofNat 48049, Int.negSucc 34602, Int.ofNat 19007, Int.negSucc 8602, Int.ofNat 3323, Int.negSucc 1117
],
  [
    Int.negSucc 237729488458, Int.ofNat 547784816913, Int.negSucc 701190594389, Int.ofNat 797869098522, Int.negSucc 742090409945, Int.ofNat 566749464471, Int.negSucc 420429370963, Int.ofNat 463047872881,
    Int.negSucc 747815421347, Int.ofNat 1175459600892, Int.negSucc 1550772288120, Int.ofNat 1697963709537, Int.negSucc 1555498783001, Int.ofNat 1194219826304, Int.negSucc 760143727537, Int.ofNat 389831912250,
    Int.negSucc 152380094791, Int.ofNat 42501277426, Int.negSucc 12335683122, Int.ofNat 11328823918, Int.negSucc 9962325457, Int.ofNat 1737644220, Int.ofNat 7592613832, Int.negSucc 11541831104,
    Int.ofNat 8564545112, Int.negSucc 1776446582, Int.negSucc 4180978050, Int.ofNat 6208871445, Int.negSucc 4162984540, Int.ofNat 305343529, Int.ofNat 2542807441, Int.negSucc 2886143060,
    Int.ofNat 1240142104, Int.ofNat 678011009, Int.negSucc 1448759073, Int.ofNat 902036414, Int.ofNat 108353371, Int.negSucc 653223464, Int.ofNat 477199231, Int.ofNat 11305395,
    Int.negSucc 296139238, Int.ofNat 217196660, Int.ofNat 17325847, Int.negSucc 140406397, Int.ofNat 86244569, Int.ofNat 25044054, Int.negSucc 67541955, Int.ofNat 27429811,
    Int.ofNat 24021012, Int.negSucc 30340652, Int.ofNat 2814078, Int.ofNat 16621218, Int.negSucc 11471523, Int.negSucc 3974381, Int.ofNat 10713474, Int.negSucc 3001171,
    Int.negSucc 6746182, Int.ofNat 5132695, Int.ofNat 2504745, Int.negSucc 4453342, Int.ofNat 523652, Int.ofNat 2619169, Int.negSucc 1771872, Int.negSucc 735675,
    Int.ofNat 1533248, Int.negSucc 487269, Int.negSucc 566790, Int.ofNat 691723, Int.negSucc 230961, Int.negSucc 165983, Int.ofNat 254802, Int.negSucc 152844,
    Int.ofNat 33634, Int.ofNat 27538, Int.negSucc 37850, Int.ofNat 26892, Int.negSucc 14235, Int.ofNat 6154, Int.negSucc 2261, Int.ofNat 721
],
  [
    Int.ofNat 517478149697, Int.negSucc 965671245234, Int.ofNat 807922736894, Int.negSucc 680769905925, Int.ofNat 697569547548, Int.negSucc 893447955464, Int.ofNat 1198497848948, Int.negSucc 1471940044642,
    Int.ofNat 1575811078219, Int.negSucc 1444748691458, Int.ofNat 1113623206579, Int.negSucc 692116301954, Int.ofNat 306198086247, Int.negSucc 41907979823, Int.negSucc 80402661439, Int.ofNat 95232219526,
    Int.negSucc 59355891398, Int.ofNat 20070915021, Int.ofNat 300952055, Int.negSucc 1907949027, Int.negSucc 4621213954, Int.ofNat 9458749074, Int.negSucc 8695656395, Int.ofNat 3713609417,
    Int.ofNat 1921960677, Int.negSucc 5223232321, Int.ofNat 5109524414, Int.negSucc 2449239299, Int.negSucc 770509410, Int.ofNat 2663318861, Int.negSucc 2478493671, Int.ofNat 866018566,
    Int.ofNat 782122023, Int.negSucc 1389223822, Int.ofNat 862676138, Int.ofNat 76226904, Int.negSucc 625431749, Int.ofNat 515393867, Int.negSucc 59934171, Int.negSucc 266470680,
    Int.ofNat 255760478, Int.negSucc 42874829, Int.negSucc 119910564, Int.ofNat 114951965, Int.negSucc 13334553, Int.negSucc 57930618, Int.ofNat 47866806, Int.ofNat 2393341,
    Int.negSucc 29460045, Int.ofNat 16520270, Int.ofNat 7004086, Int.negSucc 13967313, Int.ofNat 3987004, Int.ofNat 7138467, Int.negSucc 6141181, Int.negSucc 2234482,
    Int.ofNat 4762773, Int.negSucc 544491, Int.negSucc 2796125, Int.ofNat 1787377, Int.ofNat 1107335, Int.negSucc 1818505, Int.ofNat 111351, Int.ofNat 1090179,
    Int.negSucc 683829, Int.negSucc 194546, Int.ofNat 528014, Int.negSucc 291505, Int.negSucc 31326, Int.ofNat 156733, Int.negSucc 117292, Int.ofNat 40782,
    Int.ofNat 3858, Int.negSucc 14300, Int.ofNat 9949, Int.negSucc 4243, Int.ofNat 1117, Int.negSucc 49, Int.negSucc 133, Int.ofNat 90
],
  [
    Int.negSucc 288843969181, Int.ofNat 486249620022, Int.negSucc 281714369871, Int.ofNat 123392998297, Int.negSucc 145742811639, Int.ofNat 360622904679, Int.negSucc 643777408145, Int.ofNat 812621648740,
    Int.negSucc 739989231431, Int.ofNat 428293491955, Int.negSucc 933407849, Int.negSucc 374688072983, Int.ofNat 577540972381, Int.negSucc 582463336551, Int.ofNat 449313731113, Int.negSucc 271981863546,
    Int.ofNat 125649217836, Int.negSucc 40892887946, Int.ofNat 9177558129, Int.negSucc 5096737725, Int.ofNat 6835512219, Int.negSucc 4830645603, Int.negSucc 443590742, Int.ofNat 4930042124,
    Int.negSucc 5945287559, Int.ofNat 3660124551, Int.negSucc 113403064, Int.negSucc 2487661392, Int.ofNat 3006951438, Int.negSucc 1722932946, Int.negSucc 139419523, Int.ofNat 1322701778,
    Int.negSucc 1306143002, Int.ofNat 467683336, Int.ofNat 379584621, Int.negSucc 660497037, Int.ofNat 375996360, Int.ofNat 67565256, Int.negSucc 283930668, Int.ofNat 197633560,
    Int.ofNat 5188741, Int.negSucc 117578672, Int.ofNat 84723622, Int.ofNat 4436281, Int.negSucc 49120186, Int.ofNat 30233523, Int.ofNat 7871783, Int.negSucc 21245827,
    Int.ofNat 6827997, Int.ofNat 8354589, Int.negSucc 7756954, Int.negSucc 1487892, Int.ofNat 6194660, Int.negSucc 1734079, Int.negSucc 4108043, Int.ofNat 3301502,
    Int.ofNat 1282515, Int.negSucc 3414187, Int.ofNat 1192677, Int.ofNat 2191706, Int.negSucc 2178600, Int.negSucc 481804, Int.ofNat 1695552, Int.negSucc 663597,
    Int.negSucc 589645, Int.ofNat 763561, Int.negSucc 196531, Int.negSucc 244320, Int.ofNat 262234, Int.negSucc 80481, Int.negSucc 50294, Int.ofNat 69704,
    Int.negSucc 34299, Int.ofNat 912, Int.ofNat 12587, Int.negSucc 12275, Int.ofNat 7660, Int.negSucc 3719, Int.ofNat 1499, Int.negSucc 518
],
  [
    Int.negSucc 71244228718, Int.ofNat 187183839594, Int.negSucc 286271152888, Int.ofNat 361605052538, Int.negSucc 351946547953, Int.ofNat 260683339348, Int.negSucc 155648406441, Int.ofNat 121921553626,
    Int.negSucc 202728195828, Int.ofNat 370164119254, Int.negSucc 543638344284, Int.ofNat 639743912292, Int.negSucc 618334867770, Int.ofNat 497114961064, Int.negSucc 331765342139, Int.ofNat 180502893820,
    Int.negSucc 77000088038, Int.ofNat 24203567391, Int.negSucc 5622243594, Int.ofNat 1620067217, Int.ofNat 56596457, Int.negSucc 2719089032, Int.ofNat 4806513380, Int.negSucc 4500469498,
    Int.ofNat 1920905498, Int.ofNat 1224033689, Int.negSucc 3088292256, Int.ofNat 2883802881, Int.negSucc 1163167226, Int.negSucc 749786722, Int.ofNat 1687122921, Int.negSucc 1333669252,
    Int.ofNat 259784645, Int.ofNat 634818101, Int.negSucc 805486373, Int.ofNat 363942112, Int.ofNat 176293473, Int.negSucc 386987524, Int.ofNat 225662379, Int.ofNat 46297644,
    Int.negSucc 172759545, Int.ofNat 106239761, Int.ofNat 23288534, Int.negSucc 78165010, Int.ofNat 39642675, Int.ofNat 19572365, Int.negSucc 36271543, Int.ofNat 9855573,
    Int.ofNat 17264431, Int.negSucc 15821065, Int.negSucc 2723074, Int.ofNat 12141509, Int.negSucc 4980291, Int.negSucc 5345876, Int.ofNat 7072876, Int.negSucc 1062612,
    Int.negSucc 5289206, Int.ofNat 4497487, Int.ofNat 1866561, Int.negSucc 4442047, Int.ofNat 964549, Int.ofNat 2383909, Int.negSucc 1972049, Int.negSucc 262235,
    Int.ofNat 1332840, Int.negSucc 716882, Int.negSucc 220483, Int.ofNat 514136, Int.negSucc 270785, Int.negSucc 27274, Int.ofNat 137856, Int.negSucc 100998,
    Int.ofNat 31387, Int.ofNat 10121, Int.negSucc 20265, Int.ofNat 15542, Int.negSucc 8521, Int.ofNat 3762, Int.negSucc 1403, Int.ofNat 452
],
  [
    Int.ofNat 229118403839, Int.negSucc 459622136824, Int.ofNat 461277508219, Int.negSucc 458738020193, Int.ofNat 451529931169, Int.negSucc 445670985383, Int.ofNat 449179208333, Int.negSucc 463640134789,
    Int.ofNat 479056417464, Int.negSucc 477233170740, Int.ofNat 442224007318, Int.negSucc 370674473514, Int.ofNat 274794232054, Int.negSucc 176133924503, Int.ofNat 94725279621, Int.negSucc 40642657071,
    Int.ofNat 12387127325, Int.negSucc 1365525302, Int.negSucc 1714792975, Int.ofNat 2667432354, Int.negSucc 3273185758, Int.ofNat 3145091389, Int.negSucc 1824656459, Int.negSucc 257774008,
    Int.ofNat 2041682931, Int.negSucc 2623492786, Int.ofNat 1830453259, Int.negSucc 273990540, Int.negSucc 1086612149, Int.ofNat 1537759143, Int.negSucc 1007327508, Int.ofNat 29254997,
    Int.ofNat 690400540, Int.negSucc 759785681, Int.ofNat 311052453, Int.ofNat 200683329, Int.negSucc 399919508, Int.ofNat 241627939, Int.ofNat 38357328, Int.negSucc 184514422,
    Int.ofNat 130815223, Int.ofNat 8168319, Int.negSucc 86070133, Int.ofNat 58485989, Int.ofNat 9781200, Int.negSucc 41983597, Int.ofNat 22307407, Int.ofNat 12181510,
    Int.negSucc 21925065, Int.ofNat 4832431, Int.ofNat 11388007, Int.negSucc 9694506, Int.negSucc 992627, Int.ofNat 7715861, Int.negSucc 5481739, Int.negSucc 3078731,
    Int.ofNat 6859230, Int.negSucc 1182381, Int.negSucc 4504524, Int.ofNat 3220756, Int.ofNat 1187805, Int.negSucc 2820225, Int.ofNat 941428, Int.ofNat 1146931,
    Int.negSucc 1264061, Int.ofNat 216387, Int.ofNat 499088, Int.negSucc 464907, Int.ofNat 118269, Int.ofNat 109844, Int.negSucc 135727, Int.ofNat 69093,
    Int.negSucc 9082, Int.negSucc 15743, Int.ofNat 16925, Int.negSucc 10651, Int.ofNat 5108, Int.negSucc 2017, Int.ofNat 679, Int.negSucc 198
]
]

private def st_LHB_bxc3_p5 : List (List Int) := [
  [
    Int.negSucc 175026180496, Int.ofNat 335558771901, Int.negSucc 301655519392, Int.ofNat 270590148783, Int.negSucc 262154432450, Int.ofNat 280041332775, Int.negSucc 308615380808, Int.ofNat 322039429717,
    Int.negSucc 299613428054, Int.ofNat 237642825080, Int.negSucc 150962179188, Int.ofNat 64238798549, Int.ofNat 796108610, Int.negSucc 34505868943, Int.ofNat 40675607501, Int.negSucc 31051695010,
    Int.ofNat 17726967329, Int.negSucc 7952410649, Int.ofNat 3249853607, Int.negSucc 1704705415, Int.ofNat 925346114, Int.ofNat 211671567, Int.negSucc 1481071056, Int.ofNat 2144868029,
    Int.negSucc 1793607564, Int.ofNat 657004623, Int.ofNat 602018700, Int.negSucc 1321077069, Int.ofNat 1218104614, Int.negSucc 498652499, Int.negSucc 315664904, Int.ofNat 737338743,
    Int.negSucc 608223924, Int.ofNat 143450373, Int.ofNat 270432893, Int.negSucc 374871328, Int.ofNat 190833905, Int.ofNat 64507980, Int.negSucc 182428680, Int.ofNat 121188491,
    Int.ofNat 9963026, Int.negSucc 84129295, Int.ofNat 60662663, Int.ofNat 5522286, Int.negSucc 40657466, Int.ofNat 25936241, Int.ofNat 7242756, Int.negSucc 22064152,
    Int.ofNat 9340711, Int.ofNat 8875770, Int.negSucc 11447404, Int.ofNat 2042015, Int.ofNat 6795657, Int.negSucc 7327297, Int.negSucc 795874, Int.ofNat 6836361,
    Int.negSucc 3327337, Int.negSucc 3117523, Int.ofNat 4279277, Int.negSucc 442210, Int.negSucc 2742874, Int.ofNat 1938605, Int.ofNat 559346, Int.negSucc 1470776,
    Int.ofNat 644236, Int.ofNat 327309, Int.negSucc 541370, Int.ofNat 239802, Int.ofNat 53272, Int.negSucc 135606, Int.ofNat 85311, Int.negSucc 20581,
    Int.negSucc 10949, Int.ofNat 15258, Int.negSucc 9793, Int.ofNat 4454, Int.negSucc 1559, Int.ofNat 421, Int.negSucc 80, Int.ofNat 5
],
  [
    Int.ofNat 58498094888, Int.negSucc 104393246249, Int.ofNat 75312505829, Int.negSucc 49636070603, Int.ofNat 44069175986, Int.negSucc 60112386349, Int.ofNat 82791378370, Int.negSucc 90736332018,
    Int.ofNat 70280091951, Int.negSucc 24005929241, Int.negSucc 31338637778, Int.ofNat 75131019780, Int.negSucc 94054698941, Int.ofNat 87406433184, Int.negSucc 64654945574, Int.ofNat 38376333728,
    Int.negSucc 17707236144, Int.ofNat 5684307749, Int.negSucc 600169698, Int.negSucc 880883862, Int.ofNat 1255158600, Int.negSucc 1433141371, Int.ofNat 1325712889, Int.negSucc 731155113,
    Int.negSucc 181851608, Int.ofNat 956618597, Int.negSucc 1187243168, Int.ofNat 797817087, Int.negSucc 74832393, Int.negSucc 538669572, Int.ofNat 717905709, Int.negSucc 446475829,
    Int.negSucc 16245753, Int.ofNat 341470020, Int.negSucc 355292722, Int.ofNat 133324072, Int.ofNat 107702797, Int.negSucc 194231456, Int.ofNat 110476178, Int.ofNat 25412631,
    Int.negSucc 92889612, Int.ofNat 62676915, Int.ofNat 8501043, Int.negSucc 45950395, Int.ofNat 29199281, Int.ofNat 7242228, Int.negSucc 24774886, Int.ofNat 12944056,
    Int.ofNat 8402454, Int.negSucc 14557073, Int.ofNat 4301978, Int.ofNat 7387087, Int.negSucc 8942500, Int.ofNat 522716, Int.ofNat 6565894, Int.negSucc 4885569,
    Int.negSucc 1444766, Int.ofNat 4875930, Int.negSucc 2217296, Int.negSucc 2304760, Int.ofNat 2902927, Int.negSucc 219573, Int.negSucc 1587579, Int.ofNat 1121108,
    Int.ofNat 108557, Int.negSucc 624414, Int.ofNat 376450, Int.ofNat 3688, Int.negSucc 151873, Int.ofNat 108399, Int.negSucc 27391, Int.negSucc 14300,
    Int.ofNat 19018, Int.negSucc 10689, Int.ofNat 3501, Int.negSucc 300, Int.negSucc 450, Int.ofNat 366, Int.negSucc 180, Int.ofNat 68
],
  [
    Int.ofNat 16283553516, Int.negSucc 39049220849, Int.ofNat 53713464228, Int.negSucc 65767322330, Int.ofNat 66376390565, Int.negSucc 55130480356, Int.ofNat 40299278906, Int.negSucc 32914342400,
    Int.ofNat 39120792056, Int.negSucc 56198453277, Int.ofNat 74622298693, Int.negSucc 84199987558, Int.ofNat 79862479230, Int.negSucc 63594805138, Int.ofNat 42090066219, Int.negSucc 22434634777,
    Int.ofNat 8798671772, Int.negSucc 1651309548, Int.negSucc 899010631, Int.ofNat 1190683146, Int.negSucc 781400469, Int.ofNat 281205345, Int.ofNat 205078882, Int.negSucc 627303681,
    Int.ofNat 839386899, Int.negSucc 715087378, Int.ofNat 285876123, Int.ofNat 231451697, Int.negSucc 563205332, Int.ofNat 550459484, Int.negSucc 243688406, Int.negSucc 133361115,
    Int.ofNat 345763573, Int.negSucc 296177807, Int.ofNat 73419926, Int.ofNat 133553433, Int.negSucc 190231772, Int.ofNat 96953809, Int.ofNat 36895389, Int.negSucc 98821005,
    Int.ofNat 64782169, Int.ofNat 9164356, Int.negSucc 51003416, Int.ofNat 34886535, Int.ofNat 6018606, Int.negSucc 27763187, Int.ofNat 17575224, Int.ofNat 6405678,
    Int.negSucc 17583323, Int.ofNat 7942320, Int.ofNat 7261708, Int.negSucc 10790783, Int.ofNat 2331827, Int.ofNat 5577188, Int.negSucc 6200814, Int.ofNat 1049005,
    Int.ofNat 4670328, Int.negSucc 4323669, Int.negSucc 1034169, Int.ofNat 3704792, Int.negSucc 1481488, Int.negSucc 1376501, Int.ofNat 1716357, Int.negSucc 338757,
    Int.negSucc 654522, Int.ofNat 594129, Int.negSucc 112726, Int.negSucc 166622, Int.ofNat 159685, Int.negSucc 53555, Int.negSucc 15178, Int.ofNat 28231,
    Int.negSucc 16762, Int.ofNat 5007, Int.ofNat 428, Int.negSucc 1513, Int.ofNat 1076, Int.negSucc 527, Int.ofNat 206, Int.negSucc 68
],
  [
    Int.negSucc 35659075346, Int.ofNat 73560557138, Int.negSucc 78332076524, Int.ofNat 81258216455, Int.negSucc 78843990768, Int.ofNat 71088194908, Int.negSucc 61449626656, Int.ofNat 54319683231,
    Int.negSucc 51935035528, Int.ofNat 52990900778, Int.negSucc 53748213690, Int.ofNat 50645982977, Int.negSucc 42479445444, Int.ofNat 30833256809, Int.negSucc 18804065167, Int.ofNat 9157330140,
    Int.negSucc 3132465839, Int.ofNat 383552553, Int.ofNat 274922505, Int.negSucc 37054530, Int.negSucc 351586507, Int.ofNat 589745102, Int.negSucc 624754547, Int.ofNat 477291540,
    Int.negSucc 194017130, Int.negSucc 135366345, Int.ofNat 387416776, Int.negSucc 450297936, Int.ofNat 301869570, Int.negSucc 28723946, Int.negSucc 214146111, Int.ofNat 295895585,
    Int.negSucc 195450434, Int.ofNat 2109122, Int.ofNat 145694270, Int.negSucc 162346997, Int.ofNat 67983463, Int.ofNat 47120144, Int.negSucc 94684032, Int.ofNat 57757655,
    Int.ofNat 11131850, Int.negSucc 50471037, Int.ofNat 36413730, Int.ofNat 4572736, Int.negSucc 28420842, Int.ofNat 20053688, Int.ofNat 3670085, Int.negSucc 18034831,
    Int.ofNat 11330851, Int.ofNat 5317619, Int.negSucc 11678024, Int.ofNat 4455934, Int.ofNat 3706860, Int.negSucc 6653163, Int.ofNat 3731412, Int.ofNat 3273672,
    Int.negSucc 5894127, Int.ofNat 1027529, Int.ofNat 3694384, Int.negSucc 2924727, Int.negSucc 555327, Int.ofNat 2125459, Int.negSucc 1026952, Int.negSucc 466247,
    Int.ofNat 810665, Int.negSucc 327266, Int.negSucc 123851, Int.ofNat 216015, Int.negSucc 105433, Int.negSucc 476, Int.ofNat 35365, Int.negSucc 26406,
    Int.ofNat 9863, Int.negSucc 446, Int.negSucc 2167, Int.ofNat 1830, Int.negSucc 985, Int.ofNat 416, Int.negSucc 147, Int.ofNat 45
],
  [
    Int.ofNat 27143801623, Int.negSucc 54719486543, Int.ofNat 55381402971, Int.negSucc 54873857159, Int.ofNat 52126024736, Int.negSucc 47243701127, Int.ofNat 41454860421, Int.negSucc 36250080000,
    Int.ofNat 32381407369, Int.negSucc 29478484166, Int.ofNat 26471863406, Int.negSucc 22458481773, Int.ofNat 17327351881, Int.negSucc 11791008438, Int.ofNat 6877970131, Int.negSucc 3343634681,
    Int.ofNat 1351109967, Int.negSucc 557257832, Int.ofNat 415153395, Int.negSucc 461351653, Int.ofNat 445662093, Int.negSucc 302692138, Int.ofNat 77119642, Int.ofNat 155438229,
    Int.negSucc 316405768, Int.ofNat 353460561, Int.negSucc 255996318, Int.ofNat 66464562, Int.ofNat 126508226, Int.negSucc 235048171, Int.ofNat 211500433, Int.negSucc 83574891,
    Int.negSucc 64329251, Int.ofNat 145846774, Int.negSucc 121801265, Int.ofNat 28458540, Int.ofNat 59695234, Int.negSucc 85544579, Int.ofNat 43958789, Int.ofNat 17521748,
    Int.negSucc 48184760, Int.ofNat 33558521, Int.ofNat 4484851, Int.negSucc 27980868, Int.ofNat 20444944, Int.ofNat 1983298, Int.negSucc 16786201, Int.ofNat 13233641,
    Int.ofNat 2580610, Int.negSucc 11656007, Int.ofNat 6587072, Int.ofNat 1734555, Int.negSucc 6609282, Int.ofNat 5747723, Int.ofNat 1428003, Int.negSucc 6408693,
    Int.ofNat 3106916, Int.ofNat 2764784, Int.negSucc 3997035, Int.ofNat 726185, Int.ofNat 2095312, Int.negSucc 1763143, Int.negSucc 24139, Int.ofNat 916250,
    Int.negSucc 595885, Int.negSucc 2555, Int.ofNat 246724, Int.negSucc 170903, Int.ofNat 32299, Int.ofNat 34721, Int.negSucc 36247, Int.ofNat 17155,
    Int.negSucc 3077, Int.negSucc 2109, Int.ofNat 2445, Int.negSucc 1485, Int.ofNat 680, Int.negSucc 257, Int.ofNat 83, Int.negSucc 23
],
  [
    Int.negSucc 14521802555, Int.ofNat 28988633974, Int.negSucc 28661317198, Int.ofNat 27706427753, Int.negSucc 25883526148, Int.ofNat 23285714810, Int.negSucc 20317380052, Int.ofNat 17442680777,
    Int.negSucc 14919454325, Int.ofNat 12704093418, Int.negSucc 10580298601, Int.ofNat 8385368449, Int.negSucc 6153329526, Int.ofNat 4095795093, Int.negSucc 2449158801, Int.ofNat 1336459521,
    Int.negSucc 707395659, Int.ofNat 402425508, Int.negSucc 241373195, Int.ofNat 107727163, Int.ofNat 37724121, Int.negSucc 174799516, Int.ofNat 261552354, Int.negSucc 268197559,
    Int.ofNat 188076178, Int.negSucc 51457609, Int.negSucc 91791499, Int.ofNat 183440445, Int.negSucc 187103857, Int.ofNat 108108519, Int.ofNat 10828009, Int.negSucc 103690686,
    Int.ofNat 125879853, Int.negSucc 74725989, Int.negSucc 9650238, Int.ofNat 68541393, Int.negSucc 71284159, Int.ofNat 26576230, Int.ofNat 25810479, Int.negSucc 45515320,
    Int.ofNat 27313620, Int.ofNat 6834640, Int.negSucc 27589560, Int.ofNat 19815844, Int.ofNat 2065594, Int.negSucc 16177138, Int.ofNat 13981751, Int.ofNat 380212,
    Int.negSucc 11316457, Int.ofNat 8718290, Int.ofNat 91267, Int.negSucc 6786302, Int.ofNat 7019633, Int.negSucc 25923, Int.negSucc 6084537, Int.ofNat 4592488,
    Int.ofNat 1263033, Int.negSucc 4408716, Int.ofNat 2156957, Int.ofNat 1580860, Int.negSucc 2366409, Int.ofNat 613453, Int.ofNat 856144, Int.negSucc 865354,
    Int.ofNat 189921, Int.ofNat 236076, Int.negSucc 237628, Int.ofNat 80277, Int.ofNat 24509, Int.negSucc 44255, Int.ofNat 25905, Int.negSucc 7237,
    Int.negSucc 1307, Int.ofNat 2866, Int.negSucc 1998, Int.ofNat 990, Int.negSucc 398, Int.ofNat 136, Int.negSucc 40, Int.ofNat 10
],
  [
    Int.ofNat 6333239956, Int.negSucc 12572797653, Int.ofNat 12261612655, Int.negSucc 11664810123, Int.ofNat 10755252906, Int.negSucc 9585710810, Int.ofNat 8287286464, Int.negSucc 6997782352,
    Int.ofNat 5808044551, Int.negSucc 4732104053, Int.ofNat 3746598535, Int.negSucc 2830784456, Int.ofNat 2001991825, Int.negSucc 1299659335, Int.ofNat 758635004, Int.negSucc 381414243,
    Int.ofNat 137197559, Int.ofNat 16775533, Int.negSucc 117589603, Int.ofNat 178213973, Int.negSucc 199713602, Int.ofNat 174202345, Int.negSucc 105868124, Int.ofNat 10400599,
    Int.ofNat 83401266, Int.negSucc 142523192, Int.ofNat 147030299, Int.negSucc 93857232, Int.ofNat 8839579, Int.ofNat 70002150, Int.negSucc 106294191, Int.ofNat 84628753,
    Int.negSucc 23943094, Int.negSucc 39989865, Int.ofNat 69361452, Int.negSucc 51644438, Int.ofNat 6620397, Int.ofNat 33891114, Int.negSucc 42611543, Int.ofNat 19684800,
    Int.ofNat 11151831, Int.negSucc 27286088, Int.ofNat 18864130, Int.ofNat 2761524, Int.negSucc 16469925, Int.ofNat 13920780, Int.negSucc 723295, Int.negSucc 10762075,
    Int.ofNat 10450036, Int.negSucc 1125559, Int.negSucc 7364643, Int.ofNat 7809739, Int.negSucc 735899, Int.negSucc 5367029, Int.ofNat 5252677, Int.negSucc 390007,
    Int.negSucc 4112938, Int.ofNat 3457617, Int.ofNat 647921, Int.negSucc 2713775, Int.ofNat 1365734, Int.ofNat 609800, Int.negSucc 1092525, Int.ofNat 440224,
    Int.ofNat 175684, Int.negSucc 296644, Int.ofNat 140862, Int.ofNat 3822, Int.negSucc 49269, Int.ofNat 35628, Int.negSucc 12857, Int.ofNat 274,
    Int.ofNat 3072, Int.negSucc 2525, Int.ofNat 1354, Int.negSucc 574, Int.ofNat 205, Int.negSucc 64, Int.ofNat 17, Int.negSucc 4
],
  [
    Int.negSucc 2376101517, Int.ofNat 4699590903, Int.negSucc 4538584771, Int.ofNat 4262782011, Int.negSucc 3878868571, Int.ofNat 3411301133, Int.negSucc 2902070423, Int.ofNat 2392078769,
    Int.negSucc 1912864502, Int.ofNat 1476316565, Int.negSucc 1087258481, Int.ofNat 744932670, Int.negSucc 456003369, Int.ofNat 224349204, Int.negSucc 54916969, Int.negSucc 57234836,
    Int.ofNat 118503027, Int.negSucc 138909279, Int.ofNat 126125107, Int.negSucc 86703172, Int.ofNat 30408945, Int.ofNat 32490339, Int.negSucc 84506592, Int.ofNat 112687122,
    Int.negSucc 105712953, Int.ofNat 65654544, Int.negSucc 6232203, Int.negSucc 51173138, Int.ofNat 81626558, Int.negSucc 75087167, Int.ofNat 34876168, Int.ofNat 16663615,
    Int.negSucc 51819485, Int.ofNat 54970098, Int.negSucc 25964018, Int.negSucc 12918629, Int.ofNat 36844688, Int.negSucc 33897662, Int.ofNat 8220663, Int.ofNat 17803749,
    Int.negSucc 26098923, Int.ofNat 14861207, Int.ofNat 5927306, Int.negSucc 18231582, Int.ofNat 13370169, Int.ofNat 224567, Int.negSucc 11072535, Int.ofNat 11461895,
    Int.negSucc 1797120, Int.negSucc 8018138, Int.ofNat 8311462, Int.negSucc 798845, Int.negSucc 4642114, Int.ofNat 5169250, Int.negSucc 1839399, Int.negSucc 3242266,
    Int.ofNat 4420636, Int.negSucc 563665, Int.negSucc 2737172, Int.ofNat 2138246, Int.ofNat 182606, Int.negSucc 1239359, Int.ofNat 729207, Int.ofNat 60693,
    Int.negSucc 339062, Int.ofNat 210996, Int.negSucc 28285, Int.negSucc 49963, Int.ofNat 45832, Int.negSucc 19975, Int.ofNat 2762, Int.ofNat 3001,
    Int.negSucc 3058, Int.ofNat 1780, Int.negSucc 796, Int.ofNat 296, Int.negSucc 95, Int.ofNat 27, Int.negSucc 6, Int.ofNat 1
]
]

private def st_LHB_bxc3_p6 : List (List Int) := [
  [
    Int.ofNat 729715127, Int.negSucc 1437853804, Int.ofNat 1372062257, Int.negSucc 1265690909, Int.ofNat 1123248933, Int.negSucc 956387085, Int.ofNat 777432324, Int.negSucc 600689564,
    Int.ofNat 436064671, Int.negSucc 290652397, Int.ofNat 168215500, Int.negSucc 70501252, Int.negSucc 298288, Int.ofNat 45187718, Int.negSucc 63729950, Int.ofNat 61221435,
    Int.negSucc 40222079, Int.ofNat 9359176, Int.ofNat 26444085, Int.negSucc 57574193, Int.ofNat 77686244, Int.negSucc 80620924, Int.ofNat 63527451, Int.negSucc 31109566,
    Int.negSucc 10161592, Int.ofNat 45118214, Int.negSucc 63740265, Int.ofNat 57608450, Int.negSucc 29362266, Int.negSucc 7764550, Int.ofNat 38946590, Int.negSucc 47528817,
    Int.ofNat 32271540, Int.negSucc 2292733, Int.negSucc 25728139, Int.ofNat 34060553, Int.negSucc 21816639, Int.negSucc 2183607, Int.ofNat 21663846, Int.negSucc 22631172,
    Int.ofNat 8744579, Int.ofNat 8807723, Int.negSucc 17992104, Int.ofNat 11351054, Int.ofNat 2553974, Int.negSucc 11226377, Int.ofNat 10541203, Int.negSucc 1667564,
    Int.negSucc 8302085, Int.ofNat 8572872, Int.negSucc 578499, Int.negSucc 4129526, Int.ofNat 4659406, Int.negSucc 2881148, Int.negSucc 2069514, Int.ofNat 4959822,
    Int.negSucc 1864267, Int.negSucc 2445012, Int.ofNat 2837331, Int.negSucc 387413, Int.negSucc 1280244, Int.ofNat 1030772, Int.negSucc 106783, Int.negSucc 356753,
    Int.ofNat 285941, Int.negSucc 71843, Int.negSucc 44960, Int.ofNat 55758, Int.negSucc 28505, Int.ofNat 6289, Int.ofNat 2552, Int.negSucc 3562,
    Int.ofNat 2268, Int.negSucc 1068, Int.ofNat 414, Int.negSucc 138, Int.ofNat 40, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0
],
  [
    Int.negSucc 162835682, Int.ofNat 319368860, Int.negSucc 298442223, Int.ofNat 266968169, Int.negSucc 225171284, Int.ofNat 179436770, Int.negSucc 131605506, Int.ofNat 88443782,
    Int.negSucc 50822026, Int.ofNat 23381487, Int.negSucc 4926859, Int.negSucc 2471354, Int.ofNat 1374241, Int.ofNat 7683473, Int.negSucc 21404720, Int.ofNat 36532579,
    Int.negSucc 50108797, Int.ofNat 57240453, Int.negSucc 57210140, Int.ofNat 46189626, Int.negSucc 27699934, Int.ofNat 2366502, Int.ofNat 22290306, Int.negSucc 40933348,
    Int.ofNat 47842108, Int.negSucc 39162516, Int.ofNat 19351146, Int.ofNat 7356518, Int.negSucc 28344366, Int.ofNat 36611074, Int.negSucc 28583100, Int.ofNat 7142975,
    Int.ofNat 14364011, Int.negSucc 27372964, Int.ofNat 23721566, Int.negSucc 6532100, Int.negSucc 11360754, Int.ofNat 21559681, Int.negSucc 16251386, Int.ofNat 507791,
    Int.ofNat 12252600, Int.negSucc 16360134, Int.ofNat 8189373, Int.ofNat 5748806, Int.negSucc 11796950, Int.ofNat 8912842, Int.negSucc 917490, Int.negSucc 8293042,
    Int.ofNat 8572931, Int.negSucc 452589, Int.negSucc 3882835, Int.ofNat 4131223, Int.negSucc 3489947, Int.negSucc 924939, Int.ofNat 5130529, Int.negSucc 3063201,
    Int.negSucc 1926456, Int.ofNat 3395672, Int.negSucc 1034322, Int.negSucc 1211717, Int.ofNat 1317187, Int.negSucc 315951, Int.negSucc 345041, Int.ofNat 359915,
    Int.negSucc 125359, Int.negSucc 33376, Int.ofNat 64514, Int.negSucc 38165, Int.ofNat 10905, Int.ofNat 1630, Int.negSucc 3990, Int.ofNat 2806,
    Int.negSucc 1394, Int.ofNat 561, Int.negSucc 192, Int.ofNat 58, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 40287938, Int.negSucc 79186251, Int.ofNat 75002132, Int.negSucc 68809067, Int.ofNat 61071453, Int.negSucc 53362924, Int.ofNat 45949705, Int.negSucc 40743507,
    Int.ofNat 36851689, Int.negSucc 36071973, Int.ofNat 35871068, Int.negSucc 37953411, Int.ofNat 38407572, Int.negSucc 39100908, Int.ofNat 35682433, Int.negSucc 30461098,
    Int.ofNat 20279924, Int.negSucc 8007328, Int.negSucc 6517973, Int.ofNat 20427593, Int.negSucc 30379998, Int.ofNat 35354758, Int.negSucc 30946837, Int.ofNat 20491656,
    Int.negSucc 3049800, Int.negSucc 14049249, Int.ofNat 26819534, Int.negSucc 30668315, Int.ofNat 22216822, Int.negSucc 7226181, Int.negSucc 11353202, Int.ofNat 22875018,
    Int.negSucc 23113536, Int.ofNat 13235265, Int.ofNat 3911590, Int.negSucc 15743707, Int.ofNat 18232349, Int.negSucc 10477598, Int.negSucc 4016001, Int.ofNat 12591458,
    Int.negSucc 12585484, Int.ofNat 5018095, Int.ofNat 6560802, Int.negSucc 10551161, Int.ofNat 6314453, Int.ofNat 274810, Int.negSucc 7173162, Int.ofNat 7738230,
    Int.negSucc 578513, Int.negSucc 3882834, Int.ofNat 3913635, Int.negSucc 3752085, Int.negSucc 105027, Int.ofNat 5088735, Int.negSucc 4009814, Int.negSucc 1327301,
    Int.ofNat 3787259, Int.negSucc 1678104, Int.negSucc 1055119, Int.ofNat 1565545, Int.negSucc 548707, Int.negSucc 304464, Int.ofNat 427374, Int.negSucc 185890,
    Int.negSucc 15175, Int.ofNat 71294, Int.negSucc 48516, Int.ofNat 16551, Int.ofNat 172, Int.negSucc 4289, Int.ofNat 3375, Int.negSucc 1770,
    Int.ofNat 740, Int.negSucc 262, Int.ofNat 81, Int.negSucc 22, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 21161921, Int.ofNat 41249165, Int.negSucc 40998600, Int.ofNat 38739075, Int.negSucc 37495244, Int.ofNat 34560064, Int.negSucc 32777451, Int.ofNat 29539707,
    Int.negSucc 27198816, Int.ofNat 23410575, Int.negSucc 19796335, Int.ofNat 14761630, Int.negSucc 9080455, Int.ofNat 2597228, Int.ofNat 4795954, Int.negSucc 11286443,
    Int.ofNat 17881506, Int.negSucc 21020655, Int.ofNat 22682795, Int.negSucc 19069077, Int.ofNat 13149050, Int.negSucc 3381045, Int.negSucc 6921728, Int.ofNat 15505575,
    Int.negSucc 20840262, Int.ofNat 18845992, Int.negSucc 12436146, Int.ofNat 467785, Int.ofNat 10743184, Int.negSucc 17795798, Int.ofNat 18274264, Int.negSucc 9561267,
    Int.negSucc 1674668, Int.ofNat 12763503, Int.negSucc 16939029, Int.ofNat 11389662, Int.negSucc 1656732, Int.negSucc 9629102, Int.ofNat 14105832, Int.negSucc 9177254,
    Int.ofNat 870898, Int.ofNat 8386619, Int.negSucc 11125872, Int.ofNat 5108548, Int.ofNat 1667018, Int.negSucc 6821799, Int.ofNat 7793434, Int.negSucc 1198255,
    Int.negSucc 4129561, Int.ofNat 4131227, Int.negSucc 3752086, Int.ofNat 191362, Int.ofNat 5010838, Int.negSucc 4608702, Int.negSucc 810242, Int.ofNat 4025046,
    Int.negSucc 2239674, Int.negSucc 852027, Int.ofNat 1761927, Int.negSucc 782555, Int.negSucc 241153, Int.ofNat 484115, Int.negSucc 249417, Int.ofNat 8685,
    Int.ofNat 75566, Int.negSucc 59023, Int.ofNat 23042, Int.negSucc 1830, Int.negSucc 4418, Int.ofNat 3951, Int.negSucc 2191, Int.ofNat 950,
    Int.negSucc 346, Int.ofNat 109, Int.negSucc 30, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2181686, Int.negSucc 3804497, Int.ofNat 3414797, Int.negSucc 1893940, Int.ofNat 728152, Int.ofNat 1618087, Int.negSucc 3272741, Int.ofNat 6191621,
    Int.negSucc 7965192, Int.ofNat 11042427, Int.negSucc 12407067, Int.ofNat 14899637, Int.negSucc 15044783, Int.ofNat 15787045, Int.negSucc 13735607, Int.ofNat 11508013,
    Int.negSucc 6802952, Int.ofNat 1414256, Int.ofNat 4710171, Int.negSucc 11095362, Int.ofNat 15097250, Int.negSucc 17992497, Int.ofNat 15784723, Int.negSucc 11579628,
    Int.ofNat 3134289, Int.ofNat 5744890, Int.negSucc 13187911, Int.ofNat 17681727, Int.negSucc 15125088, Int.ofNat 9074615, Int.ofNat 1531548, Int.negSucc 10684742,
    Int.ofNat 14838008, Int.negSucc 13737616, Int.ofNat 4928931, Int.ofNat 4263678, Int.negSucc 11041671, Int.ofNat 12403494, Int.negSucc 5487632, Int.negSucc 2203382,
    Int.ofNat 8263520, Int.negSucc 9616828, Int.ofNat 3328044, Int.ofNat 2932552, Int.negSucc 6305221, Int.ofNat 6737923, Int.negSucc 1025391, Int.negSucc 4409988,
    Int.ofNat 4659438, Int.negSucc 3489951, Int.negSucc 105027, Int.ofNat 5010838, Int.negSucc 4812783, Int.negSucc 512682, Int.ofNat 4144281, Int.negSucc 2652774,
    Int.negSucc 654361, Int.ofNat 1902276, Int.negSucc 994032, Int.negSucc 165931, Int.ofNat 527963, Int.negSucc 311373, Int.ofNat 36294, Int.ofNat 77191,
    Int.negSucc 69130, Int.ofNat 30083, Int.negSucc 4322, Int.negSucc 4351, Int.ofNat 4509, Int.negSucc 2643, Int.ofNat 1188, Int.negSucc 445,
    Int.ofNat 144, Int.negSucc 41, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2909346, Int.negSucc 5262645, Int.ofNat 5955504, Int.negSucc 5528589, Int.ofNat 6243823, Int.negSucc 5831173, Int.ofNat 6339209, Int.negSucc 5752440,
    Int.ofNat 5738614, Int.negSucc 4768506, Int.ofNat 3906170, Int.negSucc 2421396, Int.ofNat 542413, Int.ofNat 1323357, Int.negSucc 3931299, Int.ofNat 5545053,
    Int.negSucc 7857353, Int.ofNat 8061835, Int.negSucc 8474214, Int.ofNat 6206662, Int.negSucc 3608340, Int.negSucc 719656, Int.ofNat 5220641, Int.negSucc 8657974,
    Int.ofNat 11204204, Int.negSucc 9794258, Int.ofNat 6827288, Int.negSucc 416878, Int.negSucc 5986011, Int.ofNat 10746192, Int.negSucc 12726133, Int.ofNat 8853636,
    Int.negSucc 2680265, Int.negSucc 5541882, Int.ofNat 11398857, Int.negSucc 11449620, Int.ofNat 7469366, Int.ofNat 992002, Int.negSucc 8219313, Int.ofNat 10248143,
    Int.negSucc 7972475, Int.ofNat 580234, Int.ofNat 6299597, Int.negSucc 7987623, Int.ofNat 6038664, Int.negSucc 269747, Int.negSucc 5699479, Int.ofNat 5887295,
    Int.negSucc 2881145, Int.negSucc 924940, Int.ofNat 5088735, Int.negSucc 4608702, Int.negSucc 512682, Int.ofNat 4179361, Int.negSucc 2871072, Int.negSucc 511851,
    Int.ofNat 1990015, Int.negSucc 1161902, Int.negSucc 92327, Int.ofNat 558864, Int.negSucc 367203, Int.ofNat 64988, Int.ofNat 76476, Int.negSucc 78332,
    Int.ofNat 37290, Int.negSucc 7175, Int.negSucc 4088, Int.ofNat 5023, Int.negSucc 3112, Int.ofNat 1449, Int.negSucc 558, Int.ofNat 185,
    Int.negSucc 54, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1675805, Int.negSucc 3818537, Int.ofNat 3647885, Int.negSucc 4442524, Int.ofNat 4523306, Int.negSucc 5648030, Int.ofNat 5902731, Int.negSucc 7280201,
    Int.ofNat 7554709, Int.negSucc 8955063, Int.ofNat 8973027, Int.negSucc 9954266, Int.ofNat 9315291, Int.negSucc 9252759, Int.ofNat 7552651, Int.negSucc 5874016,
    Int.ofNat 3025927, Int.ofNat 276810, Int.negSucc 3574961, Int.ofNat 7347644, Int.negSucc 9393142, Int.ofNat 11298135, Int.negSucc 10127800, Int.ofNat 8045614,
    Int.negSucc 3438071, Int.negSucc 1937413, Int.ofNat 6707966, Int.negSucc 10741428, Int.ofNat 10652759, Int.negSucc 8537442, Int.ofNat 2808233, Int.ofNat 3670341,
    Int.negSucc 8256324, Int.ofNat 10671586, Int.negSucc 7520017, Int.ofNat 2132813, Int.ofNat 4025977, Int.negSucc 8797775, Int.ofNat 7818700, Int.negSucc 4050310,
    Int.negSucc 1747483, Int.ofNat 6917708, Int.negSucc 6567739, Int.ofNat 3345468, Int.ofNat 1306073, Int.negSucc 6014577, Int.ofNat 5286034, Int.negSucc 1444737,
    Int.negSucc 2069539, Int.ofNat 5130532, Int.negSucc 4009814, Int.negSucc 810242, Int.ofNat 4144281, Int.negSucc 2871072, Int.negSucc 460057, Int.ofNat 2031546,
    Int.negSucc 1269587, Int.negSucc 33937, Int.ofNat 578392, Int.negSucc 412853, Int.ofNat 91706, Int.ofNat 74119, Int.negSucc 86221, Int.ofNat 44226,
    Int.negSucc 10204, Int.negSucc 3656, Int.ofNat 5474, Int.negSucc 3579, Int.ofNat 1723, Int.negSucc 682, Int.ofNat 231, Int.negSucc 69,
    Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 867862, Int.ofNat 1366396, Int.negSucc 1667857, Int.ofNat 1247263, Int.negSucc 1439024, Int.ofNat 964147, Int.negSucc 975292, Int.ofNat 431150,
    Int.negSucc 168390, Int.negSucc 454366, Int.ofNat 1072768, Int.negSucc 1739117, Int.ofNat 2705287, Int.negSucc 3272791, Int.ofNat 4372294, Int.negSucc 4533241,
    Int.ofNat 5258221, Int.negSucc 4579675, Int.ofNat 4235524, Int.negSucc 2436286, Int.ofNat 621846, Int.ofNat 1891443, Int.negSucc 4528622, Int.ofNat 6270676,
    Int.negSucc 7746461, Int.ofNat 6799949, Int.negSucc 5087690, Int.ofNat 1217140, Int.ofNat 3035783, Int.negSucc 6611087, Int.ofNat 9073965, Int.negSucc 7915488,
    Int.ofNat 4867418, Int.ofNat 527359, Int.negSucc 5908442, Int.ofNat 8501279, Int.negSucc 8458101, Int.ofNat 4114890, Int.ofNat 1757182, Int.negSucc 6232244,
    Int.ofNat 8299048, Int.negSucc 5510734, Int.ofNat 167711, Int.ofNat 4333594, Int.negSucc 6818487, Int.ofNat 4888774, Int.ofNat 74895, Int.negSucc 3735585,
    Int.ofNat 4959835, Int.negSucc 3063202, Int.negSucc 1327301, Int.ofNat 4025046, Int.negSucc 2652774, Int.negSucc 511851, Int.ofNat 2031546, Int.negSucc 1306663,
    Int.negSucc 1701, Int.ofNat 588815, Int.negSucc 445111, Int.ofNat 113422, Int.ofNat 71071, Int.negSucc 92521, Int.ofNat 50440, Int.negSucc 13174,
    Int.negSucc 3110, Int.ofNat 5849, Int.negSucc 4025, Int.ofNat 2000, Int.negSucc 811, Int.ofNat 282, Int.negSucc 86, Int.ofNat 23,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc3_p7 : List (List Int) := [
  [
    Int.negSucc 1438864, Int.ofNat 3298287, Int.negSucc 3119153, Int.ofNat 3790149, Int.negSucc 3821466, Int.ofNat 4719349, Int.negSucc 4900291, Int.ofNat 5939897,
    Int.negSucc 6157620, Int.ofNat 7151790, Int.negSucc 7217115, Int.ofNat 7847860, Int.negSucc 7496090, Int.ofNat 7344720, Int.negSucc 6306287, Int.ofNat 5007539,
    Int.negSucc 3189942, Int.ofNat 743020, Int.ofNat 1502391, Int.negSucc 4373854, Int.ofNat 6090163, Int.negSucc 7882698, Int.ofNat 7813688, Int.negSucc 6975756,
    Int.ofNat 4575933, Int.negSucc 1048347, Int.negSucc 2344018, Int.ofNat 6016318, Int.negSucc 7424098, Int.ofNat 7541269, Int.negSucc 5125326, Int.ofNat 1022602,
    Int.ofNat 2849754, Int.negSucc 6491836, Int.ofNat 6948499, Int.negSucc 5090898, Int.ofNat 1419375, Int.ofNat 3402502, Int.negSucc 5649155, Int.ofNat 5750585,
    Int.negSucc 3122857, Int.negSucc 1556509, Int.ofNat 4269460, Int.negSucc 4910502, Int.ofNat 3051762, Int.ofNat 1383362, Int.negSucc 3839949, Int.ofNat 3759724,
    Int.negSucc 1864257, Int.negSucc 1926457, Int.ofNat 3787260, Int.negSucc 2239674, Int.negSucc 654361, Int.ofNat 1990015, Int.negSucc 1269587, Int.negSucc 1701,
    Int.ofNat 592043, Int.negSucc 461790, Int.ofNat 127588, Int.ofNat 68334, Int.negSucc 97075, Int.ofNat 55517, Int.negSucc 15833, Int.negSucc 2524,
    Int.ofNat 6144, Int.negSucc 4430, Int.ofNat 2266, Int.negSucc 941, Int.ofNat 333, Int.negSucc 103, Int.ofNat 28, Int.negSucc 7,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 527511, Int.negSucc 921022, Int.ofNat 1008335, Int.negSucc 842098, Int.ofNat 854612, Int.negSucc 659049, Int.ofNat 554880, Int.negSucc 324902,
    Int.ofNat 54429, Int.ofNat 215343, Int.negSucc 689750, Int.ofNat 988046, Int.negSucc 1650913, Int.ofNat 1920460, Int.negSucc 2643453, Int.ofNat 2748816,
    Int.negSucc 3245148, Int.ofNat 2975483, Int.negSucc 2847148, Int.ofNat 2019828, Int.negSucc 992556, Int.negSucc 305496, Int.ofNat 1976996, Int.negSucc 3137886,
    Int.ofNat 4414521, Int.negSucc 4431291, Int.ofNat 3976071, Int.negSucc 2298828, Int.negSucc 99301, Int.ofNat 2424515, Int.negSucc 4726535, Int.ofNat 5281029,
    Int.negSucc 4629868, Int.ofNat 2268850, Int.ofNat 1144237, Int.negSucc 3841048, Int.ofNat 5603950, Int.negSucc 4838623, Int.ofNat 2047388, Int.ofNat 1291322,
    Int.negSucc 4423877, Int.ofNat 5107792, Int.negSucc 3222036, Int.ofNat 158362, Int.ofNat 3182557, Int.negSucc 4479456, Int.ofNat 2897051, Int.negSucc 181695,
    Int.negSucc 2445027, Int.ofNat 3395674, Int.negSucc 1678104, Int.negSucc 852027, Int.ofNat 1902276, Int.negSucc 1161902, Int.negSucc 33937, Int.ofNat 588815,
    Int.negSucc 461790, Int.ofNat 132508, Int.ofNat 66732, Int.negSucc 99817, Int.ofNat 59109, Int.negSucc 17938, Int.negSucc 1984, Int.ofNat 6361,
    Int.negSucc 4778, Int.ofNat 2508, Int.negSucc 1064, Int.ofNat 385, Int.negSucc 122, Int.ofNat 34, Int.negSucc 8, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 961897, Int.negSucc 2243396, Int.ofNat 2123309, Int.negSucc 2640152, Int.ofNat 2706895, Int.negSucc 3395981, Int.ofNat 3615802, Int.negSucc 4408529,
    Int.ofNat 4709003, Int.negSucc 5464912, Int.ofNat 5713561, Int.negSucc 6200588, Int.ofNat 6197447, Int.negSucc 6111738, Int.ofNat 5625895, Int.negSucc 4692800,
    Int.ofNat 3574760, Int.negSucc 1753653, Int.ofNat 121070, Int.ofNat 2145785, Int.negSucc 3744762, Int.ofNat 5446602, Int.negSucc 6109155, Int.ofNat 6053173,
    Int.negSucc 5052167, Int.ofNat 2827065, Int.negSucc 462635, Int.negSucc 2612182, Int.ofNat 4635600, Int.negSucc 5897520, Int.ofNat 5586610, Int.negSucc 3474429,
    Int.ofNat 842108, Int.ofNat 2587459, Int.negSucc 4688640, Int.ofNat 5200862, Int.negSucc 4072356, Int.ofNat 856890, Int.ofNat 2012913, Int.negSucc 4170227,
    Int.ofNat 4518558, Int.negSucc 2239828, Int.negSucc 421324, Int.ofNat 2844609, Int.negSucc 3861387, Int.ofNat 2001674, Int.ofNat 331121, Int.negSucc 2178072,
    Int.ofNat 2837332, Int.negSucc 1034322, Int.negSucc 1055119, Int.ofNat 1761927, Int.negSucc 994032, Int.negSucc 92327, Int.ofNat 578392, Int.negSucc 445111,
    Int.ofNat 127588, Int.ofNat 66732, Int.negSucc 100732, Int.ofNat 60969, Int.negSucc 19289, Int.negSucc 1570, Int.ofNat 6506, Int.negSucc 5052,
    Int.ofNat 2713, Int.negSucc 1173, Int.ofNat 432, Int.negSucc 139, Int.ofNat 40, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 743822, Int.ofNat 1535492, Int.negSucc 1523127, Int.ofNat 1613044, Int.negSucc 1615783, Int.ofNat 1739034, Int.negSucc 1721321, Int.ofNat 1849413,
    Int.negSucc 1759290, Int.ofNat 1840105, Int.negSucc 1614646, Int.ofNat 1577003, Int.negSucc 1163650, Int.ofNat 941430, Int.negSucc 342130, Int.negSucc 74860,
    Int.ofNat 745274, Int.negSucc 1247186, Int.ofNat 1730121, Int.negSucc 2062461, Int.ofNat 2028639, Int.negSucc 1890550, Int.ofNat 1173508, Int.negSucc 474726,
    Int.negSucc 625167, Int.ofNat 1497579, Int.negSucc 2166654, Int.ofNat 2437961, Int.negSucc 1921560, Int.ofNat 1122963, Int.ofNat 303617, Int.negSucc 1529356,
    Int.ofNat 2361584, Int.negSucc 2561282, Int.ofNat 1628889, Int.negSucc 322826, Int.negSucc 1289476, Int.ofNat 2439028, Int.negSucc 2376960, Int.ofNat 1550030,
    Int.ofNat 156551, Int.negSucc 1788363, Int.ofNat 2296207, Int.negSucc 1882938, Int.ofNat 391923, Int.ofNat 1415832, Int.negSucc 2015601, Int.ofNat 1633063,
    Int.negSucc 387404, Int.negSucc 1211718, Int.ofNat 1565545, Int.negSucc 782555, Int.negSucc 165931, Int.ofNat 558864, Int.negSucc 412853, Int.ofNat 113422,
    Int.ofNat 68334, Int.negSucc 99817, Int.ofNat 60969, Int.negSucc 19755, Int.negSucc 1345, Int.ofNat 6589, Int.negSucc 5241, Int.ofNat 2869,
    Int.negSucc 1263, Int.ofNat 473, Int.negSucc 155, Int.ofNat 45, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 238715, Int.ofNat 642449, Int.negSucc 596893, Int.ofNat 876552, Int.negSucc 951380, Int.ofNat 1332906, Int.negSucc 1521262, Int.ofNat 1972547,
    Int.negSucc 2248393, Int.ofNat 2701722, Int.negSucc 3003531, Int.ofNat 3341539, Int.negSucc 3559062, Int.ofNat 3617805, Int.negSucc 3598111, Int.ofNat 3209296,
    Int.negSucc 2804459, Int.ofNat 1894113, Int.negSucc 1063706, Int.negSucc 209698, Int.ofNat 1270095, Int.negSucc 2426888, Int.ofNat 3235042, Int.negSucc 3594579,
    Int.ofNat 3564161, Int.negSucc 2686886, Int.ofNat 1598420, Int.ofNat 130446, Int.negSucc 1654464, Int.ofNat 2914466, Int.negSucc 3569773, Int.ofNat 3077883,
    Int.negSucc 2042265, Int.ofNat 128828, Int.ofNat 1665059, Int.negSucc 2844488, Int.ofNat 3253149, Int.negSucc 2149385, Int.ofNat 517534, Int.ofNat 1326803,
    Int.negSucc 2692713, Int.ofNat 2510602, Int.negSucc 1441231, Int.negSucc 256379, Int.ofNat 1896116, Int.negSucc 2061344, Int.ofNat 1309246, Int.negSucc 15279,
    Int.negSucc 1280250, Int.ofNat 1317188, Int.negSucc 548707, Int.negSucc 241153, Int.ofNat 527963, Int.negSucc 367203, Int.ofNat 91706, Int.ofNat 71071,
    Int.negSucc 97075, Int.ofNat 59109, Int.negSucc 19289, Int.negSucc 1345, Int.ofNat 6615, Int.negSucc 5338, Int.ofNat 2966, Int.negSucc 1326,
    Int.ofNat 504, Int.negSucc 168, Int.ofNat 49, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 597958, Int.negSucc 1308908, Int.ofNat 1280536, Int.negSucc 1478356, Int.ofNat 1523935, Int.negSucc 1793405, Int.ofNat 1889026, Int.negSucc 2195313,
    Int.ofNat 2297254, Int.negSucc 2573659, Int.ofNat 2613052, Int.negSucc 2756954, Int.ofNat 2644911, Int.negSucc 2533578, Int.ofNat 2188804, Int.negSucc 1729813,
    Int.ofNat 1135345, Int.negSucc 352487, Int.negSucc 374082, Int.ofNat 1256643, Int.negSucc 1834089, Int.ofNat 2398238, Int.negSucc 2475755, Int.ofNat 2305976,
    Int.negSucc 1714938, Int.ofNat 768267, Int.ofNat 201424, Int.negSucc 1325157, Int.ofNat 1947524, Int.negSucc 2278866, Int.ofNat 1948085, Int.negSucc 1064918,
    Int.ofNat 38539, Int.ofNat 1186978, Int.negSucc 1802524, Int.ofNat 1889012, Int.negSucc 1345916, Int.ofNat 134491, Int.ofNat 836519, Int.negSucc 1587821,
    Int.ofNat 1599915, Int.negSucc 721615, Int.negSucc 195883, Int.ofNat 1090720, Int.negSucc 1400100, Int.ofNat 659543, Int.ofNat 95680, Int.negSucc 784053,
    Int.ofNat 1030769, Int.negSucc 315950, Int.negSucc 304464, Int.ofNat 484115, Int.negSucc 311373, Int.ofNat 64988, Int.ofNat 74119, Int.negSucc 92521,
    Int.ofNat 55517, Int.negSucc 17938, Int.negSucc 1570, Int.ofNat 6589, Int.negSucc 5338, Int.ofNat 2999, Int.negSucc 1359, Int.ofNat 524,
    Int.negSucc 177, Int.ofNat 53, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 291882, Int.ofNat 562925, Int.negSucc 564321, Int.ofNat 526212, Int.negSucc 501540, Int.ofNat 444407, Int.negSucc 383388, Int.ofNat 303313,
    Int.negSucc 194948, Int.ofNat 89453, Int.ofNat 71598, Int.negSucc 197443, Int.ofNat 400410, Int.negSucc 525945, Int.ofNat 731753, Int.negSucc 814654,
    Int.ofNat 950378, Int.negSucc 931482, Int.ofNat 906537, Int.negSucc 736946, Int.ofNat 494827, Int.negSucc 187304, Int.negSucc 216759, Int.ofNat 539605,
    Int.negSucc 893925, Int.ofNat 1019485, Int.negSucc 1040411, Int.ofNat 810850, Int.negSucc 390483, Int.negSucc 87007, Int.ofNat 646906, Int.negSucc 960646,
    Int.ofNat 1088232, Int.negSucc 869757, Int.ofNat 344487, Int.ofNat 223819, Int.negSucc 807537, Int.ofNat 1033822, Int.negSucc 867644, Int.ofNat 413778,
    Int.ofNat 287241, Int.negSucc 778472, Int.ofNat 897435, Int.negSucc 650450, Int.ofNat 21940, Int.ofNat 532440, Int.negSucc 722845, Int.ofNat 582838,
    Int.negSucc 106778, Int.negSucc 345042, Int.ofNat 427374, Int.negSucc 249417, Int.ofNat 36294, Int.ofNat 76476, Int.negSucc 86221, Int.ofNat 50440,
    Int.negSucc 15833, Int.negSucc 1984, Int.ofNat 6506, Int.negSucc 5241, Int.ofNat 2966, Int.negSucc 1359, Int.ofNat 531, Int.negSucc 182,
    Int.ofNat 55, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 66113, Int.ofNat 200876, Int.negSucc 190434, Int.ofNat 316007, Int.negSucc 363069, Int.ofNat 540474, Int.negSucc 640245, Int.ofNat 855089,
    Int.negSucc 993090, Int.ofNat 1213800, Int.negSucc 1358467, Int.ofNat 1529718, Int.negSucc 1627538, Int.ofNat 1672312, Int.negSucc 1653284, Int.ofNat 1493748,
    Int.negSucc 1296309, Int.ofNat 900068, Int.negSucc 517891, Int.negSucc 41060, Int.ofNat 508401, Int.negSucc 1016443, Int.ofNat 1355986, Int.negSucc 1521562,
    Int.ofNat 1499070, Int.negSucc 1145196, Int.ofNat 697240, Int.ofNat 6905, Int.negSucc 611877, Int.ofNat 1130382, Int.negSucc 1391031, Int.ofNat 1221580,
    Int.negSucc 845332, Int.ofNat 116200, Int.ofNat 551953, Int.negSucc 1024979, Int.ofNat 1218178, Int.negSucc 841070, Int.ofNat 292401, Int.ofNat 393327,
    Int.negSucc 924025, Int.ofNat 901345, Int.negSucc 602038, Int.ofNat 16359, Int.ofNat 591700, Int.negSucc 668288, Int.ofNat 508930, Int.negSucc 108008,
    Int.negSucc 356754, Int.ofNat 359915, Int.negSucc 185890, Int.ofNat 8685, Int.ofNat 77191, Int.negSucc 78332, Int.ofNat 44226, Int.negSucc 13174,
    Int.negSucc 2524, Int.ofNat 6361, Int.negSucc 5052, Int.ofNat 2869, Int.negSucc 1326, Int.ofNat 524, Int.negSucc 182, Int.ofNat 56,
    Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc3_p8 : List (List Int) := [
  [
    Int.ofNat 168683, Int.negSucc 374258, Int.ofNat 368700, Int.negSucc 436898, Int.ofNat 459475, Int.negSucc 554734, Int.ofNat 597932, Int.negSucc 708849,
    Int.ofNat 758288, Int.negSucc 862540, Int.ofNat 894644, Int.negSucc 957142, Int.ofNat 940193, Int.negSucc 917800, Int.ofNat 820607, Int.negSucc 678558,
    Int.ofNat 489414, Int.negSucc 230143, Int.negSucc 18487, Int.ofNat 325810, Int.negSucc 544326, Int.ofNat 762322, Int.negSucc 829994, Int.ofNat 812981,
    Int.negSucc 656870, Int.ofNat 370340, Int.negSucc 59643, Int.negSucc 322812, Int.ofNat 566243, Int.negSucc 729625, Int.ofNat 687166, Int.negSucc 453835,
    Int.ofNat 149856, Int.ofNat 256482, Int.negSucc 505836, Int.ofNat 609821, Int.negSucc 515859, Int.ofNat 176827, Int.ofNat 132259, Int.negSucc 427068,
    Int.ofNat 519527, Int.negSucc 321277, Int.ofNat 72041, Int.ofNat 237217, Int.negSucc 413016, Int.ofNat 260703, Int.negSucc 82861, Int.negSucc 144753,
    Int.ofNat 285938, Int.negSucc 125359, Int.negSucc 15175, Int.ofNat 75566, Int.negSucc 69130, Int.ofNat 37290, Int.negSucc 10204, Int.negSucc 3110,
    Int.ofNat 6144, Int.negSucc 4778, Int.ofNat 2713, Int.negSucc 1263, Int.ofNat 504, Int.negSucc 177, Int.ofNat 55, Int.negSucc 15,
    Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 99811, Int.ofNat 196529, Int.negSucc 196403, Int.ofNat 190532, Int.negSucc 185275, Int.ofNat 175678, Int.negSucc 162068, Int.ofNat 146732,
    Int.negSucc 120892, Int.ofNat 97537, Int.negSucc 56502, Int.ofNat 24177, Int.ofNat 31285, Int.negSucc 69727, Int.ofNat 131459, Int.negSucc 166777,
    Int.ofNat 216717, Int.negSucc 232881, Int.ofNat 245738, Int.negSucc 225213, Int.ofNat 180602, Int.negSucc 117284, Int.ofNat 20405, Int.ofNat 64812,
    Int.negSucc 167336, Int.ofNat 224015, Int.negSucc 258007, Int.ofNat 234606, Int.negSucc 155843, Int.ofNat 53626, Int.ofNat 85972, Int.negSucc 184137,
    Int.ofNat 248531, Int.negSucc 237560, Int.ofNat 142807, Int.negSucc 21194, Int.negSucc 128563, Int.ofNat 218083, Int.negSucc 221856, Int.ofNat 154298,
    Int.negSucc 3916, Int.negSucc 128970, Int.ofNat 195203, Int.negSucc 184610, Int.ofNat 66541, Int.ofNat 67836, Int.negSucc 141134, Int.ofNat 152364,
    Int.negSucc 71840, Int.negSucc 33376, Int.ofNat 71294, Int.negSucc 59023, Int.ofNat 30083, Int.negSucc 7175, Int.negSucc 3656, Int.ofNat 5849,
    Int.negSucc 4430, Int.ofNat 2508, Int.negSucc 1173, Int.ofNat 473, Int.negSucc 168, Int.ofNat 53, Int.negSucc 15, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 16870, Int.negSucc 16489, Int.ofNat 18052, Int.ofNat 14557, Int.negSucc 28912, Int.ofNat 75977, Int.negSucc 105779, Int.ofNat 164338,
    Int.negSucc 206816, Int.ofNat 269635, Int.negSucc 317462, Int.ofNat 370943, Int.negSucc 410382, Int.ofNat 434452, Int.negSucc 445968, Int.ofNat 418678,
    Int.negSucc 382708, Int.ofNat 291672, Int.negSucc 200877, Int.ofNat 59582, Int.ofNat 66146, Int.negSucc 207249, Int.ofNat 314814, Int.negSucc 379860,
    Int.ofNat 402119, Int.negSucc 335695, Int.ofNat 240246, Int.negSucc 69038, Int.negSucc 91884, Int.ofNat 241992, Int.negSucc 340349, Int.ofNat 330997,
    Int.negSucc 266184, Int.ofNat 98427, Int.ofNat 75398, Int.negSucc 217158, Int.ofNat 305049, Int.negSucc 248218, Int.ofNat 135233, Int.ofNat 34299,
    Int.negSucc 193189, Int.ofNat 226435, Int.negSucc 189782, Int.ofNat 63986, Int.ofNat 98860, Int.negSucc 148032, Int.ofNat 146485, Int.negSucc 72369,
    Int.negSucc 44960, Int.ofNat 64514, Int.negSucc 48516, Int.ofNat 23042, Int.negSucc 4322, Int.negSucc 4088, Int.ofNat 5474, Int.negSucc 4025,
    Int.ofNat 2266, Int.negSucc 1064, Int.ofNat 432, Int.negSucc 155, Int.ofNat 49, Int.negSucc 14, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 18685, Int.negSucc 49846, Int.ofNat 48773, Int.negSucc 72538, Int.ofNat 82414, Int.negSucc 116453, Int.ofNat 135842, Int.negSucc 177165,
    Int.ofNat 202589, Int.negSucc 244743, Int.ofNat 269415, Int.negSucc 301350, Int.ofNat 314632, Int.negSucc 321422, Int.ofNat 310522, Int.negSucc 277827,
    Int.ofNat 233176, Int.negSucc 156379, Int.ofNat 80424, Int.ofNat 24257, Int.negSucc 109210, Int.ofNat 200186, Int.negSucc 254005, Int.ofNat 278364,
    Int.negSucc 263267, Int.ofNat 193501, Int.negSucc 107800, Int.negSucc 19016, Int.ofNat 120333, Int.negSucc 206169, Int.ofNat 239414, Int.negSucc 201913,
    Int.ofNat 131319, Int.negSucc 3706, Int.negSucc 102383, Int.ofNat 175839, Int.negSucc 198235, Int.ofNat 126580, Int.negSucc 37964, Int.negSucc 73704,
    Int.ofNat 151110, Int.negSucc 136502, Int.ofNat 88609, Int.ofNat 6137, Int.negSucc 96410, Int.ofNat 93280, Int.negSucc 71377, Int.ofNat 10560,
    Int.ofNat 55757, Int.negSucc 38165, Int.ofNat 16551, Int.negSucc 1830, Int.negSucc 4351, Int.ofNat 5023, Int.negSucc 3579, Int.ofNat 2000,
    Int.negSucc 941, Int.ofNat 385, Int.negSucc 139, Int.ofNat 45, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 19295, Int.ofNat 42737, Int.negSucc 42410, Int.ofNat 50387, Int.negSucc 53478, Int.ofNat 64791, Int.negSucc 70372, Int.ofNat 83669,
    Int.negSucc 89975, Int.ofNat 102603, Int.negSucc 106760, Int.ofNat 114539, Int.negSucc 112714, Int.ofNat 110509, Int.negSucc 98976, Int.ofNat 82646,
    Int.negSucc 60071, Int.ofNat 29853, Int.negSucc 193, Int.negSucc 35870, Int.ofNat 61957, Int.negSucc 87910, Int.ofNat 96280, Int.negSucc 95215,
    Int.ofNat 77508, Int.negSucc 45250, Int.ofNat 9587, Int.ofNat 34333, Int.negSucc 62565, Int.ofNat 82422, Int.negSucc 78489, Int.ofNat 53539,
    Int.negSucc 20001, Int.negSucc 25766, Int.ofNat 54114, Int.negSucc 67603, Int.ofNat 58765, Int.negSucc 22319, Int.negSucc 10896, Int.ofNat 44829,
    Int.negSucc 56448, Int.ofNat 36405, Int.negSucc 11297, Int.negSucc 22937, Int.ofNat 43153, Int.negSucc 27396, Int.ofNat 11571, Int.ofNat 12648,
    Int.negSucc 28504, Int.ofNat 10905, Int.ofNat 172, Int.negSucc 4418, Int.ofNat 4509, Int.negSucc 3112, Int.ofNat 1723, Int.negSucc 811,
    Int.ofNat 333, Int.negSucc 122, Int.ofNat 40, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10049, Int.negSucc 19511, Int.ofNat 19547, Int.negSucc 18446, Int.ofNat 17753, Int.negSucc 16057, Int.ofNat 14344, Int.negSucc 11905,
    Int.ofNat 8858, Int.negSucc 5578, Int.ofNat 1039, Int.ofNat 2944, Int.negSucc 8687, Int.ofNat 12776, Int.negSucc 18669, Int.ofNat 21645,
    Int.negSucc 25741, Int.ofNat 25933, Int.negSucc 25840, Int.ofNat 21878, Int.negSucc 16076, Int.ofNat 8221, Int.ofNat 2032, Int.negSucc 10724,
    Int.ofNat 20324, Int.negSucc 24556, Int.ofNat 26504, Int.negSucc 22174, Int.ofNat 13270, Int.negSucc 2305, Int.negSucc 11306, Int.ofNat 19867,
    Int.negSucc 25092, Int.ofNat 22284, Int.negSucc 12289, Int.ofNat 256, Int.ofNat 13983, Int.negSucc 21219, Int.ofNat 20922, Int.negSucc 13764,
    Int.negSucc 770, Int.ofNat 12365, Int.negSucc 18288, Int.ofNat 16901, Int.negSucc 5561, Int.negSucc 5710, Int.ofNat 12251, Int.negSucc 13510,
    Int.ofNat 6288, Int.ofNat 1630, Int.negSucc 4289, Int.ofNat 3951, Int.negSucc 2643, Int.ofNat 1449, Int.negSucc 682, Int.ofNat 282,
    Int.negSucc 103, Int.ofNat 34, Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3202, Int.ofNat 4646, Int.negSucc 4751, Int.ofNat 1370, Int.ofNat 211, Int.negSucc 5141, Int.ofNat 8383, Int.negSucc 14585,
    Int.ofNat 19226, Int.negSucc 25985, Int.ofNat 31290, Int.negSucc 37220, Int.ofNat 41769, Int.negSucc 44784, Int.ofNat 46516, Int.negSucc 44282,
    Int.ofNat 41082, Int.negSucc 32188, Int.ofNat 23150, Int.negSucc 8801, Int.negSucc 4192, Int.ofNat 18968, Int.negSucc 30556, Int.ofNat 37988,
    Int.negSucc 41181, Int.ofNat 35340, Int.negSucc 26437, Int.ofNat 9529, Int.ofNat 6705, Int.negSucc 22342, Int.ofNat 33187, Int.negSucc 33413,
    Int.ofNat 28162, Int.negSucc 12170, Int.negSucc 4929, Int.ofNat 19553, Int.negSucc 29541, Int.ofNat 25225, Int.negSucc 15379, Int.negSucc 871,
    Int.ofNat 17022, Int.negSucc 21329, Int.ofNat 19410, Int.negSucc 8272, Int.negSucc 7486, Int.ofNat 12573, Int.negSucc 13992, Int.ofNat 8216,
    Int.ofNat 2552, Int.negSucc 3990, Int.ofNat 3375, Int.negSucc 2191, Int.ofNat 1188, Int.negSucc 558, Int.ofNat 231, Int.negSucc 86,
    Int.ofNat 28, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 332, Int.ofNat 694, Int.negSucc 622, Int.ofNat 3255, Int.negSucc 4456, Int.ofNat 8278, Int.negSucc 10657, Int.ofNat 15395,
    Int.negSucc 18650, Int.ofNat 23665, Int.negSucc 27123, Int.ofNat 31259, Int.negSucc 33768, Int.ofNat 35378, Int.negSucc 35428, Int.ofNat 32803,
    Int.negSucc 29053, Int.ofNat 21389, Int.negSucc 13649, Int.ofNat 2311, Int.ofNat 7428, Int.negSucc 18197, Int.ofNat 25647, Int.negSucc 29933,
    Int.ofNat 30353, Int.negSucc 24359, Int.ofNat 16283, Int.negSucc 2878, Int.negSucc 8845, Int.ofNat 19589, Int.negSucc 25591, Int.ofNat 23766,
    Int.negSucc 18066, Int.ofNat 5114, Int.ofNat 7049, Int.negSucc 16660, Int.ofNat 21798, Int.negSucc 16427, Int.ofNat 8182, Int.ofNat 3940,
    Int.negSucc 14214, Int.ofNat 15137, Int.negSucc 12183, Int.ofNat 3080, Int.ofNat 7583, Int.negSucc 9186, Int.ofNat 8954, Int.negSucc 3809,
    Int.negSucc 3562, Int.ofNat 2806, Int.negSucc 1770, Int.ofNat 950, Int.negSucc 445, Int.ofNat 185, Int.negSucc 69, Int.ofNat 23,
    Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc3_p9 : List (List Int) := [
  [
    Int.ofNat 333, Int.negSucc 1400, Int.ofNat 1367, Int.negSucc 2794, Int.ofNat 3442, Int.negSucc 5512, Int.ofNat 6771, Int.negSucc 9321,
    Int.ofNat 11004, Int.negSucc 13668, Int.ofNat 15384, Int.negSucc 17515, Int.ofNat 18629, Int.negSucc 19329, Int.ofNat 19043, Int.negSucc 17410,
    Int.ofNat 15071, Int.negSucc 10740, Int.ofNat 6371, Int.negSucc 183, Int.negSucc 5009, Int.ofNat 10675, Int.negSucc 14339, Int.ofNat 16310,
    Int.negSucc 16046, Int.ofNat 12460, Int.negSucc 7814, Int.ofNat 498, Int.ofNat 5632, Int.negSucc 11116, Int.ofNat 13789, Int.negSucc 12338,
    Int.ofNat 8878, Int.negSucc 1755, Int.negSucc 4549, Int.ofNat 9337, Int.negSucc 11501, Int.ofNat 8131, Int.negSucc 3552, Int.negSucc 2878,
    Int.ofNat 7889, Int.negSucc 7822, Int.ofNat 5905, Int.negSucc 892, Int.negSucc 4484, Int.ofNat 4786, Int.negSucc 4379, Int.ofNat 1461,
    Int.ofNat 2267, Int.negSucc 1394, Int.ofNat 740, Int.negSucc 346, Int.ofNat 144, Int.negSucc 54, Int.ofNat 18, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 282, Int.ofNat 882, Int.negSucc 870, Int.ofNat 1492, Int.negSucc 1775, Int.ofNat 2677, Int.negSucc 3219, Int.ofNat 4327,
    Int.negSucc 5040, Int.ofNat 6188, Int.negSucc 6895, Int.ofNat 7795, Int.negSucc 8215, Int.ofNat 8475, Int.negSucc 8266, Int.ofNat 7498,
    Int.negSucc 6396, Int.ofNat 4461, Int.negSucc 2508, Int.negSucc 200, Int.ofNat 2442, Int.negSucc 4867, Int.ofNat 6366, Int.negSucc 7133,
    Int.ofNat 6888, Int.negSucc 5237, Int.ofNat 3142, Int.ofNat 59, Int.negSucc 2671, Int.ofNat 4973, Int.negSucc 5985, Int.ofNat 5233,
    Int.negSucc 3630, Int.ofNat 501, Int.ofNat 2167, Int.negSucc 4143, Int.ofNat 4925, Int.negSucc 3339, Int.ofNat 1320, Int.ofNat 1443,
    Int.negSucc 3478, Int.ofNat 3302, Int.negSucc 2390, Int.ofNat 189, Int.ofNat 2043, Int.negSucc 2023, Int.ofNat 1781, Int.negSucc 480,
    Int.negSucc 1068, Int.ofNat 561, Int.negSucc 262, Int.ofNat 109, Int.negSucc 41, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 140, Int.negSucc 398, Int.ofNat 394, Int.negSucc 624, Int.ofNat 729, Int.negSucc 1063, Int.ofNat 1263, Int.negSucc 1672,
    Int.ofNat 1931, Int.negSucc 2352, Int.ofNat 2603, Int.negSucc 2930, Int.ofNat 3068, Int.negSucc 3152, Int.ofNat 3053, Int.negSucc 2754,
    Int.ofNat 2324, Int.negSucc 1595, Int.ofNat 859, Int.ofNat 146, Int.negSucc 971, Int.ofNat 1858, Int.negSucc 2387, Int.ofNat 2647,
    Int.negSucc 2523, Int.ofNat 1889, Int.negSucc 1095, Int.negSucc 92, Int.ofNat 1044, Int.negSucc 1873, Int.ofNat 2208, Int.negSucc 1900,
    Int.ofNat 1282, Int.negSucc 118, Int.negSucc 848, Int.ofNat 1551, Int.negSucc 1799, Int.ofNat 1183, Int.negSucc 431, Int.negSucc 581,
    Int.ofNat 1295, Int.negSucc 1193, Int.ofNat 837, Int.negSucc 19, Int.negSucc 777, Int.ofNat 730, Int.negSucc 626, Int.ofNat 138,
    Int.ofNat 414, Int.negSucc 192, Int.ofNat 81, Int.negSucc 30, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 54, Int.ofNat 146, Int.negSucc 145, Int.ofNat 220, Int.negSucc 254, Int.ofNat 362, Int.negSucc 426, Int.ofNat 558,
    Int.negSucc 641, Int.ofNat 776, Int.negSucc 855, Int.ofNat 959, Int.negSucc 999, Int.ofNat 1024, Int.negSucc 986, Int.ofNat 886,
    Int.negSucc 741, Int.ofNat 502, Int.negSucc 261, Int.negSucc 65, Int.ofNat 330, Int.negSucc 614, Int.ofNat 779, Int.negSucc 858,
    Int.ofNat 809, Int.negSucc 599, Int.ofNat 338, Int.ofNat 47, Int.negSucc 350, Int.ofNat 613, Int.negSucc 712, Int.ofNat 605,
    Int.negSucc 400, Int.ofNat 22, Int.ofNat 285, Int.negSucc 506, Int.ofNat 576, Int.negSucc 369, Int.ofNat 125, Int.ofNat 199,
    Int.negSucc 420, Int.ofNat 378, Int.negSucc 259, Int.negSucc 5, Int.ofNat 255, Int.negSucc 231, Int.ofNat 194, Int.negSucc 35,
    Int.negSucc 138, Int.ofNat 58, Int.negSucc 22, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 17, Int.negSucc 46, Int.ofNat 46, Int.negSucc 67, Int.ofNat 77, Int.negSucc 108, Int.ofNat 126, Int.negSucc 164,
    Int.ofNat 188, Int.negSucc 226, Int.ofNat 249, Int.negSucc 278, Int.ofNat 289, Int.negSucc 295, Int.ofNat 283, Int.negSucc 253,
    Int.ofNat 210, Int.negSucc 141, Int.ofNat 71, Int.ofNat 22, Int.negSucc 98, Int.ofNat 179, Int.negSucc 225, Int.ofNat 247,
    Int.negSucc 231, Int.ofNat 169, Int.negSucc 93, Int.negSucc 17, Int.ofNat 103, Int.negSucc 178, Int.ofNat 204, Int.negSucc 172,
    Int.ofNat 111, Int.negSucc 2, Int.negSucc 84, Int.ofNat 146, Int.negSucc 164, Int.ofNat 103, Int.negSucc 33, Int.negSucc 59,
    Int.ofNat 121, Int.negSucc 107, Int.ofNat 72, Int.ofNat 4, Int.negSucc 74, Int.ofNat 65, Int.negSucc 54, Int.ofNat 8,
    Int.ofNat 40, Int.negSucc 15, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5, Int.ofNat 12, Int.negSucc 12, Int.ofNat 18, Int.negSucc 20, Int.ofNat 28, Int.negSucc 33, Int.ofNat 43,
    Int.negSucc 49, Int.ofNat 59, Int.negSucc 65, Int.ofNat 72, Int.negSucc 75, Int.ofNat 76, Int.negSucc 73, Int.ofNat 65,
    Int.negSucc 53, Int.ofNat 35, Int.negSucc 17, Int.negSucc 6, Int.ofNat 26, Int.negSucc 47, Int.ofNat 58, Int.negSucc 64,
    Int.ofNat 59, Int.negSucc 43, Int.ofNat 23, Int.ofNat 5, Int.negSucc 27, Int.ofNat 46, Int.negSucc 52, Int.ofNat 44,
    Int.negSucc 28, Int.negSucc 0, Int.ofNat 22, Int.negSucc 38, Int.ofNat 42, Int.negSucc 26, Int.ofNat 7, Int.ofNat 15,
    Int.negSucc 31, Int.ofNat 27, Int.negSucc 18, Int.negSucc 1, Int.ofNat 19, Int.negSucc 16, Int.ofNat 13, Int.negSucc 1,
    Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 4, Int.ofNat 5, Int.negSucc 6, Int.ofNat 8, Int.negSucc 10,
    Int.ofNat 11, Int.negSucc 14, Int.ofNat 15, Int.negSucc 17, Int.ofNat 17, Int.negSucc 18, Int.ofNat 17, Int.negSucc 15,
    Int.ofNat 12, Int.negSucc 8, Int.ofNat 3, Int.ofNat 1, Int.negSucc 6, Int.ofNat 11, Int.negSucc 13, Int.ofNat 15,
    Int.negSucc 13, Int.ofNat 10, Int.negSucc 5, Int.negSucc 1, Int.ofNat 6, Int.negSucc 10, Int.ofNat 12, Int.negSucc 10,
    Int.ofNat 6, Int.ofNat 0, Int.negSucc 5, Int.ofNat 8, Int.negSucc 9, Int.ofNat 5, Int.negSucc 1, Int.negSucc 3,
    Int.ofNat 7, Int.negSucc 6, Int.ofNat 4, Int.ofNat 0, Int.negSucc 4, Int.ofNat 3, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_bxc3_M : List (List Int) := st_LHB_bxc3_p0 ++ st_LHB_bxc3_p1 ++ st_LHB_bxc3_p2 ++ st_LHB_bxc3_p3 ++ st_LHB_bxc3_p4 ++ st_LHB_bxc3_p5 ++ st_LHB_bxc3_p6 ++ st_LHB_bxc3_p7 ++ st_LHB_bxc3_p8 ++ st_LHB_bxc3_p9
private def st_LHB_bxc3 : List (List Int) × Nat := (st_LHB_bxc3_M, 561879765959)
private theorem cert_LHB_bxc3_s0 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 0 (st_LHB_bxc3).1 1206 = true := by decide +kernel
private theorem cert_LHB_bxc3_s1 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 16 (st_LHB_bxc3).1 706 = true := by decide +kernel
private theorem cert_LHB_bxc3_s2 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 32 (st_LHB_bxc3).1 722 = true := by decide +kernel
private theorem cert_LHB_bxc3_s3 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 48 (st_LHB_bxc3).1 700 = true := by decide +kernel
private theorem cert_LHB_bxc3_s4 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) 64 (st_LHB_bxc3).1 706 = true := by decide +kernel
private theorem cert_LHB_bxc3_sj :
    bsCheckConv80Join (bsPrepBCx false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) st_LHB_bxc3 1206 706 722 700 706 = true := by decide +kernel

private theorem cert_LHB_bxc3 :
    bTube2DEq (fStageBCxChunk false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs)
      st_LHB_bxc3 = true :=
  cert_fStageBCxChunk_split5 false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs st_LHB_bxc3
    1206 706 722 700 706 cert_LHB_bxc3_s0 cert_LHB_bxc3_s1 cert_LHB_bxc3_s2 cert_LHB_bxc3_s3 cert_LHB_bxc3_s4 cert_LHB_bxc3_sj
private def st_LHB_bx0_p0 : List (List Int) := [
  [
    Int.negSucc 76289941415537223581002, Int.ofNat 135822046526952056329221, Int.negSucc 91640172462305141543835, Int.ofNat 35567799983331942002112, Int.ofNat 14224076440665257967304, Int.negSucc 44352117101777722762657, Int.ofNat 50740366160476426187598, Int.negSucc 38497187292463564293744,
    Int.ofNat 17919920925762527822892, Int.ofNat 833004736618422061730, Int.negSucc 11691341408221575852298, Int.ofNat 13784843145949059614334, Int.negSucc 9986341277380392608312, Int.ofNat 4326285147406136107271, Int.ofNat 159521747664676432995, Int.negSucc 2301755732639351463998,
    Int.ofNat 2465884708511210974954, Int.negSucc 1662975403855270494709, Int.ofNat 773042715139554647007, Int.negSucc 211916095986001171859, Int.negSucc 4068856652595293356, Int.ofNat 29657652721570945222, Int.negSucc 5659950232378075368, Int.negSucc 6473290747967120620,
    Int.ofNat 3589109075092690463, Int.ofNat 1233129100017274966, Int.negSucc 1861172140678352112, Int.ofNat 182373872879025408, Int.ofNat 744191835351109266, Int.negSucc 381170709608566144, Int.negSucc 194216613762523176, Int.ofNat 264974439965654871,
    Int.negSucc 14112611498038275, Int.negSucc 129462426842067526, Int.ofNat 62481121380350215, Int.ofNat 42471785643331509, Int.negSucc 52468206720360961, Int.negSucc 832450804351580, Int.ofNat 30136208203367677, Int.negSucc 12762726477980178,
    Int.negSucc 12025762861213734, Int.ofNat 12913798093355148, Int.ofNat 1474499107783351, Int.negSucc 8558310989216552, Int.ofNat 2956095953093507, Int.ofNat 4047759161432982, Int.negSucc 3704167932482874, Int.negSucc 919384486258130,
    Int.ofNat 2795991760445208, Int.negSucc 688106841998946, Int.negSucc 1511955550039672, Int.ofNat 1176642873982619, Int.ofNat 470054311151348, Int.negSucc 1037691421569874, Int.ofNat 149844561408121, Int.ofNat 660367503697283,
    Int.negSucc 393254690758271, Int.negSucc 284629958394736, Int.ofNat 387031180424513, Int.ofNat 20818680065528, Int.negSucc 260327039805554, Int.ofNat 108406005107636, Int.ofNat 110216586290257, Int.negSucc 127615153520500,
    Int.ofNat 5039626691855, Int.ofNat 78361949306135, Int.negSucc 56783012848197, Int.negSucc 7749261996893, Int.ofNat 39588117048472, Int.negSucc 32712969068273, Int.ofNat 12445631651216, Int.ofNat 6102430018404,
    Int.negSucc 11197343703909, Int.ofNat 9439178965904, Int.negSucc 6319978433128, Int.ofNat 2826883040992, Int.negSucc 1407037094326, Int.ofNat 420357460694, Int.negSucc 175493801184, Int.ofNat 36315165977
],
  [
    Int.ofNat 143086900783423644000811, Int.negSucc 254669262058364846697810, Int.ofNat 171622305244975618669075, Int.negSucc 66268296157651831098759, Int.negSucc 27206301888419852107889, Int.ofNat 83645793259043012727502, Int.negSucc 95427253455954565094514, Int.ofNat 72212881852725274273324,
    Int.negSucc 33411261655308825497316, Int.negSucc 1861471138374516051285, Int.ofNat 22211523059846236480947, Int.negSucc 26044869888846203584381, Int.ofNat 18806613446948544171000, Int.negSucc 8102337583972831864917, Int.negSucc 354490554893239200584, Int.ofNat 4376270055042989521642,
    Int.negSucc 4666788526993584842795, Int.ofNat 3140133934662014406442, Int.negSucc 1456644544636274446180, Int.ofNat 397825449786973099644, Int.ofNat 8533546508913953515, Int.negSucc 55999442604217234751, Int.ofNat 10518750727818165067, Int.ofNat 12280527795689733191,
    Int.negSucc 6747133828945512621, Int.negSucc 2358154766364481046, Int.ofNat 3513642032464851471, Int.negSucc 331713910919990928, Int.negSucc 1410029340696747691, Int.ofNat 715883157840217178, Int.ofNat 370716308370913214, Int.negSucc 500157430608577164,
    Int.ofNat 24518245726685746, Int.ofNat 245320945441453422, Int.negSucc 117219376609924465, Int.negSucc 81020851868491802, Int.ofNat 99019763999280402, Int.ofNat 2073891464603105, Int.negSucc 57109634257628977, Int.ofNat 23891549085260145,
    Int.ofNat 22933610551614091, Int.negSucc 24367528435705466, Int.negSucc 2934283420457756, Int.ofNat 16227170818669108, Int.negSucc 5520130987582425, Int.negSucc 7716119506673321, Int.ofNat 6993382745525370, Int.ofNat 1781508408012858,
    Int.negSucc 5302982866280845, Int.ofNat 1282368111981593, Int.ofNat 2877227995367529, Int.negSucc 2223429933256442, Int.negSucc 899761377054632, Int.ofNat 1968943764909035, Int.negSucc 279437317644230, Int.negSucc 1255786448007256,
    Int.ofNat 744622793958219, Int.ofNat 541083223443065, Int.negSucc 736895003658669, Int.negSucc 37925529828123, Int.ofNat 500262703866582, Int.negSucc 208398339112599, Int.negSucc 217696109239077, Int.ofNat 243747488444581,
    Int.negSucc 1197910144718, Int.negSucc 147341678249896, Int.ofNat 102320927776962, Int.ofNat 9642560913072, Int.negSucc 76284251226522, Int.ofNat 65711252715923, Int.negSucc 19372232406436, Int.negSucc 9452748862272,
    Int.ofNat 21521723005670, Int.negSucc 18978688390959, Int.ofNat 10934206072187, Int.negSucc 6203948662820, Int.ofNat 2230805219172, Int.negSucc 1016482603437, Int.ofNat 250433285352, Int.negSucc 99661137424
],
  [
    Int.negSucc 88982364189341613001604, Int.ofNat 156407217402038567734398, Int.negSucc 99813576776086952723706, Int.ofNat 28726492887140777098099, Int.ofNat 32996916592132248347316, Int.negSucc 68111745421140531043056, Int.ofNat 71920952529702660834357, Int.negSucc 51914056445237928984848,
    Int.ofNat 22225041409705322046849, Int.ofNat 3592272024286886562949, Int.negSucc 17792804508473438755592, Int.ofNat 19750555703270080440696, Int.negSucc 13800432411612850538324, Int.ofNat 5633936607006164804519, Int.ofNat 613148135548156419855, Int.negSucc 3462943207186307469893,
    Int.ofNat 3547880667634619485428, Int.negSucc 2336750823770986200929, Int.ofNat 1060771489544172201250, Int.negSucc 277380536965153928660, Int.negSucc 14217393648509299169, Int.ofNat 42700669666899215637, Int.negSucc 6960176473435800492, Int.negSucc 9584653946041983340,
    Int.ofNat 4909727540138515141, Int.ofNat 1932266504066104691, Int.negSucc 2632063645589568531, Int.ofNat 181509585492770361, Int.ofNat 1081525646138735194, Int.negSucc 515891396627388974, Int.negSucc 297975923027891497, Int.ofNat 373177963323282588,
    Int.negSucc 7451235241083261, Int.negSucc 187764259544611349, Int.ofNat 83743045167896672, Int.ofNat 64710216697504120, Int.negSucc 73738393523498921, Int.negSucc 4040496274204777, Int.ofNat 43680285845562773, Int.negSucc 16855368394689269,
    Int.negSucc 18201582639981875, Int.ofNat 18102750889512596, Int.ofNat 2895040697100759, Int.negSucc 12391406763125983, Int.ofNat 3806599243726578, Int.ofNat 6088895054972812, Int.negSucc 5170882624796916, Int.negSucc 1568996597009997,
    Int.ofNat 4038979088306702, Int.negSucc 838204172521958, Int.negSucc 2262071348583291, Int.ofNat 1634513102374905, Int.ofNat 766047158628262, Int.negSucc 1496511442275087, Int.ofNat 153813320361312, Int.ofNat 981424311224313,
    Int.negSucc 537106488227530, Int.negSucc 443934188463958, Int.ofNat 552738674048460, Int.ofNat 54461843305905, Int.negSucc 382683990588926, Int.ofNat 144719876451680, Int.ofNat 168633378614816, Int.negSucc 183081245533197,
    Int.ofNat 1511821779157, Int.ofNat 117447586922347, Int.negSucc 81770888870891, Int.negSucc 15319410251445, Int.ofNat 59704046830118, Int.negSucc 47469655781834, Int.ofNat 18057103436561, Int.ofNat 10015267732779,
    Int.negSucc 16960857212083, Int.ofNat 14001971812983, Int.negSucc 9571053847814, Int.ofNat 4110727623961, Int.negSucc 2153941844738, Int.ofNat 603548443947, Int.negSucc 273337550435, Int.ofNat 51637968124
],
  [
    Int.negSucc 25224633443402774020946, Int.ofNat 51121250803012143399305, Int.negSucc 52153025867094163301598, Int.ofNat 51211212905239183505099, Int.negSucc 46091157914195870385549, Int.ofNat 36157741292636487109726, Int.negSucc 22901373452029174542049, Int.ofNat 9321534739809880208491,
    Int.ofNat 1454844469069266347498, Int.negSucc 7517969750257106371200, Int.ofNat 8792626951495162941287, Int.negSucc 6727488765215334535429, Int.ofNat 3378750518286976684084, Int.negSucc 459182464324243402378, Int.negSucc 1191104966916073690147, Int.ofNat 1588595576103832096332,
    Int.negSucc 1230888506042636007100, Int.ofNat 666720021093851359294, Int.negSucc 234991181947169786004, Int.ofNat 24632263015297591464, Int.ofNat 27093261291921345307, Int.negSucc 15232899672731140670, Int.negSucc 542327898985663222, Int.ofNat 4054610178886431054,
    Int.negSucc 1089681826107982128, Int.negSucc 1068474948435206651, Int.ofNat 806776524906448787, Int.ofNat 135965716187047837, Int.negSucc 403556614861181791, Int.ofNat 99913567641046317, Int.ofNat 149040577471837412, Int.negSucc 110069863125674353,
    Int.negSucc 28727546609552029, Int.ofNat 68832885963637462, Int.negSucc 14114521170773865, Int.negSucc 31176221761469353, Int.ofNat 21309627387360290, Int.ofNat 8281825227417517, Int.negSucc 15902106435106763, Int.ofNat 2187478062667340,
    Int.ofNat 8476397358160236, Int.negSucc 5113166489137547, Int.negSucc 2870667985413854, Int.ofNat 4480592088263498, Int.negSucc 244812013741764, Int.negSucc 2745557508353683, Int.ofNat 1414073138580782, Int.ofNat 1129445628578249,
    Int.negSucc 1438969276547989, Int.negSucc 68548571437038, Int.ofNat 986386268393671, Int.negSucc 429202750164803, Int.negSucc 471959177249949, Int.ofNat 527667215710307, Int.ofNat 87312981736832, Int.negSucc 413200605472469,
    Int.ofNat 122235409186447, Int.ofNat 231447724187268, Int.negSucc 185762739046855, Int.negSucc 71404734412356, Int.ofNat 157249396045560, Int.negSucc 28320147016741, Int.negSucc 89431397933016, Int.ofNat 64181194272065,
    Int.ofNat 21008006701640, Int.negSucc 50020733390289, Int.ofNat 22191325461526, Int.ofNat 9834589174555, Int.negSucc 27258702473819, Int.ofNat 20514319313752, Int.negSucc 1862680386904, Int.negSucc 4296677953444,
    Int.ofNat 7750165357150, Int.negSucc 6623362872881, Int.ofNat 3072775109328, Int.negSucc 2192919496931, Int.ofNat 525498138969, Int.negSucc 378718854031, Int.ofNat 48069885023, Int.negSucc 40193234049
],
  [
    Int.ofNat 134414723640236298108850, Int.negSucc 246843105947058317087237, Int.ofNat 187917774232661914447464, Int.negSucc 110227595612632014530478, Int.ofNat 35739926159549155919869, Int.ofNat 18041158920592391229024, Int.negSucc 43544571490765450051998, Int.ofNat 43809615597917193753532,
    Int.negSucc 28866009299731434061648, Int.ofNat 10212853309901797398419, Int.ofNat 3807229455789167296332, Int.negSucc 9989903600576359980350, Int.ofNat 9521681265950147079615, Int.negSucc 5701309246942584157484, Int.ofNat 1665392413913809586969, Int.ofNat 867686328741979968259,
    Int.negSucc 1673132665557485351318, Int.ofNat 1382572676698643899836, Int.negSucc 757221138960355523833, Int.ofNat 266939949551474085831, Int.negSucc 33517903755860125196, Int.negSucc 21043997569543816928, Int.ofNat 9609712282603011142, Int.ofNat 3153666622841217053,
    Int.negSucc 3682142527256807677, Int.negSucc 74260201138865534, Int.ofNat 1482920338607623928, Int.negSucc 514642842997090833, Int.negSucc 449944716611895646, Int.ofNat 414276041321257192, Int.ofNat 40852217770108218, Int.negSucc 217063852095791842,
    Int.ofNat 71739187919594195, Int.ofNat 79535132964085705, Int.negSucc 71658897731608909, Int.negSucc 10967723521402939, Int.ofNat 43572897208614253, Int.negSucc 13210565316447112, Int.negSucc 18573390662175080, Int.ofNat 15816151938384610,
    Int.ofNat 3669667035297526, Int.negSucc 10923231792882397, Int.ofNat 2760666540603345, Int.ofNat 5327189258311176, Int.negSucc 4127045775865033, Int.negSucc 1414187332698503, Int.ofNat 3230557262030278, Int.negSucc 578476266434691,
    Int.negSucc 1782406894293095, Int.ofNat 1192561089671732, Int.ofNat 588454329682488, Int.negSucc 1065690818582527, Int.ofNat 119107914704069, Int.ofNat 672595549591715, Int.negSucc 396147864179527, Int.negSucc 286346854731501,
    Int.ofNat 398015550682631, Int.ofNat 21582283483627, Int.negSucc 275389098304730, Int.ofNat 105515309665107, Int.ofNat 132515742076741, Int.negSucc 127211790229279, Int.negSucc 23663870239234, Int.ofNat 88241366255932,
    Int.negSucc 32489666732645, Int.negSucc 29806056956351, Int.ofNat 39220000714786, Int.negSucc 15770040694144, Int.negSucc 14045178646942, Int.ofNat 21544184213265, Int.negSucc 8966421898871, Int.ofNat 2245255495461,
    Int.ofNat 3813573065964, Int.negSucc 4955718754760, Int.ofNat 2545360037267, Int.negSucc 2080456567750, Int.ofNat 534497701064, Int.negSucc 386703582660, Int.ofNat 56081826129, Int.negSucc 41298086344
],
  [
    Int.negSucc 151352317438257572196182, Int.ofNat 271348920612831407843659, Int.negSucc 188281059293962091075363, Int.ofNat 81674209573703593607848, Int.ofNat 15149902108203160206073, Int.negSucc 76985743072569109647744, Int.ofNat 95076421198278187156163, Int.negSucc 77353777473338375611213,
    Int.ofNat 41738222141645997471625, Int.negSucc 6787244473678721669523, Int.negSucc 15568859456992165475474, Int.ofNat 22489641342639985415630, Int.negSucc 18116470579542799521343, Int.ofNat 9233199246386013024829, Int.negSucc 1397847982561743272820, Int.negSucc 2858429647044547783499,
    Int.ofNat 3729245493673921662587, Int.negSucc 2733294298275759764494, Int.ofNat 1363154303894523906567, Int.negSucc 417508335211758109500, Int.ofNat 17417001846078025755, Int.ofNat 49949306486502119972, Int.negSucc 14795427937297909377, Int.negSucc 8998535436544968000,
    Int.ofNat 6984454112726588765, Int.ofNat 1067258533034699969, Int.negSucc 3117610692947895244, Int.ofNat 725946903060357102, Int.ofNat 1072585066628034719, Int.negSucc 760947098691990358, Int.negSucc 187599370958030584, Int.ofNat 444509759187880674,
    Int.negSucc 95233761353045433, Int.negSucc 184737235632646091, Int.ofNat 128931727925548405, Int.ofNat 42067412020342073, Int.negSucc 88113023106611470, Int.ofNat 15506022462036148, Int.ofNat 42638089044171012, Int.negSucc 27756027797491531,
    Int.negSucc 12371480299473586, Int.ofNat 21834402704337410, Int.negSucc 2445482754652676, Int.negSucc 12088549004350867, Int.ofNat 6994707721638226, Int.ofNat 4339711846600421, Int.negSucc 6359085459302107, Int.ofNat 128862648592489,
    Int.ofNat 3983154952251897, Int.negSucc 1912489546219157, Int.negSucc 1689382604390745, Int.ofNat 2064085643421138, Int.ofNat 154266190495106, Int.negSucc 1487542543433179, Int.ofNat 581187415247088, Int.ofNat 770747403426672,
    Int.negSucc 737884638582071, Int.negSucc 207886498126417, Int.ofNat 581116947195002, Int.negSucc 113663194698392, Int.negSucc 322162408069285, Int.ofNat 221360193140083, Int.ofNat 90798173350865, Int.negSucc 186759977814502,
    Int.ofNat 51842064295943, Int.ofNat 86583080129252, Int.negSucc 90821425679319, Int.ofNat 10432751039134, Int.ofNat 42212416089506, Int.negSucc 44023112777422, Int.ofNat 23612985851445, Int.ofNat 2628378199669,
    Int.negSucc 11889299222325, Int.ofNat 11226831736391, Int.negSucc 8428413778168, Int.ofNat 3760946024540, Int.negSucc 2038627558744, Int.ofNat 600521375164, Int.negSucc 267900583363, Int.ofNat 55481476665
],
  [
    Int.ofNat 74454332701499946941068, Int.negSucc 126020139643003773586670, Int.ofNat 66245572000767760410633, Int.ofNat 7839641512051620800085, Int.negSucc 70125410468456347055603, Int.ofNat 101976559892577987066554, Int.negSucc 98799593622234661879656, Int.ofNat 69587582163149596033101,
    Int.negSucc 30669620050160396934708, Int.negSucc 2437698545346045382630, Int.ofNat 20947997280222153985562, Int.negSucc 24302587475819668964831, Int.ofNat 17715750902149910459932, Int.negSucc 8030299222129530993667, Int.ofNat 317363642489463596766, Int.ofNat 3468220647590640973661,
    Int.negSucc 3913698894269399251914, Int.ofNat 2686779234284378717419, Int.negSucc 1257725532640939553215, Int.ofNat 340203562197160055094, Int.ofNat 16147315208717628500, Int.negSucc 56320177237243054792, Int.ofNat 12452595037608172389, Int.ofNat 10916335265037262709,
    Int.negSucc 7068265394082975484, Int.negSucc 1548969022369672338, Int.ofNat 3300471740641664913, Int.negSucc 624916151825621712, Int.negSucc 1176657433919042879, Int.ofNat 760520075006045046, Int.ofNat 230602326414616030, Int.negSucc 461248208829354224,
    Int.ofNat 82709907867179827, Int.ofNat 197565874698094903, Int.negSucc 128217331749315375, Int.negSucc 48674308026349989, Int.ofNat 90527122066933223, Int.negSucc 13104859126643215, Int.negSucc 44950450988635710, Int.ofNat 27452075153931808,
    Int.ofNat 13783999332130323, Int.negSucc 22289233721506664, Int.ofNat 1839531272184827, Int.ofNat 12630400821464828, Int.negSucc 6882999139352225, Int.negSucc 4713909519809163, Int.ofNat 6464277034803907, Int.ofNat 47815434084402,
    Int.negSucc 4130515146197040, Int.ofNat 1872711562328415, Int.ofNat 1799372632377512, Int.negSucc 2091969507729223, Int.negSucc 210434564242571, Int.ofNat 1534270080030450, Int.negSucc 566096162307173, Int.negSucc 809042267778605,
    Int.ofNat 745495306219391, Int.ofNat 227363172579465, Int.negSucc 597671774880932, Int.ofNat 111249187026712, Int.ofNat 339328799678675, Int.negSucc 228609351311325, Int.negSucc 104523468187588, Int.ofNat 195462974645455,
    Int.negSucc 43086307796292, Int.negSucc 90391530835383, Int.ofNat 87075311192562, Int.negSucc 14808065801804, Int.negSucc 44254625459996, Int.ofNat 50018328484072, Int.negSucc 20236881919554, Int.negSucc 989905062724,
    Int.ofNat 12352837571513, Int.negSucc 12968541845283, Int.ofNat 7748782397192, Int.negSucc 4771005377123, Int.ofNat 1752532348398, Int.negSucc 834937510145, Int.ofNat 216535883030, Int.negSucc 85914630271
],
  [
    Int.ofNat 14309717703688863618719, Int.negSucc 35324245804230246487741, Int.ofNat 51912510914278060300183, Int.negSucc 69629554029786213000831, Int.ofNat 78947470023384530913297, Int.negSucc 74214450720976945185343, Int.ofNat 56079436035143597978839, Int.negSucc 30649241313670327402582,
    Int.ofNat 6168989390470323356104, Int.ofNat 10790201549839756049955, Int.negSucc 17700419610431518552695, Int.ofNat 16148635848911986250849, Int.negSucc 10091457230327170358379, Int.ofNat 3571770138701855291838, Int.ofNat 887088450309130911730, Int.negSucc 2677046398505158178211,
    Int.ofNat 2523370940608899947451, Int.negSucc 1562176273494133146231, Int.ofNat 648963243732842460750, Int.negSucc 127505115049380043385, Int.negSucc 42414552126799998684, Int.ofNat 39333257947151001799, Int.negSucc 4450410697540533758, Int.negSucc 8840969533953576263,
    Int.ofNat 4389287671326759962, Int.ofNat 1503534844551474758, Int.negSucc 2246677794820445869, Int.ofNat 283904521806683570, Int.ofNat 842065786144382200, Int.negSucc 478402161781809341, Int.negSucc 184751173025225873, Int.ofNat 306722994764227977,
    Int.negSucc 42406790126580025, Int.negSucc 135631469790837700, Int.ofNat 81366509393542356, Int.ofNat 35493498599078790, Int.negSucc 59501073738544631, Int.ofNat 7096721486009039, Int.ofNat 30058326600220680, Int.negSucc 17554226247272185,
    Int.negSucc 9429020821480190, Int.ofNat 14541505199884953, Int.negSucc 1023429722150458, Int.negSucc 8287243947684651, Int.ofNat 4435639102792402, Int.ofNat 3096856043393926, Int.negSucc 4195889106081717, Int.negSucc 34740589263177,
    Int.ofNat 2675838745378366, Int.negSucc 1219360984610590, Int.negSucc 1156956085396139, Int.ofNat 1355651324844962, Int.ofNat 127001754725721, Int.negSucc 985975505482998, Int.ofNat 372046434632527, Int.ofNat 512709182878890,
    Int.negSucc 482815394844678, Int.negSucc 138668624103665, Int.ofNat 381401346410775, Int.negSucc 74777846747597, Int.negSucc 210005938123420, Int.ofNat 145441964259913, Int.ofNat 56564236566721, Int.negSucc 121604917027694,
    Int.ofNat 37376855303782, Int.ofNat 55109868593132, Int.negSucc 61902279135481, Int.ofNat 8100791547007, Int.ofNat 27170998785209, Int.negSucc 28391737263385, Int.ofNat 17052294974110, Int.ofNat 1088607608451,
    Int.negSucc 7586420228688, Int.ofNat 7117639040061, Int.negSucc 5820312247893, Int.ofNat 2481158510035, Int.negSucc 1465008773708, Int.ofNat 414752493884, Int.negSucc 199969194117, Int.ofNat 40936413024
]
]

private def st_LHB_bx0_p1 : List (List Int) := [
  [
    Int.negSucc 47695420508807370540928, Int.ofNat 91019565341541447019562, Int.negSucc 78669895458469450391605, Int.ofNat 60495231440049240122404, Int.negSucc 39624268713456880351605, Int.ofNat 19508116933853297534487, Int.negSucc 3146069580229963616160, Int.negSucc 7600809079095476522970,
    Int.ofNat 12373861969395580406781, Int.negSucc 12215825644094189971986, Int.ofNat 9044759243461332878307, Int.negSucc 4923735220293820083827, Int.ofNat 1422797014307049912113, Int.ofNat 701337159358700505915, Int.negSucc 1453828580306512022359, Int.ofNat 1295557793998327849567,
    Int.negSucc 781057174848531928703, Int.ofNat 307015322317119210536, Int.negSucc 34611469202450664942, Int.negSucc 52826602248096838139, Int.ofNat 43171782087583337566, Int.negSucc 12897946723487349256, Int.negSucc 3585456794760184562, Int.ofNat 4880229644696023352,
    Int.negSucc 993202840906538451, Int.negSucc 1195182599734909872, Int.ofNat 867074482343034792, Int.ofNat 90171797363032921, Int.negSucc 397267664999082300, Int.ofNat 138110237707339017, Int.ofNat 116672528255691700, Int.negSucc 117379823672951599,
    Int.negSucc 2552480760433285, Int.ofNat 59342852942016540, Int.negSucc 26092554480843901, Int.negSucc 18819814534599500, Int.ofNat 22656252544846400, Int.negSucc 361338687873830, Int.negSucc 12389811894941653, Int.ofNat 6032326809042194,
    Int.ofNat 4262543123854160, Int.negSucc 5526814131123270, Int.ofNat 108934336196337, Int.ofNat 3259764028103529, Int.negSucc 1629189850559885, Int.negSucc 1226986985533537, Int.ofNat 1602285489612097, Int.ofNat 4523581020099,
    Int.negSucc 1013805061039273, Int.ofNat 485514489593626, Int.ofNat 414077157779488, Int.negSucc 522334067303644, Int.negSucc 15082588008487, Int.ofNat 362821476665345, Int.negSucc 166115104824126, Int.negSucc 171561028931327,
    Int.ofNat 193084081316243, Int.ofNat 27322356426108, Int.negSucc 142022945401572, Int.ofNat 48346095734031, Int.ofNat 71446808883925, Int.negSucc 66089764306965, Int.negSucc 14565040172331, Int.ofNat 47872992883094,
    Int.negSucc 15512432994280, Int.negSucc 16400262356124, Int.ofNat 19209923854737, Int.negSucc 10033751781031, Int.negSucc 5842956748799, Int.ofNat 12575877902902, Int.negSucc 4556405208568, Int.ofNat 2021408291522,
    Int.ofNat 1299958567474, Int.negSucc 2747320100302, Int.ofNat 1087883662467, Int.negSucc 1266884962982, Int.ofNat 263435195716, Int.negSucc 250313411110, Int.ofNat 34551806873, Int.negSucc 28352888565
],
  [
    Int.ofNat 29833988580319059942305, Int.negSucc 53390662667186641151590, Int.ofNat 36621263201286153029743, Int.negSucc 14699350941211943962574, Int.negSucc 5896448024851534299546, Int.ofNat 19975955821083493368306, Int.negSucc 25286177902571159526935, Int.ofNat 22775564544557866598611,
    Int.negSucc 15575477713410462770797, Int.ofNat 7362415286887687089228, Int.negSucc 916540425015744857452, Int.negSucc 2573011937414975854859, Int.ofNat 3373302423601523758768, Int.negSucc 2552348376615416834277, Int.ofNat 1251800361988157414976, Int.negSucc 221321543700607173083,
    Int.negSucc 287807209877519870162, Int.ofNat 373114065056699523892, Int.negSucc 254906518120194174214, Int.ofNat 111808405602808911762, Int.negSucc 23637125383101384276, Int.negSucc 6909543074026978204, Int.ofNat 7313851118821284375, Int.negSucc 1366990993022401908,
    Int.negSucc 1319353552940672868, Int.ofNat 888201717522374351, Int.ofNat 76509403247535447, Int.negSucc 336808328322992314, Int.ofNat 109545239856648652, Int.ofNat 84539581311257271, Int.negSucc 80336197670801935, Int.negSucc 530783999158946,
    Int.ofNat 34937279528517027, Int.negSucc 15347229258322886, Int.negSucc 8961018705807488, Int.ofNat 11221622700074582, Int.negSucc 936656060491283, Int.negSucc 4966888003694307, Int.ofNat 2798711616089943, Int.ofNat 1127593082536563,
    Int.negSucc 1948902934410268, Int.ofNat 378668105021795, Int.ofNat 813935714118461, Int.negSucc 605707082013023, Int.negSucc 115334393527610, Int.ofNat 382169778118441, Int.negSucc 143404907689658, Int.negSucc 130214125043978,
    Int.ofNat 152370137524070, Int.negSucc 15267911005338, Int.negSucc 79163234826955, Int.ofNat 58837238587520, Int.ofNat 12045407353922, Int.negSucc 45944587037835, Int.ofNat 22665249588526, Int.ofNat 17275412502010,
    Int.negSucc 28238016801259, Int.ofNat 4289553192967, Int.ofNat 16982248414325, Int.negSucc 11926309694921, Int.negSucc 2032323423440, Int.ofNat 8856731419439, Int.negSucc 8358771624581, Int.negSucc 1436167927343,
    Int.ofNat 10738435532451, Int.negSucc 3871510018025, Int.negSucc 6481225403111, Int.ofNat 3157499108961, Int.negSucc 2311332042778, Int.ofNat 2801807117110, Int.ofNat 3084056616247, Int.negSucc 1186536314100,
    Int.ofNat 1073322760370, Int.negSucc 1476029814463, Int.negSucc 81483158405, Int.negSucc 509074900614, Int.negSucc 86933228664, Int.negSucc 90261831815, Int.negSucc 17203687346, Int.negSucc 9460353801
],
  [
    Int.negSucc 2258521492403338516059, Int.ofNat 1332992422344812810253, Int.ofNat 6891325569766007292617, Int.negSucc 16783307768260314113020, Int.ofNat 24444655799089067331699, Int.negSucc 27114599628134265138849, Int.ofNat 24185455832066221941384, Int.negSucc 17166059071040516070771,
    Int.ofNat 8747394889363723023511, Int.negSucc 1536231499565886908676, Int.negSucc 2913521443356763117337, Int.ofNat 4405515664529890271531, Int.negSucc 3769197198696945761155, Int.ofNat 2210597878472662549205, Int.negSucc 725630112718953169114, Int.negSucc 187560163867486163058,
    Int.ofNat 497820782006028641543, Int.negSucc 428748985538122773861, Int.ofNat 235643611581278483772, Int.negSucc 78095587794682702057, Int.ofNat 2266669161731329611, Int.ofNat 13633002340047880982, Int.negSucc 6505793804529321374, Int.negSucc 640191373441166179,
    Int.ofNat 2089259956826041360, Int.negSucc 665681533953093319, Int.negSucc 431148716296691887, Int.ofNat 427749770273572971, Int.negSucc 20197365230956784, Int.negSucc 163957479984139498, Int.ofNat 81940726848909175, Int.ofNat 34222056732475048,
    Int.negSucc 52315687614260561, Int.ofNat 8280226468281970, Int.ofNat 20833083880437520, Int.negSucc 13667781750234515, Int.negSucc 3854142679940328, Int.ofNat 8646740378657668, Int.negSucc 2117845328606395, Int.negSucc 3465146965984334,
    Int.ofNat 2757873998501770, Int.ofNat 521081168410388, Int.negSucc 1727956155237246, Int.ofNat 552193494443143, Int.ofNat 677464881014484, Int.negSucc 634688646070264, Int.negSucc 67981150395979, Int.ofNat 387957181247854,
    Int.negSucc 151256201245506, Int.negSucc 144485329067933, Int.ofNat 156848237363354, Int.ofNat 2795663162552, Int.negSucc 90917285302108, Int.ofNat 47398079372409, Int.ofNat 28404074727669, Int.negSucc 44401360717146,
    Int.ofNat 6426755117731, Int.ofNat 22002188448979, Int.negSucc 16065359629991, Int.negSucc 1809648215477, Int.ofNat 12163498976522, Int.negSucc 8038707889767, Int.negSucc 5093701507381, Int.ofNat 7759288615836,
    Int.ofNat 1196931515063, Int.negSucc 2275634323266, Int.negSucc 1613905536969, Int.negSucc 3732218475178, Int.ofNat 3114373259765, Int.ofNat 1429276778516, Int.ofNat 1438652757772, Int.ofNat 1424961955041,
    Int.negSucc 1613348513169, Int.ofNat 380376779784, Int.negSucc 1157377648187, Int.ofNat 63510317726, Int.negSucc 312121618174, Int.ofNat 10652468227, Int.negSucc 45801566885, Int.ofNat 1637179884
],
  [
    Int.negSucc 9435958686111498532368, Int.ofNat 19096348326919673699673, Int.negSucc 19481880717453435210911, Int.ofNat 19327421936856410584405, Int.negSucc 17915361286716254609333, Int.ofNat 14925793917891199575309, Int.negSucc 10647728441982912153988, Int.ofNat 5885045139757105813931,
    Int.negSucc 1621257878858714274596, Int.negSucc 1374559545700132072899, Int.ofNat 2808382689887297321228, Int.negSucc 2887274629234465144554, Int.ofNat 2139157024314279213559, Int.negSucc 1147352437235300782156, Int.ofNat 334829200429031663095, Int.ofNat 122974868264890633660,
    Int.negSucc 258794177755103361673, Int.ofNat 207339318183266531578, Int.negSucc 102960318550459776211, Int.ofNat 24480807770908746117, Int.ofNat 8641147790382987760, Int.negSucc 11038753841281658457, Int.ofNat 3640684767862776472, Int.ofNat 1368930464273894897,
    Int.negSucc 1871434742307167552, Int.ofNat 468953459683659632, Int.ofNat 459395468857777910, Int.negSucc 416121525862830238, Int.ofNat 20477657590537308, Int.ofNat 169050779603850090, Int.negSucc 95052841623305983, Int.negSucc 29841919658038102,
    Int.ofNat 60563445154828322, Int.negSucc 16321267765621724, Int.negSucc 22101450310804316, Int.ofNat 19719289085904645, Int.ofNat 1503163822966517, Int.negSucc 11343568298222149, Int.ofNat 5010902580466321, Int.ofNat 3735122323813451,
    Int.negSucc 4754787836778434, Int.ofNat 298293041268762, Int.ofNat 2613994606265615, Int.negSucc 1526127813086621, Int.negSucc 775711556833435, Int.ofNat 1332654265824658, Int.negSucc 209355535818993, Int.negSucc 722473136464077,
    Int.ofNat 499313225222321, Int.ofNat 196861324123251, Int.negSucc 419969711154746, Int.ofNat 96246429000250, Int.ofNat 227857806603518, Int.negSucc 186603339823481, Int.negSucc 60103766527524, Int.ofNat 159215205454293,
    Int.negSucc 36826612534191, Int.negSucc 91091640734721, Int.ofNat 66639415381400, Int.ofNat 29674315851982, Int.negSucc 54300102336423, Int.ofNat 6492656651537, Int.ofNat 25829015471439, Int.negSucc 17185655459110,
    Int.negSucc 565806371334, Int.ofNat 11631032621508, Int.negSucc 11579833384780, Int.negSucc 1832958629884, Int.ofNat 5823181136781, Int.negSucc 836467198131, Int.ofNat 2544904384027, Int.ofNat 433330649720,
    Int.negSucc 823453095751, Int.negSucc 473461613872, Int.negSucc 459432203556, Int.negSucc 342300718547, Int.negSucc 67695908700, Int.negSucc 84645404035, Int.negSucc 2087364166, Int.negSucc 11087133407
],
  [
    Int.ofNat 7220978003747583501261, Int.negSucc 13644801142485251908375, Int.ofNat 11463673890902265067407, Int.negSucc 8446206271450151544590, Int.ofNat 5269656814135110731609, Int.negSucc 2510896402708869763822, Int.ofNat 496113257677792989383, Int.ofNat 721965524202255778739,
    Int.negSucc 1282274969675827108701, Int.ofNat 1396089986304216980313, Int.negSucc 1254859601756465892824, Int.ofNat 993417479596993135615, Int.negSucc 696859458961560084101, Int.ofNat 420999701135138503285, Int.negSucc 203757929155121291789, Int.ofNat 64089288203274280015,
    Int.ofNat 1501812775157306536, Int.negSucc 15053706340890939555, Int.ofNat 5139308479486250794, Int.ofNat 6096342891280096222, Int.negSucc 9310198528148798313, Int.ofNat 5838620888609645844, Int.negSucc 1021344088290334521, Int.negSucc 1467153816634488030,
    Int.ofNat 1340952760445156512, Int.negSucc 233097985474903930, Int.negSucc 427805612671796930, Int.ofNat 352270442560680478, Int.negSucc 6645182393716776, Int.negSucc 162273359830080078, Int.ofNat 93663650422297715, Int.ofNat 29240050230429284,
    Int.negSucc 63835003488522729, Int.ofNat 19343903037006692, Int.ofNat 23656437338715739, Int.negSucc 23190030156892392, Int.negSucc 754398222727713, Int.ofNat 13464339607751296, Int.negSucc 6688295623712633, Int.negSucc 4311367866332598,
    Int.ofNat 6203082936586470, Int.negSucc 663705375428511, Int.negSucc 3395406024799074, Int.ofNat 2177633504209000, Int.ofNat 966436828489184, Int.negSucc 1869746736914555, Int.ofNat 350006167770542, Int.ofNat 1012930384162694,
    Int.negSucc 738201983452657, Int.negSucc 273327383519705, Int.ofNat 619636805853057, Int.negSucc 145028445317361, Int.negSucc 340372420643252, Int.ofNat 279188880303889, Int.ofNat 94127612961063, Int.negSucc 242514614173682,
    Int.ofNat 50598883202590, Int.ofNat 140677344315609, Int.negSucc 98713443006489, Int.negSucc 43627167367613, Int.ofNat 84984228628955, Int.negSucc 17193828695934, Int.negSucc 46094301135225, Int.ofNat 37156282322741,
    Int.ofNat 9465694696832, Int.negSucc 26987944953495, Int.ofNat 9698884783814, Int.ofNat 2726162662644, Int.negSucc 7836857739020, Int.ofNat 9046163144080, Int.negSucc 362370061330, Int.negSucc 1069235857431,
    Int.ofNat 1177520298942, Int.negSucc 1814462229774, Int.ofNat 134053930624, Int.negSucc 457131297330, Int.negSucc 56319336695, Int.negSucc 49459480899, Int.negSucc 16941286275, Int.negSucc 1992148982
],
  [
    Int.negSucc 2065748179151089423674, Int.ofNat 3529486616946536697290, Int.negSucc 1962514467179928370667, Int.ofNat 30910603904347520212, Int.ofNat 1588568831894015537773, Int.negSucc 2439478355628994316335, Int.ofNat 2442858032271006033666, Int.negSucc 1854488414591202913532,
    Int.ofNat 1076899120035545603084, Int.negSucc 448551092747604927004, Int.ofNat 120060709410439676569, Int.negSucc 55905823994307123748, Int.ofNat 123506646467782545523, Int.negSucc 195980736801154483946, Int.ofNat 210841235939306057777, Int.negSucc 170740350554804066192,
    Int.ofNat 109593664642527288004, Int.negSucc 57792185522398327123, Int.ofNat 26678763769998069495, Int.negSucc 12165214448363664734, Int.ofNat 5715553926955293803, Int.negSucc 1915420287987628555, Int.negSucc 525496556629241339, Int.ofNat 1338959809096504941,
    Int.negSucc 818256171702338365, Int.negSucc 35788559367054683, Int.ofNat 417088840635141987, Int.negSucc 254053339450733663, Int.negSucc 48303252087783973, Int.ofNat 158237175440849997, Int.negSucc 69012151001433069, Int.negSucc 43055430185479371,
    Int.ofNat 61594592611355204, Int.negSucc 11350413562041964, Int.negSucc 27745335748033429, Int.ofNat 21689320251117038, Int.ofNat 3938886917691253, Int.negSucc 14669630976975459, Int.ofNat 5612489534000291, Int.ofNat 5702826656692807,
    Int.negSucc 6409539705789746, Int.negSucc 70098049100897, Int.ofNat 3968087853886936, Int.negSucc 2052567389192726, Int.negSucc 1410307631161189, Int.ofNat 2049594408304931, Int.negSucc 160966190142373, Int.negSucc 1241534921964262,
    Int.ofNat 740544169558969, Int.ofNat 423224918172290, Int.negSucc 707055478804455, Int.ofNat 94349167416860, Int.ofNat 433536915974492, Int.negSucc 295233032292687, Int.negSucc 154549825670640, Int.ofNat 285124955744252,
    Int.negSucc 29430097029582, Int.negSucc 183062430674670, Int.ofNat 104897057424405, Int.ofNat 73841270285833, Int.negSucc 101631782685845, Int.ofNat 848702808709, Int.ofNat 59578561132183, Int.negSucc 31372150358211,
    Int.negSucc 12866303183916, Int.ofNat 27080679152998, Int.negSucc 16528934313328, Int.negSucc 6560156977733, Int.ofNat 14531468796515, Int.negSucc 5629107059783, Int.ofNat 2671548347139, Int.ofNat 1845386552911,
    Int.negSucc 3000366004672, Int.ofNat 1038649870720, Int.negSucc 1243210790056, Int.ofNat 109516057574, Int.negSucc 197964053525, Int.negSucc 11150385119, Int.negSucc 14973084355, Int.negSucc 3574296687
],
  [
    Int.negSucc 464157453806393664083, Int.ofNat 1142604221159677584427, Int.negSucc 1662678384248263827190, Int.ofNat 2190202644002571903557, Int.negSucc 2418452032079862119980, Int.ofNat 2195951041257006819910, Int.negSucc 1593498557725825534155, Int.ofNat 845938988007708259219,
    Int.negSucc 216064370042231773666, Int.negSucc 133468323201228514421, Int.ofNat 192675581344206348210, Int.negSucc 69013074753973003817, Int.negSucc 96100134650262773756, Int.ofNat 202242633412790522188, Int.negSucc 219807773261962504976, Int.ofNat 174044430071268236767,
    Int.negSucc 108331172512058807938, Int.ofNat 54379591389548303669, Int.negSucc 22474704399761869146, Int.ofNat 7946190425735383579, Int.negSucc 2261885007551042673, Int.negSucc 155840672251766830, Int.ofNat 1164420346136237803, Int.negSucc 1075703418354032824,
    Int.ofNat 351217290003973363, Int.ofNat 274301297782925325, Int.negSucc 385676325783288724, Int.ofNat 127517022480726853, Int.ofNat 116979563188881619, Int.negSucc 143086276932733323, Int.ofNat 26885978174137483, Int.ofNat 61258432110570729,
    Int.negSucc 51456574682103017, Int.negSucc 3873490505297097, Int.ofNat 31310599687336171, Int.negSucc 15685187395160492, Int.negSucc 9259983939938055, Int.ofNat 14378641958957295, Int.negSucc 2498481998502016, Int.negSucc 7260117793765038,
    Int.ofNat 5482740441511487, Int.ofNat 1475114550121012, Int.negSucc 4182341642498984, Int.ofNat 1334961848005681, Int.ofNat 1926138947827058, Int.negSucc 1885707687465677, Int.negSucc 247542469875166, Int.ofNat 1351451042439759,
    Int.negSucc 541547435738393, Int.negSucc 597132250706068, Int.ofNat 671959331383964, Int.ofNat 39462808641345, Int.negSucc 480277697116912, Int.ofNat 228814722042912, Int.ofNat 219806703035368, Int.negSucc 272334164478019,
    Int.negSucc 22200032887975, Int.ofNat 196521653346437, Int.negSucc 76129591488956, Int.negSucc 90598702946823, Int.ofNat 92548121591960, Int.ofNat 7225458528007, Int.negSucc 62708573819947, Int.ofNat 33594992456796,
    Int.ofNat 20972548499188, Int.negSucc 34520167499284, Int.ofNat 7941951791426, Int.ofNat 9244061527611, Int.negSucc 11035120746140, Int.ofNat 9650935326088, Int.ofNat 77310512571, Int.negSucc 2571894703086,
    Int.ofNat 1957172505667, Int.negSucc 2286140237081, Int.ofNat 450298430495, Int.negSucc 511824036910, Int.ofNat 20714441094, Int.negSucc 53396049177, Int.negSucc 4846785301, Int.negSucc 2548199992
],
  [
    Int.ofNat 669022653583846036841, Int.negSucc 1360468194082918953338, Int.ofNat 1390035068707923915988, Int.negSucc 1341361497398961645269, Int.ofNat 1145075965131848355538, Int.negSucc 803121976088955079916, Int.ofNat 397971298096486077810, Int.negSucc 50491446952007518243,
    Int.negSucc 144598250124467611946, Int.ofNat 164492430967942296333, Int.negSucc 60080008675260780640, Int.negSucc 81195301904964992115, Int.ofNat 183758363911767615525, Int.negSucc 214620702972967222069, Int.ofNat 184201850075764318243, Int.negSucc 125408205964671573926,
    Int.ofNat 69213216792657897802, Int.negSucc 31102066589754622597, Int.ofNat 11397064588048664719, Int.negSucc 3248076734413009210, Int.ofNat 165886889574813869, Int.ofNat 1052200747936329713, Int.negSucc 1234121380098234644, Int.ofNat 676236865703640007,
    Int.ofNat 55574290329418387, Int.negSucc 411442574824497618, Int.ofNat 289070808410826998, Int.ofNat 9471806953572555, Int.negSucc 162791668181224198, Int.ofNat 104856785130118137, Int.ofNat 20540517286155351, Int.negSucc 71122534868035598,
    Int.ofNat 32894736597027753, Int.ofNat 20079340002319126, Int.negSucc 30900300856080684, Int.ofNat 6696039640688254, Int.ofNat 14149540969653714, Int.negSucc 12145809931439833, Int.negSucc 1501955572845189, Int.ofNat 8205078737208479,
    Int.negSucc 3692889913952499, Int.negSucc 3001679701785149, Int.ofNat 3959764441275032, Int.negSucc 306469477013927, Int.negSucc 2347869610721015, Int.ofNat 1486008128706293, Int.ofNat 717607374662792, Int.negSucc 1352590599667060,
    Int.ofNat 251321864106906, Int.ofNat 748541323584013, Int.negSucc 570471454708463, Int.negSucc 187786427751319, Int.ofNat 496423016893416, Int.negSucc 139611699955897, Int.negSucc 279177057929269, Int.ofNat 241639174185781,
    Int.ofNat 76148730678169, Int.negSucc 203701739442557, Int.ofNat 46599005521754, Int.ofNat 113978074396987, Int.negSucc 86005668858164, Int.negSucc 31508457274371, Int.ofNat 68468076726475, Int.negSucc 16366909562004,
    Int.negSucc 27547243653536, Int.ofNat 26358416373708, Int.negSucc 8804260683310, Int.negSucc 10630210270918, Int.ofNat 15655744365000, Int.negSucc 4277829989633, Int.ofNat 545700663044, Int.ofNat 2348629129247,
    Int.negSucc 3232723053759, Int.ofNat 999321767208, Int.negSucc 1062527466558, Int.ofNat 106700858287, Int.negSucc 146050899937, Int.negSucc 3996664293, Int.negSucc 9590266334, Int.negSucc 1816878375
]
]

private def st_LHB_bx0_p2 : List (List Int) := [
  [
    Int.negSucc 252780068041271780557, Int.ofNat 490514660993710981417, Int.negSucc 440165657035530442424, Int.ofNat 346361754382441082898, Int.negSucc 213776603231961004933, Int.ofNat 69422691795398542808, Int.ofNat 44369426793293440967, Int.negSucc 90871023374835194735,
    Int.ofNat 59931195460140522186, Int.ofNat 25527279359861962946, Int.negSucc 121934145088264248098, Int.ofNat 187999331657807740601, Int.negSucc 203611676796937709662, Int.ofNat 174469621518165011275, Int.negSucc 122583658045467456275, Int.ofNat 71228340433680498773,
    Int.negSucc 34124378076474298584, Int.ofNat 13384690068838110422, Int.negSucc 4142497715515249060, Int.ofNat 550801437387896848, Int.ofNat 888877920313584517, Int.negSucc 1305707854180100323, Int.ofNat 941789211884609667, Int.negSucc 199267831840316177,
    Int.negSucc 349024643496165510, Int.ofNat 407247415723848906, Int.negSucc 131885405249450527, Int.negSucc 124615788345891455, Int.ofNat 163615138730932210, Int.negSucc 45933625812109030, Int.negSucc 59942032922035753, Int.ofNat 65608785873416465,
    Int.negSucc 8597624664770906, Int.negSucc 32079806034474474, Int.ofNat 25007404013236266, Int.ofNat 3370114644499876, Int.negSucc 16782058960797399, Int.ofNat 8029167301154782, Int.ofNat 5349903617487651, Int.negSucc 8018181462821694,
    Int.ofNat 1350810664457119, Int.ofNat 4193031450010181, Int.negSucc 3225376104420341, Int.negSucc 812874266183896, Int.ofNat 2516759825050057, Int.negSucc 887535259428726, Int.negSucc 1149464015327272, Int.ofNat 1206986888321727,
    Int.ofNat 97878205856550, Int.negSucc 843591799803955, Int.ofNat 399892336348573, Int.ofNat 345644848243054, Int.negSucc 468736288073366, Int.ofNat 15685950017939, Int.ofNat 324396363554059, Int.negSucc 179298208174400,
    Int.negSucc 138878836135483, Int.ofNat 190272903087208, Int.ofNat 3617278421634, Int.negSucc 124275643698251, Int.ofNat 57727567347239, Int.ofNat 44466814342874, Int.negSucc 59659713275626, Int.ofNat 11522695685382,
    Int.ofNat 30920076911091, Int.negSucc 30642200046703, Int.negSucc 118191653808, Int.ofNat 14734420454275, Int.negSucc 9858179689951, Int.ofNat 6565981954740, Int.ofNat 1423834121913, Int.negSucc 3396861956000,
    Int.ofNat 1738632633562, Int.negSucc 1895440566068, Int.ofNat 304071938308, Int.negSucc 346047755638, Int.ofNat 6315662060, Int.negSucc 29548010421, Int.negSucc 3547880501, Int.negSucc 1014724235
],
  [
    Int.ofNat 32870199070707651631, Int.negSucc 59537970131029035613, Int.ofNat 42078906444006058541, Int.negSucc 17845546326290262705, Int.negSucc 3927715972570139677, Int.ofNat 10745646470725237901, Int.ofNat 7527098593056893465, Int.negSucc 51752231070571789610,
    Int.ofNat 110431459775786689551, Int.negSucc 163678836943684313521, Int.ofNat 192614492387328972753, Int.negSucc 188533508931442017235, Int.ofNat 156254840899605661003, Int.negSucc 110079243168891544183, Int.ofNat 65605808976781011381, Int.negSucc 32744860867953487423,
    Int.ofNat 13511453181309548463, Int.negSucc 4447705069573724065, Int.ofNat 774018280667191015, Int.ofNat 740781635742850262, Int.negSucc 1300346817480906651, Int.ofNat 1115424456908246723, Int.negSucc 435899799065627911, Int.negSucc 226724018198895103,
    Int.ofNat 463304409415576409, Int.negSucc 271621317047178382, Int.negSucc 39900640679473159, Int.ofNat 184844445064086995, Int.negSucc 117190914930977763, Int.negSucc 18861544708143992, Int.ofNat 79880717319601296, Int.negSucc 44376698132726990,
    Int.negSucc 15978100063464874, Int.ofNat 36258816631701813, Int.negSucc 14154266259077604, Int.negSucc 12374150231094702, Int.ofNat 16170815482565419, Int.negSucc 2572323188086100, Int.negSucc 8231982156037462, Int.ofNat 6550938419877338,
    Int.ofNat 1181916655403244, Int.negSucc 4775202532065927, Int.ofNat 2053055187713104, Int.ofNat 1822496916838201, Int.negSucc 2371740122794866, Int.ofNat 185769847029174, Int.ofNat 1442563486895045, Int.negSucc 928459494870882,
    Int.negSucc 429690363128958, Int.ofNat 846323668103781, Int.negSucc 191168268080269, Int.negSucc 459147638973678, Int.ofNat 395199385071435, Int.ofNat 98887016974100, Int.negSucc 336727762465150, Int.ofNat 107423809688521,
    Int.ofNat 181342843812297, Int.negSucc 163912241189334, Int.negSucc 39815387795296, Int.ofNat 128635435169699, Int.negSucc 41232814861811, Int.negSucc 62183278876361, Int.ofNat 60052123959011, Int.ofNat 6520180780433,
    Int.negSucc 38075219547786, Int.ofNat 18782824340353, Int.ofNat 2143834326994, Int.negSucc 12956648224950, Int.ofNat 13766347400485, Int.negSucc 1691717716182, Int.negSucc 1719945405665, Int.ofNat 2423090313628,
    Int.negSucc 2908258779083, Int.ofNat 693192667403, Int.negSucc 732815876320, Int.ofNat 45886326152, Int.negSucc 80585628412, Int.negSucc 5612005334, Int.negSucc 3879105212, Int.negSucc 1151873877
],
  [
    Int.negSucc 28931369563962166507, Int.ofNat 58885026383138906584, Int.negSucc 62594633818367598692, Int.ofNat 70752696406358528206, Int.negSucc 85502122337027201810, Int.ofNat 107801151426882170064, Int.negSucc 135530377444985915793, Int.ofNat 162641087774645170923,
    Int.negSucc 180592879135667639074, Int.ofNat 181925715044451419776, Int.negSucc 164087629936935834776, Int.ofNat 131076016134728129484, Int.negSucc 91694231602546390928, Int.ofNat 55436776096895285124, Int.negSucc 28518025716400958325, Int.ofNat 12249036413816815851,
    Int.negSucc 4196750297904397435, Int.ofNat 766480565963487327, Int.ofNat 689772082008814469, Int.negSucc 1279531570242901897, Int.ofNat 1202879752576149497, Int.negSucc 607218645461139975, Int.negSucc 94469700004140804, Int.ofNat 465495109177302916,
    Int.negSucc 381081779720159654, Int.ofNat 65075501313430703, Int.ofNat 166669889807073405, Int.negSucc 173313088606715649, Int.ofNat 39904617370513906, Int.ofNat 69618097839721802, Int.negSucc 74395614912959699, Int.ofNat 13025758815979348,
    Int.ofNat 34243623364010631, Int.negSucc 31133820016803226, Int.ofNat 686319132925199, Int.ofNat 18097901150035604, Int.negSucc 12150230643954009, Int.negSucc 3183435284056471, Int.ofNat 9429764201627609, Int.negSucc 3913698513968824,
    Int.negSucc 3462292193973533, Int.ofNat 4553423899616498, Int.negSucc 554825030106266, Int.negSucc 2561739528036358, Int.ofNat 1884142519723421, Int.ofNat 553237119037171, Int.negSucc 1561004863987806, Int.ofNat 529800675109209,
    Int.ofNat 726288140379701, Int.negSucc 760774487864210, Int.negSucc 43893785072990, Int.ofNat 541022683724787, Int.negSucc 286315359728135, Int.negSucc 219022778317694, Int.ofNat 327065535852163, Int.negSucc 19201339880897,
    Int.negSucc 221221072946469, Int.ofNat 124324892451252, Int.ofNat 89340446271180, Int.negSucc 124681417256383, Int.ofNat 3676441508180, Int.ofNat 72685481687491, Int.negSucc 40826591565297, Int.negSucc 14948318805515,
    Int.ofNat 34175997114259, Int.negSucc 20127397720907, Int.negSucc 8289927483978, Int.ofNat 17683221979310, Int.negSucc 7044007880801, Int.ofNat 2752553514609, Int.ofNat 2422284569188, Int.negSucc 3681559684043,
    Int.ofNat 1330779190945, Int.negSucc 1389393837500, Int.ofNat 155736683798, Int.negSucc 198403127604, Int.negSucc 5117962264, Int.negSucc 12645526311, Int.negSucc 2564829629, Int.negSucc 183413794
],
  [
    Int.ofNat 71627940905797363547, Int.negSucc 144598661551326095834, Int.ofNat 148528957492095283767, Int.negSucc 154643649859107862282, Int.ofNat 161935610000954176425, Int.negSucc 168456666832932645956, Int.ofNat 171278518128643460250, Int.negSucc 167110561653628134405,
    Int.ofNat 153587507636994292992, Int.negSucc 130663675680549869961, Int.ofNat 101211821155896876254, Int.negSucc 70231304830625995494, Int.ofNat 42922141955012189787, Int.negSucc 22672358901831635037, Int.ofNat 10095832128110839018, Int.negSucc 3547692432652688930,
    Int.ofNat 574065630402154246, Int.ofNat 741554004810488502, Int.negSucc 1279879416565021952, Int.ofNat 1229266991246621320, Int.negSucc 695193382644582652, Int.ofNat 2919458834945336, Int.ofNat 441981265511981804, Int.negSucc 450998407434956097,
    Int.ofNat 162921260741504299, Int.ofNat 122779064353529729, Int.negSucc 204925212567551464, Int.ofNat 100322525930561985, Int.ofNat 38978810708952783, Int.negSucc 89802017200614157, Int.ofNat 45923763524794188, Int.ofNat 18702862358566142,
    Int.negSucc 40816711955592862, Int.ofNat 17954985976023082, Int.ofNat 11908985782636097, Int.negSucc 18975650618207813, Int.ofNat 5530390493763406, Int.ofNat 7925877869949933, Int.negSucc 8577956648396389, Int.ofNat 600877863267863,
    Int.ofNat 4992107174061024, Int.negSucc 3498815175595570, Int.negSucc 996266853855864, Int.ofNat 2843482345015863, Int.negSucc 1097461065075005, Int.negSucc 1192290167372325, Int.ofNat 1433411419858175, Int.negSucc 52482305063315,
    Int.negSucc 913664548648549, Int.ofNat 563408011458651, Int.ofNat 277480445684280, Int.negSucc 544714322601240, Int.ofNat 132108283760872, Int.ofNat 307208531731189, Int.negSucc 270123191829023, Int.negSucc 72016795219842,
    Int.ofNat 227478660686840, Int.negSucc 65840237407124, Int.negSucc 117094836282312, Int.ofNat 102501398774623, Int.ofNat 17978008362386, Int.negSucc 75316161793744, Int.ofNat 34609979145569, Int.ofNat 27950066595292,
    Int.negSucc 39532110618997, Int.ofNat 7022833391860, Int.ofNat 12456126860957, Int.negSucc 12622023884254, Int.ofNat 9813999649276, Int.ofNat 777915514340, Int.negSucc 3374529753711, Int.ofNat 2146381717224,
    Int.negSucc 2335179660172, Int.ofNat 403410212748, Int.negSucc 443081178750, Int.ofNat 7261494747, Int.negSucc 36580984376, Int.negSucc 5019037946, Int.negSucc 1001841731, Int.negSucc 622477652
],
  [
    Int.negSucc 80000868327342516852, Int.ofNat 159700872761378119084, Int.negSucc 158610926443174860467, Int.ofNat 156176363997840534510, Int.negSucc 151515553891734544898, Int.ofNat 143562271894475518898, Int.negSucc 131374577651668565324, Int.ofNat 114599575594393291952,
    Int.negSucc 93923561346171057265, Int.ofNat 71216026077006098609, Int.negSucc 49142590095000244917, Int.ofNat 30311944414140375789, Int.negSucc 16356698952293579793, Int.ofNat 7458611155581096273, Int.negSucc 2579206454022191292, Int.ofNat 206909757257513613,
    Int.ofNat 883193182716797284, Int.negSucc 1298863525213827706, Int.ofNat 1202697972921322465, Int.negSucc 695086301729752993, Int.ofNat 38410553267484591, Int.ofNat 421411755087126143, Int.negSucc 486515119389172076, Int.ofNat 235049432731431316,
    Int.ofNat 73126976169302108, Int.negSucc 214499689193392784, Int.ofNat 150275686263626509, Int.negSucc 1679970515592018, Int.negSucc 89113285894346019, Int.ofNat 74171500394214642, Int.negSucc 5675246674974290, Int.negSucc 40139412385408547,
    Int.ofNat 33799981229020494, Int.negSucc 776000040563133, Int.negSucc 19951834204453961, Int.ofNat 14635120808507900, Int.ofNat 2048073686260183, Int.negSucc 10428317506912439, Int.ofNat 5767138875760705, Int.ofNat 2697442048305725,
    Int.negSucc 5409611697340644, Int.ofNat 1778260722331694, Int.ofNat 2314316769480480, Int.negSucc 2606419069742582, Int.ofNat 141403205630063, Int.ofNat 1621815313872040, Int.negSucc 1090197205818175, Int.negSucc 419017167262407,
    Int.ofNat 970066959170381, Int.negSucc 298896965514791, Int.negSucc 464975381444522, Int.ofNat 486858840492917, Int.ofNat 24963519248436, Int.negSucc 363214898778535, Int.ofNat 193632983041350, Int.ofNat 152695348852323,
    Int.negSucc 219123604295747, Int.ofNat 9467714222632, Int.ofNat 144485365210456, Int.negSucc 81183196119527, Int.negSucc 52631584570541, Int.ofNat 77865425161772, Int.negSucc 9180794541775, Int.negSucc 37308157644763,
    Int.ofNat 27963149642044, Int.negSucc 4931084503510, Int.negSucc 13945050166942, Int.ofNat 16933954522413, Int.negSucc 3300033483563, Int.negSucc 878949003713, Int.ofNat 2793675840739, Int.negSucc 3403435570420,
    Int.ofNat 870864405569, Int.negSucc 896963246299, Int.ofNat 54044458885, Int.negSucc 95434280837, Int.negSucc 8183213483, Int.negSucc 3868095835, Int.negSucc 1493264954, Int.ofNat 68298374
],
  [
    Int.ofNat 58808881382050153862, Int.negSucc 116498768583720155825, Int.ofNat 113091295318774565183, Int.negSucc 107269398536979895512, Int.ofNat 98909615160795895897, Int.negSucc 88020009289805474899, Int.ofNat 74898226813366853267, Int.negSucc 60258811635785786409,
    Int.ofNat 45238506400515924967, Int.negSucc 31208863388019707154, Int.ofNat 19417877087377859457, Int.negSucc 10607185768425568453, Int.ofNat 4809704555876260797, Int.negSucc 1455008592278401995, Int.negSucc 277046129885742855, Int.ofNat 1074267473753696221,
    Int.negSucc 1308525429883665328, Int.ofNat 1115855743641151987, Int.negSucc 607459905338705180, Int.ofNat 2877935766179054, Int.ofNat 421505551354516996, Int.negSucc 496939832560878685, Int.ofNat 272472681948348846, Int.ofNat 35673885469821560,
    Int.negSucc 211690238999764150, Int.ofNat 184482680580302109, Int.negSucc 41214234081503762, Int.negSucc 76998972332565325, Int.ofNat 93155362668356270, Int.negSucc 32258476134686228, Int.negSucc 30282328302143772, Int.ofNat 44170183591243436,
    Int.negSucc 16214828653054888, Int.negSucc 14621509559262573, Int.ofNat 20974305581720808, Int.negSucc 6404426710451282, Int.negSucc 8393652941463571, Int.ofNat 9936221041910151, Int.negSucc 1669724934532904, Int.negSucc 5130781397078747,
    Int.ofNat 4532547311015467, Int.ofNat 268936786048574, Int.negSucc 3084218970733349, Int.ofNat 1832839512985870, Int.ofNat 824462499755070, Int.negSucc 1739676360312854, Int.ofNat 546097387419043, Int.ofNat 824228889525169,
    Int.negSucc 863618594051117, Int.negSucc 22323553535654, Int.ofNat 591785386647066, Int.negSucc 352582675909625, Int.negSucc 194844275245409, Int.ofNat 370858767416391, Int.negSucc 79045212516857, Int.negSucc 222111087155432,
    Int.ofNat 176326297309690, Int.ofNat 61742356019532, Int.negSucc 148354221460686, Int.ofNat 35681967073022, Int.ofNat 70994555663678, Int.negSucc 61070077661701, Int.negSucc 2542961846813, Int.ofNat 39741930575408,
    Int.negSucc 29414246952438, Int.negSucc 5872096129091, Int.ofNat 19081945768444, Int.negSucc 9444385167673, Int.ofNat 4574863476433, Int.ofNat 2544238244867, Int.negSucc 4095816155024, Int.ofNat 1604734821799,
    Int.negSucc 1638925423254, Int.ofNat 179615638599, Int.negSucc 226447468514, Int.negSucc 9334273965, Int.negSucc 12484070112, Int.negSucc 3281518958, Int.ofNat 7506107, Int.negSucc 269686752
],
  [
    Int.negSucc 32823964701172727217, Int.ofNat 64642471594618702406, Int.negSucc 61660709825966120711, Int.ofNat 56817702125516375918, Int.negSucc 50338554950931958721, Int.ofNat 42593190277533720483, Int.negSucc 34113588022200598636, Int.ofNat 25565605873431791289,
    Int.negSucc 17656518597024435924, Int.ofNat 10989267867169622863, Int.negSucc 5914889706192338642, Int.ofNat 2457686329026299825, Int.negSucc 363271412331148805, Int.negSucc 748563501516598961, Int.ofNat 1214411852127861584, Int.negSucc 1241355811598267777,
    Int.ofNat 942398768872295587, Int.negSucc 435925163082643834, Int.negSucc 94424506016594988, Int.ofNat 441922784139382143, Int.negSucc 486516021706908119, Int.ofNat 272496062908262887, Int.ofNat 21863760127968731, Int.negSucc 207034867029755896,
    Int.ofNat 203354083233159696, Int.negSucc 71302169218835977, Int.negSucc 60926520665924296, Int.ofNat 102833179618256994, Int.negSucc 55557550453804861, Int.negSucc 15215869102871450, Int.ofNat 47825315761515391, Int.negSucc 30609451522805294,
    Int.negSucc 4782424841160560, Int.ofNat 22889802631421536, Int.negSucc 14876414990886596, Int.negSucc 2985713847837823, Int.ofNat 11580064610924850, Int.negSucc 6611983783757993, Int.negSucc 2559355073504982, Int.ofNat 6037097966248089,
    Int.negSucc 2574752024443920, Int.negSucc 2122996885558812, Int.ofNat 3096258597322361, Int.negSucc 697531587252138, Int.negSucc 1563654206977115, Int.ofNat 1491910748955232, Int.ofNat 80277441121741, Int.negSucc 1048888158570859,
    Int.ofNat 599701755480904, Int.ofNat 324845637437823, Int.negSucc 603684309374820, Int.ofNat 162953827441823, Int.ofNat 317122027578430, Int.negSucc 317332881359314, Int.negSucc 36965766259909, Int.ofNat 250200968567969,
    Int.negSucc 112679034928887, Int.negSucc 110151314823579, Int.ofNat 135049960667225, Int.negSucc 3110073469460, Int.negSucc 86494887409493, Int.ofNat 52549373492357, Int.ofNat 24965197852318, Int.negSucc 46265336366278,
    Int.ofNat 12996097964336, Int.ofNat 10736938947968, Int.negSucc 15081734270960, Int.ofNat 12386977852541, Int.ofNat 402349538271, Int.negSucc 3517876187139, Int.ofNat 2511840701544, Int.negSucc 2676752361863,
    Int.ofNat 455199544649, Int.negSucc 490627171156, Int.ofNat 418299129, Int.negSucc 35521452783, Int.negSucc 6512234171, Int.negSucc 460681976, Int.negSucc 682612534, Int.ofNat 74726651
],
  [
    Int.ofNat 14721486959670192140, Int.negSucc 28838799939748262790, Int.ofNat 27072816054413961390, Int.negSucc 24284532821516857125, Int.ofNat 20703986979851823739, Int.negSucc 16640449105803274551, Int.ofNat 12455028971294272753, Int.negSucc 8513209268580684822,
    Int.ofNat 5123184449168393423, Int.negSucc 2478026787712451281, Int.ofNat 626851475362422516, Int.ofNat 507582199213814126, Int.negSucc 1071083486889587944, Int.ofNat 1212030912653151481, Int.negSucc 1046617487077202347, Int.ofNat 671117235175278217,
    Int.negSucc 198516682793587627, Int.negSucc 226934579053403658, Int.ofNat 465602190689369009, Int.negSucc 450974564800614828, Int.ofNat 235019207880874842, Int.ofNat 35669389211035829, Int.negSucc 207032085432571145, Int.ofNat 209251336266037370,
    Int.negSucc 87265519034696460, Int.negSucc 48077926165864379, Int.ofNat 106126480077091710, Int.negSucc 72624248067698882, Int.ofNat 404317922252163, Int.ofNat 46169018566579940, Int.negSucc 41571255148068245, Int.ofNat 6836169973123695,
    Int.ofNat 20565805403534587, Int.negSucc 21351018854960705, Int.ofNat 4231451467801517, Int.ofNat 10225392557380563, Int.negSucc 10609782871060094, Int.ofNat 1529014642364634, Int.ofNat 5653460384918601, Int.negSucc 5139489345412377,
    Int.ofNat 44486805418887, Int.ofNat 3311934219566036, Int.negSucc 2337548839593524, Int.negSucc 551310378134503, Int.ofNat 1919188650532264, Int.negSucc 935973515956395, Int.negSucc 669071647108694, Int.ofNat 1067363771565154,
    Int.negSucc 233987941177727, Int.negSucc 562620586349373, Int.ofNat 520551854509284, Int.ofNat 44629236466129, Int.negSucc 398042360785848, Int.ofNat 223877956601236, Int.ofNat 152172631981039, Int.negSucc 252395879440328,
    Int.ofNat 34758859970940, Int.ofNat 157356910335404, Int.negSucc 107751993703412, Int.negSucc 46928046838829, Int.ofNat 91402807199238, Int.negSucc 20871214033686, Int.negSucc 37606183269238, Int.ofNat 35562121788196,
    Int.negSucc 9819684313957, Int.negSucc 15375304570113, Int.ofNat 19631900546521, Int.negSucc 4360051648485, Int.negSucc 570794536113, Int.ofNat 3216797161540, Int.negSucc 3831447823892, Int.ofNat 967467213737,
    Int.negSucc 970951660970, Int.ofNat 42567251662, Int.negSucc 91151868236, Int.negSucc 11363944463, Int.negSucc 2336385579, Int.negSucc 1615332217, Int.ofNat 158319499, Int.negSucc 88395326
]
]

private def st_LHB_bx0_p3 : List (List Int) := [
  [
    Int.negSucc 5194097669651900124, Int.ofNat 10102017302281163370, Int.negSucc 9274854826268148889, Int.ofNat 7997368037285466387, Int.negSucc 6409333675709149279, Int.ofNat 4681946308406109168, Int.negSucc 2993710084694865561, Int.ofNat 1502654643991617905,
    Int.negSucc 321545304911523833, Int.negSucc 496329400845860672, Int.ofNat 955004061808624969, Int.negSucc 1099289626891532819, Int.ofNat 993760156826965754, Int.negSucc 710113644265656982, Int.ofNat 328139048821231005, Int.ofNat 58557401001935133,
    Int.negSucc 348964990675789875, Int.ofNat 463173365205852386, Int.negSucc 381086229030789912, Int.ofNat 162940075047461791, Int.ofNat 73124338749451344, Int.negSucc 211692084863372067, Int.ofNat 203356410148934740, Int.negSucc 87268027663200103,
    Int.negSucc 43260523003318500, Int.ofNat 106622709854040009, Int.negSucc 82640281510987146, Int.ofNat 12771785626175039, Int.ofNat 42023504369740463, Int.negSucc 48506613214440044, Int.ofNat 17669661967444288, Int.ofNat 15492385075588908,
    Int.negSucc 25041841717070239, Int.ofNat 11505128887749423, Int.ofNat 6484101683073495, Int.negSucc 12738469505955113, Int.ofNat 6024018470432437, Int.ofNat 3497585084604266, Int.negSucc 6595534687363906, Int.ofNat 2729240283622496,
    Int.ofNat 2284806544853174, Int.negSucc 3459255519481799, Int.ofNat 980675406901904, Int.ofNat 1579323620200740, Int.negSucc 1764727937567488, Int.ofNat 169024638562127, Int.ofNat 1081944850996234, Int.negSucc 835975796890355,
    Int.negSucc 181331244405197, Int.ofNat 679017426211881, Int.negSucc 324350142956690, Int.negSucc 251313831782025, Int.ofNat 396405458222686, Int.negSucc 78560717119840, Int.negSucc 239823198386746, Int.ofNat 201100955634833,
    Int.ofNat 55612195827350, Int.negSucc 167655852314711, Int.ofNat 54040542953346, Int.ofNat 74526586796015, Int.negSucc 76506541173468, Int.ofNat 3906663262270, Int.ofNat 45900198860275, Int.negSucc 36121102154612,
    Int.negSucc 5309547572081, Int.ofNat 21158299821220, Int.negSucc 11243101685150, Int.ofNat 5451718077797, Int.ofNat 2965121871152, Int.negSucc 4604770411500, Int.ofNat 1772776921402, Int.negSucc 1750109831802,
    Int.ofNat 159741639772, Int.negSucc 213427286579, Int.negSucc 16345527269, Int.negSucc 8284102580, Int.negSucc 3562201716, Int.ofNat 284545201, Int.negSucc 232372620, Int.ofNat 32132037
],
  [
    Int.ofNat 1114299712210773528, Int.negSucc 2120353963065480357, Int.ofNat 1811424163353367785, Int.negSucc 1346616475898919654, Int.ofNat 792652208338264619, Int.negSucc 227022553724997100, Int.negSucc 274983601130291620, Int.ofNat 652950457246791121,
    Int.negSucc 870266203174704293, Int.ofNat 917625594435951382, Int.negSucc 810649474420014969, Int.ofNat 584492179426012191, Int.negSucc 288437023390439045, Int.negSucc 17983029736833574, Int.ofNat 270334928841618668, Int.negSucc 410827688635524797,
    Int.ofNat 407199981149675739, Int.negSucc 271599345389114104, Int.ofNat 65053124928639589, Int.ofNat 122774748135010001, Int.negSucc 214495130420323852, Int.ofNat 184483534430035745, Int.negSucc 71300011341665610, Int.negSucc 48078087181127331,
    Int.ofNat 106620677351557652, Int.negSucc 85883656252188172, Int.ofNat 19497259305422231, Int.ofNat 38187112824024219, Int.negSucc 52120473589524336, Int.ofNat 26014704010961352, Int.ofNat 9627820837505991, Int.negSucc 26230978300599545,
    Int.ofNat 17575498651288907, Int.ofNat 1576952163914401, Int.negSucc 12881740578599924, Int.ofNat 9909929206560270, Int.ofNat 214273185141200, Int.negSucc 6656660145094199, Int.ofNat 5168188119824515, Int.ofNat 325346155642545,
    Int.negSucc 3668613852986804, Int.ofNat 2548536331519127, Int.ofNat 541642619939245, Int.negSucc 2083627677087633, Int.ofNat 1149932398251663, Int.ofNat 582252425148673, Int.negSucc 1193418563823697, Int.ofNat 422285873141896,
    Int.ofNat 523508301815691, Int.negSucc 632670056918501, Int.ofNat 73992822214900, Int.ofNat 383807979435655, Int.negSucc 318309981788358, Int.negSucc 64225418150872, Int.ofNat 276466521083071, Int.negSucc 123478654987164,
    Int.negSucc 123279624336982, Int.ofNat 156695126866813, Int.negSucc 7538658087449, Int.negSucc 100031883715884, Int.ofNat 63154868594552, Int.ofNat 27288760024442, Int.negSucc 53100795300784, Int.ofNat 16053678330095,
    Int.ofNat 11660069793084, Int.negSucc 17566162167339, Int.ofNat 13920434384389, Int.ofNat 729452558288, Int.negSucc 4120147927302, Int.ofNat 2802078003199, Int.negSucc 2852713657575, Int.ofNat 422217349949,
    Int.negSucc 458722351486, Int.negSucc 15327063406, Int.negSucc 24616833336, Int.negSucc 7274548099, Int.ofNat 370129093, Int.negSucc 577727421, Int.ofNat 80751123, Int.negSucc 19991360
],
  [
    Int.ofNat 148251583427410581, Int.negSucc 322119271014196781, Int.ofNat 392519420238210340, Int.negSucc 489776634841247214, Int.ofNat 588054753317263489, Int.negSucc 659148631120786715, Int.ofNat 678459271932369977, Int.negSucc 630590116648865368,
    Int.ofNat 512871678294198696, Int.negSucc 336640712681154604, Int.ofNat 125814381227274086, Int.ofNat 86250496917857589, Int.negSucc 261828946844215831, Int.ofNat 365730153464208832, Int.negSucc 374716821947878002, Int.ofNat 287630971318394129,
    Int.negSucc 131910502655719330, Int.negSucc 39839823907546521, Int.ofNat 166671269352041975, Int.negSucc 204928846892897149, Int.ofNat 150277308255699569, Int.negSucc 41216035256103337, Int.negSucc 60928308236468574, Int.ofNat 106128132578331389,
    Int.negSucc 82639758660356572, Int.ofNat 19496611085968961, Int.ofNat 36659537283951379, Int.negSucc 53540416331799221, Int.ofNat 31154561635443626, Int.ofNat 4724868323963147, Int.negSucc 25868206934802993, Int.ofNat 21901613310329758,
    Int.negSucc 3316885440228770, Int.negSucc 11568458632415245, Int.ofNat 12611247973510403, Int.negSucc 3384190230651147, Int.negSucc 5480529812597760, Int.ofNat 6844820468534102, Int.negSucc 2002121394066838, Int.negSucc 2935368908720266,
    Int.ofNat 3674303498867296, Int.negSucc 892031355552154, Int.negSucc 1776564463661558, Int.ofNat 1932983282392682, Int.negSucc 250024929060669, Int.negSucc 1132837977534255, Int.ofNat 995007900846889, Int.ofNat 77283147521925,
    Int.negSucc 730788302721134, Int.ofNat 449673192279443, Int.ofNat 183889223329255, Int.negSucc 443619543796717, Int.ofNat 181004751468878, Int.ofNat 201994529409331, Int.negSucc 267255358961742, Int.ofNat 19398010306192,
    Int.ofNat 180689912859406, Int.negSucc 116892224992846, Int.negSucc 56617760266019, Int.ofNat 104481487034731, Int.negSucc 23456209519459, Int.negSucc 43739139802548, Int.ofNat 41369902894397, Int.negSucc 10422310679527,
    Int.negSucc 18442304574116, Int.ofNat 22027652923431, Int.negSucc 4312928234645, Int.negSucc 1279843634685, Int.ofNat 3727107337944, Int.negSucc 4145545885065, Int.ofNat 922822731672, Int.negSucc 907155866508,
    Int.ofNat 7819155656, Int.negSucc 64763551497, Int.negSucc 13623408546, Int.ofNat 44004595, Int.negSucc 1358910939, Int.ofNat 190442566, Int.negSucc 53561134, Int.ofNat 7403374
],
  [
    Int.negSucc 192169295049267441, Int.ofNat 381131197860212803, Int.negSucc 369691122919626530, Int.ofNat 345286026985788144, Int.negSucc 301979834349452660, Int.ofNat 235155787454319722, Int.negSucc 143893256267206273, Int.ofNat 32859789382618782,
    Int.ofNat 87172405813592334, Int.negSucc 200078199809278696, Int.ofNat 286879249078014443, Int.negSucc 329393070151153394, Int.ofNat 315201490088601014, Int.negSucc 242663995083212517, Int.ofNat 124929542786938949, Int.ofNat 9957636378219730,
    Int.negSucc 124713064359400807, Int.ofNat 184864973636004835, Int.negSucc 173314163904255522, Int.ofNat 100320620866233136, Int.negSucc 1678991185365854, Int.negSucc 76998078996820517, Int.ofNat 102831585061097177, Int.negSucc 72624296692338703,
    Int.ofNat 12772633529559412, Int.ofNat 38186996579944190, Int.negSucc 53540519033737108, Int.ofNat 32886749858667763, Int.ofNat 1982873249642434, Int.negSucc 25109382197012357, Int.ofNat 24514519975201884, Int.negSucc 7316977034670137,
    Int.negSucc 9619009683321485, Int.ofNat 14126435342241891, Int.negSucc 6623172485266977, Int.negSucc 3529702423306119, Int.ofNat 7601899995425015, Int.negSucc 4212365103901902, Int.negSucc 1523528061348476, Int.ofNat 4109629009033668,
    Int.negSucc 2340440380753985, Int.negSucc 908113266604668, Int.ofNat 2290459770490262, Int.negSucc 1160602245585024, Int.negSucc 661689130729185, Int.ofNat 1301603789389171, Int.negSucc 509436711144761, Int.negSucc 532409491858277,
    Int.ofNat 725219176985056, Int.negSucc 147331024706540, Int.negSucc 390519121239561, Int.ofNat 382337367294232, Int.ofNat 4496923410959, Int.negSucc 284126477898328, Int.ofNat 188549705449274, Int.ofNat 88277197241995,
    Int.negSucc 186557211134814, Int.ofNat 48449573091402, Int.ofNat 91697798758315, Int.negSucc 85418337468845, Int.negSucc 1074040508010, Int.ofNat 54919560854806, Int.negSucc 39129239042179, Int.negSucc 8630715501801,
    Int.ofNat 24842872816470, Int.negSucc 11914420225757, Int.ofNat 4738695788260, Int.ofNat 3849469540448, Int.negSucc 5215861508397, Int.ofNat 1745392696450, Int.negSucc 1649882645467, Int.ofNat 87144474677,
    Int.negSucc 154524223884, Int.negSucc 22964580238, Int.negSucc 1846487582, Int.negSucc 3022848620, Int.ofNat 420193599, Int.negSucc 136936221, Int.ofNat 19726205, Int.negSucc 2673725
],
  [
    Int.negSucc 35313108853967574, Int.ofNat 76023663772636164, Int.negSucc 92059393849065075, Int.ofNat 118060831252364754, Int.negSucc 152319130240116787, Int.ofNat 191462737253332911, Int.negSucc 230068497028784210, Int.ofNat 260757665261862618,
    Int.negSucc 275091347424695349, Int.ofNat 265169062988608671, Int.negSucc 225950250460279720, Int.ofNat 157611437765299634, Int.negSucc 67532826033527731, Int.negSucc 29418783369160043, Int.ofNat 112881537555741263, Int.negSucc 162199814692812326,
    Int.ofNat 163590174952611966, Int.negSucc 117200616705547010, Int.ofNat 39902527006214986, Int.ofNat 38978403214233322, Int.negSucc 89113683698096869, Int.ofNat 93156722872617365, Int.negSucc 55556913074274759, Int.ofNat 403706453263375,
    Int.ofNat 42023296882484876, Int.negSucc 52120485884276691, Int.ofNat 31154585055279897, Int.ofNat 1983025134473563, Int.negSucc 24769945070909339, Int.ofNat 25702389688388515, Int.negSucc 9855060487933271, Int.negSucc 7827485788525730,
    Int.ofNat 14775945600113222, Int.negSucc 9117339561747675, Int.negSucc 1409770941580675, Int.ofNat 7589430786878127, Int.negSucc 5992538301711304, Int.ofNat 185732610318450, Int.ofNat 3910876116274121, Int.negSucc 3500928368012533,
    Int.ofNat 287328701424149, Int.ofNat 2157587704651229, Int.negSucc 1938880237930589, Int.ofNat 79307981190864, Int.ofNat 1260875173292120, Int.negSucc 1041486677448387, Int.negSucc 81478637120581, Int.ofNat 786553834993456,
    Int.negSucc 514181490605591, Int.negSucc 165121628594254, Int.ofNat 469910153259017, Int.negSucc 234493242663400, Int.negSucc 165043855093424, Int.ofNat 295757195176410, Int.negSucc 81053441727792, Int.negSucc 164745372790167,
    Int.ofNat 161487251239681, Int.ofNat 14912795702350, Int.negSucc 118935551035619, Int.ofNat 62026555244974, Int.ofNat 39695835638708, Int.negSucc 60583226357212, Int.ofNat 13694780038007, Int.ofNat 16994299032517,
    Int.negSucc 19827610862945, Int.ofNat 13676689208139, Int.ofNat 2135930278248, Int.negSucc 5291379093779, Int.ofNat 2891666480605, Int.negSucc 2750165707548, Int.ofNat 283214638020, Int.negSucc 338498845437,
    Int.negSucc 33472293572, Int.negSucc 8292917500, Int.negSucc 6347990044, Int.ofNat 860377777, Int.negSucc 333832728, Int.ofNat 50094358, Int.negSucc 7113239, Int.ofNat 765832
],
  [
    Int.ofNat 109751546589767347, Int.negSucc 219505768835530129, Int.ofNat 219062754035200988, Int.negSucc 216908285137217133, Int.ofNat 211000107082307698, Int.negSucc 198790971305353120, Int.ofNat 177583291619861686, Int.negSucc 145204322687832760,
    Int.ofNat 100834642320983841, Int.negSucc 45962862167523494, Int.negSucc 14854374766579928, Int.ofNat 73850138324202578, Int.negSucc 120847934348122101, Int.ofNat 145459457393538310, Int.negSucc 140244809877243151, Int.ofNat 104375465143425811,
    Int.negSucc 45863086486556741, Int.negSucc 18875082435789263, Int.ofNat 69621402420020635, Int.negSucc 89800142806821937, Int.ofNat 74170466843462575, Int.negSucc 32259342418243982, Int.negSucc 15215286026147755, Int.ofNat 46169089196235069,
    Int.negSucc 48506803839325074, Int.ofNat 26014834188204516, Int.ofNat 4724826017890966, Int.negSucc 25109443250891074, Int.ofNat 25702475484649233, Int.negSucc 10708778951643629, Int.negSucc 6780153742833288, Int.ofNat 14930444906412451,
    Int.negSucc 10747610791970150, Int.ofNat 393060225571456, Int.ofNat 7135355861963093, Int.negSucc 7195903511169426, Int.ofNat 1843456055226882, Int.ofNat 3282110314950063, Int.negSucc 4240008887306323, Int.ofNat 1508105008339977,
    Int.ofNat 1620518926499279, Int.negSucc 2428448685010417, Int.ofNat 904939897979750, Int.ofNat 922958121005980, Int.negSucc 1374921469615729, Int.ofNat 466361875834246, Int.ofNat 603283034009632, Int.negSucc 790189933963313,
    Int.ofNat 170075502681391, Int.ofNat 415006915703630, Int.negSucc 429367375597336, Int.ofNat 33735324808087, Int.ofNat 290016414997593, Int.negSucc 239754299758752, Int.negSucc 50229368932427, Int.ofNat 211752521255300,
    Int.negSucc 96728176484456, Int.negSucc 89301999154270, Int.ofNat 114442413004088, Int.negSucc 10135649560491, Int.negSucc 58291962649344, Int.ofNat 42984663522986, Int.negSucc 4094219019623, Int.negSucc 23529568646002,
    Int.ofNat 23391420368221, Int.negSucc 2453195774256, Int.negSucc 3308369185244, Int.ofNat 4165299717141, Int.negSucc 4169476132379, Int.ofNat 686887286747, Int.negSucc 685214617318, Int.negSucc 37745810417,
    Int.negSucc 26111769133, Int.negSucc 12559855686, Int.ofNat 1616353663, Int.negSucc 777270777, Int.ofNat 121541307, Int.negSucc 18081605, Int.ofNat 2002897, Int.negSucc 170918
],
  [
    Int.negSucc 31715356630677819, Int.ofNat 60921871438669196, Int.negSucc 53323124139960648, Int.ofNat 40578036027764181, Int.negSucc 22646331762323264, Int.negSucc 162720585109289, Int.ofNat 27009358713456854, Int.negSucc 56090863806681135,
    Int.ofNat 84512176860886959, Int.negSucc 108208119373895567, Int.ofNat 122450412173811531, Int.negSucc 122718041209734730, Int.ofNat 106126626256158882, Int.negSucc 72955898342091153, Int.ofNat 27796254751150793, Int.ofNat 20371886443475039,
    Int.negSucc 59913153383825826, Int.ofNat 79874375934348968, Int.negSucc 74394032257094908, Int.ofNat 45924593411695264, Int.negSucc 5675276080933804, Int.negSucc 30282963390864049, Int.ofNat 47825272784802245, Int.negSucc 41571073644613982,
    Int.ofNat 17669617665341370, Int.ofNat 9627933364632523, Int.negSucc 25868178592785339, Int.ofNat 24514385520349550, Int.negSucc 9855059680506432, Int.negSucc 6780097416677658, Int.ofNat 14929472757764548, Int.negSucc 11539010857442262,
    Int.ofNat 1601482556468574, Int.ofNat 6597985478988706, Int.negSucc 7882724254681815, Int.ofNat 3204725365438149, Int.ofNat 2448084239538549, Int.negSucc 4582394152728308, Int.ofNat 2557032574878196, Int.ofNat 856901514915320,
    Int.negSucc 2566674780956150, Int.ofNat 1651446628607791, Int.ofNat 375187379477621, Int.negSucc 1458273530304139, Int.ofNat 959936456797128, Int.ofNat 233356696151822, Int.negSucc 873652668766824, Int.ofNat 519255327969937,
    Int.ofNat 213958425731683, Int.negSucc 519893873064477, Int.ofNat 248772505141247, Int.ofNat 174568145157661, Int.negSucc 317566844676903, Int.ofNat 109584928851162, Int.ofNat 161422419550957, Int.negSucc 189262884777632,
    Int.ofNat 5584014066973, Int.ofNat 122350438837581, Int.negSucc 79352362619391, Int.negSucc 22876772273329, Int.ofNat 65370640794140, Int.negSucc 34817085757932, Int.negSucc 17416708082679, Int.ofNat 29646414719753,
    Int.negSucc 10277381597440, Int.ofNat 1764479066107, Int.ofNat 5044055943593, Int.negSucc 5664098289352, Int.ofNat 1408227533577, Int.negSucc 1285766698743, Int.negSucc 16990621004, Int.negSucc 69287369378,
    Int.negSucc 23328336906, Int.ofNat 2722570299, Int.negSucc 1730563274, Int.ofNat 282394847, Int.negSucc 44135993, Int.ofNat 5066876, Int.negSucc 450508, Int.ofNat 33269
],
  [
    Int.negSucc 40592478740305898, Int.ofNat 82256691594828896, Int.negSucc 85336519809952098, Int.ofNat 89897462726507053, Int.negSucc 95120239167986571, Int.ofNat 99765219257456599, Int.negSucc 102308758848832495, Int.ofNat 100922652941082633,
    Int.negSucc 93817961387386206, Int.ofNat 79522339780523642, Int.negSucc 57533431755811756, Int.ofNat 28805171399665273, Int.ofNat 3725256799769964, Int.negSucc 35212294447818016, Int.ofNat 59541936050240541, Int.negSucc 70851483957592432,
    Int.ofNat 65579106672593298, Int.negSucc 44372922074815863, Int.ofNat 13024046821866984, Int.ofNat 18702022093702529, Int.negSucc 40138946227716389, Int.ofNat 44170629467065198, Int.negSucc 30609564031716082, Int.ofNat 6836136167809290,
    Int.ofNat 15492364645104996, Int.negSucc 26231060942470240, Int.ofNat 21901660112695637, Int.negSucc 7316928697221485, Int.negSucc 7827510480534075, Int.ofNat 14930434173149739, Int.negSucc 11539007040490375, Int.ofNat 2032333415145001,
    Int.ofNat 6255829017897355, Int.negSucc 8228923228801554, Int.ofNat 4141287547786121, Int.ofNat 1659072887779283, Int.negSucc 4645801962300557, Int.ofNat 3370443835965163, Int.ofNat 54169377426715, Int.negSucc 2433205753104257,
    Int.ofNat 2216427889342306, Int.negSucc 275868012477351, Int.negSucc 1316288256513667, Int.ofNat 1330923137616593, Int.negSucc 221537764287537, Int.negSucc 756030953170232, Int.ofNat 789739019629824, Int.negSucc 95970199819479,
    Int.negSucc 479392912645170, Int.ofNat 436321803153793, Int.negSucc 12690130037702, Int.negSucc 299405576161308, Int.ofNat 252526126030287, Int.ofNat 31371754695435, Int.negSucc 216255976007253, Int.ofNat 126749737862727,
    Int.ofNat 70207568629157, Int.negSucc 134005359969147, Int.ofNat 39324868896667, Int.ofNat 63452330274856, Int.negSucc 64262111365879, Int.ofNat 2269562836379, Int.ofNat 27097797602421, Int.negSucc 20129882664608,
    Int.ofNat 10321759239494, Int.ofNat 4618235021750, Int.negSucc 6684991647397, Int.ofNat 2537315443548, Int.negSucc 2237860395912, Int.ofNat 67229124874, Int.negSucc 163867529191, Int.negSucc 40423530888,
    Int.ofNat 3892777714, Int.negSucc 3684583398, Int.ofNat 627493610, Int.negSucc 102933411, Int.ofNat 12182492, Int.negSucc 1107968, Int.ofNat 83807, Int.negSucc 6141
]
]

private def st_LHB_bx0_p4 : List (List Int) := [
  [
    Int.ofNat 33894642265789622, Int.negSucc 67038519922975017, Int.ofNat 64730890539396179, Int.negSucc 60617803728257894, Int.ofNat 54374296258681739, Int.negSucc 45571926871262721, Int.ofNat 33902915854013471, Int.negSucc 19261203637986514,
    Int.ofNat 2076715709947239, Int.ofNat 16598050542533800, Int.negSucc 34855526438458775, Int.ofNat 50145485271086353, Int.negSucc 59503928488900309, Int.ofNat 60344841942295936, Int.negSucc 51236612851550077, Int.ofNat 32895217959628925,
    Int.negSucc 8615713929299145, Int.negSucc 15970685881325741, Int.ofNat 34242800280084692, Int.negSucc 40817239986963462, Int.ofNat 33800048769359904, Int.negSucc 16214601322365479, Int.negSucc 4782530972149850, Int.ofNat 20565751110688002,
    Int.negSucc 25041734458522494, Int.ofNat 17575438389889752, Int.negSucc 3316930014552080, Int.negSucc 9618941287188692, Int.ofNat 14775943564798187, Int.negSucc 10747638881050029, Int.ofNat 1601492155988779, Int.ofNat 6255826990028815,
    Int.negSucc 8339138976781281, Int.ofNat 4611615546499379, Int.ofNat 1132805096319779, Int.negSucc 4578135912343236, Int.ofNat 3921769166614466, Int.negSucc 644577637377086, Int.negSucc 2177527244263647, Int.ofNat 2575620338197851,
    Int.negSucc 894736514820204, Int.negSucc 1019632413471564, Int.ofNat 1561151942995940, Int.negSucc 669034135212251, Int.negSucc 510417671079494, Int.ofNat 930013703614401, Int.negSucc 428828909774414, Int.negSucc 317831580648127,
    Int.ofNat 557730167487944, Int.negSucc 224632918486329, Int.negSucc 207378361824725, Int.ofNat 335777967539989, Int.negSucc 120372710214912, Int.negSucc 164608314554320, Int.ofNat 216176446894907, Int.negSucc 27801656825910,
    Int.negSucc 138762537850332, Int.ofNat 105554604264122, Int.ofNat 26185345960494, Int.negSucc 77303832207921, Int.ofNat 33759559789775, Int.ofNat 11611714518084, Int.negSucc 28616437429907, Int.ofNat 21391545852433,
    Int.ofNat 1709987805950, Int.negSucc 6346437157959, Int.ofNat 4066657290068, Int.negSucc 3606470058946, Int.ofNat 282156711721, Int.negSucc 353971103569, Int.negSucc 64665917236, Int.ofNat 3959797572,
    Int.negSucc 7509624067, Int.ofNat 1335479180, Int.negSucc 229862272, Int.ofNat 27930023, Int.negSucc 2546197, Int.ofNat 176371, Int.negSucc 6603, Int.negSucc 977
],
  [
    Int.ofNat 6623196429954722, Int.negSucc 14081054116845348, Int.ofNat 16552463210880086, Int.negSucc 20549835503028421, Int.ofNat 25852169257901375, Int.negSucc 32087510825799833, Int.ofNat 38670658894436372, Int.negSucc 44791335133028171,
    Int.ofNat 49386566295963635, Int.negSucc 51268255825145510, Int.ofNat 49237891220923264, Int.negSucc 42452719831472039, Int.ofNat 30692872777245878, Int.negSucc 14824027048264215, Int.negSucc 3125948355831141, Int.ofNat 19970123108172836,
    Int.negSucc 32072543537158924, Int.ofNat 36259201695173383, Int.negSucc 31133305256775724, Int.ofNat 17955209609017550, Int.negSucc 776141215505901, Int.negSucc 14621664479735609, Int.ofNat 22889789924036758, Int.negSucc 21351012752718923,
    Int.ofNat 11505174267897263, Int.ofNat 1576988696172808, Int.negSucc 11568486609455031, Int.ofNat 14126414506950688, Int.negSucc 9117336306026838, Int.ofNat 393064528222823, Int.ofNat 6597994485672517, Int.negSucc 8228922715198325,
    Int.ofNat 4611606028104978, Int.ofNat 955979521249868, Int.negSucc 4507876879131507, Int.ofNat 4208981050948844, Int.negSucc 1149311129958346, Int.negSucc 1904619364113201, Int.ofNat 2765915446421505, Int.negSucc 1380661630919737,
    Int.negSucc 659773409208396, Int.ofNat 1640923541988117, Int.negSucc 1049166461264133, Int.negSucc 210710013940949, Int.ofNat 941406440591038, Int.negSucc 698012436808173, Int.negSucc 78327367978029, Int.ofNat 575729720083132,
    Int.negSucc 417260459270830, Int.negSucc 63340984616289, Int.ofNat 345972857900415, Int.negSucc 244813756140669, Int.negSucc 55403923423377, Int.ofNat 234571232586228, Int.negSucc 135185337497479, Int.negSucc 79760219647422,
    Int.ofNat 146411128967301, Int.negSucc 41403029419054, Int.negSucc 61562536816405, Int.ofNat 67560368432791, Int.negSucc 16840486741402, Int.negSucc 30452265186722, Int.ofNat 32145449424285, Int.negSucc 4725986633258,
    Int.negSucc 3547229019219, Int.ofNat 5778441148577, Int.negSucc 5356524464667, Int.ofNat 729794199796, Int.negSucc 707272702785, Int.negSucc 93616958073, Int.negSucc 241201919, Int.negSucc 14663267118,
    Int.ofNat 2726348176, Int.negSucc 493236148, Int.ofNat 61862012, Int.negSucc 5811534, Int.ofNat 426996, Int.negSucc 21873, Int.negSucc 641, Int.ofNat 619
],
  [
    Int.negSucc 21104710780909180, Int.ofNat 42182844039444974, Int.negSucc 42074444236135862, Int.ofNat 41719963326593730, Int.negSucc 40885163989567585, Int.ofNat 39202246710489308, Int.negSucc 36265280904451197, Int.ofNat 31644556921498431,
    Int.negSucc 25037440477927523, Int.ofNat 16368304422309801, Int.negSucc 5940124231492416, Int.negSucc 5458222097039228, Int.ofNat 16547335306240713, Int.negSucc 25618790795864136, Int.ofNat 30886141732269763, Int.negSucc 30860757562246434,
    Int.ofNat 25017405526383973, Int.negSucc 14159626675083030, Int.ofNat 686711136454680, Int.ofNat 11909272266899707, Int.negSucc 19951873453705078, Int.ofNat 20974238900693447, Int.negSucc 14876318070262132, Int.ofNat 4231471687957079,
    Int.ofNat 6484014674977358, Int.negSucc 12881723261360282, Int.ofNat 12611285435374583, Int.negSucc 6623199344458649, Int.negSucc 1409770307610195, Int.ofNat 7135370014561654, Int.negSucc 7882736137048297, Int.ofNat 4141287631843770,
    Int.ofNat 1132812111700897, Int.negSucc 4507882398012444, Int.ofNat 4290128655791329, Int.negSucc 1411479345497834, Int.negSucc 1682369168545175, Int.ofNat 2847379288126474, Int.negSucc 1722507772097403, Int.negSucc 323040476124307,
    Int.ofNat 1598069950455658, Int.negSucc 1333045093215797, Int.ofNat 106297037115424, Int.ofNat 858614162550052, Int.negSucc 875894166425136, Int.ofNat 182209115968270, Int.ofNat 484942366521593, Int.negSucc 555805867422459,
    Int.ofNat 118369202434886, Int.ofNat 289381287383712, Int.negSucc 327150444279923, Int.ofNat 76063642916189, Int.ofNat 183852385013138, Int.negSucc 214283577357799, Int.ofNat 24085016821606, Int.ofNat 141156246492013,
    Int.negSucc 116159211364539, Int.negSucc 14851211203311, Int.ofNat 88181777419054, Int.negSucc 52289804527707, Int.negSucc 20147398697183, Int.ofNat 38112307671660, Int.negSucc 14923414089634, Int.ofNat 2695375798868,
    Int.ofNat 7126333726175, Int.negSucc 7264999524848, Int.ofNat 1542331530707, Int.negSucc 1316540221177, Int.negSucc 117438358075, Int.negSucc 15826941749, Int.negSucc 27444407704, Int.ofNat 5339268134,
    Int.negSucc 1015450278, Int.ofNat 131357329, Int.negSucc 12730246, Int.ofNat 1015958, Int.negSucc 82064, Int.ofNat 11350, Int.negSucc 2946, Int.ofNat 869
],
  [
    Int.ofNat 5539655868193794, Int.negSucc 10639766208597394, Int.ofNat 9342307972917517, Int.negSucc 7136395396313343, Int.ofNat 4039859157904107, Int.negSucc 50316819263009, Int.negSucc 4699708660671481, Int.ofNat 10015004273381233,
    Int.negSucc 15493036175204720, Int.ofNat 20604693221358368, Int.negSucc 24620158552435115, Int.ofNat 26754407009989885, Int.negSucc 26250678171650351, Int.ofNat 22621396145378589, Int.negSucc 15880146709237136, Int.ofNat 6720438884002948,
    Int.ofNat 3370824489438942, Int.negSucc 12375170177328134, Int.ofNat 18097874213657470, Int.negSucc 18975657217437578, Int.ofNat 14635138940606482, Int.negSucc 6404399791666215, Int.negSucc 2985694102727922, Int.ofNat 10225397813986450,
    Int.negSucc 12738494643210259, Int.ofNat 9909917862736844, Int.negSucc 3384177541412386, Int.negSucc 3529698052572167, Int.ofNat 7589431096795922, Int.negSucc 7195903277083378, Int.ofNat 3204719526369398, Int.ofNat 1659071765664377,
    Int.negSucc 4578130025968867, Int.ofNat 4208981685443767, Int.negSucc 1411483513179326, Int.negSucc 1592872889421472, Int.ofNat 2872948709728964, Int.negSucc 1941506780187958, Int.negSucc 70776315433778, Int.ofNat 1514202985703747,
    Int.negSucc 1518278282541855, Int.ofNat 403843047656094, Int.ofNat 725034690199961, Int.negSucc 987326483166061, Int.ofNat 418729473321024, Int.ofNat 330175441594782, Int.negSucc 623816664117147, Int.ofNat 310548961564442,
    Int.ofNat 181413841520658, Int.negSucc 372477004400810, Int.ofNat 200916792184943, Int.ofNat 95854795371175, Int.negSucc 245246297421531, Int.ofNat 132078940613287, Int.ofNat 88610092345236, Int.negSucc 166456634196892,
    Int.ofNat 51692316721648, Int.ofNat 80484566939804, Int.negSucc 83509294763006, Int.ofNat 5133390597643, Int.ofNat 34387372661012, Int.negSucc 27540537227966, Int.ofNat 12723263900505, Int.ofNat 7173876577811,
    Int.negSucc 8838679737060, Int.ofNat 2857579580867, Int.negSucc 2292166560724, Int.negSucc 112477769656, Int.negSucc 56915610392, Int.negSucc 49272108017, Int.ofNat 10039295481, Int.negSucc 2006942530,
    Int.ofNat 266973267, Int.negSucc 26221425, Int.ofNat 2012776, Int.negSucc 111853, Int.negSucc 1341, Int.ofNat 2730, Int.negSucc 957, Int.ofNat 270
],
  [
    Int.ofNat 9371395290175886, Int.negSucc 18921661659363926, Int.ofNat 19412656282086663, Int.negSucc 20182101530534487, Int.ofNat 21084865345122758, Int.negSucc 21964825446154823, Int.ofNat 22536805771359064, Int.negSucc 22522219967686511,
    Int.ofNat 21558602017503980, Int.negSucc 19380916063293454, Int.ofNat 15760477809563823, Int.negSucc 10716627311101689, Int.ofNat 4471783156614489, Int.ofNat 2373468158969382, Int.negSucc 8946071343308438, Int.ofNat 14119107093723735,
    Int.negSucc 16788659485497507, Int.ofNat 16174466497925357, Int.negSucc 12150476229783064, Int.ofNat 5530214090888640, Int.ofNat 2048101539972852, Int.negSucc 8393628269853247, Int.ofNat 11580000840538241, Int.negSucc 10609794145150340,
    Int.ofNat 6024073499175944, Int.ofNat 214271831545011, Int.negSucc 5480555348586848, Int.ofNat 7601909734628233, Int.negSucc 5992536718363241, Int.ofNat 1843447814444997, Int.ofNat 2448092506211549, Int.negSucc 4645799755421299,
    Int.ofNat 3921761661783717, Int.negSucc 1149309259306327, Int.negSucc 1682365950771480, Int.ofNat 2872946293049231, Int.negSucc 2021316327138610, Int.ofNat 62776775150537, Int.ofNat 1460380083713279, Int.negSucc 1622080382133435,
    Int.ofNat 626506362473765, Int.ofNat 581977221870259, Int.negSucc 1053011144409304, Int.ofNat 609296641097504, Int.ofNat 172118495545310, Int.negSucc 628660369044995, Int.ofNat 470009451241800, Int.ofNat 43833883268180,
    Int.negSucc 379670731956267, Int.ofNat 303312043565815, Int.ofNat 681876150942, Int.negSucc 230126788943545, Int.ofNat 208234021685953, Int.ofNat 6187670437278, Int.negSucc 169410285404688, Int.ofNat 117663096869822,
    Int.ofNat 38179062090692, Int.negSucc 97869741849594, Int.ofNat 42711224510892, Int.ofNat 17648901348281, Int.negSucc 39207182443679, Int.ofNat 25682074965983, Int.ofNat 4673430834779, Int.negSucc 9283477066974,
    Int.ofNat 4765857187840, Int.negSucc 3739955901617, Int.negSucc 32696595872, Int.negSucc 148872295921, Int.negSucc 84907062870, Int.ofNat 18136933941, Int.negSucc 3812460937, Int.ofNat 521920739,
    Int.negSucc 52281296, Int.ofNat 3980336, Int.negSucc 141700, Int.negSucc 55982, Int.ofNat 31594, Int.negSucc 12694, Int.ofNat 4407, Int.negSucc 1360
],
  [
    Int.negSucc 7243682932507346, Int.ofNat 14334158979902781, Int.negSucc 13854999850680870, Int.ofNat 13013840270210134, Int.negSucc 11743360945009998, Int.ofNat 9984375838908303, Int.negSucc 7670675653529573, Int.ofNat 4794730353300411,
    Int.negSucc 1384296599398587, Int.negSucc 2403068466539472, Int.ofNat 6330922260598584, Int.negSucc 9985752119523647, Int.ofNat 12898319063199708, Int.negSucc 14498196966822081, Int.ofNat 14340041136509780, Int.negSucc 12138656560467219,
    Int.ofNat 8027787587400935, Int.negSucc 2572003154884290, Int.negSucc 3183492079126614, Int.ofNat 7925861095658845, Int.negSucc 10428308442639324, Int.ofNat 9936228170966308, Int.negSucc 6611987483382215, Int.ofNat 1529008931361375,
    Int.ofNat 3497590037864423, Int.negSucc 6656658401429686, Int.ofNat 6844817627566806, Int.negSucc 4212364096786785, Int.ofNat 185731955030114, Int.ofNat 3282109495703710, Int.negSucc 4582392319075574, Int.ofNat 3370444027208941,
    Int.negSucc 644579053316168, Int.negSucc 1904619620891897, Int.ofNat 2847380409577158, Int.negSucc 1941506466827558, Int.ofNat 62775673714127, Int.ofNat 1446091224610743, Int.negSucc 1666955687316427, Int.ofNat 744471902786992,
    Int.ofNat 465373812756353, Int.negSucc 1070854541179811, Int.ofNat 748450782372827, Int.ofNat 38363352991591, Int.negSucc 594144068715895, Int.ofNat 568488050347447, Int.negSucc 97516948902618, Int.negSucc 340269735805713,
    Int.ofNat 376022451002635, Int.negSucc 93034364843649, Int.negSucc 183159110877758, Int.ofNat 242362217689137, Int.negSucc 81644027287312, Int.negSucc 124434163803604, Int.ofNat 162927068080765, Int.negSucc 30579989166980,
    Int.negSucc 86864514544375, Int.ofNat 83347000055534, Int.negSucc 11808070811429, Int.negSucc 44850729765264, Int.ofNat 39207281993726, Int.negSucc 1643779729398, Int.negSucc 7579318691394, Int.ofNat 7226692397132,
    Int.negSucc 5720447214692, Int.ofNat 199917541097, Int.negSucc 333393820864, Int.negSucc 140530242560, Int.ofNat 31500446657, Int.negSucc 6961889331, Int.ofNat 980449860, Int.negSucc 100637367,
    Int.ofNat 8111536, Int.negSucc 502047, Int.ofNat 1586, Int.ofNat 14869, Int.negSucc 7695, Int.ofNat 3161, Int.negSucc 1129, Int.ofNat 353
],
  [
    Int.negSucc 2232259804114562, Int.ofNat 4627448552978515, Int.negSucc 5099263747172674, Int.ofNat 5881767616793385, Int.negSucc 6929393061858457, Int.ofNat 8187728802983978, Int.negSucc 9539749352501268, Int.ofNat 10839921149060431,
    Int.negSucc 11893837588993218, Int.ofNat 12482228134691960, Int.negSucc 12386471448881314, Int.ofNat 11399089357210532, Int.negSucc 9414609648520761, Int.ofNat 6424119745938655, Int.negSucc 2657183704198318, Int.negSucc 1489422207688331,
    Int.ofNat 5354967042484175, Int.negSucc 8234417112403793, Int.ofNat 9429959705611047, Int.negSucc 8577834550485535, Int.ofNat 5767113387383449, Int.negSucc 1669743957266837, Int.negSucc 2559317692683612, Int.ofNat 5653468771193814,
    Int.negSucc 6595565354636289, Int.ofNat 5168186505895323, Int.negSucc 2002106130116416, Int.negSucc 1523532153240727, Int.ofNat 3910873675011498, Int.negSucc 4240003756601814, Int.ofNat 2557028511754359, Int.ofNat 54166785577661,
    Int.negSucc 2177522321392374, Int.ofNat 2765915355815191, Int.negSucc 1722510827090116, Int.negSucc 70775159034207, Int.ofNat 1460381136645893, Int.negSucc 1666956591389184, Int.ofNat 777225697569908, Int.ofNat 400899347526231,
    Int.negSucc 1052671622026871, Int.ofNat 837437230293409, Int.negSucc 75842552249859, Int.negSucc 545959828174913, Int.ofNat 617905140792363, Int.negSucc 220322229615197, Int.negSucc 260948034342791, Int.ofNat 416620115025625,
    Int.negSucc 189093326473373, Int.negSucc 118927104288806, Int.ofNat 248875264020338, Int.negSucc 156478540785888, Int.negSucc 52755684520025, Int.ofNat 176925935319273, Int.negSucc 105102788711756, Int.negSucc 50378485487030,
    Int.ofNat 113452233399297, Int.negSucc 49148901969876, Int.negSucc 39070069799522, Int.ofNat 49641578759089, Int.negSucc 12562905948561, Int.negSucc 2696677377270, Int.ofNat 9967102637663, Int.negSucc 8191763773104,
    Int.ofNat 703503974490, Int.negSucc 673477031025, Int.negSucc 223555861285, Int.ofNat 52636689617, Int.negSucc 12229019573, Int.ofNat 1769961585, Int.negSucc 185279989, Int.ofNat 15285702,
    Int.negSucc 1151310, Int.ofNat 187855, Int.negSucc 94489, Int.ofNat 51059, Int.negSucc 23682, Int.ofNat 9489, Int.negSucc 3343, Int.ofNat 1042
],
  [
    Int.ofNat 5224156331750556, Int.negSucc 10439987500293044, Int.ofNat 10373766237746330, Int.negSucc 10253982939661236, Int.ofNat 10002292214501557, Int.negSucc 9586014750186509, Int.ofNat 8898567506377630, Int.negSucc 7891447616025159,
    Int.ofNat 6473309579113869, Int.negSucc 4639102658166480, Int.ofNat 2393624749642776, Int.ofNat 142691920740495, Int.negSucc 2786139613281794, Int.ofNat 5246009542888423, Int.negSucc 7166611470433509, Int.ofNat 8194275182492081,
    Int.negSucc 8018962961088055, Int.ofNat 6551587010239070, Int.negSucc 3913719865198996, Int.ofNat 600852820667646, Int.ofNat 2697441468169550, Int.negSucc 5130783569164828, Int.ofNat 6037088134964336, Int.negSucc 5139488152855038,
    Int.ofNat 2729247481516258, Int.ofNat 325346895843920, Int.negSucc 2935371861085680, Int.ofNat 4109627978721654, Int.negSucc 3500927087680000, Int.ofNat 1508104765353366, Int.ofNat 856901297968839, Int.negSucc 2433204746620035,
    Int.ofNat 2575619568249595, Int.negSucc 1380662095438218, Int.negSucc 323039618159091, Int.ofNat 1514202709494723, Int.negSucc 1622080608650637, Int.ofNat 744472259425090, Int.ofNat 400899074289731, Int.negSucc 1038504388974440,
    Int.ofNat 880085167737677, Int.negSucc 165501318495785, Int.negSucc 503194090001315, Int.ofNat 651442991645145, Int.negSucc 312911802968485, Int.negSucc 173654689977109, Int.ofNat 428652971947696, Int.negSucc 282174488324864,
    Int.negSucc 47952503087901, Int.ofNat 246614814076109, Int.negSucc 211698193442461, Int.ofNat 17617541920116, Int.ofNat 161997724655894, Int.negSucc 161966029539497, Int.ofNat 2972081882212, Int.ofNat 120421661138132,
    Int.negSucc 86030138083279, Int.negSucc 18334542468053, Int.ofNat 52916719683871, Int.negSucc 27778311180972, Int.ofNat 6059720578179, Int.ofNat 12391302223457, Int.negSucc 10947272704236, Int.ofNat 1639127094143,
    Int.negSucc 1256466945505, Int.negSucc 342055733783, Int.ofNat 84673039866, Int.negSucc 20674288841, Int.ofNat 3074898770, Int.negSucc 328450108, Int.ofNat 27316870, Int.negSucc 1859958,
    Int.ofNat 209104, Int.negSucc 129058, Int.ofNat 92461, Int.negSucc 52873, Int.ofNat 25080, Int.negSucc 10198, Int.ofNat 3618, Int.negSucc 1137
]
]

private def st_LHB_bx0_p5 : List (List Int) := [
  [
    Int.negSucc 977414885737253, Int.ofNat 1863957161189500, Int.negSucc 1566246337638714, Int.ofNat 1078790799259430, Int.negSucc 375044703089738, Int.negSucc 513166922210013, Int.ofNat 1587731599819429, Int.negSucc 2774825861062800,
    Int.ofNat 4030447367489952, Int.negSucc 5222751179906752, Int.ofNat 6251274527305612, Int.negSucc 6931373353372512, Int.ofNat 7130959079338495, Int.negSucc 6683678731495963, Int.ofNat 5534376317768303, Int.negSucc 3695485317500404,
    Int.ofNat 1348244199065937, Int.ofNat 1183029114975197, Int.negSucc 3462394633414170, Int.ofNat 4992048254585164, Int.negSucc 5409597078262189, Int.ofNat 4532558382958764, Int.negSucc 2574767980883596, Int.ofNat 44482436874638,
    Int.ofNat 2284819031766103, Int.negSucc 3668612782235823, Int.ofNat 3674296838137242, Int.negSucc 2340438662569173, Int.ofNat 287330250460587, Int.ofNat 1620516349174244, Int.negSucc 2566673208868645, Int.ofNat 2216429366061148,
    Int.negSucc 894738782023897, Int.negSucc 659773526223955, Int.ofNat 1598071504354392, Int.negSucc 1518278770527593, Int.ofNat 626505678777710, Int.ofNat 465374290079139, Int.negSucc 1052671447684854, Int.ofNat 880084896407970,
    Int.negSucc 201493281318979, Int.negSucc 478364849984584, Int.ofNat 682748298218653, Int.negSucc 373378141505049, Int.negSucc 113431298338849, Int.ofNat 422367113608744, Int.negSucc 352953970924450, Int.ofNat 21139069998267,
    Int.ofNat 240547944472898, Int.negSucc 249255347346042, Int.ofNat 70257437644118, Int.ofNat 129288927411587, Int.negSucc 187443394411773, Int.ofNat 59907082266202, Int.ofNat 98843889700558, Int.negSucc 113489168438400,
    Int.ofNat 16818448728308, Int.ofNat 45920012882509, Int.negSucc 45420195841303, Int.ofNat 18668302880774, Int.ofNat 13547348882005, Int.negSucc 13570000599239, Int.ofNat 3203633710349, Int.negSucc 2192691673418,
    Int.negSucc 503778032887, Int.ofNat 131205079861, Int.negSucc 33648133922, Int.ofNat 5139969352, Int.negSucc 560933467, Int.ofNat 47779151, Int.negSucc 3236617, Int.ofNat 151731,
    Int.negSucc 16546, Int.ofNat 25723, Int.negSucc 22844, Int.ofNat 14144, Int.negSucc 6960, Int.ofNat 2868, Int.negSucc 1020, Int.ofNat 315
],
  [
    Int.negSucc 2704681924216238, Int.ofNat 5441577905791892, Int.negSucc 5534845730267383, Int.ofNat 5676525107640695, Int.negSucc 5845005650457430, Int.ofNat 5999260043979849, Int.negSucc 6092777417472250, Int.ofNat 6053942528369711,
    Int.negSucc 5825909794586678, Int.ofNat 5330065620259465, Int.negSucc 4536407901315294, Int.ofNat 3403495762708464, Int.negSucc 1980339303889634, Int.ofNat 321110689157278, Int.ofNat 1397884961967599, Int.negSucc 2994765148137429,
    Int.ofNat 4194906842018377, Int.negSucc 4776161421643036, Int.ofNat 4553492487619386, Int.negSucc 3498770742152316, Int.ofNat 1778253873698192, Int.ofNat 268932258055465, Int.negSucc 2122984072008858, Int.ofNat 3311935759247984,
    Int.negSucc 3459265229407766, Int.ofNat 2548535444212878, Int.negSucc 892027034602447, Int.negSucc 908113028361743, Int.ofNat 2157586308194286, Int.negSucc 2428447893078365, Int.ofNat 1651446524310859, Int.negSucc 275869296855309,
    Int.negSucc 1019631305766218, Int.ofNat 1640924257425390, Int.negSucc 1333046374909604, Int.ofNat 403843179407947, Int.ofNat 581977933070592, Int.negSucc 1070854981103945, Int.ofNat 837437135123767, Int.negSucc 165501080063695,
    Int.negSucc 478364964338492, Int.ofNat 697173560386127, Int.negSucc 403206599675575, Int.negSucc 89189373479205, Int.ofNat 410492977436022, Int.negSucc 386563618220875, Int.ofNat 79758959383698, Int.ofNat 222933483607977,
    Int.negSucc 273281123480195, Int.ofNat 107602150225275, Int.ofNat 91137189782006, Int.negSucc 184500735068355, Int.ofNat 108627086858076, Int.ofNat 54099823519881, Int.negSucc 125469582504192, Int.ofNat 60766808431773,
    Int.ofNat 27833554412520, Int.negSucc 62010789300911, Int.ofNat 34122444860824, Int.ofNat 12199684799661, Int.negSucc 15432486599633, Int.ofNat 5608540822915, Int.negSucc 3607071727845, Int.negSucc 714787651014,
    Int.ofNat 195968960735, Int.negSucc 52743755118, Int.ofNat 8268808191, Int.negSucc 920660088, Int.ofNat 80121467, Int.negSucc 5774118, Int.ofNat 369245, Int.ofNat 2576,
    Int.negSucc 39802, Int.ofNat 37979, Int.negSucc 26126, Int.ofNat 14608, Int.negSucc 6934, Int.ofNat 2854, Int.negSucc 1036, Int.ofNat 331
],
  [
    Int.ofNat 1799323633952446, Int.negSucc 3561968092615384, Int.ofNat 3427272237259511, Int.negSucc 3209076590544003, Int.ofNat 2875565453697522, Int.negSucc 2434084788055729, Int.ofNat 1856103109606609, Int.negSucc 1152998190186697,
    Int.ofNat 319975123786782, Int.ofNat 608543364133714, Int.negSucc 1587884267412861, Int.ofNat 2544066263311372, Int.negSucc 3370022853697758, Int.ofNat 3961895917363780, Int.negSucc 4181726446245272, Int.ofNat 3960030689308283,
    Int.negSucc 3225547484217795, Int.ofNat 2053105999101246, Int.negSucc 554831051065953, Int.negSucc 996268606888880, Int.ofNat 2314316743087483, Int.negSucc 3084218700022500, Int.ofNat 3096259282979698, Int.negSucc 2337548811709397,
    Int.ofNat 980674889640228, Int.ofNat 541642346603219, Int.negSucc 1776563849601663, Int.ofNat 2290459516705499, Int.negSucc 1938880422795736, Int.ofNat 904940507928177, Int.ofNat 375186858031568, Int.negSucc 1316288468732085,
    Int.ofNat 1561152565426146, Int.negSucc 1049166682313572, Int.ofNat 106296770489662, Int.ofNat 725034930566374, Int.negSucc 1053011122192331, Int.ofNat 748450689804134, Int.negSucc 75842552627135, Int.negSucc 503194056846234,
    Int.ofNat 682748317864777, Int.negSucc 403206641753124, Int.negSucc 84891682146099, Int.ofNat 402475026011141, Int.negSucc 390530086894751, Int.ofNat 121031655824002, Int.ofNat 190293494867863, Int.negSucc 286832080079745,
    Int.ofNat 142035739725057, Int.ofNat 55666119861796, Int.negSucc 169266924138255, Int.ofNat 143349416759771, Int.ofNat 683975075041, Int.negSucc 121186560042466, Int.ofNat 103905851549202, Int.ofNat 791350919247,
    Int.negSucc 73072286357971, Int.ofNat 50443598297024, Int.ofNat 7038929464295, Int.negSucc 15768171862163, Int.ofNat 9043400938455, Int.negSucc 5621773102121, Int.negSucc 977921394798, Int.ofNat 282303974269,
    Int.negSucc 79657176533, Int.ofNat 12809647440, Int.negSucc 1454414756, Int.ofNat 128542375, Int.negSucc 9325478, Int.ofNat 666386, Int.negSucc 102317, Int.ofNat 11400,
    Int.ofNat 31448, Int.negSucc 40917, Int.ofNat 31761, Int.negSucc 18810, Int.ofNat 9161, Int.negSucc 3806, Int.ofNat 1373, Int.negSucc 440
],
  [
    Int.ofNat 857348002590999, Int.negSucc 1744615449816539, Int.ofNat 1864693243486019, Int.negSucc 2039341489604016, Int.ofNat 2291695228096727, Int.negSucc 2573976578472485, Int.ofNat 2894809068283812, Int.negSucc 3188713657059304,
    Int.ofNat 3447152136406864, Int.negSucc 3590945543321640, Int.ofNat 3599853244231577, Int.negSucc 3398209307997492, Int.ofNat 2973049445609393, Int.negSucc 2290658483597128, Int.ofNat 1383429733040416, Int.negSucc 311846547907707,
    Int.negSucc 813428555652282, Int.ofNat 1822888137695500, Int.negSucc 2561757461503200, Int.ofNat 2843466366969181, Int.negSucc 2606418387014887, Int.ofNat 1832839371742588, Int.negSucc 697537649645045, Int.negSucc 551310494621768,
    Int.ofNat 1579328476251923, Int.negSucc 2083627186213902, Int.ofNat 1932981224749375, Int.negSucc 1160602573388419, Int.ofNat 79308546051891, Int.ofNat 922957872592372, Int.negSucc 1458273393447900, Int.ofNat 1330923766759385,
    Int.negSucc 669034781380694, Int.negSucc 210710424603594, Int.ofNat 858614947522373, Int.negSucc 987326547441556, Int.ofNat 609296152060275, Int.ofNat 38363640780844, Int.negSucc 545959719877217, Int.ofNat 651442797768177,
    Int.negSucc 373378086890925, Int.negSucc 89189328700565, Int.ofNat 402474989184830, Int.negSucc 387719890156357, Int.ofNat 141842529002695, Int.ofNat 155538357354935, Int.negSucc 292638373423701, Int.ofNat 179809559226859,
    Int.ofNat 26404793281873, Int.negSucc 159228718317722, Int.ofNat 164791171664253, Int.negSucc 44541168406379, Int.negSucc 105036596717346, Int.ofNat 135898295269230, Int.negSucc 30597868713889, Int.negSucc 74380138545261,
    Int.ofNat 65072738780890, Int.negSucc 2981468083075, Int.negSucc 13824010583860, Int.ofNat 13626594355714, Int.negSucc 8330005594874, Int.negSucc 1291385428448, Int.ofNat 392462884195, Int.negSucc 115944431562,
    Int.ofNat 19113966535, Int.negSucc 2213380237, Int.ofNat 199052137, Int.negSucc 14444435, Int.ofNat 852972, Int.negSucc 97594, Int.ofNat 61044, Int.negSucc 23033,
    Int.negSucc 8775, Int.ofNat 20164, Int.negSucc 17517, Int.ofNat 10777, Int.negSucc 5312, Int.ofNat 2201, Int.negSucc 790, Int.ofNat 247
],
  [
    Int.negSucc 1510060019518255, Int.ofNat 3009674444946272, Int.negSucc 2984154709334679, Int.ofNat 2930025956954486, Int.negSucc 2846833644082531, Int.ofNat 2710021691989625, Int.negSucc 2515448049380326, Int.ofNat 2230156229239662,
    Int.negSucc 1857269888282887, Int.ofNat 1367881351320897, Int.negSucc 789284665958730, Int.ofNat 113971968104028, Int.ofNat 591911480485811, Int.negSucc 1299778584668530, Int.ofNat 1904629627895850, Int.negSucc 2346111321619092,
    Int.ofNat 2517367703799552, Int.negSucc 2372033117471836, Int.ofNat 1884165411681944, Int.negSucc 1097447446258431, Int.ofNat 141401080530550, Int.ofNat 824460922291324, Int.negSucc 1563650991004170, Int.ofNat 1919189299453937,
    Int.negSucc 1764730591873637, Int.ofNat 1149932308365823, Int.negSucc 250023847127789, Int.negSucc 661689176060061, Int.ofNat 1260874992954770, Int.negSucc 1374921498382843, Int.ofNat 959936548781388, Int.negSucc 221537919391834,
    Int.negSucc 510417693348506, Int.ofNat 941406744418962, Int.negSucc 875894370144778, Int.ofNat 418729329697529, Int.ofNat 172118746371481, Int.negSucc 594144140013356, Int.ofNat 617905046531401, Int.negSucc 312911707424675,
    Int.negSucc 113431318252290, Int.ofNat 410492954860618, Int.negSucc 390530066832113, Int.ofNat 141842523303123, Int.ofNat 140381374107851, Int.negSucc 294138953292148, Int.ofNat 212981782423170, Int.ofNat 5058461507706,
    Int.negSucc 161686036585734, Int.ofNat 177107230465242, Int.negSucc 70635642130463, Int.negSucc 84152423579187, Int.ofNat 149893537174384, Int.negSucc 60792880458979, Int.negSucc 63538087721889, Int.ofNat 75588375757420,
    Int.negSucc 18248308476585, Int.negSucc 9075004610704, Int.ofNat 19351805309554, Int.negSucc 11764065758021, Int.negSucc 1647819544554, Int.ofNat 526852511407, Int.negSucc 162695308559, Int.ofNat 27477871892,
    Int.negSucc 3244288328, Int.ofNat 297198669, Int.negSucc 22015791, Int.ofNat 1227340, Int.negSucc 18525, Int.ofNat 22572, Int.negSucc 33943, Int.ofNat 18218,
    Int.negSucc 2238, Int.negSucc 4554, Int.ofNat 4833, Int.negSucc 3041, Int.ofNat 1458, Int.negSucc 579, Int.ofNat 193, Int.negSucc 58
],
  [
    Int.ofNat 140577045624373, Int.negSucc 258325911180989, Int.ofNat 173654508900867, Int.negSucc 43697548893818, Int.negSucc 145253471143240, Int.ofNat 376511215419468, Int.negSucc 656372438264525, Int.ofNat 965266231602093,
    Int.negSucc 1293700313836091, Int.ofNat 1615422922882990, Int.negSucc 1898276773865914, Int.ofNat 2111167240654936, Int.negSucc 2202711086944968, Int.ofNat 2151377053348587, Int.negSucc 1908177520146072, Int.ofNat 1489712240221041,
    Int.negSucc 888010424469675, Int.ofNat 185838344798925, Int.ofNat 553215149087413, Int.negSucc 1192297137833714, Int.ofNat 1621819419471907, Int.negSucc 1739672573008647, Int.ofNat 1491911092906471, Int.negSucc 935974613200316,
    Int.ofNat 169024055584617, Int.ofNat 582252260715317, Int.negSucc 1132837910069973, Int.ofNat 1301604249874643, Int.negSucc 1041486613141472, Int.ofNat 466361664084784, Int.ofNat 233356610644120, Int.negSucc 756031033802677,
    Int.ofNat 930013918564507, Int.negSucc 698012343015074, Int.ofNat 182208844648695, Int.ofNat 330175493954921, Int.negSucc 628660208809015, Int.ofNat 568487932872462, Int.negSucc 220322249058256, Int.negSucc 173654622215842,
    Int.ofNat 422367081828204, Int.negSucc 386563625520646, Int.ofNat 121031670802376, Int.ofNat 155538350690900, Int.negSucc 294138952644870, Int.ofNat 226525411101299, Int.negSucc 6449532646593, Int.negSucc 170943289000969,
    Int.ofNat 184116157171327, Int.negSucc 77469178569889, Int.negSucc 65117319865943, Int.ofNat 145719296725711, Int.negSucc 85270830485631, Int.negSucc 41290220739510, Int.ofNat 80527598632388, Int.negSucc 38148316744752,
    Int.negSucc 1448487419294, Int.ofNat 26043181674280, Int.negSucc 15863989076134, Int.negSucc 2034142672623, Int.ofNat 683335095781, Int.negSucc 220148676228, Int.ofNat 38067786344, Int.negSucc 4581458297,
    Int.ofNat 427167529, Int.negSucc 32316910, Int.ofNat 1906340, Int.negSucc 21802, Int.negSucc 11536, Int.negSucc 14374, Int.ofNat 14144, Int.negSucc 6736,
    Int.ofNat 2335, Int.negSucc 1062, Int.ofNat 836, Int.negSucc 659, Int.ofNat 410, Int.negSucc 210, Int.ofNat 86, Int.negSucc 33
],
  [
    Int.ofNat 899358207461057, Int.negSucc 1798317353895196, Int.ofNat 1825235281803487, Int.negSucc 1846226653423952, Int.ofNat 1884145114566870, Int.negSucc 1900278400221278, Int.ofNat 1911667369859046, Int.negSucc 1875343325423593,
    Int.ofNat 1803232560780920, Int.negSucc 1653766669595967, Int.ofNat 1437632621653692, Int.negSucc 1127003941429328, Int.ofNat 739303761655400, Int.negSucc 278444096754841, Int.negSucc 222592497948566, Int.ofNat 714084334541590,
    Int.negSucc 1149282643337379, Int.ofNat 1442603804987224, Int.negSucc 1560995138367082, Int.ofNat 1433412405363445, Int.negSucc 1090199726216607, Int.ofNat 546094874658101, Int.ofNat 80276363540987, Int.negSucc 669071058172121,
    Int.ofNat 1081946093650682, Int.negSucc 1193418408188206, Int.ofNat 995007456708219, Int.negSucc 509436932648157, Int.negSucc 81478716340406, Int.ofNat 603283236816241, Int.negSucc 873652591965487, Int.ofNat 789739005228535,
    Int.negSucc 428828951965830, Int.negSucc 78327531040037, Int.ofNat 484942541810078, Int.negSucc 623816583902016, Int.ofNat 470009246633419, Int.negSucc 97516871204999, Int.negSucc 260947963521068, Int.ofNat 428652885405662,
    Int.negSucc 352953945746895, Int.ofNat 79758977552383, Int.ofNat 190293474748647, Int.negSucc 292638367019522, Int.ofNat 212981782580604, Int.negSucc 6449532918735, Int.negSucc 175846298731109, Int.ofNat 187514975888791,
    Int.negSucc 74054056408951, Int.negSucc 51780658848145, Int.ofNat 130233985904507, Int.negSucc 101934931600198, Int.negSucc 11941623078535, Int.ofNat 79979370232394, Int.negSucc 60919833509228, Int.ofNat 8517032485066,
    Int.ofNat 33334145044844, Int.negSucc 20455663440726, Int.negSucc 2432325429841, Int.ofNat 856774354729, Int.negSucc 287324026866, Int.ofNat 50835868067, Int.negSucc 6235355060, Int.ofNat 591638416,
    Int.negSucc 45553530, Int.ofNat 2763741, Int.negSucc 54516, Int.negSucc 6167, Int.negSucc 20369, Int.ofNat 12594, Int.negSucc 714, Int.negSucc 2328,
    Int.ofNat 243, Int.ofNat 1731, Int.negSucc 2095, Int.ofNat 1514, Int.negSucc 829, Int.ofNat 368, Int.negSucc 142, Int.ofNat 43
],
  [
    Int.negSucc 493499950470867, Int.ofNat 970228200957070, Int.negSucc 933140523469809, Int.ofNat 860112577877337, Int.negSucc 764327682541426, Int.ofNat 626495694631516, Int.negSucc 463436963168826, Int.ofNat 253379967018169,
    Int.negSucc 22380211045076, Int.negSucc 249690439321277, Int.ofNat 521949717569495, Int.negSucc 807682954863972, Int.ofNat 1050155055535128, Int.negSucc 1253270444165055, Int.ofNat 1354280307947746, Int.negSucc 1353208074110646,
    Int.ofNat 1207139071600980, Int.negSucc 928500588750615, Int.ofNat 529807716842341, Int.negSucc 52479308059118, Int.negSucc 419018379849199, Int.ofNat 824227855225759, Int.negSucc 1048887934475635, Int.ofNat 1067364123709092,
    Int.negSucc 835975954331840, Int.ofNat 422285901790260, Int.ofNat 77283292100703, Int.negSucc 532409655903803, Int.ofNat 786553800522510, Int.negSucc 790189859080500, Int.ofNat 519255339989350, Int.negSucc 95970196633465,
    Int.negSucc 317831622830472, Int.ofNat 575729711445775, Int.negSucc 555805809025707, Int.ofNat 310548937001437, Int.ofNat 43833853285768, Int.negSucc 340269693178979, Int.ofNat 416620097053935, Int.negSucc 282174500307610,
    Int.ofNat 21139091937147, Int.ofNat 222933466362241, Int.negSucc 286832073265255, Int.ofNat 179809565183247, Int.ofNat 5058454671404, Int.negSucc 170943283388975, Int.ofNat 187514971743813, Int.negSucc 71316843389119,
    Int.negSucc 45208824590899, Int.ofNat 114311433844457, Int.negSucc 111259252142771, Int.ofNat 17482472772965, Int.ofNat 75653360619625, Int.negSucc 83799611341430, Int.ofNat 19652273354443, Int.ofNat 40682284063773,
    Int.negSucc 25247487524853, Int.negSucc 2820987934814, Int.ofNat 1038978949348, Int.negSucc 361768442682, Int.ofNat 65448729866, Int.negSucc 8180244273, Int.ofNat 789967279, Int.negSucc 61955838,
    Int.ofNat 3837474, Int.negSucc 51002, Int.negSucc 22591, Int.negSucc 37838, Int.ofNat 30767, Int.negSucc 4915, Int.negSucc 7136, Int.ofNat 5866,
    Int.negSucc 1229, Int.negSucc 1441, Int.ofNat 1842, Int.negSucc 1283, Int.ofNat 665, Int.negSucc 285, Int.ofNat 101, Int.negSucc 33
]
]

private def st_LHB_bx0_p6 : List (List Int) := [
  [
    Int.negSucc 356099464493294, Int.ofNat 717086575609207, Int.negSucc 752467479380461, Int.ofNat 795705151219739, Int.negSucc 863811541415749, Int.ofNat 933629770400859, Int.negSucc 1015862312585599, Int.ofNat 1088004391453714,
    Int.negSucc 1151170979880604, Int.ofNat 1185755924101985, Int.negSucc 1181550456825808, Int.ofNat 1127491896212534, Int.negSucc 1005012984735055, Int.ofNat 821405665525798, Int.negSucc 559021752612367, Int.ofNat 253996807219356,
    Int.ofNat 97622542747126, Int.negSucc 429673600319954, Int.ofNat 726275769801933, Int.negSucc 913667978930216, Int.ofNat 970069455299916, Int.negSucc 863615792312694, Int.ofNat 599701649595650, Int.negSucc 233988196317575,
    Int.negSucc 181332109881512, Int.ofNat 523508450509643, Int.negSucc 730788295282808, Int.ofNat 725219367865659, Int.negSucc 514181202929962, Int.ofNat 170075015550187, Int.ofNat 213958655622702, Int.negSucc 479393118453914,
    Int.ofNat 557730337826917, Int.negSucc 417260361458922, Int.ofNat 118368959500069, Int.ofNat 181414043290984, Int.negSucc 379670834846580, Int.ofNat 376022536635178, Int.negSucc 189093379723509, Int.negSucc 47952580857276,
    Int.ofNat 240548092579470, Int.negSucc 273281277918114, Int.ofNat 142035833464429, Int.ofNat 26404834592395, Int.negSucc 161686104725420, Int.ofNat 184116237813810, Int.negSucc 74054113753180, Int.negSucc 45208843407447,
    Int.ofNat 107706962998631, Int.negSucc 115135151075288, Int.ofNat 39214763497647, Int.ofNat 70317868225646, Int.negSucc 103485045864951, Int.ofNat 30318029123593, Int.ofNat 47425520123569, Int.negSucc 29851854499659,
    Int.negSucc 3177529638934, Int.ofNat 1219142526695, Int.negSucc 439509776145, Int.ofNat 81250157338, Int.negSucc 10346456550, Int.ofNat 1016832233, Int.negSucc 81266900, Int.ofNat 5205066,
    Int.negSucc 57375, Int.negSucc 75156, Int.negSucc 33947, Int.ofNat 50849, Int.negSucc 19654, Int.negSucc 4595, Int.ofNat 9550, Int.negSucc 5124,
    Int.ofNat 590, Int.ofNat 1292, Int.negSucc 1357, Int.ofNat 852, Int.negSucc 416, Int.ofNat 165, Int.negSucc 58, Int.ofNat 16
],
  [
    Int.ofNat 480924204427771, Int.negSucc 951816782515494, Int.ofNat 946747217163157, Int.negSucc 919187943060222, Int.ofNat 892469396329928, Int.negSucc 836810285813967, Int.ofNat 774948111998538, Int.negSucc 676182597498001,
    Int.ofNat 563886170655525, Int.negSucc 410103026925284, Int.ofNat 240295891284376, Int.negSucc 35808509069475, Int.negSucc 174892547439705, Int.ofNat 393428267275887, Int.negSucc 590674143563265, Int.ofNat 747535199151026,
    Int.negSucc 843484977747608, Int.ofNat 846312035309871, Int.negSucc 760768280929273, Int.ofNat 563409292476229, Int.negSucc 298899385434306, Int.negSucc 22321562617025, Int.ofNat 324841882461722, Int.negSucc 562616081841852,
    Int.ofNat 679013702175302, Int.negSucc 632667006427109, Int.ofNat 449671640253942, Int.negSucc 147331410426708, Int.negSucc 165119801782471, Int.ofNat 415003788368459, Int.negSucc 519890471055905, Int.ofNat 436318874894016,
    Int.negSucc 224631376567663, Int.negSucc 63340709581525, Int.ofNat 289379682670478, Int.negSucc 372474298506080, Int.ofNat 303309620784132, Int.negSucc 93032963021466, Int.negSucc 118927185925284, Int.ofNat 246613361300283,
    Int.negSucc 249253544002891, Int.ofNat 107600601610232, Int.ofNat 55666959673689, Int.negSucc 159228158969260, Int.ofNat 177106475238780, Int.negSucc 77468331193625, Int.negSucc 51781253323751, Int.ofNat 114311202453977,
    Int.negSucc 115135151056004, Int.ofNat 47217034476819, Int.ofNat 66775645894921, Int.negSucc 116823230008154, Int.ofNat 38730432481910, Int.ofNat 52874108562606, Int.negSucc 33832067717672, Int.negSucc 3480377343495,
    Int.ofNat 1384795600740, Int.negSucc 515287122043, Int.ofNat 97275000765, Int.negSucc 12618575989, Int.ofNat 1261995659, Int.negSucc 102713796, Int.ofNat 6816470, Int.negSucc 107707,
    Int.negSucc 135211, Int.negSucc 10493, Int.ofNat 60909, Int.negSucc 35206, Int.ofNat 2516, Int.ofNat 9889, Int.negSucc 7832, Int.ofNat 2657,
    Int.ofNat 405, Int.negSucc 1190, Int.ofNat 931, Int.negSucc 513, Int.ofNat 225, Int.negSucc 86, Int.ofNat 27, Int.negSucc 9
],
  [
    Int.ofNat 9199711037190, Int.negSucc 28008991853034, Int.ofNat 50291568960100, Int.negSucc 91986709398191, Int.ofNat 144633631400590, Int.negSucc 216453336475790, Int.ofNat 294341517055541, Int.negSucc 388551244499141,
    Int.ofNat 478581249664531, Int.negSucc 576682456821859, Int.ofNat 653383565852659, Int.negSucc 722719790621857, Int.ofNat 748098819268555, Int.negSucc 745843398629846, Int.ofNat 680230963226220, Int.negSucc 571681033534144,
    Int.ofNat 399993068860338, Int.negSucc 191183433622879, Int.negSucc 43877186974427, Int.ofNat 277482221952655, Int.negSucc 464990549888406, Int.ofNat 591811754368843, Int.negSucc 603719170774614, Int.ofNat 520591418478057,
    Int.negSucc 324385083364129, Int.ofNat 74019947320094, Int.ofNat 183876140421646, Int.negSucc 390522951791067, Int.ofNat 469927729947209, Int.negSucc 429396773139376, Int.ofNat 248803327467033, Int.negSucc 12716375913055,
    Int.negSucc 207364680374433, Int.ofNat 345975896570430, Int.negSucc 327165454665146, Int.ofNat 200941587425004, Int.ofNat 659935981452, Int.negSucc 183146467734823, Int.ofNat 248874648049126, Int.negSucc 211711750714804,
    Int.ofNat 70274089958653, Int.ofNat 91123027514455, Int.negSucc 169259364784654, Int.ofNat 164796646026916, Int.negSucc 70642668700785, Int.negSucc 65109554423907, Int.ofNat 130228603794389, Int.negSucc 111261618486995,
    Int.ofNat 39214763645164, Int.ofNat 66775645845281, Int.negSucc 121544695510702, Int.ofNat 43372467031155, Int.ofNat 56422061541907, Int.negSucc 36768055870129, Int.negSucc 3710957808992, Int.ofNat 1523169106416,
    Int.negSucc 583075673884, Int.ofNat 112326616833, Int.negSucc 14841555485, Int.ofNat 1510528084, Int.negSucc 125140487, Int.ofNat 8569707, Int.negSucc 191050, Int.negSucc 191015,
    Int.ofNat 20765, Int.ofNat 63882, Int.negSucc 48567, Int.ofNat 10583, Int.ofNat 8667, Int.negSucc 9541, Int.ofNat 4344, Int.negSucc 423,
    Int.negSucc 986, Int.ofNat 976, Int.negSucc 596, Int.ofNat 280, Int.negSucc 114, Int.ofNat 37, Int.negSucc 12, Int.ofNat 1
],
  [
    Int.negSucc 324405660109763, Int.ofNat 644595638455967, Int.negSucc 653842731833913, Int.ofNat 653508993260549, Int.negSucc 662992721942386, Int.ofNat 659508307199806, Int.negSucc 658402993273214, Int.ofNat 639222119060226,
    Int.negSucc 611626019856647, Int.ofNat 560916298114886, Int.negSucc 489855286818911, Int.ofNat 394609971112651, Int.negSucc 271022517449854, Int.ofNat 132067488342194, Int.ofNat 31698012926016, Int.negSucc 186934382229585,
    Int.ofNat 345823729895941, Int.negSucc 459337461470158, Int.ofNat 541107780636297, Int.negSucc 544698219801069, Int.ofNat 486744419456980, Int.negSucc 352367867516225, Int.ofNat 162687829527599, Int.ofNat 44928593037906,
    Int.negSucc 251579447009387, Int.ofNat 384008594303118, Int.negSucc 443711360242160, Int.ofNat 382302203287262, Int.negSucc 234354176018579, Int.ofNat 33508189770216, Int.ofNat 174801448197927, Int.negSucc 299601682871516,
    Int.ofNat 335876950550942, Int.negSucc 244784709926938, Int.ofNat 75945590455458, Int.ofNat 96044645131207, Int.negSucc 230291120881007, Int.ofNat 242454301459873, Int.negSucc 156479487164460, Int.ofNat 17511449844741,
    Int.ofNat 129415562893684, Int.negSucc 184606255452754, Int.ofNat 143404164726679, Int.negSucc 44495909220369, Int.negSucc 84206385209246, Int.ofNat 145777553707945, Int.negSucc 101974552590669, Int.ofNat 17461907175866,
    Int.ofNat 70317868089949, Int.negSucc 116823229964145, Int.ofNat 43372467022403, Int.ofNat 57653982814736, Int.negSucc 38327762588423, Int.negSucc 3855155007631, Int.ofNat 1622770219565, Int.negSucc 636848105461,
    Int.ofNat 125114798412, Int.negSucc 16836154278, Int.ofNat 1743900991, Int.negSucc 147033931, Int.ofNat 10354632, Int.negSucc 294520, Int.negSucc 243791, Int.ofNat 56803,
    Int.ofNat 63004, Int.negSucc 61073, Int.ofNat 19219, Int.ofNat 6845, Int.negSucc 10964, Int.ofNat 5934, Int.negSucc 1214, Int.negSucc 810,
    Int.ofNat 1044, Int.negSucc 695, Int.ofNat 346, Int.negSucc 146, Int.ofNat 51, Int.negSucc 16, Int.ofNat 3, Int.negSucc 2
],
  [
    Int.ofNat 148581026622565, Int.negSucc 286044798855344, Int.ofNat 278881733412964, Int.negSucc 248672484967998, Int.ofNat 222172509999567, Int.negSucc 170712953639650, Int.ofNat 123130546773496, Int.negSucc 49218315365275,
    Int.negSucc 18902700948336, Int.ofNat 111385134337227, Int.negSucc 192694244309018, Int.ofNat 289688239440709, Int.negSucc 365612361357815, Int.ofNat 439742428004764, Int.negSucc 480124692942662, Int.ofNat 494907768922395,
    Int.negSucc 467341851032912, Int.ofNat 394209687088854, Int.negSucc 285882827980851, Int.ofNat 132289204250484, Int.ofNat 24222658308551, Int.negSucc 193547424492515, Int.ofNat 315552403274830, Int.negSucc 396304658331219,
    Int.ofNat 394900277602994, Int.negSucc 317200292048263, Int.ofNat 180539889650901, Int.ofNat 4224823773104, Int.negSucc 164188814964119, Int.ofNat 288673493635072, Int.negSucc 316224628912532, Int.ofNat 251424732371985,
    Int.negSucc 119852406288505, Int.negSucc 55179244570518, Int.ofNat 183134345533270, Int.negSucc 244132760666316, Int.ofNat 207303278539891, Int.negSucc 81150458165516, Int.negSucc 52721436499125, Int.ofNat 161351132270467,
    Int.negSucc 186709721647499, Int.ofNat 108039097892628, Int.ofNat 972657814256, Int.negSucc 104737551549732, Int.ofNat 149575748011722, Int.negSucc 84941862144389, Int.negSucc 12157885143357, Int.ofNat 75508162727451,
    Int.negSucc 103485045887619, Int.ofNat 38730432489482, Int.ofNat 56422061539157, Int.negSucc 38327762587369, Int.negSucc 3904208252161, Int.ofNat 1674909670762, Int.negSucc 671445734088, Int.ofNat 134434073100,
    Int.negSucc 18421930203, Int.ofNat 1942133047, Int.negSucc 166642420, Int.ofNat 12037970, Int.negSucc 409574, Int.negSucc 291826, Int.ofNat 96700, Int.ofNat 58339,
    Int.negSucc 72973, Int.ofNat 28800, Int.ofNat 4291, Int.negSucc 12239, Int.ofNat 7635, Int.negSucc 2101, Int.negSucc 611, Int.ofNat 1127,
    Int.negSucc 815, Int.ofNat 424, Int.negSucc 184, Int.ofNat 66, Int.negSucc 23, Int.ofNat 4, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 155632991441606, Int.negSucc 311238777011616, Int.ofNat 323378049983457, Int.negSucc 335261832135341, Int.ofNat 356746717092593, Int.negSucc 377210960672698, Int.ofNat 401698010895715, Int.negSucc 423471600660411,
    Int.ofNat 440204163657755, Int.negSucc 451445087457577, Int.ofNat 445514922713240, Int.negSucc 430988913781709, Int.ofNat 386709566965259, Int.negSucc 332823128787777, Int.ofNat 241940012048804, Int.negSucc 146532498655228,
    Int.ofNat 20247465835987, Int.ofNat 96029593128277, Int.negSucc 218223972004854, Int.ofNat 308620292715119, Int.negSucc 366525442830768, Int.ofNat 376018906019950, Int.negSucc 323194985982211, Int.ofNat 230109703255691,
    Int.negSucc 83649637299979, Int.negSucc 60740730790015, Int.ofNat 200948034277446, Int.negSucc 285719333419878, Int.ofNat 299265180123446, Int.negSucc 244806526116434, Int.ofNat 114298588342422, Int.ofNat 27749825609578,
    Int.negSucc 163228195839940, Int.ofNat 235889893651842, Int.negSucc 217163709652023, Int.ofNat 136187305133091, Int.ofNat 3050874934282, Int.negSucc 123031269665916, Int.ofNat 177408006548452, Int.negSucc 164571122335148,
    Int.ofNat 62536680160704, Int.ofNat 52207222441225, Int.negSucc 120408986605324, Int.ofNat 137305677093621, Int.negSucc 61980118461078, Int.negSucc 40190376221565, Int.ofNat 79322150897644, Int.negSucc 84558519863931,
    Int.ofNat 30318029227209, Int.ofNat 52874108529293, Int.negSucc 36768055861007, Int.negSucc 3855155009812, Int.ofNat 1674909671162, Int.negSucc 683388010793, Int.ofNat 139349273605, Int.negSucc 19443780327,
    Int.ofNat 2086567756, Int.negSucc 182208271, Int.ofNat 13471654, Int.negSucc 523452, Int.negSucc 331744, Int.ofNat 137205, Int.ofNat 50171, Int.negSucc 83479,
    Int.ofNat 38967, Int.ofNat 905, Int.negSucc 13207, Int.ofNat 9407, Int.negSucc 3132, Int.negSucc 335, Int.ofNat 1197, Int.negSucc 945,
    Int.ofNat 516, Int.negSucc 231, Int.ofNat 85, Int.negSucc 30, Int.ofNat 6, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 171673526924089, Int.ofNat 334722825498077, Int.negSucc 336266852165889, Int.ofNat 319815716247456, Int.negSucc 312540414742253, Int.ofNat 285314982836085, Int.negSucc 265447795595253, Int.ofNat 223424485732361,
    Int.negSucc 186616620864547, Int.ofNat 127034599473180, Int.negSucc 71240217694547, Int.negSucc 3641765351547, Int.ofNat 73915420185744, Int.negSucc 152470729623917, Int.ofNat 222058997582051, Int.negSucc 281197049708971,
    Int.ofNat 324090340084516, Int.negSucc 334261602356014, Int.ofNat 322389153207139, Int.negSucc 263581342951625, Int.ofNat 186310379986649, Int.negSucc 71157612986018, Int.negSucc 43469754578707, Int.ofNat 157354948157605,
    Int.negSucc 241901909267899, Int.ofNat 275888344030134, Int.negSucc 263785498564152, Int.ofNat 182877129665276, Int.negSucc 75026277947774, Int.negSucc 56128185772069, Int.ofNat 164689502869209, Int.negSucc 216995924849709,
    Int.ofNat 213956572487454, Int.negSucc 130465930467082, Int.ofNat 19521942043003, Int.ofNat 92895653227647, Int.negSucc 170679133296223, Int.ofNat 161537415792135, Int.negSucc 102188206071661, Int.negSucc 1254999328233,
    Int.ofNat 101112725084423, Int.negSucc 125557311305088, Int.ofNat 102807105736099, Int.negSucc 27031183392172, Int.negSucc 64917466629504, Int.ofNat 80898484955708, Int.negSucc 60706063603388, Int.ofNat 17308384373643,
    Int.ofNat 47425520092363, Int.negSucc 33832067707879, Int.negSucc 3710957811610, Int.ofNat 1622770220174, Int.negSucc 671445734203, Int.ofNat 139349273614, Int.negSucc 19796767151, Int.ofNat 2162738085,
    Int.negSucc 192227949, Int.ofNat 14517513, Int.negSucc 620235, Int.negSucc 361720, Int.ofNat 174116, Int.ofNat 39969, Int.negSucc 92001, Int.ofNat 48963,
    Int.negSucc 3087, Int.negSucc 13774, Int.ofNat 11140, Int.negSucc 4265, Int.ofNat 24, Int.ofNat 1234, Int.negSucc 1075, Int.ofNat 616,
    Int.negSucc 284, Int.ofNat 108, Int.negSucc 39, Int.ofNat 9, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 33572783497881, Int.ofNat 68707485339648, Int.negSucc 73947258967689, Int.ofNat 82400403548544, Int.negSucc 93619332330300, Int.ofNat 108194413696898, Int.negSucc 123479590885528, Int.ofNat 141965256468390,
    Int.negSucc 157640196374818, Int.ofNat 175595892832773, Int.negSucc 185680963239496, Int.ofNat 196059857151651, Int.negSucc 192703527685172, Int.ofNat 186915132051400, Int.negSucc 162870377827272, Int.ofNat 134353589256915,
    Int.negSucc 88017628776762, Int.ofNat 38266316266382, Int.ofNat 20305337779986, Int.negSucc 76189260646035, Int.ofNat 123310734954856, Int.negSucc 157912551758895, Int.ofNat 165198143888841, Int.negSucc 153053874257404,
    Int.ofNat 108836401158770, Int.negSucc 50377951209782, Int.negSucc 19694185020883, Int.ofNat 84537885425883, Int.negSucc 124414278927320, Int.ofNat 138971906230217, Int.negSucc 109704980349194, Int.ofNat 56817602386800,
    Int.ofNat 12288932089938, Int.negSucc 76606312521738, Int.ofNat 105658467592920, Int.negSucc 103938105287006, Int.ofNat 59154160527035, Int.ofNat 5235410479258, Int.negSucc 55652262830007, Int.ofNat 88143931001109,
    Int.negSucc 69779260244135, Int.ofNat 22366428045736, Int.ofNat 23579117743948, Int.negSucc 63017824104847, Int.ofNat 57265780863365, Int.negSucc 17471827743383, Int.negSucc 7518026906941, Int.ofNat 36278222587236,
    Int.negSucc 29851854560084, Int.negSucc 3480377324089, Int.ofNat 1523169101173, Int.negSucc 636848104249, Int.ofNat 134434072857, Int.negSucc 19443780284, Int.ofNat 2162738078, Int.negSucc 195687245,
    Int.ofNat 15069324, Int.negSucc 685198, Int.negSucc 381399, Int.ofNat 203584, Int.ofNat 29757, Int.negSucc 98368, Int.ofNat 58013, Int.negSucc 7275,
    Int.negSucc 13967, Int.ofNat 12730, Int.negSucc 5428, Int.ofNat 448, Int.ofNat 1237, Int.negSucc 1197, Int.ofNat 719, Int.negSucc 343,
    Int.ofNat 134, Int.negSucc 48, Int.ofNat 12, Int.negSucc 5, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LHB_bx0_p7 : List (List Int) := [
  [
    Int.ofNat 72878286248919, Int.negSucc 142661917681260, Int.ofNat 144517405761352, Int.negSucc 139906886064425, Int.ofNat 139730278800690, Int.negSucc 132338868951813, Int.ofNat 128347572002471, Int.negSucc 116207586412959,
    Int.ofNat 106000018204550, Int.negSucc 87119568396321, Int.ofNat 68583821405897, Int.negSucc 42225848149541, Int.ofNat 15164618131513, Int.ofNat 16330721048356, Int.negSucc 48126526738252, Int.ofNat 77729052194261,
    Int.negSucc 105139933599421, Int.ofNat 121459010029343, Int.negSucc 131599881544615, Int.ofNat 123286319246954, Int.negSucc 105929510149445, Int.ofNat 70466210966375, Int.negSucc 28116830006668, Int.negSucc 19707718973283,
    Int.ofNat 65377939262124, Int.negSucc 95459848185380, Int.ofNat 111962215550729, Int.negSucc 98982085431262, Int.ofNat 69292748135622, Int.negSucc 20965801490823, Int.negSucc 31486274056480, Int.ofNat 69758850377263,
    Int.negSucc 92346447656000, Int.ofNat 79442143458955, Int.negSucc 45742245744914, Int.negSucc 1083014584171, Int.ofNat 49197499531276, Int.negSucc 67012092126701, Int.ofNat 64259241032924, Int.negSucc 31964178506405,
    Int.negSucc 14166077506300, Int.ofNat 40602578004659, Int.negSucc 53000935649933, Int.ofNat 36509722238465, Int.ofNat 971756660609, Int.negSucc 16512907272946, Int.ofNat 28570409158903, Int.negSucc 20524622818416,
    Int.negSucc 3177529590471, Int.ofNat 1384795585374, Int.negSucc 583075669769, Int.ofNat 125114797468, Int.negSucc 18421930015, Int.ofNat 2086567723, Int.negSucc 192227944, Int.ofNat 15069323,
    Int.negSucc 708077, Int.negSucc 391077, Int.ofNat 222571, Int.ofNat 21562, Int.negSucc 102671, Int.ofNat 65445, Int.negSucc 11194, Int.negSucc 13875,
    Int.ofNat 14104, Int.negSucc 6550, Int.ofNat 906, Int.ofNat 1207, Int.negSucc 1309, Int.ofNat 823, Int.negSucc 404, Int.ofNat 163,
    Int.negSucc 60, Int.ofNat 16, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 4560049188783, Int.ofNat 8550776649662, Int.negSucc 8840740912955, Int.ofNat 7976987525127, Int.negSucc 7941939968922, Int.ofNat 6721440984389, Int.negSucc 6265320064152, Int.ofNat 4617761292364,
    Int.negSucc 3634459573826, Int.ofNat 1553132643814, Int.negSucc 6113794811, Int.negSucc 2349414886315, Int.ofNat 4311527116474, Int.negSucc 6512725756724, Int.ofNat 8445430291371, Int.negSucc 9774904617230,
    Int.ofNat 10931119215237, Int.negSucc 10572656261384, Int.ofNat 10136354571073, Int.negSucc 7661297040642, Int.ofNat 5283045881797, Int.negSucc 1296966768649, Int.negSucc 2278475481444, Int.ofNat 5848806538591,
    Int.negSucc 8654225660965, Int.ofNat 9359205147921, Int.negSucc 9231862294436, Int.ofNat 6108704314040, Int.negSucc 2700460878312, Int.negSucc 1969741758026, Int.ofNat 5939035522850, Int.negSucc 7731397826145,
    Int.ofNat 8262957555368, Int.negSucc 5147721269789, Int.ofNat 1399533751757, Int.ofNat 2872162932418, Int.negSucc 6462959990439, Int.ofNat 6252724871686, Int.negSucc 4850647901464, Int.ofNat 846387218282,
    Int.ofNat 3426472114306, Int.negSucc 4688619028276, Int.ofNat 4890935062876, Int.negSucc 2218264953114, Int.negSucc 1746538794489, Int.ofNat 2407255892570, Int.negSucc 2969392876810, Int.ofNat 1497983124975,
    Int.ofNat 1219142548332, Int.negSucc 515287129002, Int.ofNat 112326618717, Int.negSucc 16836154714, Int.ofNat 1942133134, Int.negSucc 182208286, Int.ofNat 14517515, Int.negSucc 685198,
    Int.negSucc 391077, Int.ofNat 229123, Int.ofNat 17010, Int.negSucc 105119, Int.ofNat 70715, Int.negSucc 14390, Int.negSucc 13631, Int.ofNat 15213,
    Int.negSucc 7558, Int.ofNat 1358, Int.ofNat 1155, Int.negSucc 1401, Int.ofNat 920, Int.negSucc 463, Int.ofNat 193, Int.negSucc 72,
    Int.ofNat 21, Int.negSucc 8, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 4237155637880, Int.negSucc 8220499454081, Int.ofNat 8353246433103, Int.negSucc 7961221963503, Int.ofNat 7929296158748, Int.negSucc 7327724199850, Int.ofNat 7033124844797, Int.negSucc 6118433899844,
    Int.ofNat 5434984698083, Int.negSucc 4118507296739, Int.ofNat 2950472804982, Int.negSucc 1239307743600, Int.negSucc 381394680077, Int.ofNat 2280345727323, Int.negSucc 4080717779121, Int.ofNat 5687119690184,
    Int.negSucc 7098734369791, Int.ofNat 7721919056458, Int.negSucc 8009960230038, Int.ofNat 7060280957936, Int.negSucc 5728507873555, Int.ofNat 3252851516616, Int.negSucc 612952996960, Int.negSucc 2279993296381,
    Int.ofNat 4831069285805, Int.negSucc 6265513399248, Int.ofNat 6872419054280, Int.negSucc 5559553427740, Int.ofNat 3488516636686, Int.negSucc 334401474290, Int.negSucc 2747094490536, Int.ofNat 4756457678167,
    Int.negSucc 5753584552919, Int.ofNat 4443709423408, Int.negSucc 2163659095834, Int.negSucc 791027478708, Int.ofNat 3549653437921, Int.negSucc 4189764279149, Int.ofNat 3717398470974, Int.negSucc 1420246123528,
    Int.negSucc 1406290952960, Int.ofNat 2731669885001, Int.negSucc 3252031515089, Int.ofNat 1914056260662, Int.ofNat 478813874091, Int.negSucc 1181975203226, Int.ofNat 1803137386268, Int.negSucc 1099088519367,
    Int.negSucc 439509818477, Int.ofNat 97275014189, Int.negSucc 14841559080, Int.ofNat 1743901816, Int.negSucc 166642585, Int.ofNat 13471683, Int.negSucc 620239, Int.negSucc 381399,
    Int.ofNat 222571, Int.ofNat 17010, Int.negSucc 105909, Int.ofNat 73445, Int.negSucc 16476, Int.negSucc 13370, Int.ofNat 16019, Int.negSucc 8381,
    Int.ofNat 1765, Int.ofNat 1090, Int.negSucc 1477, Int.ofNat 1008, Int.negSucc 522, Int.ofNat 221, Int.negSucc 84, Int.ofNat 26,
    Int.negSucc 9, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 1018507524467, Int.ofNat 1985109110946, Int.negSucc 2012757792837, Int.ofNat 1932408880378, Int.negSucc 1925232545187, Int.ofNat 1798877755935, Int.negSucc 1732959411690, Int.ofNat 1534423349074,
    Int.negSucc 1378389593579, Int.ofNat 1083520001248, Int.negSucc 812086147021, Int.ofNat 417654019020, Int.negSucc 34653689992, Int.negSucc 416361718373, Int.ofNat 850269191495, Int.negSucc 1249039882471,
    Int.ofNat 1601481931712, Int.negSucc 1784450145761, Int.ofNat 1879129225205, Int.negSucc 1697813242827, Int.ofNat 1408638086466, Int.negSucc 856044827938, Int.ofNat 243965748137, Int.ofNat 437396546088,
    Int.negSucc 1051318039087, Int.ofNat 1424200507240, Int.negSucc 1597481132931, Int.ofNat 1337364381202, Int.negSucc 876903308025, Int.ofNat 158565348202, Int.ofNat 564880547995, Int.negSucc 1061898623954,
    Int.ofNat 1322130303617, Int.negSucc 1062606107198, Int.ofNat 554305646007, Int.ofNat 123191347387, Int.negSucc 771326555150, Int.ofNat 956498632974, Int.negSucc 872359075843, Int.ofNat 368083806644,
    Int.ofNat 276955328028, Int.negSucc 604248787795, Int.ofNat 742690506623, Int.negSucc 460504567331, Int.negSucc 74781278509, Int.ofNat 250550370279, Int.negSucc 404223360592, Int.ofNat 258185586294,
    Int.ofNat 81250160836, Int.negSucc 12618577063, Int.ofNat 1510528365, Int.negSucc 147033994, Int.ofNat 12037983, Int.negSucc 523454, Int.negSucc 361720, Int.ofNat 203584,
    Int.ofNat 21562, Int.negSucc 105119, Int.ofNat 73445, Int.negSucc 17203, Int.negSucc 13206, Int.ofNat 16510, Int.negSucc 8963, Int.ofNat 2090,
    Int.ofNat 1024, Int.negSucc 1535, Int.ofNat 1083, Int.negSucc 574, Int.ofNat 249, Int.negSucc 97, Int.ofNat 30, Int.negSucc 10,
    Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 147965311982, Int.negSucc 288918302169, Int.ofNat 292695392718, Int.negSucc 281837162342, Int.ofNat 280837508263, Int.negSucc 263558527682, Int.ofNat 254284632487, Int.negSucc 226707490033,
    Int.ofNat 204537184256, Int.negSucc 162985063819, Int.ofNat 124106611884, Int.negSucc 67816244135, Int.ofNat 12554366515, Int.ofNat 52634775853, Int.negSucc 115765352599, Int.ofNat 174441659579,
    Int.negSucc 226460885175, Int.ofNat 255012424870, Int.negSucc 270315324482, Int.ofNat 246767568649, Int.negSucc 206608560432, Int.ofNat 128850741712, Int.negSucc 41233555150, Int.negSucc 56937987883,
    Int.ofNat 146239551452, Int.negSucc 202106626907, Int.ofNat 228967530337, Int.negSucc 194482273930, Int.ofNat 129789081712, Int.negSucc 27762828221, Int.negSucc 76414098067, Int.ofNat 149507581756,
    Int.negSucc 188617364278, Int.ofNat 154210466845, Int.negSucc 82674834944, Int.negSucc 13871882223, Int.ofNat 107279676399, Int.negSucc 136102232215, Int.ofNat 125641415055, Int.negSucc 55185915756,
    Int.negSucc 36623955901, Int.ofNat 84781586898, Int.negSucc 105736356912, Int.ofNat 67073967770, Int.ofNat 8453519371, Int.negSucc 34488834618, Int.ofNat 57096708362, Int.negSucc 37263618562,
    Int.negSucc 10346430258, Int.ofNat 1261987333, Int.negSucc 125138259, Int.ofNat 10354122, Int.negSucc 409472, Int.negSucc 331761, Int.ofNat 174119, Int.ofNat 29757,
    Int.negSucc 102671, Int.ofNat 70715, Int.negSucc 16476, Int.negSucc 13206, Int.ofNat 16673, Int.negSucc 9265, Int.ofNat 2298, Int.ofNat 973,
    Int.negSucc 1576, Int.ofNat 1142, Int.negSucc 619, Int.ofNat 273, Int.negSucc 107, Int.ofNat 33, Int.negSucc 11, Int.ofNat 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 15843105374, Int.ofNat 30967798207, Int.negSucc 31357931593, Int.ofNat 30245740486, Int.negSucc 30142097592, Int.ofNat 28359025736, Int.negSucc 27385616540, Int.ofNat 24511875205,
    Int.negSucc 22169654296, Int.ofNat 17801065674, Int.negSucc 13673067489, Int.ofNat 7709456478, Int.negSucc 1815709921, Int.negSucc 5143116747, Int.ofNat 11909696565, Int.negSucc 18238709320,
    Int.ofNat 23861456733, Int.negSucc 27041913291, Int.ofNat 28779080063, Int.negSucc 26432701048, Int.ofNat 22249309422, Int.negSucc 14081121264, Int.ofNat 4779883466, Int.ofNat 5681604021,
    Int.negSucc 15253714083, Int.ofNat 21343028198, Int.negSucc 24327508013, Int.ofNat 20842190117, Int.negSucc 14052258394, Int.ofNat 3272242639, Int.ofNat 7829277062, Int.negSucc 15713763554,
    Int.ofNat 19986884932, Int.negSucc 16509352935, Int.ofNat 8991820464, Int.ofNat 1231390342, Int.negSucc 11192231553, Int.ofNat 14401243194, Int.negSucc 13392159258, Int.ofNat 6021564874,
    Int.ofNat 3696604257, Int.negSucc 8895209132, Int.ofNat 11193677882, Int.negSucc 7199161890, Int.negSucc 754075104, Int.ofNat 3577375898, Int.negSucc 6016540083, Int.ofNat 3979366833,
    Int.ofNat 1016818015, Int.negSucc 102709309, Int.ofNat 8568510, Int.negSucc 294245, Int.negSucc 291881, Int.ofNat 137215, Int.ofNat 39968, Int.negSucc 98368,
    Int.ofNat 65445, Int.negSucc 14390, Int.negSucc 13370, Int.ofNat 16510, Int.negSucc 9265, Int.ofNat 2369, Int.ofNat 944, Int.negSucc 1601,
    Int.ofNat 1183, Int.negSucc 651, Int.ofNat 292, Int.negSucc 117, Int.ofNat 39, Int.negSucc 13, Int.ofNat 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 1348233094, Int.negSucc 2637274809, Int.ofNat 2669652199, Int.negSucc 2578063404, Int.ofNat 2569518423, Int.negSucc 2421862637, Int.ofNat 2340307731, Int.negSucc 2100575964,
    Int.ofNat 1903286470, Int.negSucc 1536437962, Int.ofNat 1187379220, Int.negSucc 683753937, Int.ofNat 183707367, Int.ofNat 407217353, Int.negSucc 983443866, Int.ofNat 1524925119,
    Int.negSucc 2006694412, Int.ofNat 2284966031, Int.negSucc 2438949959, Int.ofNat 2250048189, Int.negSucc 1901326354, Int.ofNat 1215894739, Int.negSucc 429376276, Int.negSucc 457853050,
    Int.ofNat 1273077508, Int.negSucc 1797915389, Int.ofNat 2058644129, Int.negSucc 1774768235, Int.ofNat 1205452885, Int.negSucc 296906934, Int.negSucc 644554094, Int.ofNat 1319076537,
    Int.negSucc 1688009509, Int.ofNat 1404667715, Int.negSucc 773686957, Int.negSucc 89297745, Int.ofNat 934424363, Int.negSucc 1214885718, Int.ofNat 1135774358, Int.negSucc 519076699,
    Int.negSucc 300993728, Int.ofNat 745754869, Int.negSucc 944542556, Int.ofNat 613348829, Int.ofNat 55249870, Int.negSucc 297429937, Int.ofNat 505858006, Int.negSucc 337664238,
    Int.negSucc 81276757, Int.ofNat 6819581, Int.negSucc 191881, Int.negSucc 243599, Int.ofNat 96662, Int.ofNat 50178, Int.negSucc 92002, Int.ofNat 58013,
    Int.negSucc 11194, Int.negSucc 13631, Int.ofNat 16019, Int.negSucc 8963, Int.ofNat 2298, Int.ofNat 944, Int.negSucc 1608, Int.ofNat 1204,
    Int.negSucc 673, Int.ofNat 306, Int.negSucc 123, Int.ofNat 42, Int.negSucc 15, Int.ofNat 2, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 94088307, Int.ofNat 184245179, Int.negSucc 186404118, Int.ofNat 180307072, Int.negSucc 179709470, Int.ofNat 169784310, Int.negSucc 164186293, Int.ofNat 147892005,
    Int.negSucc 134294234, Int.ofNat 109126451, Int.negSucc 84972003, Int.ofNat 50156662, Int.negSucc 15425199, Int.negSucc 25719343, Int.ofNat 65908855, Int.negSucc 103969869,
    Int.ofNat 137805102, Int.negSucc 157910793, Int.ofNat 169136588, Int.negSucc 156917736, Int.ofNat 133218316, Int.negSucc 86264794, Int.ofNat 31905917, Int.ofNat 29691607,
    Int.negSucc 86481539, Int.ofNat 123637495, Int.negSucc 142311215, Int.ofNat 123622650, Int.negSucc 84709787, Int.ofNat 22192092, Int.ofNat 42965048, Int.negSucc 90196942,
    Int.ofNat 116218801, Int.negSucc 97539226, Int.ofNat 54438831, Int.ofNat 4961185, Int.negSucc 63342037, Int.ofNat 83374763, Int.negSucc 78416799, Int.ofNat 36452364,
    Int.ofNat 19746698, Int.negSucc 50694446, Int.ofNat 64694423, Int.negSucc 42407514, Int.negSucc 3127109, Int.ofNat 19893814, Int.negSucc 34388475, Int.ofNat 23155016,
    Int.ofNat 5219036, Int.negSucc 112119, Int.negSucc 189837, Int.ofNat 56533, Int.ofNat 58393, Int.negSucc 83489, Int.ofNat 48965, Int.negSucc 7275,
    Int.negSucc 13875, Int.ofNat 15213, Int.negSucc 8381, Int.ofNat 2090, Int.ofNat 973, Int.negSucc 1601, Int.ofNat 1204, Int.negSucc 680,
    Int.ofNat 314, Int.negSucc 129, Int.ofNat 43, Int.negSucc 15, Int.ofNat 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LHB_bx0_p8 : List (List Int) := [
  [
    Int.ofNat 4939118, Int.negSucc 9726880, Int.ofNat 9800446, Int.negSucc 9550840, Int.ofNat 9494319, Int.negSucc 9057893, Int.ofNat 8752523, Int.negSucc 7991224,
    Int.ofNat 7277590, Int.negSucc 6049568, Int.ofNat 4789326, Int.negSucc 3036130, Int.ofNat 1220855, Int.ofNat 907603, Int.negSucc 3019866, Int.ofNat 5053938,
    Int.negSucc 6854963, Int.ofNat 8025453, Int.negSucc 8669709, Int.ofNat 8203439, Int.negSucc 7039866, Int.ofNat 4749701, Int.negSucc 1977242, Int.negSucc 1172544,
    Int.ofNat 4117245, Int.negSucc 6145550, Int.ofNat 7178022, Int.negSucc 6413194, Int.ofNat 4507014, Int.negSucc 1426420, Int.negSucc 1866890, Int.ofNat 4353822,
    Int.negSucc 5742277, Int.ofNat 4999243, Int.negSucc 2931325, Int.ofNat 16424, Int.ofNat 2895960, Int.negSucc 4058656, Int.ofNat 3927133, Int.negSucc 1998027,
    Int.negSucc 700362, Int.ofNat 2328086, Int.negSucc 3122489, Int.ofNat 2194260, Int.negSucc 93364, Int.negSucc 796219, Int.ofNat 1610550, Int.negSucc 1199235,
    Int.negSucc 59017, Int.negSucc 134683, Int.ofNat 20622, Int.ofNat 63036, Int.negSucc 72979, Int.ofNat 38969, Int.negSucc 3087, Int.negSucc 13967,
    Int.ofNat 14104, Int.negSucc 7558, Int.ofNat 1765, Int.ofNat 1024, Int.negSucc 1576, Int.ofNat 1183, Int.negSucc 673, Int.ofNat 314,
    Int.negSucc 129, Int.ofNat 45, Int.negSucc 15, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 12664, Int.ofNat 16921, Int.negSucc 16048, Int.negSucc 13, Int.ofNat 11692, Int.negSucc 33467, Int.ofNat 57007, Int.negSucc 81565,
    Int.ofNat 116530, Int.negSucc 139099, Int.ofNat 182017, Int.negSucc 195483, Int.ofNat 238341, Int.negSucc 233947, Int.ofNat 263900, Int.negSucc 234091,
    Int.ofNat 236063, Int.negSucc 179637, Int.ofNat 143011, Int.negSucc 70668, Int.negSucc 1110, Int.ofNat 65449, Int.negSucc 147687, Int.ofNat 174920,
    Int.negSucc 225582, Int.ofNat 198761, Int.negSucc 179811, Int.ofNat 110600, Int.negSucc 21211, Int.negSucc 50048, Int.ofNat 152199, Int.negSucc 178357,
    Int.ofNat 202266, Int.negSucc 160841, Int.ofNat 65847, Int.ofNat 16733, Int.negSucc 141687, Int.ofNat 189546, Int.negSucc 185163, Int.ofNat 130433,
    Int.ofNat 14028, Int.negSucc 121939, Int.ofNat 190783, Int.negSucc 194687, Int.ofNat 72398, Int.ofNat 45232, Int.negSucc 135687, Int.ofNat 165590,
    Int.negSucc 82753, Int.negSucc 8100, Int.ofNat 63245, Int.negSucc 60926, Int.ofNat 28771, Int.ofNat 910, Int.negSucc 13775, Int.ofNat 12730,
    Int.negSucc 6550, Int.ofNat 1358, Int.ofNat 1090, Int.negSucc 1535, Int.ofNat 1142, Int.negSucc 651, Int.ofNat 306, Int.negSucc 129,
    Int.ofNat 45, Int.negSucc 16, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 157481, Int.negSucc 278430, Int.ofNat 297889, Int.negSucc 244870, Int.ofNat 244806, Int.negSucc 174818, Int.ofNat 151368, Int.negSucc 64837,
    Int.ofNat 14627, Int.ofNat 83970, Int.negSucc 160204, Int.ofNat 258534, Int.negSucc 351026, Int.ofNat 426186, Int.negSucc 511841, Int.ofNat 532243,
    Int.negSucc 575283, Int.ofNat 511499, Int.negSucc 474676, Int.ofNat 320805, Int.negSucc 189794, Int.negSucc 12478, Int.ofNat 200015, Int.negSucc 356379,
    Int.ofNat 502531, Int.negSucc 506794, Int.ofNat 498177, Int.negSucc 319765, Int.ofNat 127195, Int.ofNat 116354, Int.negSucc 356479, Int.ofNat 450038,
    Int.negSucc 501469, Int.ofNat 337626, Int.negSucc 110944, Int.negSucc 136050, Int.ofNat 393789, Int.negSucc 417801, Int.ofNat 354283, Int.negSucc 130253,
    Int.negSucc 179376, Int.ofNat 313456, Int.negSucc 368933, Int.ofNat 239484, Int.ofNat 48548, Int.negSucc 163524, Int.ofNat 238705, Int.negSucc 176103,
    Int.negSucc 27897, Int.ofNat 58990, Int.negSucc 48053, Int.ofNat 19101, Int.ofNat 4315, Int.negSucc 13211, Int.ofNat 11140, Int.negSucc 5428,
    Int.ofNat 906, Int.ofNat 1155, Int.negSucc 1477, Int.ofNat 1083, Int.negSucc 619, Int.ofNat 292, Int.negSucc 123, Int.ofNat 43,
    Int.negSucc 15, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 236974, Int.ofNat 445568, Int.negSucc 462119, Int.ofNat 421211, Int.negSucc 423402, Int.ofNat 366670, Int.negSucc 349107, Int.ofNat 272411,
    Int.negSucc 228592, Int.ofNat 130194, Int.negSucc 56243, Int.negSucc 58260, Int.ofNat 157709, Int.negSucc 269988, Int.ofNat 375365, Int.negSucc 452071,
    Int.ofNat 526534, Int.negSucc 526416, Int.ofNat 525003, Int.negSucc 420764, Int.ofNat 316239, Int.negSucc 127104, Int.negSucc 54716, Int.ofNat 242544,
    Int.negSucc 406447, Int.ofNat 468725, Int.negSucc 491892, Int.ofNat 360537, Int.negSucc 198067, Int.negSucc 38614, Int.ofNat 264298, Int.negSucc 386978,
    Int.ofNat 449749, Int.negSucc 320912, Int.ofNat 132198, Int.ofNat 97593, Int.negSucc 318384, Int.ofNat 347732, Int.negSucc 298356, Int.ofNat 101153,
    Int.ofNat 146162, Int.negSucc 248697, Int.ofNat 286681, Int.negSucc 165831, Int.negSucc 57546, Int.ofNat 122947, Int.negSucc 168813, Int.ofNat 102393,
    Int.ofNat 51024, Int.negSucc 35248, Int.ofNat 10591, Int.ofNat 6843, Int.negSucc 12239, Int.ofNat 9408, Int.negSucc 4265, Int.ofNat 448,
    Int.ofNat 1207, Int.negSucc 1401, Int.ofNat 1008, Int.negSucc 574, Int.ofNat 273, Int.negSucc 117, Int.ofNat 42, Int.negSucc 15,
    Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 109448, Int.negSucc 211983, Int.ofNat 216517, Int.negSucc 206531, Int.ofNat 207781, Int.negSucc 192610, Int.ofNat 188196, Int.negSucc 164836,
    Int.ofNat 151460, Int.negSucc 117186, Int.ofNat 91984, Int.negSucc 46460, Int.ofNat 9365, Int.ofNat 42549, Int.negSucc 85838, Int.ofNat 131888,
    Int.negSucc 168137, Int.ofNat 189869, Int.negSucc 200838, Int.ofNat 181401, Int.negSucc 153366, Int.ofNat 91763, Int.negSucc 29913, Int.negSucc 46623,
    Int.ofNat 109876, Int.negSucc 151869, Int.ofNat 170530, Int.negSucc 141204, Int.ofNat 94360, Int.negSucc 13969, Int.negSucc 60446, Int.ofNat 114334,
    Int.negSucc 140745, Int.ofNat 108994, Int.negSucc 56045, Int.negSucc 18825, Int.ofNat 84632, Int.negSucc 99128, Int.ofNat 88059, Int.negSucc 29196,
    Int.negSucc 36946, Int.ofNat 64761, Int.negSucc 74442, Int.ofNat 36972, Int.ofNat 19362, Int.negSucc 27844, Int.ofNat 36259, Int.negSucc 13189,
    Int.negSucc 23423, Int.ofNat 3703, Int.ofNat 8350, Int.negSucc 10891, Int.ofNat 7620, Int.negSucc 3129, Int.ofNat 23, Int.ofNat 1237,
    Int.negSucc 1309, Int.ofNat 920, Int.negSucc 522, Int.ofNat 249, Int.negSucc 107, Int.ofNat 39, Int.negSucc 15, Int.ofNat 2,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 17010, Int.negSucc 28455, Int.ofNat 31218, Int.negSucc 23064, Int.ofNat 22640, Int.negSucc 12063, Int.ofNat 7975, Int.ofNat 4610,
    Int.negSucc 12642, Int.ofNat 26150, Int.negSucc 37689, Int.ofNat 49899, Int.negSucc 63150, Int.ofNat 70544, Int.negSucc 81883, Int.ofNat 80215,
    Int.negSucc 84519, Int.ofNat 70623, Int.negSucc 63072, Int.ofNat 37821, Int.negSucc 17327, Int.negSucc 11676, Int.ofNat 38768, Int.negSucc 57730,
    Int.ofNat 77172, Int.negSucc 72839, Int.ofNat 69278, Int.negSucc 40693, Int.ofNat 11489, Int.ofNat 22323, Int.negSucc 56587, Int.ofNat 66279,
    Int.negSucc 72033, Int.ofNat 46198, Int.negSucc 11981, Int.negSucc 22455, Int.ofNat 59781, Int.negSucc 61286, Int.ofNat 50785, Int.negSucc 18328,
    Int.negSucc 27803, Int.ofNat 46931, Int.negSucc 54741, Int.ofNat 36407, Int.ofNat 6847, Int.negSucc 25099, Int.ofNat 36930, Int.negSucc 29238,
    Int.negSucc 1322, Int.ofNat 8845, Int.negSucc 9258, Int.ofNat 5869, Int.negSucc 2088, Int.negSucc 338, Int.ofNat 1234, Int.negSucc 1197,
    Int.ofNat 823, Int.negSucc 463, Int.ofNat 221, Int.negSucc 97, Int.ofNat 33, Int.negSucc 13, Int.ofNat 2, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 58167, Int.ofNat 109266, Int.negSucc 113070, Int.ofNat 102655, Int.negSucc 102501, Int.ofNat 88033, Int.negSucc 82559, Int.ofNat 63170,
    Int.negSucc 50820, Int.ofNat 26294, Int.negSucc 6292, Int.negSucc 21722, Int.ofNat 47877, Int.negSucc 74592, Int.ofNat 101566, Int.negSucc 118638,
    Int.ofNat 136839, Int.negSucc 134318, Int.ofNat 132442, Int.negSucc 104282, Int.ofNat 75989, Int.negSucc 27929, Int.negSucc 19352, Int.ofNat 65306,
    Int.negSucc 106764, Int.ofNat 120189, Int.negSucc 124814, Int.ofNat 90252, Int.negSucc 47625, Int.negSucc 11645, Int.ofNat 69464, Int.negSucc 99102,
    Int.ofNat 114602, Int.negSucc 81769, Int.ofNat 33074, Int.ofNat 24343, Int.negSucc 81079, Int.ofNat 88968, Int.negSucc 76744, Int.ofNat 28024,
    Int.ofNat 35438, Int.negSucc 62769, Int.ofNat 73899, Int.negSucc 45607, Int.negSucc 11077, Int.ofNat 29920, Int.negSucc 43959, Int.ofNat 29983,
    Int.ofNat 8462, Int.negSucc 7471, Int.ofNat 4244, Int.negSucc 1190, Int.negSucc 616, Int.ofNat 1197, Int.negSucc 1075, Int.ofNat 719,
    Int.negSucc 404, Int.ofNat 193, Int.negSucc 84, Int.ofNat 30, Int.negSucc 11, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 42417, Int.negSucc 80872, Int.ofNat 83028, Int.negSucc 77124, Int.ofNat 77019, Int.negSucc 68549, Int.ofNat 65215, Int.negSucc 53336,
    Int.ofNat 45585, Int.negSucc 29783, Int.ofNat 16853, Int.ofNat 2225, Int.negSucc 19649, Int.ofNat 39190, Int.negSucc 57848, Int.ofNat 72358,
    Int.negSucc 85968, Int.ofNat 88298, Int.negSucc 89088, Int.ofNat 74004, Int.negSucc 57130, Int.ofNat 26908, Int.ofNat 3500, Int.negSucc 35235,
    Int.ofNat 63271, Int.negSucc 75812, Int.ofNat 80825, Int.negSucc 61746, Int.ofNat 35961, Int.ofNat 1882, Int.negSucc 38720, Int.ofNat 60255,
    Int.negSucc 71491, Int.ofNat 53216, Int.negSucc 24223, Int.negSucc 11935, Int.ofNat 47017, Int.negSucc 53693, Int.ofNat 47505, Int.negSucc 18332,
    Int.negSucc 19210, Int.ofNat 36180, Int.negSucc 43553, Int.ofNat 26956, Int.ofNat 5609, Int.negSucc 15768, Int.ofNat 24185, Int.negSucc 15891,
    Int.negSucc 5673, Int.ofNat 2819, Int.negSucc 465, Int.negSucc 802, Int.ofNat 1126, Int.negSucc 945, Int.ofNat 616, Int.negSucc 343,
    Int.ofNat 163, Int.negSucc 72, Int.ofNat 26, Int.negSucc 10, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LHB_bx0_p9 : List (List Int) := [
  [
    Int.negSucc 16141, Int.ofNat 31181, Int.negSucc 31778, Int.ofNat 30104, Int.negSucc 30047, Int.ofNat 27521, Int.negSucc 26451, Int.ofNat 22686,
    Int.negSucc 20134, Int.ofNat 14812, Int.negSucc 10432, Int.ofNat 3615, Int.ofNat 2473, Int.negSucc 9947, Int.ofNat 16709, Int.negSucc 22955,
    Int.ofNat 28241, Int.negSucc 30574, Int.ofNat 31588, Int.negSucc 27727, Int.ofNat 22542, Int.negSucc 12680, Int.ofNat 2414, Int.ofNat 9123,
    Int.negSucc 19163, Int.ofNat 25010, Int.negSucc 27594, Int.ofNat 22550, Int.negSucc 14555, Int.ofNat 1954, Int.ofNat 10426, Int.negSucc 18864,
    Int.ofNat 23389, Int.negSucc 18666, Int.ofNat 9920, Int.ofNat 1951, Int.negSucc 13477, Int.ofNat 16777, Int.negSucc 15714, Int.ofNat 7013,
    Int.ofNat 4430, Int.negSucc 10290, Int.ofNat 13310, Int.negSucc 8814, Int.negSucc 540, Int.ofNat 3429, Int.negSucc 6381, Int.ofNat 4242,
    Int.ofNat 1643, Int.ofNat 73, Int.negSucc 897, Int.ofNat 1024, Int.negSucc 811, Int.ofNat 516, Int.negSucc 284, Int.ofNat 134,
    Int.negSucc 60, Int.ofNat 21, Int.negSucc 9, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 441, Int.negSucc 1130, Int.ofNat 991, Int.negSucc 1321, Int.ofNat 1299, Int.negSucc 1683, Int.ofNat 1775, Int.negSucc 2157,
    Int.ofNat 2342, Int.negSucc 2636, Int.ofNat 2867, Int.negSucc 2952, Int.ofNat 3143, Int.negSucc 2887, Int.ofNat 2926, Int.negSucc 2251,
    Int.ofNat 2032, Int.negSucc 989, Int.ofNat 484, Int.ofNat 660, Int.negSucc 1335, Int.ofNat 2119, Int.negSucc 2673, Int.ofNat 2629,
    Int.negSucc 2700, Int.ofNat 1708, Int.negSucc 1108, Int.negSucc 307, Int.ofNat 1302, Int.negSucc 2103, Int.ofNat 2719, Int.negSucc 2138,
    Int.ofNat 1649, Int.negSucc 134, Int.negSucc 1192, Int.ofNat 2040, Int.negSucc 2721, Int.ofNat 1840, Int.negSucc 789, Int.negSucc 689,
    Int.ofNat 2149, Int.negSucc 2146, Int.ofNat 1620, Int.negSucc 294, Int.negSucc 1487, Int.ofNat 1932, Int.negSucc 1820, Int.ofNat 992,
    Int.ofNat 435, Int.negSucc 914, Int.ofNat 901, Int.negSucc 678, Int.ofNat 421, Int.negSucc 230, Int.ofNat 108, Int.negSucc 48,
    Int.ofNat 16, Int.negSucc 8, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 4323, Int.negSucc 8148, Int.ofNat 8421, Int.negSucc 7686, Int.ofNat 7679, Int.negSucc 6658, Int.ofNat 6266, Int.negSucc 4890,
    Int.ofNat 3992, Int.negSucc 2238, Int.ofNat 769, Int.ofNat 1247, Int.negSucc 3179, Int.ofNat 5117, Int.negSucc 7123, Int.ofNat 8372,
    Int.negSucc 9740, Int.ofNat 9567, Int.negSucc 9464, Int.ofNat 7424, Int.negSucc 5389, Int.ofNat 1916, Int.ofNat 1483, Int.negSucc 4759,
    Int.ofNat 7689, Int.negSucc 8546, Int.ofNat 8772, Int.negSucc 6155, Int.ofNat 3031, Int.ofNat 1226, Int.negSucc 5258, Int.ofNat 7147,
    Int.negSucc 7989, Int.ofNat 5336, Int.negSucc 1728, Int.negSucc 2357, Int.ofNat 6142, Int.negSucc 6283, Int.ofNat 5030, Int.negSucc 1289,
    Int.negSucc 3155, Int.ofNat 4745, Int.negSucc 5080, Int.ofNat 2613, Int.ofNat 1521, Int.negSucc 2683, Int.ofNat 3364, Int.negSucc 2007,
    Int.negSucc 868, Int.ofNat 769, Int.negSucc 552, Int.ofNat 335, Int.negSucc 182, Int.ofNat 85, Int.negSucc 39, Int.ofNat 12,
    Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.negSucc 3854, Int.ofNat 7337, Int.negSucc 7541, Int.ofNat 6993, Int.negSucc 6985, Int.ofNat 6205, Int.negSucc 5896, Int.ofNat 4808,
    Int.negSucc 4088, Int.ofNat 2653, Int.negSucc 1452, Int.negSucc 267, Int.ofNat 1881, Int.negSucc 3622, Int.ofNat 5341, Int.negSucc 6601,
    Int.ofNat 7838, Int.negSucc 7973, Int.ofNat 8013, Int.negSucc 6568, Int.ofNat 4987, Int.negSucc 2212, Int.negSucc 578, Int.ofNat 3399,
    Int.negSucc 5909, Int.ofNat 6894, Int.negSucc 7247, Int.ofNat 5357, Int.negSucc 2929, Int.negSucc 525, Int.ofNat 3820, Int.negSucc 5591,
    Int.ofNat 6420, Int.negSucc 4527, Int.ofNat 1758, Int.ofNat 1522, Int.negSucc 4589, Int.ofNat 4915, Int.negSucc 4095, Int.ofNat 1246,
    Int.ofNat 2179, Int.negSucc 3537, Int.ofNat 3929, Int.negSucc 2137, Int.negSucc 962, Int.ofNat 1833, Int.negSucc 2439, Int.ofNat 1464,
    Int.ofNat 633, Int.negSucc 438, Int.ofNat 260, Int.negSucc 141, Int.ofNat 65, Int.negSucc 29, Int.ofNat 9, Int.negSucc 5,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 2243, Int.negSucc 4295, Int.ofNat 4398, Int.negSucc 4111, Int.ofNat 4100, Int.negSucc 3684, Int.ofNat 3506, Int.negSucc 2914,
    Int.ofNat 2509, Int.negSucc 1710, Int.ofNat 1030, Int.negSucc 55, Int.negSucc 865, Int.ofNat 1876, Int.negSucc 2866, Int.ofNat 3629,
    Int.negSucc 4360, Int.ofNat 4501, Int.negSucc 4564, Int.ofNat 3806, Int.negSucc 2945, Int.ofNat 1404, Int.ofNat 157, Int.negSucc 1778,
    Int.ofNat 3208, Int.negSucc 3839, Int.ofNat 4074, Int.negSucc 3084, Int.ofNat 1750, Int.ofNat 171, Int.negSucc 2022, Int.ofNat 3062,
    Int.negSucc 3567, Int.ofNat 2570, Int.negSucc 1069, Int.negSucc 758, Int.ofNat 2459, Int.negSucc 2698, Int.ofNat 2281, Int.negSucc 743,
    Int.negSucc 1127, Int.ofNat 1892, Int.negSucc 2144, Int.ofNat 1188, Int.ofNat 470, Int.negSucc 945, Int.ofNat 1288, Int.negSucc 779,
    Int.negSucc 338, Int.ofNat 197, Int.negSucc 105, Int.ofNat 49, Int.negSucc 22, Int.ofNat 6, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 1040, Int.ofNat 1990, Int.negSucc 2040, Int.ofNat 1910, Int.negSucc 1908, Int.ofNat 1722, Int.negSucc 1647, Int.ofNat 1380,
    Int.negSucc 1200, Int.ofNat 838, Int.negSucc 533, Int.ofNat 84, Int.ofNat 330, Int.negSucc 802, Int.ofNat 1252, Int.negSucc 1619,
    Int.ofNat 1955, Int.negSucc 2045, Int.ofNat 2077, Int.negSucc 1758, Int.ofNat 1372, Int.negSucc 686, Int.negSucc 24, Int.ofNat 761,
    Int.negSucc 1420, Int.ofNat 1722, Int.negSucc 1845, Int.ofNat 1413, Int.negSucc 824, Int.negSucc 43, Int.ofNat 876, Int.negSucc 1364,
    Int.ofNat 1598, Int.negSucc 1172, Int.ofNat 503, Int.ofNat 311, Int.negSucc 1081, Int.ofNat 1198, Int.negSucc 1029, Int.ofNat 345,
    Int.ofNat 479, Int.negSucc 832, Int.ofNat 947, Int.negSucc 535, Int.negSucc 196, Int.ofNat 401, Int.negSucc 563, Int.ofNat 338,
    Int.ofNat 144, Int.negSucc 77, Int.ofNat 34, Int.negSucc 16, Int.ofNat 4, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 406, Int.negSucc 785, Int.ofNat 799, Int.negSucc 754, Int.ofNat 750, Int.negSucc 682, Int.ofNat 651, Int.negSucc 553,
    Int.ofNat 479, Int.negSucc 344, Int.ofNat 222, Int.negSucc 54, Int.negSucc 113, Int.ofNat 292, Int.negSucc 472, Int.ofNat 614,
    Int.negSucc 751, Int.ofNat 787, Int.negSucc 809, Int.ofNat 685, Int.negSucc 543, Int.ofNat 277, Int.negSucc 7, Int.negSucc 283,
    Int.ofNat 536, Int.negSucc 662, Int.ofNat 710, Int.negSucc 552, Int.ofNat 325, Int.ofNat 4, Int.negSucc 328, Int.ofNat 517,
    Int.negSucc 614, Int.ofNat 451, Int.negSucc 202, Int.negSucc 115, Int.ofNat 405, Int.negSucc 459, Int.ofNat 393, Int.negSucc 138,
    Int.negSucc 179, Int.ofNat 311, Int.negSucc 361, Int.ofNat 203, Int.ofNat 69, Int.negSucc 150, Int.ofNat 208, Int.negSucc 129,
    Int.negSucc 55, Int.ofNat 25, Int.negSucc 11, Int.ofNat 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 141, Int.ofNat 267, Int.negSucc 276, Int.ofNat 258, Int.negSucc 260, Int.ofNat 234, Int.negSucc 226, Int.ofNat 191,
    Int.negSucc 169, Int.ofNat 120, Int.negSucc 82, Int.ofNat 21, Int.ofNat 31, Int.negSucc 97, Int.ofNat 155, Int.negSucc 208,
    Int.ofNat 252, Int.negSucc 269, Int.ofNat 273, Int.negSucc 237, Int.ofNat 186, Int.negSucc 100, Int.ofNat 3, Int.ofNat 90,
    Int.negSucc 181, Int.ofNat 221, Int.negSucc 241, Int.ofNat 187, Int.negSucc 114, Int.negSucc 0, Int.ofNat 106, Int.negSucc 175,
    Int.ofNat 205, Int.negSucc 156, Int.ofNat 68, Int.ofNat 34, Int.negSucc 135, Int.ofNat 151, Int.negSucc 134, Int.ofNat 45,
    Int.ofNat 57, Int.negSucc 105, Int.ofNat 119, Int.negSucc 70, Int.negSucc 23, Int.ofNat 47, Int.negSucc 71, Int.ofNat 40,
    Int.ofNat 16, Int.negSucc 8, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

def st_LHB_bx0_M : List (List Int) := st_LHB_bx0_p0 ++ st_LHB_bx0_p1 ++ st_LHB_bx0_p2 ++ st_LHB_bx0_p3 ++ st_LHB_bx0_p4 ++ st_LHB_bx0_p5 ++ st_LHB_bx0_p6 ++ st_LHB_bx0_p7 ++ st_LHB_bx0_p8 ++ st_LHB_bx0_p9
def st_LHB_bx0 : List (List Int) × Nat := (st_LHB_bx0_M, 19952557928616829188)
private theorem cert_LHB_bx0_join :
    bTube2DEq (bsSum4IntTube2D st_LHB_bxc0 st_LHB_bxc1 st_LHB_bxc2 st_LHB_bxc3) st_LHB_bx0 = true := by decide +kernel

theorem cert_LHB_bx0 :
    bTube2DEq (fStageBCxHalf false 0 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs) st_LHB_bx0 = true := by
  unfold fStageBCxHalf
  simp only [Nat.add_eq, Nat.reduceAdd]
  with_reducible rw [eq_of_bTube2DEq cert_LHB_bxc0, eq_of_bTube2DEq cert_LHB_bxc1, eq_of_bTube2DEq cert_LHB_bxc2, eq_of_bTube2DEq cert_LHB_bxc3]
  exact cert_LHB_bx0_join

end TruthMines.UnconditionalPrimeGaps

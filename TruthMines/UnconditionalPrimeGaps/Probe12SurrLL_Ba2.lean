import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Ba1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_bxc2_p0 : List (List Int) := [
  [
    Int.ofNat 2408939999846158, Int.negSucc 5733633548873815, Int.ofNat 7295556215715828, Int.negSucc 7272322982312463, Int.ofNat 4814980347490880, Int.negSucc 1273203260881621, Int.negSucc 1262137968837879, Int.ofNat 1839917484739835,
    Int.negSucc 1064336095814692, Int.ofNat 97390337431193, Int.ofNat 385208685830470, Int.negSucc 395173737355070, Int.ofNat 227654320671255, Int.negSucc 89451412854747, Int.ofNat 24809315047544, Int.negSucc 4647100077171,
    Int.ofNat 461748140502, Int.negSucc 120114368413, Int.ofNat 183030413976, Int.negSucc 40527643524, Int.negSucc 82562074587, Int.ofNat 42390051052, Int.ofNat 25931790377, Int.negSucc 19852270845,
    Int.negSucc 8207476892, Int.ofNat 6758957528, Int.ofNat 3576465699, Int.negSucc 1862962596, Int.negSucc 1831803193, Int.ofNat 309097133, Int.ofNat 855019182, Int.ofNat 121686294,
    Int.negSucc 313203574, Int.negSucc 173959309, Int.ofNat 63917057, Int.ofNat 113371309, Int.ofNat 19029422, Int.negSucc 47082714, Int.negSucc 28695077, Int.ofNat 7902521,
    Int.ofNat 17629354, Int.ofNat 6589197, Int.negSucc 6794870, Int.negSucc 8535641, Int.ofNat 953658, Int.ofNat 6664330, Int.ofNat 1012415, Int.negSucc 4580758,
    Int.negSucc 1209692, Int.ofNat 3342118, Int.ofNat 630367, Int.negSucc 2633646, Int.ofNat 262242, Int.ofNat 1754040, Int.negSucc 835138, Int.negSucc 622658,
    Int.ofNat 731114, Int.negSucc 212052, Int.negSucc 215628, Int.ofNat 302721, Int.negSucc 100180, Int.negSucc 30904, Int.ofNat 55611, Int.negSucc 44998,
    Int.ofNat 13700, Int.negSucc 542, Int.negSucc 3206, Int.ofNat 3295, Int.negSucc 1547, Int.ofNat 813, Int.negSucc 256, Int.ofNat 99,
    Int.negSucc 24, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2696497530966784, Int.ofNat 4471540837809529, Int.negSucc 2273395777638275, Int.ofNat 53811011148726, Int.ofNat 1167370578053974, Int.negSucc 1210144670994536, Int.ofNat 604397420011600, Int.negSucc 7777591957981,
    Int.negSucc 252925678598544, Int.ofNat 224806551841296, Int.negSucc 100521918153841, Int.ofNat 12092071907844, Int.ofNat 16384430728144, Int.negSucc 13525591384837, Int.ofNat 5610813079845, Int.negSucc 1419579549790,
    Int.ofNat 216625702895, Int.negSucc 39954599035, Int.ofNat 35237947812, Int.negSucc 24437020961, Int.ofNat 4468570368, Int.ofNat 8169695021, Int.negSucc 8069748878, Int.ofNat 1538230767,
    Int.ofNat 2877009289, Int.negSucc 2297087367, Int.negSucc 135704399, Int.ofNat 953934276, Int.negSucc 266712957, Int.negSucc 208723742, Int.ofNat 112494568, Int.ofNat 16191917,
    Int.negSucc 18979787, Int.negSucc 8040162, Int.ofNat 4719501, Int.ofNat 20290315, Int.negSucc 8504727, Int.negSucc 19389046, Int.ofNat 8334498, Int.ofNat 11986542,
    Int.negSucc 5178517, Int.negSucc 5818083, Int.ofNat 2330278, Int.ofNat 2586566, Int.negSucc 670875, Int.negSucc 1218662, Int.negSucc 88281, Int.ofNat 599606,
    Int.ofNat 359241, Int.negSucc 231859, Int.negSucc 365406, Int.negSucc 21584, Int.ofNat 197728, Int.ofNat 162925, Int.ofNat 30904, Int.negSucc 136191,
    Int.negSucc 142189, Int.ofNat 12171, Int.ofNat 70081, Int.ofNat 35518, Int.ofNat 18298, Int.negSucc 6417, Int.negSucc 14871, Int.negSucc 5216,
    Int.negSucc 3243, Int.negSucc 10, Int.ofNat 820, Int.ofNat 370, Int.ofNat 377, Int.ofNat 90, Int.ofNat 61, Int.ofNat 11,
    Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 8717893229650208, Int.ofNat 18192863266830902, Int.negSucc 18769611837157921, Int.ofNat 16166457140014171, Int.negSucc 9795660430210925, Int.ofNat 2455672383673756, Int.ofNat 2308396216960825, Int.negSucc 3238579588562327,
    Int.ofNat 1752510955776858, Int.negSucc 30170388831144, Int.negSucc 768602191082013, Int.ofNat 730808626159853, Int.negSucc 406659355201472, Int.ofNat 155685518440594, Int.negSucc 42309788200201, Int.ofNat 7836183621548,
    Int.negSucc 709444392331, Int.ofNat 127873265299, Int.negSucc 305666453627, Int.ofNat 86104125251, Int.ofNat 153832361287, Int.negSucc 88390238961, Int.negSucc 53447143471, Int.ofNat 47635009394,
    Int.ofNat 16013220815, Int.negSucc 18993217016, Int.negSucc 5485452939, Int.ofNat 5846770758, Int.ofNat 2662693622, Int.negSucc 1157532109, Int.negSucc 1416997767, Int.negSucc 140987548,
    Int.ofNat 600323939, Int.ofNat 305064974, Int.negSucc 133533639, Int.negSucc 182286209, Int.negSucc 48367557, Int.ofNat 58530168, Int.ofNat 73214743, Int.ofNat 4980429,
    Int.negSucc 46906617, Int.negSucc 23205050, Int.ofNat 19771982, Int.ofNat 21777346, Int.negSucc 4396271, Int.negSucc 15785318, Int.negSucc 1497138, Int.ofNat 10566631,
    Int.ofNat 2664214, Int.negSucc 7333533, Int.negSucc 1626559, Int.ofNat 5279153, Int.negSucc 372814, Int.negSucc 3144518, Int.ofNat 1875856, Int.ofNat 874200,
    Int.negSucc 1781960, Int.ofNat 536890, Int.ofNat 523640, Int.negSucc 539134, Int.ofNat 262748, Int.ofNat 27340, Int.negSucc 131893, Int.ofNat 79025,
    Int.negSucc 36209, Int.ofNat 3418, Int.ofNat 6608, Int.negSucc 5141, Int.ofNat 3550, Int.negSucc 1341, Int.ofNat 599, Int.negSucc 166,
    Int.ofNat 56, Int.negSucc 12, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 503868897411884, Int.ofNat 2597825942870587, Int.negSucc 5966420372949853, Int.ofNat 8210393348269360, Int.negSucc 7499344994878848, Int.ofNat 4413740412521703, Int.negSucc 1032989276501421, Int.negSucc 961641156830970,
    Int.ofNat 1311894857891028, Int.negSucc 784845924880911, Int.ofNat 208953202073672, Int.ofNat 68719807431882, Int.negSucc 105087695302425, Int.ofNat 59633690174440, Int.negSucc 21557741305320, Int.ofNat 5587066667114,
    Int.negSucc 1199975106522, Int.ofNat 191559573218, Int.ofNat 86409297397, Int.negSucc 90958380914, Int.negSucc 4289798379, Int.ofNat 39737350244, Int.negSucc 7254445601, Int.negSucc 12894469260,
    Int.ofNat 2410385846, Int.ofNat 4155529709, Int.ofNat 516809786, Int.negSucc 1707943696, Int.negSucc 856411732, Int.ofNat 709508031, Int.ofNat 513672058, Int.negSucc 191062947,
    Int.negSucc 227291456, Int.negSucc 26026435, Int.ofNat 78919528, Int.ofNat 70266032, Int.negSucc 16404741, Int.negSucc 48531635, Int.negSucc 4012049, Int.ofNat 20320913,
    Int.ofNat 6763042, Int.negSucc 3974430, Int.negSucc 4426465, Int.negSucc 1907595, Int.ofNat 2050742, Int.ofNat 2871127, Int.negSucc 805345, Int.negSucc 2497456,
    Int.ofNat 516299, Int.ofNat 1973844, Int.negSucc 619901, Int.negSucc 1517565, Int.ofNat 745859, Int.ofNat 999911, Int.negSucc 705114, Int.negSucc 279824,
    Int.ofNat 367733, Int.negSucc 243985, Int.ofNat 9439, Int.ofNat 199510, Int.negSucc 86046, Int.ofNat 11098, Int.ofNat 5901, Int.negSucc 27445,
    Int.ofNat 9306, Int.negSucc 4081, Int.ofNat 1358, Int.ofNat 758, Int.ofNat 0, Int.ofNat 269, Int.negSucc 14, Int.ofNat 33,
    Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10662412269220277, Int.negSucc 20460943701431713, Int.ofNat 17339607208254978, Int.negSucc 11468168742183009, Int.ofNat 4105045571244206, Int.ofNat 1945438490822940, Int.negSucc 4497994107008281, Int.ofNat 3682186277596324,
    Int.negSucc 1441013143966690, Int.negSucc 312698878301430, Int.ofNat 908022396914785, Int.negSucc 724715423495109, Int.ofNat 361635625279515, Int.negSucc 123506610414899, Int.ofNat 28282746356658, Int.negSucc 3485493780404,
    Int.negSucc 292551262184, Int.ofNat 58962702039, Int.ofNat 272071183005, Int.negSucc 109409379825, Int.negSucc 113595107316, Int.ofNat 80381792486, Int.ofNat 32994535943, Int.negSucc 35284286687,
    Int.negSucc 10880982477, Int.ofNat 12502299488, Int.ofNat 5440345580, Int.negSucc 3984377823, Int.negSucc 3016211580, Int.ofNat 977023065, Int.ofNat 1474800540, Int.ofNat 29797658,
    Int.negSucc 577393600, Int.negSucc 252341733, Int.ofNat 144768279, Int.ofNat 194852793, Int.ofNat 13124072, Int.negSucc 89638509, Int.negSucc 42282430, Int.ofNat 19672262,
    Int.ofNat 29545304, Int.ofNat 8794805, Int.negSucc 12846496, Int.negSucc 14141350, Int.ofNat 2869649, Int.ofNat 11664145, Int.ofNat 858173, Int.negSucc 8234066,
    Int.negSucc 1438604, Int.ofNat 6023637, Int.ofNat 575996, Int.negSucc 4669277, Int.ofNat 841994, Int.ofNat 3038608, Int.negSucc 1679682, Int.negSucc 1001701,
    Int.ofNat 1323207, Int.negSucc 449321, Int.negSucc 328270, Int.ofNat 545656, Int.negSucc 203790, Int.negSucc 40894, Int.ofNat 92705, Int.negSucc 81508,
    Int.ofNat 27049, Int.negSucc 2539, Int.negSucc 4758, Int.ofNat 5581, Int.negSucc 2646, Int.ofNat 1424, Int.negSucc 452, Int.ofNat 175,
    Int.negSucc 43, Int.ofNat 13, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8505994773126275, Int.negSucc 17757053383982215, Int.ofNat 18559251837371776, Int.negSucc 16737576112389441, Int.ofNat 11384132920742477, Int.negSucc 4481038453465068, Int.negSucc 873797432018577, Int.ofNat 3011624657517935,
    Int.negSucc 2524499136495884, Int.ofNat 1117241487092169, Int.negSucc 78063526424551, Int.negSucc 280849261978622, Int.ofNat 238240361773316, Int.negSucc 111839896339507, Int.ofNat 34225216365346, Int.negSucc 6677208711370,
    Int.ofNat 720056769267, Int.negSucc 61007602062, Int.ofNat 18289556144, Int.ofNat 24964716117, Int.negSucc 17824326015, Int.negSucc 9974127915, Int.ofNat 5486876551, Int.ofNat 8435531873,
    Int.negSucc 3188108184, Int.negSucc 4968626869, Int.ofNat 1985145897, Int.ofNat 2066226059, Int.negSucc 788698643, Int.negSucc 703753885, Int.ofNat 149760845, Int.ofNat 215806511,
    Int.ofNat 30706823, Int.negSucc 62917482, Int.negSucc 29046664, Int.ofNat 18504344, Int.ofNat 1488137, Int.negSucc 5719663, Int.ofNat 10185693, Int.ofNat 1995253,
    Int.negSucc 9720476, Int.negSucc 1319134, Int.ofNat 6119252, Int.ofNat 1370977, Int.negSucc 3127289, Int.negSucc 1343252, Int.ofNat 1342444, Int.ofNat 1140195,
    Int.negSucc 563650, Int.negSucc 686916, Int.ofNat 269968, Int.ofNat 171706, Int.negSucc 182422, Int.ofNat 172077, Int.ofNat 236190, Int.negSucc 285361,
    Int.negSucc 192336, Int.ofNat 157843, Int.ofNat 12685, Int.ofNat 17078, Int.ofNat 51105, Int.negSucc 36291, Int.negSucc 4583, Int.negSucc 3833,
    Int.negSucc 6242, Int.ofNat 3466, Int.negSucc 1101, Int.ofNat 1317, Int.negSucc 86, Int.ofNat 239, Int.negSucc 8, Int.ofNat 27,
    Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5537386164728078, Int.ofNat 9682450981931533, Int.negSucc 5764143474903258, Int.ofNat 393350234254270, Int.ofNat 4393321618133789, Int.negSucc 6561670619453020, Int.ofNat 5561841216440601, Int.negSucc 2721686704343845,
    Int.ofNat 60204752522109, Int.ofNat 1231788670135203, Int.negSucc 1252161530487629, Int.ofNat 743242236594155, Int.negSucc 294463939538361, Int.ofNat 75148293768587, Int.negSucc 9651729137078, Int.negSucc 708676171338,
    Int.ofNat 659471201090, Int.ofNat 41678101026, Int.negSucc 340855686543, Int.ofNat 115631118755, Int.ofNat 154160251363, Int.negSucc 105110877158, Int.negSucc 49613701059, Int.ofNat 55943720827,
    Int.ofNat 12846788748, Int.negSucc 22133662576, Int.negSucc 4217015021, Int.ofNat 6927325885, Int.ofNat 2450687684, Int.negSucc 1550961679, Int.negSucc 1499580039, Int.negSucc 11491007,
    Int.ofNat 684795436, Int.ofNat 288200255, Int.negSucc 167660970, Int.negSucc 201228130, Int.negSucc 46461617, Int.ofNat 77608211, Int.ofNat 81514609, Int.negSucc 5068041,
    Int.negSucc 54610449, Int.negSucc 20173744, Int.ofNat 24481063, Int.ofNat 21992229, Int.negSucc 6776436, Int.negSucc 16949248, Int.negSucc 396987, Int.ofNat 11789466,
    Int.ofNat 2084702, Int.negSucc 8301122, Int.negSucc 1226619, Int.ofNat 5908569, Int.negSucc 706335, Int.negSucc 3431652, Int.ofNat 2171510, Int.ofNat 839498,
    Int.negSucc 1948631, Int.ofNat 702814, Int.ofNat 520607, Int.negSucc 607322, Int.ofNat 306424, Int.ofNat 7144, Int.negSucc 135025, Int.ofNat 88633,
    Int.negSucc 41243, Int.ofNat 6417, Int.ofNat 5815, Int.negSucc 5047, Int.ofNat 3527, Int.negSucc 1397, Int.ofNat 602, Int.negSucc 175,
    Int.ofNat 57, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 10717894352363099, Int.ofNat 21161118923745847, Int.negSucc 19370749991613922, Int.ofNat 14562237216588342, Int.negSucc 7129864840273695, Int.negSucc 201061991906516, Int.ofNat 4502228945117085, Int.negSucc 4951899177409940,
    Int.ofNat 3037744273193161, Int.negSucc 894694821304402, Int.negSucc 283729508998908, Int.ofNat 511850773428133, Int.negSucc 324466911956643, Int.ofNat 126047976156406, Int.negSucc 30910245336933, Int.ofNat 4374327270476,
    Int.negSucc 444419168233, Int.ofNat 118640601395, Int.ofNat 50430790716, Int.negSucc 75088695275, Int.ofNat 1904450400, Int.ofNat 27356928808, Int.negSucc 2242309928, Int.negSucc 9390041700,
    Int.negSucc 2238247899, Int.ofNat 4686117781, Int.ofNat 2395903347, Int.negSucc 2505057313, Int.negSucc 1314204028, Int.ofNat 1029272038, Int.ofNat 574428188, Int.negSucc 256036279,
    Int.negSucc 226775387, Int.negSucc 21333510, Int.ofNat 80390494, Int.ofNat 65838001, Int.negSucc 21361722, Int.negSucc 40843994, Int.ofNat 399803, Int.ofNat 14133478,
    Int.ofNat 3953664, Int.negSucc 529866, Int.negSucc 2848280, Int.negSucc 3364517, Int.ofNat 1127019, Int.ofNat 3300228, Int.negSucc 195005, Int.negSucc 2556526,
    Int.ofNat 173359, Int.ofNat 1894268, Int.negSucc 469702, Int.negSucc 1415365, Int.ofNat 694504, Int.ofNat 992153, Int.negSucc 738034, Int.negSucc 330006,
    Int.ofNat 414025, Int.negSucc 214158, Int.ofNat 12425, Int.ofNat 187616, Int.negSucc 95566, Int.ofNat 12816, Int.ofNat 1237, Int.negSucc 22858,
    Int.ofNat 9767, Int.negSucc 4469, Int.ofNat 2396, Int.negSucc 45, Int.ofNat 361, Int.ofNat 44, Int.ofNat 49, Int.ofNat 1,
    Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p1 : List (List Int) := [
  [
    Int.negSucc 1258232831092098, Int.ofNat 3489468135797839, Int.negSucc 5838163839360748, Int.ofNat 8089624586073744, Int.negSucc 8636301283811603, Int.ofNat 6803705805305114, Int.negSucc 3403440731623826, Int.ofNat 137837019558034,
    Int.ofNat 1676809931695425, Int.negSucc 1893479974989142, Int.ofNat 1249804277610180, Int.negSucc 549258236668739, Int.ofNat 150421415029519, Int.negSucc 16340242712652, Int.negSucc 3643589178294, Int.ofNat 1440296790642,
    Int.negSucc 498286531522, Int.ofNat 201812431198, Int.ofNat 234565110342, Int.negSucc 209297652281, Int.negSucc 70240607700, Int.ofNat 113407813581, Int.ofNat 15288804126, Int.negSucc 48540876368,
    Int.negSucc 5865645035, Int.ofNat 19764430752, Int.ofNat 3984026060, Int.negSucc 7645192708, Int.negSucc 2644535445, Int.ofNat 2474291788, Int.ofNat 1518824968, Int.negSucc 449976229,
    Int.negSucc 716996332, Int.negSucc 151731136, Int.ofNat 245703847, Int.ofNat 199145493, Int.negSucc 30378474, Int.negSucc 106510824, Int.negSucc 33847365, Int.ofNat 28597972,
    Int.ofNat 33854900, Int.ofNat 7119144, Int.negSucc 18594957, Int.negSucc 15713970, Int.ofNat 6764686, Int.ofNat 13909974, Int.negSucc 1299610, Int.negSucc 10157820,
    Int.negSucc 114776, Int.ofNat 7319373, Int.negSucc 480456, Int.negSucc 5343968, Int.ofNat 1792654, Int.ofNat 3218245, Int.negSucc 2433525, Int.negSucc 826105,
    Int.ofNat 1654395, Int.negSucc 700532, Int.negSucc 275021, Int.ofNat 624930, Int.negSucc 304758, Int.negSucc 7982, Int.ofNat 96686, Int.negSucc 93482,
    Int.ofNat 38519, Int.negSucc 6853, Int.negSucc 3346, Int.ofNat 5353, Int.negSucc 2827, Int.ofNat 1482, Int.negSucc 511, Int.ofNat 185,
    Int.negSucc 49, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7796992406278957, Int.negSucc 14843192485626842, Int.ofNat 12101942401656701, Int.negSucc 6915635165963753, Int.ofNat 456013863376451, Int.ofNat 4656701997901702, Int.negSucc 6382442533107882, Int.ofNat 4894113736484365,
    Int.negSucc 2132098466884657, Int.ofNat 16746016476363, Int.ofNat 780389235784073, Int.negSucc 677824548772957, Int.ofNat 336852013016944, Int.negSucc 107491281080544, Int.ofNat 21191078538003, Int.negSucc 2729123725904,
    Int.ofNat 673669435855, Int.negSucc 168815051011, Int.negSucc 106142412141, Int.ofNat 85705655403, Int.ofNat 13690279372, Int.negSucc 42672895670, Int.ofNat 5998135713, Int.ofNat 18278161734,
    Int.negSucc 6169545624, Int.negSucc 6117463303, Int.ofNat 2577879821, Int.ofNat 1824756710, Int.negSucc 534225697, Int.negSucc 588063120, Int.negSucc 65332389, Int.ofNat 200892980,
    Int.ofNat 107202244, Int.negSucc 53357698, Int.negSucc 39325125, Int.ofNat 275012, Int.negSucc 5017747, Int.ofNat 11205150, Int.ofNat 16337118, Int.negSucc 8550043,
    Int.negSucc 12907704, Int.ofNat 3770389, Int.ofNat 7575781, Int.negSucc 735152, Int.negSucc 3915410, Int.negSucc 547678, Int.ofNat 1853362, Int.ofNat 914450,
    Int.negSucc 936259, Int.negSucc 641380, Int.ofNat 467437, Int.ofNat 128184, Int.negSucc 150274, Int.ofNat 224792, Int.ofNat 78504, Int.negSucc 333329,
    Int.negSucc 62906, Int.ofNat 170547, Int.negSucc 19569, Int.ofNat 38636, Int.ofNat 26450, Int.negSucc 45059, Int.ofNat 7845, Int.negSucc 9151,
    Int.negSucc 2291, Int.ofNat 3999, Int.negSucc 2059, Int.ofNat 2042, Int.negSucc 639, Int.ofNat 423, Int.negSucc 112, Int.ofNat 52,
    Int.negSucc 12, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4591686485244438, Int.negSucc 9576572412231639, Int.ofNat 10173059842505401, Int.negSucc 9717398540154580, Int.ofNat 7387539131316588, Int.negSucc 3614052598820993, Int.negSucc 127295816850385, Int.ofNat 2402174898462667,
    Int.negSucc 2801557521646286, Int.ofNat 1988279199808214, Int.negSucc 949094321752062, Int.ofNat 274953043117355, Int.negSucc 18123609805846, Int.negSucc 20598814062390, Int.ofNat 7837733593481, Int.negSucc 1168776476957,
    Int.ofNat 745078853864, Int.negSucc 343038370195, Int.negSucc 305258431439, Int.ofNat 241986765648, Int.ofNat 112537455396, Int.negSucc 145144780471, Int.negSucc 23700188200, Int.ofNat 65308502062,
    Int.ofNat 2942364571, Int.negSucc 23806751356, Int.negSucc 2093225822, Int.ofNat 7619693364, Int.ofNat 2453310728, Int.negSucc 2031073326, Int.negSucc 1742694608, Int.ofNat 207227038,
    Int.ofNat 827110074, Int.ofNat 251694527, Int.negSucc 218982524, Int.negSucc 233072202, Int.negSucc 39705809, Int.ofNat 112260183, Int.ofNat 88740127, Int.negSucc 24214782,
    Int.negSucc 62364058, Int.negSucc 13522786, Int.ofNat 29489440, Int.ofNat 21255636, Int.negSucc 9432728, Int.negSucc 18101918, Int.ofNat 905230, Int.ofNat 13280493,
    Int.ofNat 1335808, Int.negSucc 9583192, Int.negSucc 695208, Int.ofNat 6817906, Int.negSucc 1120476, Int.negSucc 3917171, Int.ofNat 2529877, Int.ofNat 859217,
    Int.negSucc 2158398, Int.ofNat 918182, Int.ofNat 519095, Int.negSucc 710149, Int.ofNat 361426, Int.negSucc 17194, Int.negSucc 138222, Int.ofNat 102128,
    Int.negSucc 47572, Int.ofNat 10341, Int.ofNat 4579, Int.negSucc 4866, Int.ofNat 3403, Int.negSucc 1439, Int.ofNat 589, Int.negSucc 181,
    Int.ofNat 55, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3882116957723064, Int.ofNat 6998427261077048, Int.negSucc 4510034709936469, Int.ofNat 409766442719692, Int.ofNat 3952724785461366, Int.negSucc 6490715806055450, Int.ofNat 6079860234486335, Int.negSucc 3530281567989888,
    Int.ofNat 757879577582989, Int.ofNat 830319391843382, Int.negSucc 1098990582576901, Int.ofNat 711783257813031, Int.negSucc 297736021863554, Int.ofNat 82145925094938, Int.negSucc 15201648775030, Int.ofNat 2844130766226,
    Int.negSucc 677809458761, Int.negSucc 115750395543, Int.ofNat 119255284643, Int.ofNat 29427187283, Int.negSucc 23376462588, Int.negSucc 21409109200, Int.ofNat 18281936549, Int.ofNat 4557380065,
    Int.negSucc 10169941729, Int.ofNat 1472756230, Int.ofNat 3338262551, Int.negSucc 1196314898, Int.negSucc 646427331, Int.ofNat 308593229, Int.negSucc 2115509, Int.ofNat 12420958,
    Int.ofNat 67539645, Int.negSucc 32442394, Int.negSucc 29011023, Int.negSucc 1923898, Int.negSucc 656645, Int.ofNat 16841432, Int.ofNat 9943074, Int.negSucc 14260379,
    Int.negSucc 9263202, Int.ofNat 7628321, Int.ofNat 6196510, Int.negSucc 2711030, Int.negSucc 3722212, Int.ofNat 242546, Int.ofNat 2230162, Int.ofNat 470707,
    Int.negSucc 1170717, Int.negSucc 526941, Int.ofNat 529788, Int.ofNat 285558, Int.negSucc 257272, Int.ofNat 168581, Int.ofNat 66578, Int.negSucc 333739,
    Int.negSucc 544, Int.ofNat 135692, Int.ofNat 29355, Int.ofNat 3245, Int.ofNat 3829, Int.negSucc 9690, Int.negSucc 20728, Int.ofNat 6438,
    Int.negSucc 2772, Int.negSucc 437, Int.ofNat 2925, Int.negSucc 1517, Int.ofNat 1202, Int.negSucc 451, Int.ofNat 215, Int.negSucc 65,
    Int.ofNat 22, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4645622072206045, Int.ofNat 9324976091865088, Int.negSucc 8948207336427767, Int.ofNat 7261302516543016, Int.negSucc 4017808123033692, Int.ofNat 157072875582593, Int.ofNat 2778490300365247, Int.negSucc 3803126195372120,
    Int.ofNat 3125584756940213, Int.negSucc 1759210122534268, Int.ofNat 636825063141904, Int.negSucc 87745855298590, Int.negSucc 46703479817625, Int.ofNat 30757637514749, Int.negSucc 7419863621247, Int.ofNat 1804671021728,
    Int.negSucc 1650712028530, Int.ofNat 525555840672, Int.ofNat 504570361785, Int.negSucc 368226690356, Int.negSucc 139522042678, Int.ofNat 190523584303, Int.ofNat 36398680991, Int.negSucc 89962958417,
    Int.negSucc 8757827807, Int.ofNat 37935620487, Int.ofNat 3280069545, Int.negSucc 13916656681, Int.negSucc 2542751308, Int.ofNat 4211414787, Int.ofNat 1874577326, Int.negSucc 777773159,
    Int.negSucc 1023862443, Int.negSucc 171930927, Int.ofNat 378174286, Int.ofNat 255146129, Int.negSucc 49443728, Int.negSucc 134042988, Int.negSucc 54023627, Int.ofNat 32599922,
    Int.ofNat 55259466, Int.ofNat 13061180, Int.negSucc 31405901, Int.negSucc 23344213, Int.ofNat 12431604, Int.ofNat 20183391, Int.negSucc 3222018, Int.negSucc 14646368,
    Int.ofNat 570771, Int.ofNat 10264222, Int.negSucc 1130349, Int.negSucc 7075667, Int.ofNat 2764319, Int.ofNat 3983557, Int.negSucc 3539527, Int.negSucc 808036,
    Int.ofNat 2328289, Int.negSucc 1046527, Int.negSucc 318705, Int.ofNat 791406, Int.negSucc 447303, Int.ofNat 22324, Int.ofNat 119666, Int.negSucc 115917,
    Int.ofNat 54447, Int.negSucc 11881, Int.negSucc 2535, Int.ofNat 5498, Int.negSucc 3251, Int.ofNat 1619, Int.negSucc 594, Int.ofNat 202,
    Int.negSucc 56, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 752940890732084, Int.negSucc 957061140367157, Int.negSucc 707736860137535, Int.ofNat 3161800792440499, Int.negSucc 5308982535215085, Int.ofNat 5830734578847333, Int.negSucc 4345828852058271, Int.ofNat 1822589299139449,
    Int.ofNat 277644959407290, Int.negSucc 1164958354968750, Int.ofNat 1047194659376865, Int.negSucc 576993733348928, Int.ofNat 214217321758505, Int.negSucc 54461736765966, Int.ofNat 11337759824099, Int.negSucc 3098189472864,
    Int.ofNat 345723277844, Int.ofNat 657648579322, Int.negSucc 381922281400, Int.negSucc 52901434417, Int.ofNat 137162214560, Int.negSucc 24917660374, Int.negSucc 37703723651, Int.ofNat 10860860094,
    Int.ofNat 14303707964, Int.negSucc 3147477474, Int.negSucc 6974878380, Int.ofNat 1028986066, Int.ofNat 3110918860, Int.negSucc 251435198, Int.negSucc 1159153545, Int.negSucc 59894701,
    Int.ofNat 330200827, Int.ofNat 125220561, Int.negSucc 37638506, Int.negSucc 93033997, Int.negSucc 33886642, Int.ofNat 46424451, Int.ofNat 31929095, Int.negSucc 15555720,
    Int.negSucc 16749116, Int.ofNat 1655604, Int.ofNat 6402715, Int.ofNat 2317461, Int.negSucc 1709282, Int.negSucc 2584989, Int.ofNat 42370, Int.ofNat 2191352,
    Int.ofNat 236405, Int.negSucc 1642214, Int.negSucc 203672, Int.ofNat 1051813, Int.ofNat 178076, Int.negSucc 528436, Int.ofNat 8039, Int.ofNat 50921,
    Int.negSucc 144576, Int.ofNat 134008, Int.ofNat 65495, Int.negSucc 27826, Int.ofNat 4975, Int.negSucc 23433, Int.ofNat 686, Int.negSucc 4821,
    Int.ofNat 822, Int.ofNat 2547, Int.negSucc 1558, Int.ofNat 1800, Int.negSucc 804, Int.ofNat 459, Int.negSucc 165, Int.ofNat 64,
    Int.negSucc 18, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3942355029471338, Int.negSucc 7622611475205617, Int.ofNat 6482007628275105, Int.negSucc 3972729261338596, Int.ofNat 458017413042500, Int.ofNat 2717475341595951, Int.negSucc 4215874118332302, Int.ofNat 3767281625763431,
    Int.negSucc 2236682254614311, Int.ofNat 772202197051738, Int.ofNat 20256844878811, Int.negSucc 207600573535734, Int.ofNat 134052370917374, Int.negSucc 46464036608354, Int.ofNat 10106272261509, Int.negSucc 3161273616641,
    Int.ofNat 1969267723744, Int.negSucc 371685227928, Int.negSucc 597521307120, Int.ofNat 432251993476, Int.ofNat 61752777549, Int.negSucc 181547421825, Int.ofNat 17098987123, Int.ofNat 60656357523,
    Int.negSucc 6660567163, Int.negSucc 22174636206, Int.negSucc 462010113, Int.ofNat 8940160227, Int.ofNat 1644178190, Int.negSucc 3312033527, Int.negSucc 1215213056, Int.ofNat 904562061,
    Int.ofNat 633658837, Int.negSucc 47485827, Int.negSucc 228329182, Int.negSucc 138500891, Int.ofNat 29241418, Int.ofNat 103885824, Int.ofNat 32085189, Int.negSucc 41326528,
    Int.negSucc 32662308, Int.ofNat 4591065, Int.ofNat 18896925, Int.ofNat 8299778, Int.negSucc 8017342, Int.negSucc 9887601, Int.ofNat 2556927, Int.ofNat 8177442,
    Int.negSucc 680722, Int.negSucc 6201294, Int.ofNat 557512, Int.ofNat 4443967, Int.negSucc 1178238, Int.negSucc 2485368, Int.ofNat 1704560, Int.ofNat 413771,
    Int.negSucc 1323029, Int.ofNat 714974, Int.ofNat 275252, Int.negSucc 474926, Int.ofNat 244353, Int.negSucc 31830, Int.negSucc 81625, Int.ofNat 67699,
    Int.negSucc 31727, Int.ofNat 8674, Int.ofNat 2012, Int.negSucc 2683, Int.ofNat 1947, Int.negSucc 850, Int.ofNat 338, Int.negSucc 105,
    Int.ofNat 30, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 736868180025759, Int.negSucc 1989311309073618, Int.ofNat 3343689404884579, Int.negSucc 4827174955712072, Int.ofNat 5297873832754309, Int.negSucc 3981294993573974, Int.ofNat 1312366332132433, Int.ofNat 1280497563588446,
    Int.negSucc 2561031845791443, Int.ofNat 2383670259655518, Int.negSucc 1485848015632789, Int.ofNat 654290918555526, Int.negSucc 201689037129880, Int.ofNat 44250903131573, Int.negSucc 8950354529126, Int.ofNat 1167781156475,
    Int.ofNat 1713864273322, Int.negSucc 1255597639803, Int.negSucc 225745034594, Int.ofNat 573936260559, Int.negSucc 78761459282, Int.negSucc 178140513008, Int.ofNat 43107999058, Int.ofNat 56924897583,
    Int.negSucc 8371996676, Int.negSucc 22727587724, Int.negSucc 1458490778, Int.ofNat 9348764194, Int.ofNat 2683855914, Int.negSucc 3150469445, Int.negSucc 1936153883, Int.ofNat 554491995,
    Int.ofNat 977554375, Int.ofNat 255445748, Int.negSucc 311883719, Int.negSucc 318039410, Int.negSucc 678111, Int.ofNat 175788393, Int.ofNat 82179667, Int.negSucc 51864409,
    Int.negSucc 67820246, Int.negSucc 7825173, Int.ofNat 35861429, Int.ofNat 24003351, Int.negSucc 13622186, Int.negSucc 22521890, Int.ofNat 3357744, Int.ofNat 17152728,
    Int.negSucc 315962, Int.negSucc 12627360, Int.ofNat 790915, Int.ofNat 9027115, Int.negSucc 2614689, Int.negSucc 5040430, Int.ofNat 3711146, Int.ofNat 898529,
    Int.negSucc 2688349, Int.ofNat 1354373, Int.ofNat 506131, Int.negSucc 951909, Int.ofNat 497353, Int.negSucc 41528, Int.negSucc 164804, Int.ofNat 140763,
    Int.negSucc 64690, Int.ofNat 15076, Int.ofNat 5328, Int.negSucc 7013, Int.ofNat 4633, Int.negSucc 2137, Int.ofNat 838, Int.negSucc 276,
    Int.ofNat 81, Int.negSucc 21, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc2_p2 : List (List Int) := [
  [
    Int.negSucc 3391999191667667, Int.ofNat 6492955004556837, Int.negSucc 5118690429359741, Int.ofNat 1963730560115735, Int.ofNat 2471313694609840, Int.negSucc 6310977392597714, Int.ofNat 7718881322096243, Int.negSucc 6411354398705735,
    Int.ofNat 3721114527610008, Int.negSucc 1326938770402434, Int.ofNat 55368069260831, Int.ofNat 264384986766640, Int.negSucc 180124008439500, Int.ofNat 65456908591596, Int.negSucc 17325952489905, Int.ofNat 6857439833071,
    Int.negSucc 3184425286856, Int.negSucc 534345404614, Int.ofNat 1939285402673, Int.negSucc 735284397103, Int.negSucc 605520667200, Int.ofNat 538687499723, Int.ofNat 109828373176, Int.negSucc 228985321253,
    Int.negSucc 15306695447, Int.ofNat 78361573766, Int.ofNat 9091868142, Int.negSucc 23864311534, Int.negSucc 8418190657, Int.ofNat 5865179891, Int.ofNat 5386242637, Int.negSucc 312344537,
    Int.negSucc 2408836885, Int.negSucc 883809816, Int.ofNat 615643762, Int.ofNat 693334913, Int.ofNat 107246027, Int.negSucc 291638540, Int.negSucc 238034547, Int.ofNat 38086848,
    Int.ofNat 164012971, Int.ofNat 56789698, Int.negSucc 74604725, Int.negSucc 67903129, Int.ofNat 20990087, Int.ofNat 52919406, Int.ofNat 1019323, Int.negSucc 37067549,
    Int.negSucc 5407492, Int.ofNat 25966778, Int.ofNat 2214909, Int.negSucc 18302065, Int.ofNat 3399845, Int.ofNat 10999098, Int.negSucc 7328771, Int.negSucc 2957493,
    Int.ofNat 5935391, Int.negSucc 2232573, Int.negSucc 1228085, Int.ofNat 1940410, Int.negSucc 997590, Int.ofNat 19791, Int.ofNat 315864, Int.negSucc 264532,
    Int.ofNat 122753, Int.negSucc 27969, Int.negSucc 5333, Int.ofNat 10302, Int.negSucc 6436, Int.ofNat 2984, Int.negSucc 1108, Int.ofNat 356,
    Int.negSucc 99, Int.ofNat 24, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 574919809342231, Int.ofNat 1706025315747814, Int.negSucc 3342369489890146, Int.ofNat 5555253118613323, Int.negSucc 7012859568396328, Int.ofNat 6370753594392452, Int.negSucc 3620348917130347, Int.ofNat 282981223446326,
    Int.ofNat 1903513363506779, Int.negSucc 2344398743550852, Int.ofNat 1668918816279458, Int.negSucc 817156574638430, Int.ofNat 284686591216456, Int.negSucc 73585506749675, Int.ofNat 16557445387433, Int.negSucc 2254655876025,
    Int.negSucc 2478201574765, Int.ofNat 2225628894683, Int.negSucc 5859134475, Int.negSucc 1064425955652, Int.ofNat 504439602343, Int.ofNat 259138214262, Int.negSucc 291282888932, Int.negSucc 26303784656,
    Int.ofNat 108578217204, Int.negSucc 1529202768, Int.negSucc 34064621535, Int.negSucc 2153347174, Int.ofNat 9980886354, Int.ofNat 3410611627, Int.negSucc 2447672126, Int.negSucc 2335415646,
    Int.ofNat 137987656, Int.ofNat 1087598057, Int.ofNat 366918204, Int.negSucc 324868918, Int.negSucc 297139698, Int.ofNat 2031739, Int.ofNat 137714439, Int.ofNat 76523836,
    Int.negSucc 33040685, Int.negSucc 64276082, Int.negSucc 10305581, Int.ofNat 36507608, Int.ofNat 20146200, Int.negSucc 17297933, Int.negSucc 17958103, Int.ofNat 8700267,
    Int.ofNat 12807712, Int.negSucc 5947123, Int.negSucc 8046132, Int.ofNat 5459600, Int.ofNat 4043857, Int.negSucc 5010955, Int.negSucc 382066, Int.ofNat 2864913,
    Int.negSucc 1470533, Int.negSucc 269746, Int.ofNat 881228, Int.negSucc 502772, Int.ofNat 28775, Int.ofNat 108710, Int.negSucc 92976, Int.ofNat 36657,
    Int.negSucc 5307, Int.negSucc 111, Int.ofNat 259, Int.ofNat 1074, Int.negSucc 968, Int.ofNat 630, Int.negSucc 293, Int.ofNat 115,
    Int.negSucc 38, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2524913769303217, Int.negSucc 5015580363783800, Int.ofNat 4462312812420211, Int.negSucc 2587620359891417, Int.negSucc 673183265522550, Int.ofNat 4171001051903401, Int.negSucc 6276487865308131, Int.ofNat 6165528126254777,
    Int.negSucc 4392122792620417, Int.ofNat 2262574923656408, Int.negSucc 770097245278960, Int.ofNat 109308394289424, Int.ofNat 41229853848035, Int.negSucc 29071103939352, Int.ofNat 11033851395617, Int.negSucc 6900711188511,
    Int.ofNat 3966097339948, Int.ofNat 576758720386, Int.negSucc 2669288193309, Int.ofNat 1153967186328, Int.ofNat 858443703825, Int.negSucc 894470927904, Int.negSucc 116936459625, Int.ofNat 408265771854,
    Int.negSucc 21917368912, Int.negSucc 150256700048, Int.ofNat 13665108139, Int.ofNat 50859585060, Int.ofNat 245098070, Int.negSucc 16197876525, Int.negSucc 3905430356, Int.ofNat 4205072964,
    Int.ofNat 2985928146, Int.negSucc 331965510, Int.negSucc 1407112109, Int.negSucc 531184632, Int.ofNat 390729121, Int.ofNat 435113999, Int.ofNat 29934893, Int.negSucc 193014797,
    Int.negSucc 119581714, Int.ofNat 38863046, Int.ofNat 92625369, Int.ofNat 22267695, Int.negSucc 51579860, Int.negSucc 34564801, Int.ofNat 25726267, Int.ofNat 29497327,
    Int.negSucc 14209019, Int.negSucc 21165774, Int.ofNat 10644429, Int.ofNat 13260595, Int.negSucc 9964707, Int.negSucc 5509002, Int.ofNat 8160434, Int.negSucc 825169,
    Int.negSucc 3966490, Int.ofNat 2970629, Int.ofNat 21912, Int.negSucc 1353802, Int.ofNat 949110, Int.negSucc 217027, Int.negSucc 177564, Int.ofNat 209112,
    Int.negSucc 110798, Int.ofNat 32478, Int.ofNat 2484, Int.negSucc 8776, Int.ofNat 6277, Int.negSucc 3049, Int.ofNat 1199, Int.negSucc 398,
    Int.ofNat 116, Int.negSucc 29, Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 53335709746986, Int.negSucc 246989923888506, Int.ofNat 1489235983081513, Int.negSucc 3639177564946603, Int.ofNat 5827566630119307, Int.negSucc 6655969324255838, Int.ofNat 5450461649511079, Int.negSucc 2942241888717031,
    Int.ofNat 586064470864667, Int.ofNat 659664784643657, Int.negSucc 833298702118628, Int.ofNat 523908518807178, Int.negSucc 218576673847157, Int.ofNat 66064632522443, Int.negSucc 17011598245929, Int.ofNat 3915640948481,
    Int.ofNat 980282475182, Int.negSucc 2321547303763, Int.ofNat 1000765811864, Int.ofNat 738335680259, Int.negSucc 977056737135, Int.ofNat 50287974899, Int.ofNat 472761677572, Int.negSucc 160491899356,
    Int.negSucc 171357999432, Int.ofNat 90783371709, Int.ofNat 58355862366, Int.negSucc 34395359515, Int.negSucc 22090053981, Int.ofNat 9512695204, Int.ofNat 9202949337, Int.negSucc 1142660299,
    Int.negSucc 3593336408, Int.negSucc 855337892, Int.ofNat 1031577887, Int.ofNat 838139777, Int.negSucc 42096701, Int.negSucc 432767048, Int.negSucc 195770136, Int.ofNat 133554889,
    Int.ofNat 164948660, Int.ofNat 3503750, Int.negSucc 89648291, Int.negSucc 41687049, Int.ofNat 37572977, Int.ofNat 40699623, Int.negSucc 12850226, Int.negSucc 30610247,
    Int.ofNat 4880401, Int.ofNat 20856605, Int.negSucc 4297666, Int.negSucc 12875236, Int.ofNat 5872975, Int.ofNat 5951844, Int.negSucc 6254617, Int.negSucc 330070,
    Int.ofNat 3675075, Int.negSucc 2014117, Int.negSucc 322933, Int.ofNat 1075924, Int.negSucc 691944, Int.ofNat 113154, Int.ofNat 137120, Int.negSucc 139955,
    Int.ofNat 73279, Int.negSucc 21077, Int.ofNat 770, Int.ofNat 3601, Int.negSucc 2556, Int.ofNat 1202, Int.negSucc 439, Int.ofNat 135,
    Int.negSucc 35, Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1418669942349839, Int.ofNat 2911366150060780, Int.negSucc 2966044075249724, Int.ofNat 2610369714850313, Int.negSucc 1551716530940821, Int.negSucc 48189973637274, Int.ofNat 1553110971258790, Int.negSucc 2301950079438259,
    Int.ofNat 2124663166536818, Int.negSucc 1403939054017258, Int.ofNat 675213140916306, Int.negSucc 228716958189392, Int.ofNat 50650261633068, Int.negSucc 6458329662727, Int.negSucc 933443350151, Int.ofNat 3072501409615,
    Int.negSucc 2577245493932, Int.ofNat 90782754239, Int.ofNat 1550272018848, Int.negSucc 997184356229, Int.negSucc 342891675714, Int.ofNat 681339788818, Int.negSucc 87168145968, Int.negSucc 289390088032,
    Int.ofNat 108078067415, Int.ofNat 99564313432, Int.negSucc 54780312490, Int.negSucc 33356727595, Int.ofNat 20489337875, Int.ofNat 12277628043, Int.negSucc 6071417080, Int.negSucc 4893954373,
    Int.ofNat 1165096394, Int.ofNat 1882224506, Int.ofNat 132374602, Int.negSucc 595581928, Int.negSucc 281256743, Int.ofNat 103491696, Int.ofNat 172842252, Int.ofNat 36216964,
    Int.negSucc 70796113, Int.negSucc 48980222, Int.ofNat 17968287, Int.ofNat 32178479, Int.ofNat 1241877, Int.negSucc 17180537, Int.negSucc 5146187, Int.ofNat 8971655,
    Int.ofNat 3704342, Int.negSucc 5047074, Int.negSucc 1446459, Int.ofNat 3004457, Int.ofNat 31821, Int.negSucc 1617461, Int.ofNat 345762, Int.ofNat 542658,
    Int.negSucc 151711, Int.negSucc 84484, Int.ofNat 49296, Int.ofNat 39904, Int.negSucc 87066, Int.ofNat 19843, Int.ofNat 26549, Int.negSucc 31297,
    Int.ofNat 19068, Int.negSucc 4340, Int.negSucc 1670, Int.ofNat 2863, Int.negSucc 1944, Int.ofNat 982, Int.negSucc 401, Int.ofNat 139,
    Int.negSucc 42, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 289611771440253, Int.negSucc 432517719085442, Int.negSucc 107971249521453, Int.ofNat 1104440502446168, Int.negSucc 2225184439966593, Int.ofNat 2844601736717001, Int.negSucc 2574592579714204, Int.ofNat 1624389247222936,
    Int.negSucc 590106476206672, Int.negSucc 56863081922324, Int.ofNat 247283262442783, Int.negSucc 186610230491862, Int.ofNat 85058968419710, Int.negSucc 27352830301846, Int.ofNat 7698207533843, Int.negSucc 2316179263624,
    Int.negSucc 113352405665, Int.ofNat 1276257569789, Int.negSucc 894169669954, Int.negSucc 229701150824, Int.ofNat 706245838122, Int.negSucc 222892944107, Int.negSucc 294970576687, Int.ofNat 216987146137,
    Int.ofNat 79360632574, Int.negSucc 113973457618, Int.negSucc 14807455776, Int.ofNat 46847464355, Int.ofNat 3100169452, Int.negSucc 17172636687, Int.negSucc 1972554635, Int.ofNat 5836621854,
    Int.ofNat 1598768619, Int.negSucc 1747758126, Int.negSucc 1021070313, Int.ofNat 368927673, Int.ofNat 508501594, Int.ofNat 20767839, Int.negSucc 193187672, Int.negSucc 80810895,
    Int.ofNat 46788624, Int.ofNat 57337153, Int.ofNat 3636030, Int.negSucc 29453604, Int.negSucc 13779865, Int.ofNat 13291414, Int.ofNat 11743647, Int.negSucc 6367749,
    Int.negSucc 7808159, Int.ofNat 3884836, Int.ofNat 4440001, Int.negSucc 2691945, Int.negSucc 1870375, Int.ofNat 1549148, Int.ofNat 326255, Int.negSucc 659165,
    Int.ofNat 164944, Int.ofNat 276636, Int.negSucc 181553, Int.negSucc 73420, Int.ofNat 105898, Int.negSucc 52153, Int.negSucc 4690, Int.ofNat 25105,
    Int.negSucc 17002, Int.ofNat 7485, Int.negSucc 1322, Int.negSucc 480, Int.ofNat 625, Int.negSucc 351, Int.ofNat 147, Int.negSucc 50,
    Int.ofNat 14, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 561224103507263, Int.negSucc 1161757453091259, Int.ofNat 1205007878914102, Int.negSucc 1079952839191171, Int.ofNat 659459786754804, Int.negSucc 10195244505416, Int.negSucc 604590048118055, Int.ofNat 913518900221437,
    Int.negSucc 846923988305934, Int.ofNat 559632096986498, Int.negSucc 268082143379551, Int.ofNat 89701209016957, Int.negSucc 19177210817890, Int.ofNat 2243541694451, Int.ofNat 330566601814, Int.negSucc 1180276898053,
    Int.ofNat 1123821780355, Int.negSucc 184121292950, Int.negSucc 589616403561, Int.ofNat 523799024500, Int.ofNat 19570092049, Int.negSucc 305325672422, Int.ofNat 142702797003, Int.ofNat 89512479637,
    Int.negSucc 101685716270, Int.negSucc 6535830008, Int.ofNat 45321467963, Int.negSucc 7620247330, Int.negSucc 16782860095, Int.ofNat 5116544034, Int.ofNat 6180866737, Int.negSucc 2096236505,
    Int.negSucc 2546026406, Int.ofNat 560467926, Int.ofNat 1158669366, Int.ofNat 28578757, Int.negSucc 520628446, Int.negSucc 171264005, Int.ofNat 202086595, Int.ofNat 148144795,
    Int.negSucc 54302458, Int.negSucc 91973107, Int.negSucc 2260198, Int.ofNat 48694660, Int.ofNat 17025779, Int.negSucc 24472882, Int.negSucc 16336191, Int.ofNat 13381162,
    Int.ofNat 11422890, Int.negSucc 9064046, Int.negSucc 5971158, Int.ofNat 7208436, Int.ofNat 1153702, Int.negSucc 4994648, Int.ofNat 1720841, Int.ofNat 1852513,
    Int.negSucc 1845989, Int.ofNat 370626, Int.ofNat 526827, Int.negSucc 562522, Int.ofNat 198475, Int.ofNat 39925, Int.negSucc 93825, Int.ofNat 63927,
    Int.negSucc 23144, Int.ofNat 2814, Int.ofNat 3368, Int.negSucc 3120, Int.ofNat 1746, Int.negSucc 755, Int.ofNat 275, Int.negSucc 87,
    Int.ofNat 24, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 128611506567408, Int.ofNat 195161602912803, Int.ofNat 32491686554261, Int.negSucc 447083584372956, Int.ofNat 900666053956750, Int.negSucc 1128822752393063, Int.ofNat 982636501633877, Int.negSucc 570693062246460,
    Int.ofNat 151517997053920, Int.ofNat 87907184860366, Int.negSucc 136559710849563, Int.ofNat 91067854137433, Int.negSucc 39341802416478, Int.ofNat 12120912411771, Int.negSucc 3212484125573, Int.ofNat 967032566385,
    Int.negSucc 29237241406, Int.negSucc 502963037662, Int.ofNat 445794476257, Int.ofNat 19293900402, Int.negSucc 322307557190, Int.ofNat 183545561307, Int.ofNat 94629976063, Int.negSucc 146376813215,
    Int.ofNat 11611842331, Int.ofNat 66979097027, Int.negSucc 26429314282, Int.negSucc 22208374245, Int.ofNat 16035441896, Int.ofNat 6231064096, Int.negSucc 7159012255, Int.negSucc 1952794419,
    Int.ofNat 2817809275, Int.ofNat 914851813, Int.negSucc 1004056472, Int.negSucc 553066931, Int.ofNat 284421740, Int.ofNat 328988471, Int.negSucc 25605851, Int.negSucc 173397791,
    Int.negSucc 44261720, Int.ofNat 78994750, Int.ofNat 47195876, Int.negSucc 30913405, Int.negSucc 34361508, Int.ofNat 10911111, Int.ofNat 22491547, Int.negSucc 4928134,
    Int.negSucc 14252554, Int.ofNat 4406104, Int.ofNat 8501794, Int.negSucc 4956487, Int.negSucc 3713189, Int.ofNat 4276643, Int.negSucc 69083, Int.negSucc 2006775,
    Int.ofNat 1384305, Int.negSucc 15904, Int.negSucc 596304, Int.ofNat 407279, Int.negSucc 108110, Int.negSucc 51326, Int.ofNat 73984, Int.negSucc 41317,
    Int.ofNat 14935, Int.negSucc 1871, Int.negSucc 1352, Int.ofNat 1314, Int.negSucc 685, Int.ofNat 275, Int.negSucc 91, Int.ofNat 26,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p3 : List (List Int) := [
  [
    Int.negSucc 241420764884101, Int.ofNat 492688604234551, Int.negSucc 479880900722169, Int.ofNat 360142782922777, Int.negSucc 100243425428182, Int.negSucc 223411955294796, Int.ofNat 465660921360111, Int.negSucc 523979395325368,
    Int.ofNat 413831073301952, Int.negSucc 238555028078234, Int.ofNat 97042119646683, Int.negSucc 24159483657438, Int.ofNat 1401063350523, Int.ofNat 1292274497691, Int.negSucc 639974524634, Int.ofNat 491478167948,
    Int.negSucc 391585774524, Int.ofNat 76822353573, Int.ofNat 186251250633, Int.negSucc 201832176816, Int.ofNat 45949416057, Int.ofNat 88245107112, Int.negSucc 94346413193, Int.ofNat 12776572336,
    Int.ofNat 49550967806, Int.negSucc 36178917802, Int.negSucc 11373894709, Int.ofNat 24780008388, Int.negSucc 1773675581, Int.negSucc 12076743812, Int.ofNat 2804304286, Int.ofNat 5315417582,
    Int.negSucc 1354540865, Int.negSucc 2376018714, Int.ofNat 326756203, Int.ofNat 1066801663, Int.ofNat 82704112, Int.negSucc 438384849, Int.negSucc 162437919, Int.ofNat 144985305,
    Int.ofNat 127005538, Int.negSucc 26365159, Int.negSucc 76177904, Int.negSucc 10611920, Int.ofNat 40818072, Int.ofNat 16174876, Int.negSucc 22109843, Int.negSucc 12408117,
    Int.ofNat 13340644, Int.ofNat 7138733, Int.negSucc 8804641, Int.negSucc 2422810, Int.ofNat 5336024, Int.negSucc 755976, Int.negSucc 2189883, Int.ofNat 1527572,
    Int.ofNat 202795, Int.negSucc 728656, Int.ofNat 300623, Int.ofNat 50157, Int.negSucc 132000, Int.ofNat 65802, Int.negSucc 876, Int.negSucc 15672,
    Int.ofNat 11397, Int.negSucc 3552, Int.negSucc 151, Int.ofNat 966, Int.negSucc 696, Int.ofNat 341, Int.negSucc 133, Int.ofNat 43,
    Int.negSucc 12, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 51144922814265, Int.negSucc 71206005016338, Int.negSucc 40587157830332, Int.ofNat 237736359116476, Int.negSucc 440777982093476, Int.ofNat 520778855817465, Int.negSucc 417818428986444, Int.ofNat 201885617372233,
    Int.negSucc 5535713109927, Int.negSucc 88752655344665, Int.ofNat 89872342177860, Int.negSucc 53242052723511, Int.ofNat 21618102394244, Int.negSucc 6307434990484, Int.ofNat 1478381541319, Int.negSucc 350951928693,
    Int.ofNat 2851097395, Int.ofNat 170411864019, Int.negSucc 164445012589, Int.ofNat 14415277323, Int.ofNat 113696354169, Int.negSucc 97992234305, Int.negSucc 6782423899, Int.ofNat 67302740936,
    Int.negSucc 37449589355, Int.negSucc 19093989187, Int.ofNat 31570445823, Int.negSucc 3245196717, Int.negSucc 15896444357, Int.ofNat 6564371861, Int.ofNat 6378783296, Int.negSucc 4256748222,
    Int.negSucc 2555776828, Int.ofNat 2030645872, Int.ofNat 1222293868, Int.negSucc 795761302, Int.negSucc 664517794, Int.ofNat 236861086, Int.ofNat 352653703, Int.negSucc 23531721,
    Int.negSucc 168930443, Int.negSucc 36540233, Int.ofNat 71984606, Int.ofNat 40371434, Int.negSucc 28011706, Int.negSucc 29978135, Int.ofNat 11304806, Int.ofNat 19236601,
    Int.negSucc 6408432, Int.negSucc 10797271, Int.ofNat 5484495, Int.ofNat 4475111, Int.negSucc 4636825, Int.negSucc 430976, Int.ofNat 2575213, Int.negSucc 989165,
    Int.negSucc 509121, Int.ofNat 638621, Int.negSucc 238946, Int.negSucc 76499, Int.ofNat 118181, Int.negSucc 52949, Int.ofNat 6975, Int.ofNat 9068,
    Int.negSucc 7003, Int.ofNat 3051, Int.negSucc 742, Int.ofNat 20, Int.ofNat 85, Int.negSucc 51, Int.ofNat 19, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 108776079735329, Int.negSucc 219405068287391, Int.ofNat 202762771832407, Int.negSucc 126570493270525, Int.negSucc 17343552302531, Int.ofNat 179193424319545, Int.negSucc 282658787846736, Int.ofNat 285185884639135,
    Int.negSucc 208087291999241, Int.ofNat 110447382389826, Int.negSucc 39676299807215, Int.ofNat 6947725811120, Int.ofNat 1381765008913, Int.negSucc 1295572539904, Int.ofNat 468057988680, Int.negSucc 214578209205,
    Int.ofNat 122441576868, Int.negSucc 12375036651, Int.negSucc 60603924685, Int.ofNat 66207957320, Int.negSucc 30809487120, Int.negSucc 15138641907, Int.ofNat 44165031372, Int.negSucc 30358740325,
    Int.negSucc 13151515747, Int.ofNat 33089130535, Int.negSucc 8514381030, Int.negSucc 18232010921, Int.ofNat 11894140362, Int.ofNat 6796184057, Int.negSucc 7953538520, Int.negSucc 1987670505,
    Int.ofNat 4076065485, Int.ofNat 665961086, Int.negSucc 1842028806, Int.negSucc 396914786, Int.ofNat 771812176, Int.ofNat 292781825, Int.negSucc 295555385, Int.negSucc 193569989,
    Int.ofNat 96452325, Int.ofNat 111754034, Int.negSucc 21948037, Int.negSucc 59292937, Int.negSucc 339820, Int.ofNat 31068582, Int.ofNat 3313877, Int.negSucc 17143982,
    Int.negSucc 725473, Int.ofNat 9875270, Int.negSucc 2080697, Int.negSucc 4883834, Int.ofNat 2925871, Int.ofNat 1026313, Int.negSucc 1695201, Int.ofNat 693072,
    Int.ofNat 176194, Int.negSucc 422114, Int.ofNat 229796, Int.negSucc 56925, Int.negSucc 25300, Int.ofNat 44297, Int.negSucc 29547, Int.ofNat 14301,
    Int.negSucc 3760, Int.negSucc 458, Int.ofNat 1345, Int.negSucc 998, Int.ofNat 524, Int.negSucc 222, Int.ofNat 80, Int.negSucc 25,
    Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 29983328773684, Int.ofNat 44439687535913, Int.ofNat 10974955890597, Int.negSucc 107454760442814, Int.ofNat 204421677788350, Int.negSucc 238538583449395, Int.ofNat 183145402056839, Int.negSucc 76219556816308,
    Int.negSucc 16081650056475, Int.ofNat 55601361099090, Int.negSucc 50051219609901, Int.ofNat 28357919186804, Int.negSucc 11229917543270, Int.ofNat 3198454407402, Int.negSucc 690111829881, Int.ofNat 120573384148,
    Int.ofNat 11507552052, Int.negSucc 54853243573, Int.ofNat 50323843059, Int.negSucc 7972103347, Int.negSucc 35729655750, Int.ofNat 42455671868, Int.negSucc 10797859091, Int.negSucc 24352022730,
    Int.ofNat 28055158951, Int.negSucc 1826992360, Int.negSucc 19065392829, Int.ofNat 11467942123, Int.ofNat 6948716187, Int.negSucc 9551464477, Int.negSucc 879734948, Int.ofNat 5391112748,
    Int.negSucc 633735528, Int.negSucc 2588208567, Int.ofNat 514393284, Int.ofNat 1188058515, Int.negSucc 191125663, Int.negSucc 547783074, Int.ofNat 13172532, Int.ofNat 251824612,
    Int.ofNat 41110821, Int.negSucc 113009543, Int.negSucc 41852231, Int.ofNat 50242529, Int.ofNat 29380466, Int.negSucc 24116192, Int.negSucc 17653446, Int.ofNat 13932373,
    Int.ofNat 9071608, Int.negSucc 9311319, Int.negSucc 2897937, Int.ofNat 5611999, Int.negSucc 880584, Int.negSucc 2017772, Int.ofNat 1615739, Int.negSucc 115637,
    Int.negSucc 559240, Int.ofNat 365766, Int.negSucc 100356, Int.negSucc 34214, Int.ofNat 54462, Int.negSucc 30068, Int.ofNat 12610, Int.negSucc 2861,
    Int.negSucc 108, Int.ofNat 679, Int.negSucc 479, Int.ofNat 237, Int.negSucc 92, Int.ofNat 29, Int.negSucc 7, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 41716317489178, Int.ofNat 84221414492977, Int.negSucc 76428812540407, Int.ofNat 41437645978569, Int.ofNat 23939433753262, Int.negSucc 96222268734539, Int.ofNat 140300797623873, Int.negSucc 137425923689428,
    Int.ofNat 98571011660508, Int.negSucc 51616096256837, Int.ofNat 18257818326338, Int.negSucc 3065142137214, Int.negSucc 721904824532, Int.ofNat 641580281459, Int.negSucc 232810637470, Int.ofNat 90630139950,
    Int.negSucc 36402909478, Int.negSucc 5768075418, Int.ofNat 23290386251, Int.negSucc 20611831484, Int.ofNat 12815558715, Int.ofNat 273352534, Int.negSucc 17626363725, Int.ofNat 20177660079,
    Int.ofNat 191599406, Int.negSucc 18338335189, Int.ofNat 11058894264, Int.ofNat 7523660745, Int.negSucc 10765118509, Int.negSucc 397790899, Int.ofNat 6369319956, Int.negSucc 1703935529,
    Int.negSucc 2922396466, Int.ofNat 1508070906, Int.ofNat 1203533781, Int.negSucc 879820785, Int.negSucc 515038116, Int.ofNat 418598776, Int.ofNat 252118127, Int.negSucc 171924543,
    Int.negSucc 137678502, Int.ofNat 61756307, Int.ofNat 78333264, Int.negSucc 19612882, Int.negSucc 45227067, Int.ofNat 6584549, Int.ofNat 26289059, Int.negSucc 4326171,
    Int.negSucc 14603867, Int.ofNat 5087603, Int.ofNat 6438048, Int.negSucc 5171510, Int.negSucc 984050, Int.ofNat 3170950, Int.negSucc 1167105, Int.negSucc 672351,
    Int.ofNat 820608, Int.negSucc 315054, Int.negSucc 81493, Int.ofNat 155561, Int.negSucc 78826, Int.ofNat 14358, Int.ofNat 11170, Int.negSucc 10787,
    Int.ofNat 5066, Int.negSucc 1198, Int.negSucc 192, Int.ofNat 376, Int.negSucc 238, Int.ofNat 108, Int.negSucc 40, Int.ofNat 12,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 18016503822406, Int.negSucc 28779068743546, Int.ofNat 2732467736357, Int.ofNat 42852279549568, Int.negSucc 88886787164019, Int.ofNat 105493746892125, Int.negSucc 80208919358931, Int.ofNat 31054441641915,
    Int.ofNat 10916172084473, Int.negSucc 28099134515413, Int.ofNat 24460442203152, Int.negSucc 13689529504290, Int.ofNat 5391129539926, Int.negSucc 1525816102367, Int.ofNat 315149128209, Int.negSucc 42013764595,
    Int.negSucc 9760005490, Int.ofNat 17244399783, Int.negSucc 13003538360, Int.ofNat 1747357928, Int.ofNat 11492221875, Int.negSucc 16590511299, Int.ofNat 7793846523, Int.ofNat 8011617654,
    Int.negSucc 14687569529, Int.ofNat 5198818547, Int.ofNat 8028172805, Int.negSucc 9045318965, Int.negSucc 599348078, Int.ofNat 6256741723, Int.negSucc 2326713531, Int.negSucc 2810709608,
    Int.ofNat 2301135837, Int.ofNat 898759693, Int.negSucc 1502233218, Int.negSucc 209253260, Int.ofNat 828824750, Int.ofNat 49694468, Int.negSucc 417647186, Int.negSucc 34523874,
    Int.ofNat 198747661, Int.ofNat 34924038, Int.negSucc 92243228, Int.negSucc 28533268, Int.ofNat 44205442, Int.ofNat 18512909, Int.negSucc 23561277, Int.negSucc 8921909,
    Int.ofNat 14226882, Int.ofNat 1628908, Int.negSucc 8349269, Int.ofNat 2242242, Int.ofNat 3249687, Int.negSucc 2464989, Int.ofNat 3402, Int.ofNat 916627,
    Int.negSucc 611964, Int.ofNat 62271, Int.ofNat 144053, Int.negSucc 109514, Int.ofNat 39885, Int.ofNat 443, Int.negSucc 8177, Int.ofNat 5473,
    Int.negSucc 2079, Int.ofNat 464, Int.ofNat 7, Int.negSucc 60, Int.ofNat 32, Int.negSucc 11, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 12402219241500, Int.negSucc 25647503791779, Int.ofNat 23933196848958, Int.negSucc 11505135544092, Int.negSucc 14035250792509, Int.ofNat 43869524735241, Int.negSucc 63152414045744, Int.ofNat 62793157349253,
    Int.negSucc 46295158069401, Int.ofNat 25323482900157, Int.negSucc 9749516451638, Int.ofNat 2189883118389, Int.ofNat 13437860409, Int.negSucc 205132622150, Int.ofNat 89784748328, Int.negSucc 36020028471,
    Int.ofNat 10370824913, Int.ofNat 7202600660, Int.negSucc 10413465413, Int.ofNat 6121501658, Int.negSucc 3664725168, Int.ofNat 544806115, Int.ofNat 6707733974, Int.negSucc 9832393188,
    Int.ofNat 1743540207, Int.ofNat 8158804332, Int.negSucc 7298141305, Int.negSucc 1619086360, Int.ofNat 6143805115, Int.negSucc 2165228295, Int.negSucc 2796284494, Int.ofNat 2590617340,
    Int.ofNat 564492518, Int.negSucc 1787257678, Int.ofNat 235725941, Int.ofNat 1021844178, Int.negSucc 313492496, Int.negSucc 546932910, Int.ofNat 197778589, Int.ofNat 285208804,
    Int.negSucc 93319268, Int.negSucc 146303136, Int.ofNat 36878481, Int.ofNat 74890881, Int.negSucc 14640514, Int.negSucc 38941838, Int.ofNat 8715199, Int.ofNat 20255808,
    Int.negSucc 7858379, Int.negSucc 9178010, Int.ofNat 6584503, Int.ofNat 2100143, Int.negSucc 3648557, Int.ofNat 962841, Int.ofNat 867350, Int.negSucc 853841,
    Int.ofNat 171073, Int.ofNat 128500, Int.negSucc 106784, Int.ofNat 33103, Int.ofNat 3188, Int.negSucc 3493, Int.negSucc 796, Int.ofNat 1990,
    Int.negSucc 1026, Int.ofNat 108, Int.ofNat 229, Int.negSucc 219, Int.ofNat 126, Int.negSucc 55, Int.ofNat 20, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 10213955460002, Int.ofNat 17164920579656, Int.negSucc 5073848295547, Int.negSucc 16786434705217, Int.ofNat 39749090051949, Int.negSucc 49415586171673, Int.ofNat 39120150436444, Int.negSucc 16693596208952,
    Int.negSucc 3293850004433, Int.ofNat 12087063761748, Int.negSucc 11026926534625, Int.ofNat 6319770026650, Int.negSucc 2533368511116, Int.ofNat 726576883386, Int.negSucc 148940404283, Int.ofNat 17431071409,
    Int.ofNat 4996882776, Int.negSucc 5398097109, Int.ofNat 2459434382, Int.ofNat 702449099, Int.negSucc 4272381763, Int.ofNat 6056735403, Int.negSucc 3331493261, Int.negSucc 2901742636,
    Int.ofNat 6600008766, Int.negSucc 3475054303, Int.negSucc 2743546857, Int.ofNat 4971342620, Int.negSucc 1439282372, Int.negSucc 2668963287, Int.ofNat 2566774702, Int.ofNat 360952285,
    Int.negSucc 1870281032, Int.ofNat 601813515, Int.ofNat 1000977390, Int.negSucc 667297099, Int.negSucc 482373117, Int.ofNat 455586799, Int.ofNat 236456244, Int.negSucc 255381689,
    Int.negSucc 121650719, Int.ofNat 130181496, Int.ofNat 63784359, Int.negSucc 65444355, Int.negSucc 32524232, Int.ofNat 35086664, Int.ofNat 14731954, Int.negSucc 20292279,
    Int.negSucc 4045672, Int.ofNat 11040887, Int.negSucc 1699867, Int.negSucc 4155139, Int.ofNat 2762561, Int.ofNat 287042, Int.negSucc 1198305, Int.ofNat 516014,
    Int.ofNat 37419, Int.negSucc 153124, Int.ofNat 82065, Int.negSucc 12648, Int.negSucc 4437, Int.ofNat 3147, Int.negSucc 83, Int.negSucc 514,
    Int.ofNat 196, Int.ofNat 55, Int.negSucc 101, Int.ofNat 65, Int.negSucc 29, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p4 : List (List Int) := [
  [
    Int.negSucc 734872569571, Int.ofNat 2481978107282, Int.negSucc 3991109299212, Int.ofNat 2459668756483, Int.ofNat 4680270270706, Int.negSucc 15863116841730, Int.ofNat 25468407765841, Int.negSucc 28098080269494,
    Int.ofNat 23034819693421, Int.negSucc 14269735869872, Int.ofNat 6582654254056, Int.negSucc 2154255537607, Int.ofNat 443810123319, Int.negSucc 32704969788, Int.negSucc 15703250763, Int.ofNat 12363400975,
    Int.negSucc 2877860345, Int.negSucc 5042608545, Int.ofNat 5031392517, Int.negSucc 1376154961, Int.ofNat 181352020, Int.ofNat 116412506, Int.negSucc 2559041576, Int.ofNat 4151109942,
    Int.negSucc 1058021376, Int.negSucc 3487117776, Int.ofNat 3821064270, Int.negSucc 162952236, Int.negSucc 2774772932, Int.ofNat 2126421963, Int.ofNat 511035602, Int.negSucc 1827308891,
    Int.ofNat 742255434, Int.ofNat 887652212, Int.negSucc 911482400, Int.negSucc 278264790, Int.ofNat 656832009, Int.ofNat 50162584, Int.negSucc 386829515, Int.ofNat 1046504,
    Int.ofNat 208250595, Int.negSucc 5028894, Int.negSucc 108590690, Int.ofNat 4299614, Int.ofNat 56373587, Int.negSucc 5525539, Int.negSucc 28471300, Int.ofNat 7284170,
    Int.ofNat 12201889, Int.negSucc 7275022, Int.negSucc 2737076, Int.ofNat 4498112, Int.negSucc 983416, Int.negSucc 1152463, Int.ofNat 897651, Int.negSucc 224394,
    Int.negSucc 102912, Int.ofNat 125648, Int.negSucc 60204, Int.ofNat 20943, Int.negSucc 2047, Int.negSucc 3715, Int.ofNat 4129, Int.negSucc 2558,
    Int.ofNat 1036, Int.negSucc 199, Int.negSucc 81, Int.ofNat 104, Int.negSucc 63, Int.ofNat 28, Int.negSucc 10, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4271590992171, Int.negSucc 7320844326046, Int.ofNat 2279183188337, Int.ofNat 7766846244111, Int.negSucc 19435559418045, Int.ofNat 25893137764551, Int.negSucc 22998745978454, Int.ofNat 13241613303231,
    Int.negSucc 3101544313033, Int.negSucc 2657410993992, Int.ofNat 3708134704502, Int.negSucc 2448332813026, Int.ofNat 1065626255975, Int.negSucc 324242782958, Int.ofNat 70056186960, Int.negSucc 9470266027,
    Int.negSucc 1600940614, Int.ofNat 2129664035, Int.negSucc 262191434, Int.negSucc 1281105161, Int.ofNat 1963548283, Int.negSucc 1917035033, Int.ofNat 808482791, Int.ofNat 1266077636,
    Int.negSucc 2763202918, Int.ofNat 1741186643, Int.ofNat 947931982, Int.negSucc 2402858332, Int.ofNat 1376916655, Int.ofNat 801807595, Int.negSucc 1749032621, Int.ofNat 634441262,
    Int.ofNat 887813817, Int.negSucc 998336332, Int.negSucc 110277929, Int.ofNat 757709434, Int.negSucc 189194243, Int.negSucc 441790460, Int.ofNat 197398587, Int.ofNat 231283315,
    Int.negSucc 128649456, Int.negSucc 117308279, Int.ofNat 72079899, Int.ofNat 58020593, Int.negSucc 40147684, Int.negSucc 25909999, Int.ofNat 23775707, Int.ofNat 7905427,
    Int.negSucc 13780980, Int.ofNat 921496, Int.ofNat 5875111, Int.negSucc 2806488, Int.negSucc 802735, Int.ofNat 1286798, Int.negSucc 532662, Int.negSucc 43222,
    Int.ofNat 157488, Int.negSucc 89204, Int.ofNat 35934, Int.negSucc 7951, Int.negSucc 1942, Int.ofNat 4468, Int.negSucc 3486, Int.ofNat 1759,
    Int.negSucc 556, Int.ofNat 37, Int.ofNat 83, Int.negSucc 67, Int.ofNat 33, Int.negSucc 13, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2667877462781, Int.ofNat 4414490561722, Int.negSucc 1868420493466, Int.negSucc 1093271818217, Int.ofNat 2107696973250, Int.ofNat 477912210238, Int.negSucc 5499514599923, Int.ofNat 9618914500256,
    Int.negSucc 10327410454991, Int.ofNat 7905015451327, Int.negSucc 4489470077720, Int.ofNat 1898265379653, Int.negSucc 589018399872, Int.ofNat 130764827208, Int.negSucc 17759642081, Int.negSucc 1733395672,
    Int.ofNat 778311622, Int.ofNat 2535569824, Int.negSucc 2274135804, Int.ofNat 23377300, Int.ofNat 625418279, Int.negSucc 380751614, Int.ofNat 999389519, Int.negSucc 1535044399,
    Int.ofNat 358134722, Int.ofNat 1599001767, Int.negSucc 1827252465, Int.ofNat 305267312, Int.ofNat 1168922050, Int.negSucc 1407345587, Int.ofNat 266280844, Int.ofNat 964497822,
    Int.negSucc 924458487, Int.negSucc 100817652, Int.ofNat 790984069, Int.negSucc 357325399, Int.negSucc 444490477, Int.ofNat 396357478, Int.ofNat 199365558, Int.negSucc 274760507,
    Int.negSucc 80207589, Int.ofNat 156075072, Int.ofNat 29443539, Int.negSucc 81421451, Int.negSucc 6571280, Int.ofNat 41075171, Int.negSucc 4298397, Int.negSucc 18907648,
    Int.ofNat 7486598, Int.ofNat 5836266, Int.negSucc 5250941, Int.ofNat 276699, Int.ofNat 1622479, Int.negSucc 1052270, Int.ofNat 110367, Int.ofNat 216396,
    Int.negSucc 159842, Int.ofNat 60464, Int.negSucc 2928, Int.negSucc 10705, Int.ofNat 8096, Int.negSucc 3056, Int.ofNat 283, Int.ofNat 444,
    Int.negSucc 323, Int.ofNat 102, Int.ofNat 7, Int.negSucc 30, Int.ofNat 21, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 364875292310, Int.negSucc 803756341931, Int.ofNat 1678858998619, Int.negSucc 4349855837562, Int.ofNat 8438082742988, Int.negSucc 11864091422837, Int.ofNat 12476090985774, Int.negSucc 9929083328354,
    Int.ofNat 5857279383470, Int.negSucc 2343708693563, Int.ofNat 408701537792, Int.ofNat 192227597545, Int.negSucc 185381046674, Int.ofNat 76972777238, Int.negSucc 21082964253, Int.ofNat 4668334209,
    Int.negSucc 45752610, Int.negSucc 1283917674, Int.ofNat 228174428, Int.ofNat 1091814743, Int.negSucc 1052076125, Int.ofNat 358370057, Int.ofNat 197718404, Int.negSucc 587946990,
    Int.ofNat 1052250751, Int.negSucc 769658682, Int.negSucc 423981592, Int.ofNat 1166227647, Int.negSucc 858166066, Int.negSucc 186862375, Int.ofNat 1009859180, Int.negSucc 683530011,
    Int.negSucc 272126730, Int.ofNat 763756059, Int.negSucc 358959738, Int.negSucc 436206198, Int.ofNat 522624461, Int.ofNat 146651856, Int.negSucc 404876649, Int.negSucc 11648533,
    Int.ofNat 238984414, Int.negSucc 26107985, Int.negSucc 120896503, Int.ofNat 29032745, Int.ofNat 54756992, Int.negSucc 23748679, Int.negSucc 20598210, Int.ofNat 16103919,
    Int.ofNat 3730582, Int.negSucc 7682174, Int.ofNat 2092661, Int.ofNat 1610600, Int.negSucc 1628568, Int.ofNat 412057, Int.ofNat 196495, Int.negSucc 231711,
    Int.ofNat 115286, Int.negSucc 18389, Int.negSucc 15802, Int.ofNat 16197, Int.negSucc 6996, Int.ofNat 590, Int.ofNat 1390, Int.negSucc 1111,
    Int.ofNat 446, Int.negSucc 60, Int.negSucc 55, Int.ofNat 54, Int.negSucc 29, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1002053940483, Int.negSucc 1605623254095, Int.ofNat 179715441390, Int.ofNat 2273290814659, Int.negSucc 4627530929162, Int.ofNat 5227418227058, Int.negSucc 3519552920044, Int.ofNat 687214947739,
    Int.ofNat 1485932081830, Int.negSucc 2134346786303, Int.ofNat 1644863462619, Int.negSucc 868287376047, Int.ofNat 329606738058, Int.negSucc 90663589375, Int.ofNat 17670417210, Int.negSucc 1840147212,
    Int.negSucc 38705808, Int.negSucc 483791229, Int.ofNat 575138193, Int.ofNat 57306266, Int.negSucc 368988315, Int.ofNat 406338646, Int.negSucc 463274013, Int.ofNat 386652544,
    Int.ofNat 34896600, Int.negSucc 741431268, Int.ofNat 802409513, Int.negSucc 147013709, Int.negSucc 523353830, Int.ofNat 807394096, Int.negSucc 319368327, Int.negSucc 471413836,
    Int.ofNat 663882538, Int.negSucc 194535374, Int.negSucc 446952514, Int.ofNat 523411847, Int.ofNat 122913842, Int.negSucc 480159111, Int.ofNat 53666183, Int.ofNat 302672086,
    Int.negSucc 93133734, Int.negSucc 151067964, Int.ofNat 75600638, Int.ofNat 61609679, Int.negSucc 48669552, Int.negSucc 17616877, Int.ofNat 26078000, Int.negSucc 718855,
    Int.negSucc 9886881, Int.ofNat 4614373, Int.ofNat 1277410, Int.negSucc 2244909, Int.ofNat 792921, Int.ofNat 138832, Int.negSucc 286348, Int.ofNat 163072,
    Int.negSucc 37515, Int.negSucc 11954, Int.ofNat 17767, Int.negSucc 9065, Int.ofNat 1823, Int.ofNat 901, Int.negSucc 987, Int.ofNat 443,
    Int.negSucc 83, Int.negSucc 34, Int.ofNat 39, Int.negSucc 21, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1198030649597, Int.ofNat 2173564232261, Int.negSucc 1611886905644, Int.ofNat 1081587437028, Int.negSucc 1112407061343, Int.ofNat 1914567085857, Int.negSucc 3018435247405, Int.ofNat 3605100062915,
    Int.negSucc 3247401984194, Int.ofNat 2228262096417, Int.negSucc 1162699344828, Int.ofNat 454132106191, Int.negSucc 129013875174, Int.ofNat 25463410843, Int.negSucc 2442716180, Int.negSucc 922573482,
    Int.ofNat 363328960, Int.ofNat 483113653, Int.negSucc 147097020, Int.negSucc 528815429, Int.ofNat 420896350, Int.ofNat 50369633, Int.negSucc 332178583, Int.ofNat 298398141,
    Int.negSucc 359707247, Int.ofNat 265971959, Int.ofNat 257060619, Int.negSucc 566952193, Int.ofNat 433856399, Int.ofNat 55741903, Int.negSucc 551492222, Int.ofNat 457899746,
    Int.ofNat 48677785, Int.negSucc 445003715, Int.ofNat 399166867, Int.ofNat 147672562, Int.negSucc 481300085, Int.ofNat 80240958, Int.ofNat 337472914, Int.negSucc 147310067,
    Int.negSucc 169859922, Int.ofNat 121898409, Int.ofNat 61607391, Int.negSucc 74815683, Int.negSucc 10117344, Int.ofNat 35898303, Int.negSucc 7382478, Int.negSucc 11337674,
    Int.ofNat 7750996, Int.ofNat 444335, Int.negSucc 2856267, Int.ofNat 1324115, Int.ofNat 14051, Int.negSucc 355153, Int.ofNat 232771, Int.negSucc 58882,
    Int.negSucc 14504, Int.ofNat 22468, Int.negSucc 9632, Int.ofNat 536, Int.ofNat 1668, Int.negSucc 867, Int.ofNat 1, Int.ofNat 249,
    Int.negSucc 172, Int.ofNat 60, Int.negSucc 4, Int.negSucc 9, Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 676269045596, Int.negSucc 1328226390646, Int.ofNat 1392271806079, Int.negSucc 1774481503291, Int.ofNat 2455359538613, Int.negSucc 3056728498573, Int.ofNat 3126390452156, Int.negSucc 2537998569794,
    Int.ofNat 1591054247001, Int.negSucc 731019180869, Int.ofNat 212230450312, Int.negSucc 11707426276, Int.negSucc 22686644200, Int.ofNat 12610160000, Int.negSucc 4097178119, Int.ofNat 1206334837,
    Int.negSucc 163119387, Int.negSucc 295893746, Int.ofNat 136318354, Int.ofNat 3553083, Int.ofNat 88911028, Int.negSucc 279714500, Int.ofNat 228218096, Int.ofNat 21276247,
    Int.negSucc 160635636, Int.ofNat 325013137, Int.negSucc 304381234, Int.ofNat 29363694, Int.ofNat 258811282, Int.negSucc 427173254, Int.ofNat 196265791, Int.ofNat 240605771,
    Int.negSucc 388271251, Int.ofNat 197106486, Int.ofNat 200430717, Int.negSucc 405555783, Int.ofNat 53539724, Int.ofNat 337644277, Int.negSucc 168405819, Int.negSucc 178384593,
    Int.ofNat 156306187, Int.ofNat 57885027, Int.negSucc 97915021, Int.negSucc 254403, Int.ofNat 44511381, Int.negSucc 15236768, Int.negSucc 11932601, Int.ofNat 11096851,
    Int.negSucc 806043, Int.negSucc 3324838, Int.ofNat 1925445, Int.negSucc 211640, Int.negSucc 387584, Int.ofNat 319402, Int.negSucc 104820, Int.negSucc 9031,
    Int.ofNat 31938, Int.negSucc 15969, Int.ofNat 1021, Int.ofNat 3337, Int.negSucc 1948, Int.ofNat 114, Int.ofNat 532, Int.negSucc 421,
    Int.ofNat 172, Int.negSucc 27, Int.negSucc 16, Int.ofNat 17, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 103435063622, Int.ofNat 252054071370, Int.negSucc 443072272286, Int.ofNat 818780466441, Int.negSucc 1218361907765, Int.ofNat 1350188347885, Int.negSucc 1070325688672, Int.ofNat 535392960643,
    Int.negSucc 51818403732, Int.negSucc 187390627911, Int.ofNat 202332915955, Int.negSucc 123011911120, Int.ofNat 51010608540, Int.negSucc 15017416347, Int.ofNat 3089272839, Int.negSucc 335527054,
    Int.negSucc 158174533, Int.ofNat 130127151, Int.negSucc 84492799, Int.ofNat 77233034, Int.negSucc 9214940, Int.negSucc 58457872, Int.ofNat 175924597, Int.negSucc 176066522,
    Int.ofNat 124760331, Int.negSucc 27033261, Int.negSucc 180701420, Int.ofNat 256380104, Int.negSucc 179920350, Int.negSucc 37179318, Int.ofNat 290119682, Int.negSucc 255778062,
    Int.negSucc 647834, Int.ofNat 232796938, Int.negSucc 275299523, Int.negSucc 12260672, Int.ofNat 303342372, Int.negSucc 147383611, Int.negSucc 178453940, Int.ofNat 168957982,
    Int.ofNat 54474895, Int.negSucc 113717509, Int.ofNat 9080875, Int.ofNat 51083952, Int.negSucc 23091902, Int.negSucc 11802440, Int.ofNat 14384703, Int.negSucc 2312172,
    Int.negSucc 3671872, Int.ofNat 2541264, Int.negSucc 485098, Int.negSucc 385201, Int.ofNat 395309, Int.negSucc 159611, Int.ofNat 9127, Int.ofNat 36176,
    Int.negSucc 23877, Int.ofNat 4605, Int.ofNat 3409, Int.negSucc 2928, Int.ofNat 652, Int.ofNat 469, Int.negSucc 522, Int.ofNat 256,
    Int.negSucc 63, Int.negSucc 8, Int.ofNat 18, Int.negSucc 11, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc2_p5 : List (List Int) := [
  [
    Int.negSucc 174926382000, Int.ofNat 310296699909, Int.negSucc 191126644223, Int.ofNat 29116304730, Int.ofNat 70105260413, Int.negSucc 9832600645, Int.negSucc 184563476976, Int.ofNat 371914598388,
    Int.negSucc 426799485176, Int.ofNat 341960271232, Int.negSucc 202139954255, Int.ofNat 89144111028, Int.negSucc 29110962269, Int.ofNat 6864753090, Int.negSucc 1012825389, Int.negSucc 61412191,
    Int.ofNat 51958632, Int.ofNat 123509054, Int.negSucc 111478816, Int.ofNat 70352812, Int.negSucc 63449867, Int.ofNat 96624593, Int.negSucc 51562936, Int.negSucc 74594910,
    Int.ofNat 120846410, Int.negSucc 150388705, Int.ofNat 101724492, Int.ofNat 30691225, Int.negSucc 141921465, Int.ofNat 205175907, Int.negSucc 90988869, Int.negSucc 125720319,
    Int.ofNat 208116029, Int.negSucc 127027457, Int.negSucc 80808224, Int.ofNat 238966151, Int.negSucc 92919125, Int.negSucc 170109844, Int.ofNat 156346544, Int.ofNat 54541960,
    Int.negSucc 119350756, Int.ofNat 14682951, Int.ofNat 55132220, Int.negSucc 29412450, Int.negSucc 11230504, Int.ofNat 17227328, Int.negSucc 3889986, Int.negSucc 3875918,
    Int.ofNat 3141266, Int.negSucc 795788, Int.negSucc 359527, Int.ofNat 467257, Int.negSucc 218363, Int.ofNat 31514, Int.ofNat 38234, Int.negSucc 31096,
    Int.ofNat 8240, Int.ofNat 3098, Int.negSucc 3477, Int.ofNat 918, Int.ofNat 475, Int.negSucc 572, Int.ofNat 268, Int.negSucc 53,
    Int.negSucc 18, Int.ofNat 22, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 197076519546, Int.negSucc 373956719204, Int.ofNat 326249296149, Int.negSucc 287664008239, Int.ofNat 298047090293, Int.negSucc 359991518823, Int.ofNat 421982849729, Int.negSucc 419594656548,
    Int.ofNat 335310888862, Int.negSucc 210398153168, Int.ofNat 101513662163, Int.negSucc 36522397333, Int.ofNat 9350614186, Int.negSucc 1550770386, Int.ofNat 89132244, Int.ofNat 65483637,
    Int.ofNat 46780046, Int.negSucc 114044291, Int.ofNat 64171022, Int.ofNat 23525406, Int.negSucc 66290929, Int.ofNat 50673294, Int.negSucc 82379246, Int.ofNat 80093332,
    Int.negSucc 30503901, Int.negSucc 36315442, Int.ofNat 113321778, Int.negSucc 113833757, Int.ofNat 61631092, Int.ofNat 36170228, Int.negSucc 147530960, Int.ofNat 129697866,
    Int.negSucc 3676871, Int.negSucc 117721883, Int.ofNat 155659963, Int.negSucc 25779803, Int.negSucc 151176770, Int.ofNat 121933038, Int.ofNat 57926983, Int.negSucc 113771026,
    Int.ofNat 14688502, Int.ofNat 56525195, Int.negSucc 32950597, Int.negSucc 10675449, Int.ofNat 19319857, Int.negSucc 5254784, Int.negSucc 3967430, Int.ofNat 3655255,
    Int.negSucc 1106237, Int.negSucc 304596, Int.ofNat 525494, Int.negSucc 282944, Int.ofNat 62174, Int.ofNat 38979, Int.negSucc 40747, Int.ofNat 13201,
    Int.ofNat 3230, Int.negSucc 4748, Int.ofNat 1369, Int.ofNat 664, Int.negSucc 813, Int.ofNat 350, Int.negSucc 32, Int.negSucc 56,
    Int.ofNat 43, Int.negSucc 17, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 124147768086, Int.ofNat 240350614798, Int.negSucc 225742385690, Int.ofNat 223694690395, Int.negSucc 243389997945, Int.ofNat 269702503945, Int.negSucc 272003278257, Int.ofNat 231634474327,
    Int.negSucc 159583619278, Int.ofNat 85966341375, Int.negSucc 34528700983, Int.ofNat 9404457782, Int.negSucc 1245555356, Int.negSucc 178013336, Int.ofNat 165529912, Int.negSucc 86376983,
    Int.ofNat 26948736, Int.negSucc 12152624, Int.ofNat 30594383, Int.negSucc 67275763, Int.ofNat 46864089, Int.negSucc 9667811, Int.negSucc 19199575, Int.ofNat 53521348,
    Int.negSucc 65481678, Int.ofNat 68925410, Int.negSucc 27815905, Int.negSucc 40751038, Int.ofNat 81732060, Int.negSucc 92974976, Int.ofNat 34824481, Int.ofNat 65023336,
    Int.negSucc 108033314, Int.ofNat 71065191, Int.ofNat 29803531, Int.negSucc 120660343, Int.ofNat 75320176, Int.ofNat 61703192, Int.negSucc 97913015, Int.ofNat 9057494,
    Int.ofNat 55158131, Int.negSucc 32962626, Int.negSucc 10444710, Int.ofNat 20442165, Int.negSucc 6188348, Int.negSucc 4003848, Int.ofNat 4053588, Int.negSucc 1369587,
    Int.negSucc 241179, Int.ofNat 562057, Int.negSucc 341319, Int.ofNat 99985, Int.ofNat 33854, Int.negSucc 51031, Int.ofNat 20980, Int.ofNat 2260,
    Int.negSucc 6571, Int.ofNat 2543, Int.ofNat 627, Int.negSucc 1162, Int.ofNat 575, Int.negSucc 76, Int.negSucc 89, Int.ofNat 76,
    Int.negSucc 33, Int.ofNat 7, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 57316822186, Int.negSucc 111954163132, Int.ofNat 108082441964, Int.negSucc 110354047253, Int.ofNat 119461539555, Int.negSucc 125771522242, Int.ofNat 117197021496, Int.negSucc 90811869811,
    Int.ofNat 55978182413, Int.negSucc 26008025424, Int.ofNat 8106376795, Int.negSucc 974394529, Int.negSucc 515143461, Int.ofNat 359130931, Int.negSucc 147590883, Int.ofNat 59672386,
    Int.negSucc 25630906, Int.negSucc 1511416, Int.ofNat 9255674, Int.negSucc 15884021, Int.ofNat 35910899, Int.negSucc 43689555, Int.ofNat 44663668, Int.negSucc 21866949,
    Int.negSucc 7363011, Int.ofNat 34902195, Int.negSucc 61342469, Int.ofNat 53212838, Int.negSucc 18215207, Int.negSucc 30580564, Int.ofNat 74479114, Int.negSucc 64113375,
    Int.ofNat 3886446, Int.ofNat 57668778, Int.negSucc 81059046, Int.ofNat 28918525, Int.ofNat 61571382, Int.negSucc 74755726, Int.negSucc 281372, Int.ofNat 51088649,
    Int.negSucc 29413474, Int.negSucc 10675808, Int.ofNat 20443597, Int.negSucc 6524327, Int.negSucc 4010719, Int.ofNat 4310242, Int.negSucc 1563410, Int.negSucc 187110,
    Int.ofNat 584200, Int.negSucc 387196, Int.ofNat 137005, Int.ofNat 23801, Int.negSucc 59016, Int.ofNat 29997, Int.negSucc 335, Int.negSucc 8043,
    Int.ofNat 4161, Int.ofNat 195, Int.negSucc 1418, Int.ofNat 869, Int.negSucc 194, Int.negSucc 89, Int.ofNat 107, Int.negSucc 54,
    Int.ofNat 15, Int.negSucc 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 20941512879, Int.ofNat 41067004992, Int.negSucc 40041273830, Int.ofNat 41052930125, Int.negSucc 43649437622, Int.ofNat 44054008864, Int.negSucc 38646237411, Int.ofNat 27696559355,
    Int.negSucc 15327305839, Int.ofNat 5914339180, Int.negSucc 1065480950, Int.negSucc 396763083, Int.ofNat 397850221, Int.negSucc 162724144, Int.ofNat 34355004, Int.ofNat 8433497,
    Int.negSucc 24516757, Int.ofNat 33387610, Int.negSucc 27951282, Int.ofNat 22014257, Int.negSucc 8220100, Int.negSucc 5809961, Int.ofNat 22292480, Int.negSucc 37392829,
    Int.ofNat 37058085, Int.negSucc 26774448, Int.ofNat 1802304, Int.ofNat 29141186, Int.negSucc 46501562, Int.ofNat 44035493, Int.negSucc 13497374, Int.negSucc 32793215,
    Int.ofNat 55733685, Int.negSucc 39613500, Int.negSucc 6598676, Int.ofNat 54546012, Int.negSucc 48508555, Int.negSucc 10164123, Int.ofNat 44496384, Int.negSucc 23067570,
    Int.negSucc 11245039, Int.ofNat 19326113, Int.negSucc 6190725, Int.negSucc 4010161, Int.ofNat 4398438, Int.negSucc 1667251, Int.negSucc 149978, Int.ofNat 596753,
    Int.negSucc 420568, Int.ofNat 168534, Int.ofNat 12299, Int.negSucc 64550, Int.ofNat 38689, Int.negSucc 3818, Int.negSucc 8952, Int.ofNat 5832,
    Int.negSucc 485, Int.negSucc 1538, Int.ofNat 1157, Int.negSucc 350, Int.negSucc 62, Int.ofNat 129, Int.negSucc 75, Int.ofNat 25,
    Int.negSucc 2, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6267162078, Int.negSucc 12307180172, Int.ofNat 12012913848, Int.negSucc 12236221688, Int.ofNat 12716903111, Int.negSucc 12348584859, Int.ofNat 10261202757, Int.negSucc 6821895168,
    Int.ofNat 3340181522, Int.negSucc 966431377, Int.negSucc 70077263, Int.ofNat 248563670, Int.negSucc 138681678, Int.ofNat 37896348, Int.ofNat 3330828, Int.negSucc 8281225,
    Int.ofNat 5792171, Int.ofNat 3433939, Int.negSucc 12164721, Int.ofNat 20957616, Int.negSucc 26122900, Int.ofNat 24416680, Int.negSucc 18451570, Int.ofNat 4531552,
    Int.ofNat 11993009, Int.negSucc 26324022, Int.ofNat 33423258, Int.negSucc 25854805, Int.ofNat 5081650, Int.ofNat 19621804, Int.negSucc 38135641, Int.ofNat 34118320,
    Int.negSucc 5524858, Int.negSucc 25441855, Int.ofNat 40806237, Int.negSucc 23761489, Int.negSucc 17520341, Int.ofNat 35840396, Int.negSucc 15223874, Int.negSucc 11797617,
    Int.ofNat 17221311, Int.negSucc 5251628, Int.negSucc 4004957, Int.ofNat 4310581, Int.negSucc 1667357, Int.negSucc 136575, Int.ofNat 602005, Int.negSucc 440839,
    Int.ofNat 191723, Int.ofNat 1798, Int.negSucc 68165, Int.ofNat 46370, Int.negSucc 7542, Int.negSucc 9449, Int.ofNat 7427, Int.negSucc 1281,
    Int.negSucc 1565, Int.ofNat 1427, Int.negSucc 524, Int.negSucc 18, Int.ofNat 143, Int.negSucc 96, Int.ofNat 37, Int.negSucc 6,
    Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1561933595, Int.ofNat 3064732871, Int.negSucc 2980902145, Int.ofNat 2999034460, Int.negSucc 3041258434, Int.ofNat 2842917752, Int.negSucc 2237860178, Int.ofNat 1367473747,
    Int.negSucc 563932625, Int.ofNat 73059468, Int.ofNat 100410968, Int.negSucc 95545489, Int.ofNat 52081271, Int.negSucc 23742721, Int.ofNat 17101526, Int.negSucc 16845293,
    Int.ofNat 18474302, Int.negSucc 17829202, Int.ofNat 14473533, Int.negSucc 8806756, Int.negSucc 368027, Int.ofNat 9604007, Int.negSucc 18329144, Int.ofNat 22617388,
    Int.negSucc 20796088, Int.ofNat 11601732, Int.ofNat 2592666, Int.negSucc 18010718, Int.ofNat 26607833, Int.negSucc 23056881, Int.ofNat 8232549, Int.ofNat 14553310,
    Int.negSucc 28015283, Int.ofNat 23565188, Int.negSucc 4377505, Int.negSucc 20446786, Int.ofNat 25994235, Int.negSucc 7370113, Int.negSucc 11916701, Int.ofNat 14368813,
    Int.negSucc 3881197, Int.negSucc 3971003, Int.ofNat 4054741, Int.negSucc 1563725, Int.negSucc 149901, Int.ofNat 601993, Int.negSucc 447587, Int.ofNat 204023,
    Int.negSucc 5611, Int.negSucc 70206, Int.ofNat 52429, Int.negSucc 11014, Int.negSucc 9637, Int.ofNat 8869, Int.negSucc 2122, Int.negSucc 1523,
    Int.ofNat 1676, Int.negSucc 708, Int.ofNat 37, Int.ofNat 154, Int.negSucc 118, Int.ofNat 49, Int.negSucc 10, Int.negSucc 2,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 317052832, Int.negSucc 619722336, Int.ofNat 598696637, Int.negSucc 592395641, Int.ofNat 586267166, Int.negSucc 524661241, Int.ofNat 385533780, Int.negSucc 203062893,
    Int.ofNat 50764240, Int.ofNat 32365410, Int.negSucc 50260271, Int.ofNat 39486691, Int.negSucc 23926657, Int.ofNat 14743314, Int.negSucc 8962659, Int.ofNat 4207482,
    Int.ofNat 675595, Int.negSucc 6562273, Int.ofNat 11141896, Int.negSucc 15453614, Int.ofNat 16235614, Int.negSucc 14715603, Int.ofNat 8735941, Int.negSucc 494402,
    Int.negSucc 9113983, Int.ofNat 16750859, Int.negSucc 18965464, Int.ofNat 15042862, Int.negSucc 3212578, Int.negSucc 9518236, Int.ofNat 19535722, Int.negSucc 19670341,
    Int.ofNat 7428190, Int.ofNat 7507844, Int.negSucc 18738739, Int.ofNat 16155892, Int.negSucc 811337, Int.negSucc 11292329, Int.ofNat 11091609, Int.negSucc 2319766,
    Int.negSucc 3869401, Int.ofNat 3652102, Int.negSucc 1368463, Int.negSucc 187428, Int.ofNat 596826, Int.negSucc 440854, Int.ofNat 204026, Int.negSucc 8286,
    Int.negSucc 71076, Int.ofNat 56299, Int.negSucc 13712, Int.negSucc 9620, Int.ofNat 10051, Int.negSucc 2922, Int.negSucc 1429, Int.ofNat 1895,
    Int.negSucc 892, Int.ofNat 102, Int.ofNat 159, Int.negSucc 138, Int.ofNat 63, Int.negSucc 15, Int.negSucc 1, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p6 : List (List Int) := [
  [
    Int.negSucc 48412949, Int.ofNat 94941165, Int.negSucc 89895678, Int.ofNat 88664694, Int.negSucc 85346903, Int.ofNat 73697108, Int.negSucc 48316452, Int.ofNat 19176206,
    Int.ofNat 3158525, Int.negSucc 11388480, Int.ofNat 9163460, Int.negSucc 2850256, Int.negSucc 3381769, Int.ofNat 7218815, Int.negSucc 10563860, Int.ofNat 11591879,
    Int.negSucc 12713968, Int.ofNat 10945717, Int.negSucc 8778309, Int.ofNat 3879457, Int.ofNat 1361110, Int.negSucc 7220766, Int.ofNat 12060502, Int.negSucc 13843765,
    Int.ofNat 12974297, Int.negSucc 6925978, Int.negSucc 495616, Int.ofNat 9414763, Int.negSucc 14620026, Int.ofNat 13810488, Int.negSucc 7673192, Int.negSucc 3802800,
    Int.ofNat 11903001, Int.negSucc 13702973, Int.ofNat 7577164, Int.ofNat 3627058, Int.negSucc 9840887, Int.ofNat 7749872, Int.negSucc 819043, Int.negSucc 3661137,
    Int.ofNat 3135735, Int.negSucc 1104073, Int.negSucc 241868, Int.ofNat 584385, Int.negSucc 420610, Int.ofNat 191731, Int.negSucc 5613, Int.negSucc 71076,
    Int.ofNat 57627, Int.negSucc 15186, Int.negSucc 9534, Int.ofNat 10886, Int.negSucc 3584, Int.negSucc 1313, Int.ofNat 2072, Int.negSucc 1064,
    Int.ofNat 171, Int.ofNat 159, Int.negSucc 158, Int.ofNat 77, Int.negSucc 21, Int.negSucc 0, Int.ofNat 4, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9208235, Int.negSucc 18273314, Int.ofNat 17571043, Int.negSucc 17805199, Int.ofNat 17473189, Int.negSucc 16394731, Int.ofNat 12876377, Int.negSucc 9801669,
    Int.ofNat 7020860, Int.negSucc 7265662, Int.ofNat 7322726, Int.negSucc 8679650, Int.ofNat 7766041, Int.negSucc 7310064, Int.ofNat 4587476, Int.negSucc 2352863,
    Int.negSucc 1337079, Int.ofNat 4575051, Int.negSucc 7695023, Int.ofNat 10146370, Int.negSucc 10401768, Int.ofNat 9745787, Int.negSucc 5715357, Int.ofNat 1410996,
    Int.ofNat 4721534, Int.negSucc 9109250, Int.ofNat 11201338, Int.negSucc 10066992, Int.ofNat 4322497, Int.ofNat 1980235, Int.negSucc 8645527, Int.ofNat 10640919,
    Int.negSucc 7422043, Int.ofNat 1215568, Int.ofNat 5727234, Int.negSucc 7731761, Int.ofNat 4685749, Int.ofNat 411671, Int.negSucc 3322297, Int.ofNat 2547656,
    Int.negSucc 800922, Int.negSucc 302166, Int.ofNat 561201, Int.negSucc 386955, Int.ofNat 168478, Int.ofNat 1809, Int.negSucc 70208, Int.ofNat 56299,
    Int.negSucc 15186, Int.negSucc 9491, Int.ofNat 11317, Int.negSucc 4020, Int.negSucc 1209, Int.ofNat 2200, Int.negSucc 1208, Int.ofNat 236,
    Int.ofNat 156, Int.negSucc 175, Int.ofNat 91, Int.negSucc 27, Int.ofNat 1, Int.ofNat 4, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3836808, Int.ofNat 6868074, Int.negSucc 7381433, Int.ofNat 6426815, Int.negSucc 6772221, Int.ofNat 5368750, Int.negSucc 4988799, Int.ofNat 3020331,
    Int.negSucc 2342605, Int.ofNat 478310, Int.ofNat 378031, Int.negSucc 2305075, Int.ofNat 3707051, Int.negSucc 5508879, Int.ofNat 7019571, Int.negSucc 7814237,
    Int.ofNat 8509834, Int.negSucc 7381006, Int.ofNat 6381783, Int.negSucc 3092953, Int.ofNat 374171, Int.ofNat 3720093, Int.negSucc 6505454, Int.ofNat 8396218,
    Int.negSucc 8503630, Int.ofNat 5775495, Int.negSucc 2297791, Int.negSucc 3070198, Int.ofNat 6464792, Int.negSucc 8102650, Int.ofNat 6472969, Int.negSucc 1869788,
    Int.negSucc 2530180, Int.ofNat 5821415, Int.negSucc 5317996, Int.ofNat 2168881, Int.ofNat 1243096, Int.negSucc 2855405, Int.ofNat 1935234, Int.negSucc 493258,
    Int.negSucc 355298, Int.ofNat 523831, Int.negSucc 340788, Int.ofNat 136862, Int.ofNat 12332, Int.negSucc 68171, Int.ofNat 52430, Int.negSucc 13712,
    Int.negSucc 9534, Int.ofNat 11317, Int.negSucc 4173, Int.negSucc 1149, Int.ofNat 2277, Int.negSucc 1312, Int.ofNat 290, Int.ofNat 151,
    Int.negSucc 188, Int.ofNat 103, Int.negSucc 33, Int.ofNat 2, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1749182, Int.ofNat 3295015, Int.negSucc 3705597, Int.ofNat 3727580, Int.negSucc 4258741, Int.ofNat 4542191, Int.negSucc 5133934, Int.ofNat 5630530,
    Int.negSucc 6024899, Int.ofNat 6513574, Int.negSucc 6416597, Int.ofNat 6676540, Int.negSucc 5818047, Int.ofNat 5536106, Int.negSucc 3705400, Int.ofNat 2637264,
    Int.negSucc 21237, Int.negSucc 1655154, Int.ofNat 4179835, Int.negSucc 5631807, Int.ofNat 6606831, Int.negSucc 6610364, Int.ofNat 4907874, Int.negSucc 2923571,
    Int.negSucc 725794, Int.ofNat 3299138, Int.negSucc 5792545, Int.ofNat 6152315, Int.negSucc 4654339, Int.ofNat 1989237, Int.ofNat 1742635, Int.negSucc 3882005,
    Int.ofNat 4591975, Int.negSucc 3009061, Int.ofNat 353798, Int.ofNat 1640769, Int.negSucc 2292954, Int.ofNat 1346844, Int.negSucc 214282, Int.negSucc 388941,
    Int.ofNat 470434, Int.negSucc 284472, Int.ofNat 100525, Int.ofNat 23649, Int.negSucc 64515, Int.ofNat 46363, Int.negSucc 11013, Int.negSucc 9620,
    Int.ofNat 10886, Int.negSucc 4020, Int.negSucc 1149, Int.ofNat 2303, Int.negSucc 1366, Int.ofNat 325, Int.ofNat 147, Int.negSucc 198,
    Int.ofNat 113, Int.negSucc 38, Int.ofNat 4, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2593473, Int.negSucc 4776959, Int.ofNat 5098661, Int.negSucc 4563359, Int.ofNat 4786489, Int.negSucc 4060400, Int.ofNat 4139092, Int.negSucc 3139756,
    Int.ofNat 2983958, Int.negSucc 1651244, Int.ofNat 1187237, Int.ofNat 420651, Int.negSucc 1173282, Int.ofNat 2800902, Int.negSucc 3644817, Int.ofNat 4788655,
    Int.negSucc 5301594, Int.ofNat 5320047, Int.negSucc 4998792, Int.ofNat 3508489, Int.negSucc 2182360, Int.negSucc 357361, Int.ofNat 2046451, Int.negSucc 4092265,
    Int.ofNat 4770932, Int.negSucc 4583727, Int.ofNat 3352937, Int.negSucc 942219, Int.negSucc 1093742, Int.ofNat 3139326, Int.negSucc 3512503, Int.ofNat 2817440,
    Int.negSucc 1150083, Int.negSucc 729796, Int.ofNat 1651341, Int.negSucc 1689514, Int.ofNat 825434, Int.ofNat 9240, Int.negSucc 394555, Int.ofNat 402076,
    Int.negSucc 222114, Int.ofNat 63697, Int.ofNat 33359, Int.negSucc 58883, Int.ofNat 38658, Int.negSucc 7536, Int.negSucc 9638, Int.ofNat 10052,
    Int.negSucc 3584, Int.negSucc 1209, Int.ofNat 2277, Int.negSucc 1366, Int.ofNat 337, Int.ofNat 144, Int.negSucc 205, Int.ofNat 120,
    Int.negSucc 43, Int.ofNat 5, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 845049, Int.negSucc 1354646, Int.ofNat 1839842, Int.negSucc 1669400, Int.ofNat 2273037, Int.negSucc 2267796, Int.ofNat 2927434, Int.negSucc 3062867,
    Int.ofNat 3666356, Int.negSucc 3873401, Int.ofNat 4240958, Int.negSucc 4386472, Int.ofNat 4285135, Int.negSucc 4185146, Int.ofNat 3409051, Int.negSucc 2904209,
    Int.ofNat 1437123, Int.negSucc 542578, Int.negSucc 1247700, Int.ofNat 2191226, Int.negSucc 3507965, Int.ofNat 3878013, Int.negSucc 3854100, Int.ofNat 3180267,
    Int.negSucc 1662609, Int.ofNat 283355, Int.ofNat 1589548, Int.negSucc 2438916, Int.ofNat 2951025, Int.negSucc 2338709, Int.ofNat 1162691, Int.ofNat 91665,
    Int.negSucc 1194270, Int.ofNat 1403014, Int.negSucc 1121454, Int.ofNat 408998, Int.ofNat 159404, Int.negSucc 369161, Int.ofNat 323041, Int.negSucc 159178,
    Int.ofNat 30514, Int.ofNat 39537, Int.negSucc 51241, Int.ofNat 30058, Int.negSucc 3832, Int.negSucc 9446, Int.ofNat 8868, Int.negSucc 2922,
    Int.negSucc 1313, Int.ofNat 2200, Int.negSucc 1312, Int.ofNat 325, Int.ofNat 144, Int.negSucc 207, Int.ofNat 124, Int.negSucc 45,
    Int.ofNat 6, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1706702, Int.ofNat 3354362, Int.negSucc 3403031, Int.ofNat 3302477, Int.negSucc 3344356, Int.ofNat 3145698, Int.negSucc 3156866, Int.ofNat 2785669,
    Int.negSucc 2719694, Int.ofNat 2103599, Int.negSucc 1907270, Int.ofNat 1015958, Int.negSucc 663828, Int.negSucc 430598, Int.ofNat 885010, Int.negSucc 1951953,
    Int.ofNat 2335744, Int.negSucc 2994762, Int.ofNat 3045637, Int.negSucc 2917970, Int.ofNat 2444175, Int.negSucc 1457534, Int.ofNat 588409, Int.ofNat 753160,
    Int.negSucc 1463268, Int.ofNat 2232173, Int.negSucc 2162530, Int.ofNat 1778485, Int.negSucc 961938, Int.negSucc 46461, Int.ofNat 723125, Int.negSucc 1175884,
    Int.ofNat 1006395, Int.negSucc 618732, Int.ofNat 106131, Int.ofNat 240937, Int.negSucc 318000, Int.ofNat 241324, Int.negSucc 101529, Int.ofNat 4315,
    Int.ofNat 41174, Int.negSucc 41999, Int.ofNat 21397, Int.negSucc 449, Int.negSucc 8926, Int.ofNat 7422, Int.negSucc 2121, Int.negSucc 1429,
    Int.ofNat 2072, Int.negSucc 1208, Int.ofNat 290, Int.ofNat 147, Int.negSucc 205, Int.ofNat 124, Int.negSucc 46, Int.ofNat 7,
    Int.ofNat 4, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 179732, Int.ofNat 194601, Int.negSucc 443075, Int.ofNat 365034, Int.negSucc 690122, Int.ofNat 699291, Int.negSucc 1082995, Int.ofNat 1171387,
    Int.negSucc 1572642, Int.ofNat 1713036, Int.negSucc 2055426, Int.ofNat 2189829, Int.negSucc 2359247, Int.ofNat 2397327, Int.negSucc 2266021, Int.ofNat 2109848,
    Int.negSucc 1601470, Int.ofNat 1207655, Int.negSucc 393913, Int.negSucc 145562, Int.ofNat 978659, Int.negSucc 1408533, Int.ofNat 1836075, Int.negSucc 1860446,
    Int.ofNat 1600486, Int.negSucc 1155733, Int.ofNat 400440, Int.ofNat 161609, Int.negSucc 773201, Int.ofNat 940868, Int.negSucc 924066, Int.ofNat 619269,
    Int.negSucc 218197, Int.negSucc 80254, Int.ofNat 275600, Int.negSucc 251285, Int.ofNat 168725, Int.negSucc 53864, Int.negSucc 12703, Int.ofNat 38411,
    Int.negSucc 31947, Int.ofNat 13489, Int.ofNat 2181, Int.negSucc 8023, Int.ofNat 5828, Int.negSucc 1280, Int.negSucc 1523, Int.ofNat 1895,
    Int.negSucc 1064, Int.ofNat 236, Int.ofNat 151, Int.negSucc 198, Int.ofNat 120, Int.negSucc 45, Int.ofNat 7, Int.ofNat 4,
    Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p7 : List (List Int) := [
  [
    Int.ofNat 654651, Int.negSucc 1318731, Int.ofNat 1337273, Int.negSucc 1359467, Int.ofNat 1410814, Int.negSucc 1420175, Int.ofNat 1497327, Int.negSucc 1457683,
    Int.ofNat 1539602, Int.negSucc 1407152, Int.ofNat 1458901, Int.negSucc 1193012, Int.ofNat 1173393, Int.negSucc 759155, Int.ofNat 640517, Int.negSucc 120442,
    Int.negSucc 81638, Int.ofNat 583934, Int.negSucc 789034, Int.ofNat 1087198, Int.negSucc 1169954, Int.ofNat 1106407, Int.negSucc 980724, Int.ofNat 568688,
    Int.negSucc 295573, Int.negSucc 208284, Int.ofNat 413423, Int.negSucc 657078, Int.ofNat 610693, Int.negSucc 474187, Int.ofNat 254046, Int.ofNat 8314,
    Int.negSucc 135019, Int.ofNat 220460, Int.negSucc 161765, Int.ofNat 95861, Int.negSucc 15969, Int.negSucc 22227, Int.ofNat 32480, Int.negSucc 22190,
    Int.ofNat 6990, Int.ofNat 3812, Int.negSucc 6772, Int.ofNat 4217, Int.negSucc 498, Int.negSucc 1562, Int.ofNat 1676, Int.negSucc 892,
    Int.ofNat 171, Int.ofNat 156, Int.negSucc 188, Int.ofNat 113, Int.negSucc 43, Int.ofNat 6, Int.ofNat 4, Int.negSucc 5,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 116884, Int.ofNat 270588, Int.negSucc 217296, Int.ofNat 233884, Int.negSucc 166392, Int.ofNat 157349, Int.negSucc 77851, Int.ofNat 37534,
    Int.ofNat 49355, Int.negSucc 123457, Int.ofNat 207466, Int.negSucc 309469, Int.ofNat 371937, Int.negSucc 482075, Int.ofNat 496562, Int.negSucc 579850,
    Int.ofNat 520150, Int.negSucc 535605, Int.ofNat 393519, Int.negSucc 317515, Int.ofNat 124653, Int.ofNat 20204, Int.negSucc 185890, Int.ofNat 323007,
    Int.negSucc 370972, Int.ofNat 412093, Int.negSucc 312273, Int.ofNat 237314, Int.negSucc 71599, Int.negSucc 35527, Int.ofNat 129490, Int.negSucc 164041,
    Int.ofNat 135389, Int.negSucc 95433, Int.ofNat 27928, Int.ofNat 5701, Int.negSucc 28063, Int.ofNat 24210, Int.negSucc 14063, Int.ofNat 2192,
    Int.ofNat 4400, Int.negSucc 5290, Int.ofNat 2719, Int.ofNat 147, Int.negSucc 1527, Int.ofNat 1425, Int.negSucc 707, Int.ofNat 102,
    Int.ofNat 159, Int.negSucc 175, Int.ofNat 103, Int.negSucc 38, Int.ofNat 5, Int.ofNat 4, Int.negSucc 5, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 74314, Int.ofNat 140595, Int.negSucc 164530, Int.ofNat 169693, Int.negSucc 210830, Int.ofNat 225056, Int.negSucc 282279, Int.ofNat 299164,
    Int.negSucc 367037, Int.ofNat 376834, Int.negSucc 443550, Int.ofNat 433032, Int.negSucc 479943, Int.ofNat 434941, Int.negSucc 440273, Int.ofNat 352499,
    Int.negSucc 301313, Int.ofNat 178770, Int.negSucc 77314, Int.negSucc 47628, Int.ofNat 162532, Int.negSucc 238899, Int.ofNat 310405, Int.negSucc 296988,
    Int.ofNat 285203, Int.negSucc 190187, Int.ofNat 112836, Int.negSucc 5025, Int.negSucc 66937, Int.ofNat 109672, Int.negSucc 119765, Int.ofNat 88087,
    Int.negSucc 54552, Int.ofNat 10725, Int.ofNat 10262, Int.negSucc 20373, Int.ofNat 15295, Int.negSucc 6871, Int.negSucc 775, Int.ofNat 4180,
    Int.negSucc 3747, Int.ofNat 1447, Int.ofNat 607, Int.negSucc 1413, Int.ofNat 1156, Int.negSucc 524, Int.ofNat 37, Int.ofNat 159,
    Int.negSucc 158, Int.ofNat 91, Int.negSucc 33, Int.ofNat 4, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 46982, Int.negSucc 97187, Int.ofNat 99987, Int.negSucc 106991, Int.ofNat 117232, Int.negSucc 124889, Int.ofNat 142849, Int.negSucc 146888,
    Int.ofNat 171031, Int.negSucc 165950, Int.ofNat 192184, Int.negSucc 171907, Int.ofNat 193446, Int.negSucc 153396, Int.ofNat 162216, Int.negSucc 103017,
    Int.ofNat 93567, Int.negSucc 25166, Int.negSucc 604, Int.ofNat 57910, Int.negSucc 87896, Int.ofNat 110280, Int.negSucc 127054, Int.ofNat 102883,
    Int.negSucc 96829, Int.ofNat 41727, Int.negSucc 22357, Int.negSucc 25173, Int.ofNat 36055, Int.negSucc 45915, Int.ofNat 38843, Int.negSucc 19241,
    Int.ofNat 8747, Int.ofNat 7791, Int.negSucc 6609, Int.ofNat 7096, Int.negSucc 615, Int.negSucc 2173, Int.ofNat 3526, Int.negSucc 2305,
    Int.ofNat 480, Int.ofNat 866, Int.negSucc 1231, Int.ofNat 888, Int.negSucc 355, Int.negSucc 17, Int.ofNat 153, Int.negSucc 138,
    Int.ofNat 77, Int.negSucc 27, Int.ofNat 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10810, Int.ofNat 24024, Int.negSucc 22787, Int.ofNat 25541, Int.negSucc 26092, Int.ofNat 28164, Int.negSucc 30885, Int.ofNat 30990,
    Int.negSucc 35898, Int.ofNat 32565, Int.negSucc 39134, Int.ofNat 31004, Int.negSucc 38073, Int.ofNat 24551, Int.negSucc 30505, Int.ofNat 12697,
    Int.negSucc 16063, Int.negSucc 2452, Int.ofNat 2140, Int.negSucc 15659, Int.ofNat 17364, Int.negSucc 20451, Int.ofNat 22314, Int.negSucc 13850,
    Int.ofNat 14996, Int.negSucc 824, Int.ofNat 2401, Int.ofNat 7704, Int.negSucc 4454, Int.ofNat 5280, Int.negSucc 2229, Int.negSucc 1825,
    Int.ofNat 1098, Int.negSucc 2847, Int.negSucc 852, Int.ofNat 1447, Int.negSucc 3153, Int.ofNat 2351, Int.negSucc 1211, Int.negSucc 187,
    Int.ofNat 939, Int.negSucc 1004, Int.ofNat 638, Int.negSucc 210, Int.negSucc 58, Int.ofNat 143, Int.negSucc 117, Int.ofNat 63,
    Int.negSucc 21, Int.ofNat 1, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1072, Int.ofNat 1365, Int.negSucc 2056, Int.ofNat 1361, Int.negSucc 1780, Int.ofNat 1339, Int.negSucc 1292, Int.ofNat 1272,
    Int.negSucc 567, Int.ofNat 1112, Int.ofNat 393, Int.ofNat 794, Int.ofNat 1531, Int.ofNat 250, Int.ofNat 2694, Int.negSucc 556,
    Int.ofNat 3625, Int.negSucc 1554, Int.ofNat 3979, Int.negSucc 2458, Int.ofNat 3405, Int.negSucc 2734, Int.ofNat 1709, Int.negSucc 1805,
    Int.negSucc 868, Int.ofNat 383, Int.negSucc 3371, Int.ofNat 2739, Int.negSucc 4241, Int.ofNat 3306, Int.negSucc 2420, Int.ofNat 1149,
    Int.ofNat 976, Int.negSucc 1759, Int.ofNat 2813, Int.negSucc 2220, Int.ofNat 1509, Int.negSucc 293, Int.negSucc 519, Int.ofNat 880,
    Int.negSucc 760, Int.ofNat 420, Int.negSucc 97, Int.negSucc 84, Int.ofNat 127, Int.negSucc 96, Int.ofNat 49, Int.negSucc 15,
    Int.negSucc 0, Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1350, Int.negSucc 2512, Int.ofNat 2605, Int.negSucc 2333, Int.ofNat 2297, Int.negSucc 1942, Int.ofNat 1729, Int.negSucc 1284,
    Int.ofNat 844, Int.negSucc 314, Int.negSucc 374, Int.ofNat 946, Int.negSucc 1836, Int.ofNat 2343, Int.negSucc 3268, Int.ofNat 3526,
    Int.negSucc 4193, Int.ofNat 3979, Int.negSucc 4038, Int.ofNat 3210, Int.negSucc 2455, Int.ofNat 1137, Int.ofNat 240, Int.negSucc 1538,
    Int.ofNat 2844, Int.negSucc 3376, Int.ofNat 3747, Int.negSucc 3069, Int.ofNat 2206, Int.negSucc 752, Int.negSucc 579, Int.ofNat 1622,
    Int.negSucc 2179, Int.ofNat 1994, Int.negSucc 1431, Int.ofNat 536, Int.ofNat 195, Int.negSucc 656, Int.ofNat 722, Int.negSucc 530,
    Int.ofNat 244, Int.negSucc 17, Int.negSucc 94, Int.ofNat 109, Int.negSucc 76, Int.ofNat 37, Int.negSucc 10, Int.negSucc 1,
    Int.ofNat 4, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 323, Int.negSucc 680, Int.ofNat 766, Int.negSucc 921, Int.ofNat 1120, Int.negSucc 1390, Int.ofNat 1684, Int.negSucc 2044,
    Int.ofNat 2391, Int.negSucc 2782, Int.ofNat 3102, Int.negSucc 3420, Int.ofNat 3585, Int.negSucc 3679, Int.ofNat 3540, Int.negSucc 3257,
    Int.ofNat 2700, Int.negSucc 1973, Int.ofNat 1033, Int.ofNat 1, Int.negSucc 1051, Int.ofNat 2003, Int.negSucc 2684, Int.ofNat 3040,
    Int.negSucc 2928, Int.ofNat 2418, Int.negSucc 1531, Int.ofNat 476, Int.ofNat 556, Int.negSucc 1350, Int.ofNat 1734, Int.negSucc 1681,
    Int.ofNat 1243, Int.negSucc 613, Int.negSucc 7, Int.ofNat 439, Int.negSucc 604, Int.ofNat 533, Int.negSucc 330, Int.ofNat 115,
    Int.ofNat 33, Int.negSucc 93, Int.ofNat 88, Int.negSucc 57, Int.ofNat 26, Int.negSucc 6, Int.negSucc 1, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p8 : List (List Int) := [
  [
    Int.negSucc 792, Int.ofNat 1579, Int.negSucc 1632, Int.ofNat 1669, Int.negSucc 1761, Int.ofNat 1824, Int.negSucc 1933, Int.ofNat 1991,
    Int.negSucc 2078, Int.ofNat 2082, Int.negSucc 2088, Int.ofNat 1976, Int.negSucc 1836, Int.ofNat 1554, Int.negSucc 1221, Int.ofNat 756,
    Int.negSucc 251, Int.negSucc 316, Int.ofNat 862, Int.negSucc 1342, Int.ofNat 1696, Int.negSucc 1841, Int.ofNat 1780, Int.negSucc 1451,
    Int.ofNat 952, Int.negSucc 302, Int.negSucc 329, Int.ofNat 861, Int.negSucc 1161, Int.ofNat 1187, Int.negSucc 958, Int.ofNat 549,
    Int.negSucc 107, Int.negSucc 258, Int.ofNat 448, Int.negSucc 462, Int.ofNat 342, Int.negSucc 174, Int.ofNat 28, Int.ofNat 58,
    Int.negSucc 83, Int.ofNat 68, Int.negSucc 41, Int.ofNat 17, Int.negSucc 3, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 376, Int.negSucc 742, Int.ofNat 734, Int.negSucc 701, Int.ofNat 676, Int.negSucc 611, Int.ofNat 562, Int.negSucc 455,
    Int.ofNat 375, Int.negSucc 217, Int.ofNat 103, Int.ofNat 103, Int.negSucc 243, Int.ofNat 475, Int.negSucc 613, Int.ofNat 817,
    Int.negSucc 900, Int.ofNat 998, Int.negSucc 966, Int.ofNat 886, Int.negSucc 703, Int.ofNat 437, Int.negSucc 144, Int.negSucc 205,
    Int.ofNat 470, Int.negSucc 711, Int.ofNat 780, Int.negSucc 756, Int.ofNat 577, Int.negSucc 326, Int.ofNat 50, Int.ofNat 193,
    Int.negSucc 330, Int.ofNat 370, Int.negSucc 301, Int.ofNat 188, Int.negSucc 65, Int.negSucc 21, Int.ofNat 64, Int.negSucc 68,
    Int.ofNat 50, Int.negSucc 27, Int.ofNat 10, Int.negSucc 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 35, Int.negSucc 76, Int.ofNat 103, Int.negSucc 143, Int.ofNat 200, Int.negSucc 274, Int.ofNat 357, Int.negSucc 460,
    Int.ofNat 558, Int.negSucc 677, Int.ofNat 768, Int.negSucc 877, Int.ofNat 929, Int.negSucc 988, Int.ofNat 962, Int.negSucc 928,
    Int.ofNat 794, Int.negSucc 641, Int.ofNat 405, Int.negSucc 158, Int.negSucc 115, Int.ofNat 368, Int.negSucc 564, Int.ofNat 698,
    Int.negSucc 710, Int.ofNat 647, Int.negSucc 471, Int.ofNat 263, Int.negSucc 30, Int.negSucc 158, Int.ofNat 277, Int.negSucc 316,
    Int.ofNat 272, Int.negSucc 189, Int.ofNat 87, Int.negSucc 7, Int.negSucc 42, Int.ofNat 58, Int.negSucc 51, Int.ofNat 34,
    Int.negSucc 17, Int.ofNat 5, Int.ofNat 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 151, Int.ofNat 304, Int.negSucc 322, Int.ofNat 342, Int.negSucc 378, Int.ofNat 414, Int.negSucc 461, Int.ofNat 505,
    Int.negSucc 554, Int.ofNat 593, Int.negSucc 627, Int.ofNat 640, Int.negSucc 637, Int.ofNat 603, Int.negSucc 542, Int.ofNat 446,
    Int.negSucc 320, Int.ofNat 169, Int.negSucc 2, Int.negSucc 161, Int.ofNat 309, Int.negSucc 416, Int.ofNat 472, Int.negSucc 462,
    Int.ofNat 391, Int.negSucc 268, Int.ofNat 118, Int.ofNat 29, Int.negSucc 145, Int.ofNat 210, Int.negSucc 217, Int.ofNat 175,
    Int.negSucc 108, Int.ofNat 38, Int.ofNat 13, Int.negSucc 40, Int.ofNat 45, Int.negSucc 35, Int.ofNat 22, Int.negSucc 10,
    Int.ofNat 2, Int.ofNat 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 99, Int.negSucc 197, Int.ofNat 202, Int.negSucc 206, Int.ofNat 214, Int.negSucc 219, Int.ofNat 229, Int.negSucc 231,
    Int.ofNat 238, Int.negSucc 231, Int.ofNat 230, Int.negSucc 208, Int.ofNat 192, Int.negSucc 150, Int.ofNat 114, Int.negSucc 54,
    Int.ofNat 3, Int.ofNat 61, Int.negSucc 113, Int.ofNat 161, Int.negSucc 189, Int.ofNat 195, Int.negSucc 181, Int.ofNat 136,
    Int.negSucc 84, Int.ofNat 13, Int.ofNat 43, Int.negSucc 92, Int.ofNat 111, Int.negSucc 107, Int.ofNat 82, Int.negSucc 43,
    Int.ofNat 8, Int.ofNat 19, Int.negSucc 30, Int.ofNat 30, Int.negSucc 22, Int.ofNat 12, Int.negSucc 4, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 30, Int.ofNat 59, Int.negSucc 57, Int.ofNat 54, Int.negSucc 50, Int.ofNat 42, Int.negSucc 36, Int.ofNat 24,
    Int.negSucc 14, Int.negSucc 2, Int.ofNat 13, Int.negSucc 34, Int.ofNat 45, Int.negSucc 67, Int.ofNat 76, Int.negSucc 93,
    Int.ofNat 94, Int.negSucc 99, Int.ofNat 88, Int.negSucc 76, Int.ofNat 54, Int.negSucc 27, Int.ofNat 0, Int.ofNat 30,
    Int.negSucc 49, Int.ofNat 67, Int.negSucc 67, Int.ofNat 62, Int.negSucc 44, Int.ofNat 24, Int.negSucc 3, Int.negSucc 13,
    Int.ofNat 21, Int.negSucc 24, Int.ofNat 19, Int.negSucc 13, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3, Int.ofNat 7, Int.negSucc 10, Int.ofNat 14, Int.negSucc 20, Int.ofNat 28, Int.negSucc 37, Int.ofNat 47,
    Int.negSucc 58, Int.ofNat 70, Int.negSucc 80, Int.ofNat 91, Int.negSucc 96, Int.ofNat 102, Int.negSucc 99, Int.ofNat 96,
    Int.negSucc 82, Int.ofNat 67, Int.negSucc 43, Int.ofNat 19, Int.ofNat 7, Int.negSucc 32, Int.ofNat 51, Int.negSucc 64,
    Int.ofNat 65, Int.negSucc 60, Int.ofNat 44, Int.negSucc 27, Int.ofNat 7, Int.ofNat 7, Int.negSucc 17, Int.ofNat 21,
    Int.negSucc 19, Int.ofNat 14, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10, Int.negSucc 20, Int.ofNat 22, Int.negSucc 25, Int.ofNat 29, Int.negSucc 34, Int.ofNat 40, Int.negSucc 46,
    Int.ofNat 52, Int.negSucc 58, Int.ofNat 64, Int.negSucc 68, Int.ofNat 70, Int.negSucc 69, Int.ofNat 65, Int.negSucc 58,
    Int.ofNat 47, Int.negSucc 32, Int.ofNat 15, Int.ofNat 1, Int.negSucc 18, Int.ofNat 33, Int.negSucc 42, Int.ofNat 45,
    Int.negSucc 42, Int.ofNat 34, Int.negSucc 21, Int.ofNat 8, Int.ofNat 3, Int.negSucc 11, Int.ofNat 15, Int.negSucc 14,
    Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc2_p9 : List (List Int) := [
  [
    Int.negSucc 7, Int.ofNat 14, Int.negSucc 15, Int.ofNat 16, Int.negSucc 18, Int.ofNat 21, Int.negSucc 23, Int.ofNat 26,
    Int.negSucc 29, Int.ofNat 32, Int.negSucc 34, Int.ofNat 35, Int.negSucc 36, Int.ofNat 34, Int.negSucc 32, Int.ofNat 27,
    Int.negSucc 21, Int.ofNat 12, Int.negSucc 4, Int.negSucc 4, Int.ofNat 13, Int.negSucc 19, Int.ofNat 23, Int.negSucc 23,
    Int.ofNat 20, Int.negSucc 15, Int.ofNat 8, Int.negSucc 1, Int.negSucc 3, Int.ofNat 7, Int.negSucc 8, Int.ofNat 6,
    Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3, Int.negSucc 7, Int.ofNat 7, Int.negSucc 8, Int.ofNat 8, Int.negSucc 9, Int.ofNat 10, Int.negSucc 11,
    Int.ofNat 13, Int.negSucc 14, Int.ofNat 15, Int.negSucc 15, Int.ofNat 15, Int.negSucc 14, Int.ofNat 13, Int.negSucc 10,
    Int.ofNat 8, Int.negSucc 4, Int.ofNat 0, Int.ofNat 3, Int.negSucc 6, Int.ofNat 8, Int.negSucc 9, Int.ofNat 9,
    Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 4, Int.ofNat 4,
    Int.negSucc 4, Int.ofNat 5, Int.negSucc 5, Int.ofNat 5, Int.negSucc 5, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_bxc2_M : List (List Int) := st_LL_bxc2_p0 ++ st_LL_bxc2_p1 ++ st_LL_bxc2_p2 ++ st_LL_bxc2_p3 ++ st_LL_bxc2_p4 ++ st_LL_bxc2_p5 ++ st_LL_bxc2_p6 ++ st_LL_bxc2_p7 ++ st_LL_bxc2_p8 ++ st_LL_bxc2_p9
def st_LL_bxc2 : List (List Int) × Nat := (st_LL_bxc2_M, 62412795476)
private theorem cert_LL_bxc2_s0 :
    bsCheckConv80Slice (bsPrepBCx true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 0 (st_LL_bxc2).1 1644 = true := by decide +kernel
private theorem cert_LL_bxc2_s1 :
    bsCheckConv80Slice (bsPrepBCx true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 16 (st_LL_bxc2).1 728 = true := by decide +kernel
private theorem cert_LL_bxc2_s2 :
    bsCheckConv80Slice (bsPrepBCx true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 32 (st_LL_bxc2).1 712 = true := by decide +kernel
private theorem cert_LL_bxc2_s3 :
    bsCheckConv80Slice (bsPrepBCx true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 48 (st_LL_bxc2).1 701 = true := by decide +kernel
private theorem cert_LL_bxc2_s4 :
    bsCheckConv80Slice (bsPrepBCx true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) 64 (st_LL_bxc2).1 711 = true := by decide +kernel
private theorem cert_LL_bxc2_sj :
    bsCheckConv80Join (bsPrepBCx true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs) st_LL_bxc2 1644 728 712 701 711 = true := by decide +kernel

theorem cert_LL_bxc2 :
    bTube2DEq (fStageBCxChunk true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_bxc2 = true :=
  cert_fStageBCxChunk_split5 true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs st_LL_bxc2
    1644 728 712 701 711 cert_LL_bxc2_s0 cert_LL_bxc2_s1 cert_LL_bxc2_s2 cert_LL_bxc2_s3 cert_LL_bxc2_s4 cert_LL_bxc2_sj

end TruthMines.UnconditionalPrimeGaps

import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_C2b2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_ccc7_M : List (List Int) := []
private def st_LHA_ccc7 : List (List Int) × Nat := ([], 0)
private theorem cert_LHA_ccc7 :
    bTube2DEq (fStageC2Chunk false 28 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_ccc7 = true := by decide +kernel
private def st_LHA_cc1_p0 : List (List Int) := [
  [
    Int.ofNat 358335609100, Int.negSucc 665875701806, Int.ofNat 529067943178, Int.negSucc 346571408413, Int.ofNat 167362328755, Int.negSucc 30997744293, Int.negSucc 44377448920, Int.ofNat 63622948370,
    Int.negSucc 46937816025, Int.ofNat 18148695280, Int.ofNat 5064365737, Int.negSucc 15358860856, Int.ofNat 14249948345, Int.negSucc 7532344688, Int.ofNat 775244999, Int.ofNat 3094976466,
    Int.negSucc 3883512540, Int.ofNat 2875578530, Int.negSucc 1479363121, Int.ofNat 492509947, Int.negSucc 57356297, Int.negSucc 27991722, Int.negSucc 1634505, Int.ofNat 22208265,
    Int.negSucc 13269886, Int.negSucc 3585873, Int.ofNat 11558785, Int.negSucc 9227514, Int.ofNat 3248442, Int.ofNat 1169185, Int.negSucc 2736694, Int.ofNat 2361734,
    Int.negSucc 1451987, Int.ofNat 458657, Int.ofNat 196403, Int.negSucc 605049, Int.ofNat 708191, Int.negSucc 527988, Int.ofNat 314082, Int.ofNat 101982,
    Int.negSucc 430328, Int.ofNat 645871, Int.negSucc 515958, Int.negSucc 199234, Int.ofNat 798129, Int.negSucc 880101, Int.ofNat 57214, Int.ofNat 1106453,
    Int.negSucc 1036276, Int.negSucc 188419, Int.ofNat 1345323, Int.negSucc 839974, Int.negSucc 970869, Int.ofNat 1618519, Int.ofNat 592723, Int.negSucc 2235889,
    Int.negSucc 1162842, Int.ofNat 1828597, Int.ofNat 1940813, Int.negSucc 260760, Int.negSucc 1466482, Int.negSucc 859674, Int.ofNat 194639, Int.ofNat 644271,
    Int.ofNat 438528, Int.ofNat 31032, Int.negSucc 193344, Int.negSucc 195916, Int.negSucc 99725, Int.ofNat 1564, Int.ofNat 45407, Int.ofNat 39347,
    Int.ofNat 22692, Int.ofNat 6810, Int.negSucc 530, Int.negSucc 1711, Int.negSucc 1665, Int.negSucc 714, Int.negSucc 365, Int.negSucc 104
],
  [
    Int.ofNat 295230933832, Int.negSucc 557342010660, Int.ofNat 466560373823, Int.negSucc 340765871369, Int.ofNat 208771340264, Int.negSucc 96205333995, Int.ofNat 18456676204, Int.ofNat 21712558149,
    Int.negSucc 31793473124, Int.ofNat 24270806745, Int.negSucc 11154426440, Int.ofNat 415256988, Int.ofNat 4900738941, Int.negSucc 5451168144, Int.ofNat 3517973265, Int.negSucc 1247409089,
    Int.negSucc 208296857, Int.ofNat 686300383, Int.negSucc 561172526, Int.ofNat 272619590, Int.negSucc 73285901, Int.ofNat 8359835, Int.negSucc 15495354, Int.ofNat 27902768,
    Int.negSucc 19141265, Int.negSucc 1577132, Int.ofNat 16995713, Int.negSucc 18484985, Int.ofNat 10019643, Int.ofNat 9441, Int.negSucc 5640946, Int.ofNat 5769235,
    Int.negSucc 3245925, Int.ofNat 542803, Int.ofNat 552094, Int.negSucc 637157, Int.ofNat 550564, Int.negSucc 727310, Int.ofNat 1195142, Int.negSucc 790692,
    Int.negSucc 266709, Int.ofNat 1520993, Int.negSucc 1791808, Int.ofNat 205525, Int.ofNat 1590209, Int.negSucc 2212361, Int.ofNat 553490, Int.ofNat 2132282,
    Int.negSucc 2313603, Int.negSucc 115498, Int.ofNat 2638566, Int.negSucc 1809529, Int.negSucc 1813776, Int.ofNat 3237579, Int.ofNat 1100974, Int.negSucc 4450564,
    Int.negSucc 2279601, Int.ofNat 3658611, Int.ofNat 3863693, Int.negSucc 529967, Int.negSucc 2945433, Int.negSucc 1720279, Int.ofNat 416283, Int.ofNat 1292684,
    Int.ofNat 859455, Int.ofNat 64848, Int.negSucc 385560, Int.negSucc 398308, Int.negSucc 193661, Int.ofNat 4477, Int.ofNat 88470, Int.ofNat 80853,
    Int.ofNat 44142, Int.ofNat 13457, Int.negSucc 704, Int.negSucc 3838, Int.negSucc 3056, Int.negSucc 1557, Int.negSucc 667, Int.negSucc 227
],
  [
    Int.negSucc 414245391481, Int.ofNat 760208995389, Int.negSucc 577921740514, Int.ofNat 339584506691, Int.negSucc 114319832430, Int.negSucc 44363059679, Int.ofNat 115538330310, Int.negSucc 111737844157,
    Int.ofNat 66042460805, Int.negSucc 13895296526, Int.negSucc 21074178699, Int.ofNat 31976923421, Int.negSucc 24881715298, Int.ofNat 10860370042, Int.ofNat 1019146309, Int.negSucc 6855792720,
    Int.ofNat 7285916174, Int.negSucc 4993178663, Int.ofNat 2422518238, Int.negSucc 758128590, Int.ofNat 66358052, Int.ofNat 71330516, Int.negSucc 40561872, Int.ofNat 13845979,
    Int.negSucc 8706494, Int.ofNat 2761615, Int.ofNat 9618189, Int.negSucc 17316008, Int.ofNat 13757508, Int.negSucc 3250642, Int.negSucc 5299544, Int.ofNat 6986191,
    Int.negSucc 3944258, Int.ofNat 245327, Int.ofNat 887737, Int.negSucc 171110, Int.negSucc 451284, Int.negSucc 144561, Int.ofNat 1656729, Int.negSucc 1939442,
    Int.ofNat 593953, Int.ofNat 1601115, Int.negSucc 2637600, Int.ofNat 1029097, Int.ofNat 1438041, Int.negSucc 2697418, Int.ofNat 1146440, Int.ofNat 1937790,
    Int.negSucc 2582273, Int.ofNat 256196, Int.ofNat 2527528, Int.negSucc 1989347, Int.negSucc 1607106, Int.ofNat 3248429, Int.ofNat 935373, Int.negSucc 4440473,
    Int.negSucc 2162792, Int.ofNat 3698224, Int.ofNat 3818549, Int.negSucc 588557, Int.negSucc 2979790, Int.negSucc 1691400, Int.ofNat 476039, Int.ofNat 1292853,
    Int.ofNat 831092, Int.ofNat 63547, Int.negSucc 391371, Int.negSucc 403596, Int.negSucc 182728, Int.ofNat 6114, Int.ofNat 87170, Int.ofNat 82962,
    Int.ofNat 41984, Int.ofNat 13293, Int.negSucc 593, Int.negSucc 4239, Int.negSucc 2761, Int.negSucc 1681, Int.negSucc 588, Int.negSucc 247
],
  [
    Int.negSucc 714258076207, Int.ofNat 1336075802815, Int.negSucc 1085840672876, Int.ofNat 748220849390, Int.negSucc 409637954381, Int.ofNat 141555366189, Int.ofNat 20603937703, Int.negSucc 81187705316,
    Int.ofNat 72233387644, Int.negSucc 34015532994, Int.negSucc 1820043253, Int.ofNat 20184903629, Int.negSucc 21013813993, Int.ofNat 12221102167, Int.negSucc 2330374269, Int.negSucc 3780543200,
    Int.ofNat 5398801767, Int.negSucc 4226788594, Int.ofNat 2311155773, Int.negSucc 869809118, Int.ofNat 170255447, Int.ofNat 31620348, Int.negSucc 40923427, Int.ofNat 22270647,
    Int.negSucc 11660376, Int.ofNat 1246791, Int.ofNat 11192715, Int.negSucc 17155577, Int.ofNat 12678925, Int.negSucc 2586988, Int.negSucc 5154541, Int.ofNat 6519606,
    Int.negSucc 3760946, Int.ofNat 447802, Int.ofNat 710152, Int.negSucc 389924, Int.ofNat 81946, Int.negSucc 502139, Int.ofNat 1453425, Int.negSucc 1306472,
    Int.ofNat 56262, Int.ofNat 1610885, Int.negSucc 2182617, Int.ofNat 543404, Int.ofNat 1575910, Int.negSucc 2477546, Int.ofNat 860505, Int.ofNat 2070662,
    Int.negSucc 2551311, Int.ofNat 158828, Int.ofNat 2620025, Int.negSucc 2076524, Int.negSucc 1579468, Int.ofNat 3381865, Int.ofNat 752440, Int.negSucc 4548125,
    Int.negSucc 1950954, Int.ofNat 3830980, Int.ofNat 3712534, Int.negSucc 734679, Int.negSucc 2995851, Int.negSucc 1613220, Int.ofNat 525778, Int.ofNat 1299175,
    Int.ofNat 815339, Int.ofNat 33292, Int.negSucc 400373, Int.negSucc 394735, Int.negSucc 179068, Int.ofNat 11686, Int.ofNat 89826, Int.ofNat 80567,
    Int.ofNat 41651, Int.ofNat 12395, Int.negSucc 1050, Int.negSucc 4051, Int.negSucc 2876, Int.negSucc 1561, Int.negSucc 603, Int.negSucc 225
],
  [
    Int.negSucc 341827748882, Int.ofNat 671732884514, Int.negSucc 634131929266, Int.ofNat 567471890486, Int.negSucc 471687057984, Int.ofNat 354154247020, Int.negSucc 229990758639, Int.ofNat 117844549978,
    Int.negSucc 33327836316, Int.negSucc 16389460061, Int.ofNat 34124001672, Int.negSucc 29988267098, Int.ofNat 16321318029, Int.negSucc 2981416741, Int.negSucc 5030886952, Int.ofNat 7258659827,
    Int.negSucc 5818576707, Int.ofNat 3245883929, Int.negSucc 1184891505, Int.ofNat 133806837, Int.ofNat 144163951, Int.negSucc 82731769, Int.negSucc 15414797, Int.ofNat 46451484,
    Int.negSucc 25786535, Int.negSucc 3417208, Int.ofNat 18244574, Int.negSucc 17363530, Int.ofNat 9215993, Int.negSucc 1001058, Int.negSucc 3989640, Int.ofNat 5117407,
    Int.negSucc 3897831, Int.ofNat 1520929, Int.ofNat 288528, Int.negSucc 1188076, Int.ofNat 1263219, Int.negSucc 860703, Int.ofNat 667389, Int.negSucc 155499,
    Int.negSucc 431841, Int.ofNat 1104187, Int.negSucc 1287251, Int.ofNat 97540, Int.ofNat 1293624, Int.negSucc 1894337, Int.ofNat 597894, Int.ofNat 1883635,
    Int.negSucc 2260281, Int.ofNat 86387, Int.ofNat 2496919, Int.negSucc 2016182, Int.negSucc 1512845, Int.ofNat 3410231, Int.ofNat 601008, Int.negSucc 4674057,
    Int.negSucc 1727234, Int.ofNat 4059726, Int.ofNat 3562548, Int.negSucc 971662, Int.negSucc 2990702, Int.negSucc 1497484, Int.ofNat 581538, Int.ofNat 1311245,
    Int.ofNat 793052, Int.negSucc 10973, Int.negSucc 411135, Int.negSucc 381498, Int.negSucc 174284, Int.ofNat 19109, Int.ofNat 93868, Int.ofNat 76749,
    Int.ofNat 41312, Int.ofNat 11243, Int.negSucc 1817, Int.negSucc 3649, Int.negSucc 3120, Int.negSucc 1349, Int.negSucc 645, Int.negSucc 186
],
  [
    Int.ofNat 442946069774, Int.negSucc 795291992405, Int.ofNat 554270982854, Int.negSucc 241975329698, Int.negSucc 47069498908, Int.ofNat 239647819829, Int.negSucc 307485584212, Int.ofNat 269021708952,
    Int.negSucc 172061488521, Int.ofNat 68569522899, Int.ofNat 5669135090, Int.negSucc 38941865590, Int.ofNat 39182157316, Int.negSucc 23056327425, Int.ofNat 5601546005, Int.ofNat 5171843799,
    Int.negSucc 8266129261, Int.ofNat 6577822284, Int.negSucc 3537074550, Int.ofNat 1222928274, Int.negSucc 140359226, Int.negSucc 97378712, Int.ofNat 26800295, Int.ofNat 41276584,
    Int.negSucc 37555037, Int.ofNat 3757335, Int.ofNat 18478507, Int.negSucc 19713390, Int.ofNat 10552596, Int.negSucc 1587172, Int.negSucc 3406345, Int.ofNat 4664558,
    Int.negSucc 4006834, Int.ofNat 2120610, Int.negSucc 308028, Int.negSucc 932304, Int.ofNat 1352553, Int.negSucc 1072174, Int.ofNat 861282, Int.negSucc 312780,
    Int.negSucc 334745, Int.ofNat 1097375, Int.negSucc 1432652, Int.ofNat 329910, Int.ofNat 1156522, Int.negSucc 1968625, Int.ofNat 859906, Int.ofNat 1688169,
    Int.negSucc 2349307, Int.ofNat 355677, Int.ofNat 2353555, Int.negSucc 2185086, Int.negSucc 1243974, Int.ofNat 3460605, Int.ofNat 264908, Int.negSucc 4739244,
    Int.negSucc 1387363, Int.ofNat 4260624, Int.ofNat 3367961, Int.negSucc 1227559, Int.negSucc 3002551, Int.negSucc 1358082, Int.ofNat 677139, Int.ofNat 1315921,
    Int.ofNat 747949, Int.negSucc 53618, Int.negSucc 422799, Int.negSucc 372467, Int.negSucc 161612, Int.ofNat 27914, Int.ofNat 95564, Int.ofNat 74918,
    Int.ofNat 39363, Int.ofNat 9884, Int.negSucc 2227, Int.negSucc 3687, Int.negSucc 3050, Int.negSucc 1276, Int.negSucc 613, Int.negSucc 170
],
  [
    Int.ofNat 799177696840, Int.negSucc 1512189360042, Int.ofNat 1274320368823, Int.negSucc 939852028094, Int.ofNat 580708012668, Int.negSucc 263990397847, Int.ofNat 34327926726, Int.ofNat 94086613478,
    Int.negSucc 134484907128, Int.ofNat 116603504817, Int.negSucc 73362982911, Int.ofNat 30381112794, Int.negSucc 1224672836, Int.negSucc 11686855761, Int.ofNat 12762819329, Int.negSucc 8365477699,
    Int.ofNat 3438605205, Int.negSucc 314954744, Int.negSucc 811939658, Int.ofNat 751302419, Int.negSucc 353097493, Int.ofNat 73484975, Int.ofNat 10322356, Int.ofNat 5518066,
    Int.negSucc 24646034, Int.ofNat 16132494, Int.ofNat 5662854, Int.negSucc 18897808, Int.ofNat 16975387, Int.negSucc 6592421, Int.negSucc 2816262, Int.ofNat 6159673,
    Int.negSucc 4811689, Int.ofNat 1813443, Int.negSucc 138910, Int.negSucc 73786, Int.ofNat 12344, Int.negSucc 457458, Int.ofNat 1618237, Int.negSucc 1862310,
    Int.ofNat 742459, Int.ofNat 1244504, Int.negSucc 2557159, Int.ofNat 1432249, Int.ofNat 924608, Int.negSucc 2594564, Int.ofNat 1717210, Int.ofNat 1335436,
    Int.negSucc 2725915, Int.ofNat 980630, Int.ofNat 2113141, Int.negSucc 2517967, Int.negSucc 777348, Int.ofNat 3491483, Int.negSucc 230848, Int.negSucc 4737357,
    Int.negSucc 923780, Int.ofNat 4425654, Int.ofNat 3101361, Int.negSucc 1482829, Int.negSucc 3018192, Int.negSucc 1209206, Int.ofNat 820262, Int.ofNat 1312623,
    Int.ofNat 669031, Int.negSucc 86961, Int.negSucc 433866, Int.negSucc 371282, Int.negSucc 137627, Int.ofNat 36754, Int.ofNat 94129, Int.ofNat 75979,
    Int.ofNat 35152, Int.ofNat 8617, Int.negSucc 2280, Int.negSucc 4210, Int.negSucc 2611, Int.negSucc 1376, Int.negSucc 493, Int.negSucc 182
],
  [
    Int.ofNat 392784853179, Int.negSucc 797032360810, Int.ofNat 817647326693, Int.negSucc 814266408504, Int.ofNat 754056447019, Int.negSucc 624257504365, Int.ofNat 440908924931, Int.negSucc 242298137649,
    Int.ofNat 71671385545, Int.ofNat 40868508130, Int.negSucc 88178809837, Int.ofNat 84202693619, Int.negSucc 53592358733, Int.ofNat 19591675297, Int.ofNat 3834958783, Int.negSucc 13372556521,
    Int.ofNat 12812336875, Int.negSucc 8040863476, Int.ofNat 3446046737, Int.negSucc 782211291, Int.negSucc 137111706, Int.ofNat 186200481, Int.negSucc 52773202, Int.negSucc 2127170,
    Int.negSucc 8771254, Int.ofNat 17789382, Int.negSucc 3592000, Int.negSucc 14744200, Int.ofNat 19049578, Int.negSucc 9885726, Int.negSucc 1483054, Int.ofNat 6356906,
    Int.negSucc 5125329, Int.ofNat 1815095, Int.negSucc 170494, Int.ofNat 230806, Int.negSucc 312221, Int.negSucc 382484, Int.ofNat 1795934, Int.negSucc 2085486,
    Int.ofNat 810011, Int.ofNat 1298627, Int.negSucc 2656412, Int.ofNat 1502399, Int.ofNat 933822, Int.negSucc 2658109, Int.ofNat 1842802, Int.ofNat 1276616,
    Int.negSucc 2870333, Int.ofNat 1211533, Int.ofNat 2061023, Int.negSucc 2794580, Int.negSucc 438634, Int.ofNat 3620071, Int.negSucc 802449, Int.negSucc 4772759,
    Int.negSucc 312054, Int.ofNat 4591573, Int.ofNat 2736551, Int.negSucc 1774153, Int.negSucc 3003130, Int.negSucc 1011713, Int.ofNat 961288, Int.ofNat 1295348,
    Int.ofNat 592240, Int.negSucc 135855, Int.negSucc 446916, Int.negSucc 357959, Int.negSucc 116573, Int.ofNat 47022, Int.ofNat 94940, Int.ofNat 73917,
    Int.ofNat 31763, Int.ofNat 7028, Int.negSucc 2669, Int.negSucc 4360, Int.negSucc 2383, Int.negSucc 1345, Int.negSucc 419, Int.negSucc 174
]
]

private def st_LHA_cc1_p1 : List (List Int) := [
  [
    Int.negSucc 343035768625, Int.ofNat 594414763949, Int.negSucc 351153943589, Int.ofNat 38045562778, Int.ofNat 246707296224, Int.negSucc 426301064640, Int.ofNat 470463226453, Int.negSucc 398486384058,
    Int.ofNat 262167303818, Int.negSucc 119556648536, Int.ofNat 12575015799, Int.ofNat 42981139633, Int.negSucc 54189171957, Int.ofNat 39848998582, Int.negSucc 18768407134, Int.ofNat 2689380302,
    Int.ofNat 4879770539, Int.negSucc 5869542303, Int.ofNat 3892609098, Int.negSucc 1692513818, Int.ofNat 389630295, Int.ofNat 59436406, Int.negSucc 90423529, Int.ofNat 36467439,
    Int.negSucc 12010308, Int.ofNat 8685187, Int.negSucc 1579684, Int.negSucc 9966884, Int.ofNat 15290140, Int.negSucc 10548039, Int.ofNat 1256397, Int.ofNat 4798981,
    Int.negSucc 5565678, Int.ofNat 2936177, Int.negSucc 497455, Int.negSucc 423179, Int.ofNat 505999, Int.negSucc 477573, Int.ofNat 1081031, Int.negSucc 1268136,
    Int.ofNat 612477, Int.ofNat 739091, Int.negSucc 1953730, Int.ofNat 1327913, Int.ofNat 520566, Int.negSucc 2149121, Int.ofNat 1817322, Int.ofNat 885254,
    Int.negSucc 2624043, Int.ofNat 1393629, Int.ofNat 1732340, Int.negSucc 2827344, Int.negSucc 48100, Int.ofNat 3532350, Int.negSucc 1317811, Int.negSucc 4724326,
    Int.ofNat 291309, Int.ofNat 4796938, Int.ofNat 2305041, Int.negSucc 2154619, Int.negSucc 2917002, Int.negSucc 753538, Int.ofNat 1071771, Int.ofNat 1271424,
    Int.ofNat 518207, Int.negSucc 204036, Int.negSucc 456925, Int.negSucc 332490, Int.negSucc 99387, Int.ofNat 58694, Int.ofNat 97981, Int.ofNat 68239,
    Int.ofNat 29468, Int.ofNat 5194, Int.negSucc 3529, Int.negSucc 3952, Int.negSucc 2492, Int.negSucc 1113, Int.negSucc 426, Int.negSucc 134
],
  [
    Int.negSucc 729062959828, Int.ofNat 1390842892077, Int.negSucc 1200423861174, Int.ofNat 919331754817, Int.negSucc 595389380506, Int.ofNat 282255195347, Int.negSucc 27433611711, Int.negSucc 138953673922,
    Int.ofNat 210583411394, Int.negSucc 203812240091, Int.ofNat 149388311065, Int.negSucc 80572055573, Int.ofNat 22645958701, Int.ofNat 12348225140, Int.negSucc 24733736481, Int.ofNat 22153531498,
    Int.negSucc 13674698609, Int.ofNat 5755048962, Int.negSucc 1046781826, Int.negSucc 648525079, Int.ofNat 682982194, Int.negSucc 266814375, Int.negSucc 14104973, Int.ofNat 79789765,
    Int.negSucc 44723113, Int.ofNat 6796120, Int.ofNat 7805877, Int.negSucc 9754539, Int.ofNat 9805998, Int.negSucc 8804739, Int.ofNat 4452268, Int.ofNat 1335051,
    Int.negSucc 5245681, Int.ofNat 4929950, Int.negSucc 1992192, Int.negSucc 753588, Int.ofNat 1793484, Int.negSucc 1088466, Int.ofNat 445250, Int.negSucc 224717,
    Int.ofNat 249285, Int.ofNat 100585, Int.negSucc 1061541, Int.ofNat 1097893, Int.negSucc 29221, Int.negSucc 1450073, Int.ofNat 1742641, Int.ofNat 351962,
    Int.negSucc 2206804, Int.ofNat 1554547, Int.ofNat 1272844, Int.negSucc 2744479, Int.ofNat 382079, Int.ofNat 3320291, Int.negSucc 1851089, Int.negSucc 4577192,
    Int.ofNat 958165, Int.ofNat 4958632, Int.ofNat 1783193, Int.negSucc 2554923, Int.negSucc 2773362, Int.negSucc 453319, Int.ofNat 1173022, Int.ofNat 1228019,
    Int.ofNat 435449, Int.negSucc 276954, Int.negSucc 463543, Int.negSucc 300703, Int.negSucc 81152, Int.ofNat 70738, Int.ofNat 100519, Int.ofNat 61468,
    Int.ofNat 27094, Int.ofNat 3205, Int.negSucc 4339, Int.negSucc 3483, Int.negSucc 2599, Int.negSucc 860, Int.negSucc 438, Int.negSucc 91
],
  [
    Int.negSucc 411367271449, Int.ofNat 846413495846, Int.negSucc 897944070085, Int.ofNat 929672200097, Int.negSucc 892204447059, Int.ofNat 761529194003, Int.negSucc 552239708317, Int.ofNat 310748240888,
    Int.negSucc 93663031294, Int.negSucc 56252078211, Int.ofNat 124529059149, Int.negSucc 124673843492, Int.ofNat 86230989714, Int.negSucc 39416992894, Int.ofNat 4125448838, Int.ofNat 13155658166,
    Int.negSucc 15845852512, Int.ofNat 11195161108, Int.negSucc 5382418458, Int.ofNat 1479285401, Int.ofNat 140015838, Int.negSucc 366517112, Int.ofNat 145988605, Int.ofNat 28212184,
    Int.negSucc 63186558, Int.ofNat 31207551, Int.ofNat 572386, Int.negSucc 13048019, Int.ofNat 13407161, Int.negSucc 9937517, Int.ofNat 4869200, Int.ofNat 326274,
    Int.negSucc 4178960, Int.ofNat 4830726, Int.negSucc 3018529, Int.ofNat 715564, Int.ofNat 859206, Int.negSucc 1163439, Int.ofNat 1341382, Int.negSucc 1308948,
    Int.ofNat 811851, Int.ofNat 269937, Int.negSucc 1760423, Int.ofNat 1839687, Int.negSucc 316685, Int.negSucc 1702617, Int.ofNat 2379183, Int.negSucc 190019,
    Int.negSucc 2269155, Int.ofNat 2143981, Int.ofNat 743427, Int.negSucc 2865421, Int.ofNat 1059987, Int.ofNat 3004855, Int.negSucc 2555188, Int.negSucc 4214576,
    Int.ofNat 1741801, Int.ofNat 4951700, Int.ofNat 1159341, Int.negSucc 2882947, Int.negSucc 2582816, Int.negSucc 157675, Int.ofNat 1296836, Int.ofNat 1166945,
    Int.ofNat 312658, Int.negSucc 332800, Int.negSucc 459125, Int.negSucc 278663, Int.negSucc 52124, Int.ofNat 82441, Int.ofNat 97364, Int.ofNat 58178,
    Int.ofNat 22571, Int.ofNat 1306, Int.negSucc 4443, Int.negSucc 3611, Int.negSucc 2271, Int.negSucc 812, Int.negSucc 360, Int.negSucc 81
],
  [
    Int.ofNat 211085282072, Int.negSucc 348056089339, Int.ofNat 150375968048, Int.ofNat 106579830516, Int.negSucc 343636455912, Int.ofNat 495599417612, Int.negSucc 532150412618, Int.ofNat 463146582295,
    Int.negSucc 328259052042, Int.ofNat 177562680644, Int.negSucc 52447491178, Int.negSucc 25709572270, Int.ofNat 56540136989, Int.negSucc 53750213220, Int.ofNat 35341394565, Int.negSucc 15783184459,
    Int.ofNat 2563653435, Int.ofNat 3159835808, Int.negSucc 3755342107, Int.ofNat 2267561536, Int.negSucc 758202167, Int.negSucc 22212367, Int.ofNat 179388592, Int.negSucc 76710386,
    Int.negSucc 25161904, Int.ofNat 48690084, Int.negSucc 22776513, Int.negSucc 6480509, Int.ofNat 18074562, Int.negSucc 14797399, Int.ofNat 6238915, Int.ofNat 303141,
    Int.negSucc 3508872, Int.ofNat 3949899, Int.negSucc 3134196, Int.ofNat 2032433, Int.negSucc 570004, Int.negSucc 684513, Int.ofNat 1966031, Int.negSucc 2374670,
    Int.ofNat 1444973, Int.ofNat 314362, Int.negSucc 2243500, Int.ofNat 2354741, Int.negSucc 521850, Int.negSucc 1788680, Int.ofNat 2713032, Int.negSucc 561960,
    Int.negSucc 2242873, Int.ofNat 2510965, Int.ofNat 348145, Int.negSucc 2948231, Int.ofNat 1649502, Int.ofNat 2700340, Int.negSucc 3324517, Int.negSucc 3736051,
    Int.ofNat 2667967, Int.ofNat 4760494, Int.ofNat 416515, Int.negSucc 3109479, Int.negSucc 2343796, Int.ofNat 146040, Int.ofNat 1426656, Int.ofNat 1067360,
    Int.ofNat 173770, Int.negSucc 374118, Int.negSucc 452282, Int.negSucc 253951, Int.negSucc 18168, Int.ofNat 91454, Int.ofNat 92392, Int.ofNat 55434,
    Int.ofNat 17047, Int.negSucc 298, Int.negSucc 4306, Int.negSucc 3919, Int.negSucc 1745, Int.negSucc 865, Int.negSucc 236, Int.negSucc 91
],
  [
    Int.ofNat 538756280663, Int.negSucc 1037886614793, Int.ofNat 920420503396, Int.negSucc 732188065859, Int.ofNat 491758568811, Int.negSucc 232044153683, Int.negSucc 4535436939, Int.ofNat 178184745515,
    Int.negSucc 265534669307, Int.ofNat 267735876716, Int.negSucc 208434075178, Int.ofNat 122822519592, Int.negSucc 43600481244, Int.negSucc 9421371841, Int.ofNat 32184823642, Int.negSucc 32269692968,
    Int.ofNat 21555916494, Int.negSucc 9903619513, Int.ofNat 2267476175, Int.ofNat 826328551, Int.negSucc 1102821801, Int.ofNat 468435151, Int.ofNat 10707100, Int.negSucc 117175976,
    Int.ofNat 37275488, Int.ofNat 34689453, Int.negSucc 38581819, Int.ofNat 7563347, Int.ofNat 15345462, Int.negSucc 17560556, Int.ofNat 8516343, Int.negSucc 668448,
    Int.negSucc 2579499, Int.ofNat 2952063, Int.negSucc 2829253, Int.ofNat 2725510, Int.negSucc 1548934, Int.negSucc 209999, Int.ofNat 2122198, Int.negSucc 2793647,
    Int.ofNat 1677867, Int.ofNat 281428, Int.negSucc 2292109, Int.ofNat 2464617, Int.negSucc 647291, Int.negSucc 1653945, Int.ofNat 2798754, Int.negSucc 894968,
    Int.negSucc 2075138, Int.ofNat 2770337, Int.negSucc 117386, Int.negSucc 2890241, Int.ofNat 2256681, Int.ofNat 2182419, Int.negSucc 4041357, Int.negSucc 3016576,
    Int.ofNat 3552184, Int.ofNat 4404261, Int.negSucc 372330, Int.negSucc 3295891, Int.negSucc 2012842, Int.ofNat 481828, Int.ofNat 1499537, Int.ofNat 943003,
    Int.ofNat 42231, Int.negSucc 420616, Int.negSucc 436726, Int.negSucc 218080, Int.ofNat 10974, Int.ofNat 99481, Int.ofNat 88114, Int.ofNat 49836,
    Int.ofNat 12533, Int.negSucc 1807, Int.negSucc 4434, Int.negSucc 3786, Int.negSucc 1463, Int.negSucc 788, Int.negSucc 168, Int.negSucc 82
],
  [
    Int.ofNat 373272677122, Int.negSucc 768901529259, Int.ofNat 818104968811, Int.negSucc 850218244573, Int.ofNat 818881388637, Int.negSucc 700113174292, Int.ofNat 505269753690, Int.negSucc 276191910428,
    Int.ofNat 66309564504, Int.ofNat 81706021299, Int.negSucc 150738893789, Int.ofNat 150830908259, Int.negSucc 109351237970, Int.ofNat 56598086299, Int.negSucc 14278692906, Int.negSucc 8965127933,
    Int.ofNat 15287550505, Int.negSucc 11958774076, Int.ofNat 6041001251, Int.negSucc 1612592923, Int.negSucc 343848383, Int.ofNat 602681122, Int.negSucc 264955803, Int.negSucc 5967244,
    Int.ofNat 62297459, Int.negSucc 11818820, Int.negSucc 27908131, Int.ofNat 23306494, Int.ofNat 838845, Int.negSucc 16029663, Int.ofNat 14338279, Int.negSucc 5002232,
    Int.negSucc 2429402, Int.ofNat 4404988, Int.negSucc 2998971, Int.ofNat 1537877, Int.negSucc 677358, Int.ofNat 434102, Int.ofNat 431894, Int.negSucc 1632669,
    Int.ofNat 1996231, Int.negSucc 1196601, Int.negSucc 978576, Int.ofNat 2456182, Int.negSucc 1771515, Int.negSucc 444658, Int.ofNat 2635432, Int.negSucc 1869165,
    Int.negSucc 1098846, Int.ofNat 2800432, Int.negSucc 1019886, Int.negSucc 2261793, Int.ofNat 2737340, Int.ofNat 1244939, Int.negSucc 4412437, Int.negSucc 2083793,
    Int.ofNat 4221379, Int.ofNat 3943812, Int.negSucc 1165923, Int.negSucc 3458359, Int.negSucc 1576389, Int.ofNat 852133, Int.ofNat 1494323, Int.ofNat 785844,
    Int.negSucc 66884, Int.negSucc 469782, Int.negSucc 417597, Int.negSucc 166324, Int.ofNat 33110, Int.ofNat 104455, Int.ofNat 86286, Int.ofNat 40439,
    Int.ofNat 9444, Int.negSucc 3058, Int.negSucc 4991, Int.negSucc 3075, Int.negSucc 1507, Int.negSucc 546, Int.negSucc 177, Int.negSucc 48
],
  [
    Int.negSucc 68185739857, Int.ofNat 84403752976, Int.ofNat 54800965430, Int.negSucc 237003503989, Int.ofNat 405791775185, Int.negSucc 511708828982, Int.ofNat 528022403131, Int.negSucc 457475560506,
    Int.ofNat 328076657234, Int.negSucc 180458042420, Int.ofNat 52536191474, Int.ofNat 32257421715, Int.negSucc 69195679242, Int.ofNat 68731809549, Int.negSucc 48366262711, Int.ofNat 24334255957,
    Int.negSucc 6530075708, Int.negSucc 2284142049, Int.ofNat 4166172314, Int.negSucc 2754586472, Int.ofNat 905961870, Int.ofNat 127461424, Int.negSucc 332359177, Int.ofNat 169469321,
    Int.negSucc 10056130, Int.negSucc 31282705, Int.ofNat 4548620, Int.ofNat 18345558, Int.negSucc 13512882, Int.negSucc 4247116, Int.ofNat 14128597, Int.negSucc 11163577,
    Int.ofNat 2103548, Int.ofNat 4311279, Int.negSucc 4935979, Int.ofNat 2472826, Int.ofNat 112437, Int.negSucc 675935, Int.ofNat 357857, Int.negSucc 445289,
    Int.ofNat 881207, Int.negSucc 1255191, Int.ofNat 127661, Int.ofNat 1493226, Int.negSucc 1809908, Int.ofNat 482289, Int.ofNat 1901782, Int.negSucc 2140252,
    Int.negSucc 290120, Int.ofNat 2470194, Int.negSucc 1566693, Int.negSucc 1613039, Int.ofNat 2992740, Int.ofNat 302943, Int.negSucc 4654610, Int.negSucc 997966,
    Int.ofNat 4832896, Int.ofNat 3253140, Int.negSucc 2006277, Int.negSucc 3456690, Int.negSucc 1040183, Int.ofNat 1170379, Int.ofNat 1433040, Int.ofNat 624046,
    Int.negSucc 182858, Int.negSucc 511574, Int.negSucc 378257, Int.negSucc 116165, Int.ofNat 51926, Int.ofNat 110204, Int.ofNat 80757, Int.ofNat 31106,
    Int.ofNat 7007, Int.negSucc 4559, Int.negSucc 5122, Int.negSucc 2424, Int.negSucc 1541, Int.negSucc 298, Int.negSucc 203, Int.negSucc 10
],
  [
    Int.negSucc 380509300442, Int.ofNat 740508687372, Int.negSucc 673796626347, Int.ofNat 551313457831, Int.negSucc 372620723826, Int.ofNat 157307406476, Int.ofNat 55504429319, Int.negSucc 220358055454,
    Int.ofNat 304312050463, Int.negSucc 300752068244, Int.ofNat 230673969517, Int.negSucc 131499289017, Int.ofNat 40283487652, Int.ofNat 19779703502, Int.negSucc 43897180142, Int.ofNat 41314094063,
    Int.negSucc 26529471159, Int.ofNat 11498958797, Int.negSucc 2041855278, Int.negSucc 1518264583, Int.ofNat 1571142334, Int.negSucc 598411783, Int.negSucc 71845883, Int.ofNat 217633588,
    Int.negSucc 111052899, Int.ofNat 9746683, Int.ofNat 12297110, Int.ofNat 3506579, Int.negSucc 10719468, Int.ofNat 1005089, Int.ofNat 9851911, Int.negSucc 11253445,
    Int.ofNat 4794129, Int.ofNat 1935384, Int.negSucc 4403153, Int.ofNat 3748276, Int.negSucc 1798055, Int.ofNat 467279, Int.ofNat 699500, Int.negSucc 1927727,
    Int.ofNat 2272332, Int.negSucc 1640980, Int.negSucc 552326, Int.ofNat 2650208, Int.negSucc 2575430, Int.ofNat 567669, Int.ofNat 2463467, Int.negSucc 3075114,
    Int.ofNat 299500, Int.ofNat 2739106, Int.negSucc 2524259, Int.negSucc 881269, Int.ofNat 3385770, Int.negSucc 1004196, Int.negSucc 4632895, Int.ofNat 415448,
    Int.ofNat 5142122, Int.ofNat 2292035, Int.negSucc 2736352, Int.negSucc 3263718, Int.negSucc 484014, Int.ofNat 1427364, Int.ofNat 1354712, Int.ofNat 429239,
    Int.negSucc 312424, Int.negSucc 511864, Int.negSucc 332518, Int.negSucc 77279, Int.ofNat 79944, Int.ofNat 109940, Int.ofNat 70197, Int.ofNat 26191,
    Int.ofNat 2394, Int.negSucc 5311, Int.negSucc 4570, Int.negSucc 2424, Int.negSucc 1107, Int.negSucc 309, Int.negSucc 126, Int.negSucc 15
]
]

private def st_LHA_cc1_p2 : List (List Int) := [
  [
    Int.negSucc 269448612895, Int.ofNat 565574958889, Int.negSucc 628440886478, Int.ofNat 684662910708, Int.negSucc 687238206053, Int.ofNat 608246687173, Int.negSucc 452293719541, Int.ofNat 254135970779,
    Int.negSucc 62811223056, Int.negSucc 78989001417, Int.ofNat 150255131118, Int.negSucc 155581122494, Int.ofNat 117946736569, Int.negSucc 65810508777, Int.ofNat 21446905031, Int.ofNat 4780143219,
    Int.negSucc 13508197005, Int.ofNat 11407268530, Int.negSucc 5773170853, Int.ofNat 1245755821, Int.ofNat 768918990, Int.negSucc 921715438, Int.ofNat 398250149, Int.ofNat 21612215,
    Int.negSucc 140417793, Int.ofNat 86370065, Int.negSucc 18417238, Int.negSucc 3705396, Int.negSucc 2220650, Int.ofNat 5186075, Int.ofNat 1988065, Int.negSucc 9990785,
    Int.ofNat 9989093, Int.negSucc 3160968, Int.negSucc 3424436, Int.ofNat 5672341, Int.negSucc 3375703, Int.ofNat 312354, Int.ofNat 1365236, Int.negSucc 1647706,
    Int.ofNat 1032408, Int.negSucc 808234, Int.ofNat 114335, Int.ofNat 1067330, Int.negSucc 1542517, Int.ofNat 1099067, Int.ofNat 982552, Int.negSucc 2257867,
    Int.ofNat 830437, Int.ofNat 1680004, Int.negSucc 2229919, Int.negSucc 265129, Int.ofNat 2951986, Int.negSucc 1693336, Int.negSucc 4459017, Int.ofNat 1648546,
    Int.ofNat 5489856, Int.ofNat 1054271, Int.negSucc 3475458, Int.negSucc 2762357, Int.ofNat 92384, Int.ofNat 1570683, Int.ofNat 1239847, Int.ofNat 222827,
    Int.negSucc 429524, Int.negSucc 494436, Int.negSucc 277056, Int.negSucc 37193, Int.ofNat 101839, Int.ofNat 107556, Int.ofNat 58424, Int.ofNat 20922,
    Int.negSucc 1372, Int.negSucc 5918, Int.negSucc 3843, Int.negSucc 2422, Int.negSucc 675, Int.negSucc 339, Int.negSucc 48, Int.negSucc 25
],
  [
    Int.ofNat 60459770830, Int.negSucc 95413252187, Int.ofNat 23527280714, Int.ofNat 80761333921, Int.negSucc 194922876348, Int.ofNat 291529795926, Int.negSucc 345451295771, Int.ofNat 342457196956,
    Int.negSucc 285061037981, Int.ofNat 192012321458, Int.negSucc 91013599821, Int.ofNat 7987733264, Int.ofNat 41919464617, Int.negSucc 57610272710, Int.ofNat 48939169500, Int.negSucc 29895825204,
    Int.ofNat 12040355331, Int.negSucc 1091345031, Int.negSucc 2774473992, Int.ofNat 2366155613, Int.negSucc 735957782, Int.negSucc 355178028, Int.ofNat 563194282, Int.negSucc 294163509,
    Int.ofNat 8659853, Int.ofNat 100703713, Int.negSucc 74863105, Int.ofNat 20152391, Int.ofNat 4821258, Int.negSucc 3262895, Int.negSucc 1841206, Int.negSucc 1025306,
    Int.ofNat 6890159, Int.negSucc 7717211, Int.ofNat 2678629, Int.ofNat 3740367, Int.negSucc 5876254, Int.ofNat 3511284, Int.ofNat 582187, Int.negSucc 3306724,
    Int.ofNat 2909724, Int.negSucc 1122042, Int.negSucc 1008222, Int.ofNat 2359926, Int.negSucc 1890265, Int.ofNat 628491, Int.ofNat 1614695, Int.negSucc 2755868,
    Int.ofNat 1058427, Int.ofNat 1837196, Int.negSucc 2862052, Int.ofNat 453070, Int.ofNat 2956399, Int.negSucc 3049630, Int.negSucc 3782208, Int.ofNat 3295213,
    Int.ofNat 5080017, Int.negSucc 319632, Int.negSucc 3813798, Int.negSucc 2191755, Int.ofNat 639304, Int.ofNat 1674710, Int.ofNat 1051616, Int.ofNat 5999,
    Int.negSucc 519323, Int.negSucc 453187, Int.negSucc 218292, Int.negSucc 960, Int.ofNat 122830, Int.ofNat 99340, Int.ofNat 46031, Int.ofNat 16879,
    Int.negSucc 5420, Int.negSucc 5735, Int.negSucc 3168, Int.negSucc 2409, Int.negSucc 237, Int.negSucc 402, Int.ofNat 33, Int.negSucc 42
],
  [
    Int.ofNat 177574919796, Int.negSucc 350550241277, Int.ofNat 331721678528, Int.negSucc 287691612070, Int.ofNat 211124370776, Int.negSucc 106903388504, Int.negSucc 6159516177, Int.ofNat 101978533317,
    Int.negSucc 158490335121, Int.ofNat 167188897126, Int.negSucc 135845592775, Int.ofNat 83567399238, Int.negSucc 31563991950, Int.negSucc 5254040645, Int.ofNat 22077381848, Int.negSucc 22741461351,
    Int.ofNat 15123722256, Int.negSucc 6459084661, Int.ofNat 739420196, Int.ofNat 1395250121, Int.negSucc 1231038062, Int.ofNat 365124023, Int.ofNat 234028862, Int.negSucc 351844787,
    Int.ofNat 193918115, Int.negSucc 14249215, Int.negSucc 67750902, Int.ofNat 61743883, Int.negSucc 25563129, Int.negSucc 517562, Int.ofNat 7750891, Int.negSucc 5741715,
    Int.ofNat 3623225, Int.negSucc 3437457, Int.ofNat 3456732, Int.negSucc 1272739, Int.negSucc 1778932, Int.ofNat 3924477, Int.negSucc 3582723, Int.ofNat 735413,
    Int.ofNat 2068076, Int.negSucc 3494394, Int.ofNat 2284820, Int.ofNat 814299, Int.negSucc 2851947, Int.ofNat 2901718, Int.negSucc 91021, Int.negSucc 2936842,
    Int.ofNat 2748083, Int.ofNat 359074, Int.negSucc 3000289, Int.ofNat 1862218, Int.ofNat 1864172, Int.negSucc 4032844, Int.negSucc 2343165, Int.ofNat 4450065,
    Int.ofNat 4230979, Int.negSucc 1559777, Int.negSucc 3923115, Int.negSucc 1555061, Int.ofNat 1176588, Int.ofNat 1742191, Int.ofNat 742028, Int.negSucc 216208,
    Int.negSucc 513887, Int.negSucc 429525, Int.negSucc 170619, Int.ofNat 64983, Int.ofNat 119098, Int.ofNat 86490, Int.ofNat 43761, Int.ofNat 4753,
    Int.negSucc 5341, Int.negSucc 5069, Int.negSucc 3855, Int.negSucc 1118, Int.negSucc 602, Int.negSucc 105, Int.negSucc 38, Int.negSucc 7
],
  [
    Int.ofNat 171908978437, Int.negSucc 354640014969, Int.ofNat 377703284875, Int.negSucc 390019976360, Int.ofNat 367782207247, Int.negSucc 299661722590, Int.ofNat 193552490420, Int.negSucc 73506215846,
    Int.negSucc 31002838315, Int.ofNat 97550650180, Int.negSucc 118780133481, Int.ofNat 102801508781, Int.negSucc 67046470407, Int.ofNat 29632921221, Int.negSucc 2643826449, Int.negSucc 10208682171,
    Int.ofNat 11784449039, Int.negSucc 7694409504, Int.ofNat 2858764325, Int.ofNat 170840744, Int.negSucc 1087835225, Int.ofNat 759178243, Int.negSucc 154013937, Int.negSucc 202053967,
    Int.ofNat 243335499, Int.negSucc 126469127, Int.ofNat 7529560, Int.ofNat 47463873, Int.negSucc 47497793, Int.ofNat 25113332, Int.negSucc 4587467, Int.negSucc 6087872,
    Int.ofNat 8518650, Int.negSucc 6520153, Int.ofNat 3724454, Int.negSucc 1139722, Int.negSucc 563922, Int.ofNat 1838525, Int.negSucc 2597389, Int.ofNat 1987058,
    Int.negSucc 476271, Int.negSucc 1614765, Int.ofNat 2476750, Int.negSucc 997529, Int.negSucc 1131280, Int.ofNat 2680058, Int.negSucc 1308712, Int.negSucc 1734747,
    Int.ofNat 2834721, Int.negSucc 739963, Int.negSucc 2392606, Int.ofNat 2518746, Int.ofNat 691316, Int.negSucc 4536622, Int.negSucc 738049, Int.ofNat 5340335,
    Int.ofNat 3042265, Int.negSucc 2774528, Int.negSucc 3801682, Int.negSucc 703480, Int.ofNat 1668267, Int.ofNat 1561600, Int.ofNat 437559, Int.negSucc 338951,
    Int.negSucc 555936, Int.negSucc 378246, Int.negSucc 82584, Int.ofNat 88073, Int.ofNat 118565, Int.ofNat 81018, Int.ofNat 28850, Int.ofNat 339,
    Int.negSucc 5706, Int.negSucc 5601, Int.negSucc 2813, Int.negSucc 947, Int.negSucc 465, Int.negSucc 26, Int.negSucc 50, Int.ofNat 6
],
  [
    Int.ofNat 63813855138, Int.negSucc 146668444956, Int.ofNat 198660411953, Int.negSucc 268929959286, Int.ofNat 335900648685, Int.negSucc 376365325768, Int.ofNat 372824610839, Int.negSucc 320330604651,
    Int.ofNat 229343822458, Int.negSucc 122429717177, Int.ofNat 25745549138, Int.ofNat 40788697149, Int.negSucc 69946956467, Int.ofNat 67546310257, Int.negSucc 47332627402, Int.ofNat 23739907851,
    Int.negSucc 6317803917, Int.negSucc 2043992612, Int.ofNat 3425055730, Int.negSucc 1684383020, Int.negSucc 143844563, Int.ofNat 842461963, Int.negSucc 605833001, Int.ofNat 107873831,
    Int.ofNat 186974759, Int.negSucc 203351212, Int.ofNat 87407751, Int.ofNat 12031719, Int.negSucc 43897051, Int.ofNat 31433074, Int.negSucc 11878564, Int.ofNat 1507314,
    Int.ofNat 2147792, Int.negSucc 4377602, Int.ofNat 6235596, Int.negSucc 5236659, Int.ofNat 1527692, Int.ofNat 2536132, Int.negSucc 4298961, Int.ofNat 2701092,
    Int.ofNat 138730, Int.negSucc 2435116, Int.ofNat 2672888, Int.negSucc 559649, Int.negSucc 1616732, Int.ofNat 2858930, Int.negSucc 1420371, Int.negSucc 1745852,
    Int.ofNat 3292841, Int.negSucc 1455057, Int.negSucc 2186671, Int.ofNat 3222752, Int.negSucc 607068, Int.negSucc 4791821, Int.ofNat 1305976, Int.ofNat 5787300,
    Int.ofNat 1292527, Int.negSucc 3740728, Int.negSucc 3179066, Int.ofNat 125812, Int.ofNat 1911411, Int.ofNat 1377896, Int.ofNat 130100, Int.negSucc 506228,
    Int.negSucc 514018, Int.negSucc 300122, Int.negSucc 34939, Int.ofNat 124510, Int.ofNat 113919, Int.ofNat 62551, Int.ofNat 22537, Int.negSucc 5300,
    Int.negSucc 6356, Int.negSucc 4428, Int.negSucc 2744, Int.negSucc 401, Int.negSucc 467, Int.ofNat 48, Int.negSucc 56, Int.ofNat 12
],
  [
    Int.negSucc 201168611613, Int.ofNat 402241937798, Int.negSucc 392460903598, Int.ofNat 351439454445, Int.negSucc 261867856099, Int.ofNat 125830615049, Int.ofNat 30987565037, Int.negSucc 168921348346,
    Int.ofNat 252213732794, Int.negSucc 264966830175, Int.ofNat 216701913971, Int.negSucc 135573651921, Int.ofNat 54171957257, Int.ofNat 3995157594, Int.negSucc 31030495559, Int.ofNat 32758498854,
    Int.negSucc 21551566287, Int.ofNat 8808005530, Int.negSucc 707816183, Int.negSucc 1948288858, Int.ofNat 1360013243, Int.negSucc 53404628, Int.negSucc 605966405, Int.ofNat 502044647,
    Int.negSucc 109604580, Int.negSucc 153159542, Int.ofNat 176676358, Int.negSucc 71748523, Int.negSucc 22915939, Int.ofNat 50157026, Int.negSucc 30016904, Int.ofNat 3763116,
    Int.ofNat 7575670, Int.negSucc 6212178, Int.ofNat 2864329, Int.negSucc 2385721, Int.ofNat 3129440, Int.negSucc 2031083, Int.negSucc 1358386, Int.ofNat 4102831,
    Int.negSucc 3999122, Int.ofNat 903323, Int.ofNat 2757443, Int.negSucc 3616988, Int.ofNat 1511823, Int.ofNat 2089585, Int.negSucc 3383712, Int.ofNat 976243,
    Int.ofNat 2480821, Int.negSucc 3100203, Int.negSucc 151624, Int.ofNat 2883054, Int.negSucc 2464510, Int.negSucc 3548479, Int.ofNat 3045843, Int.ofNat 5238414,
    Int.negSucc 232760, Int.negSucc 4380265, Int.negSucc 2499946, Int.ofNat 1089262, Int.ofNat 2057703, Int.ofNat 940236, Int.negSucc 138061, Int.negSucc 540394,
    Int.negSucc 506981, Int.negSucc 219842, Int.ofNat 47460, Int.ofNat 124884, Int.ofNat 104535, Int.ofNat 54518, Int.ofNat 7367, Int.negSucc 5796,
    Int.negSucc 6264, Int.negSucc 4613, Int.negSucc 1408, Int.negSucc 651, Int.negSucc 154, Int.negSucc 17, Int.negSucc 19, Int.ofNat 5
],
  [
    Int.negSucc 165966987636, Int.ofNat 347694642658, Int.negSucc 388069506336, Int.ofNat 434466818614, Int.negSucc 462623116348, Int.ofNat 451149552233, Int.negSucc 389967648664, Int.ofNat 285222270910,
    Int.negSucc 158019951957, Int.ofNat 36906947678, Int.ofNat 52848209237, Int.negSucc 98251836867, Int.ofNat 101777176265, Int.negSucc 77757625613, Int.ofNat 44518912523, Int.negSucc 16589623264,
    Int.ofNat 559473083, Int.ofNat 4435124533, Int.negSucc 3182752722, Int.ofNat 509934542, Int.ofNat 950330303, Int.negSucc 886324638, Int.ofNat 171546988, Int.ofNat 339947879,
    Int.negSucc 373674553, Int.ofNat 128550243, Int.ofNat 93283769, Int.negSucc 148212953, Int.ofNat 76496985, Int.ofNat 12971665, Int.negSucc 50589412, Int.ofNat 36348369,
    Int.negSucc 5517301, Int.negSucc 12529350, Int.ofNat 12354745, Int.negSucc 4266055, Int.negSucc 1259510, Int.ofNat 1303705, Int.ofNat 475576, Int.negSucc 512870,
    Int.negSucc 1398361, Int.ofNat 2727765, Int.negSucc 1403404, Int.negSucc 1130323, Int.ofNat 2537246, Int.negSucc 985355, Int.negSucc 1496349, Int.ofNat 1812196,
    Int.ofNat 506675, Int.negSucc 2368548, Int.ofNat 791221, Int.ofNat 1719573, Int.negSucc 3119903, Int.negSucc 2260250, Int.ofNat 4419431, Int.ofNat 4482398,
    Int.negSucc 2086130, Int.negSucc 4696099, Int.negSucc 1257211, Int.ofNat 1893198, Int.ofNat 1801467, Int.ofNat 541208, Int.negSucc 288767, Int.negSucc 625075,
    Int.negSucc 458436, Int.negSucc 88151, Int.ofNat 81125, Int.ofNat 117666, Int.ofNat 107254, Int.ofNat 33269, Int.negSucc 3479, Int.negSucc 2093,
    Int.negSucc 9112, Int.negSucc 3046, Int.negSucc 395, Int.negSucc 1248, Int.ofNat 472, Int.negSucc 302, Int.ofNat 114, Int.negSucc 42
],
  [
    Int.ofNat 83417023723, Int.negSucc 165132103264, Int.ofNat 153909225354, Int.negSucc 119812299715, Int.ofNat 53801207895, Int.ofNat 38753770488, Int.negSucc 136539290944, Int.ofNat 210845445904,
    Int.negSucc 239214144510, Int.ofNat 216152545069, Int.negSucc 154970312113, Int.ofNat 80371105253, Int.negSucc 16644014345, Int.negSucc 21934203034, Int.ofNat 34165794075, Int.negSucc 28431232190,
    Int.ofNat 16013341101, Int.negSucc 5384922953, Int.negSucc 102082312, Int.ofNat 1230620108, Int.negSucc 419564402, Int.negSucc 383765901, Int.ofNat 492258212, Int.negSucc 151204849,
    Int.negSucc 168298052, Int.ofNat 233693093, Int.negSucc 106874930, Int.negSucc 38972386, Int.ofNat 94325963, Int.negSucc 61068825, Int.ofNat 1217526, Int.ofNat 33611000,
    Int.negSucc 31049873, Int.ofNat 8974701, Int.ofNat 10140143, Int.negSucc 15545572, Int.ofNat 9093004, Int.ofNat 370639, Int.negSucc 6185116, Int.ofNat 6308654,
    Int.negSucc 2688013, Int.negSucc 910313, Int.ofNat 2957041, Int.negSucc 2750334, Int.ofNat 1017846, Int.ofNat 1153221, Int.negSucc 2532384, Int.ofNat 1828488,
    Int.ofNat 1115645, Int.negSucc 3188304, Int.ofNat 1381569, Int.ofNat 1460283, Int.negSucc 4146656, Int.negSucc 553535, Int.ofNat 5885916, Int.ofNat 2633665,
    Int.negSucc 3947109, Int.negSucc 3971239, Int.ofNat 72942, Int.ofNat 2119988, Int.ofNat 1557144, Int.ofNat 258410, Int.negSucc 598117, Int.negSucc 614048,
    Int.negSucc 276930, Int.negSucc 58564, Int.ofNat 103488, Int.ofNat 154483, Int.ofNat 66397, Int.ofNat 16984, Int.ofNat 3730, Int.negSucc 13107,
    Int.negSucc 4538, Int.negSucc 1609, Int.negSucc 1990, Int.ofNat 542, Int.negSucc 437, Int.ofNat 142, Int.negSucc 51, Int.ofNat 12
]
]

private def st_LHA_cc1_p3 : List (List Int) := [
  [
    Int.ofNat 91760330537, Int.negSucc 188456094453, Int.ofNat 199632416592, Int.negSucc 207763306799, Int.ofNat 202084221608, Int.negSucc 175389253332, Int.ofNat 127758669703, Int.negSucc 67232034347,
    Int.ofNat 6993008318, Int.ofNat 39734533657, Int.negSucc 64713988878, Int.ofNat 67330648705, Int.negSucc 53771927781, Int.ofNat 33499912704, Int.negSucc 15024072644, Int.ofNat 3053333796,
    Int.ofNat 1970897056, Int.negSucc 2368859004, Int.ofNat 1055028161, Int.ofNat 21381562, Int.negSucc 285251694, Int.ofNat 54061713, Int.ofNat 179172965, Int.negSucc 187721194,
    Int.ofNat 40398297, Int.ofNat 91639891, Int.negSucc 114362222, Int.ofNat 51131215, Int.ofNat 21886330, Int.negSucc 50843416, Int.ofNat 34329878, Int.negSucc 1043454,
    Int.negSucc 20429171, Int.ofNat 20874663, Int.negSucc 8043349, Int.negSucc 6038162, Int.ofNat 12092921, Int.negSucc 9491434, Int.ofNat 2125577, Int.ofNat 4814438,
    Int.negSucc 6999075, Int.ofNat 4863806, Int.negSucc 190635, Int.negSucc 3742028, Int.ofNat 4227366, Int.negSucc 1704455, Int.negSucc 1855766, Int.ofNat 3548306,
    Int.negSucc 1144425, Int.negSucc 2516168, Int.ofNat 2544888, Int.negSucc 303315, Int.negSucc 4087744, Int.ofNat 1840064, Int.ofNat 6027136, Int.ofNat 309907,
    Int.negSucc 4952912, Int.negSucc 2884264, Int.ofNat 1163135, Int.ofNat 2340052, Int.ofNat 1151950, Int.negSucc 242741, Int.negSucc 667032, Int.negSucc 484017,
    Int.negSucc 239280, Int.ofNat 21397, Int.ofNat 160188, Int.ofNat 114090, Int.ofNat 50767, Int.ofNat 15270, Int.negSucc 10516, Int.negSucc 8516,
    Int.negSucc 3233, Int.negSucc 2690, Int.negSucc 185, Int.negSucc 169, Int.negSucc 85, Int.ofNat 48, Int.negSucc 30, Int.ofNat 11
],
  [
    Int.ofNat 32926385254, Int.negSucc 69779430689, Int.ofNat 79845383462, Int.negSucc 91462952976, Int.ofNat 98721970388, Int.negSucc 96534057117, Int.ofNat 82672575192, Int.negSucc 58856008989,
    Int.ofNat 30287593701, Int.negSucc 3711905728, Int.negSucc 15179764164, Int.ofNat 23791187442, Int.negSucc 23171021125, Int.ofNat 16948049197, Int.negSucc 9361907932, Int.ofNat 3480044266,
    Int.negSucc 405746337, Int.negSucc 395244404, Int.ofNat 138301266, Int.ofNat 177739315, Int.negSucc 170286641, Int.negSucc 47589819, Int.ofNat 216687217, Int.negSucc 206509497,
    Int.ofNat 68525681, Int.ofNat 66343508, Int.negSucc 111749598, Int.ofNat 71522787, Int.negSucc 3666162, Int.negSucc 37813927, Int.ofNat 38615884, Int.negSucc 15499005,
    Int.negSucc 6615397, Int.ofNat 14729577, Int.negSucc 10836598, Int.ofNat 2238992, Int.ofNat 3666938, Int.negSucc 5443600, Int.ofNat 3920123, Int.negSucc 551697,
    Int.negSucc 2041810, Int.ofNat 3499250, Int.negSucc 2472125, Int.negSucc 489786, Int.ofNat 2580923, Int.negSucc 2780410, Int.ofNat 275387, Int.ofNat 2816871,
    Int.negSucc 2269593, Int.negSucc 1099217, Int.ofNat 2495219, Int.negSucc 1925382, Int.negSucc 2966728, Int.ofNat 4078957, Int.ofNat 5019700, Int.negSucc 2103081,
    Int.negSucc 5235092, Int.negSucc 1446258, Int.ofNat 2242233, Int.ofNat 2130382, Int.ofNat 487444, Int.negSucc 450854, Int.negSucc 668201, Int.negSucc 462376,
    Int.negSucc 91288, Int.ofNat 97106, Int.ofNat 133121, Int.ofNat 112578, Int.ofNat 34978, Int.negSucc 5456, Int.negSucc 5026, Int.negSucc 9479,
    Int.negSucc 3275, Int.negSucc 472, Int.negSucc 1050, Int.ofNat 407, Int.negSucc 254, Int.ofNat 102, Int.negSucc 38, Int.ofNat 11
],
  [
    Int.ofNat 43608009085, Int.negSucc 87434569245, Int.ofNat 90330368553, Int.negSucc 100284228253, Int.ofNat 118693229937, Int.negSucc 140279158915, Int.ofNat 154130275669, Int.negSucc 149307180975,
    Int.ofNat 121452078525, Int.negSucc 76007990396, Int.ofNat 25920326222, Int.ofNat 14692433738, Int.negSucc 36999235571, Int.ofNat 40458819284, Int.negSucc 31271844761, Int.ofNat 17978125885,
    Int.negSucc 7144852917, Int.ofNat 1339840291, Int.ofNat 275633662, Int.ofNat 54860302, Int.negSucc 508787961, Int.ofNat 422352929, Int.negSucc 11928891, Int.negSucc 291289415,
    Int.ofNat 295182455, Int.negSucc 102590507, Int.negSucc 81976915, Int.ofNat 139089832, Int.negSucc 83178970, Int.negSucc 1104258, Int.ofNat 47140745, Int.negSucc 41267886,
    Int.ofNat 10715581, Int.ofNat 12946404, Int.negSucc 17008278, Int.ofNat 6396655, Int.ofNat 4480891, Int.negSucc 8031642, Int.ofNat 4288932, Int.ofNat 2013148,
    Int.negSucc 4627541, Int.ofNat 3765826, Int.negSucc 683668, Int.negSucc 2571340, Int.ofNat 3048535, Int.negSucc 2138019, Int.negSucc 208392, Int.ofNat 3044260,
    Int.negSucc 2696232, Int.negSucc 595163, Int.ofNat 2394225, Int.negSucc 2853337, Int.negSucc 1458528, Int.ofNat 5753417, Int.ofNat 3171522, Int.negSucc 4513086,
    Int.negSucc 4505852, Int.ofNat 446764, Int.ofNat 2567040, Int.ofNat 1635153, Int.ofNat 122812, Int.negSucc 774334, Int.negSucc 654596, Int.negSucc 225769,
    Int.negSucc 48845, Int.ofNat 109885, Int.ofNat 178256, Int.ofNat 66189, Int.ofNat 9841, Int.ofNat 4314, Int.negSucc 15898, Int.negSucc 5782,
    Int.negSucc 411, Int.negSucc 2445, Int.ofNat 693, Int.negSucc 297, Int.ofNat 14, Int.ofNat 35, Int.negSucc 28, Int.ofNat 12
],
  [
    Int.negSucc 59688272525, Int.ofNat 123796945565, Int.negSucc 130992654929, Int.ofNat 126638771635, Int.negSucc 97446542233, Int.ofNat 40339520268, Int.ofNat 33930713126, Int.negSucc 104845135866,
    Int.ofNat 151517131594, Int.negSucc 162175958991, Int.ofNat 138747522846, Int.negSucc 94600857348, Int.ofNat 47379162695, Int.negSucc 11155299735, Int.negSucc 8170042098, Int.ofNat 12723233876,
    Int.negSucc 9019920689, Int.ofNat 3573898783, Int.negSucc 122752416, Int.negSucc 725024054, Int.ofNat 159317927, Int.ofNat 460611066, Int.negSucc 524452382, Int.ofNat 173842754,
    Int.ofNat 177140880, Int.negSucc 276477698, Int.ofNat 151935318, Int.ofNat 23046679, Int.negSucc 109410459, Int.ofNat 85771518, Int.negSucc 12700397, Int.negSucc 39871673,
    Int.ofNat 44182836, Int.negSucc 15666760, Int.negSucc 14904467, Int.ofNat 24951076, Int.negSucc 14575064, Int.negSucc 3433982, Int.ofNat 14380666, Int.negSucc 11685075,
    Int.ofNat 1564990, Int.ofNat 7566985, Int.negSucc 8962053, Int.ofNat 2674257, Int.ofNat 3822880, Int.negSucc 6607760, Int.ofNat 3516368, Int.ofNat 2669684,
    Int.negSucc 5367300, Int.ofNat 2313413, Int.ofNat 1835631, Int.negSucc 4754464, Int.ofNat 1692530, Int.ofNat 6639410, Int.negSucc 438844, Int.negSucc 5561488,
    Int.negSucc 2659753, Int.ofNat 1514534, Int.ofNat 2760801, Int.ofNat 1211341, Int.negSucc 656379, Int.negSucc 819977, Int.negSucc 347384, Int.negSucc 237443,
    Int.ofNat 6975, Int.ofNat 224084, Int.ofNat 112928, Int.ofNat 28378, Int.ofNat 26756, Int.negSucc 17217, Int.negSucc 14581, Int.ofNat 2371,
    Int.negSucc 5088, Int.ofNat 165, Int.ofNat 616, Int.negSucc 793, Int.ofNat 490, Int.negSucc 232, Int.ofNat 89, Int.negSucc 29
],
  [
    Int.negSucc 105875389110, Int.ofNat 213812315051, Int.negSucc 220149263391, Int.ofNat 229918929101, Int.negSucc 238808370750, Int.ofNat 238383946459, Int.negSucc 219128617390, Int.ofNat 176001878556,
    Int.negSucc 112917002540, Int.ofNat 42719081939, Int.ofNat 17927510786, Int.negSucc 55951733483, Int.ofNat 67302701972, Int.negSucc 57500570810, Int.ofNat 37555028762, Int.negSucc 18135913155,
    Int.ofNat 5365892266, Int.ofNat 13545394, Int.negSucc 663298175, Int.negSucc 187347954, Int.ofNat 619814042, Int.negSucc 321573935, Int.negSucc 177700119, Int.ofNat 385890271,
    Int.negSucc 238372981, Int.negSucc 26527521, Int.ofNat 171631481, Int.negSucc 138842751, Int.ofNat 21226692, Int.ofNat 64884877, Int.negSucc 70873614, Int.ofNat 23421960,
    Int.ofNat 24900303, Int.negSucc 40639133, Int.ofNat 23552594, Int.ofNat 4356316, Int.negSucc 22365129, Int.ofNat 20995838, Int.negSucc 6253248, Int.negSucc 8421229,
    Int.ofNat 14001973, Int.negSucc 8111670, Int.negSucc 1987295, Int.ofNat 7192551, Int.negSucc 5805745, Int.negSucc 798111, Int.ofNat 5097344, Int.negSucc 3002753,
    Int.negSucc 1903108, Int.ofNat 3788253, Int.negSucc 1936536, Int.negSucc 2758715, Int.ofNat 4682104, Int.ofNat 4380971, Int.negSucc 2932031, Int.negSucc 5407133,
    Int.negSucc 1173230, Int.ofNat 2959711, Int.ofNat 2503449, Int.ofNat 28227, Int.negSucc 829052, Int.negSucc 573785, Int.negSucc 406661, Int.negSucc 109083,
    Int.ofNat 171548, Int.ofNat 156013, Int.ofNat 80725, Int.ofNat 42578, Int.negSucc 7646, Int.negSucc 17481, Int.negSucc 3826, Int.negSucc 3540,
    Int.negSucc 1819, Int.ofNat 634, Int.negSucc 314, Int.negSucc 61, Int.ofNat 141, Int.negSucc 107, Int.ofNat 56, Int.negSucc 24
],
  [
    Int.ofNat 20376887926, Int.negSucc 42477824252, Int.ofNat 42960274138, Int.negSucc 31649445081, Int.ofNat 318345712, Int.ofNat 49570116492, Int.negSucc 105293591310, Int.ofNat 148293003516,
    Int.negSucc 163354493719, Int.ofNat 146095840631, Int.negSucc 104600510832, Int.ofNat 54745754243, Int.negSucc 12383333760, Int.negSucc 13157574779, Int.ofNat 21220466680, Int.negSucc 17509049752,
    Int.ofNat 9582396499, Int.negSucc 3002045875, Int.negSucc 174354896, Int.ofNat 633675972, Int.negSucc 43510156, Int.negSucc 372010020, Int.ofNat 293428820, Int.ofNat 7746301,
    Int.negSucc 194966235, Int.ofNat 162887771, Int.negSucc 19270723, Int.negSucc 86885935, Int.ofNat 93012425, Int.negSucc 32973337, Int.negSucc 26115460, Int.ofNat 45181983,
    Int.negSucc 27174778, Int.negSucc 1969603, Int.ofNat 19165096, Int.negSucc 18186013, Int.ofNat 5118632, Int.ofNat 7701066, Int.negSucc 11989893, Int.ofNat 7206052,
    Int.ofNat 1971286, Int.negSucc 7600516, Int.ofNat 6168396, Int.negSucc 859644, Int.negSucc 4192716, Int.ofNat 3692974, Int.ofNat 202391, Int.negSucc 2609993,
    Int.ofNat 847197, Int.ofNat 1734158, Int.negSucc 2387747, Int.negSucc 160709, Int.ofNat 5206948, Int.ofNat 2145337, Int.negSucc 4974349, Int.negSucc 4707382,
    Int.ofNat 1235605, Int.ofNat 3567911, Int.ofNat 1340896, Int.negSucc 562432, Int.negSucc 809135, Int.negSucc 570186, Int.negSucc 245106, Int.ofNat 52485,
    Int.ofNat 163757, Int.ofNat 138479, Int.ofNat 72131, Int.ofNat 11189, Int.negSucc 16183, Int.negSucc 11179, Int.negSucc 3695, Int.negSucc 3431,
    Int.ofNat 77, Int.ofNat 170, Int.negSucc 457, Int.ofNat 339, Int.negSucc 181, Int.ofNat 74, Int.negSucc 25, Int.ofNat 6
],
  [
    Int.ofNat 71487846729, Int.negSucc 148323653830, Int.ofNat 160440784799, Int.negSucc 169426389325, Int.ofNat 164189286622, Int.negSucc 137949347639, Int.ofNat 91888463921, Int.negSucc 35206378843,
    Int.negSucc 18478067912, Int.ofNat 56657446320, Int.negSucc 72755432567, Int.ofNat 68027834745, Int.negSucc 49926614195, Int.ofNat 28112974567, Int.negSucc 10333375172, Int.ofNat 85536112,
    Int.ofNat 3256133792, Int.negSucc 2578193459, Int.ofNat 842716560, Int.ofNat 251257580, Int.negSucc 411068509, Int.ofNat 113596597, Int.ofNat 127917582, Int.negSucc 130956365,
    Int.ofNat 1106656, Int.ofNat 92919335, Int.negSucc 82339255, Int.ofNat 10245864, Int.ofNat 47545112, Int.negSucc 54767001, Int.ofNat 25740821, Int.ofNat 5163624,
    Int.negSucc 17201571, Int.ofNat 12181166, Int.negSucc 2868036, Int.negSucc 1147295, Int.negSucc 614398, Int.ofNat 3184421, Int.negSucc 2785269, Int.negSucc 848864,
    Int.ofNat 4525461, Int.negSucc 5328009, Int.ofNat 2449449, Int.ofNat 1690804, Int.negSucc 4335365, Int.ofNat 2843659, Int.ofNat 675080, Int.negSucc 3417276,
    Int.ofNat 1450103, Int.ofNat 2065541, Int.negSucc 3082683, Int.ofNat 1644954, Int.ofNat 5939218, Int.negSucc 1315950, Int.negSucc 6506411, Int.negSucc 2043084,
    Int.ofNat 3004243, Int.ofNat 3007682, Int.ofNat 490781, Int.negSucc 1081149, Int.negSucc 828134, Int.negSucc 255702, Int.negSucc 147715, Int.ofNat 65417,
    Int.ofNat 239646, Int.ofNat 101347, Int.ofNat 15953, Int.ofNat 19994, Int.negSucc 24942, Int.negSucc 13875, Int.ofNat 5201, Int.negSucc 6758,
    Int.ofNat 1545, Int.ofNat 574, Int.negSucc 1176, Int.ofNat 919, Int.negSucc 520, Int.ofNat 236, Int.negSucc 92, Int.ofNat 30
],
  [
    Int.ofNat 28278243804, Int.negSucc 54549789772, Int.ofNat 52222216105, Int.negSucc 57511608403, Int.ofNat 75532072863, Int.negSucc 102908553786, Int.ofNat 127876619835, Int.negSucc 136406160954,
    Int.ofNat 120364293246, Int.negSucc 82418488507, Int.ofNat 34699804120, Int.ofNat 7601811674, Int.negSucc 33560441712, Int.ofNat 40576943487, Int.negSucc 33576992165, Int.ofNat 20809004226,
    Int.negSucc 9285592932, Int.ofNat 2313797145, Int.ofNat 305334446, Int.negSucc 484099362, Int.ofNat 40341068, Int.ofNat 158721865, Int.negSucc 73241242, Int.negSucc 43009952,
    Int.ofNat 45900478, Int.ofNat 24222800, Int.negSucc 67732060, Int.ofNat 44307137, Int.ofNat 9798106, Int.negSucc 42021123, Int.ofNat 32849168, Int.negSucc 2926100,
    Int.negSucc 17316323, Int.ofNat 15441512, Int.negSucc 133859, Int.negSucc 10706396, Int.ofNat 8560753, Int.ofNat 2220814, Int.negSucc 10921630, Int.ofNat 9382365,
    Int.negSucc 307623, Int.negSucc 8771002, Int.ofNat 10245126, Int.negSucc 3561740, Int.negSucc 4784334, Int.ofNat 7887523, Int.negSucc 4218156, Int.negSucc 3245915,
    Int.ofNat 5026843, Int.negSucc 1273932, Int.negSucc 2403478, Int.ofNat 5371192, Int.ofNat 3075177, Int.negSucc 4774160, Int.negSucc 5148338, Int.ofNat 266310,
    Int.ofNat 3988154, Int.ofNat 2329900, Int.negSucc 929774, Int.negSucc 1175522, Int.negSucc 305851, Int.negSucc 333425, Int.negSucc 79387, Int.ofNat 291303,
    Int.ofNat 132226, Int.ofNat 37172, Int.ofNat 61577, Int.negSucc 29343, Int.negSucc 26337, Int.ofNat 9399, Int.negSucc 9685, Int.ofNat 4,
    Int.ofNat 2230, Int.negSucc 2054, Int.ofNat 1077, Int.negSucc 383, Int.ofNat 76, Int.ofNat 8, Int.negSucc 17, Int.ofNat 8
]
]

private def st_LHA_cc1_p4 : List (List Int) := [
  [
    Int.negSucc 27790557707, Int.ofNat 59110795997, Int.negSucc 66558587582, Int.ofNat 70239527717, Int.negSucc 62225428025, Int.ofNat 38934746924, Int.negSucc 3582173840, Int.negSucc 34812794198,
    Int.ofNat 65331111406, Int.negSucc 79926919254, Int.ofNat 76638566963, Int.negSucc 59768313412, Int.ofNat 37250179167, Int.negSucc 16857323596, Int.ofNat 3257107024, Int.ofNat 2855816324,
    Int.negSucc 3646101442, Int.ofNat 2134855113, Int.negSucc 567074887, Int.negSucc 175987892, Int.ofNat 233256101, Int.negSucc 70839686, Int.negSucc 12309048, Int.negSucc 8916168,
    Int.ofNat 36330358, Int.negSucc 11131769, Int.negSucc 40117242, Int.ofNat 61219643, Int.negSucc 32252693, Int.negSucc 19494199, Int.ofNat 50148323, Int.negSucc 40834216,
    Int.ofNat 5068715, Int.ofNat 27241897, Int.negSucc 34245446, Int.ofNat 17730138, Int.ofNat 6741019, Int.negSucc 20121518, Int.ofNat 15764411, Int.negSucc 2130180,
    Int.negSucc 9722500, Int.ofNat 9896842, Int.negSucc 1660384, Int.negSucc 5305408, Int.ofNat 6330713, Int.negSucc 706391, Int.negSucc 4965922, Int.ofNat 3003647,
    Int.ofNat 323056, Int.negSucc 1824008, Int.ofNat 2361199, Int.ofNat 3508505, Int.ofNat 83991, Int.negSucc 5308860, Int.negSucc 4328433, Int.ofNat 3175736,
    Int.ofNat 4580569, Int.negSucc 88877, Int.negSucc 1405961, Int.negSucc 446806, Int.negSucc 557358, Int.negSucc 221533, Int.ofNat 308895, Int.ofNat 125774,
    Int.ofNat 62064, Int.ofNat 124744, Int.negSucc 24052, Int.negSucc 43714, Int.ofNat 14193, Int.negSucc 11559, Int.negSucc 4807, Int.ofNat 5663,
    Int.negSucc 3231, Int.ofNat 741, Int.ofNat 350, Int.negSucc 493, Int.ofNat 319, Int.negSucc 152, Int.ofNat 58, Int.negSucc 19
],
  [
    Int.negSucc 25558835386, Int.ofNat 49990221085, Int.negSucc 48045414851, Int.ofNat 48362982291, Int.negSucc 52902694885, Int.ofNat 60324852383, Int.negSucc 66107746292, Int.ofNat 65020734319,
    Int.negSucc 54333377579, Int.ofNat 35638298323, Int.negSucc 14150973640, Int.negSucc 3976828440, Int.ofNat 14594647789, Int.negSucc 17071106355, Int.ofNat 13792790318, Int.negSucc 8335562063,
    Int.ofNat 3584204156, Int.negSucc 799432776, Int.negSucc 200466996, Int.ofNat 240159979, Int.negSucc 46323933, Int.negSucc 58368616, Int.ofNat 66976345, Int.negSucc 58720939,
    Int.ofNat 63134947, Int.negSucc 54420300, Int.ofNat 13819524, Int.ofNat 39783006, Int.negSucc 69477169, Int.ofNat 54273210, Int.negSucc 9748253, Int.negSucc 32573949,
    Int.ofNat 46617081, Int.negSucc 29724821, Int.ofNat 173245, Int.ofNat 22949906, Int.negSucc 25970254, Int.ofNat 12892644, Int.ofNat 3996726, Int.negSucc 14766981,
    Int.ofNat 12344365, Int.negSucc 3565468, Int.negSucc 4186386, Int.ofNat 7553191, Int.negSucc 3930220, Int.ofNat 30088, Int.ofNat 1109531, Int.negSucc 3039726,
    Int.ofNat 2054640, Int.ofNat 548653, Int.ofNat 193399, Int.ofNat 4355658, Int.negSucc 2218222, Int.negSucc 7782090, Int.ofNat 148289, Int.ofNat 5506344,
    Int.ofNat 1855706, Int.negSucc 932252, Int.negSucc 1019578, Int.negSucc 823768, Int.negSucc 176179, Int.ofNat 180702, Int.ofNat 57567, Int.ofNat 154417,
    Int.ofNat 160475, Int.negSucc 17308, Int.negSucc 26805, Int.negSucc 188, Int.negSucc 15595, Int.negSucc 865, Int.ofNat 1076, Int.negSucc 1031,
    Int.ofNat 411, Int.negSucc 219, Int.ofNat 216, Int.negSucc 198, Int.ofNat 137, Int.negSucc 76, Int.ofNat 33, Int.negSucc 13
],
  [
    Int.ofNat 3726913812, Int.negSucc 6448063809, Int.ofNat 3917409580, Int.negSucc 1050066432, Int.negSucc 911721913, Int.ofNat 1308632686, Int.negSucc 329283473, Int.negSucc 1207847237,
    Int.ofNat 2373343188, Int.negSucc 2615329113, Int.ofNat 1953311632, Int.negSucc 834091753, Int.negSucc 199333767, Int.ofNat 795963610, Int.negSucc 905593482, Int.ofNat 698514557,
    Int.negSucc 406994357, Int.ofNat 192446563, Int.negSucc 102776508, Int.ofNat 100462846, Int.negSucc 119948622, Int.ofNat 113252557, Int.negSucc 66199333, Int.negSucc 3675086,
    Int.ofNat 66801539, Int.negSucc 96339021, Int.ofNat 84080432, Int.negSucc 41269058, Int.negSucc 9018035, Int.ofNat 43284041, Int.negSucc 51956565, Int.ofNat 37217088,
    Int.negSucc 12217108, Int.negSucc 9843024, Int.ofNat 21912929, Int.negSucc 20751974, Int.ofNat 12093887, Int.negSucc 434950, Int.negSucc 8419886, Int.ofNat 9865325,
    Int.negSucc 6879555, Int.ofNat 307748, Int.ofNat 4970425, Int.negSucc 4655998, Int.ofNat 2575246, Int.ofNat 2025200, Int.negSucc 5269755, Int.ofNat 2229588,
    Int.ofNat 1930817, Int.negSucc 3357852, Int.ofNat 4704777, Int.ofNat 2202631, Int.negSucc 7701303, Int.negSucc 3902358, Int.ofNat 3981743, Int.ofNat 4112792,
    Int.ofNat 634518, Int.negSucc 1614455, Int.negSucc 1307465, Int.negSucc 80273, Int.ofNat 44956, Int.negSucc 56805, Int.ofNat 233646, Int.ofNat 192299,
    Int.ofNat 2184, Int.ofNat 3460, Int.negSucc 14168, Int.negSucc 23907, Int.ofNat 2702, Int.negSucc 2396, Int.negSucc 165, Int.ofNat 553,
    Int.negSucc 607, Int.ofNat 568, Int.negSucc 448, Int.ofNat 290, Int.negSucc 158, Int.ofNat 72, Int.negSucc 29, Int.ofNat 9
],
  [
    Int.negSucc 15913677159, Int.ofNat 28716652390, Int.negSucc 22131879523, Int.ofNat 18311759764, Int.negSucc 22383082817, Int.ofNat 34398080352, Int.negSucc 48751045152, Int.ofNat 57353543634,
    Int.negSucc 54402936273, Int.ofNat 39664316212, Int.negSucc 18358802787, Int.negSucc 1941595765, Int.ofNat 15244407441, Int.negSucc 19568738076, Int.ofNat 16846404819, Int.negSucc 10940933588,
    Int.ofNat 5325684629, Int.negSucc 1748211200, Int.ofNat 232387975, Int.ofNat 75668946, Int.negSucc 23058960, Int.ofNat 19215377, Int.negSucc 86899640, Int.ofNat 120204594,
    Int.negSucc 71683809, Int.negSucc 13363228, Int.ofNat 69478533, Int.negSucc 68906958, Int.ofNat 32412166, Int.ofNat 3152181, Int.negSucc 18261666, Int.ofNat 14410953,
    Int.negSucc 7208055, Int.ofNat 5798888, Int.negSucc 8399087, Int.ofNat 9079783, Int.negSucc 1136815, Int.negSucc 10029005, Int.ofNat 16428490, Int.negSucc 12960443,
    Int.negSucc 322056, Int.ofNat 12027329, Int.negSucc 14070174, Int.ofNat 7205943, Int.ofNat 4863437, Int.negSucc 9857551, Int.ofNat 5311802, Int.ofNat 1620330,
    Int.negSucc 4628053, Int.ofNat 3164706, Int.ofNat 3630325, Int.negSucc 4353255, Int.negSucc 5633314, Int.negSucc 357413, Int.ofNat 4925071, Int.ofNat 3641654,
    Int.negSucc 1659282, Int.negSucc 2215238, Int.ofNat 20328, Int.negSucc 28032, Int.negSucc 267018, Int.ofNat 330390, Int.ofNat 230374, Int.negSucc 19309,
    Int.ofNat 68825, Int.negSucc 4685, Int.negSucc 58967, Int.ofNat 10781, Int.ofNat 1885, Int.negSucc 8334, Int.ofNat 4300, Int.negSucc 311,
    Int.negSucc 968, Int.ofNat 654, Int.negSucc 123, Int.negSucc 128, Int.ofNat 150, Int.negSucc 96, Int.ofNat 45, Int.negSucc 18
],
  [
    Int.ofNat 23072170255, Int.negSucc 46855815466, Int.ofNat 48424371788, Int.negSucc 49137079101, Int.ofNat 46346032038, Int.negSucc 37345795489, Int.ofNat 20888110888, Int.ofNat 1446821337,
    Int.negSucc 25094976779, Int.ofNat 44051433036, Int.negSucc 53471010967, Int.ofNat 51865625894, Int.negSucc 41614324709, Int.ofNat 27542850648, Int.negSucc 14525499240, Int.ofNat 5517534546,
    Int.negSucc 972499290, Int.negSucc 406319635, Int.ofNat 358956540, Int.negSucc 91123076, Int.ofNat 17251018, Int.negSucc 57466748, Int.ofNat 53634569, Int.ofNat 20357699,
    Int.negSucc 84055004, Int.ofNat 75304825, Int.negSucc 9324476, Int.negSucc 48744878, Int.ofNat 52936727, Int.negSucc 10380312, Int.negSucc 36920976, Int.ofNat 50516965,
    Int.negSucc 25601395, Int.negSucc 14119081, Int.ofNat 38472690, Int.negSucc 32656979, Int.ofNat 6923261, Int.ofNat 17548157, Int.negSucc 23534968, Int.ofNat 10899499,
    Int.ofNat 6118115, Int.negSucc 13186188, Int.ofNat 7280627, Int.ofNat 4105004, Int.negSucc 8785091, Int.ofNat 4794282, Int.ofNat 2512853, Int.negSucc 4826391,
    Int.ofNat 3787897, Int.ofNat 332874, Int.negSucc 1301511, Int.negSucc 2474741, Int.negSucc 5785590, Int.ofNat 2677583, Int.ofNat 7398626, Int.negSucc 559926,
    Int.negSucc 3272188, Int.negSucc 35245, Int.negSucc 165828, Int.negSucc 492907, Int.ofNat 512825, Int.ofNat 216161, Int.negSucc 110172, Int.ofNat 197102,
    Int.ofNat 31949, Int.negSucc 128504, Int.ofNat 24812, Int.ofNat 17916, Int.negSucc 28636, Int.ofNat 10150, Int.ofNat 4291, Int.negSucc 6963,
    Int.ofNat 3702, Int.negSucc 474, Int.negSucc 875, Int.ofNat 924, Int.negSucc 572, Int.ofNat 268, Int.negSucc 104, Int.ofNat 33
],
  [
    Int.ofNat 30103523418, Int.negSucc 56518588409, Int.ofNat 48835570296, Int.negSucc 44880527627, Int.ofNat 51101966972, Int.negSucc 67701792744, Int.ofNat 87666830977, Int.negSucc 100450299595,
    Int.ofNat 97902270883, Int.negSucc 78728589955, Int.ofNat 48921315542, Int.negSucc 18270913220, Int.negSucc 4619011190, Int.ofNat 15881832668, Int.negSucc 16888221028, Int.ofNat 12130612280,
    Int.negSucc 6266383368, Int.ofNat 2095754381, Int.negSucc 198211596, Int.negSucc 198607213, Int.ofNat 84948320, Int.negSucc 8649161, Int.ofNat 37599107, Int.negSucc 52058177,
    Int.negSucc 5276483, Int.ofNat 79120340, Int.negSucc 91500563, Int.ofNat 29193357, Int.ofNat 54241591, Int.negSucc 91828365, Int.ofNat 61493655, Int.ofNat 8020473,
    Int.negSucc 64890905, Int.ofNat 73175243, Int.negSucc 35355979, Int.negSucc 19108152, Int.ofNat 52970058, Int.negSucc 48437082, Int.ofNat 15833815, Int.ofNat 20474817,
    Int.negSucc 35000008, Int.ofNat 24392246, Int.negSucc 1623311, Int.negSucc 15906155, Int.ofNat 17119698, Int.negSucc 6701097, Int.negSucc 3463267, Int.ofNat 10045092,
    Int.negSucc 5580223, Int.negSucc 1450686, Int.ofNat 3874477, Int.negSucc 9326633, Int.negSucc 1986478, Int.ofNat 9778235, Int.ofNat 1676861, Int.negSucc 3354939,
    Int.negSucc 561657, Int.negSucc 758229, Int.negSucc 401323, Int.ofNat 793946, Int.negSucc 16931, Int.negSucc 174668, Int.ofNat 399228, Int.ofNat 29618,
    Int.negSucc 189028, Int.ofNat 54211, Int.ofNat 17544, Int.negSucc 45080, Int.ofNat 18030, Int.ofNat 5837, Int.negSucc 10580, Int.ofNat 5341,
    Int.negSucc 316, Int.negSucc 1497, Int.ofNat 1305, Int.negSucc 667, Int.ofNat 234, Int.negSucc 53, Int.ofNat 1, Int.ofNat 4
],
  [
    Int.negSucc 31176632416, Int.ofNat 61552678790, Int.negSucc 59509484217, Int.ofNat 56770417073, Int.negSucc 53023944714, Int.ofNat 46673155946, Int.negSucc 35711100275, Int.ofNat 19454185677,
    Int.ofNat 168405612, Int.negSucc 18887929855, Int.ofNat 31966672804, Int.negSucc 36526663834, Int.ofNat 32879975343, Int.negSucc 24096284633, Int.ofNat 14237526141, Int.negSucc 6434664361,
    Int.ofNat 1891169648, Int.negSucc 104726197, Int.negSucc 173013105, Int.ofNat 14009866, Int.ofNat 83718746, Int.negSucc 78015621, Int.ofNat 65271335, Int.negSucc 77109731,
    Int.ofNat 67631100, Int.negSucc 2570290, Int.negSucc 88927799, Int.ofNat 141514943, Int.negSucc 112981964, Int.ofNat 22546877, Int.ofNat 71973170, Int.negSucc 113938931,
    Int.ofNat 86944611, Int.negSucc 17959136, Int.negSucc 47854542, Int.ofNat 71914282, Int.negSucc 49667714, Int.ofNat 2879578, Int.ofNat 35515555, Int.negSucc 41323317,
    Int.ofNat 20229439, Int.ofNat 10059954, Int.negSucc 26591824, Int.ofNat 19716607, Int.negSucc 2283143, Int.negSucc 13133556, Int.ofNat 17054086, Int.negSucc 4549437,
    Int.negSucc 5790783, Int.ofNat 8737101, Int.negSucc 8466254, Int.negSucc 6870237, Int.ofNat 8816194, Int.ofNat 4516268, Int.negSucc 1755895, Int.negSucc 1543717,
    Int.negSucc 1790207, Int.negSucc 65932, Int.ofNat 1045737, Int.negSucc 296211, Int.negSucc 192812, Int.ofNat 535805, Int.ofNat 45133, Int.negSucc 196752,
    Int.ofNat 44706, Int.ofNat 18765, Int.negSucc 43308, Int.ofNat 6076, Int.ofNat 15097, Int.negSucc 10065, Int.negSucc 1180, Int.ofNat 5681,
    Int.negSucc 4041, Int.ofNat 1090, Int.ofNat 565, Int.negSucc 886, Int.ofNat 630, Int.negSucc 326, Int.ofNat 134, Int.negSucc 47
],
  [
    Int.negSucc 15211032929, Int.ofNat 30177074479, Int.negSucc 30071497067, Int.ofNat 31448292203, Int.negSucc 35136517663, Int.ofNat 40422352936, Int.negSucc 45013157066, Int.ofNat 46095192463,
    Int.negSucc 41870255840, Int.ofNat 32612264789, Int.negSucc 20611876605, Int.ofNat 9068465837, Int.negSucc 615383388, Int.negSucc 3687310725, Int.ofNat 4441991701, Int.negSucc 3204695148,
    Int.ofNat 1540362368, Int.negSucc 373435308, Int.negSucc 107562257, Int.ofNat 155400262, Int.negSucc 77007661, Int.ofNat 23973787, Int.ofNat 3992130, Int.negSucc 49068862,
    Int.ofNat 108017892, Int.negSucc 138434731, Int.ofNat 102398715, Int.negSucc 11123979, Int.negSucc 85119285, Int.ofNat 133838564, Int.negSucc 110895733, Int.ofNat 37709620,
    Int.ofNat 44150128, Int.negSucc 91511197, Int.ofNat 84366897, Int.negSucc 36760760, Int.negSucc 22981041, Int.ofNat 57987835, Int.negSucc 53265172, Int.ofNat 20777357,
    Int.ofNat 18541312, Int.negSucc 35609044, Int.ofNat 25620974, Int.negSucc 3866510, Int.negSucc 16776989, Int.ofNat 18612315, Int.negSucc 4156696, Int.negSucc 5975293,
    Int.ofNat 9896479, Int.negSucc 5741001, Int.negSucc 8545352, Int.ofNat 5243062, Int.ofNat 5461833, Int.ofNat 1717684, Int.negSucc 1774502, Int.negSucc 3667711,
    Int.ofNat 160867, Int.ofNat 1556260, Int.negSucc 636418, Int.negSucc 262354, Int.ofNat 708070, Int.ofNat 39913, Int.negSucc 211686, Int.ofNat 74224,
    Int.ofNat 12913, Int.negSucc 66388, Int.ofNat 10300, Int.ofNat 27385, Int.negSucc 19853, Int.negSucc 1434, Int.ofNat 11192, Int.negSucc 8597,
    Int.ofNat 2662, Int.ofNat 974, Int.negSucc 1829, Int.ofNat 1367, Int.negSucc 728, Int.ofNat 310, Int.negSucc 111, Int.ofNat 33
]
]

private def st_LHA_cc1_p5 : List (List Int) := [
  [
    Int.ofNat 7068118368, Int.negSucc 15762042705, Int.ofNat 19037688156, Int.negSucc 20232367074, Int.ofNat 15999283854, Int.negSucc 5708086307, Int.negSucc 7886423167, Int.ofNat 20010053665,
    Int.negSucc 26369839330, Int.ofNat 25267365176, Int.negSucc 18166677187, Int.ofNat 8603689242, Int.negSucc 254371248, Int.negSucc 4659526689, Int.ofNat 5910320562, Int.negSucc 4713542627,
    Int.ofNat 2700157634, Int.negSucc 1044851874, Int.ofNat 163580078, Int.ofNat 106141242, Int.negSucc 112747976, Int.ofNat 98838303, Int.negSucc 124485695, Int.ofNat 138336980,
    Int.negSucc 97119954, Int.ofNat 6087653, Int.ofNat 84126798, Int.negSucc 129174096, Int.ofNat 115010786, Int.negSucc 56813076, Int.negSucc 10120741, Int.ofNat 59869067,
    Int.negSucc 73649523, Int.ofNat 52086148, Int.negSucc 11541498, Int.negSucc 28980945, Int.ofNat 45123370, Int.negSucc 33364061, Int.ofNat 4251117, Int.ofNat 23987042,
    Int.negSucc 29775562, Int.ofNat 15162380, Int.ofNat 6411800, Int.negSucc 21440171, Int.ofNat 16108555, Int.negSucc 1010395, Int.negSucc 9056362, Int.ofNat 10911383,
    Int.negSucc 4281308, Int.negSucc 5280360, Int.ofNat 1529415, Int.ofNat 2512417, Int.ofNat 6298786, Int.negSucc 234394, Int.negSucc 6249920, Int.ofNat 40926,
    Int.ofNat 2164067, Int.negSucc 1015728, Int.negSucc 142409, Int.ofNat 836008, Int.negSucc 157332, Int.negSucc 107848, Int.ofNat 186668, Int.negSucc 91692,
    Int.negSucc 83764, Int.ofNat 58008, Int.ofNat 9431, Int.negSucc 29487, Int.ofNat 11501, Int.ofNat 6724, Int.negSucc 10366, Int.ofNat 5482,
    Int.negSucc 547, Int.negSucc 1516, Int.ofNat 1546, Int.negSucc 955, Int.ofNat 450, Int.negSucc 176, Int.ofNat 58, Int.negSucc 17
],
  [
    Int.ofNat 14995025225, Int.negSucc 30459461255, Int.ofNat 31849841446, Int.negSucc 33805690069, Int.ofNat 35108092386, Int.negSucc 33668103884, Int.ofNat 27446607342, Int.negSucc 15862013083,
    Int.ofNat 699195874, Int.ofNat 14291084937, Int.negSucc 25016749537, Int.ofNat 28968587950, Int.negSucc 26276300293, Int.ofNat 19350019585, Int.negSucc 11446340160, Int.ofNat 5120492290,
    Int.negSucc 1397609582, Int.negSucc 77973460, Int.ofNat 297886980, Int.negSucc 144255104, Int.ofNat 42944880, Int.negSucc 35925158, Int.ofNat 26871108, Int.ofNat 29527954,
    Int.negSucc 100212457, Int.ofNat 130004409, Int.negSucc 102741839, Int.ofNat 42189454, Int.ofNat 16651046, Int.negSucc 53755550, Int.ofNat 68216450, Int.negSucc 63601821,
    Int.ofNat 43265104, Int.negSucc 10036643, Int.negSucc 26346240, Int.ofNat 49580133, Int.negSucc 48675864, Int.ofNat 23594982, Int.ofNat 9427357, Int.negSucc 31196693,
    Int.ofNat 31163664, Int.negSucc 13709065, Int.negSucc 6697365, Int.ofNat 16119171, Int.negSucc 12960096, Int.ofNat 2741191, Int.ofNat 5103376, Int.negSucc 8044493,
    Int.ofNat 2873800, Int.ofNat 715023, Int.negSucc 4237615, Int.ofNat 10264080, Int.ofNat 3372340, Int.negSucc 8729194, Int.negSucc 657850, Int.ofNat 2442775,
    Int.negSucc 1231427, Int.ofNat 399897, Int.ofNat 729894, Int.negSucc 619985, Int.ofNat 244833, Int.ofNat 358452, Int.negSucc 344820, Int.negSucc 57974,
    Int.ofNat 151795, Int.negSucc 54460, Int.negSucc 34422, Int.ofNat 42173, Int.negSucc 10803, Int.negSucc 10941, Int.ofNat 12781, Int.negSucc 5928,
    Int.ofNat 218, Int.ofNat 1892, Int.negSucc 1786, Int.ofNat 1073, Int.negSucc 503, Int.ofNat 195, Int.negSucc 66, Int.ofNat 19
],
  [
    Int.ofNat 13913620804, Int.negSucc 23348057540, Int.ofNat 13636766366, Int.negSucc 7379354042, Int.ofNat 12378350553, Int.negSucc 30171020589, Int.ofNat 54542936589, Int.negSucc 74788229607,
    Int.ofNat 81552432332, Int.negSucc 71660775716, Int.ofNat 49243279022, Int.negSucc 22950415213, Int.ofNat 1321309963, Int.ofNat 10907312046, Int.negSucc 13829702166, Int.ofNat 10844474071,
    Int.negSucc 6059621884, Int.ofNat 2273998893, Int.negSucc 366028992, Int.negSucc 130427011, Int.ofNat 58935613, Int.ofNat 25764162, Int.ofNat 8836742, Int.negSucc 72298889,
    Int.ofNat 80574227, Int.negSucc 39652154, Int.negSucc 1493636, Int.ofNat 13933375, Int.negSucc 11474174, Int.ofNat 15976564, Int.negSucc 31913733, Int.ofNat 41441449,
    Int.negSucc 26538918, Int.negSucc 8365236, Int.ofNat 42221041, Int.negSucc 49726842, Int.ofNat 25691224, Int.ofNat 12525273, Int.negSucc 40056654, Int.ofNat 37752867,
    Int.negSucc 12398079, Int.negSucc 17766340, Int.ofNat 31651029, Int.negSucc 21809323, Int.ofNat 737939, Int.ofNat 16777224, Int.negSucc 20929491, Int.ofNat 6572144,
    Int.ofNat 5272664, Int.negSucc 11496533, Int.ofNat 11777086, Int.ofNat 7729605, Int.negSucc 9668775, Int.negSucc 1873041, Int.ofNat 1733662, Int.negSucc 960180,
    Int.ofNat 1454730, Int.ofNat 176805, Int.negSucc 1230413, Int.ofNat 877493, Int.ofNat 493727, Int.negSucc 704668, Int.ofNat 37513, Int.ofNat 259073,
    Int.negSucc 156837, Int.negSucc 27977, Int.ofNat 83258, Int.negSucc 36922, Int.negSucc 11926, Int.ofNat 23601, Int.negSucc 12852, Int.ofNat 1316,
    Int.ofNat 3351, Int.negSucc 3211, Int.ofNat 1752, Int.negSucc 662, Int.ofNat 162, Int.negSucc 10, Int.negSucc 15, Int.ofNat 9
],
  [
    Int.negSucc 33307974532, Int.ofNat 63790473369, Int.negSucc 57752471238, Int.ofNat 53757789163, Int.negSucc 55304773036, Int.ofNat 60679300038, Int.negSucc 63387956406, Int.ofNat 56340302104,
    Int.negSucc 36811065390, Int.ofNat 8715340177, Int.ofNat 19311081627, Int.negSucc 38590823948, Int.ofNat 44745615921, Int.negSucc 39164870389, Int.ofNat 27223146157, Int.negSucc 14898543352,
    Int.ofNat 6016339026, Int.negSucc 1433492875, Int.negSucc 46174242, Int.ofNat 132067100, Int.ofNat 16220639, Int.negSucc 20408410, Int.negSucc 51997465, Int.ofNat 78611626,
    Int.negSucc 46356831, Int.ofNat 9536444, Int.ofNat 5024370, Int.negSucc 13723346, Int.ofNat 39592808, Int.negSucc 73401091, Int.ofNat 79665160, Int.negSucc 39713702,
    Int.negSucc 31968817, Int.ofNat 89347459, Int.negSucc 94065684, Int.ofNat 45782416, Int.ofNat 25818821, Int.negSucc 71795201, Int.ofNat 67935713, Int.negSucc 26053741,
    Int.negSucc 25820033, Int.ofNat 47975468, Int.negSucc 34154698, Int.ofNat 3692616, Int.ofNat 24681325, Int.negSucc 26809585, Int.ofNat 6003391, Int.ofNat 8745495,
    Int.negSucc 16740110, Int.ofNat 10515477, Int.ofNat 11853128, Int.negSucc 9345824, Int.negSucc 2864286, Int.ofNat 402790, Int.negSucc 908235, Int.ofNat 2946309,
    Int.negSucc 322027, Int.negSucc 2136705, Int.ofNat 1577490, Int.ofNat 772856, Int.negSucc 1168614, Int.ofNat 104141, Int.ofNat 453816, Int.negSucc 291806,
    Int.negSucc 63812, Int.ofNat 170871, Int.negSucc 64817, Int.negSucc 40026, Int.ofNat 54885, Int.negSucc 20710, Int.negSucc 7337, Int.ofNat 13671,
    Int.negSucc 8251, Int.ofNat 2142, Int.ofNat 798, Int.negSucc 1301, Int.ofNat 897, Int.negSucc 450, Int.ofNat 182, Int.negSucc 63
],
  [
    Int.negSucc 4437533221, Int.ofNat 5853664383, Int.ofNat 759676964, Int.negSucc 4997013019, Int.ofNat 809777257, Int.ofNat 14325560289, Int.negSucc 37573761463, Int.ofNat 61718959027,
    Int.negSucc 78433328258, Int.ofNat 82100339982, Int.negSucc 72189228629, Int.ofNat 53048615810, Int.negSucc 31477418661, Int.ofNat 13540208200, Int.negSucc 2359077522, Int.negSucc 2272466172,
    Int.ofNat 2652958055, Int.negSucc 1433031530, Int.ofNat 347573569, Int.ofNat 57902102, Int.negSucc 4544617, Int.negSucc 130104035, Int.ofNat 161615476, Int.negSucc 104628508,
    Int.ofNat 41530381, Int.ofNat 3746192, Int.negSucc 44116490, Int.ofNat 92142191, Int.negSucc 123331796, Int.ofNat 99994972, Int.negSucc 23864598, Int.negSucc 70935474,
    Int.ofNat 122393411, Int.negSucc 100386245, Int.ofNat 23935611, Int.ofNat 60837847, Int.negSucc 94764777, Int.ofNat 66422115, Int.negSucc 1649038, Int.negSucc 56785538,
    Int.ofNat 64881130, Int.negSucc 29958129, Int.negSucc 17109096, Int.ofNat 46715152, Int.negSucc 34207280, Int.ofNat 821814, Int.ofNat 21037001, Int.negSucc 25114702,
    Int.ofNat 8377672, Int.ofNat 13706724, Int.negSucc 9419360, Int.negSucc 1282418, Int.negSucc 1550942, Int.negSucc 2404239, Int.ofNat 5495091, Int.negSucc 539476,
    Int.negSucc 3704633, Int.ofNat 2599759, Int.ofNat 1143594, Int.negSucc 1943312, Int.ofNat 364408, Int.ofNat 749141, Int.negSucc 622060, Int.negSucc 54606,
    Int.ofNat 347979, Int.negSucc 168324, Int.negSucc 69886, Int.ofNat 125089, Int.negSucc 54049, Int.negSucc 15313, Int.ofNat 34387, Int.negSucc 21816,
    Int.ofNat 5643, Int.ofNat 2609, Int.negSucc 4082, Int.ofNat 2864, Int.negSucc 1466, Int.ofNat 607, Int.negSucc 214, Int.ofNat 64
],
  [
    Int.ofNat 39703135763, Int.negSucc 74188686155, Int.ofNat 62674051722, Int.negSucc 54282179780, Int.ofNat 56821988828, Int.negSucc 70579495796, Int.ofNat 87458764648, Int.negSucc 95746928319,
    Int.ofNat 87202723102, Int.negSucc 61883911906, Int.ofNat 27846429140, Int.ofNat 3577284765, Int.negSucc 23672243847, Int.ofNat 29859278486, Int.negSucc 25406067246, Int.ofNat 16320054253,
    Int.negSucc 7855477698, Int.ofNat 2560605150, Int.negSucc 384424248, Int.negSucc 230744, Int.negSucc 128714696, Int.ofNat 160152476, Int.negSucc 38552306, Int.negSucc 93284823,
    Int.ofNat 160914044, Int.negSucc 175351366, Int.ofNat 163393990, Int.negSucc 119680622, Int.ofNat 27562430, Int.ofNat 90346008, Int.negSucc 180291728, Int.ofNat 186033986,
    Int.negSucc 100389935, Int.negSucc 26895096, Int.ofNat 125623900, Int.negSucc 142250256, Int.ofNat 80620445, Int.ofNat 12090999, Int.negSucc 77723646, Int.ofNat 81452981,
    Int.negSucc 35655441, Int.negSucc 18875203, Int.ofNat 46213228, Int.negSucc 33173285, Int.ofNat 1067163, Int.ofNat 20931993, Int.negSucc 20555356, Int.ofNat 5753321,
    Int.ofNat 11082233, Int.negSucc 10441949, Int.ofNat 2682170, Int.negSucc 3384166, Int.negSucc 5566841, Int.ofNat 8329757, Int.negSucc 90647, Int.negSucc 5336818,
    Int.ofNat 3437895, Int.ofNat 1311155, Int.negSucc 2575652, Int.ofNat 839731, Int.ofNat 862222, Int.negSucc 1031637, Int.ofNat 95909, Int.ofNat 500312,
    Int.negSucc 326117, Int.negSucc 59409, Int.ofNat 192432, Int.negSucc 99025, Int.negSucc 14983, Int.ofNat 51953, Int.negSucc 34238, Int.ofNat 8589,
    Int.ofNat 4391, Int.negSucc 6318, Int.ofNat 4119, Int.negSucc 1903, Int.ofNat 677, Int.negSucc 188, Int.ofNat 37, Int.negSucc 4
],
  [
    Int.negSucc 20652314458, Int.ofNat 39584224052, Int.negSucc 35657832766, Int.ofNat 32048960384, Int.negSucc 30060466179, Int.ofNat 28129631217, Int.negSucc 22605350333, Int.ofNat 10524162529,
    Int.ofNat 7678059148, Int.negSucc 27612350042, Int.ofNat 43045542003, Int.negSucc 49245880618, Int.ofNat 45369905687, Int.negSucc 34481896565, Int.ofNat 21517352540, Int.negSucc 10687586963,
    Int.ofNat 3917000060, Int.negSucc 862454410, Int.ofNat 34423153, Int.negSucc 120589, Int.negSucc 657455, Int.ofNat 112226865, Int.negSucc 223989784, Int.ofNat 248542516,
    Int.negSucc 195447290, Int.ofNat 105044712, Int.negSucc 1273269, Int.negSucc 104340573, Int.ofNat 187117682, Int.negSucc 204098752, Int.ofNat 135379512, Int.negSucc 4101823,
    Int.negSucc 122742966, Int.ofNat 176432713, Int.negSucc 134191904, Int.ofNat 25582810, Int.ofNat 79240912, Int.negSucc 121378537, Int.ofNat 88012894, Int.negSucc 8744576,
    Int.negSucc 56619465, Int.ofNat 72881029, Int.negSucc 41030732, Int.negSucc 9179597, Int.ofNat 37329206, Int.negSucc 32542962, Int.ofNat 10588786, Int.ofNat 14415098,
    Int.negSucc 16810576, Int.ofNat 7183234, Int.negSucc 2561612, Int.negSucc 11105030, Int.ofNat 10359973, Int.ofNat 2326170, Int.negSucc 7145765, Int.ofNat 3336112,
    Int.ofNat 1745635, Int.negSucc 2922614, Int.ofNat 1217342, Int.ofNat 922716, Int.negSucc 1456234, Int.ofNat 263166, Int.ofNat 693157, Int.negSucc 510450,
    Int.negSucc 74150, Int.ofNat 290659, Int.negSucc 141928, Int.negSucc 36807, Int.ofNat 83666, Int.negSucc 44406, Int.ofNat 1793, Int.ofNat 13715,
    Int.negSucc 11014, Int.ofNat 4526, Int.negSucc 588, Int.negSucc 643, Int.ofNat 624, Int.negSucc 349, Int.ofNat 148, Int.negSucc 52
],
  [
    Int.negSucc 19117310313, Int.ofNat 35726550331, Int.negSucc 30189932596, Int.ofNat 26348274583, Int.negSucc 28684639932, Int.ofNat 38515734122, Int.negSucc 52857387398, Int.ofNat 65752081085,
    Int.negSucc 71263262224, Int.ofNat 66419301637, Int.negSucc 52491780239, Int.ofNat 34068396631, Int.negSucc 16635580595, Int.ofNat 4139716180, Int.ofNat 2246922945, Int.negSucc 3779919336,
    Int.ofNat 2801240438, Int.negSucc 1350498309, Int.ofNat 455228364, Int.negSucc 204669010, Int.ofNat 252997895, Int.negSucc 285060417, Int.ofNat 198188741, Int.negSucc 43868212,
    Int.negSucc 103049776, Int.ofNat 205921621, Int.negSucc 256573025, Int.ofNat 245537033, Int.negSucc 162093394, Int.ofNat 21026403, Int.ofNat 128843918, Int.negSucc 218956337,
    Int.ofNat 207070432, Int.negSucc 102621400, Int.negSucc 36088514, Int.ofNat 133165690, Int.negSucc 146488633, Int.ofNat 80527248, Int.ofNat 13978943, Int.negSucc 76249607,
    Int.ofNat 81413244, Int.negSucc 35481044, Int.negSucc 18850749, Int.ofNat 43037247, Int.negSucc 35494016, Int.ofNat 5914791, Int.ofNat 21084579, Int.negSucc 20096800,
    Int.ofNat 10045808, Int.ofNat 1360298, Int.negSucc 18341476, Int.ofNat 11487235, Int.ofNat 6468062, Int.negSucc 9145974, Int.ofNat 2505757, Int.ofNat 2263809,
    Int.negSucc 3051469, Int.ofNat 1777502, Int.ofNat 802819, Int.negSucc 2072985, Int.ofNat 647700, Int.ofNat 946821, Int.negSucc 865514, Int.negSucc 46091,
    Int.ofNat 464217, Int.negSucc 248624, Int.negSucc 59691, Int.ofNat 146887, Int.negSucc 75140, Int.negSucc 4177, Int.ofNat 30928, Int.negSucc 22213,
    Int.ofNat 7342, Int.ofNat 925, Int.negSucc 2901, Int.ofNat 2201, Int.negSucc 1154, Int.ofNat 482, Int.negSucc 170, Int.ofNat 51
]
]

private def st_LHA_cc1_p6 : List (List Int) := [
  [
    Int.ofNat 28868690613, Int.negSucc 54393596740, Int.ofNat 46813941243, Int.negSucc 40574231746, Int.ofNat 40270560930, Int.negSucc 46062672600, Int.ofNat 53255286971, Int.negSucc 55213931529,
    Int.ofNat 47546683615, Int.negSucc 30808933446, Int.ofNat 10098099443, Int.ofNat 7912636729, Int.negSucc 18446794157, Int.ofNat 20535060063, Int.negSucc 16580919471, Int.ofNat 10370141406,
    Int.negSucc 4970255306, Int.ofNat 1711466664, Int.negSucc 374073975, Int.ofNat 77549646, Int.negSucc 53335801, Int.negSucc 27587838, Int.ofNat 164898779, Int.negSucc 264697269,
    Int.ofNat 275165253, Int.negSucc 214056017, Int.ofNat 104799823, Int.ofNat 23776409, Int.negSucc 145729853, Int.ofNat 221807935, Int.negSucc 211281188, Int.ofNat 116981928,
    Int.ofNat 26006112, Int.negSucc 144205959, Int.ofNat 179811788, Int.negSucc 126013075, Int.ofNat 13309532, Int.ofNat 85195609, Int.negSucc 120383530, Int.ofNat 86695944,
    Int.negSucc 8101619, Int.negSucc 54970432, Int.ofNat 69957996, Int.negSucc 44196122, Int.negSucc 5100427, Int.ofNat 37230126, Int.negSucc 32428571, Int.ofNat 12083635,
    Int.ofNat 9979422, Int.negSucc 24305059, Int.ofNat 10680418, Int.ofNat 11410511, Int.negSucc 10524779, Int.ofNat 779738, Int.ofNat 2599919, Int.negSucc 2542495,
    Int.ofNat 2429015, Int.ofNat 193948, Int.negSucc 2652998, Int.ofNat 1355337, Int.ofNat 1060431, Int.negSucc 1350296, Int.ofNat 115955, Int.ofNat 636690,
    Int.negSucc 417178, Int.negSucc 46971, Int.ofNat 213409, Int.negSucc 121097, Int.negSucc 1005, Int.ofNat 46191, Int.negSucc 34261, Int.ofNat 11161,
    Int.ofNat 1794, Int.negSucc 4723, Int.ofNat 3448, Int.negSucc 1733, Int.ofNat 684, Int.negSucc 222, Int.ofNat 60, Int.negSucc 14
],
  [
    Int.negSucc 8593039648, Int.ofNat 15769395222, Int.negSucc 12471397598, Int.ofNat 9354046206, Int.negSucc 7827495745, Int.ofNat 7392873539, Int.negSucc 5904459332, Int.ofNat 1229226835,
    Int.ofNat 6986417424, Int.negSucc 16719585104, Int.ofNat 24624731487, Int.negSucc 27913536304, Int.ofNat 25846623488, Int.negSucc 19878408469, Int.ofNat 12629206803, Int.negSucc 6429221194,
    Int.ofNat 2416014523, Int.negSucc 476521526, Int.negSucc 161974129, Int.ofNat 274462328, Int.negSucc 293416399, Int.ofNat 312582230, Int.negSucc 294201435, Int.ofNat 199810337,
    Int.negSucc 57464352, Int.negSucc 90606508, Int.ofNat 203805508, Int.negSucc 255620606, Int.ofNat 236715571, Int.negSucc 142234767, Int.ofNat 5957117, Int.ofNat 124433146,
    Int.negSucc 193280266, Int.ofNat 168723736, Int.negSucc 74483881, Int.negSucc 41948769, Int.ofNat 116489184, Int.negSucc 115300792, Int.ofNat 55876907, Int.ofNat 23077225,
    Int.negSucc 70996878, Int.ofNat 62910498, Int.negSucc 21614479, Int.negSucc 23974301, Int.ofNat 44874324, Int.negSucc 27241560, Int.negSucc 3307695, Int.ofNat 19528985,
    Int.negSucc 24185734, Int.ofNat 7512373, Int.ofNat 16426651, Int.negSucc 11250429, Int.negSucc 1623139, Int.ofNat 3077869, Int.negSucc 1660409, Int.ofNat 2951777,
    Int.negSucc 638142, Int.negSucc 3182656, Int.ofNat 2240446, Int.ofNat 1107284, Int.negSucc 1935723, Int.ofNat 352310, Int.ofNat 833719, Int.negSucc 629167,
    Int.negSucc 28702, Int.ofNat 294260, Int.negSucc 172317, Int.negSucc 3248, Int.ofNat 66165, Int.negSucc 45384, Int.ofNat 11244, Int.ofNat 5481,
    Int.negSucc 7325, Int.ofNat 4191, Int.negSucc 1505, Int.ofNat 273, Int.ofNat 64, Int.negSucc 83, Int.ofNat 44, Int.negSucc 17
],
  [
    Int.negSucc 10876893292, Int.ofNat 21179696886, Int.negSucc 19891028067, Int.ofNat 18974594392, Int.negSucc 19537023013, Int.ofNat 22045366379, Int.negSucc 25902608512, Int.ofNat 29598844611,
    Int.negSucc 31336800293, Int.ofNat 29895256990, Int.negSucc 25215068810, Int.ofNat 18425940228, Int.negSucc 11289227665, Int.ofNat 5394399108, Int.negSucc 1570764438, Int.negSucc 255580233,
    Int.ofNat 724748042, Int.negSucc 595699724, Int.ofNat 366749210, Int.negSucc 227048752, Int.ofNat 144326790, Int.negSucc 54295930, Int.negSucc 62714865, Int.ofNat 178247425,
    Int.negSucc 245448610, Int.ofNat 251604951, Int.negSucc 189939094, Int.ofNat 84883457, Int.ofNat 39996756, Int.negSucc 149491353, Int.ofNat 199832935, Int.negSucc 178313584,
    Int.ofNat 83957180, Int.ofNat 35501637, Int.negSucc 124322914, Int.ofNat 148937756, Int.negSucc 93974980, Int.ofNat 4587241, Int.ofNat 70255801, Int.negSucc 98319516,
    Int.ofNat 60943770, Int.negSucc 1048019, Int.negSucc 43698284, Int.ofNat 57407605, Int.negSucc 26240249, Int.negSucc 12964007, Int.ofNat 26055535, Int.negSucc 25271512,
    Int.ofNat 4122157, Int.ofNat 20003759, Int.negSucc 11494951, Int.negSucc 3670167, Int.ofNat 3599002, Int.negSucc 956456, Int.ofNat 3553725, Int.negSucc 1528559,
    Int.negSucc 3840400, Int.ofNat 3365438, Int.ofNat 1141418, Int.negSucc 2728614, Int.ofNat 709534, Int.ofNat 1103953, Int.negSucc 951282, Int.ofNat 7937,
    Int.ofNat 421346, Int.negSucc 258205, Int.negSucc 6669, Int.ofNat 102246, Int.negSucc 66365, Int.ofNat 11342, Int.ofNat 13147, Int.negSucc 13011,
    Int.ofNat 5970, Int.negSucc 1075, Int.negSucc 652, Int.ofNat 750, Int.negSucc 444, Int.ofNat 196, Int.negSucc 72, Int.ofNat 22
],
  [
    Int.ofNat 13393172783, Int.negSucc 25572469868, Int.ofNat 22755272602, Int.negSucc 20240490209, Int.ofNat 19652793272, Int.negSucc 21179595313, Int.ofNat 23347758646, Int.negSucc 23937653877,
    Int.ofNat 21333065595, Int.negSucc 15514812161, Int.ofNat 8017354251, Int.negSucc 1071705624, Int.negSucc 3578962082, Int.ofNat 5359284168, Int.negSucc 4875540911, Int.ofNat 3293394668,
    Int.negSucc 1681222467, Int.ofNat 585878605, Int.negSucc 51095373, Int.negSucc 139201125, Int.ofNat 209716418, Int.negSucc 253534646, Int.ofNat 280321734, Int.negSucc 251350250,
    Int.ofNat 168866444, Int.negSucc 48548233, Int.negSucc 74548453, Int.ofNat 165532678, Int.negSucc 209411492, Int.ofNat 183925523, Int.negSucc 105970114, Int.negSucc 3267544,
    Int.ofNat 100816063, Int.negSucc 141408821, Int.ofNat 121038407, Int.negSucc 45686154, Int.negSucc 36536937, Int.ofNat 81993088, Int.negSucc 80450070, Int.ofNat 31254277,
    Int.ofNat 23016011, Int.negSucc 48116033, Int.ofNat 42710205, Int.negSucc 7895480, Int.negSucc 24255418, Int.ofNat 27150513, Int.negSucc 14701841, Int.negSucc 4230308,
    Int.ofNat 19604090, Int.negSucc 11215090, Int.negSucc 4744371, Int.ofNat 4078879, Int.negSucc 762365, Int.ofNat 4226310, Int.negSucc 2302907, Int.negSucc 4583110,
    Int.ofNat 4637277, Int.ofNat 1113686, Int.negSucc 3660718, Int.ofNat 1216912, Int.ofNat 1389249, Int.negSucc 1380710, Int.ofNat 98165, Int.ofNat 574355,
    Int.negSucc 386447, Int.ofNat 4481, Int.ofNat 147206, Int.negSucc 99271, Int.ofNat 16423, Int.ofNat 21419, Int.negSucc 20768, Int.ofNat 9121,
    Int.negSucc 1119, Int.negSucc 1558, Int.ofNat 1525, Int.negSucc 873, Int.ofNat 381, Int.negSucc 138, Int.ofNat 42, Int.negSucc 11
],
  [
    Int.negSucc 5403438879, Int.ofNat 9982012431, Int.negSucc 8057812381, Int.ofNat 6248377232, Int.negSucc 5537120073, Int.ofNat 5911097354, Int.negSucc 6373777365, Int.ofNat 5638794169,
    Int.negSucc 3067270208, Int.negSucc 875322615, Int.ofNat 4870970749, Int.negSucc 7530981992, Int.ofNat 8136742049, Int.negSucc 6902283539, Int.ofNat 4701537016, Int.negSucc 2495121799,
    Int.ofNat 905004022, Int.negSucc 55471942, Int.negSucc 239240078, Int.ofNat 262344711, Int.negSucc 195738294, Int.ofNat 114981355, Int.negSucc 26179555, Int.negSucc 71562927,
    Int.ofNat 154395425, Int.negSucc 205645940, Int.ofNat 200429163, Int.negSucc 146967518, Int.ofNat 56201843, Int.ofNat 46203839, Int.negSucc 124092433, Int.ofNat 159338764,
    Int.negSucc 130810382, Int.ofNat 57036327, Int.ofNat 30025668, Int.negSucc 96259522, Int.ofNat 105171189, Int.negSucc 66648487, Int.ofNat 3426097, Int.ofNat 52403983,
    Int.negSucc 63664855, Int.ofNat 40781449, Int.negSucc 1988418, Int.negSucc 32482793, Int.ofNat 32736519, Int.negSucc 12654665, Int.negSucc 4212642, Int.ofNat 18918848,
    Int.negSucc 13295637, Int.negSucc 4828262, Int.ofNat 4936610, Int.negSucc 1534596, Int.ofNat 4805037, Int.negSucc 2479964, Int.negSucc 5502605, Int.ofNat 5798204,
    Int.ofNat 1173560, Int.negSucc 4662480, Int.ofNat 1780592, Int.ofNat 1694935, Int.negSucc 1879081, Int.ofNat 222672, Int.ofNat 745290, Int.negSucc 542773,
    Int.ofNat 24499, Int.ofNat 197816, Int.negSucc 138301, Int.ofNat 23098, Int.ofNat 30377, Int.negSucc 28992, Int.ofNat 12097, Int.negSucc 867,
    Int.negSucc 2551, Int.ofNat 2204, Int.negSucc 1156, Int.ofNat 455, Int.negSucc 141, Int.ofNat 34, Int.negSucc 6, Int.negSucc 0
],
  [
    Int.negSucc 1626297523, Int.ofNat 3489081219, Int.negSucc 4031450426, Int.ofNat 4534427019, Int.negSucc 4744899537, Int.ofNat 4728688090, Int.negSucc 4790566637, Int.ofNat 5227361781,
    Int.negSucc 6026609250, Int.ofNat 6842155272, Int.negSucc 7165021387, Int.ofNat 6672378418, Int.negSucc 5389996611, Int.ofNat 3695389474, Int.negSucc 2061771707, Int.ofNat 851336459,
    Int.negSucc 167384253, Int.negSucc 86281546, Int.ofNat 93216565, Int.negSucc 11465724, Int.negSucc 81391061, Int.ofNat 149612278, Int.negSucc 196380291, Int.ofNat 205881787,
    Int.negSucc 180159770, Int.ofNat 116238514, Int.negSucc 28070903, Int.negSucc 57788719, Int.ofNat 126175378, Int.negSucc 148522573, Int.ofNat 127819273, Int.negSucc 66977398,
    Int.negSucc 11729470, Int.ofNat 71853200, Int.negSucc 100099005, Int.ofNat 78595107, Int.negSucc 27030974, Int.negSucc 24347671, Int.ofNat 58301007, Int.negSucc 50917221,
    Int.ofNat 19605318, Int.ofNat 11949717, Int.negSucc 33327780, Int.ofNat 25294255, Int.negSucc 3446460, Int.negSucc 9769188, Int.ofNat 16966794, Int.negSucc 10120875,
    Int.negSucc 4728192, Int.ofNat 6617309, Int.negSucc 3461347, Int.ofNat 5081424, Int.negSucc 1631772, Int.negSucc 6735204, Int.ofNat 6637496, Int.ofNat 1513353,
    Int.negSucc 5738196, Int.ofNat 2327448, Int.ofNat 2066534, Int.negSucc 2456268, Int.ofNat 372264, Int.ofNat 951320, Int.negSucc 738990, Int.ofNat 52250,
    Int.ofNat 262313, Int.negSucc 188924, Int.ofNat 30989, Int.ofNat 43016, Int.negSucc 39756, Int.ofNat 15183, Int.ofNat 311, Int.negSucc 4260,
    Int.ofNat 3088, Int.negSucc 1343, Int.ofNat 366, Int.negSucc 26, Int.negSucc 37, Int.ofNat 26, Int.negSucc 12, Int.ofNat 3
],
  [
    Int.ofNat 3413332008, Int.negSucc 6756005292, Int.ofNat 6577835027, Int.negSucc 6360947815, Int.ofNat 6196002531, Int.negSucc 6126065377, Int.ofNat 6122066979, Int.negSucc 6058767090,
    Int.ofNat 5776994787, Int.negSucc 5156699505, Int.ofNat 4201036146, Int.negSucc 3048587390, Int.ofNat 1916456250, Int.negSucc 1008673444, Int.ofNat 424220955, Int.negSucc 152131479,
    Int.ofNat 87714931, Int.negSucc 122707176, Int.ofNat 165821073, Int.negSucc 185507660, Int.ofNat 170691426, Int.negSucc 130849528, Int.ofNat 72953713, Int.negSucc 2006601,
    Int.negSucc 65804600, Int.ofNat 122940886, Int.negSucc 147951642, Int.ofNat 138903935, Int.negSucc 94110500, Int.ofNat 25016095, Int.ofNat 43904961, Int.negSucc 97609374,
    Int.ofNat 111366549, Int.negSucc 86090394, Int.ofNat 32499100, Int.ofNat 29969240, Int.negSucc 67847443, Int.ofNat 72930191, Int.negSucc 44504062, Int.negSucc 2106447,
    Int.ofNat 34426350, Int.negSucc 44558037, Int.ofNat 29859045, Int.ofNat 466932, Int.negSucc 18740680, Int.ofNat 21094351, Int.negSucc 14142461, Int.negSucc 3493246,
    Int.ofNat 11409179, Int.negSucc 5949137, Int.ofNat 4553676, Int.ofNat 440377, Int.negSucc 8150237, Int.ofNat 6855419, Int.ofNat 2275140, Int.negSucc 6798754,
    Int.ofNat 2741223, Int.ofNat 2522075, Int.negSucc 3084800, Int.ofNat 536662, Int.ofNat 1191530, Int.negSucc 981279, Int.ofNat 95111, Int.ofNat 342160,
    Int.negSucc 258494, Int.ofNat 45072, Int.ofNat 59551, Int.negSucc 55809, Int.ofNat 20579, Int.ofNat 1717, Int.negSucc 6932, Int.ofNat 4634,
    Int.negSucc 1747, Int.ofNat 256, Int.ofNat 168, Int.negSucc 171, Int.ofNat 92, Int.negSucc 39, Int.ofNat 12, Int.negSucc 4
],
  [
    Int.negSucc 2433562430, Int.ofNat 4719205471, Int.negSucc 4362787031, Int.ofNat 3983770759, Int.negSucc 3760141567, Int.ofNat 3724028728, Int.negSucc 3758344581, Int.ofNat 3649619292,
    Int.negSucc 3245061147, Int.ofNat 2523512715, Int.negSucc 1634976169, Int.ofNat 790956260, Int.negSucc 183913950, Int.negSucc 121935411, Int.ofNat 168894977, Int.negSucc 79621720,
    Int.negSucc 33395528, Int.ofNat 99550439, Int.negSucc 102838088, Int.ofNat 64488713, Int.negSucc 4469325, Int.negSucc 51174542, Int.ofNat 99850483, Int.negSucc 126993313,
    Int.ofNat 133132584, Int.negSucc 112548266, Int.ofNat 67555364, Int.negSucc 12378333, Int.negSucc 45884516, Int.ofNat 83286812, Int.negSucc 96197463, Int.ofNat 77860342,
    Int.negSucc 34505602, Int.negSucc 12012789, Int.ofNat 52041670, Int.negSucc 63270996, Int.ofNat 47185959, Int.negSucc 16098910, Int.negSucc 20623951, Int.ofNat 36759112,
    Int.negSucc 32567547, Int.ofNat 15122280, Int.ofNat 10150373, Int.negSucc 20380454, Int.ofNat 16397080, Int.negSucc 7842940, Int.negSucc 6971675, Int.ofNat 12296999,
    Int.negSucc 6555799, Int.ofNat 2617600, Int.ofNat 3593921, Int.negSucc 9338098, Int.ofNat 6104003, Int.ofNat 3543615, Int.negSucc 7670961, Int.ofNat 2831110,
    Int.ofNat 3090637, Int.negSucc 3686074, Int.ofNat 659130, Int.ofNat 1464388, Int.negSucc 1248796, Int.ofNat 143776, Int.ofNat 435706, Int.negSucc 344193,
    Int.ofNat 64802, Int.ofNat 79641, Int.negSucc 77152, Int.ofNat 28562, Int.ofNat 3170, Int.negSucc 10577, Int.ofNat 6932, Int.negSucc 2448,
    Int.ofNat 164, Int.ofNat 430, Int.negSucc 365, Int.ofNat 192, Int.negSucc 80, Int.ofNat 27, Int.negSucc 8, Int.ofNat 1
]
]

private def st_LHA_cc1_p7 : List (List Int) := [
  [
    Int.ofNat 1139366805, Int.negSucc 2129387116, Int.ofNat 1774456365, Int.negSucc 1437667532, Int.ofNat 1303981789, Int.negSucc 1399395853, Int.ofNat 1563870890, Int.negSucc 1569490988,
    Int.ofNat 1265959977, Int.negSucc 681439872, Int.negSucc 1450360, Int.ofNat 556554669, Int.negSucc 833809495, Int.ofNat 825796547, Int.negSucc 631737080, Int.ofNat 394618578,
    Int.negSucc 210904256, Int.ofNat 119716051, Int.negSucc 95908218, Int.ofNat 104100381, Int.negSucc 109070735, Int.ofNat 98208133, Int.negSucc 71120161, Int.ofNat 30754739,
    Int.ofNat 11958392, Int.negSucc 54261706, Int.ofNat 82444939, Int.negSucc 92955128, Int.ofNat 80138411, Int.negSucc 45792816, Int.ofNat 2428501, Int.ofNat 41560013,
    Int.negSucc 67392314, Int.ofNat 69723410, Int.negSucc 48082359, Int.ofNat 8962697, Int.ofNat 26943057, Int.negSucc 48931050, Int.ofNat 47256880, Int.negSucc 23222176,
    Int.negSucc 5120856, Int.ofNat 27344888, Int.negSucc 32329534, Int.ofNat 17878395, Int.ofNat 536037, Int.negSucc 14154803, Int.ofNat 18997080, Int.negSucc 8977022,
    Int.negSucc 2515765, Int.ofNat 7161383, Int.negSucc 9704133, Int.ofNat 4196927, Int.ofNat 5216712, Int.negSucc 8135334, Int.ofNat 2432938, Int.ofNat 3778263,
    Int.negSucc 4166106, Int.ofNat 669048, Int.ofNat 1771606, Int.negSucc 1511577, Int.ofNat 178842, Int.ofNat 543477, Int.negSucc 439074, Int.ofNat 85397,
    Int.ofNat 103942, Int.negSucc 102348, Int.ofNat 37720, Int.ofNat 5223, Int.negSucc 15053, Int.ofNat 9617, Int.negSucc 3166, Int.negSucc 24,
    Int.ofNat 764, Int.negSucc 581, Int.ofNat 291, Int.negSucc 114, Int.ofNat 36, Int.negSucc 10, Int.ofNat 1, Int.negSucc 1
],
  [
    Int.negSucc 39318272, Int.ofNat 10263236, Int.ofNat 151274281, Int.negSucc 293232053, Int.ofNat 336014628, Int.negSucc 277891728, Int.ofNat 213290126, Int.negSucc 244719125,
    Int.ofNat 424892033, Int.negSucc 697530319, Int.ofNat 951988114, Int.negSucc 1071028375, Int.ofNat 1016266478, Int.negSucc 820307235, Int.ofNat 573400946, Int.negSucc 354503925,
    Int.ofNat 207464119, Int.negSucc 129692759, Int.ofNat 91747060, Int.negSucc 68196174, Int.ofNat 38084463, Int.negSucc 4998174, Int.negSucc 31804056, Int.ofNat 60020532,
    Int.negSucc 77793056, Int.ofNat 80395122, Int.negSucc 65319386, Int.ofNat 39415628, Int.negSucc 2751125, Int.negSucc 29085611, Int.ofNat 52056334, Int.negSucc 57673471,
    Int.ofNat 43194776, Int.negSucc 19162797, Int.negSucc 11647375, Int.ofNat 32138873, Int.negSucc 37209479, Int.ofNat 28607868, Int.negSucc 5826806, Int.negSucc 12800481,
    Int.ofNat 22823801, Int.negSucc 21745712, Int.ofNat 6685368, Int.ofNat 6248247, Int.negSucc 13059936, Int.ofNat 14230926, Int.negSucc 3444416, Int.negSucc 5626902,
    Int.ofNat 8244524, Int.negSucc 8676001, Int.ofNat 1265416, Int.ofNat 6942232, Int.negSucc 7955271, Int.ofNat 1484391, Int.ofNat 4519734, Int.negSucc 4423290,
    Int.ofNat 515127, Int.ofNat 2100272, Int.negSucc 1737428, Int.ofNat 184757, Int.ofNat 663766, Int.negSucc 537408, Int.ofNat 103896, Int.ofNat 132990,
    Int.negSucc 131119, Int.ofNat 47611, Int.ofNat 8266, Int.negSucc 20534, Int.ofNat 12625, Int.negSucc 3739, Int.negSucc 435, Int.ofNat 1209,
    Int.negSucc 807, Int.ofNat 353, Int.negSucc 113, Int.ofNat 23, Int.negSucc 1, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 465363063, Int.ofNat 933026902, Int.negSucc 935047423, Int.ofNat 931282137, Int.negSucc 919015041, Int.ofNat 905916347, Int.negSucc 900210770, Int.ofNat 902163998,
    Int.negSucc 896468261, Int.ofNat 858169361, Int.negSucc 769161580, Int.ofNat 628282320, Int.negSucc 459066293, Int.ofNat 291758860, Int.negSucc 157002227, Int.ofNat 63590612,
    Int.negSucc 10365926, Int.negSucc 19249796, Int.ofNat 35049844, Int.negSucc 46165083, Int.ofNat 52126319, Int.negSucc 51440616, Int.ofNat 43602144, Int.negSucc 27001514,
    Int.ofNat 6838047, Int.ofNat 16368937, Int.negSucc 35059896, Int.ofNat 46681091, Int.negSucc 47169674, Int.ofNat 34729854, Int.negSucc 14342442, Int.negSucc 11139861,
    Int.ofNat 31271551, Int.negSucc 40762522, Int.ofNat 36445044, Int.negSucc 18247983, Int.negSucc 4296983, Int.ofNat 23917568, Int.negSucc 32272294, Int.ofNat 24953942,
    Int.negSucc 8665884, Int.negSucc 9936790, Int.ofNat 21818566, Int.negSucc 19989242, Int.ofNat 9419751, Int.ofNat 3483608, Int.negSucc 13643935, Int.ofNat 12518698,
    Int.negSucc 4891753, Int.negSucc 2208216, Int.ofNat 8205307, Int.negSucc 6948349, Int.ofNat 49806, Int.ofNat 5182183, Int.negSucc 4356216, Int.ofNat 167756,
    Int.ofNat 2419740, Int.negSucc 1885048, Int.ofNat 146192, Int.ofNat 789029, Int.negSucc 629156, Int.ofNat 117632, Int.ofNat 165118, Int.negSucc 162327,
    Int.ofNat 58589, Int.ofNat 11707, Int.negSucc 26980, Int.ofNat 16311, Int.negSucc 4500, Int.negSucc 933, Int.ofNat 1785, Int.negSucc 1108,
    Int.ofNat 441, Int.negSucc 112, Int.ofNat 4, Int.ofNat 12, Int.negSucc 9, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 379146920, Int.negSucc 754653573, Int.ofNat 739489454, Int.negSucc 716689587, Int.ofNat 682122687, Int.negSucc 640208501, Int.ofNat 586134814, Int.negSucc 522988263,
    Int.ofNat 444994208, Int.negSucc 357587978, Int.ofNat 261255769, Int.negSucc 168711870, Int.ofNat 85660691, Int.negSucc 22239361, Int.negSucc 21991788, Int.ofNat 48055798,
    Int.negSucc 60973941, Int.ofNat 65783747, Int.negSucc 62495499, Int.ofNat 55013763, Int.negSucc 39360387, Int.ofNat 21155599, Int.ofNat 1746754, Int.negSucc 22583911,
    Int.ofNat 39694045, Int.negSucc 49822991, Int.ofNat 48575507, Int.negSucc 39704614, Int.ofNat 20118226, Int.ofNat 931395, Int.negSucc 21256343, Int.ofNat 34533519,
    Int.negSucc 35044006, Int.ofNat 27353242, Int.negSucc 9301710, Int.negSucc 8403520, Int.ofNat 20487916, Int.negSucc 25184770, Int.ofNat 16433125, Int.negSucc 4489230,
    Int.negSucc 7928296, Int.ofNat 16101369, Int.negSucc 12495769, Int.ofNat 5300245, Int.ofNat 3255980, Int.negSucc 10891567, Int.ofNat 7893375, Int.negSucc 2126373,
    Int.negSucc 3260288, Int.ofNat 8503075, Int.negSucc 5101273, Int.negSucc 1655973, Int.ofNat 5595097, Int.negSucc 3904161, Int.negSucc 363646, Int.ofNat 2691201,
    Int.negSucc 1917343, Int.ofNat 48421, Int.ofNat 912642, Int.negSucc 702102, Int.ofNat 120482, Int.ofNat 199902, Int.negSucc 193610, Int.ofNat 69313,
    Int.ofNat 15698, Int.negSucc 34153, Int.ofNat 20512, Int.negSucc 5413, Int.negSucc 1507, Int.ofNat 2483, Int.negSucc 1489, Int.ofNat 557,
    Int.negSucc 111, Int.negSucc 20, Int.ofNat 30, Int.negSucc 19, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 147485479, Int.ofNat 291529940, Int.negSucc 280565142, Int.ofNat 263218294, Int.negSucc 239212744, Int.ofNat 210389797, Int.negSucc 176709870, Int.ofNat 140966543,
    Int.negSucc 103569219, Int.ofNat 68744247, Int.negSucc 37204622, Int.ofNat 13428931, Int.ofNat 3677838, Int.negSucc 11887950, Int.ofNat 14973848, Int.negSucc 12603566,
    Int.ofNat 8513348, Int.negSucc 2457076, Int.negSucc 3774297, Int.ofNat 9677641, Int.negSucc 14930024, Int.ofNat 17369841, Int.negSucc 17997643, Int.ofNat 14304285,
    Int.negSucc 8614345, Int.ofNat 239788, Int.ofNat 8286378, Int.negSucc 14806413, Int.ofNat 18466636, Int.negSucc 16188096, Int.ofNat 10087872, Int.negSucc 183379,
    Int.negSucc 9958116, Int.ofNat 16283571, Int.negSucc 17858042, Int.ofNat 12028406, Int.negSucc 2007238, Int.negSucc 8099628, Int.ofNat 15633420, Int.negSucc 14952596,
    Int.ofNat 8289192, Int.ofNat 1208213, Int.negSucc 10695255, Int.ofNat 12940633, Int.negSucc 8891224, Int.ofNat 2414333, Int.ofNat 6376722, Int.negSucc 9011878,
    Int.ofNat 6143286, Int.negSucc 2623919, Int.negSucc 3295614, Int.ofNat 5584252, Int.negSucc 3067613, Int.negSucc 1016678, Int.ofNat 2862565, Int.negSucc 1807936,
    Int.negSucc 112405, Int.ofNat 1024368, Int.negSucc 744073, Int.ofNat 106738, Int.ofNat 236566, Int.negSucc 222140, Int.ofNat 78051, Int.ofNat 20510,
    Int.negSucc 41725, Int.ofNat 24952, Int.negSucc 6388, Int.negSucc 2153, Int.ofNat 3285, Int.negSucc 1938, Int.ofNat 699, Int.negSucc 114,
    Int.negSucc 51, Int.ofNat 55, Int.negSucc 30, Int.ofNat 12, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 25279282, Int.negSucc 48638918, Int.ofNat 45580707, Int.negSucc 39108459, Int.ofNat 32372932, Int.negSucc 23423773, Int.ofNat 15761911, Int.negSucc 7611061,
    Int.ofNat 2517314, Int.ofNat 1363224, Int.negSucc 1108465, Int.negSucc 1055683, Int.ofNat 6645317, Int.negSucc 13287875, Int.ofNat 20935986, Int.negSucc 28110580,
    Int.ofNat 33454997, Int.negSucc 37183129, Int.ofNat 36767644, Int.negSucc 34163791, Int.ofNat 26437369, Int.negSucc 16904822, Int.ofNat 3966028, Int.ofNat 8869183,
    Int.negSucc 20388894, Int.ofNat 28986457, Int.negSucc 31046497, Int.ofNat 28627799, Int.negSucc 18655002, Int.ofNat 6169196, Int.ofNat 7878656, Int.negSucc 19577687,
    Int.ofNat 24159576, Int.negSucc 23278331, Int.ofNat 13786735, Int.negSucc 1605340, Int.negSucc 9882817, Int.ofNat 18083382, Int.negSucc 16894024, Int.ofNat 10880796,
    Int.negSucc 691315, Int.negSucc 9279666, Int.ofNat 12105978, Int.negSucc 10248439, Int.ofNat 3593368, Int.ofNat 5097579, Int.negSucc 7568803, Int.ofNat 6295420,
    Int.negSucc 1813338, Int.negSucc 4492496, Int.ofNat 5036322, Int.negSucc 1926964, Int.negSucc 1681943, Int.ofNat 2878680, Int.negSucc 1549074, Int.negSucc 325107,
    Int.ofNat 1110140, Int.negSucc 744850, Int.ofNat 72746, Int.ofNat 273552, Int.negSucc 244867, Int.ofNat 82956, Int.ofNat 26436, Int.negSucc 49303,
    Int.ofNat 29266, Int.negSucc 7283, Int.negSucc 2876, Int.ofNat 4162, Int.negSucc 2438, Int.ofNat 863, Int.negSucc 116, Int.negSucc 87,
    Int.ofNat 84, Int.negSucc 46, Int.ofNat 18, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4429982, Int.ofNat 8090526, Int.negSucc 7756016, Int.ofNat 6021529, Int.negSucc 5096558, Int.ofNat 3120565, Int.negSucc 2539169, Int.ofNat 1278587,
    Int.negSucc 1907406, Int.ofNat 2005413, Int.negSucc 4052014, Int.ofNat 5347726, Int.negSucc 8052245, Int.ofNat 9601524, Int.negSucc 11603031, Int.ofNat 12282040,
    Int.negSucc 12353452, Int.ofNat 11431161, Int.negSucc 9038926, Int.ofNat 6500131, Int.negSucc 2297401, Int.negSucc 864232, Int.ofNat 4805694, Int.negSucc 6799948,
    Int.ofNat 7914040, Int.negSucc 7375285, Int.ofNat 4740626, Int.negSucc 2236971, Int.negSucc 1788209, Int.ofNat 3728710, Int.negSucc 4968238, Int.ofNat 4335628,
    Int.negSucc 1438472, Int.negSucc 585467, Int.ofNat 3542641, Int.negSucc 3916162, Int.ofNat 2336322, Int.negSucc 721208, Int.negSucc 2989542, Int.ofNat 3662333,
    Int.negSucc 2948396, Int.ofNat 1589478, Int.ofNat 2467197, Int.negSucc 3769792, Int.ofNat 3278584, Int.negSucc 3181095, Int.negSucc 1117254, Int.ofNat 3005784,
    Int.negSucc 2879153, Int.ofNat 3957379, Int.negSucc 641606, Int.negSucc 2225832, Int.ofNat 2697980, Int.negSucc 1157699, Int.negSucc 562978, Int.ofNat 1153653,
    Int.negSucc 698251, Int.ofNat 18317, Int.ofNat 308177, Int.negSucc 258841, Int.ofNat 82417, Int.ofNat 33660, Int.negSucc 56426, Int.ofNat 33033,
    Int.negSucc 7926, Int.negSucc 3682, Int.ofNat 5077, Int.negSucc 2961, Int.ofNat 1036, Int.negSucc 119, Int.negSucc 128, Int.ofNat 116,
    Int.negSucc 64, Int.ofNat 26, Int.negSucc 9, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 9461739, Int.negSucc 18893900, Int.ofNat 18253259, Int.negSucc 17566576, Int.ofNat 16305274, Int.negSucc 15015262, Int.ofNat 13193126, Int.negSucc 11316763,
    Int.ofNat 8931683, Int.negSucc 6403246, Int.ofNat 3407097, Int.negSucc 179030, Int.negSucc 3328540, Int.ofNat 7007228, Int.negSucc 10481520, Int.ofNat 13797256,
    Int.negSucc 16128109, Int.ofNat 17747917, Int.negSucc 17566105, Int.ofNat 16162910, Int.negSucc 12628473, Int.ofNat 7863633, Int.negSucc 1734132, Int.negSucc 4716639,
    Int.ofNat 10508611, Int.negSucc 14957285, Int.ofNat 16421594, Int.negSucc 15266469, Int.ofNat 10513285, Int.negSucc 3833852, Int.negSucc 3875389, Int.ofNat 10607772,
    Int.negSucc 14116411, Int.ofNat 14062334, Int.negSucc 9351052, Int.ofNat 2267038, Int.ofNat 5383131, Int.negSucc 10929372, Int.ofNat 11793258, Int.negSucc 8560977,
    Int.ofNat 1825424, Int.ofNat 4999432, Int.negSucc 8829611, Int.ofNat 8660136, Int.negSucc 4223535, Int.negSucc 1387538, Int.ofNat 5185839, Int.negSucc 5792547,
    Int.ofNat 3006861, Int.ofNat 577697, Int.negSucc 2525580, Int.ofNat 2310171, Int.negSucc 676993, Int.negSucc 787836, Int.ofNat 1139831, Int.negSucc 604028,
    Int.negSucc 52499, Int.ofNat 336657, Int.negSucc 261591, Int.ofNat 75405, Int.ofNat 42114, Int.negSucc 62584, Int.ofNat 35826, Int.negSucc 8136,
    Int.negSucc 4580, Int.ofNat 5982, Int.negSucc 3472, Int.ofNat 1203, Int.negSucc 119, Int.negSucc 171, Int.ofNat 153, Int.negSucc 83,
    Int.ofNat 34, Int.negSucc 13, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LHA_cc1_p8 : List (List Int) := [
  [
    Int.negSucc 5905284, Int.ofNat 12091618, Int.negSucc 11385342, Int.ofNat 11248976, Int.negSucc 10079527, Int.ofNat 9497721, Int.negSucc 7807257, Int.ofNat 6721470,
    Int.negSucc 4468979, Int.ofNat 2835910, Int.negSucc 89220, Int.negSucc 2012552, Int.ofNat 4938381, Int.negSucc 7174368, Int.ofNat 9618417, Int.negSucc 11340371,
    Int.ofNat 12379758, Int.negSucc 12767403, Int.ofNat 11595612, Int.negSucc 10061669, Int.ofNat 6626252, Int.negSucc 3384961, Int.negSucc 1052550, Int.ofNat 4641591,
    Int.negSucc 7684654, Int.ofNat 9559615, Int.negSucc 9088280, Int.ofNat 7883639, Int.negSucc 4102171, Int.ofNat 631478, Int.ofNat 3273042, Int.negSucc 6117053,
    Int.ofNat 6487603, Int.negSucc 6136385, Int.ofNat 2938081, Int.ofNat 80464, Int.negSucc 2696143, Int.ofNat 4923991, Int.negSucc 3826697, Int.ofNat 2654033,
    Int.negSucc 183923, Int.negSucc 2560592, Int.ofNat 2521528, Int.negSucc 2357261, Int.ofNat 892936, Int.ofNat 2049109, Int.negSucc 1682333, Int.ofNat 1371831,
    Int.negSucc 312514, Int.negSucc 2506269, Int.ofNat 1747699, Int.negSucc 171247, Int.negSucc 958175, Int.ofNat 1059369, Int.negSucc 469032, Int.negSucc 131605,
    Int.ofNat 354552, Int.negSucc 251568, Int.ofNat 61769, Int.ofNat 51379, Int.negSucc 67241, Int.ofNat 37268, Int.negSucc 7770, Int.negSucc 5566,
    Int.ofNat 6830, Int.negSucc 3931, Int.ofNat 1350, Int.negSucc 112, Int.negSucc 217, Int.ofNat 191, Int.negSucc 105, Int.ofNat 44,
    Int.negSucc 16, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1584658, Int.ofNat 2976973, Int.negSucc 3083848, Int.ofNat 2789363, Int.negSucc 2799711, Int.ofNat 2364296, Int.negSucc 2244754, Int.ofNat 1624189,
    Int.negSucc 1333611, Int.ofNat 504675, Int.negSucc 17398, Int.negSucc 985827, Int.ofNat 1644346, Int.negSucc 2686053, Int.ofNat 3392040, Int.negSucc 4201168,
    Int.ofNat 4698642, Int.negSucc 4896762, Int.ofNat 4834503, Int.negSucc 4088827, Int.ofNat 3190654, Int.negSucc 1503983, Int.negSucc 133141, Int.ofNat 2133855,
    Int.negSucc 3791066, Int.ofNat 4904261, Int.negSucc 5408664, Int.ofNat 4579669, Int.negSucc 3161626, Int.ofNat 662253, Int.ofNat 1913562, Int.negSucc 4023874,
    Int.ofNat 5410245, Int.negSucc 4873970, Int.ofNat 3267906, Int.negSucc 480301, Int.negSucc 2631120, Int.ofNat 4261972, Int.negSucc 4906489, Int.ofNat 3224683,
    Int.negSucc 314224, Int.negSucc 2056615, Int.ofNat 4089456, Int.negSucc 3789112, Int.ofNat 1659009, Int.negSucc 75232, Int.negSucc 2229239, Int.ofNat 2634459,
    Int.negSucc 1429104, Int.ofNat 1084864, Int.ofNat 286163, Int.negSucc 1039489, Int.ofNat 912858, Int.negSucc 307081, Int.negSucc 208106, Int.ofNat 357667,
    Int.negSucc 228544, Int.ofNat 42373, Int.ofNat 60668, Int.negSucc 69887, Int.ofNat 37094, Int.negSucc 6745, Int.negSucc 6613, Int.ofNat 7567,
    Int.negSucc 4301, Int.ofNat 1456, Int.negSucc 93, Int.negSucc 266, Int.ofNat 229, Int.negSucc 126, Int.ofNat 53, Int.negSucc 20,
    Int.ofNat 5, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3615185, Int.negSucc 7268224, Int.ofNat 6969831, Int.negSucc 6739612, Int.ofNat 6146409, Int.negSucc 5602279, Int.ofNat 4655630, Int.negSucc 3738459,
    Int.ofNat 2396340, Int.negSucc 1083225, Int.negSucc 613482, Int.ofNat 2236358, Int.negSucc 4082252, Int.ofNat 5742273, Int.negSucc 7308571, Int.ofNat 8516529,
    Int.negSucc 9190017, Int.ofNat 9339338, Int.negSucc 8544974, Int.ofNat 7204973, Int.negSucc 4823125, Int.ofNat 2170246, Int.ofNat 1039666, Int.negSucc 3931310,
    Int.ofNat 6329448, Int.negSucc 7780955, Int.ofNat 7686042, Int.negSucc 6510249, Int.ofNat 3687740, Int.negSucc 514892, Int.negSucc 2932203, Int.ofNat 5516843,
    Int.negSucc 6433621, Int.ofNat 5936910, Int.negSucc 3337853, Int.ofNat 232559, Int.ofNat 2910695, Int.negSucc 5024806, Int.ofNat 4837341, Int.negSucc 3343367,
    Int.ofNat 355804, Int.ofNat 2487367, Int.negSucc 3700978, Int.ofNat 3565100, Int.negSucc 1567472, Int.negSucc 960035, Int.ofNat 2143769, Int.negSucc 2356314,
    Int.ofNat 1127009, Int.ofNat 629224, Int.negSucc 1013767, Int.ofNat 712848, Int.negSucc 137195, Int.negSucc 270426, Int.ofNat 343128, Int.negSucc 193877,
    Int.ofNat 19063, Int.ofNat 68913, Int.negSucc 70103, Int.ofNat 35186, Int.negSucc 5066, Int.negSucc 7674, Int.ofNat 8139, Int.negSucc 4545,
    Int.ofNat 1508, Int.negSucc 61, Int.negSucc 315, Int.ofNat 266, Int.negSucc 146, Int.ofNat 63, Int.negSucc 24, Int.ofNat 7,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1013764, Int.ofNat 2178773, Int.negSucc 1963523, Int.ofNat 2054852, Int.negSucc 1761268, Int.ofNat 1785214, Int.negSucc 1395740, Int.ofNat 1337347,
    Int.negSucc 844705, Int.ofNat 691379, Int.negSucc 118191, Int.negSucc 125093, Int.ofNat 705641, Int.negSucc 999798, Int.ofNat 1455890, Int.negSucc 1719991,
    Int.ofNat 1887099, Int.negSucc 2013771, Int.ofNat 1771074, Int.negSucc 1673111, Int.ofNat 1054677, Int.negSucc 728575, Int.negSucc 4487, Int.ofNat 441509,
    Int.negSucc 880131, Int.ofNat 1226890, Int.negSucc 1087821, Int.ofNat 1167634, Int.negSucc 593126, Int.ofNat 362882, Int.ofNat 107656, Int.negSucc 515989,
    Int.ofNat 459650, Int.negSucc 761036, Int.ofNat 389290, Int.negSucc 268561, Int.ofNat 163454, Int.ofNat 361379, Int.negSucc 131032, Int.ofNat 417081,
    Int.negSucc 389529, Int.negSucc 61875, Int.negSucc 167284, Int.negSucc 132763, Int.ofNat 281391, Int.ofNat 412893, Int.ofNat 25452, Int.ofNat 43126,
    Int.negSucc 80880, Int.negSucc 885004, Int.ofNat 482701, Int.ofNat 19695, Int.negSucc 308816, Int.ofNat 310374, Int.negSucc 150526, Int.negSucc 5592,
    Int.ofNat 74950, Int.negSucc 67644, Int.ofNat 31619, Int.negSucc 2838, Int.negSucc 8674, Int.ofNat 8501, Int.negSucc 4638, Int.ofNat 1494,
    Int.negSucc 12, Int.negSucc 362, Int.ofNat 298, Int.negSucc 165, Int.ofNat 71, Int.negSucc 27, Int.ofNat 7, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1227137, Int.ofNat 2353245, Int.negSucc 2332887, Int.ofNat 2104487, Int.negSucc 1955043, Int.ofNat 1582894, Int.negSucc 1288372, Int.ofNat 758167,
    Int.negSucc 309195, Int.negSucc 368716, Int.ofNat 950009, Int.negSucc 1710003, Int.ofNat 2339446, Int.negSucc 3032823, Int.ofNat 3542861, Int.negSucc 3937383,
    Int.ofNat 4093223, Int.negSucc 3934555, Int.ofNat 3520205, Int.negSucc 2676451, Int.ofNat 1655894, Int.negSucc 306512, Int.negSucc 1009639, Int.ofNat 2280153,
    Int.negSucc 3227551, Int.ofNat 3632006, Int.negSucc 3518688, Int.ofNat 2633079, Int.negSucc 1351137, Int.negSucc 292508, Int.ofNat 1848640, Int.negSucc 2865656,
    Int.ofNat 3272034, Int.negSucc 2625603, Int.ofNat 1346529, Int.ofNat 289135, Int.negSucc 1901739, Int.ofNat 2559513, Int.negSucc 2491219, Int.ofNat 1392246,
    Int.ofNat 260707, Int.negSucc 1421005, Int.ofNat 2144770, Int.negSucc 1782704, Int.ofNat 523076, Int.ofNat 312759, Int.negSucc 1180232, Int.ofNat 1198773,
    Int.negSucc 464923, Int.ofNat 252146, Int.ofNat 144861, Int.negSucc 317590, Int.ofNat 261680, Int.negSucc 102733, Int.negSucc 28719, Int.ofNat 77752,
    Int.negSucc 62516, Int.ofNat 26655, Int.negSucc 256, Int.negSucc 9520, Int.ofNat 8615, Int.negSucc 4566, Int.ofNat 1411, Int.ofNat 50,
    Int.negSucc 407, Int.ofNat 326, Int.negSucc 180, Int.ofNat 78, Int.negSucc 30, Int.ofNat 9, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1220056, Int.negSucc 2442305, Int.ofNat 2328748, Int.negSucc 2217908, Int.ofNat 1981859, Int.negSucc 1745096, Int.ofNat 1369402, Int.negSucc 992656,
    Int.ofNat 470121, Int.ofNat 42663, Int.negSucc 684216, Int.ofNat 1284689, Int.negSucc 1953759, Int.ofNat 2524792, Int.negSucc 3050113, Int.ofNat 3404012,
    Int.negSucc 3558900, Int.ofNat 3486253, Int.negSucc 3080793, Int.ofNat 2465444, Int.negSucc 1500858, Int.ofNat 467481, Int.ofNat 727289, Int.negSucc 1742681,
    Int.ofNat 2548332, Int.negSucc 2951105, Int.ofNat 2796337, Int.negSucc 2244680, Int.ofNat 1134120, Int.ofNat 40358, Int.negSucc 1275169, Int.ofNat 2121769,
    Int.negSucc 2362080, Int.ofNat 2084537, Int.negSucc 1074201, Int.negSucc 46044, Int.ofNat 1163307, Int.negSucc 1852450, Int.ofNat 1714161, Int.negSucc 1145976,
    Int.ofNat 38334, Int.ofNat 947877, Int.negSucc 1338754, Int.ofNat 1271219, Int.negSucc 510328, Int.negSucc 375057, Int.ofNat 755166, Int.negSucc 833761,
    Int.ofNat 373361, Int.ofNat 225631, Int.negSucc 296437, Int.ofNat 201993, Int.negSucc 55397, Int.negSucc 47645, Int.ofNat 76663, Int.negSucc 55015,
    Int.ofNat 20719, Int.ofNat 2427, Int.negSucc 10118, Int.ofNat 8462, Int.negSucc 4330, Int.ofNat 1261, Int.ofNat 127, Int.negSucc 445,
    Int.ofNat 347, Int.negSucc 191, Int.ofNat 83, Int.negSucc 32, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 203790, Int.ofNat 464653, Int.negSucc 400157, Int.ofNat 451521, Int.negSucc 375853, Int.ofNat 420413, Int.negSucc 329320, Int.ofNat 363059,
    Int.negSucc 254332, Int.ofNat 271010, Int.negSucc 148055, Int.ofNat 141010, Int.negSucc 16545, Int.negSucc 18255, Int.ofNat 120775, Int.negSucc 180853,
    Int.ofNat 231776, Int.negSucc 304666, Int.ofNat 281374, Int.negSucc 343514, Int.ofNat 249336, Int.negSucc 269851, Int.ofNat 145978, Int.negSucc 98319,
    Int.ofNat 10547, Int.ofNat 106052, Int.negSucc 110770, Int.ofNat 246518, Int.negSucc 183823, Int.ofNat 238611, Int.negSucc 176763, Int.ofNat 69331,
    Int.negSucc 53653, Int.negSucc 151793, Int.ofNat 152372, Int.negSucc 222366, Int.ofNat 247308, Int.negSucc 43054, Int.ofNat 40204, Int.ofNat 172115,
    Int.negSucc 255626, Int.ofNat 122177, Int.negSucc 160132, Int.negSucc 31803, Int.ofNat 171183, Int.ofNat 46320, Int.ofNat 82073, Int.ofNat 10000,
    Int.negSucc 85029, Int.negSucc 250428, Int.ofNat 138094, Int.negSucc 13254, Int.negSucc 60385, Int.ofNat 71567, Int.negSucc 45720, Int.ofNat 14349,
    Int.ofNat 4933, Int.negSucc 10385, Int.ofNat 8041, Int.negSucc 3945, Int.ofNat 1056, Int.ofNat 211, Int.negSucc 476, Int.ofNat 359,
    Int.negSucc 196, Int.ofNat 86, Int.negSucc 33, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 417446, Int.ofNat 786164, Int.negSucc 780825, Int.ofNat 676076, Int.negSucc 614494, Int.ofNat 449152, Int.negSucc 327332, Int.ofNat 99682,
    Int.ofNat 81918, Int.negSucc 361349, Int.ofNat 587932, Int.negSucc 884699, Int.ofNat 1116165, Int.negSucc 1363310, Int.ofNat 1528925, Int.negSucc 1631885,
    Int.ofNat 1641696, Int.negSucc 1509288, Int.ofNat 1292723, Int.negSucc 898098, Int.ofNat 466480, Int.ofNat 84736, Int.negSucc 584907, Int.ofNat 1039329,
    Int.negSucc 1345981, Int.ofNat 1410842, Int.negSucc 1290784, Int.ofNat 864954, Int.negSucc 338096, Int.negSucc 296401, Int.ofNat 848287, Int.negSucc 1145518,
    Int.ofNat 1213952, Int.negSucc 869004, Int.ofNat 343378, Int.ofNat 266456, Int.negSucc 822477, Int.ofNat 957641, Int.negSucc 850822, Int.ofNat 376896,
    Int.ofNat 242853, Int.negSucc 594686, Int.ofNat 785316, Int.negSucc 570851, Int.ofNat 66821, Int.ofNat 174232, Int.negSucc 436297, Int.ofNat 380725,
    Int.negSucc 81475, Int.ofNat 77246, Int.ofNat 19950, Int.negSucc 65989, Int.ofNat 62937, Int.negSucc 35427, Int.ofNat 8118, Int.ofNat 7007,
    Int.negSucc 10269, Int.ofNat 7376, Int.negSucc 3441, Int.ofNat 813, Int.ofNat 295, Int.negSucc 497, Int.ofNat 362, Int.negSucc 197,
    Int.ofNat 87, Int.negSucc 33, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LHA_cc1_p9 : List (List Int) := [
  [
    Int.ofNat 392263, Int.negSucc 769276, Int.ofNat 738672, Int.negSucc 676859, Int.ofNat 597326, Int.negSucc 485341, Int.ofNat 352463, Int.negSucc 188035,
    Int.ofNat 1990, Int.ofNat 208250, Int.negSucc 433613, Int.ofNat 664505, Int.negSucc 891893, Int.ofNat 1092271, Int.negSucc 1256738, Int.ofNat 1352393,
    Int.negSucc 1372732, Int.ofNat 1289739, Int.negSucc 1104263, Int.ofNat 815836, Int.negSucc 438098, Int.ofNat 17529, Int.ofNat 419341, Int.negSucc 784969,
    Int.ofNat 1051393, Int.negSucc 1138984, Int.ofNat 1039605, Int.negSucc 757935, Int.ofNat 320522, Int.ofNat 147160, Int.negSucc 596779, Int.ofNat 863206,
    Int.negSucc 916690, Int.ofNat 728487, Int.negSucc 318944, Int.negSucc 121939, Int.ofNat 540187, Int.negSucc 723381, Int.ofNat 638254, Int.negSucc 358752,
    Int.negSucc 87884, Int.ofNat 411015, Int.negSucc 540111, Int.ofNat 453183, Int.negSucc 117945, Int.negSucc 154395, Int.ofNat 300431, Int.negSucc 296698,
    Int.ofNat 94890, Int.ofNat 42082, Int.negSucc 64654, Int.ofNat 51752, Int.negSucc 25036, Int.ofNat 2549, Int.ofNat 8458, Int.negSucc 9762,
    Int.ofNat 6512, Int.negSucc 2859, Int.ofNat 551, Int.ofNat 373, Int.negSucc 506, Int.ofNat 356, Int.negSucc 192, Int.ofNat 85,
    Int.negSucc 34, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 122813, Int.ofNat 254595, Int.negSucc 234102, Int.ofNat 231804, Int.negSucc 198349, Int.ofNat 183883, Int.negSucc 135695, Int.ofNat 107871,
    Int.negSucc 44643, Int.ofNat 3709, Int.ofNat 70734, Int.negSucc 120719, Int.ofNat 195600, Int.negSucc 244613, Int.ofNat 301054, Int.negSucc 332967,
    Int.ofNat 347394, Int.negSucc 344133, Int.ofNat 298629, Int.negSucc 249663, Int.ofNat 147717, Int.negSucc 61812, Int.negSucc 59688, Int.ofNat 149035,
    Int.negSucc 227077, Int.ofNat 272808, Int.negSucc 254535, Int.ofNat 225239, Int.negSucc 117527, Int.ofNat 28020, Int.ofNat 86398, Int.negSucc 172092,
    Int.ofNat 193196, Int.negSucc 202811, Int.ofNat 115869, Int.negSucc 34719, Int.negSucc 57250, Int.ofNat 150187, Int.negSucc 139725, Int.ofNat 131054,
    Int.negSucc 49350, Int.negSucc 56506, Int.ofNat 84937, Int.negSucc 116895, Int.ofNat 74779, Int.ofNat 35672, Int.negSucc 45150, Int.ofNat 73271,
    Int.negSucc 47376, Int.negSucc 57598, Int.ofNat 39314, Int.negSucc 15407, Int.negSucc 1956, Int.ofNat 9188, Int.negSucc 8900, Int.ofNat 5515,
    Int.negSucc 2242, Int.ofNat 294, Int.ofNat 437, Int.negSucc 502, Int.ofNat 342, Int.negSucc 183, Int.ofNat 81, Int.negSucc 32,
    Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 59913, Int.ofNat 104797, Int.negSucc 108885, Int.ofNat 82432, Int.negSucc 75555, Int.ofNat 37065, Int.negSucc 19059, Int.negSucc 31026,
    Int.ofNat 59355, Int.negSucc 117671, Int.ofNat 152836, Int.negSucc 210938, Int.ofNat 245020, Int.negSucc 288204, Int.ofNat 308323, Int.negSucc 317562,
    Int.ofNat 308511, Int.negSucc 267800, Int.ofNat 219386, Int.negSucc 128539, Int.ofNat 46460, Int.ofNat 66424, Int.negSucc 152674, Int.ofNat 231998,
    Int.negSucc 275381, Int.ofNat 265361, Int.negSucc 229267, Int.ofNat 123197, Int.negSucc 20360, Int.negSucc 107133, Int.ofNat 201076, Int.negSucc 234846,
    Int.ofNat 230870, Int.negSucc 131228, Int.ofNat 22505, Int.ofNat 98938, Int.negSucc 196952, Int.ofNat 186578, Int.negSucc 149611, Int.ofNat 29742,
    Int.ofNat 95004, Int.negSucc 137700, Int.ofNat 161040, Int.negSucc 88326, Int.negSucc 24993, Int.ofNat 43913, Int.negSucc 92443, Int.ofNat 60736,
    Int.ofNat 7851, Int.ofNat 26989, Int.negSucc 7236, Int.negSucc 5166, Int.ofNat 9198, Int.negSucc 7761, Int.ofNat 4456, Int.negSucc 1636,
    Int.ofNat 61, Int.ofNat 481, Int.negSucc 484, Int.ofNat 320, Int.negSucc 169, Int.ofNat 74, Int.negSucc 30, Int.ofNat 9,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 95604, Int.negSucc 180914, Int.ofNat 176782, Int.negSucc 151750, Int.ofNat 132675, Int.negSucc 92137, Int.ofNat 57441, Int.negSucc 1554,
    Int.negSucc 47918, Int.ofNat 115721, Int.negSucc 175081, Int.ofNat 245324, Int.negSucc 303072, Int.ofNat 358496, Int.negSucc 395796, Int.ofNat 413289,
    Int.negSucc 407851, Int.ofNat 366859, Int.negSucc 303607, Int.ofNat 201231, Int.negSucc 87849, Int.negSucc 45989, Int.ofNat 168114, Int.negSucc 270357,
    Int.ofNat 335473, Int.negSucc 339618, Int.ofNat 296904, Int.negSucc 188023, Int.ofNat 54183, Int.ofNat 92764, Int.negSucc 217660, Int.ofNat 276106,
    Int.negSucc 276783, Int.ofNat 188128, Int.negSucc 56815, Int.negSucc 81047, Int.ofNat 200812, Int.negSucc 222506, Int.ofNat 182312, Int.negSucc 70638,
    Int.negSucc 71301, Int.ofNat 146252, Int.negSucc 174532, Int.ofNat 119415, Int.negSucc 1353, Int.negSucc 55044, Int.ofNat 98950, Int.negSucc 79506,
    Int.ofNat 7624, Int.negSucc 958, Int.negSucc 7038, Int.ofNat 8584, Int.negSucc 6450, Int.ofNat 3410, Int.negSucc 1081, Int.negSucc 133,
    Int.ofNat 503, Int.negSucc 455, Int.ofNat 291, Int.negSucc 153, Int.ofNat 67, Int.negSucc 27, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 58700, Int.ofNat 113584, Int.negSucc 108895, Int.ofNat 96481, Int.negSucc 82882, Int.ofNat 61457, Int.negSucc 38474, Int.ofNat 8082,
    Int.ofNat 23785, Int.negSucc 61299, Int.ofNat 99049, Int.negSucc 138451, Int.ofNat 175034, Int.negSucc 206673, Int.ofNat 230594, Int.negSucc 241435,
    Int.ofNat 239180, Int.negSucc 217472, Int.ofNat 180003, Int.negSucc 123687, Int.ofNat 55786, Int.ofNat 19045, Int.negSucc 92379, Int.ofNat 151178,
    Int.negSucc 190633, Int.ofNat 196432, Int.negSucc 171992, Int.ofNat 115142, Int.negSucc 36973, Int.negSucc 43861, Int.ofNat 116970, Int.negSucc 153927,
    Int.ofNat 155294, Int.negSucc 113221, Int.ofNat 39007, Int.ofNat 36176, Int.negSucc 103882, Int.ofNat 124629, Int.negSucc 102843, Int.ofNat 48554,
    Int.ofNat 29265, Int.negSucc 77281, Int.ofNat 92985, Int.negSucc 70443, Int.ofNat 8612, Int.ofNat 31626, Int.negSucc 52166, Int.ofNat 46202,
    Int.negSucc 8445, Int.negSucc 7699, Int.ofNat 7505, Int.negSucc 5084, Int.ofNat 2441, Int.negSucc 605, Int.negSucc 280, Int.ofNat 501,
    Int.negSucc 416, Int.ofNat 259, Int.negSucc 134, Int.ofNat 58, Int.negSucc 23, Int.ofNat 8, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 17978, Int.negSucc 36128, Int.ofNat 33622, Int.negSucc 31480, Int.ofNat 26467, Int.negSucc 21906, Int.ofNat 14201, Int.negSucc 7187,
    Int.negSucc 3100, Int.ofNat 12183, Int.negSucc 24192, Int.ofNat 34123, Int.negSucc 45787, Int.ofNat 54204, Int.negSucc 62145, Int.ofNat 65747,
    Int.negSucc 65977, Int.ofNat 61632, Int.negSucc 51451, Int.ofNat 38249, Int.negSucc 18947, Int.ofNat 337, Int.ofNat 20966, Int.negSucc 36897,
    Int.ofNat 48960, Int.negSucc 52989, Int.ofNat 47137, Int.negSucc 35701, Int.ofNat 14473, Int.ofNat 5073, Int.negSucc 25649, Int.ofNat 38018,
    Int.negSucc 39668, Int.ofNat 34058, Int.negSucc 15315, Int.negSucc 2572, Int.ofNat 20504, Int.negSucc 31440, Int.ofNat 27095, Int.negSucc 18575,
    Int.negSucc 145, Int.ofNat 16222, Int.negSucc 20829, Int.ofNat 20541, Int.negSucc 7612, Int.negSucc 7733, Int.ofNat 11141, Int.negSucc 13009,
    Int.ofNat 5138, Int.ofNat 6155, Int.negSucc 3774, Int.ofNat 1603, Int.negSucc 226, Int.negSucc 375, Int.ofNat 478, Int.negSucc 369,
    Int.ofNat 223, Int.negSucc 115, Int.ofNat 50, Int.negSucc 20, Int.ofNat 6, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2930, Int.negSucc 4383, Int.ofNat 5045, Int.negSucc 2707, Int.ofNat 2581, Int.ofNat 647, Int.negSucc 1529, Int.ofNat 5568,
    Int.negSucc 7099, Int.ofNat 11619, Int.negSucc 13506, Int.ofNat 17775, Int.negSucc 19442, Int.ofNat 22277, Int.negSucc 22856, Int.ofNat 22822,
    Int.negSucc 21378, Int.ofNat 17419, Int.negSucc 13470, Int.ofNat 5914, Int.negSucc 131, Int.negSucc 8447, Int.ofNat 13842, Int.negSucc 18935,
    Int.ofNat 20812, Int.negSucc 18418, Int.ofNat 14789, Int.negSucc 5356, Int.negSucc 2135, Int.ofNat 11687, Int.negSucc 17389, Int.ofNat 17965,
    Int.negSucc 16201, Int.ofNat 6394, Int.ofNat 2044, Int.negSucc 11120, Int.ofNat 17301, Int.negSucc 13628, Int.ofNat 9514, Int.ofNat 1500,
    Int.negSucc 10837, Int.ofNat 11967, Int.negSucc 12449, Int.ofNat 4537, Int.ofNat 4884, Int.negSucc 4273, Int.ofNat 7595, Int.negSucc 3452,
    Int.negSucc 2403, Int.negSucc 2604, Int.ofNat 922, Int.ofNat 49, Int.negSucc 422, Int.ofNat 438, Int.negSucc 319, Int.ofNat 187,
    Int.negSucc 95, Int.ofNat 41, Int.negSucc 17, Int.ofNat 4, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 7847, Int.ofNat 14339, Int.negSucc 14188, Int.ofNat 11292, Int.negSucc 9616, Int.ofNat 5129, Int.negSucc 1911, Int.negSucc 4082,
    Int.ofNat 8684, Int.negSucc 15728, Int.ofNat 21148, Int.negSucc 28147, Int.ofNat 33180, Int.negSucc 38270, Int.ofNat 41050, Int.negSucc 41874,
    Int.ofNat 40323, Int.negSucc 34981, Int.ofNat 27896, Int.negSucc 16524, Int.ofNat 5045, Int.ofNat 8751, Int.negSucc 20258, Int.ofNat 29703,
    Int.negSucc 34865, Int.ofNat 33473, Int.negSucc 27937, Int.ofNat 15293, Int.negSucc 1633, Int.negSucc 13267, Int.ofNat 24710, Int.negSucc 28670,
    Int.ofNat 27154, Int.negSucc 15905, Int.ofNat 2092, Int.ofNat 11820, Int.negSucc 22887, Int.ofNat 22393, Int.negSucc 16880, Int.ofNat 3752,
    Int.ofNat 10738, Int.negSucc 16450, Int.ofNat 17999, Int.negSucc 10229, Int.negSucc 2696, Int.ofNat 6644, Int.negSucc 10550, Int.ofNat 7034,
    Int.ofNat 975, Int.ofNat 408, Int.ofNat 229, Int.negSucc 428, Int.ofNat 386, Int.negSucc 267, Int.ofNat 153, Int.negSucc 77,
    Int.ofNat 33, Int.negSucc 14, Int.ofNat 4, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

def st_LHA_cc1_M : List (List Int) := st_LHA_cc1_p0 ++ st_LHA_cc1_p1 ++ st_LHA_cc1_p2 ++ st_LHA_cc1_p3 ++ st_LHA_cc1_p4 ++ st_LHA_cc1_p5 ++ st_LHA_cc1_p6 ++ st_LHA_cc1_p7 ++ st_LHA_cc1_p8 ++ st_LHA_cc1_p9
def st_LHA_cc1 : List (List Int) × Nat := (st_LHA_cc1_M, 325289035098413)
private theorem cert_LHA_cc1_join :
    bTube2DEq (bsSum4IntTube2D st_LHA_ccc4 st_LHA_ccc5 st_LHA_ccc6 st_LHA_ccc7) st_LHA_cc1 = true := by decide +kernel

theorem cert_LHA_cc1 :
    bTube2DEq (fStageC2Half false 16 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_LHA_cc1 = true := by
  unfold fStageC2Half
  simp only [Nat.add_eq, Nat.reduceAdd]
  with_reducible rw [eq_of_bTube2DEq cert_LHA_ccc4, eq_of_bTube2DEq cert_LHA_ccc5, eq_of_bTube2DEq cert_LHA_ccc6, eq_of_bTube2DEq cert_LHA_ccc7]
  exact cert_LHA_cc1_join

end TruthMines.UnconditionalPrimeGaps

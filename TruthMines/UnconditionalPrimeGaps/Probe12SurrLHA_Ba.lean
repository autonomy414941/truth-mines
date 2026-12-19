import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_Ba2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_bxc3_p0 : List (List Int) := [
  [
    Int.ofNat 41118852162863, Int.negSucc 57343019320862, Int.ofNat 1917656456235, Int.ofNat 43591271257667, Int.negSucc 52046928007142, Int.ofNat 28153484684896, Int.ofNat 2778988728078, Int.negSucc 19551840980310,
    Int.ofNat 18714779747756, Int.negSucc 9569346733451, Int.ofNat 1770393954971, Int.ofNat 1371789022762, Int.negSucc 1416948074374, Int.ofNat 686626805974, Int.negSucc 224180856551, Int.ofNat 64081370460,
    Int.negSucc 19711490611, Int.ofNat 3399477724, Int.ofNat 1593331370, Int.negSucc 908956853, Int.negSucc 328468467, Int.ofNat 412779650, Int.ofNat 9922429, Int.negSucc 185338304,
    Int.ofNat 46643140, Int.ofNat 76399610, Int.negSucc 37693789, Int.negSucc 23077759, Int.ofNat 26309502, Int.ofNat 6166188, Int.negSucc 16842171, Int.negSucc 1326948,
    Int.ofNat 8590553, Int.negSucc 4597718, Int.negSucc 6305576, Int.ofNat 6870799, Int.ofNat 5704046, Int.negSucc 3859976, Int.negSucc 2645017, Int.ofNat 394673,
    Int.negSucc 171287, Int.ofNat 861949, Int.ofNat 479589, Int.negSucc 572468, Int.ofNat 286501, Int.negSucc 63736, Int.negSucc 425127, Int.ofNat 315405,
    Int.ofNat 51026, Int.negSucc 126553, Int.ofNat 101551, Int.negSucc 48437, Int.negSucc 13226, Int.ofNat 25735, Int.negSucc 18711, Int.ofNat 9541,
    Int.negSucc 1159, Int.negSucc 1216, Int.ofNat 1615, Int.negSucc 1144, Int.ofNat 510, Int.negSucc 243, Int.ofNat 73, Int.negSucc 25,
    Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12636846379436, Int.negSucc 32686116333661, Int.ofNat 46928762381991, Int.negSucc 51995370193996, Int.ofNat 39376811663093, Int.negSucc 15333723323625, Int.negSucc 6047101313023, Int.ofNat 15262943271556,
    Int.negSucc 13061907630972, Int.ofNat 6387372208645, Int.negSucc 1209595998276, Int.negSucc 784468920152, Int.ofNat 810618075480, Int.negSucc 376829352297, Int.ofNat 115995954688, Int.negSucc 32470711279,
    Int.ofNat 10397445675, Int.negSucc 1532634302, Int.negSucc 1147782551, Int.ofNat 549842588, Int.ofNat 190048013, Int.negSucc 246339975, Int.ofNat 3534718, Int.ofNat 94410725,
    Int.negSucc 24520227, Int.negSucc 34126459, Int.ofNat 24794614, Int.ofNat 17904208, Int.negSucc 12066610, Int.ofNat 210737, Int.ofNat 3768853, Int.negSucc 8660060,
    Int.negSucc 4458231, Int.ofNat 427875, Int.ofNat 750450, Int.ofNat 4186113, Int.ofNat 4807506, Int.negSucc 34743, Int.negSucc 4761079, Int.negSucc 2670398,
    Int.ofNat 1573938, Int.ofNat 1131660, Int.ofNat 366223, Int.ofNat 492835, Int.negSucc 622843, Int.negSucc 424626, Int.ofNat 248000, Int.negSucc 79582,
    Int.ofNat 79486, Int.ofNat 122385, Int.negSucc 107694, Int.ofNat 10840, Int.ofNat 5601, Int.negSucc 19756, Int.ofNat 15950, Int.negSucc 4740,
    Int.ofNat 1722, Int.ofNat 1279, Int.negSucc 1255, Int.ofNat 683, Int.negSucc 471, Int.ofNat 129, Int.negSucc 70, Int.ofNat 14,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 81210942035363, Int.ofNat 117392959612755, Int.negSucc 16259416154585, Int.negSucc 69393149634694, Int.ofNat 90674472611186, Int.negSucc 54067381569357, Int.ofNat 2480696020050, Int.ofNat 27209101251276,
    Int.negSucc 27896554269492, Int.ofNat 14295635220281, Int.negSucc 2263759920949, Int.negSucc 2542798774495, Int.ofNat 2465477177580, Int.negSucc 1190379085992, Int.ofNat 389433245440, Int.negSucc 109185213450,
    Int.ofNat 32823348674, Int.negSucc 6190706384, Int.negSucc 2224719126, Int.ofNat 1477016350, Int.ofNat 421749748, Int.negSucc 642077846, Int.ofNat 8143622, Int.ofNat 263897435,
    Int.negSucc 68111478, Int.negSucc 103233901, Int.ofNat 62795904, Int.ofNat 42540134, Int.negSucc 37686209, Int.negSucc 5275390, Int.ofNat 18786189, Int.negSucc 10313536,
    Int.negSucc 13385159, Int.ofNat 4029982, Int.ofNat 6510228, Int.ofNat 327617, Int.ofNat 2005962, Int.ofNat 3010383, Int.negSucc 4520670, Int.negSucc 4062859,
    Int.ofNat 2215975, Int.ofNat 1147221, Int.ofNat 186075, Int.ofNat 810247, Int.negSucc 940465, Int.negSucc 422226, Int.ofNat 496882, Int.negSucc 275919,
    Int.ofNat 102395, Int.ofNat 202437, Int.negSucc 187881, Int.ofNat 43061, Int.ofNat 10892, Int.negSucc 36389, Int.ofNat 28854, Int.negSucc 10426,
    Int.ofNat 2606, Int.ofNat 2148, Int.negSucc 2258, Int.ofNat 1311, Int.negSucc 768, Int.ofNat 246, Int.negSucc 107, Int.ofNat 25,
    Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 36397398176731, Int.ofNat 93883066577505, Int.negSucc 132870383231626, Int.ofNat 142353463249890, Int.negSucc 100044478950600, Int.ofNat 28698605544177, Int.ofNat 28740874144659, Int.negSucc 47494532829173,
    Int.ofNat 34627059573997, Int.negSucc 12964367291488, Int.negSucc 996543638149, Int.ofNat 4703574478382, Int.negSucc 3267491116512, Int.ofNat 1333811324944, Int.negSucc 382719336426, Int.ofNat 103964075848,
    Int.negSucc 32849989579, Int.ofNat 4229113893, Int.ofNat 4108138377, Int.negSucc 1769590658, Int.negSucc 907304043, Int.ofNat 887234944, Int.ofNat 102987730, Int.negSucc 422112804,
    Int.ofNat 72074233, Int.ofNat 182528338, Int.negSucc 74146576, Int.negSucc 61096033, Int.ofNat 56821335, Int.ofNat 18239162, Int.negSucc 38975826, Int.negSucc 4565532,
    Int.ofNat 21135653, Int.negSucc 9002947, Int.negSucc 14610020, Int.ofNat 14879266, Int.ofNat 12288192, Int.negSucc 9229657, Int.negSucc 5740227, Int.ofNat 1688256,
    Int.negSucc 140154, Int.ofNat 1456569, Int.ofNat 943057, Int.negSucc 1104071, Int.ofNat 499666, Int.negSucc 129880, Int.negSucc 789706, Int.ofNat 616078,
    Int.ofNat 95869, Int.negSucc 246334, Int.ofNat 190600, Int.negSucc 90289, Int.negSucc 26408, Int.ofNat 49545, Int.negSucc 34642, Int.ofNat 17157,
    Int.negSucc 1587, Int.negSucc 2505, Int.ofNat 2982, Int.negSucc 2053, Int.ofNat 873, Int.negSucc 410, Int.ofNat 116, Int.negSucc 40,
    Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 83941457226419, Int.negSucc 137229347233900, Int.ofNat 63163902441483, Int.ofNat 13618896291652, Int.negSucc 57735695745971, Int.ofNat 59783827690053, Int.negSucc 35475648070451, Int.ofNat 8401851206748,
    Int.ofNat 6853425253103, Int.negSucc 9380291445882, Int.ofNat 5734859160818, Int.negSucc 1928047488922, Int.ofNat 110467160800, Int.ofNat 242793790718, Int.negSucc 132482450000, Int.ofNat 36243978879,
    Int.negSucc 9037019735, Int.ofNat 4244400067, Int.negSucc 1379120683, Int.negSucc 322205885, Int.ofNat 432082202, Int.negSucc 35706048, Int.negSucc 149792809, Int.ofNat 55103666,
    Int.ofNat 52543029, Int.negSucc 35878532, Int.negSucc 6853840, Int.ofNat 26428048, Int.negSucc 1216686, Int.negSucc 8282168, Int.negSucc 298644, Int.negSucc 2708433,
    Int.negSucc 3742471, Int.negSucc 3044796, Int.ofNat 2231284, Int.ofNat 6757115, Int.ofNat 3271092, Int.negSucc 1934102, Int.negSucc 4083050, Int.negSucc 1993701,
    Int.ofNat 1402177, Int.ofNat 1440896, Int.ofNat 273928, Int.ofNat 49017, Int.negSucc 345885, Int.negSucc 366098, Int.ofNat 47934, Int.ofNat 100019,
    Int.ofNat 62055, Int.ofNat 35857, Int.negSucc 37620, Int.negSucc 17765, Int.ofNat 3822, Int.negSucc 4288, Int.ofNat 2857, Int.ofNat 2107,
    Int.negSucc 234, Int.ofNat 690, Int.negSucc 203, Int.negSucc 139, Int.negSucc 11, Int.negSucc 70, Int.ofNat 8, Int.negSucc 9,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 42096007007018, Int.negSucc 109373743201616, Int.ofNat 158095663680204, Int.negSucc 176619507777274, Int.ofNat 136165750374883, Int.negSucc 57136725886996, Int.negSucc 13989103045628, Int.ofNat 45690243909193,
    Int.negSucc 40027792208467, Int.ofNat 19392724202781, Int.negSucc 3185046084728, Int.negSucc 2969698492928, Int.ofNat 2859994524972, Int.negSucc 1315214199384, Int.ofNat 391853047194, Int.negSucc 99144634289,
    Int.ofNat 31214948144, Int.negSucc 6589909254, Int.negSucc 2572478745, Int.ofNat 1918606291, Int.ofNat 296408153, Int.negSucc 719594387, Int.ofNat 91780697, Int.ofNat 265046775,
    Int.negSucc 103172841, Int.negSucc 91507606, Int.ofNat 75127658, Int.ofNat 32057207, Int.negSucc 40114190, Int.negSucc 229428, Int.ofNat 15884441, Int.negSucc 12605208,
    Int.negSucc 10539614, Int.ofNat 5129612, Int.ofNat 6031267, Int.ofNat 1119439, Int.ofNat 1806705, Int.ofNat 1246593, Int.negSucc 4890376, Int.negSucc 2891811,
    Int.ofNat 2730900, Int.ofNat 784638, Int.ofNat 35011, Int.ofNat 865088, Int.negSucc 1069349, Int.negSucc 414449, Int.ofNat 622730, Int.negSucc 308875,
    Int.ofNat 87627, Int.ofNat 215623, Int.negSucc 211932, Int.ofNat 54200, Int.ofNat 13341, Int.negSucc 40642, Int.ofNat 33396, Int.negSucc 13015,
    Int.ofNat 3246, Int.ofNat 2235, Int.negSucc 2680, Int.ofNat 1629, Int.negSucc 943, Int.ofNat 334, Int.negSucc 137, Int.ofNat 36,
    Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 81498175376864, Int.ofNat 147567758660653, Int.negSucc 104301634145752, Int.ofNat 43988915224387, Int.ofNat 14373952471283, Int.negSucc 50986899379537, Int.ofNat 57136604621577, Int.negSucc 40344641092103,
    Int.ofNat 17238256505942, Int.negSucc 1122742099770, Int.negSucc 4625420433697, Int.ofNat 3941502935036, Int.negSucc 1769058481850, Int.ofNat 455938022930, Int.negSucc 61796863222, Int.ofNat 16090430806,
    Int.negSucc 10530024914, Int.negSucc 187008310, Int.ofNat 3349373671, Int.negSucc 1034349924, Int.negSucc 688033354, Int.ofNat 571709895, Int.ofNat 71411476, Int.negSucc 269062423,
    Int.ofNat 53802980, Int.ofNat 111856529, Int.negSucc 46342691, Int.negSucc 32745509, Int.ofNat 33922504, Int.ofNat 8096433, Int.negSucc 26004240, Int.negSucc 2946282,
    Int.ofNat 12551345, Int.negSucc 6809031, Int.negSucc 6452006, Int.ofNat 12445117, Int.ofNat 7048845, Int.negSucc 7787611, Int.negSucc 4801981, Int.ofNat 1179433,
    Int.ofNat 769721, Int.ofNat 1310961, Int.ofNat 580811, Int.negSucc 837554, Int.ofNat 115418, Int.negSucc 96963, Int.negSucc 448279, Int.ofNat 409014,
    Int.ofNat 99944, Int.negSucc 165589, Int.ofNat 98236, Int.negSucc 52305, Int.negSucc 17967, Int.ofNat 30950, Int.negSucc 19908, Int.ofNat 10595,
    Int.negSucc 707, Int.negSucc 1594, Int.ofNat 1806, Int.negSucc 1324, Int.ofNat 532, Int.negSucc 265, Int.ofNat 73, Int.negSucc 25,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 35218852550473, Int.ofNat 93793332392313, Int.negSucc 140553563362969, Int.ofNat 163156296932864, Int.negSucc 133858476188434, Int.ofNat 67006366240428, Int.negSucc 1748423953656, Int.negSucc 32376977786209,
    Int.ofNat 33451918476135, Int.negSucc 18589292625513, Int.ofNat 4824585642022, Int.ofNat 1392014321039, Int.negSucc 2076422219996, Int.ofNat 1065895460098, Int.negSucc 327608166387, Int.ofNat 75211489624,
    Int.negSucc 22056445415, Int.ofNat 6355137755, Int.ofNat 889501083, Int.negSucc 1437016730, Int.negSucc 1467291, Int.ofNat 448035103, Int.negSucc 101917456, Int.negSucc 158902971,
    Int.ofNat 87273843, Int.ofNat 57321761, Int.negSucc 44604224, Int.negSucc 11972652, Int.ofNat 26413127, Int.ofNat 915968, Int.negSucc 20835807, Int.negSucc 1146542,
    Int.ofNat 9260844, Int.negSucc 6373800, Int.negSucc 3496194, Int.ofNat 12003520, Int.ofNat 4981430, Int.negSucc 7834393, Int.negSucc 4259750, Int.ofNat 1308123,
    Int.ofNat 1118631, Int.ofNat 1176876, Int.ofNat 270671, Int.negSucc 648927, Int.ofNat 88961, Int.negSucc 219132, Int.negSucc 296789, Int.ofNat 400800,
    Int.ofNat 37211, Int.negSucc 125105, Int.ofNat 82205, Int.negSucc 56026, Int.negSucc 6535, Int.ofNat 23662, Int.negSucc 16902, Int.ofNat 10377,
    Int.negSucc 1599, Int.negSucc 870, Int.ofNat 1369, Int.negSucc 1154, Int.ofNat 492, Int.negSucc 258, Int.ofNat 78, Int.negSucc 28,
    Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_p1 : List (List Int) := [
  [
    Int.ofNat 74302198535421, Int.negSucc 146114194176585, Int.ofNat 129684083665963, Int.negSucc 85958369726397, Int.ofNat 20356530616819, Int.ofNat 39922258221334, Int.negSucc 67846918383884, Int.ofNat 58886348125769,
    Int.negSucc 31020885915651, Int.ofNat 6301755117633, Int.ofNat 5105190073790, Int.negSucc 5925143423860, Int.ofNat 3135949170945, Int.negSucc 1006623770877, Int.ofNat 216768162255, Int.negSucc 59490969389,
    Int.ofNat 25921337729, Int.negSucc 2444977804, Int.negSucc 4915562201, Int.ofNat 1715233184, Int.ofNat 1027238066, Int.negSucc 852981734, Int.negSucc 144248006, Int.ofNat 393932129,
    Int.negSucc 33129508, Int.negSucc 170188746, Int.ofNat 65394509, Int.ofNat 70920252, Int.negSucc 48594953, Int.negSucc 20278757, Int.ofNat 23873148, Int.negSucc 3373292,
    Int.negSucc 17953162, Int.ofNat 3051918, Int.ofNat 15364842, Int.ofNat 1164900, Int.negSucc 5563351, Int.ofNat 969356, Int.negSucc 2379246, Int.negSucc 2626737,
    Int.ofNat 3091901, Int.ofNat 655181, Int.negSucc 421477, Int.ofNat 971745, Int.negSucc 1225190, Int.negSucc 426802, Int.ofNat 888064, Int.negSucc 391181,
    Int.ofNat 29516, Int.ofNat 264606, Int.negSucc 254609, Int.ofNat 65421, Int.ofNat 26922, Int.negSucc 51882, Int.ofNat 39619, Int.negSucc 14621,
    Int.ofNat 2368, Int.ofNat 3051, Int.negSucc 3287, Int.ofNat 1877, Int.negSucc 1001, Int.ofNat 354, Int.negSucc 131, Int.ofNat 35,
    Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 19926985157103, Int.negSucc 56599329800649, Int.ofNat 93093464458617, Int.negSucc 119456602067883, Int.ofNat 113586125299794, Int.negSucc 76949840900207, Int.ofNat 30295613160346, Int.ofNat 4169819216520,
    Int.negSucc 17453755004773, Int.ofNat 14913370289530, Int.negSucc 7237644894093, Int.ofNat 1651565762614, Int.ofNat 381329409602, Int.negSucc 454365304512, Int.ofNat 148354015257, Int.negSucc 13656738449,
    Int.ofNat 2780686861, Int.negSucc 7152865016, Int.ofNat 2968653929, Int.ofNat 757803304, Int.negSucc 1038438080, Int.ofNat 124891120, Int.ofNat 323766950, Int.negSucc 165392988,
    Int.negSucc 76683980, Int.ofNat 102587095, Int.ofNat 14097364, Int.negSucc 47937522, Int.ofNat 8989605, Int.ofNat 19524299, Int.negSucc 20537595, Int.negSucc 9908683,
    Int.ofNat 12730637, Int.negSucc 192825, Int.negSucc 4605903, Int.ofNat 8751736, Int.ofNat 4881771, Int.negSucc 8059625, Int.negSucc 4691500, Int.ofNat 2730604,
    Int.ofNat 1597539, Int.ofNat 442844, Int.ofNat 322253, Int.negSucc 718234, Int.negSucc 169511, Int.ofNat 77460, Int.negSucc 226292, Int.ofNat 252028,
    Int.ofNat 115034, Int.negSucc 144224, Int.ofNat 40048, Int.negSucc 13018, Int.negSucc 19894, Int.ofNat 21437, Int.negSucc 8834, Int.ofNat 3823,
    Int.ofNat 1152, Int.negSucc 1473, Int.ofNat 928, Int.negSucc 628, Int.ofNat 162, Int.negSucc 84, Int.ofNat 12, Int.negSucc 3,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 65602276716213, Int.ofNat 136823818499903, Int.negSucc 139402686579095, Int.ofNat 113365985750887, Int.negSucc 53529882863437, Int.negSucc 14911530539534, Int.ofNat 58120512998355, Int.negSucc 62130502421857,
    Int.ofNat 39707658348515, Int.negSucc 13902732658213, Int.negSucc 1003714246929, Int.ofNat 4545828950617, Int.negSucc 2916886928304, Int.ofNat 1020878993681, Int.negSucc 220745376071, Int.ofNat 60085803523,
    Int.negSucc 33782618454, Int.ofNat 8596329449, Int.ofNat 4045383869, Int.negSucc 3027099162, Int.negSucc 285991135, Int.ofNat 1023860603, Int.negSucc 226196505, Int.negSucc 329827685,
    Int.ofNat 201123729, Int.ofNat 94488104, Int.negSucc 105695603, Int.negSucc 12824043, Int.ofNat 52039621, Int.negSucc 12154019, Int.negSucc 31773969, Int.ofNat 12268764,
    Int.ofNat 12392897, Int.negSucc 12927324, Int.ofNat 528714, Int.ofNat 15395208, Int.negSucc 1186543, Int.negSucc 11078173, Int.negSucc 745113, Int.ofNat 3323367,
    Int.ofNat 365006, Int.ofNat 912936, Int.ofNat 47514, Int.negSucc 1018831, Int.ofNat 328521, Int.negSucc 103982, Int.negSucc 357858, Int.ofNat 516466,
    Int.negSucc 25907, Int.negSucc 189860, Int.ofNat 135721, Int.negSucc 72783, Int.negSucc 4561, Int.ofNat 33790, Int.negSucc 25854, Int.ofNat 14734,
    Int.negSucc 3076, Int.negSucc 1369, Int.ofNat 2059, Int.negSucc 1670, Int.ofNat 793, Int.negSucc 371, Int.ofNat 126, Int.negSucc 40,
    Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 430469983900, Int.ofNat 7155469825337, Int.negSucc 29114963290489, Int.ofNat 57179373687342, Int.negSucc 77650905050996, Int.ofNat 78080812082856, Int.negSucc 57187019910517, Int.ofNat 26696202640816,
    Int.negSucc 2022150290941, Int.negSucc 8983870964638, Int.ofNat 8850870673346, Int.negSucc 4677467930330, Int.ofNat 1462317464907, Int.negSucc 239508730158, Int.ofNat 53107349353, Int.negSucc 54137691052,
    Int.ofNat 20929175082, Int.ofNat 6185743160, Int.negSucc 7452669896, Int.ofNat 839692574, Int.ofNat 1782183784, Int.negSucc 913218054, Int.negSucc 304973081, Int.ofNat 483519830,
    Int.negSucc 16181465, Int.negSucc 207000144, Int.ofNat 73430888, Int.ofNat 75122020, Int.negSucc 56836701, Int.negSucc 21997441, Int.ofNat 26306404, Int.negSucc 1395235,
    Int.negSucc 17609850, Int.ofNat 5974066, Int.ofNat 17455680, Int.negSucc 1795957, Int.negSucc 9068052, Int.ofNat 166141, Int.negSucc 418226, Int.negSucc 631880,
    Int.ofNat 2783508, Int.negSucc 10672, Int.negSucc 630272, Int.ofNat 682659, Int.negSucc 1022139, Int.negSucc 234105, Int.ofNat 806018, Int.negSucc 312317,
    Int.negSucc 11480, Int.ofNat 191612, Int.negSucc 201984, Int.ofNat 56998, Int.ofNat 23669, Int.negSucc 41199, Int.ofNat 32027, Int.negSucc 11757,
    Int.ofNat 1545, Int.ofNat 2501, Int.negSucc 2752, Int.ofNat 1518, Int.negSucc 784, Int.ofNat 277, Int.negSucc 95, Int.ofNat 25,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 50410627645688, Int.negSucc 109102372170352, Int.ofNat 120784774524855, Int.negSucc 110754653455899, Int.ofNat 69287039795951, Int.negSucc 13193714040486, Int.negSucc 29331025031072, Int.ofNat 42445226493619,
    Int.negSucc 31687623470093, Int.ofNat 13803525019075, Int.negSucc 1545080168391, Int.negSucc 2495639795186, Int.ofNat 1990220895364, Int.negSucc 739379540304, Int.ofNat 144429924630, Int.negSucc 34043656915,
    Int.ofNat 29633241312, Int.negSucc 13053268965, Int.negSucc 1052263939, Int.ofNat 3117644687, Int.negSucc 820448681, Int.negSucc 456709037, Int.ofNat 417148074, Int.negSucc 9306215,
    Int.negSucc 139362494, Int.ofNat 52666752, Int.ofNat 43557457, Int.negSucc 33409798, Int.negSucc 8359351, Int.ofNat 9943672, Int.negSucc 9738411, Int.negSucc 3055034,
    Int.ofNat 5527506, Int.ofNat 988867, Int.ofNat 4566685, Int.ofNat 4050448, Int.negSucc 4381556, Int.negSucc 5531786, Int.negSucc 145035, Int.ofNat 2694988,
    Int.ofNat 1237952, Int.negSucc 299254, Int.negSucc 65934, Int.negSucc 225999, Int.negSucc 504981, Int.ofNat 115111, Int.ofNat 241059, Int.negSucc 37183,
    Int.ofNat 46490, Int.negSucc 14631, Int.negSucc 61304, Int.ofNat 28827, Int.negSucc 4210, Int.negSucc 4672, Int.ofNat 9560, Int.negSucc 4437,
    Int.ofNat 1959, Int.negSucc 136, Int.negSucc 653, Int.ofNat 400, Int.negSucc 307, Int.ofNat 122, Int.negSucc 51, Int.ofNat 16,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 17931673354028, Int.ofNat 35276539255259, Int.negSucc 27640064440102, Int.ofNat 4495172799151, Int.ofNat 29871210637045, Int.negSucc 57447416501895, Int.ofNat 62214065480778, Int.negSucc 44565030438552,
    Int.ofNat 19184875050370, Int.negSucc 917973871226, Int.negSucc 5591226788294, Int.ofNat 4623447656724, Int.negSucc 2032734013787, Int.ofNat 561359917722, Int.negSucc 153883841470, Int.ofNat 83983379012,
    Int.negSucc 33621153629, Int.negSucc 3135525628, Int.ofNat 8845985425, Int.negSucc 2245004183, Int.negSucc 1475306542, Int.ofNat 1253517089, Int.negSucc 36594655, Int.negSucc 441995204,
    Int.ofNat 172061894, Int.ofNat 138044279, Int.negSucc 102867693, Int.negSucc 37443355, Int.ofNat 51430801, Int.negSucc 4729963, Int.negSucc 31573542, Int.ofNat 12078353,
    Int.ofNat 14636293, Int.negSucc 7527658, Int.negSucc 332402, Int.ofNat 8653958, Int.negSucc 3059336, Int.negSucc 9410782, Int.ofNat 1361042, Int.ofNat 4801136,
    Int.negSucc 598321, Int.ofNat 163555, Int.ofNat 165879, Int.negSucc 1439737, Int.ofNat 569537, Int.ofNat 287363, Int.negSucc 584059, Int.ofNat 546078,
    Int.negSucc 1164, Int.negSucc 296962, Int.ofNat 199236, Int.negSucc 67952, Int.negSucc 22124, Int.ofNat 50291, Int.negSucc 34144, Int.ofNat 15934,
    Int.negSucc 2375, Int.negSucc 2684, Int.ofNat 2846, Int.negSucc 2004, Int.ofNat 944, Int.negSucc 401, Int.ofNat 136, Int.negSucc 41,
    Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 30730192750795, Int.ofNat 67382210598927, Int.negSucc 78958214259997, Int.ofNat 82714015826509, Int.negSucc 69060359003192, Int.ofNat 40354503633982, Int.negSucc 9133557630584, Int.negSucc 11619860818152,
    Int.ofNat 17353890228623, Int.negSucc 12791933080450, Int.ofNat 5834746846111, Int.negSucc 1385067013273, Int.negSucc 70766934034, Int.ofNat 114752361706, Int.ofNat 15094185804, Int.negSucc 15070717162,
    Int.negSucc 15259222342, Int.ofNat 14722191008, Int.negSucc 2454376409, Int.negSucc 2670588499, Int.ofNat 1855638737, Int.negSucc 139116907, Int.negSucc 584634385, Int.ofNat 355460222,
    Int.ofNat 109824718, Int.negSucc 188675680, Int.ofNat 11020234, Int.ofNat 74245845, Int.negSucc 29199585, Int.negSucc 33309327, Int.ofNat 18456363, Int.ofNat 12874934,
    Int.negSucc 14398195, Int.ofNat 567519, Int.ofNat 17936771, Int.negSucc 2543635, Int.negSucc 14231952, Int.ofNat 448910, Int.ofNat 4834956, Int.ofNat 105380,
    Int.ofNat 677688, Int.negSucc 231845, Int.negSucc 762680, Int.ofNat 494647, Int.negSucc 529538, Int.negSucc 229542, Int.ofNat 708568, Int.negSucc 189189,
    Int.negSucc 146289, Int.ofNat 166133, Int.negSucc 124212, Int.ofNat 21292, Int.ofNat 32832, Int.negSucc 32986, Int.ofNat 21018, Int.negSucc 5747,
    Int.negSucc 880, Int.ofNat 2374, Int.negSucc 2050, Int.ofNat 972, Int.negSucc 438, Int.ofNat 137, Int.negSucc 38, Int.ofNat 8,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26320564174550, Int.negSucc 56838958908319, Int.ofNat 59467914679281, Int.negSucc 43180077098955, Int.ofNat 5740828097504, Int.ofNat 34178922403521, Int.negSucc 53986977882669, Int.ofNat 47116863996287,
    Int.negSucc 25551225501367, Int.ofNat 6048968151532, Int.ofNat 3177110788058, Int.negSucc 4081288459616, Int.ofNat 2137725695886, Int.negSucc 682958613298, Int.ofNat 188349490239, Int.negSucc 87389692675,
    Int.ofNat 36623259126, Int.ofNat 302261807, Int.negSucc 8283663836, Int.ofNat 2727026239, Int.ofNat 1093634747, Int.negSucc 1216333127, Int.ofNat 207741838, Int.ofNat 363667820,
    Int.negSucc 215562982, Int.negSucc 80887045, Int.ofNat 110294385, Int.ofNat 3490941, Int.negSucc 52445636, Int.ofNat 2533795, Int.ofNat 21052931, Int.negSucc 4515067,
    Int.negSucc 9960993, Int.ofNat 12339340, Int.ofNat 11081763, Int.negSucc 11377817, Int.negSucc 8773346, Int.ofNat 4235413, Int.ofNat 2402131, Int.ofNat 178009,
    Int.ofNat 768761, Int.negSucc 823011, Int.negSucc 126571, Int.ofNat 192818, Int.negSucc 767679, Int.ofNat 339820, Int.ofNat 493554, Int.negSucc 371936,
    Int.ofNat 58044, Int.ofNat 79891, Int.negSucc 137618, Int.ofNat 73740, Int.negSucc 3157, Int.negSucc 22051, Int.ofNat 24112, Int.negSucc 12395,
    Int.ofNat 3515, Int.ofNat 595, Int.negSucc 1817, Int.ofNat 1265, Int.negSucc 713, Int.ofNat 302, Int.negSucc 110, Int.ofNat 34,
    Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p2 : List (List Int) := [
  [
    Int.ofNat 11069127195701, Int.negSucc 23823111224199, Int.ofNat 29850552867110, Int.negSucc 39998040743516, Int.ofNat 48729048819741, Int.negSucc 47947616549666, Int.ofNat 34905179762093, Int.negSucc 15738503019182,
    Int.ofNat 160591492372, Int.ofNat 6573819935608, Int.negSucc 6138491386221, Int.ofNat 3265983883476, Int.negSucc 1156709103570, Int.ofNat 335688058833, Int.negSucc 131995388558, Int.ofNat 52316212946,
    Int.ofNat 132235074, Int.negSucc 12978853593, Int.ofNat 4789893792, Int.ofNat 1579820519, Int.negSucc 2136934759, Int.ofNat 644920484, Int.ofNat 500982175, Int.negSucc 532900013,
    Int.negSucc 9887326, Int.ofNat 252458002, Int.negSucc 74988744, Int.negSucc 100279515, Int.ofNat 58024835, Int.ofNat 20536065, Int.negSucc 36168870, Int.ofNat 5932739,
    Int.ofNat 22994722, Int.negSucc 3053611, Int.negSucc 10388746, Int.ofNat 2310055, Int.ofNat 775601, Int.negSucc 5681378, Int.ofNat 2661427, Int.ofNat 4278056,
    Int.negSucc 2087141, Int.negSucc 72256, Int.ofNat 292940, Int.negSucc 1513758, Int.ofNat 905170, Int.ofNat 427539, Int.negSucc 721708, Int.ofNat 507816,
    Int.negSucc 24206, Int.negSucc 299635, Int.ofNat 226491, Int.negSucc 67536, Int.negSucc 26372, Int.ofNat 53058, Int.negSucc 35425, Int.ofNat 14857,
    Int.negSucc 1716, Int.negSucc 3146, Int.ofNat 2970, Int.negSucc 1901, Int.ofNat 875, Int.negSucc 342, Int.ofNat 112, Int.negSucc 31,
    Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 24765837041448, Int.ofNat 53935939257075, Int.negSucc 59996904494434, Int.ofNat 54067189979251, Int.negSucc 30955798744558, Int.ofNat 151251768389, Int.ofNat 22518120295122, Int.negSucc 28256763744596,
    Int.ofNat 20524506079998, Int.negSucc 9181129367694, Int.ofNat 1584698495223, Int.ofNat 984970250600, Int.negSucc 870360446099, Int.ofNat 320626218220, Int.negSucc 87328908536, Int.ofNat 47725669756,
    Int.negSucc 27239987617, Int.ofNat 3974228108, Int.ofNat 4599016966, Int.negSucc 2848989498, Int.ofNat 313193254, Int.ofNat 695171640, Int.negSucc 613906974, Int.ofNat 40782590,
    Int.ofNat 284260756, Int.negSucc 130051802, Int.negSucc 92541044, Int.ofNat 81718867, Int.ofNat 8989431, Int.negSucc 47066722, Int.ofNat 16686736, Int.ofNat 23777209,
    Int.negSucc 15693314, Int.negSucc 1960520, Int.ofNat 13770674, Int.negSucc 7740465, Int.negSucc 11911556, Int.ofNat 5844999, Int.ofNat 6125299, Int.negSucc 1963798,
    Int.negSucc 849171, Int.ofNat 189029, Int.negSucc 594668, Int.ofNat 196428, Int.ofNat 445, Int.negSucc 85780, Int.ofNat 353123, Int.negSucc 90529,
    Int.negSucc 157033, Int.ofNat 94209, Int.negSucc 27777, Int.negSucc 10040, Int.ofNat 24087, Int.negSucc 13485, Int.ofNat 5315, Int.ofNat 686,
    Int.negSucc 2191, Int.ofNat 1335, Int.negSucc 732, Int.ofNat 164, Int.negSucc 5, Int.negSucc 30, Int.ofNat 21, Int.negSucc 9,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3923609339165, Int.negSucc 9686162333494, Int.ofNat 9688531983348, Int.ofNat 1074300901132, Int.negSucc 21846476683308, Int.ofNat 40225167556808, Int.negSucc 43825254197013, Int.ofNat 31805899770974,
    Int.negSucc 14078540536365, Int.ofNat 1141969805659, Int.ofNat 3621744796199, Int.negSucc 3154848932744, Int.ofNat 1493598368745, Int.negSucc 504392458853, Int.ofNat 172909555442, Int.negSucc 67718287669,
    Int.ofNat 11618100647, Int.ofNat 9201101897, Int.negSucc 6315853362, Int.ofNat 221239522, Int.ofNat 1872399390, Int.negSucc 1249242462, Int.negSucc 69077841, Int.ofNat 641471652,
    Int.negSucc 237585926, Int.negSucc 217280503, Int.ofNat 164602034, Int.ofNat 41788338, Int.negSucc 89005117, Int.ofNat 6745763, Int.ofNat 45728071, Int.negSucc 15684868,
    Int.negSucc 15887348, Int.ofNat 21276572, Int.ofNat 2899542, Int.negSucc 20203321, Int.negSucc 1267704, Int.ofNat 11248714, Int.ofNat 374860, Int.negSucc 2881140,
    Int.ofNat 833885, Int.negSucc 557749, Int.negSucc 393783, Int.ofNat 640772, Int.negSucc 588412, Int.ofNat 183561, Int.ofNat 579997, Int.negSucc 509503,
    Int.ofNat 4071, Int.ofNat 194916, Int.negSucc 175469, Int.ofNat 74507, Int.ofNat 11809, Int.negSucc 37406, Int.ofNat 31782, Int.negSucc 15337,
    Int.ofNat 3182, Int.ofNat 1648, Int.negSucc 2626, Int.ofNat 1794, Int.negSucc 936, Int.ofNat 393, Int.negSucc 139, Int.ofNat 42,
    Int.negSucc 11, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 18222991964133, Int.negSucc 39292494786020, Int.ofNat 44714617087553, Int.negSucc 45820313772504, Int.ofNat 37553159473795, Int.negSucc 21118276893072, Int.ofNat 3408048790487, Int.ofNat 8223813219873,
    Int.negSucc 11145933052393, Int.ofNat 8135257515263, Int.negSucc 3842842440238, Int.ofNat 1107231203733, Int.negSucc 145333994235, Int.ofNat 11264344223, Int.negSucc 13225462770, Int.negSucc 8064264479,
    Int.ofNat 17121706087, Int.negSucc 7691050217, Int.negSucc 996765507, Int.ofNat 2966088612, Int.negSucc 1709358334, Int.negSucc 81496488, Int.ofNat 959555752, Int.negSucc 480799418,
    Int.negSucc 268766183, Int.ofNat 318899845, Int.ofNat 4901161, Int.negSucc 143734899, Int.ofNat 41221823, Int.ofNat 48466215, Int.negSucc 29311058, Int.negSucc 7878583,
    Int.ofNat 24226949, Int.ofNat 505915, Int.negSucc 20095100, Int.negSucc 1628105, Int.ofNat 9705733, Int.negSucc 195168, Int.negSucc 1113146, Int.ofNat 1358911,
    Int.negSucc 1315993, Int.ofNat 20222, Int.ofNat 310456, Int.negSucc 1065105, Int.ofNat 772890, Int.ofNat 504280, Int.negSucc 705825, Int.ofNat 253895,
    Int.ofNat 81972, Int.negSucc 233936, Int.ofNat 161098, Int.negSucc 30291, Int.negSucc 33700, Int.ofNat 43741, Int.negSucc 25729, Int.ofNat 8474,
    Int.ofNat 347, Int.negSucc 3091, Int.ofNat 2416, Int.negSucc 1348, Int.ofNat 576, Int.negSucc 202, Int.ofNat 59, Int.negSucc 14,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14199487621375, Int.ofNat 33179605970314, Int.negSucc 38394076436345, Int.ofNat 28064044942301, Int.ofNat 344943591539, Int.negSucc 30954300328993, Int.ofNat 44780646572368, Int.negSucc 36991245515834,
    Int.ofNat 18307304233586, Int.negSucc 2617091367586, Int.negSucc 4038888193335, Int.ofNat 4012903823011, Int.negSucc 2034039498244, Int.ofNat 692121620728, Int.negSucc 209696862952, Int.ofNat 78777047020,
    Int.negSucc 21193153525, Int.negSucc 5714336947, Int.ofNat 7629332222, Int.negSucc 1831275492, Int.negSucc 1618886246, Int.ofNat 1793870626, Int.negSucc 361252575, Int.negSucc 658861040,
    Int.ofNat 447779199, Int.ofNat 112920982, Int.negSucc 226741390, Int.ofNat 21089490, Int.ofNat 78690248, Int.negSucc 27631211, Int.negSucc 13084547, Int.ofNat 18368424,
    Int.ofNat 3439782, Int.negSucc 8786596, Int.negSucc 7810840, Int.ofNat 1312072, Int.ofNat 4639697, Int.ofNat 909852, Int.ofNat 262214, Int.negSucc 653642,
    Int.negSucc 888091, Int.ofNat 547438, Int.negSucc 476140, Int.negSucc 311765, Int.ofNat 896162, Int.negSucc 174051, Int.negSucc 322989, Int.ofNat 296558,
    Int.negSucc 146407, Int.negSucc 56106, Int.ofNat 123870, Int.negSucc 70457, Int.ofNat 12327, Int.ofNat 18213, Int.negSucc 19454, Int.ofNat 10885,
    Int.negSucc 3620, Int.negSucc 414, Int.ofNat 1264, Int.negSucc 1013, Int.ofNat 551, Int.negSucc 237, Int.ofNat 86, Int.negSucc 26,
    Int.ofNat 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4562800430059, Int.ofNat 7353100216396, Int.negSucc 6965622617112, Int.ofNat 15423825536767, Int.negSucc 30744787194534, Int.ofNat 41171249868519, Int.negSucc 37214572977068, Int.ofNat 21232310653719,
    Int.negSucc 4067957026915, Int.negSucc 5580878006929, Int.ofNat 6945499070135, Int.negSucc 4382772112115, Int.ofNat 1851353370395, Int.negSucc 591324701698, Int.ofNat 176173071998, Int.negSucc 49250369263,
    Int.ofNat 406723431, Int.ofNat 9979781781, Int.negSucc 3527599253, Int.negSucc 2451981408, Int.ofNat 3227276409, Int.negSucc 802982652, Int.negSucc 1246939132, Int.ofNat 1042234861,
    Int.ofNat 147418516, Int.negSucc 544348699, Int.ofNat 121020964, Int.ofNat 190359658, Int.negSucc 113242519, Int.negSucc 32984904, Int.ofNat 70033537, Int.negSucc 9701183,
    Int.negSucc 31754927, Int.ofNat 12395080, Int.ofNat 8934361, Int.negSucc 12948977, Int.negSucc 1093063, Int.ofNat 11753796, Int.negSucc 1547050, Int.negSucc 5579188,
    Int.ofNat 2485871, Int.negSucc 327339, Int.negSucc 1022390, Int.ofNat 1785530, Int.negSucc 886193, Int.negSucc 311827, Int.ofNat 981482, Int.negSucc 721374,
    Int.negSucc 29865, Int.ofNat 378856, Int.negSucc 286380, Int.ofNat 88618, Int.ofNat 38894, Int.negSucc 66113, Int.ofNat 45554, Int.negSucc 18490,
    Int.ofNat 1593, Int.ofNat 3833, Int.negSucc 3850, Int.ofNat 2321, Int.negSucc 1077, Int.ofNat 411, Int.negSucc 132, Int.ofNat 36,
    Int.negSucc 8, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11996339648245, Int.negSucc 25329390597705, Int.ofNat 28316333400264, Int.negSucc 29828267187388, Int.ofNat 25869316116085, Int.negSucc 15010112638781, Int.ofNat 861947561173, Int.ofNat 10098417096542,
    Int.negSucc 13749884625095, Int.ofNat 11116260996339, Int.negSucc 6288798697669, Int.ofNat 2561478058712, Int.negSucc 754390827982, Int.ofNat 167175175714, Int.negSucc 25658023585, Int.negSucc 6909464981,
    Int.ofNat 8536297374, Int.negSucc 1119795381, Int.negSucc 3257061824, Int.ofNat 3010832514, Int.negSucc 514258694, Int.negSucc 1537073304, Int.ofNat 1334937086, Int.ofNat 140176668,
    Int.negSucc 787017606, Int.ofNat 270011421, Int.ofNat 248241366, Int.negSucc 216272644, Int.negSucc 15080167, Int.ofNat 110990153, Int.negSucc 37698703, Int.negSucc 40779824,
    Int.ofNat 40144339, Int.ofNat 4564551, Int.negSucc 35791221, Int.ofNat 7168121, Int.ofNat 23913809, Int.negSucc 8038521, Int.negSucc 8777270, Int.ofNat 5094342,
    Int.ofNat 68087, Int.negSucc 1126163, Int.ofNat 896375, Int.negSucc 972431, Int.ofNat 657193, Int.ofNat 579725, Int.negSucc 976286, Int.ofNat 299362,
    Int.ofNat 230091, Int.negSucc 309417, Int.ofNat 166563, Int.negSucc 10950, Int.negSucc 53947, Int.ofNat 52228, Int.negSucc 26360, Int.ofNat 5378,
    Int.ofNat 3015, Int.negSucc 4166, Int.ofNat 2616, Int.negSucc 1163, Int.ofNat 386, Int.negSucc 89, Int.ofNat 8, Int.ofNat 4,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1280063524154, Int.ofNat 3777819433245, Int.negSucc 5195023336688, Int.ofNat 2574786720778, Int.ofNat 5462033938467, Int.negSucc 15276603569528, Int.ofNat 21091249040149, Int.negSucc 19948226301942,
    Int.ofNat 13746820297640, Int.negSucc 6826771669189, Int.ofNat 2235044670321, Int.negSucc 309269223833, Int.negSucc 120710408580, Int.ofNat 107221936567, Int.negSucc 56691972772, Int.ofNat 21800215386,
    Int.ofNat 3831463, Int.negSucc 5955435405, Int.ofNat 2648917579, Int.ofNat 1115133364, Int.negSucc 2239136881, Int.ofNat 1062842222, Int.ofNat 617850029, Int.negSucc 1009692293,
    Int.ofNat 189873757, Int.ofNat 403724967, Int.negSucc 259310634, Int.negSucc 53126643, Int.ofNat 133589176, Int.negSucc 33047398, Int.negSucc 40701703, Int.ofNat 36599029,
    Int.ofNat 2621943, Int.negSucc 32800882, Int.ofNat 5757047, Int.ofNat 21628498, Int.negSucc 5651688, Int.negSucc 7423870, Int.ofNat 3756900, Int.negSucc 16340,
    Int.negSucc 1072430, Int.ofNat 744847, Int.negSucc 649103, Int.ofNat 301514, Int.ofNat 700220, Int.negSucc 623849, Int.negSucc 99106, Int.ofNat 305784,
    Int.negSucc 176632, Int.ofNat 13725, Int.ofNat 75001, Int.negSucc 68074, Int.ofNat 29148, Int.ofNat 3265, Int.negSucc 14869, Int.ofNat 11882,
    Int.negSucc 5683, Int.ofNat 951, Int.ofNat 914, Int.negSucc 1074, Int.ofNat 691, Int.negSucc 334, Int.ofNat 132, Int.negSucc 44,
    Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_p3 : List (List Int) := [
  [
    Int.negSucc 11943845002600, Int.ofNat 26393852909559, Int.negSucc 29946359079417, Int.ofNat 27307816566571, Int.negSucc 16387170501549, Int.ofNat 2725616330673, Int.ofNat 6086611094581, Int.negSucc 7158936592781,
    Int.ofNat 3413961881132, Int.ofNat 473924766341, Int.negSucc 2062785637774, Int.ofNat 1722381480094, Int.negSucc 841179102894, Int.ofNat 264902929504, Int.negSucc 64837635326, Int.ofNat 26501627336,
    Int.negSucc 13260059015, Int.ofNat 1009583853, Int.ofNat 3897883188, Int.negSucc 2660439092, Int.ofNat 6054585, Int.ofNat 1388073005, Int.negSucc 994120117, Int.negSucc 154113495,
    Int.ofNat 603830346, Int.negSucc 220603901, Int.negSucc 156934691, Int.ofNat 158674186, Int.negSucc 6800216, Int.negSucc 44711417, Int.ofNat 25176226, Int.negSucc 2599971,
    Int.negSucc 18116528, Int.ofNat 4679673, Int.ofNat 8550583, Int.negSucc 465155, Int.negSucc 250465, Int.negSucc 253102, Int.negSucc 2325928, Int.ofNat 832553,
    Int.ofNat 1082579, Int.negSucc 1531312, Int.ofNat 377427, Int.ofNat 1139311, Int.negSucc 796600, Int.negSucc 171991, Int.ofNat 429944, Int.negSucc 282984,
    Int.ofNat 24898, Int.ofNat 129110, Int.negSucc 113969, Int.ofNat 44658, Int.ofNat 7070, Int.negSucc 23274, Int.ofNat 18791, Int.negSucc 9580,
    Int.ofNat 2121, Int.ofNat 1118, Int.negSucc 1654, Int.ofNat 1164, Int.negSucc 601, Int.ofNat 253, Int.negSucc 90, Int.ofNat 27,
    Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10632891838896, Int.negSucc 26546260959396, Int.ofNat 32396761321663, Int.negSucc 21843868568269, Int.negSucc 6601265543511, Int.ofNat 34916588251972, Int.negSucc 43880116732825, Int.ofNat 31175490155461,
    Int.negSucc 10321519254119, Int.negSucc 4303305945228, Int.ofNat 8340716954958, Int.negSucc 6004279635442, Int.ofNat 2734209906679, Int.negSucc 883164417283, Int.ofNat 246975602987, Int.negSucc 77942675068,
    Int.ofNat 15872137738, Int.ofNat 7444781722, Int.negSucc 6107966227, Int.negSucc 873809446, Int.ofNat 3239859410, Int.negSucc 1328979194, Int.negSucc 960819962, Int.ofNat 1166231643,
    Int.negSucc 56821264, Int.negSucc 514659004, Int.ofNat 223317505, Int.ofNat 135469261, Int.negSucc 120815102, Int.negSucc 10264690, Int.ofNat 36379338, Int.negSucc 8833214,
    Int.negSucc 15076720, Int.ofNat 850493, Int.ofNat 14551297, Int.ofNat 2627980, Int.negSucc 10035601, Int.ofNat 281378, Int.ofNat 3710698, Int.negSucc 1628720,
    Int.negSucc 591723, Int.ofNat 337699, Int.ofNat 339893, Int.ofNat 457872, Int.negSucc 660742, Int.negSucc 34106, Int.ofNat 403237, Int.negSucc 332653,
    Int.ofNat 62047, Int.ofNat 145126, Int.negSucc 150939, Int.ofNat 59947, Int.ofNat 13496, Int.negSucc 33721, Int.ofNat 23212, Int.negSucc 9172,
    Int.ofNat 715, Int.ofNat 1906, Int.negSucc 1763, Int.ofNat 1006, Int.negSucc 438, Int.ofNat 154, Int.negSucc 44, Int.ofNat 9,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1357661865838, Int.ofNat 430619852067, Int.negSucc 2829276058431, Int.negSucc 6572667487017, Int.ofNat 26263951657314, Int.negSucc 41216078011377, Int.ofNat 38678709555986, Int.negSucc 20972755541980,
    Int.ofNat 1420434665484, Int.ofNat 9177173842392, Int.negSucc 9871133468778, Int.ofNat 6041584662886, Int.negSucc 2527639513143, Int.ofNat 787430155338, Int.negSucc 217738744543, Int.ofNat 59490215905,
    Int.negSucc 5590487559, Int.negSucc 6936844758, Int.ofNat 1630953564, Int.ofNat 3070678036, Int.negSucc 2170761013, Int.negSucc 767653935, Int.ofNat 1679218725, Int.negSucc 350107505,
    Int.negSucc 763636726, Int.ofNat 505979811, Int.ofNat 175369701, Int.negSucc 297528516, Int.ofNat 43618360, Int.ofNat 105680134, Int.negSucc 73529352, Int.negSucc 19894911,
    Int.ofNat 43893243, Int.negSucc 3715359, Int.negSucc 20376797, Int.ofNat 10603225, Int.ofNat 10335230, Int.negSucc 11767625, Int.negSucc 2720041, Int.ofNat 6906773,
    Int.negSucc 2268595, Int.negSucc 589631, Int.ofNat 1738269, Int.negSucc 1908010, Int.ofNat 878825, Int.ofNat 639233, Int.negSucc 1380716, Int.ofNat 772212,
    Int.ofNat 186596, Int.negSucc 540820, Int.ofNat 359037, Int.negSucc 71917, Int.negSucc 78737, Int.ofNat 94696, Int.negSucc 56093, Int.ofNat 17934,
    Int.ofNat 1428, Int.negSucc 6305, Int.ofNat 5008, Int.negSucc 2700, Int.ofNat 1143, Int.negSucc 397, Int.ofNat 114, Int.negSucc 27,
    Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 9296864403951, Int.ofNat 19848943513609, Int.negSucc 23091612075367, Int.ofNat 25924163928410, Int.negSucc 24081761865313, Int.ofNat 14911278950314, Int.negSucc 1108486652747, Int.negSucc 10581655420501,
    Int.ofNat 15038601991795, Int.negSucc 12590822349401, Int.ofNat 7376742114085, Int.negSucc 3122796576983, Int.ofNat 960460548758, Int.negSucc 225799377023, Int.ofNat 46151498778, Int.negSucc 4006630878,
    Int.negSucc 4250108686, Int.ofNat 966431058, Int.ofNat 1907053466, Int.negSucc 1269087413, Int.negSucc 682041811, Int.ofNat 1368544707, Int.negSucc 317021359, Int.negSucc 746948339,
    Int.ofNat 580307626, Int.ofNat 145812469, Int.negSucc 362541823, Int.ofNat 102862078, Int.ofNat 120510580, Int.negSucc 122989670, Int.ofNat 350670, Int.ofNat 70532336,
    Int.negSucc 40933234, Int.negSucc 26442888, Int.ofNat 46617424, Int.ofNat 3987578, Int.negSucc 34158869, Int.ofNat 6403628, Int.ofNat 15335307, Int.negSucc 7627170,
    Int.negSucc 2206439, Int.ofNat 2739378, Int.negSucc 1226610, Int.ofNat 1307909, Int.negSucc 407560, Int.negSucc 1281288, Int.ofNat 1375925, Int.negSucc 249347,
    Int.negSucc 518744, Int.ofNat 530179, Int.negSucc 211593, Int.negSucc 34863, Int.ofNat 111849, Int.negSucc 85272, Int.ofNat 35381, Int.negSucc 3476,
    Int.negSucc 7431, Int.ofNat 7130, Int.negSucc 4009, Int.ofNat 1641, Int.negSucc 499, Int.ofNat 99, Int.negSucc 2, Int.negSucc 8,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6009817768986, Int.negSucc 16459450488969, Int.ofNat 22415675101370, Int.negSucc 16602653306480, Int.negSucc 4156406236699, Int.ofNat 28166340131565, Int.negSucc 40062863478652, Int.ofNat 34724306968171,
    Int.negSucc 19617483360716, Int.ofNat 5803330060080, Int.ofNat 1127400088241, Int.negSucc 2332063699326, Int.ofNat 1377502843164, Int.negSucc 510306467675, Int.ofNat 156176009066, Int.negSucc 51581920293,
    Int.ofNat 11146562539, Int.ofNat 3951708587, Int.negSucc 3025210300, Int.negSucc 1102924384, Int.ofNat 1948599246, Int.negSucc 211784264, Int.negSucc 1149367101, Int.ofNat 732247565,
    Int.ofNat 335944629, Int.negSucc 558642767, Int.ofNat 93049505, Int.ofNat 221552129, Int.negSucc 162620723, Int.negSucc 27415656, Int.ofNat 100727011, Int.negSucc 44790201,
    Int.negSucc 42286225, Int.ofNat 61317060, Int.ofNat 10070224, Int.negSucc 48435716, Int.ofNat 6292418, Int.ofNat 24355400, Int.negSucc 10010280, Int.negSucc 5970641,
    Int.ofNat 4836470, Int.negSucc 673704, Int.ofNat 642134, Int.ofNat 28365, Int.negSucc 1668634, Int.ofNat 1287753, Int.ofNat 210506, Int.negSucc 839151,
    Int.ofNat 518733, Int.negSucc 29003, Int.negSucc 190417, Int.ofNat 169556, Int.negSucc 70336, Int.negSucc 3445, Int.ofNat 27722, Int.negSucc 22624,
    Int.ofNat 10388, Int.negSucc 1978, Int.negSucc 1234, Int.ofNat 1527, Int.negSucc 959, Int.ofNat 447, Int.negSucc 169, Int.ofNat 54,
    Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2079494912353, Int.negSucc 355568036325, Int.negSucc 3297137879005, Int.negSucc 5704569055699, Int.ofNat 26611638062675, Int.negSucc 43726947353689, Int.ofNat 42824613313630, Int.negSucc 25242953198759,
    Int.ofNat 4505167943075, Int.ofNat 7632781059647, Int.negSucc 9416661460618, Int.ofNat 6039695129028, Int.negSucc 2589605588898, Int.ofNat 808970435295, Int.negSucc 218408369137, Int.ofNat 61616857993,
    Int.negSucc 10006997978, Int.negSucc 4863319233, Int.ofNat 2441427975, Int.ofNat 1407700324, Int.negSucc 1217307768, Int.negSucc 609579815, Int.ofNat 985876543, Int.ofNat 104872650,
    Int.negSucc 719022832, Int.ofNat 270413135, Int.ofNat 283239143, Int.negSucc 305815489, Int.ofNat 4163629, Int.ofNat 163787095, Int.negSucc 95818347, Int.negSucc 50384692,
    Int.ofNat 99583306, Int.negSucc 16837, Int.negSucc 74049316, Int.ofNat 20879311, Int.ofNat 37763477, Int.negSucc 22859025, Int.negSucc 8650038, Int.ofNat 10745737,
    Int.negSucc 2135709, Int.ofNat 838164, Int.ofNat 89591, Int.negSucc 3090811, Int.ofNat 2832174, Int.ofNat 131973, Int.negSucc 1856030, Int.ofNat 1349211,
    Int.negSucc 125836, Int.negSucc 516371, Int.ofNat 474109, Int.negSucc 184864, Int.negSucc 26484, Int.ofNat 90311, Int.negSucc 69232, Int.ofNat 30121,
    Int.negSucc 4435, Int.negSucc 4898, Int.ofNat 5304, Int.negSucc 3221, Int.ofNat 1469, Int.negSucc 542, Int.ofNat 167, Int.negSucc 43,
    Int.ofNat 9, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3023111669783, Int.ofNat 4635774265145, Int.negSucc 4343354843101, Int.ofNat 10662790860269, Int.negSucc 20903397294613, Int.ofNat 25282849907688, Int.negSucc 17847121869256, Int.ofNat 3125435089509,
    Int.ofNat 9012029741998, Int.negSucc 12839900981551, Int.ofNat 9982260027747, Int.negSucc 5300417989569, Int.ofNat 2015712484914, Int.negSucc 567013175052, Int.ofNat 134669662893, Int.negSucc 33693239784,
    Int.ofNat 5579633172, Int.ofNat 2277821529, Int.negSucc 1528288336, Int.negSucc 299051014, Int.ofNat 484109236, Int.ofNat 57791041, Int.negSucc 28513532, Int.negSucc 273410775,
    Int.ofNat 156160588, Int.ofNat 174644691, Int.negSucc 259611577, Int.ofNat 51929217, Int.ofNat 144114629, Int.negSucc 139741014, Int.negSucc 7211485, Int.ofNat 113283988,
    Int.negSucc 50024492, Int.negSucc 60311334, Int.ofNat 57192653, Int.ofNat 15107473, Int.negSucc 40163329, Int.ofNat 9065364, Int.ofNat 14047980, Int.negSucc 9709591,
    Int.ofNat 1977597, Int.ofNat 686358, Int.negSucc 2777289, Int.ofNat 3440392, Int.negSucc 1282090, Int.negSucc 1371942, Int.ofNat 1971117, Int.negSucc 808560,
    Int.negSucc 334088, Int.ofNat 624850, Int.negSucc 364091, Int.ofNat 56602, Int.ofNat 86988, Int.negSucc 94559, Int.ofNat 51119, Int.negSucc 13149,
    Int.negSucc 4033, Int.ofNat 6815, Int.negSucc 4483, Int.ofNat 2034, Int.negSucc 691, Int.ofNat 170, Int.negSucc 23, Int.negSucc 3,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3555773795451, Int.ofNat 8785353827879, Int.negSucc 9283255726059, Int.ofNat 2062293385251, Int.ofNat 10476292220150, Int.negSucc 17787903133693, Int.ofNat 12899018171072, Int.ofNat 122905063633,
    Int.negSucc 11242745705662, Int.ofNat 14376683380227, Int.negSucc 10943638966921, Int.ofNat 5792661185080, Int.negSucc 2198283649284, Int.ofNat 605700164295, Int.negSucc 137203194147, Int.ofNat 36937007174,
    Int.negSucc 9325587072, Int.negSucc 1744644776, Int.ofNat 2623056893, Int.negSucc 2990552, Int.negSucc 1166112361, Int.ofNat 552934367, Int.ofNat 227123717, Int.negSucc 384839773,
    Int.ofNat 167544218, Int.ofNat 17369550, Int.negSucc 80696540, Int.ofNat 85621773, Int.negSucc 72081247, Int.negSucc 1517175, Int.ofNat 91069284, Int.negSucc 66808507,
    Int.negSucc 30906238, Int.ofNat 71690979, Int.negSucc 22275911, Int.negSucc 40151067, Int.ofNat 35392881, Int.ofNat 6758311, Int.negSucc 20040687, Int.ofNat 6499498,
    Int.ofNat 3110920, Int.negSucc 3259338, Int.ofNat 2111759, Int.negSucc 1449866, Int.negSucc 253484, Int.ofNat 1502194, Int.negSucc 1046079, Int.ofNat 14601,
    Int.ofNat 450896, Int.negSucc 351388, Int.ofNat 110339, Int.ofNat 40451, Int.negSucc 77134, Int.ofNat 50365, Int.negSucc 14664, Int.negSucc 4487,
    Int.ofNat 7838, Int.negSucc 4746, Int.ofNat 1593, Int.negSucc 83, Int.negSucc 280, Int.ofNat 222, Int.negSucc 111, Int.ofNat 43,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p4 : List (List Int) := [
  [
    Int.ofNat 8250941988570, Int.negSucc 19980922920993, Int.ofNat 22996038560224, Int.negSucc 13727501053816, Int.negSucc 6847481169831, Int.ofNat 23853620033130, Int.negSucc 24450670803755, Int.ofNat 10577032341410,
    Int.ofNat 5176240029721, Int.negSucc 12759733904576, Int.ofNat 11535202548632, Int.negSucc 6694406729315, Int.ofNat 2718505979182, Int.negSucc 804964711879, Int.ofNat 203290885606, Int.negSucc 58877422472,
    Int.ofNat 12891122826, Int.ofNat 3933767598, Int.negSucc 3570081707, Int.negSucc 698831268, Int.ofNat 1713370332, Int.negSucc 204466592, Int.negSucc 873126087, Int.ofNat 510657882,
    Int.ofNat 237576165, Int.negSucc 407943593, Int.ofNat 104864630, Int.ofNat 114296581, Int.negSucc 110312746, Int.ofNat 54778134, Int.ofNat 3098216, Int.negSucc 43656702,
    Int.ofNat 48065239, Int.negSucc 18524978, Int.negSucc 30267188, Int.ofNat 38518563, Int.negSucc 379940, Int.negSucc 20876660, Int.ofNat 8909091, Int.ofNat 3039313,
    Int.negSucc 2499688, Int.ofNat 968579, Int.negSucc 1879557, Int.ofNat 934097, Int.ofNat 970920, Int.negSucc 1232234, Int.ofNat 415800, Int.ofNat 169645,
    Int.negSucc 299265, Int.ofNat 215687, Int.negSucc 75140, Int.negSucc 32143, Int.ofNat 61932, Int.negSucc 39195, Int.ofNat 9401, Int.ofNat 5259,
    Int.negSucc 6686, Int.ofNat 3539, Int.negSucc 929, Int.negSucc 152, Int.ofNat 325, Int.negSucc 216, Int.ofNat 101, Int.negSucc 38,
    Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5066836200062, Int.ofNat 13796219711568, Int.negSucc 17207731775192, Int.ofNat 8144686200854, Int.ofNat 12773927818120, Int.negSucc 30525592468639, Int.ofNat 31549437434279, Int.negSucc 17095088237998,
    Int.negSucc 238851726238, Int.ofNat 9737404664391, Int.negSucc 10063014377705, Int.ofNat 6142435003144, Int.negSucc 2579003741042, Int.ofNat 798264505922, Int.negSucc 215125108478, Int.ofNat 60965630914,
    Int.negSucc 9729440055, Int.negSucc 5315508603, Int.ofNat 2808190725, Int.ofNat 1341300669, Int.negSucc 1447603271, Int.negSucc 267258066, Int.ofNat 827012657, Int.negSucc 58536918,
    Int.negSucc 540117355, Int.ofNat 269599029, Int.ofNat 208059712, Int.negSucc 275065581, Int.ofNat 64534775, Int.ofNat 115501763, Int.negSucc 119680524, Int.ofNat 17650845,
    Int.ofNat 47188314, Int.negSucc 44398362, Int.ofNat 6199892, Int.ofNat 21374206, Int.negSucc 11056715, Int.negSucc 7226652, Int.ofNat 3996109, Int.ofNat 5613090,
    Int.negSucc 3130932, Int.negSucc 3351208, Int.ofNat 3311896, Int.negSucc 256214, Int.negSucc 997806, Int.ofNat 975127, Int.negSucc 705591, Int.ofNat 181833,
    Int.ofNat 330177, Int.negSucc 438333, Int.ofNat 221053, Int.ofNat 6748, Int.negSucc 94737, Int.ofNat 77924, Int.negSucc 34369, Int.ofNat 5139,
    Int.ofNat 5346, Int.negSucc 5731, Int.ofNat 3396, Int.negSucc 1483, Int.ofNat 503, Int.negSucc 128, Int.ofNat 20, Int.ofNat 1,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3508549783129, Int.ofNat 6638640076428, Int.negSucc 7576166194521, Int.ofNat 12262471313660, Int.negSucc 17989948004469, Int.ofNat 18439469296783, Int.negSucc 10858835393083, Int.negSucc 461674295625,
    Int.ofNat 8560055948427, Int.negSucc 10209211083173, Int.ofNat 7356502614296, Int.negSucc 3704015189824, Int.ofNat 1357903249120, Int.negSucc 384484728339, Int.ofNat 98324938442, Int.negSucc 22457200010,
    Int.negSucc 369271321, Int.ofNat 3148187940, Int.negSucc 34336699, Int.negSucc 1302666200, Int.ofNat 390417059, Int.ofNat 500699068, Int.negSucc 281406057, Int.negSucc 294806836,
    Int.ofNat 259356100, Int.ofNat 158736119, Int.negSucc 277294578, Int.ofNat 58047417, Int.ofNat 165805380, Int.negSucc 159277935, Int.negSucc 5963869, Int.ofNat 104656082,
    Int.negSucc 67707157, Int.negSucc 25779334, Int.ofNat 60536883, Int.negSucc 7641084, Int.negSucc 35872288, Int.ofNat 12972187, Int.ofNat 18027352, Int.negSucc 11338761,
    Int.negSucc 5475444, Int.ofNat 6219327, Int.negSucc 793694, Int.negSucc 523653, Int.ofNat 511818, Int.negSucc 1217984, Int.ofNat 1111586, Int.negSucc 55894,
    Int.negSucc 665736, Int.ofNat 594124, Int.negSucc 196695, Int.negSucc 78866, Int.ofNat 143570, Int.negSucc 96950, Int.ofNat 36687, Int.negSucc 1661,
    Int.negSucc 9158, Int.ofNat 8179, Int.negSucc 4569, Int.ofNat 1923, Int.negSucc 633, Int.ofNat 158, Int.negSucc 24, Int.negSucc 1,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8275217794853, Int.negSucc 21802537404746, Int.ofNat 28837610665976, Int.negSucc 22130788218293, Int.negSucc 1590981522129, Int.ofNat 28337916319229, Int.negSucc 40698140199637, Int.ofNat 33811101027920,
    Int.negSucc 17003428784411, Int.ofNat 2724628030637, Int.ofNat 3481064189178, Int.negSucc 3610938670629, Int.ofNat 1877174160923, Int.negSucc 647994847551, Int.ofNat 185279369137, Int.negSucc 60653765763,
    Int.ofNat 15379156159, Int.ofNat 3550627158, Int.negSucc 4277355142, Int.negSucc 145833700, Int.ofNat 1732879828, Int.negSucc 528250559, Int.negSucc 683556380, Int.ofNat 466643231,
    Int.ofNat 301383805, Int.negSucc 392545775, Int.negSucc 36665611, Int.ofNat 284559139, Int.negSucc 143433274, Int.negSucc 103942274, Int.ofNat 155435791, Int.negSucc 32413469,
    Int.negSucc 82654305, Int.ofNat 73205163, Int.ofNat 23564117, Int.negSucc 62405153, Int.ofNat 5602164, Int.ofNat 37706539, Int.negSucc 15201753, Int.negSucc 13382914,
    Int.ofNat 10550155, Int.ofNat 2177, Int.negSucc 1520306, Int.ofNat 926192, Int.negSucc 1894224, Int.ofNat 1508195, Int.ofNat 264779, Int.negSucc 1192102,
    Int.ofNat 802892, Int.negSucc 94555, Int.negSucc 250670, Int.ofNat 239031, Int.negSucc 108319, Int.ofNat 9740, Int.ofNat 26373, Int.negSucc 24561,
    Int.ofNat 12484, Int.negSucc 3558, Int.negSucc 199, Int.ofNat 927, Int.negSucc 655, Int.ofNat 313, Int.negSucc 118, Int.ofNat 37,
    Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4219570697807, Int.ofNat 15864245354034, Int.negSucc 23871699317676, Int.ofNat 8917882083555, Int.ofNat 29244279841246, Int.negSucc 63451206692851, Int.ofNat 67507041682369, Int.negSucc 41696641791770,
    Int.ofNat 8280212643133, Int.ofNat 12171759734301, Int.negSucc 15624796327108, Int.ofNat 10211848222471, Int.negSucc 4440832528367, Int.ofNat 1401208582817, Int.negSucc 381216938154, Int.ofNat 110680343377,
    Int.negSucc 19818168233, Int.negSucc 8835177177, Int.ofNat 5543139506, Int.ofNat 2040434571, Int.negSucc 2852687969, Int.negSucc 14775163, Int.ofNat 1348898132, Int.negSucc 324371827,
    Int.negSucc 613980128, Int.ofNat 302852602, Int.ofNat 301329619, Int.negSucc 294689382, Int.negSucc 98873327, Int.ofNat 243690688, Int.negSucc 52296369, Int.negSucc 145638691,
    Int.ofNat 123158518, Int.ofNat 54586182, Int.negSucc 125370116, Int.ofNat 8720791, Int.ofNat 83269219, Int.negSucc 34437519, Int.negSucc 30142979, Int.ofNat 23820882,
    Int.ofNat 648018, Int.negSucc 3071580, Int.ofNat 997101, Int.negSucc 4315555, Int.ofNat 4248216, Int.ofNat 440336, Int.negSucc 3285375, Int.ofNat 2240853,
    Int.negSucc 92483, Int.negSucc 924278, Int.ofNat 777266, Int.negSucc 277762, Int.negSucc 56416, Int.ofNat 146799, Int.negSucc 106150, Int.ofNat 43454,
    Int.negSucc 5038, Int.negSucc 7798, Int.ofNat 7723, Int.negSucc 4482, Int.ofNat 1968, Int.negSucc 699, Int.ofNat 205, Int.negSucc 49,
    Int.ofNat 9, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2710488786110, Int.ofNat 2220590927078, Int.negSucc 472728016945, Int.ofNat 11809300439509, Int.negSucc 32713678740029, Int.ofNat 45173506279111, Int.negSucc 36378275529287, Int.ofNat 12297648162066,
    Int.ofNat 9907657903652, Int.negSucc 18823406854483, Int.ofNat 15805724670070, Int.negSucc 8746918238379, Int.ofNat 3441277530158, Int.negSucc 1015979470880, Int.ofNat 262383209587, Int.negSucc 68110458813,
    Int.ofNat 7905030874, Int.ofNat 6425483248, Int.negSucc 2167315721, Int.negSucc 2082792706, Int.ofNat 1481123673, Int.ofNat 576873901, Int.negSucc 873917564, Int.negSucc 67574600,
    Int.ofNat 434855221, Int.negSucc 40606466, Int.negSucc 237261371, Int.ofNat 52042081, Int.ofNat 157397264, Int.negSucc 81274928, Int.negSucc 93782255, Int.ofNat 120986133,
    Int.ofNat 23318627, Int.negSucc 132147368, Int.ofNat 42044935, Int.ofNat 89374464, Int.negSucc 64527090, Int.negSucc 26446386, Int.ofNat 37703927, Int.negSucc 4093003,
    Int.negSucc 4167015, Int.negSucc 316993, Int.negSucc 4474598, Int.ofNat 7813145, Int.negSucc 2063319, Int.negSucc 4192046, Int.ofNat 4429443, Int.negSucc 1207697,
    Int.negSucc 1134238, Int.ofNat 1438003, Int.negSucc 725123, Int.ofNat 50768, Int.ofNat 228394, Int.negSucc 215450, Int.ofNat 108637, Int.negSucc 25039,
    Int.negSucc 10430, Int.ofNat 15319, Int.negSucc 9981, Int.ofNat 4648, Int.negSucc 1691, Int.ofNat 487, Int.negSucc 106, Int.ofNat 14,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4926120157385, Int.negSucc 12983282193838, Int.ofNat 19159795282400, Int.negSucc 21142003880984, Int.ofNat 13530789476449, Int.ofNat 2124530609636, Int.negSucc 17823473553244, Int.ofNat 25448826627313,
    Int.negSucc 23005293729121, Int.ofNat 14890439260387, Int.negSucc 6991723142311, Int.ofNat 2288953605568, Int.negSucc 463780407429, Int.ofNat 30451462116, Int.ofNat 19441250109, Int.negSucc 15506049324,
    Int.ofNat 6290393922, Int.ofNat 523379832, Int.negSucc 1682996980, Int.ofNat 320135436, Int.ofNat 610832681, Int.negSucc 442421133, Int.negSucc 165627336, Int.ofNat 297970415,
    Int.ofNat 6947707, Int.negSucc 163165348, Int.ofNat 20125669, Int.ofNat 103116012, Int.negSucc 28823799, Int.negSucc 77372082, Int.ofNat 66687894, Int.ofNat 35230806,
    Int.negSucc 102377608, Int.ofNat 29623866, Int.ofNat 81640311, Int.negSucc 62597221, Int.negSucc 25708596, Int.ofNat 39925002, Int.negSucc 4101240, Int.negSucc 5309102,
    Int.negSucc 1151097, Int.negSucc 3936365, Int.ofNat 8904220, Int.negSucc 2822655, Int.negSucc 4632945, Int.ofNat 5017811, Int.negSucc 1261850, Int.negSucc 1344796,
    Int.ofNat 1561729, Int.negSucc 720601, Int.ofNat 3193, Int.ofNat 266105, Int.negSucc 230641, Int.ofNat 105352, Int.negSucc 13519, Int.negSucc 20725,
    Int.ofNat 20428, Int.negSucc 10812, Int.ofNat 3627, Int.negSucc 500, Int.negSucc 289, Int.ofNat 275, Int.negSucc 139, Int.ofNat 53,
    Int.negSucc 16, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1651642764227, Int.ofNat 9686432397480, Int.negSucc 18509385199589, Int.ofNat 11564201574946, Int.ofNat 14559495212011, Int.negSucc 42992377385320, Int.ofNat 53609471241948, Int.negSucc 41867113859295,
    Int.ofNat 19841089774860, Int.negSucc 2355716435593, Int.negSucc 4733113080389, Int.ofNat 4530552158662, Int.negSucc 2309579434354, Int.ofNat 811258459094, Int.negSucc 242293856404, Int.ofNat 74595179737,
    Int.negSucc 13639099994, Int.negSucc 5827175048, Int.ofNat 3626201285, Int.ofNat 1313905455, Int.negSucc 1825570652, Int.negSucc 4529703, Int.ofNat 889236193, Int.negSucc 273495432,
    Int.negSucc 379789959, Int.ofNat 245599011, Int.ofNat 133202368, Int.negSucc 148231967, Int.negSucc 48165598, Int.ofNat 97651620, Int.ofNat 11870282, Int.negSucc 102486545,
    Int.ofNat 46239202, Int.ofNat 83519011, Int.negSucc 85954123, Int.negSucc 24398958, Int.ofNat 61491703, Int.negSucc 12025472, Int.negSucc 13182340, Int.ofNat 3806339,
    Int.negSucc 5061232, Int.ofNat 11094300, Int.negSucc 2788662, Int.negSucc 8360905, Int.ofNat 7922005, Int.negSucc 601290, Int.negSucc 3605749, Int.ofNat 2838732,
    Int.negSucc 577875, Int.negSucc 676624, Int.ofNat 757775, Int.negSucc 374170, Int.ofNat 40046, Int.ofNat 99589, Int.negSucc 99938, Int.ofNat 53266,
    Int.negSucc 14605, Int.negSucc 2959, Int.ofNat 6354, Int.negSucc 4537, Int.ofNat 2293, Int.negSucc 928, Int.ofNat 315, Int.negSucc 91,
    Int.ofNat 23, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p5 : List (List Int) := [
  [
    Int.negSucc 2860569779692, Int.ofNat 1199935746575, Int.ofNat 2847913902016, Int.ofNat 8508966651950, Int.negSucc 33310480460410, Int.ofNat 51662061456862, Int.negSucc 47067086037248, Int.ofNat 23210368202287,
    Int.ofNat 2046890909647, Int.negSucc 14821247314927, Int.ofNat 14507814977060, Int.negSucc 8608127631355, Int.ofNat 3537400036270, Int.negSucc 1074064305035, Int.ofNat 283082667982, Int.negSucc 77679846104,
    Int.ofNat 11864338409, Int.ofNat 6529864895, Int.negSucc 3291741776, Int.negSucc 1732200493, Int.ofNat 1804014412, Int.ofNat 284867432, Int.negSucc 944581908, Int.ofNat 92586333,
    Int.ofNat 474762599, Int.negSucc 182830241, Int.negSucc 190455791, Int.ofNat 145377264, Int.ofNat 46001347, Int.negSucc 70697771, Int.negSucc 29003346, Int.ofNat 65930590,
    Int.ofNat 25054410, Int.negSucc 92349258, Int.ofNat 22157196, Int.ofNat 61516344, Int.negSucc 45474274, Int.negSucc 3361550, Int.ofNat 15845188, Int.negSucc 13209847,
    Int.ofNat 13281010, Int.negSucc 3990882, Int.negSucc 10201560, Int.ofNat 12419161, Int.negSucc 3063951, Int.negSucc 4852202, Int.ofNat 5273993, Int.negSucc 1785780,
    Int.negSucc 899826, Int.ofNat 1474250, Int.negSucc 870767, Int.ofNat 169892, Int.ofNat 181044, Int.negSucc 218757, Int.ofNat 127598, Int.negSucc 39611,
    Int.negSucc 4185, Int.ofNat 14304, Int.negSucc 10777, Int.ofNat 5531, Int.negSucc 2220, Int.ofNat 727, Int.negSucc 196, Int.ofNat 42,
    Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3725362284423, Int.negSucc 8435401172174, Int.ofNat 12270050507794, Int.negSucc 18404298125369, Int.ofNat 21344905217848, Int.negSucc 14798339174097, Int.negSucc 476947488263, Int.ofNat 15845904207279,
    Int.negSucc 22726295780718, Int.ofNat 19816056117830, Int.negSucc 12224752718792, Int.ofNat 5510807528821, Int.negSucc 1815843970072, Int.ofNat 443350076287, Int.negSucc 89942481876, Int.ofNat 17012250490,
    Int.negSucc 204959469, Int.negSucc 2047363948, Int.ofNat 234416798, Int.ofNat 842148828, Int.negSucc 358095375, Int.negSucc 347639785, Int.ofNat 241835955, Int.ofNat 168602408,
    Int.negSucc 177648349, Int.negSucc 55135793, Int.ofNat 126457198, Int.negSucc 31702367, Int.negSucc 36518303, Int.ofNat 18128575, Int.ofNat 16418148, Int.ofNat 9829501,
    Int.negSucc 55533858, Int.ofNat 25582609, Int.ofNat 41711089, Int.negSucc 49170082, Int.ofNat 9700433, Int.ofNat 15873167, Int.negSucc 20389073, Int.ofNat 16428596,
    Int.negSucc 3158377, Int.negSucc 11636745, Int.ofNat 13436540, Int.negSucc 3571033, Int.negSucc 4887220, Int.ofNat 5597122, Int.negSucc 2082050, Int.negSucc 763964,
    Int.ofNat 1484965, Int.negSucc 947393, Int.ofNat 229189, Int.ofNat 169873, Int.negSucc 234430, Int.ofNat 140484, Int.negSucc 40204, Int.negSucc 9831,
    Int.ofNat 19031, Int.negSucc 12401, Int.ofNat 5149, Int.negSucc 1317, Int.ofNat 31, Int.ofNat 178, Int.negSucc 118, Int.ofNat 50,
    Int.negSucc 17, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 85940957437, Int.ofNat 4959793220628, Int.negSucc 12552522532753, Int.ofNat 8501573746264, Int.ofNat 10721251832209, Int.negSucc 33163430608619, Int.ofNat 43224713352799, Int.negSucc 36057428686359,
    Int.ofNat 19663850559566, Int.negSucc 5338540365358, Int.negSucc 1558536688224, Int.ofNat 2567965965193, Int.negSucc 1474328830382, Int.ofNat 546641765422, Int.negSucc 169146929651, Int.ofNat 54508435299,
    Int.negSucc 11072426101, Int.negSucc 3968087609, Int.ofNat 2976925465, Int.ofNat 690521354, Int.negSucc 1366264867, Int.ofNat 137715726, Int.ofNat 628245970, Int.negSucc 257683315,
    Int.negSucc 279746562, Int.ofNat 246710983, Int.ofNat 51621244, Int.negSucc 130449829, Int.ofNat 17724101, Int.ofNat 47078060, Int.ofNat 814601, Int.negSucc 63941927,
    Int.ofNat 32506533, Int.ofNat 56023815, Int.negSucc 69346242, Int.ofNat 3687767, Int.ofNat 37424326, Int.negSucc 27517908, Int.ofNat 9377983, Int.ofNat 3224072,
    Int.negSucc 14497000, Int.ofNat 14619098, Int.negSucc 1832498, Int.negSucc 8537740, Int.ofNat 7422493, Int.negSucc 946374, Int.negSucc 2737037, Int.ofNat 2375446,
    Int.negSucc 682561, Int.negSucc 380440, Int.ofNat 565961, Int.negSucc 331424, Int.ofNat 71940, Int.ofNat 59891, Int.negSucc 77363, Int.ofNat 46272,
    Int.negSucc 14985, Int.negSucc 915, Int.ofNat 4818, Int.negSucc 3765, Int.ofNat 1992, Int.negSucc 834, Int.ofNat 292, Int.negSucc 87,
    Int.ofNat 22, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4073968258382, Int.ofNat 4232938185419, Int.negSucc 62379957774, Int.ofNat 7691144907466, Int.negSucc 26080805786062, Int.ofNat 40014754938701, Int.negSucc 36565069773372, Int.ofNat 18283264883997,
    Int.ofNat 1204116230388, Int.negSucc 11164386998888, Int.ofNat 11043468239387, Int.negSucc 6575825602126, Int.ofNat 2707442406273, Int.negSucc 825534920523, Int.ofNat 220798225341, Int.negSucc 61926212903,
    Int.ofNat 9498962685, Int.ofNat 5391783765, Int.negSucc 2705547559, Int.negSucc 1440656937, Int.ofNat 1511199652, Int.ofNat 203677015, Int.negSucc 750285314, Int.ofNat 56119550,
    Int.ofNat 402214875, Int.negSucc 146824226, Int.negSucc 180785417, Int.ofNat 154316199, Int.ofNat 19497170, Int.negSucc 63608897, Int.negSucc 10081381, Int.ofNat 41637226,
    Int.ofNat 24621712, Int.negSucc 76498328, Int.ofNat 26487634, Int.ofNat 48276872, Int.negSucc 52805792, Int.ofNat 11252546, Int.ofNat 16858003, Int.negSucc 22108221,
    Int.ofNat 15241211, Int.negSucc 903677, Int.negSucc 11094069, Int.ofNat 10945598, Int.negSucc 2351604, Int.negSucc 4166695, Int.ofNat 4460213, Int.negSucc 1590302,
    Int.negSucc 671856, Int.ofNat 1217669, Int.negSucc 752022, Int.ofNat 165437, Int.ofNat 141998, Int.negSucc 182765, Int.ofNat 108966, Int.negSucc 34784,
    Int.negSucc 2797, Int.ofNat 11796, Int.negSucc 9034, Int.ofNat 4678, Int.negSucc 1894, Int.ofNat 628, Int.negSucc 172, Int.ofNat 38,
    Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3493782249561, Int.negSucc 7678514730250, Int.ofNat 9897126643320, Int.negSucc 12627393901707, Int.ofNat 12463831937192, Int.negSucc 6423653476233, Int.negSucc 3944221250427, Int.ofNat 12974209379257,
    Int.negSucc 15950202929197, Int.ofNat 12941750751478, Int.negSucc 7586742706252, Int.ofNat 3267690562351, Int.negSucc 1029595743565, Int.ofNat 242516878245, Int.negSucc 48792126977, Int.ofNat 8301946085,
    Int.ofNat 1056067162, Int.negSucc 1380210768, Int.negSucc 200120981, Int.ofNat 708303620, Int.negSucc 160709939, Int.negSucc 303457926, Int.ofNat 134389484, Int.ofNat 151017033,
    Int.negSucc 94516389, Int.negSucc 93436910, Int.ofNat 117465556, Int.negSucc 17078687, Int.negSucc 44520851, Int.ofNat 26819392, Int.negSucc 660542, Int.ofNat 19564568,
    Int.negSucc 43677975, Int.ofNat 12589124, Int.ofNat 42546835, Int.negSucc 49884057, Int.ofNat 11603298, Int.ofNat 20727816, Int.negSucc 26198233, Int.ofNat 14856068,
    Int.ofNat 1452074, Int.negSucc 12249437, Int.ofNat 10978275, Int.negSucc 2251697, Int.negSucc 4193233, Int.ofNat 4562735, Int.negSucc 1762384, Int.negSucc 551229,
    Int.ofNat 1207233, Int.negSucc 806047, Int.ofNat 211236, Int.ofNat 131862, Int.negSucc 191901, Int.ofNat 115911, Int.negSucc 33740, Int.negSucc 7140,
    Int.ofNat 14807, Int.negSucc 9731, Int.ofNat 4101, Int.negSucc 1110, Int.ofNat 84, Int.ofNat 105, Int.negSucc 76, Int.ofNat 33,
    Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 736375489983, Int.ofNat 2000767190542, Int.negSucc 7180728738634, Int.ofNat 4605977724176, Int.ofNat 8064967477615, Int.negSucc 22803243843401, Int.ofNat 29201806767392, Int.negSucc 24119036463569,
    Int.ofNat 12999830628065, Int.negSucc 3404927353099, Int.negSucc 1149097983384, Int.ofNat 1764511812633, Int.negSucc 1001115801558, Int.ofNat 369892398064, Int.negSucc 114559536486, Int.ofNat 36768731179,
    Int.negSucc 7270951645, Int.negSucc 2765422242, Int.ofNat 1975785615, Int.ofNat 511233444, Int.negSucc 927527103, Int.ofNat 90637731, Int.ofNat 396827891, Int.negSucc 130711851,
    Int.negSucc 212989166, Int.ofNat 161809789, Int.ofNat 52496936, Int.negSucc 107997322, Int.ofNat 30288986, Int.ofNat 17423953, Int.ofNat 6539686, Int.negSucc 34396168,
    Int.ofNat 4000354, Int.ofNat 51825025, Int.negSucc 51201071, Int.negSucc 2300363, Int.ofNat 35804056, Int.negSucc 27008397, Int.ofNat 6553744, Int.ofNat 7606443,
    Int.negSucc 14083086, Int.ofNat 10223962, Int.ofNat 359218, Int.negSucc 6900745, Int.ofNat 5192076, Int.negSucc 417380, Int.negSucc 2050304, Int.ofNat 1695276,
    Int.negSucc 469960, Int.negSucc 288306, Int.ofNat 416204, Int.negSucc 239586, Int.ofNat 47168, Int.ofNat 48034, Int.negSucc 58006, Int.ofNat 33419,
    Int.negSucc 10118, Int.negSucc 1233, Int.ofNat 3758, Int.negSucc 2810, Int.ofNat 1456, Int.negSucc 601, Int.ofNat 208, Int.negSucc 61,
    Int.ofNat 16, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3736975075926, Int.ofNat 5130551428196, Int.negSucc 2187557905615, Int.ofNat 5287423941081, Int.negSucc 14280489433446, Int.ofNat 21409679855271, Int.negSucc 19786737391184, Int.ofNat 10428261820671,
    Int.negSucc 231844367366, Int.negSucc 5188183211506, Int.ofNat 5398472955177, Int.negSucc 3273407397403, Int.ofNat 1364704510534, Int.negSucc 423878930628, Int.ofNat 116978126023, Int.negSucc 33187827682,
    Int.ofNat 4684922738, Int.ofNat 3017021097, Int.negSucc 1289837296, Int.negSucc 894853424, Int.ofNat 801930721, Int.ofNat 139096878, Int.negSucc 386031850, Int.ofNat 3831056,
    Int.ofNat 204688811, Int.negSucc 39750508, Int.negSucc 128879969, Int.ofNat 93610427, Int.ofNat 11857743, Int.negSucc 39997568, Int.ofNat 7513389, Int.ofNat 3323081,
    Int.ofNat 27820259, Int.negSucc 41255307, Int.ofNat 1015256, Int.ofNat 41009308, Int.negSucc 34754571, Int.ofNat 2673685, Int.ofNat 16495542, Int.negSucc 17448608,
    Int.ofNat 9168477, Int.ofNat 2050332, Int.negSucc 8914612, Int.ofNat 7067556, Int.negSucc 715394, Int.negSucc 3293573, Int.ofNat 3022587, Int.negSucc 901918,
    Int.negSucc 597860, Int.ofNat 879950, Int.negSucc 502996, Int.ofNat 85858, Int.ofNat 116479, Int.negSucc 132398, Int.ofNat 74970, Int.negSucc 22258,
    Int.negSucc 3211, Int.ofNat 8779, Int.negSucc 6513, Int.ofNat 3354, Int.negSucc 1368, Int.ofNat 463, Int.negSucc 132, Int.ofNat 31,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2815100332607, Int.negSucc 6032373825335, Int.ofNat 7048580427854, Int.negSucc 7729726596265, Int.ofNat 6373500284489, Int.negSucc 2071894553406, Int.negSucc 3734951455671, Int.ofNat 8038219178760,
    Int.negSucc 8853750831645, Int.ofNat 6728229961293, Int.negSucc 3736726292217, Int.ofNat 1522161104649, Int.negSucc 448171931289, Int.ofNat 96876725596, Int.negSucc 17850086532, Int.ofNat 2491812554,
    Int.ofNat 828444562, Int.negSucc 571757512, Int.negSucc 195810429, Int.ofNat 345143341, Int.negSucc 43715051, Int.negSucc 167278499, Int.ofNat 72355658, Int.ofNat 54965697,
    Int.negSucc 15938000, Int.negSucc 64783079, Int.ofNat 55496607, Int.ofNat 6021811, Int.negSucc 38794981, Int.ofNat 29636530, Int.negSucc 13170101, Int.ofNat 12994495,
    Int.negSucc 12540936, Int.negSucc 9743601, Int.ofNat 32933222, Int.negSucc 25861708, Int.negSucc 1107889, Int.ofNat 18312082, Int.negSucc 17364357, Int.ofNat 6889977,
    Int.ofNat 4091561, Int.negSucc 9122696, Int.ofNat 6333396, Int.negSucc 281804, Int.negSucc 3252361, Int.ofNat 2894193, Int.negSucc 897291, Int.negSucc 534757,
    Int.ofNat 844911, Int.negSucc 509643, Int.ofNat 101430, Int.ofNat 111174, Int.negSucc 133560, Int.ofNat 74711, Int.negSucc 19263, Int.negSucc 6332,
    Int.ofNat 10260, Int.negSucc 6503, Int.ofNat 2738, Int.negSucc 778, Int.ofNat 97, Int.ofNat 43, Int.negSucc 38, Int.ofNat 17,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p6 : List (List Int) := [
  [
    Int.ofNat 223450405540, Int.ofNat 1362180401123, Int.negSucc 4138443410568, Int.ofNat 2993945296349, Int.ofNat 3525977848088, Int.negSucc 11555136437576, Int.ofNat 15644313351302, Int.negSucc 13722890967540,
    Int.ofNat 8196927897543, Int.negSucc 2956115955241, Int.ofNat 115003283045, Int.ofNat 602928257153, Int.negSucc 421039441367, Int.ofNat 170591571509, Int.negSucc 55725545075, Int.ofNat 17883697749,
    Int.negSucc 3348995165, Int.negSucc 1336378766, Int.ofNat 847897187, Int.ofNat 291329754, Int.negSucc 432575813, Int.ofNat 46447590, Int.ofNat 161719388, Int.negSucc 43875725,
    Int.negSucc 93953920, Int.ofNat 54203305, Int.ofNat 45628655, Int.negSucc 63700712, Int.ofNat 22331526, Int.ofNat 5221366, Int.negSucc 3433081, Int.negSucc 1596237,
    Int.negSucc 12318194, Int.ofNat 29375477, Int.negSucc 18509147, Int.negSucc 10433576, Int.ofNat 23085597, Int.negSucc 14059768, Int.ofNat 758712, Int.ofNat 7409871,
    Int.negSucc 9267793, Int.ofNat 4828023, Int.ofNat 1782152, Int.negSucc 4607590, Int.ofNat 2736840, Int.ofNat 187423, Int.negSucc 1393231, Int.ofNat 989104,
    Int.negSucc 210538, Int.negSucc 220942, Int.ofNat 267149, Int.negSucc 142871, Int.ofNat 21574, Int.ofNat 34430, Int.negSucc 37550, Int.ofNat 20765,
    Int.negSucc 5936, Int.negSucc 1032, Int.ofNat 2471, Int.negSucc 1804, Int.ofNat 928, Int.negSucc 382, Int.ofNat 132, Int.negSucc 39,
    Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2143634990104, Int.ofNat 3047502415554, Int.negSucc 1334325073651, Int.ofNat 2514510056479, Int.negSucc 6805465400305, Int.ofNat 10640324161540, Int.negSucc 10511856741252, Int.ofNat 6477847072182,
    Int.negSucc 1572395920519, Int.negSucc 1423722170522, Int.ofNat 2007603741313, Int.negSucc 1334045574850, Int.ofNat 585796503402, Int.negSucc 189686099001, Int.ofNat 54284397120, Int.negSucc 15659896230,
    Int.ofNat 2239516957, Int.ofNat 1359330421, Int.negSucc 563274366, Int.negSucc 415411870, Int.ofNat 360525878, Int.ofNat 63564319, Int.negSucc 180740257, Int.ofNat 19896640,
    Int.ofNat 70825458, Int.negSucc 2982328, Int.negSucc 62523406, Int.ofNat 38547633, Int.ofNat 13438606, Int.negSucc 29510766, Int.ofNat 15537728, Int.negSucc 5469875,
    Int.ofNat 10356961, Int.negSucc 9479489, Int.negSucc 8611359, Int.ofNat 22122418, Int.negSucc 13950648, Int.negSucc 2835238, Int.ofNat 11125567, Int.negSucc 9515584,
    Int.ofNat 3330845, Int.ofNat 2959546, Int.negSucc 5503115, Int.ofNat 3348794, Int.ofNat 345691, Int.negSucc 2152816, Int.ofNat 1624121, Int.negSucc 329625,
    Int.negSucc 453640, Int.ofNat 529957, Int.negSucc 272283, Int.ofNat 27336, Int.ofNat 80574, Int.negSucc 81505, Int.ofNat 44133, Int.negSucc 12320,
    Int.negSucc 2566, Int.ofNat 5626, Int.negSucc 4122, Int.ofNat 2141, Int.negSucc 892, Int.ofNat 311, Int.negSucc 93, Int.ofNat 24,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1791607955535, Int.negSucc 3605765201066, Int.ofNat 3790231358574, Int.negSucc 4063329848877, Int.ofNat 3724879253424, Int.negSucc 2061177939939, Int.negSucc 608698371879, Int.ofNat 2945533293742,
    Int.negSucc 3790327556250, Int.ofNat 3132859139257, Int.negSucc 1855582656077, Int.ofNat 803503216055, Int.negSucc 253147812653, Int.ofNat 59510895970, Int.negSucc 12497563331, Int.ofNat 2680548727,
    Int.negSucc 31264039, Int.negSucc 354183796, Int.ofNat 34121660, Int.ofNat 146469879, Int.negSucc 52798035, Int.negSucc 76138667, Int.ofNat 64753290, Int.ofNat 2838861,
    Int.negSucc 11148089, Int.negSucc 14256980, Int.ofNat 13600685, Int.ofNat 9994445, Int.negSucc 25014049, Int.ofNat 19719025, Int.negSucc 5768928, Int.negSucc 2121896,
    Int.ofNat 4787446, Int.negSucc 10064775, Int.ofNat 13569714, Int.negSucc 7078527, Int.negSucc 4493242, Int.ofNat 10414906, Int.negSucc 7991418, Int.ofNat 1574409,
    Int.ofNat 3787217, Int.negSucc 5094123, Int.ofNat 2641222, Int.ofNat 593042, Int.negSucc 2024221, Int.ofNat 1487675, Int.negSucc 319101, Int.negSucc 411297,
    Int.ofNat 509989, Int.negSucc 279758, Int.ofNat 38260, Int.ofNat 77931, Int.negSucc 83751, Int.ofNat 45689, Int.negSucc 11840, Int.negSucc 3764,
    Int.ofNat 6384, Int.negSucc 4261, Int.ofNat 1965, Int.negSucc 678, Int.ofNat 168, Int.negSucc 21, Int.negSucc 5, Int.ofNat 4,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 344697901030, Int.ofNat 1396896028095, Int.negSucc 2506899680945, Int.ofNat 2078060697438, Int.ofNat 637671667461, Int.negSucc 4285415178852, Int.ofNat 6610080091494, Int.negSucc 6432041739885,
    Int.ofNat 4407384907784, Int.negSucc 2094375368720, Int.ofNat 581618710926, Int.ofNat 10603002185, Int.negSucc 97135721154, Int.ofNat 52553680886, Int.negSucc 19248026898, Int.ofNat 6264463192,
    Int.negSucc 1152771144, Int.negSucc 423183710, Int.ofNat 245468727, Int.ofNat 106803326, Int.negSucc 137685339, Int.ofNat 19882763, Int.ofNat 47636632, Int.negSucc 19949304,
    Int.negSucc 18509321, Int.ofNat 5656036, Int.ofNat 23097189, Int.negSucc 24192189, Int.ofNat 7012178, Int.ofNat 5636315, Int.negSucc 8372830, Int.ofNat 6817407,
    Int.negSucc 7794244, Int.ofNat 8604496, Int.negSucc 1840408, Int.negSucc 7858392, Int.ofNat 10010984, Int.negSucc 4653055, Int.negSucc 1406375, Int.ofNat 4604925,
    Int.negSucc 4413334, Int.ofNat 1519582, Int.ofNat 1555643, Int.negSucc 2385198, Int.ofNat 1163421, Int.ofNat 253727, Int.negSucc 744862, Int.ofNat 496608,
    Int.negSucc 104997, Int.negSucc 109921, Int.ofNat 137419, Int.negSucc 78658, Int.ofNat 17350, Int.ofNat 13598, Int.negSucc 17872, Int.ofNat 10879,
    Int.negSucc 3756, Int.ofNat 64, Int.ofNat 927, Int.negSucc 773, Int.ofNat 421, Int.negSucc 180, Int.ofNat 64, Int.negSucc 19,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 663691843323, Int.ofNat 735859024736, Int.ofNat 117729492261, Int.ofNat 383374439128, Int.negSucc 2524332650381, Int.ofNat 4790453300632, Int.negSucc 5417527280073, Int.ofNat 4071995475434,
    Int.negSucc 1898511897716, Int.ofNat 236256718375, Int.ofNat 425893218776, Int.negSucc 409505373892, Int.ofNat 209418177413, Int.negSucc 74671728886, Int.ofNat 22655957880, Int.negSucc 6649125950,
    Int.ofNat 992924884, Int.ofNat 529952368, Int.negSucc 228630502, Int.negSucc 151228996, Int.ofNat 131224392, Int.ofNat 28031527, Int.negSucc 76761282, Int.ofNat 18393742,
    Int.ofNat 21079943, Int.negSucc 1898460, Int.negSucc 19113316, Int.ofNat 8606811, Int.ofNat 10830661, Int.negSucc 15777699, Int.ofNat 8275654, Int.negSucc 902168,
    Int.negSucc 339482, Int.ofNat 979590, Int.negSucc 5538180, Int.ofNat 7950751, Int.negSucc 3376521, Int.negSucc 3056922, Int.ofNat 5393223, Int.negSucc 3700988,
    Int.ofNat 550423, Int.ofNat 2014736, Int.negSucc 2599398, Int.ofNat 1251384, Int.ofNat 446342, Int.negSucc 1110567, Int.ofNat 735812, Int.negSucc 99727,
    Int.negSucc 248178, Int.ofNat 261916, Int.negSucc 130345, Int.ofNat 12200, Int.ofNat 39411, Int.negSucc 40230, Int.ofNat 22456, Int.negSucc 6844,
    Int.negSucc 819, Int.ofNat 2650, Int.negSucc 2068, Int.ofNat 1123, Int.negSucc 488, Int.ofNat 178, Int.negSucc 56, Int.ofNat 15,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 772399282271, Int.negSucc 1386401187116, Int.ofNat 1196602554178, Int.negSucc 1396431539222, Int.ofNat 1862991431347, Int.negSucc 1978507631352, Int.ofNat 1355649675993, Int.negSucc 292698588225,
    Int.negSucc 560599036055, Int.ofNat 834416148595, Int.negSucc 650862803450, Int.ofNat 343825523416, Int.negSucc 130273514938, Int.ofNat 37442185559, Int.negSucc 9689255153, Int.ofNat 2567091767,
    Int.negSucc 295418634, Int.negSucc 244250891, Int.ofNat 88265854, Int.ofNat 67029089, Int.negSucc 44542707, Int.negSucc 29476761, Int.ofNat 38572474, Int.negSucc 2333881,
    Int.negSucc 14245028, Int.ofNat 4803945, Int.ofNat 1309971, Int.ofNat 4556429, Int.negSucc 10064636, Int.ofNat 6986442, Int.ofNat 701803, Int.negSucc 5256993,
    Int.ofNat 4977174, Int.negSucc 3721332, Int.ofNat 2911316, Int.negSucc 562802, Int.negSucc 2854336, Int.ofNat 4260182, Int.negSucc 2629831, Int.negSucc 203345,
    Int.ofNat 2104923, Int.negSucc 2185250, Int.ofNat 910799, Int.ofNat 478918, Int.negSucc 1026541, Int.ofNat 713656, Int.negSucc 129044, Int.negSucc 235020,
    Int.ofNat 280354, Int.negSucc 155848, Int.ofNat 24747, Int.ofNat 40857, Int.negSucc 47279, Int.ofNat 28269, Int.negSucc 9427, Int.negSucc 502,
    Int.ofNat 3160, Int.negSucc 2584, Int.ofNat 1422, Int.negSucc 615, Int.ofNat 219, Int.negSucc 66, Int.ofNat 16, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 350962374024, Int.ofNat 840727992157, Int.negSucc 1070423968496, Int.ofNat 992129250048, Int.negSucc 361884378794, Int.negSucc 638488962520, Int.ofNat 1498944056570, Int.negSucc 1787943270652,
    Int.ofNat 1479244448749, Int.negSucc 896666523624, Int.ofNat 393371275552, Int.negSucc 115607582898, Int.ofNat 16694960724, Int.ofNat 2460982998, Int.negSucc 2273037023, Int.ofNat 877620816,
    Int.negSucc 193122967, Int.negSucc 33568836, Int.ofNat 24974310, Int.ofNat 9431510, Int.negSucc 14797896, Int.ofNat 6295799, Int.ofNat 5867323, Int.negSucc 9034246,
    Int.ofNat 4308467, Int.negSucc 3195450, Int.ofNat 5190969, Int.negSucc 4012465, Int.ofNat 120619, Int.ofNat 3453016, Int.negSucc 4970532, Int.ofNat 3966298,
    Int.negSucc 2076498, Int.ofNat 454427, Int.ofNat 1528427, Int.negSucc 3219503, Int.ofNat 2934442, Int.negSucc 941898, Int.negSucc 1061289, Int.ofNat 1989725,
    Int.negSucc 1617524, Int.ofNat 376311, Int.ofNat 742852, Int.negSucc 987321, Int.ofNat 505074, Int.ofNat 56827, Int.negSucc 297120, Int.ofNat 244893,
    Int.negSucc 96293, Int.negSucc 13592, Int.ofNat 52334, Int.negSucc 43504, Int.ofNat 20295, Int.negSucc 2898, Int.negSucc 4083, Int.ofNat 4343,
    Int.negSucc 2489, Int.ofNat 938, Int.negSucc 187, Int.negSucc 40, Int.ofNat 60, Int.negSucc 34, Int.ofNat 14, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 91864669531, Int.negSucc 5568063002, Int.ofNat 282190208065, Int.negSucc 118464224179, Int.negSucc 617764656204, Int.ofNat 1472872375184, Int.negSucc 1848196482225, Int.ofNat 1550409916249,
    Int.negSucc 883282739092, Int.ofNat 288079811211, Int.ofNat 16517789567, Int.negSucc 81514563789, Int.ofNat 52250280608, Int.negSucc 20678609024, Int.ofNat 6610706571, Int.negSucc 1978787738,
    Int.ofNat 311355521, Int.ofNat 149438813, Int.negSucc 71692537, Int.negSucc 35911789, Int.ofNat 33412661, Int.ofNat 8907613, Int.negSucc 23460059, Int.ofNat 7449606,
    Int.ofNat 5942671, Int.negSucc 2827957, Int.negSucc 2521418, Int.ofNat 41370, Int.ofNat 4656749, Int.negSucc 5202422, Int.ofNat 2121864, Int.ofNat 981731,
    Int.negSucc 1836964, Int.ofNat 1571309, Int.negSucc 1911638, Int.ofNat 1857283, Int.negSucc 254936, Int.negSucc 1539817, Int.ofNat 1936968, Int.negSucc 1100342,
    Int.negSucc 60076, Int.ofNat 874137, Int.negSucc 969789, Int.ofNat 441745, Int.ofNat 170316, Int.negSucc 416712, Int.ofNat 296601, Int.negSucc 69793,
    Int.negSucc 69723, Int.ofNat 92959, Int.negSucc 56459, Int.ofNat 15279, Int.ofNat 7209, Int.negSucc 11920, Int.ofNat 8166, Int.negSucc 3398,
    Int.ofNat 538, Int.ofNat 462, Int.negSucc 519, Int.ofNat 321, Int.negSucc 150, Int.ofNat 58, Int.negSucc 19, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_p7 : List (List Int) := [
  [
    Int.ofNat 175617515882, Int.negSucc 270091539288, Int.ofNat 158406511666, Int.negSucc 235430553157, Int.ofNat 510397205525, Int.negSucc 745111758800, Int.ofNat 712371708637, Int.negSucc 425441631908,
    Int.ofNat 91589325953, Int.ofNat 106120338902, Int.negSucc 140083257372, Int.ofNat 91478503634, Int.negSucc 39917080927, Int.ofNat 12930567968, Int.negSucc 3678463020, Int.ofNat 1018448270,
    Int.negSucc 125454871, Int.negSucc 92837799, Int.ofNat 35444060, Int.ofNat 23047662, Int.negSucc 16227519, Int.negSucc 8491954, Int.ofNat 11538914, Int.ofNat 1015604,
    Int.negSucc 7264076, Int.ofNat 3646659, Int.negSucc 262022, Int.ofNat 1167021, Int.negSucc 2347477, Int.ofNat 945916, Int.ofNat 1573340, Int.negSucc 2678062,
    Int.ofNat 1872741, Int.negSucc 684334, Int.ofNat 87209, Int.ofNat 475183, Int.negSucc 1213447, Int.ofNat 1354516, Int.negSucc 616900, Int.negSucc 337711,
    Int.ofNat 845296, Int.negSucc 757576, Int.ofNat 292952, Int.ofNat 183801, Int.negSucc 386521, Int.ofNat 290279, Int.negSucc 77853, Int.negSucc 71289,
    Int.ofNat 104885, Int.negSucc 67570, Int.ofNat 19457, Int.ofNat 8629, Int.negSucc 15163, Int.ofNat 10710, Int.negSucc 4597, Int.ofNat 780,
    Int.ofNat 620, Int.negSucc 731, Int.ofNat 465, Int.negSucc 223, Int.ofNat 88, Int.negSucc 29, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 49884916875, Int.ofNat 97954473014, Int.negSucc 95065084786, Int.ofNat 92418690045, Int.negSucc 82598013625, Int.ofNat 56301415116, Int.negSucc 16596113145, Int.negSucc 19666367571,
    Int.ofNat 36783382463, Int.negSucc 33518842128, Int.ofNat 20699431560, Int.negSucc 9287913592, Int.ofNat 3182969551, Int.negSucc 929405759, Int.ofNat 246535454, Int.negSucc 27500773,
    Int.negSucc 22520208, Int.ofNat 7828320, Int.ofNat 5968427, Int.negSucc 4075700, Int.negSucc 1358891, Int.ofNat 1246521, Int.ofNat 2365807, Int.negSucc 3770742,
    Int.ofNat 2156096, Int.negSucc 543533, Int.ofNat 204967, Int.ofNat 32851, Int.negSucc 903990, Int.ofNat 1735257, Int.negSucc 1727836, Int.ofNat 904723,
    Int.ofNat 47254, Int.negSucc 618857, Int.ofNat 902493, Int.negSucc 997220, Int.ofNat 697229, Int.negSucc 34158, Int.negSucc 555360, Int.ofNat 724677,
    Int.negSucc 488661, Int.ofNat 78697, Int.ofNat 246621, Int.negSucc 334946, Int.ofNat 214724, Int.negSucc 34714, Int.negSucc 78102, Int.ofNat 95090,
    Int.negSucc 57488, Int.ofNat 14557, Int.ofNat 9538, Int.negSucc 14597, Int.ofNat 10121, Int.negSucc 4329, Int.ofNat 716, Int.ofNat 623,
    Int.negSucc 731, Int.ofNat 470, Int.negSucc 229, Int.ofNat 91, Int.negSucc 31, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1184148115, Int.negSucc 1920845717, Int.ofNat 636648923, Int.ofNat 1443798795, Int.negSucc 4274002804, Int.ofNat 7309901791, Int.negSucc 9322255525, Int.ofNat 9219964965,
    Int.negSucc 7109568741, Int.ofNat 4255302138, Int.negSucc 1966962121, Int.ofNat 711366530, Int.negSucc 214152263, Int.ofNat 55419974, Int.negSucc 6396496, Int.negSucc 3972903,
    Int.ofNat 430562, Int.ofNat 2677686, Int.negSucc 2232692, Int.ofNat 1063200, Int.negSucc 1049390, Int.ofNat 1616253, Int.negSucc 1458424, Int.ofNat 494416,
    Int.ofNat 399196, Int.negSucc 802706, Int.ofNat 1000547, Int.negSucc 1174145, Int.ofNat 1118006, Int.negSucc 673224, Int.negSucc 4636, Int.ofNat 585834,
    Int.negSucc 841136, Int.ofNat 792897, Int.negSucc 547104, Int.ofNat 140896, Int.ofNat 311401, Int.negSucc 575147, Int.ofNat 521352, Int.negSucc 240228,
    Int.negSucc 75224, Int.ofNat 264645, Int.negSucc 268421, Int.ofNat 141519, Int.ofNat 2416, Int.negSucc 80634, Int.ofNat 82991, Int.negSucc 46289,
    Int.ofNat 9252, Int.ofNat 10399, Int.negSucc 13778, Int.ofNat 9281, Int.negSucc 3908, Int.ofNat 595, Int.ofNat 629, Int.negSucc 719,
    Int.ofNat 465, Int.negSucc 229, Int.ofNat 93, Int.negSucc 32, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1233786172, Int.negSucc 2481067614, Int.ofNat 2509604238, Int.negSucc 2520577562, Int.ofNat 2460478957, Int.negSucc 2258324596, Int.ofNat 1867831277, Int.negSucc 1332694320,
    Int.ofNat 789578498, Int.negSucc 377625452, Int.ofNat 144607410, Int.negSucc 45857144, Int.ofNat 12564430, Int.negSucc 2528304, Int.ofNat 483840, Int.negSucc 1131099,
    Int.ofNat 1594842, Int.negSucc 1277609, Int.ofNat 774902, Int.negSucc 473419, Int.ofNat 254237, Int.ofNat 113910, Int.negSucc 584349, Int.ofNat 913700,
    Int.negSucc 974638, Int.ofNat 851724, Int.negSucc 622525, Int.ofNat 284937, Int.ofNat 133634, Int.negSucc 510170, Int.ofNat 706311, Int.negSucc 660351,
    Int.ofNat 422555, Int.negSucc 102073, Int.negSucc 209743, Int.ofNat 425445, Int.negSucc 456397, Int.ofNat 294954, Int.negSucc 44167, Int.negSucc 162540,
    Int.ofNat 243406, Int.negSucc 194605, Int.ofNat 76589, Int.ofNat 30369, Int.negSucc 78115, Int.ofNat 69138, Int.negSucc 34797, Int.ofNat 4093,
    Int.ofNat 11011, Int.negSucc 12703, Int.ofNat 8241, Int.negSucc 3372, Int.ofNat 433, Int.ofNat 637, Int.negSucc 696, Int.ofNat 449,
    Int.negSucc 223, Int.ofNat 91, Int.negSucc 32, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 284474923, Int.ofNat 559036957, Int.negSucc 528854774, Int.ofNat 477671953, Int.negSucc 405737752, Int.ofNat 316667610, Int.negSucc 220200160, Int.ofNat 131848182,
    Int.negSucc 65923569, Int.ofNat 27176194, Int.negSucc 9529723, Int.ofNat 3155026, Int.negSucc 1130772, Int.ofNat 609259, Int.negSucc 527467, Int.ofNat 408462,
    Int.negSucc 130225, Int.negSucc 162194, Int.ofNat 387045, Int.negSucc 551647, Int.ofNat 674352, Int.negSucc 739179, Int.ofNat 684102, Int.negSucc 506182,
    Int.ofNat 247575, Int.ofNat 28746, Int.negSucc 284805, Int.ofNat 478265, Int.negSucc 557256, Int.ofNat 491788, Int.negSucc 300014, Int.ofNat 45768,
    Int.ofNat 188187, Int.negSucc 337577, Int.ofNat 368297, Int.negSucc 274891, Int.ofNat 97541, Int.ofNat 82191, Int.negSucc 188969, Int.ofNat 194819,
    Int.negSucc 122520, Int.ofNat 24592, Int.ofNat 47614, Int.negSucc 70750, Int.ofNat 54401, Int.negSucc 23840, Int.negSucc 435, Int.ofNat 11214,
    Int.negSucc 11393, Int.ofNat 7064, Int.negSucc 2767, Int.ofNat 248, Int.ofNat 641, Int.negSucc 662, Int.ofNat 424, Int.negSucc 212,
    Int.ofNat 88, Int.negSucc 31, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 38845273, Int.negSucc 75373512, Int.ofNat 68646509, Int.negSucc 58245169, Int.ofNat 45407492, Int.negSucc 31877411, Int.ofNat 19632915, Int.negSucc 10321899,
    Int.ofNat 4537597, Int.negSucc 1658768, Int.ofNat 482814, Int.negSucc 31647, Int.negSucc 159347, Int.ofNat 272316, Int.negSucc 371029, Int.ofNat 473802,
    Int.negSucc 541478, Int.ofNat 560485, Int.negSucc 523588, Int.ofNat 440997, Int.negSucc 312334, Int.ofNat 144207, Int.ofNat 45948, Int.negSucc 224966,
    Int.ofNat 359086, Int.negSucc 426113, Int.ofNat 413559, Int.negSucc 320310, Int.ofNat 162536, Int.ofNat 22204, Int.negSucc 185695, Int.ofNat 284572,
    Int.negSucc 296217, Int.ofNat 225398, Int.negSucc 99121, Int.negSucc 38707, Int.ofNat 138741, Int.negSucc 169656, Int.ofNat 133666, Int.negSucc 60311,
    Int.negSucc 11933, Int.ofNat 54372, Int.negSucc 59614, Int.ofNat 39839, Int.negSucc 14147, Int.negSucc 3977, Int.ofNat 10926, Int.negSucc 9895,
    Int.ofNat 5823, Int.negSucc 2140, Int.ofNat 62, Int.ofNat 637, Int.negSucc 618, Int.ofNat 392, Int.negSucc 196, Int.ofNat 82,
    Int.negSucc 29, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3835932, Int.ofNat 7354910, Int.negSucc 6461300, Int.ofNat 5147542, Int.negSucc 3648509, Int.ofNat 2216466, Int.negSucc 1068416, Int.ofNat 297684,
    Int.ofNat 120979, Int.negSucc 315691, Int.ofNat 388730, Int.negSucc 417740, Int.ofNat 412375, Int.negSucc 395440, Int.ofNat 352798, Int.negSucc 293457,
    Int.ofNat 205549, Int.negSucc 102886, Int.negSucc 11684, Int.ofNat 125058, Int.negSucc 225734, Int.ofNat 301690, Int.negSucc 336578, Int.ofNat 324588,
    Int.negSucc 262709, Int.ofNat 161592, Int.negSucc 36540, Int.negSucc 89003, Int.ofNat 188864, Int.negSucc 240730, Int.ofNat 233459, Int.negSucc 171709,
    Int.ofNat 75387, Int.ofNat 26750, Int.negSucc 105539, Int.ofNat 139669, Int.negSucc 124344, Int.ofNat 73824, Int.negSucc 13441, Int.negSucc 32913,
    Int.ofNat 52373, Int.negSucc 46346, Int.ofNat 26507, Int.negSucc 6251, Int.negSucc 6345, Int.ofNat 10148, Int.negSucc 8283, Int.ofNat 4591,
    Int.negSucc 1538, Int.negSucc 107, Int.ofNat 621, Int.negSucc 565, Int.ofNat 353, Int.negSucc 177, Int.ofNat 74, Int.negSucc 27,
    Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 171273, Int.negSucc 309605, Int.ofNat 226611, Int.negSucc 106057, Int.negSucc 16217, Int.ofNat 122298, Int.negSucc 187541, Int.ofNat 217024,
    Int.negSucc 210780, Int.ofNat 187127, Int.negSucc 146792, Int.ofNat 99898, Int.negSucc 43329, Int.negSucc 16304, Int.ofNat 79718, Int.negSucc 140962,
    Int.ofNat 195633, Int.negSucc 237923, Int.ofNat 261057, Int.negSucc 262097, Int.ofNat 236152, Int.negSucc 185487, Int.ofNat 112263, Int.negSucc 26605,
    Int.negSucc 60468, Int.ofNat 134683, Int.negSucc 183362, Int.ofNat 197230, Int.negSucc 173348, Int.ofNat 117491, Int.negSucc 43060, Int.negSucc 31578,
    Int.ofNat 88298, Int.negSucc 114525, Int.ofNat 106788, Int.negSucc 72019, Int.ofNat 25341, Int.ofNat 16180, Int.negSucc 40485, Int.ofNat 44318,
    Int.negSucc 32754, Int.ofNat 15258, Int.negSucc 425, Int.negSucc 7530, Int.ofNat 8961, Int.negSucc 6647, Int.ofNat 3436, Int.negSucc 998,
    Int.negSucc 245, Int.ofNat 592, Int.negSucc 505, Int.ofNat 311, Int.negSucc 155, Int.ofNat 65, Int.negSucc 24, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_bxc3_p8 : List (List Int) := [
  [
    Int.negSucc 22501, Int.ofNat 42098, Int.negSucc 42633, Int.ofNat 40127, Int.negSucc 45106, Int.ofNat 51450, Int.negSucc 67148, Int.ofNat 84516,
    Int.negSucc 108125, Int.ofNat 130762, Int.negSucc 155027, Int.ofNat 175659, Int.negSucc 192833, Int.ofNat 203237, Int.negSucc 204705, Int.ofNat 196168,
    Int.negSucc 174539, Int.ofNat 141746, Int.negSucc 96341, Int.ofNat 43581, Int.ofNat 14383, Int.negSucc 69734, Int.ofNat 116989, Int.negSucc 148595,
    Int.ofNat 159792, Int.negSucc 148065, Int.ofNat 114758, Int.negSucc 65535, Int.ofNat 9455, Int.ofNat 42354, Int.negSucc 79577, Int.ofNat 95249,
    Int.negSucc 87914, Int.ofNat 62051, Int.negSucc 26778, Int.negSucc 6936, Int.ofNat 30005, Int.negSucc 38259, Int.ofNat 33207, Int.negSucc 20424,
    Int.ofNat 6604, Int.ofNat 3329, Int.negSucc 7675, Int.ofNat 7502, Int.negSucc 5081, Int.ofNat 2412, Int.negSucc 546, Int.negSucc 343,
    Int.ofNat 550, Int.negSucc 441, Int.ofNat 266, Int.negSucc 132, Int.ofNat 56, Int.negSucc 20, Int.ofNat 6, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 80259, Int.negSucc 159384, Int.ofNat 160733, Int.negSucc 159790, Int.ofNat 161186, Int.negSucc 159878, Int.ofNat 160089, Int.negSucc 156481,
    Int.ofNat 152846, Int.negSucc 144008, Int.ofNat 133388, Int.negSucc 116567, Int.ofNat 96569, Int.negSucc 70496, Int.ofNat 41091, Int.negSucc 7759,
    Int.negSucc 26810, Int.ofNat 60600, Int.negSucc 90964, Int.ofNat 114091, Int.negSucc 127995, Int.ofNat 129219, Int.negSucc 117802, Int.ofNat 93373,
    Int.negSucc 59323, Int.ofNat 19588, Int.ofNat 19667, Int.negSucc 52397, Int.ofNat 73214, Int.negSucc 79012, Int.ofNat 69777, Int.negSucc 48791,
    Int.ofNat 21901, Int.ofNat 4040, Int.negSucc 23069, Int.ofNat 31813, Int.negSucc 30345, Int.ofNat 21720, Int.negSucc 10447, Int.ofNat 660,
    Int.ofNat 5252, Int.negSucc 7031, Int.ofNat 5933, Int.negSucc 3670, Int.ofNat 1558, Int.negSucc 197, Int.negSucc 398, Int.ofNat 495,
    Int.negSucc 375, Int.ofNat 222, Int.negSucc 110, Int.ofNat 47, Int.negSucc 17, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 31534, Int.ofNat 62397, Int.negSucc 59768, Int.ofNat 55700, Int.negSucc 49665, Int.ofNat 41930, Int.negSucc 32269, Int.ofNat 20624,
    Int.negSucc 7333, Int.negSucc 7943, Int.ofNat 24078, Int.negSucc 41554, Int.ofNat 58366, Int.negSucc 74935, Int.ofNat 88582, Int.negSucc 99514,
    Int.ofNat 104994, Int.negSucc 105125, Int.ofNat 98106, Int.negSucc 84428, Int.ofNat 64240, Int.negSucc 39070, Int.ofNat 11350, Int.ofNat 16221,
    Int.negSucc 39977, Int.ofNat 57159, Int.negSucc 65193, Int.ofNat 63353, Int.negSucc 52320, Int.ofNat 34653, Int.negSucc 14096, Int.negSucc 5134,
    Int.ofNat 19400, Int.negSucc 26527, Int.ofNat 26317, Int.negSucc 20447, Int.ofNat 11780, Int.negSucc 3304, Int.negSucc 2814, Int.ofNat 5742,
    Int.negSucc 5895, Int.ofNat 4409, Int.negSucc 2473, Int.ofNat 889, Int.ofNat 48, Int.negSucc 414, Int.ofNat 431, Int.negSucc 311,
    Int.ofNat 181, Int.negSucc 89, Int.ofNat 38, Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 28429, Int.ofNat 56316, Int.negSucc 58742, Int.ofNat 60013, Int.negSucc 64053, Int.ofNat 66717, Int.negSucc 71691, Int.ofNat 74901,
    Int.negSucc 79618, Int.ofNat 82021, Int.negSucc 84740, Int.ofNat 84516, Int.negSucc 83153, Int.ofNat 78362, Int.negSucc 71098, Int.ofNat 60454,
    Int.negSucc 46781, Int.ofNat 30769, Int.negSucc 12629, Int.negSucc 5567, Int.ofNat 23343, Int.negSucc 38055, Int.ofNat 49026, Int.negSucc 54294,
    Int.ofNat 53689, Int.negSucc 47049, Int.ofNat 35530, Int.negSucc 20926, Int.ofNat 5590, Int.ofNat 7984, Int.negSucc 17756, Int.ofNat 22524,
    Int.negSucc 22221, Int.ofNat 17874, Int.negSucc 11267, Int.ofNat 4402, Int.ofNat 1083, Int.negSucc 4314, Int.ofNat 5265, Int.negSucc 4553,
    Int.ofNat 3052, Int.negSucc 1522, Int.ofNat 402, Int.ofNat 201, Int.negSucc 397, Int.ofNat 364, Int.negSucc 251, Int.ofNat 143,
    Int.negSucc 70, Int.ofNat 30, Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33721, Int.negSucc 66412, Int.ofNat 66774, Int.negSucc 64996, Int.ofNat 64486, Int.negSucc 61623, Int.ofNat 59786, Int.negSucc 55329,
    Int.ofNat 51560, Int.negSucc 44997, Int.ofNat 38769, Int.negSucc 29867, Int.ofNat 21073, Int.negSucc 10250, Int.negSucc 365, Int.ofNat 11710,
    Int.negSucc 22262, Int.ofNat 31712, Int.negSucc 39355, Int.ofNat 44046, Int.negSucc 45925, Int.ofNat 43839, Int.negSucc 38720, Int.ofNat 30248,
    Int.negSucc 19961, Int.ofNat 8623, Int.ofNat 2072, Int.negSucc 10932, Int.ofNat 16844, Int.negSucc 19293, Int.ofNat 18373, Int.negSucc 14785,
    Int.ofNat 9663, Int.negSucc 4287, Int.negSucc 229, Int.ofNat 3195, Int.negSucc 4442, Int.ofNat 4268, Int.negSucc 3235, Int.ofNat 1939,
    Int.negSucc 818, Int.ofNat 78, Int.ofNat 276, Int.negSucc 357, Int.ofNat 296, Int.negSucc 196, Int.ofNat 110, Int.negSucc 53,
    Int.ofNat 23, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6865, Int.ofNat 13316, Int.negSucc 12422, Int.ofNat 10696, Int.negSucc 8499, Int.ofNat 5474, Int.negSucc 2025, Int.negSucc 2186,
    Int.ofNat 6687, Int.negSucc 11760, Int.ofNat 16835, Int.negSucc 22098, Int.ofNat 26893, Int.negSucc 31283, Int.ofNat 34593, Int.negSucc 36793,
    Int.ofNat 37332, Int.negSucc 36187, Int.ofNat 33126, Int.negSucc 28284, Int.ofNat 21909, Int.negSucc 14406, Int.ofNat 6487, Int.ofNat 1228,
    Int.negSucc 7864, Int.ofNat 12873, Int.negSucc 15705, Int.ofNat 16276, Int.negSucc 14723, Int.ofNat 11574, Int.negSucc 7539, Int.ofNat 3418,
    Int.ofNat 87, Int.negSucc 2512, Int.ofNat 3697, Int.negSucc 3782, Int.ofNat 3110, Int.negSucc 2096, Int.ofNat 1098, Int.negSucc 339,
    Int.negSucc 110, Int.ofNat 293, Int.negSucc 303, Int.ofNat 233, Int.negSucc 149, Int.ofNat 82, Int.negSucc 39, Int.ofNat 17,
    Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12142, Int.ofNat 23916, Int.negSucc 24800, Int.ofNat 24915, Int.negSucc 26221, Int.ofNat 26664, Int.negSucc 28157, Int.ofNat 28646,
    Int.negSucc 29936, Int.ofNat 30065, Int.negSucc 30630, Int.ofNat 29912, Int.negSucc 29183, Int.ofNat 27168, Int.negSucc 24718, Int.ofNat 21193,
    Int.negSucc 17003, Int.ofNat 12220, Int.negSucc 6912, Int.ofNat 1734, Int.ofNat 3421, Int.negSucc 7660, Int.ofNat 11128, Int.negSucc 13132,
    Int.ofNat 13852, Int.negSucc 13101, Int.ofNat 11192, Int.negSucc 8429, Int.ofNat 5271, Int.negSucc 2198, Int.negSucc 382, Int.ofNat 2190,
    Int.negSucc 3125, Int.ofNat 3260, Int.negSucc 2807, Int.ofNat 2037, Int.negSucc 1211, Int.ofNat 516, Int.negSucc 45, Int.negSucc 200,
    Int.ofNat 273, Int.negSucc 245, Int.ofNat 177, Int.negSucc 110, Int.ofNat 59, Int.negSucc 28, Int.ofNat 12, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12330, Int.negSucc 24096, Int.ofNat 24426, Int.negSucc 23609, Int.ofNat 23641, Int.negSucc 22483, Int.ofNat 22080, Int.negSucc 20453,
    Int.ofNat 19439, Int.negSucc 17226, Int.ofNat 15456, Int.negSucc 12628, Int.ofNat 10077, Int.negSucc 6778, Int.ofNat 3652, Int.negSucc 257,
    Int.negSucc 2951, Int.ofNat 5850, Int.negSucc 8424, Int.ofNat 10173, Int.negSucc 11398, Int.ofNat 11544, Int.negSucc 11073, Int.ofNat 9661,
    Int.negSucc 7792, Int.ofNat 5477, Int.negSucc 3123, Int.ofNat 927, Int.ofNat 851, Int.negSucc 2078, Int.ofNat 2701, Int.negSucc 2774,
    Int.ofNat 2428, Int.negSucc 1838, Int.ofNat 1179, Int.negSucc 590, Int.ofNat 153, Int.ofNat 109, Int.negSucc 222, Int.ofNat 232,
    Int.negSucc 188, Int.ofNat 130, Int.negSucc 78, Int.ofNat 42, Int.negSucc 20, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_p9 : List (List Int) := [
  [
    Int.negSucc 4136, Int.ofNat 8009, Int.negSucc 7887, Int.ofNat 7243, Int.negSucc 6729, Int.ofNat 5709, Int.negSucc 4800, Int.ofNat 3431,
    Int.negSucc 2160, Int.ofNat 525, Int.ofNat 1003, Int.negSucc 2735, Int.ofNat 4317, Int.negSucc 5883, Int.ofNat 7215, Int.negSucc 8289,
    Int.ofNat 9028, Int.negSucc 9313, Int.ofNat 9201, Int.negSucc 8567, Int.ofNat 7576, Int.negSucc 6176, Int.ofNat 4597, Int.negSucc 2882,
    Int.ofNat 1260, Int.ofNat 183, Int.negSucc 1293, Int.ofNat 2028, Int.negSucc 2357, Int.ofNat 2331, Int.negSucc 2030, Int.ofNat 1565,
    Int.negSucc 1048, Int.ofNat 573, Int.negSucc 201, Int.negSucc 43, Int.ofNat 169, Int.negSucc 204, Int.ofNat 183, Int.negSucc 139,
    Int.ofNat 92, Int.negSucc 54, Int.ofNat 28, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1925, Int.ofNat 3767, Int.negSucc 4041, Int.ofNat 4139, Int.negSucc 4583, Int.ofNat 4826, Int.negSucc 5389, Int.ofNat 5709,
    Int.negSucc 6299, Int.ofNat 6600, Int.negSucc 7085, Int.ofNat 7242, Int.negSucc 7468, Int.ofNat 7355, Int.negSucc 7183, Int.ofNat 6710,
    Int.negSucc 6076, Int.ofNat 5240, Int.negSucc 4218, Int.ofNat 3141, Int.negSucc 1953, Int.ofNat 874, Int.ofNat 165, Int.negSucc 969,
    Int.ofNat 1587, Int.negSucc 1928, Int.ofNat 2032, Int.negSucc 1916, Int.ofNat 1637, Int.negSucc 1264, Int.ofNat 863, Int.negSucc 494,
    Int.ofNat 196, Int.ofNat 10, Int.negSucc 128, Int.ofNat 173, Int.negSucc 168, Int.ofNat 137, Int.negSucc 97, Int.ofNat 62,
    Int.negSucc 36, Int.ofNat 18, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3283, Int.negSucc 6351, Int.ofNat 6567, Int.negSucc 6346, Int.ofNat 6542, Int.negSucc 6294, Int.ofNat 6427, Int.negSucc 6116,
    Int.ofNat 6126, Int.negSucc 5712, Int.ofNat 5538, Int.negSucc 4994, Int.ofNat 4593, Int.negSucc 3921, Int.ofNat 3299, Int.negSucc 2545,
    Int.ofNat 1776, Int.negSucc 1034, Int.ofNat 260, Int.ofNat 349, Int.negSucc 954, Int.ofNat 1322, Int.negSucc 1627, Int.ofNat 1702,
    Int.negSucc 1682, Int.ofNat 1507, Int.negSucc 1262, Int.ofNat 962, Int.negSucc 658, Int.ofNat 381, Int.negSucc 156, Int.negSucc 4,
    Int.ofNat 102, Int.negSucc 144, Int.ofNat 147, Int.negSucc 127, Int.ofNat 96, Int.negSucc 66, Int.ofNat 41, Int.negSucc 23,
    Int.ofNat 12, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2078, Int.ofNat 3992, Int.negSucc 4088, Int.ofNat 3857, Int.negSucc 3874, Int.ofNat 3573, Int.negSucc 3495, Int.ofNat 3120,
    Int.negSucc 2930, Int.ofNat 2485, Int.negSucc 2179, Int.ofNat 1686, Int.negSucc 1284, Int.ofNat 786, Int.negSucc 338, Int.negSucc 101,
    Int.ofNat 515, Int.negSucc 830, Int.ofNat 1124, Int.negSucc 1266, Int.ofNat 1380, Int.negSucc 1341, Int.ofNat 1271, Int.negSucc 1095,
    Int.ofNat 904, Int.negSucc 674, Int.ofNat 457, Int.negSucc 258, Int.ofNat 99, Int.ofNat 17, Int.negSucc 88, Int.ofNat 122,
    Int.negSucc 127, Int.ofNat 113, Int.negSucc 89, Int.ofNat 64, Int.negSucc 42, Int.ofNat 26, Int.negSucc 14, Int.ofNat 7,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 632, Int.negSucc 1207, Int.ofNat 1211, Int.negSucc 1101, Int.ofNat 1049, Int.negSucc 891, Int.ofNat 783, Int.negSucc 587,
    Int.ofNat 428, Int.negSucc 209, Int.ofNat 16, Int.ofNat 199, Int.negSucc 399, Int.ofNat 581, Int.negSucc 749, Int.ofNat 865,
    Int.negSucc 963, Int.ofNat 990, Int.negSucc 993, Int.ofNat 929, Int.negSucc 843, Int.ofNat 713, Int.negSucc 571, Int.ofNat 418,
    Int.negSucc 274, Int.ofNat 144, Int.negSucc 40, Int.negSucc 36, Int.ofNat 83, Int.negSucc 105, Int.ofNat 108, Int.negSucc 97,
    Int.ofNat 79, Int.negSucc 59, Int.ofNat 41, Int.negSucc 26, Int.ofNat 15, Int.negSucc 8, Int.ofNat 4, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 145, Int.negSucc 277, Int.ofNat 313, Int.negSucc 321, Int.ofNat 377, Int.negSucc 402, Int.ofNat 473, Int.negSucc 507,
    Int.ofNat 584, Int.negSucc 616, Int.ofNat 683, Int.negSucc 702, Int.ofNat 744, Int.negSucc 738, Int.ofNat 740, Int.negSucc 702,
    Int.ofNat 657, Int.negSucc 589, Int.ofNat 504, Int.negSucc 416, Int.ofNat 312, Int.negSucc 222, Int.ofNat 127, Int.negSucc 54,
    Int.negSucc 10, Int.ofNat 52, Int.negSucc 80, Int.ofNat 92, Int.negSucc 91, Int.ofNat 81, Int.negSucc 67, Int.ofNat 52,
    Int.negSucc 37, Int.ofNat 25, Int.negSucc 15, Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 336, Int.ofNat 635, Int.negSucc 674, Int.ofNat 639, Int.negSucc 678, Int.ofNat 644, Int.negSucc 678, Int.ofNat 640,
    Int.negSucc 662, Int.ofNat 618, Int.negSucc 620, Int.ofNat 567, Int.negSucc 544, Int.ofNat 483, Int.negSucc 434, Int.ofNat 368,
    Int.negSucc 300, Int.ofNat 236, Int.negSucc 161, Int.ofNat 107, Int.negSucc 42, Int.ofNat 4, Int.ofNat 38, Int.negSucc 57,
    Int.ofNat 75, Int.negSucc 77, Int.ofNat 75, Int.negSucc 66, Int.ofNat 55, Int.negSucc 43, Int.ofNat 32, Int.negSucc 22,
    Int.ofNat 14, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 264, Int.negSucc 497, Int.ofNat 525, Int.negSucc 488, Int.ofNat 510, Int.negSucc 469, Int.ofNat 482, Int.negSucc 436,
    Int.ofNat 436, Int.negSucc 386, Int.ofNat 370, Int.negSucc 318, Int.ofNat 285, Int.negSucc 234, Int.ofNat 190, Int.negSucc 144,
    Int.ofNat 95, Int.negSucc 59, Int.ofNat 15, Int.ofNat 7, Int.negSucc 37, Int.ofNat 46, Int.negSucc 60, Int.ofNat 59,
    Int.negSucc 58, Int.ofNat 51, Int.negSucc 43, Int.ofNat 34, Int.negSucc 26, Int.ofNat 18, Int.negSucc 12, Int.ofNat 8,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bxc3_M : List (List Int) := st_LHA_bxc3_p0 ++ st_LHA_bxc3_p1 ++ st_LHA_bxc3_p2 ++ st_LHA_bxc3_p3 ++ st_LHA_bxc3_p4 ++ st_LHA_bxc3_p5 ++ st_LHA_bxc3_p6 ++ st_LHA_bxc3_p7 ++ st_LHA_bxc3_p8 ++ st_LHA_bxc3_p9
private def st_LHA_bxc3 : List (List Int) × Nat := (st_LHA_bxc3_M, 7278060530299398)
private theorem cert_LHA_bxc3_s0 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 0 (st_LHA_bxc3).1 7274642700406463 = true := by decide +kernel
private theorem cert_LHA_bxc3_s1 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 16 (st_LHA_bxc3).1 881321563238 = true := by decide +kernel
private theorem cert_LHA_bxc3_s2 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 32 (st_LHA_bxc3).1 6912348929 = true := by decide +kernel
private theorem cert_LHA_bxc3_s3 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 48 (st_LHA_bxc3).1 52344397 = true := by decide +kernel
private theorem cert_LHA_bxc3_s4 :
    bsCheckConv80Slice (bsPrepBCx false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) 64 (st_LHA_bxc3).1 1107 = true := by decide +kernel
private theorem cert_LHA_bxc3_sj :
    bsCheckConv80Join (bsPrepBCx false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) st_LHA_bxc3 7274642700406463 881321563238 6912348929 52344397 1107 = true := by decide +kernel

private theorem cert_LHA_bxc3 :
    bTube2DEq (fStageBCxChunk false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_bxc3 = true :=
  cert_fStageBCxChunk_split5 false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs st_LHA_bxc3
    7274642700406463 881321563238 6912348929 52344397 1107 cert_LHA_bxc3_s0 cert_LHA_bxc3_s1 cert_LHA_bxc3_s2 cert_LHA_bxc3_s3 cert_LHA_bxc3_s4 cert_LHA_bxc3_sj
private def st_LHA_bx0_p0 : List (List Int) := [
  [
    Int.negSucc 119900327595795225955100, Int.ofNat 236142967192180322571675, Int.negSucc 211716428408130581779512, Int.ofNat 147024539921894135511381, Int.negSucc 51340575934215170438763, Int.negSucc 34725721833950615678311, Int.ofNat 73505324472966874625174, Int.negSucc 61615198532874371136691,
    Int.ofNat 26365833161059324280653, Int.ofNat 2397713011337382105949, Int.negSucc 13081272887490988163055, Int.ofNat 10993853641324254693834, Int.negSucc 5586633703483564394976, Int.ofNat 1923447926322099349033, Int.negSucc 451915159693352600759, Int.ofNat 71401738983282910606,
    Int.negSucc 6848373340450051736, Int.negSucc 417486448616356000, Int.ofNat 133651913349130484, Int.ofNat 134187187537378392, Int.ofNat 26422304365279874, Int.negSucc 21396810379905340, Int.negSucc 17235826077701712, Int.negSucc 2960171263946380,
    Int.ofNat 3498928759084497, Int.ofNat 3134369989283172, Int.ofNat 844487458427397, Int.negSucc 643449466925674, Int.negSucc 854361868082057, Int.negSucc 338875563103873, Int.ofNat 174892452602592, Int.ofNat 301718332476488,
    Int.ofNat 131712587573343, Int.negSucc 68413471160520, Int.negSucc 129115880632408, Int.negSucc 50058318774063, Int.ofNat 46689455823752, Int.ofNat 60969882080121, Int.ofNat 8234726287186, Int.negSucc 35112607392513,
    Int.negSucc 25928493388378, Int.ofNat 12002931709961, Int.ofNat 24848209761681, Int.negSucc 354049530452, Int.negSucc 19233805394583, Int.negSucc 2802188149500, Int.ofNat 14552980646662, Int.ofNat 1398040033330,
    Int.negSucc 11034665895156, Int.ofNat 1927093830676, Int.ofNat 7070550305261, Int.negSucc 4759155075823, Int.negSucc 1727687075349, Int.ofNat 3983233454645, Int.negSucc 1963770877281, Int.negSucc 473281367759,
    Int.ofNat 1288088524553, Int.negSucc 883386070784, Int.ofNat 263877209446, Int.ofNat 80256089015, Int.negSucc 155654663269, Int.ofNat 114717771435, Int.negSucc 60260276826, Int.ofNat 25482187041,
    Int.negSucc 9079383107, Int.ofNat 2801199901, Int.negSucc 757477921, Int.ofNat 181829149, Int.negSucc 38851638, Int.ofNat 7453589, Int.negSucc 1280514, Int.ofNat 198660,
    Int.negSucc 27595, Int.ofNat 3473, Int.negSucc 389, Int.ofNat 38, Int.negSucc 5, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 204576109357308709493772, Int.negSucc 396899304888605859990821, Int.ofNat 342189426607094148948509, Int.negSucc 222256338797611704787816, Int.ofNat 59908211981067686555992, Int.ofNat 77008092171279300182035, Int.negSucc 131265245543139250286088, Int.ofNat 103252952276646717301278,
    Int.negSucc 41024276541822716940504, Int.negSucc 6767290385505846686491, Int.ofNat 23167121797612726225399, Int.negSucc 18610978302942737081221, Int.ofNat 9197583531824980285976, Int.negSucc 3077472272247023923685, Int.ofNat 695687018548845519513, Int.negSucc 103643993561665536653,
    Int.ofNat 8800186787184116155, Int.ofNat 1022896543871442117, Int.negSucc 232341089278888981, Int.negSucc 240611061426720821, Int.negSucc 46533141946655997, Int.ofNat 38401999184437170, Int.ofNat 29903467248909089, Int.ofNat 4616981559194255,
    Int.negSucc 6119298458180676, Int.negSucc 5193596356688861, Int.negSucc 1357656730323261, Int.ofNat 1062536054131222, Int.ofNat 1391701604931522, Int.ofNat 571560877701595, Int.negSucc 257056682922098, Int.negSucc 506515755071899,
    Int.negSucc 235196325138987, Int.ofNat 111725953066584, Int.ofNat 207784756802435, Int.ofNat 88081932548580, Int.negSucc 59914236976914, Int.negSucc 103518852020898, Int.negSucc 29350341609927, Int.ofNat 57174416192445,
    Int.ofNat 52174690423012, Int.negSucc 17566458608083, Int.negSucc 45254148268337, Int.negSucc 1441753816078, Int.ofNat 33448869149843, Int.ofNat 6011163567001, Int.negSucc 24869343382971, Int.negSucc 3136182925488,
    Int.ofNat 18889370479776, Int.negSucc 2838497843398, Int.negSucc 12267360235519, Int.ofNat 7958343095344, Int.ofNat 3157811182781, Int.negSucc 6851053491297, Int.ofNat 3288381581950, Int.ofNat 878324068649,
    Int.negSucc 2228148105786, Int.ofNat 1505019848423, Int.negSucc 438758871802, Int.negSucc 145426859877, Int.ofNat 269628792247, Int.negSucc 196756303042, Int.ofNat 102967552895, Int.negSucc 43341938070,
    Int.ofNat 15419121426, Int.negSucc 4738138184, Int.ofNat 1280371062, Int.negSucc 306029600, Int.ofNat 65389215, Int.negSucc 12478539, Int.ofNat 2146071, Int.negSucc 330427,
    Int.ofNat 46060, Int.negSucc 5726, Int.ofNat 647, Int.negSucc 66, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 93801131952827582867298, Int.ofNat 169527206817100099122686, Int.negSucc 116330112136619105868139, Int.ofNat 37880391320564249836013, Int.ofNat 39730083385680619935355, Int.negSucc 84881952251246276511702, Int.ofNat 83501748877770078625229, Int.negSucc 49589316328415823381267,
    Int.ofNat 11505024866366174420645, Int.ofNat 10628797461263885438997, Int.negSucc 14722391630374853911248, Int.ofNat 9721233147808037511628, Int.negSucc 4156683681041129344330, Int.ofNat 1169791749052351687414, Int.negSucc 198040430819643006092, Int.ofNat 14965154221085077084,
    Int.ofNat 1256737408472397612, Int.negSucc 1137514887521623337, Int.ofNat 110270127282309614, Int.ofNat 165651289130226059, Int.ofNat 30349816176188047, Int.negSucc 26408933267346271, Int.negSucc 17857455260332321, Int.negSucc 1359361954154839,
    Int.ofNat 3796837163839031, Int.ofNat 2418081224963703, Int.ofNat 473605748047687, Int.negSucc 430645621352342, Int.negSucc 581384523010388, Int.negSucc 308071771002912, Int.ofNat 60662999126167, Int.ofNat 220231137094332,
    Int.ofNat 144595875561349, Int.negSucc 18674576808588, Int.negSucc 110379983140088, Int.negSucc 63037800872928, Int.ofNat 31133592824535, Int.ofNat 56329853351575, Int.ofNat 14282634632334, Int.negSucc 27095018976569,
    Int.negSucc 26175508796649, Int.ofNat 5711140771825, Int.ofNat 23081750022286, Int.ofNat 3829356084448, Int.negSucc 17341197738453, Int.negSucc 5673269531348, Int.ofNat 13251549637423, Int.ofNat 3565733710766,
    Int.negSucc 10573727689991, Int.ofNat 326327761990, Int.ofNat 7412407881331, Int.negSucc 3949002840031, Int.negSucc 2382071094363, Int.ofNat 3970503854063, Int.negSucc 1639740376034, Int.negSucc 700185860303,
    Int.ofNat 1326889848251, Int.negSucc 830391979903, Int.ofNat 209950740678, Int.ofNat 106429033433, Int.negSucc 161384103360, Int.ofNat 112833365136, Int.negSucc 57526421174, Int.ofNat 23825561671,
    Int.negSucc 8334685320, Int.ofNat 2532952143, Int.negSucc 674193005, Int.ofNat 159655798, Int.negSucc 33570987, Int.ofNat 6352666, Int.negSucc 1071574, Int.ofNat 163798,
    Int.negSucc 22225, Int.ofNat 2750, Int.negSucc 298, Int.ofNat 27, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.negSucc 65921325286480904736386, Int.ofNat 142881523224020365188957, Int.negSucc 161363945492047528039744, Int.ofNat 158471286757912961047981, Int.negSucc 120256426593559411073882, Int.ofNat 60696685915144386768724, Int.negSucc 7973954415166847164899, Int.negSucc 19004805369512481943276,
    Int.ofNat 21143173168805775973412, Int.negSucc 11640357343451599238415, Int.ofNat 2639271935222472570878, Int.ofNat 1377653961202604046699, Int.negSucc 1712599940251352183562, Int.ofNat 906177623681490680035, Int.negSucc 296490804907593442047, Int.ofNat 61094824168185577141,
    Int.negSucc 7524211378810307642, Int.ofNat 543357106405489806, Int.ofNat 80307025799215204, Int.negSucc 60757697033304512, Int.negSucc 11122303367934382, Int.ofNat 9773844293945969, Int.ofNat 2697942321200832, Int.negSucc 2398306223485698,
    Int.negSucc 789249735002747, Int.ofNat 969101789647886, Int.ofNat 548153398510205, Int.negSucc 315501892396621, Int.negSucc 406341051167277, Int.negSucc 16989510981973, Int.ofNat 202396688912715, Int.ofNat 104142983305213,
    Int.negSucc 43045506456510, Int.negSucc 76175075629756, Int.negSucc 29041411733273, Int.ofNat 29385047284990, Int.ofNat 39164960513331, Int.ofNat 63885937440, Int.negSucc 25477263833623, Int.negSucc 10647662964848,
    Int.ofNat 11019350607322, Int.ofNat 11006276875079, Int.negSucc 2751922148988, Int.negSucc 8359526400027, Int.negSucc 256936831360, Int.ofNat 5953662530399, Int.ofNat 429542933959, Int.negSucc 4268133789772,
    Int.ofNat 530861881255, Int.ofNat 2734362405666, Int.negSucc 1504418230882, Int.negSucc 901815023864, Int.ofNat 1416757073445, Int.negSucc 476089419679, Int.negSucc 344745429853, Int.ofNat 473788737963,
    Int.negSucc 235029696166, Int.ofNat 16481841607, Int.ofNat 63847628158, Int.negSucc 57470543428, Int.ofNat 30583432788, Int.negSucc 11413424526, Int.ofNat 3028408004, Int.negSucc 362236371,
    Int.negSucc 114480697, Int.ofNat 106301236, Int.negSucc 44292886, Int.ofNat 14678287, Int.negSucc 3848314, Int.ofNat 904407, Int.negSucc 178231, Int.ofNat 32591,
    Int.negSucc 5024, Int.ofNat 739, Int.negSucc 92, Int.ofNat 8, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 183415474169119709352311, Int.negSucc 359670478801623301183681, Int.ofNat 323256860753211999252673, Int.negSucc 236017021027191370935595, Int.ofNat 109038165715493788006574, Int.ofNat 9813959414838940075541, Int.negSucc 73764934749660535366471, Int.ofNat 74193844644133076441931,
    Int.negSucc 39777645327276031267953, Int.ofNat 6089445595810278906676, Int.ofNat 9737839652522755784158, Int.negSucc 10506066443785439578095, Int.ofNat 5908309628868023481548, Int.negSucc 2173635902340211682291, Int.ofNat 529996110897126635379, Int.negSucc 80436708430041060251,
    Int.ofNat 6093349337016708436, Int.ofNat 494406743966358743, Int.negSucc 223867949013688839, Int.negSucc 54049984971003620, Int.negSucc 4533719358547643, Int.ofNat 7664423877823217, Int.ofNat 10623141926580350, Int.ofNat 4939733600962533,
    Int.negSucc 1960258987022979, Int.negSucc 3692627389649515, Int.negSucc 1328005201833086, Int.ofNat 949237731595130, Int.ofNat 1184283195584033, Int.ofNat 275957587637732, Int.negSucc 387427635396005, Int.negSucc 384185750223102,
    Int.negSucc 48545017953291, Int.ofNat 163661701466937, Int.ofNat 124110494408193, Int.negSucc 772604219229, Int.negSucc 65901320624960, Int.negSucc 48952689214243, Int.ofNat 9356697192702, Int.ofNat 41202676180628,
    Int.ofNat 15318274364641, Int.negSucc 22753315635449, Int.negSucc 19382296580420, Int.ofNat 10473067753296, Int.ofNat 16183516916896, Int.negSucc 5349115745209, Int.negSucc 11860993975961, Int.ofNat 4469163857155,
    Int.ofNat 7661819898624, Int.negSucc 5051052704338, Int.negSucc 3317834104124, Int.ofNat 4760780153528, Int.negSucc 586393926895, Int.negSucc 2342476944781, Int.ofNat 1918254993643, Int.negSucc 272628192959,
    Int.negSucc 647239707265, Int.ofNat 631771135844, Int.negSucc 277865755818, Int.ofNat 15599211721, Int.ofNat 75048443052, Int.negSucc 69245088587, Int.ofNat 40227928124, Int.negSucc 18063421704,
    Int.ofNat 6749228387, Int.negSucc 2154646936, Int.ofNat 602346916, Int.negSucc 148156441, Int.ofNat 32549686, Int.negSucc 6365214, Int.ofNat 1122863, Int.negSucc 176834,
    Int.ofNat 25279, Int.negSucc 3213, Int.ofNat 371, Int.negSucc 40, Int.ofNat 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 179061128124577365122120, Int.ofNat 337297995527596509225196, Int.negSucc 268289181953272447006824, Int.ofNat 149562336272374453828605, Int.negSucc 11402607851622423252760, Int.negSucc 91912498799366395968655, Int.ofNat 122962054485397267930142, Int.negSucc 90208090785681135341455,
    Int.ofNat 35079844913881946051647, Int.ofNat 4758687350971223045395, Int.negSucc 18005858924154338703809, Int.ofNat 14329826046473279324045, Int.negSucc 6920334994940985041472, Int.ofNat 2207715745259641284723, Int.negSucc 446331457282755856813, Int.ofNat 49606497528457833011,
    Int.negSucc 1357687894273209045, Int.negSucc 1031113894662438652, Int.ofNat 229013781432151706, Int.ofNat 149509354223950613, Int.ofNat 14570558616044769, Int.negSucc 22379810047372532, Int.negSucc 18530893560017058, Int.negSucc 5292964204588746,
    Int.ofNat 3754080720147382, Int.ofNat 4881913482532388, Int.ofNat 1563480956195012, Int.negSucc 1209577055344519, Int.negSucc 1515280556085277, Int.negSucc 399122274914075, Int.ofNat 470116558288601, Int.ofNat 490290497634579,
    Int.ofNat 94521882841275, Int.negSucc 186939079439939, Int.negSucc 183007173121968, Int.negSucc 14132954737228, Int.ofNat 99371984360767, Int.ofNat 67674140188110, Int.negSucc 19493714840983, Int.negSucc 52993061109212,
    Int.negSucc 17428972821584, Int.ofNat 27732812924982, Int.ofNat 25401190615014, Int.negSucc 11478330146605, Int.negSucc 22219944651333, Int.ofNat 4974311428980, Int.ofNat 16854604781331, Int.negSucc 4365121604017,
    Int.negSucc 11467410097006, Int.ofNat 5953446260345, Int.ofNat 5651259429192, Int.negSucc 6471424589746, Int.ofNat 102412762309, Int.ofNat 3657373190330, Int.negSucc 2600297839447, Int.ofNat 143998772067,
    Int.ofNat 1058876477311, Int.negSucc 920161798447, Int.ofNat 366165827944, Int.ofNat 8429288729, Int.negSucc 123785613896, Int.ofNat 105387557607, Int.negSucc 59004777654, Int.ofNat 25972431635,
    Int.negSucc 9516050362, Int.ofNat 3001168864, Int.negSucc 825432745, Int.ofNat 201024749, Int.negSucc 43444671, Int.ofNat 8418399, Int.negSucc 1457227, Int.ofNat 227569,
    Int.negSucc 31740, Int.ofNat 4005, Int.negSucc 449, Int.ofNat 42, Int.negSucc 5, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 77292720526716013753590, Int.negSucc 135195397886735466346870, Int.ofNat 78201976236789305818661, Int.ofNat 5029365669989274976626, Int.negSucc 84601648641582196067667, Int.ofNat 124907236485620075443745, Int.negSucc 111548796337020153879729, Int.ofNat 62949254864065636583559,
    Int.negSucc 13324875175460294488528, Int.negSucc 14224885275394823766938, Int.ofNat 18704570839045604956452, Int.negSucc 12041233050284930913314, Int.ofNat 4994477566716416590440, Int.negSucc 1330813577629476391264, Int.ofNat 198544721213038112927, Int.negSucc 10537571831077153630,
    Int.negSucc 414635916925483404, Int.ofNat 788780163287551234, Int.negSucc 163882065797112476, Int.negSucc 196242277560389466, Int.negSucc 20661910109750202, Int.ofNat 31456561371358008, Int.ofNat 20241921736618136, Int.ofNat 3474914992393573,
    Int.negSucc 4290974589335313, Int.negSucc 4364890653248249, Int.negSucc 1271591491732185, Int.ofNat 1096030524812328, Int.ofNat 1333898367906064, Int.ofNat 380168080741493, Int.negSucc 392775350142371, Int.negSucc 458929672156733,
    Int.negSucc 101321273924950, Int.ofNat 168468255220132, Int.ofNat 160354834654382, Int.ofNat 22910392558056, Int.negSucc 74272184007249, Int.negSucc 69925565831119, Int.ofNat 3005563026553, Int.ofNat 51450427946098,
    Int.ofNat 24775730281265, Int.negSucc 25237567596725, Int.negSucc 27190846541793, Int.ofNat 9554502171753, Int.ofNat 21785511084356, Int.negSucc 3770259810163, Int.negSucc 15972559273410, Int.ofNat 3536987829941,
    Int.ofNat 10798994419822, Int.negSucc 5259247518667, Int.negSucc 5382370261148, Int.ofNat 5906871764515, Int.ofNat 15519989638, Int.negSucc 3392397085020, Int.ofNat 2353743129059, Int.negSucc 97421000863,
    Int.negSucc 979342104269, Int.ofNat 834006478789, Int.negSucc 325254607985, Int.negSucc 12128774873, Int.ofNat 113620521362, Int.negSucc 94999933155, Int.ofNat 52797191494, Int.negSucc 23018233016,
    Int.ofNat 8388201897, Int.negSucc 2620493682, Int.ofNat 716733526, Int.negSucc 172675075, Int.ofNat 37082214, Int.negSucc 7090170, Int.ofNat 1218450, Int.negSucc 186907,
    Int.ofNat 25871, Int.negSucc 3182, Int.ofNat 351, Int.negSucc 36, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 21960550136930597704792, Int.negSucc 51621467942191427837161, Int.ofNat 71246315343153464336421, Int.negSucc 92298436955350482155490, Int.ofNat 100321664251019066711125, Int.negSucc 85849775251553813206520, Int.ofNat 52779337056915293598142, Int.negSucc 16489753744889784322440,
    Int.negSucc 7850245129402402747690, Int.ofNat 15500509311758006745144, Int.negSucc 12074385611859561246819, Int.ofNat 5936066709356564815452, Int.negSucc 1855183376896463398192, Int.ofNat 296581326490656066368, Int.ofNat 4501725876365550313, Int.negSucc 4962308772596277199,
    Int.negSucc 1056425692889801373, Int.negSucc 558716459821014285, Int.ofNat 123818966435735512, Int.ofNat 195912626173441570, Int.ofNat 25145462807650891, Int.negSucc 33121770908914266, Int.negSucc 17364368806540331, Int.negSucc 629857563978830,
    Int.ofNat 3784637295547821, Int.ofNat 2650659560238226, Int.ofNat 635445017032942, Int.negSucc 645870051465948, Int.negSucc 819384159798820, Int.negSucc 270793197529966, Int.ofNat 229202287734145, Int.ofNat 289919266801688,
    Int.ofNat 84838144005442, Int.negSucc 99177776165624, Int.negSucc 119040306708430, Int.negSucc 15736047948518, Int.ofNat 60173392281006, Int.ofNat 41918608375090, Int.negSucc 10234496753235, Int.negSucc 30774041488402,
    Int.negSucc 11702982056595, Int.ofNat 15412585181023, Int.ofNat 16048830630279, Int.negSucc 6022256436710, Int.negSucc 13879134774680, Int.ofNat 2489689237903, Int.ofNat 10513503173931, Int.negSucc 2421813991618,
    Int.negSucc 7143827408545, Int.ofNat 3579926322280, Int.ofNat 3466080231847, Int.negSucc 3907670381665, Int.ofNat 86721636324, Int.ofNat 2139352355248, Int.negSucc 1523586722193, Int.ofNat 100728020933,
    Int.ofNat 591461446713, Int.negSucc 515259277538, Int.ofNat 205142847301, Int.ofNat 2903443454, Int.negSucc 66209651292, Int.ofNat 56164384321, Int.negSucc 31120673666, Int.ofNat 13542649022,
    Int.negSucc 4891303503, Int.ofNat 1519716452, Int.negSucc 410521825, Int.ofNat 98097829, Int.negSucc 20722175, Int.ofNat 3918879, Int.negSucc 658500, Int.ofNat 99629,
    Int.negSucc 13351, Int.ofNat 1615, Int.negSucc 172, Int.ofNat 14, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1
]
]

private def st_LHA_bx0_p1 : List (List Int) := [
  [
    Int.negSucc 52283576215104455631689, Int.ofNat 101992117121461091584421, Int.negSucc 92339443094930511116686, Int.ofNat 72645729539597906561866, Int.negSucc 44217334111189948853552, Int.ofNat 14404796584866844064557, Int.ofNat 7511018294914974840302, Int.negSucc 16565774042389091809266,
    Int.ofNat 14762917543820636671706, Int.negSucc 8304845902879569898096, Int.ofNat 2686986954275612920601, Int.ofNat 26764423305837972259, Int.negSucc 550773217119854382620, Int.ofNat 297531848414484769501, Int.negSucc 69125508220574426575, Int.ofNat 1169300773287856748,
    Int.ofNat 1222847381805593469, Int.ofNat 803067889142514304, Int.negSucc 16945661938533711, Int.negSucc 170440268882462039, Int.negSucc 32930185517488828, Int.ofNat 26956129892417502, Int.ofNat 12638211306495441, Int.negSucc 1757161609858348,
    Int.negSucc 2643184331925087, Int.negSucc 614092968443939, Int.ofNat 23162777497730, Int.ofNat 99101334746838, Int.ofNat 187444505228446, Int.ofNat 159234727465617, Int.negSucc 12408533750677, Int.negSucc 120410682050928,
    Int.negSucc 63330188753433, Int.ofNat 25523248298407, Int.ofNat 47654532287420, Int.ofNat 23846587319373, Int.negSucc 13462332530727, Int.negSucc 29089966436479, Int.negSucc 6386823262358, Int.ofNat 17911868386815,
    Int.ofNat 11391072273680, Int.negSucc 7627369726513, Int.negSucc 9768631412342, Int.ofNat 2382213361556, Int.ofNat 7032876637409, Int.negSucc 801939026969, Int.negSucc 4877400373387, Int.ofNat 980794414225,
    Int.ofNat 3138860845640, Int.negSucc 1613699782858, Int.negSucc 1352307944612, Int.ofNat 1655052825442, Int.negSucc 188139209479, Int.negSucc 747193942625, Int.ofNat 603741722292, Int.negSucc 107314407234,
    Int.negSucc 163224183456, Int.ofNat 165169736124, Int.negSucc 74853138603, Int.ofNat 8820996094, Int.ofNat 14166947717, Int.negSucc 13627214664, Int.ofNat 7785225849, Int.negSucc 3345642918,
    Int.ofNat 1192605361, Int.negSucc 356874604, Int.ofNat 93367724, Int.negSucc 21040525, Int.ofNat 4219956, Int.negSucc 729471, Int.ofNat 112942, Int.negSucc 14689,
    Int.ofNat 1710, Int.negSucc 154, Int.ofNat 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.ofNat 28411839754860302122049, Int.negSucc 51298691421838165322060, Int.ofNat 34729033740267075998738, Int.negSucc 9542839814894596374016, Int.negSucc 16402572032964678215702, Int.ofNat 32617909692470592551699, Int.negSucc 33447091960184074082827, Int.ofNat 22358737512705703067587,
    Int.negSucc 8456738435826844585955, Int.negSucc 829369795638756394724, Int.ofNat 3794574058807379296414, Int.negSucc 2958641048385138850211, Int.ofNat 1343745103396489636880, Int.negSucc 366670604556772523778, Int.ofNat 45355789343551418272, Int.ofNat 1003400996541588332,
    Int.ofNat 1257213018816812705, Int.negSucc 720311229142715808, Int.negSucc 249821679141120099, Int.ofNat 99251062843313922, Int.ofNat 47778417841184708, Int.negSucc 12775205606752844, Int.negSucc 8079338103295419, Int.ofNat 2400220340563210,
    Int.ofNat 1342186713428865, Int.negSucc 973031172761211, Int.negSucc 466044856286118, Int.ofNat 409390550217448, Int.ofNat 305870757463884, Int.negSucc 83852243284150, Int.negSucc 172697395548673, Int.negSucc 38816547772476,
    Int.ofNat 67506410439919, Int.ofNat 44475669696303, Int.negSucc 12899517096396, Int.negSucc 18707586126695, Int.negSucc 3975481158971, Int.ofNat 1275865199950, Int.ofNat 4839672934355, Int.ofNat 3910235072398,
    Int.negSucc 2685797214626, Int.negSucc 3569696432881, Int.ofNat 1346675247499, Int.ofNat 2242914955755, Int.negSucc 862069862533, Int.negSucc 1201594129359, Int.ofNat 699730680142, Int.ofNat 461280441852,
    Int.negSucc 513527538810, Int.ofNat 43441283909, Int.ofNat 136687025547, Int.negSucc 112546896979, Int.ofNat 119405725790, Int.negSucc 107412412010, Int.ofNat 18099164291, Int.ofNat 74109812123,
    Int.negSucc 96308268433, Int.ofNat 58773996925, Int.negSucc 12439009594, Int.negSucc 12959381829, Int.ofNat 17787531995, Int.negSucc 12799119966, Int.ofNat 6945779675, Int.negSucc 3036030059,
    Int.ofNat 1135920238, Int.negSucc 364432301, Int.ofNat 103605772, Int.negSucc 25842222, Int.ofNat 5798199, Int.negSucc 1152100, Int.ofNat 207581, Int.negSucc 33147,
    Int.ofNat 4823, Int.negSucc 619, Int.ofNat 70, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 914278838530316570694, Int.negSucc 5156873813257791638988, Int.ofNat 14470897285270457450181, Int.negSucc 26686343578701181400885, Int.ofNat 35692486556266564347271, Int.negSucc 35574737497435481848406, Int.ofNat 25580413013585334579317, Int.negSucc 11197072323856620806322,
    Int.negSucc 303661760611885393747, Int.ofNat 5264371114857497211675, Int.negSucc 4939037765034877238759, Int.ofNat 2705685857610046556892, Int.negSucc 946114066803275482441, Int.ofNat 190706855862383659855, Int.negSucc 16548387301258057388, Int.ofNat 3926658692769233165,
    Int.negSucc 2510297915584627719, Int.negSucc 272081998691452775, Int.ofNat 408714607944372228, Int.ofNat 54153384444682633, Int.negSucc 52126611665609177, Int.negSucc 9061447527157302, Int.ofNat 3492613020231539, Int.negSucc 1074983691848241,
    Int.negSucc 43808735455828, Int.ofNat 1698425161268886, Int.ofNat 597558682165079, Int.negSucc 709348052981616, Int.negSucc 594260669225191, Int.ofNat 81728691097519, Int.ofNat 300777522712643, Int.ofNat 102107936847273,
    Int.negSucc 76837543508391, Int.negSucc 91168414449442, Int.negSucc 14034117132972, Int.ofNat 44287905115133, Int.ofNat 28313474661562, Int.negSucc 12486550532162, Int.negSucc 18729052097850, Int.negSucc 1257203741883,
    Int.ofNat 8414029218078, Int.ofNat 4731308998227, Int.negSucc 2596643074339, Int.negSucc 4266719767062, Int.ofNat 386417099130, Int.ofNat 2980436030288, Int.ofNat 2644276379, Int.negSucc 1838003663042,
    Int.ofNat 182502229437, Int.ofNat 930799286525, Int.negSucc 248207942324, Int.negSucc 394328500455, Int.ofNat 184229847762, Int.ofNat 192940540692, Int.negSucc 210466353102, Int.ofNat 13396201614,
    Int.ofNat 112825765634, Int.negSucc 103747904245, Int.ofNat 40330594936, Int.ofNat 6129986386, Int.negSucc 20373560074, Int.ofNat 16951171946, Int.negSucc 9549679091, Int.ofNat 4279749492,
    Int.negSucc 1590261792, Int.ofNat 509877802, Int.negSucc 141784170, Int.ofNat 34929140, Int.negSucc 7593068, Int.ofNat 1479438, Int.negSucc 255893, Int.ofNat 39892,
    Int.negSucc 5514, Int.ofNat 687, Int.negSucc 76, Int.ofNat 6, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 10420390552500548074396, Int.ofNat 21334743716669581530606, Int.negSucc 22411165224996022022960, Int.ofNat 22760969301834194645165, Int.negSucc 20555008164714119788048, Int.ofNat 14888802447734091898239, Int.negSucc 7090495715497896182657, Int.ofNat 132864478784233389745,
    Int.ofNat 3597036611890476860434, Int.negSucc 3938229585934113924785, Int.ofNat 2511582092739800279248, Int.negSucc 1043126968566829672376, Int.ofNat 262433645056450297865, Int.negSucc 32849937076347397253, Int.ofNat 7401078871157126223, Int.negSucc 5850316296911406148,
    Int.ofNat 466374430780318168, Int.ofNat 1104926725139944709, Int.negSucc 130044121194897150, Int.negSucc 199373032071511205, Int.ofNat 11653925143358315, Int.ofNat 29397884340820635, Int.ofNat 3555729820538827, Int.negSucc 1075798767529419,
    Int.negSucc 1200888993482154, Int.negSucc 1704619442416384, Int.negSucc 466945551340846, Int.ofNat 808672895097579, Int.ofNat 649780328680922, Int.negSucc 88075533712562, Int.negSucc 363993736660669, Int.negSucc 136745954145110,
    Int.ofNat 110296039099390, Int.ofNat 114305454589563, Int.ofNat 7984806027765, Int.negSucc 44243223198166, Int.negSucc 33260757319405, Int.ofNat 1354315338908, Int.ofNat 23633293695367, Int.ofNat 12004574154687,
    Int.negSucc 10970204739225, Int.negSucc 11632294130231, Int.ofNat 3873355318078, Int.ofNat 8209514417918, Int.negSucc 1353654168315, Int.negSucc 5319047834242, Int.ofNat 1045699889781, Int.ofNat 3207061234305,
    Int.negSucc 1366847770199, Int.negSucc 1433572032811, Int.ofNat 1313964620498, Int.ofNat 116661732818, Int.negSucc 658051286488, Int.ofNat 301075519671, Int.ofNat 80785157735, Int.negSucc 145712497812,
    Int.ofNat 53024187123, Int.ofNat 15122951002, Int.negSucc 24445204196, Int.ofNat 10195449701, Int.ofNat 1201262789, Int.negSucc 4269596420, Int.ofNat 3350055250, Int.negSucc 1734927582,
    Int.ofNat 714127531, Int.negSucc 241544842, Int.ofNat 70451425, Int.negSucc 17704590, Int.ofNat 3935729, Int.negSucc 766454, Int.ofNat 133487, Int.negSucc 20436,
    Int.ofNat 2811, Int.negSucc 339, Int.ofNat 35, Int.negSucc 4, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 5702022199605513670378, Int.negSucc 10613787160307936650399, Int.ofNat 8225010098980576225711, Int.negSucc 4487662687712498187857, Int.ofNat 346047353468491010694, Int.ofNat 2795592575479630043997, Int.negSucc 3954857992933780545214, Int.ofNat 3247520116680894394303,
    Int.negSucc 1686441067757900859880, Int.ofNat 352107922484907025518, Int.ofNat 269454468772503764982, Int.negSucc 317282305154348247615, Int.ofNat 158613248711606577848, Int.negSucc 37027273615875862467, Int.negSucc 1283555973459288733, Int.ofNat 1068625405284640312,
    Int.ofNat 1670554732809397800, Int.negSucc 633807035658740682, Int.negSucc 314899597302134920, Int.ofNat 159713086647333046, Int.ofNat 59576827273530644, Int.negSucc 27370011319508054, Int.negSucc 12804728754373281, Int.ofNat 1424546759733114,
    Int.ofNat 2310768110706026, Int.ofNat 1408224413004078, Int.ofNat 275652565028300, Int.negSucc 719705391430371, Int.negSucc 603660059463447, Int.ofNat 93370846482731, Int.ofNat 356579606063750, Int.ofNat 130355813688698,
    Int.negSucc 111010790289722, Int.negSucc 131128090123358, Int.negSucc 7272960122503, Int.ofNat 71687279747054, Int.ofNat 35634904471434, Int.negSucc 23579205995911, Int.negSucc 28809768662940, Int.negSucc 490174657233,
    Int.ofNat 16468466425443, Int.ofNat 8248800124975, Int.negSucc 8011381183116, Int.negSucc 8647662460255, Int.ofNat 4091262350727, Int.ofNat 6754644066884, Int.negSucc 3040401349177, Int.negSucc 4354419763476,
    Int.ofNat 3080724193330, Int.ofNat 1768692083357, Int.negSucc 2666630002805, Int.ofNat 390476050734, Int.ofNat 1184366525738, Int.negSucc 967401033265, Int.ofNat 144404161521, Int.ofNat 291761466620,
    Int.negSucc 276103253305, Int.ofNat 114550723086, Int.negSucc 4034405148, Int.negSucc 29535694986, Int.ofNat 25214005064, Int.negSucc 13473638081, Int.ofNat 5603040842, Int.negSucc 1904507803,
    Int.ofNat 556120416, Int.negSucc 139317203, Int.ofNat 30999644, Int.negSucc 6031425, Int.ofNat 1067720, Int.negSucc 167312, Int.ofNat 24678, Int.negSucc 3255,
    Int.ofNat 421, Int.negSucc 49, Int.ofNat 4, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 124027151172414140073, Int.negSucc 1028986180358350716002, Int.ofNat 3236975228175062942812, Int.negSucc 6136014067943039164360, Int.ofNat 8169434948552760769140, Int.negSucc 7843949033099390250932, Int.ofNat 5083486024410251759889, Int.negSucc 1442441655023936432525,
    Int.negSucc 1192628560067386039440, Int.ofNat 2030125364155835117614, Int.negSucc 1579619632387196076102, Int.ofNat 796615656673579002168, Int.negSucc 265231511717060392997, Int.ofNat 53773020965826804577, Int.negSucc 7454084388331926762, Int.ofNat 3073422494717171130,
    Int.negSucc 1109422964497299110, Int.negSucc 386823683045823030, Int.ofNat 339397149474329037, Int.ofNat 38718440014218089, Int.negSucc 79664917146768179, Int.negSucc 2752399487794899, Int.ofNat 15953426387138819, Int.ofNat 1707197311512084,
    Int.negSucc 2465846311988827, Int.negSucc 1281092810337900, Int.negSucc 190979392305243, Int.ofNat 514701755240530, Int.ofNat 509502772785196, Int.negSucc 17321499855257, Int.negSucc 322250464756455, Int.negSucc 148733099315047,
    Int.ofNat 105342928219135, Int.ofNat 127528390617789, Int.ofNat 15475232357363, Int.negSucc 58423221688769, Int.negSucc 47721318786032, Int.ofNat 8890145007953, Int.ofNat 37967968165960, Int.ofNat 11470543322468,
    Int.negSucc 21043940425366, Int.negSucc 14737275956212, Int.ofNat 9854774000080, Int.ofNat 12151933275774, Int.negSucc 4985470815612, Int.negSucc 8758057605481, Int.ofNat 3841747555988, Int.ofNat 5546586980908,
    Int.negSucc 4039554532195, Int.negSucc 2242978338398, Int.ofNat 3607968363641, Int.negSucc 630536118269, Int.negSucc 1628933106424, Int.ofNat 1437497454858, Int.negSucc 271423183220, Int.negSucc 421018634350,
    Int.ofNat 441635350305, Int.negSucc 204166009742, Int.ofNat 20320174836, Int.ofNat 46298057589, Int.negSucc 44998174746, Int.ofNat 26506934736, Int.negSucc 11951665800, Int.ofNat 4472187092,
    Int.negSucc 1428188771, Int.ofNat 399361430, Int.negSucc 98394418, Int.ofNat 21664201, Int.negSucc 4259911, Int.ofNat 755853, Int.negSucc 120371, Int.ofNat 17373,
    Int.negSucc 2251, Int.ofNat 262, Int.negSucc 29, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 1805764390823957810612, Int.ofNat 3991673486657877987492, Int.negSucc 5024805061305029635093, Int.ofNat 6173850944765498556518, Int.negSucc 6400477489283010815456, Int.ofNat 4900800430399992376850, Int.negSucc 2027838484783315583613, Int.negSucc 811316090773484378888,
    Int.ofNat 2323232140104176991329, Int.negSucc 2299628094068106139900, Int.ofNat 1469816751201545907582, Int.negSucc 655617305247350054803, Int.ofNat 204140770481582555276, Int.negSucc 45784804578250606109, Int.ofNat 9917437716056626804, Int.negSucc 2195577930688715955,
    Int.negSucc 492679020425524512, Int.ofNat 569035751811286550, Int.ofNat 26314229950851083, Int.negSucc 141081447183345490, Int.ofNat 14673079078642862, Int.ofNat 28106630252396795, Int.negSucc 5534495417812269, Int.negSucc 5326919418222578,
    Int.ofNat 767899423503689, Int.ofNat 1194823814806451, Int.ofNat 398832533316765, Int.negSucc 231571527606049, Int.negSucc 437094365150007, Int.negSucc 103413162994347, Int.ofNat 220801476023047, Int.ofNat 179961244297232,
    Int.negSucc 43443913371126, Int.negSucc 131540627727965, Int.negSucc 32474260719467, Int.ofNat 59937732411456, Int.ofNat 41878113091829, Int.negSucc 12290654330619, Int.negSucc 28608422082029, Int.negSucc 8251438247742,
    Int.ofNat 14985496960407, Int.ofNat 13111213342331, Int.negSucc 6794711306060, Int.negSucc 11897960694704, Int.ofNat 3435979409211, Int.ofNat 9219290060228, Int.negSucc 3046930589698, Int.negSucc 6261123580681,
    Int.ofNat 3811809391899, Int.ofNat 2865462999305, Int.negSucc 3821972775069, Int.ofNat 394835900354, Int.ofNat 1913489663621, Int.negSucc 1534203586817, Int.ofNat 215776354344, Int.ofNat 508788231787,
    Int.negSucc 495526189923, Int.ofNat 218698778824, Int.negSucc 14386344299, Int.negSucc 55990106706, Int.ofNat 52269902586, Int.negSucc 30281605757, Int.ofNat 13613251547, Int.negSucc 5064489096,
    Int.ofNat 1618140637, Int.negSucc 450478742, Int.ofNat 110958117, Int.negSucc 24274375, Int.ofNat 4757480, Int.negSucc 834616, Int.ofNat 131846, Int.negSucc 18671,
    Int.ofNat 2380, Int.negSucc 273, Int.ofNat 25, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 873811634652165171727, Int.negSucc 1830768449172471323441, Int.ofNat 2041307140661094730230, Int.negSucc 2176386511243925067056, Int.ofNat 1862098071012353395614, Int.negSucc 887580995257466137403, Int.negSucc 445713266376690767675, Int.ofNat 1477890913921193548542,
    Int.negSucc 1754475204140826808530, Int.ofNat 1371582521048450270536, Int.negSucc 772651536735015466471, Int.ofNat 319619514495099917248, Int.negSucc 98574726729822103419, Int.ofNat 24349562525904698696, Int.negSucc 4884602017611312564, Int.negSucc 198860483479201801,
    Int.ofNat 747173197178197388, Int.negSucc 23450757338914730, Int.negSucc 222591023552404194, Int.ofNat 45555570924957484, Int.ofNat 49046010537082812, Int.negSucc 16626956406304745, Int.negSucc 9087501912464675, Int.ofNat 3898933938310471,
    Int.ofNat 1935802555505871, Int.negSucc 562691826529028, Int.negSucc 716727434304219, Int.negSucc 160572360892895, Int.ofNat 341514924123664, Int.ofNat 270573355385115, Int.negSucc 106954841561406, Int.negSucc 204710438330967,
    Int.negSucc 29953754997902, Int.ofNat 102467728612111, Int.ofNat 74573136094175, Int.negSucc 26093020562245, Int.negSucc 63224704588993, Int.negSucc 11078512502926, Int.ofNat 35981506478065, Int.ofNat 20722617513211,
    Int.negSucc 14758813157241, Int.negSucc 18323491674435, Int.ofNat 3960602360316, Int.ofNat 13525020092683, Int.negSucc 510329901276, Int.negSucc 9692828021034, Int.ofNat 798972722251, Int.ofNat 6738219597579,
    Int.negSucc 2408810376415, Int.negSucc 3585184202302, Int.ofNat 3292137616452, Int.ofNat 252307023807, Int.negSucc 2000827878629, Int.ofNat 1281143348597, Int.negSucc 12438370036, Int.negSucc 546586277596,
    Int.ofNat 445507104989, Int.negSucc 168323290883, Int.negSucc 7627176839, Int.ofNat 58377681190, Int.negSucc 47841989591, Int.ofNat 26234545858, Int.negSucc 11306837808, Int.ofNat 4081232718,
    Int.negSucc 1264858880, Int.ofNat 343501789, Int.negSucc 82326878, Int.ofNat 17588203, Int.negSucc 3353275, Int.ofNat 573989, Int.negSucc 87982, Int.ofNat 12128,
    Int.negSucc 1495, Int.ofNat 163, Int.negSucc 19, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LHA_bx0_p2 : List (List Int) := [
  [
    Int.ofNat 197687931638793371949, Int.negSucc 433424725464766052898, Int.ofNat 544570555438643657138, Int.negSucc 720364539214828698644, Int.ofNat 932457879709588870056, Int.negSucc 1105792366125164402595, Int.ofNat 1135674786957906300466, Int.negSucc 968798078024615313948,
    Int.ofNat 665407386500470123742, Int.negSucc 358311626048011591718, Int.ofNat 148202447192161264163, Int.negSucc 47720815046706347288, Int.ofNat 13306132357415876667, Int.negSucc 3170147873160543048, Int.negSucc 247673808362622364, Int.ofNat 714325535071957443,
    Int.negSucc 35974643668323080, Int.negSucc 260613067420161013, Int.ofNat 78402226102192771, Int.ofNat 62798082263355365, Int.negSucc 34812255988796227, Int.negSucc 11071523018036922, Int.ofNat 10489749140450085, Int.ofNat 1904908021132369,
    Int.negSucc 2768700160385202, Int.negSucc 763973797700986, Int.ofNat 751464389839970, Int.ofNat 566599405737902, Int.negSucc 147674727795138, Int.negSucc 394036253964820, Int.negSucc 75099243742786, Int.ofNat 210265537946665,
    Int.ofNat 123591722329930, Int.negSucc 66671592135684, Int.negSucc 90021365122624, Int.negSucc 8766182528704, Int.ofNat 42514062429695, Int.ofNat 30035032293286, Int.negSucc 11347654624540, Int.negSucc 26430055023479,
    Int.negSucc 2102779114592, Int.ofNat 17907095489429, Int.ofNat 5511796068637, Int.negSucc 11696795593384, Int.negSucc 4775055683578, Int.ofNat 8341931962069, Int.ofNat 2502417661904, Int.negSucc 6364709115731,
    Int.ofNat 271686398550, Int.ofNat 4079680592347, Int.negSucc 2245240044195, Int.negSucc 1052318204361, Int.ofNat 1900130457853, Int.negSucc 823656255609, Int.negSucc 247337498694, Int.ofNat 534917587143,
    Int.negSucc 334981600688, Int.ofNat 87948042068, Int.ofNat 34118412534, Int.negSucc 54469378157, Int.ofNat 37239488580, Int.negSucc 18332286758, Int.ofNat 7302207253, Int.negSucc 2449409504,
    Int.ofNat 711763335, Int.negSucc 180933804, Int.ofNat 40756563, Int.negSucc 8148663, Int.ofNat 1456942, Int.negSucc 232252, Int.ofNat 33190, Int.negSucc 4221,
    Int.ofNat 477, Int.negSucc 50, Int.ofNat 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 524096020958457219144, Int.ofNat 1105108191891669752788, Int.negSucc 1261216865415953383772, Int.ofNat 1439266828478057412612, Int.negSucc 1481628113920693624775, Int.ofNat 1250863024575738538524, Int.negSucc 773797442579976564166, Int.ofNat 251051264589189863526,
    Int.ofNat 101407850564848261612, Int.negSucc 212727351549825937666, Int.ofNat 165375022115568039508, Int.negSucc 81643081287447950535, Int.ofNat 27795768417825174551, Int.negSucc 7157945858531014140, Int.ofNat 1660173778377063097, Int.negSucc 101477826239917418,
    Int.negSucc 275591696048246864, Int.ofNat 85090216984674394, Int.ofNat 75295494873295397, Int.negSucc 45247055510452044, Int.negSucc 11692725259795668, Int.ofNat 15444768149279207, Int.negSucc 154402572238167, Int.negSucc 4591189451885175,
    Int.ofNat 719702865805078, Int.ofNat 1665889311189403, Int.negSucc 150413615781166, Int.negSucc 817005289710294, Int.negSucc 163415308094553, Int.ofNat 391433550153320, Int.ofNat 242287677258309, Int.negSucc 124225144713434,
    Int.negSucc 195233083657198, Int.negSucc 6947339407881, Int.ofNat 112120572568070, Int.ofNat 44395057523904, Int.negSucc 45455382149046, Int.negSucc 40002100905992, Int.ofNat 8394823207339, Int.ofNat 26016152444382,
    Int.ofNat 6395957587300, Int.negSucc 14803205860189, Int.negSucc 9576951759768, Int.ofNat 8579724938067, Int.ofNat 8201492200712, Int.negSucc 6087170336309, Int.negSucc 5344823856872, Int.ofNat 5308972113634,
    Int.ofNat 1940037035413, Int.negSucc 4187540610065, Int.ofNat 965822506803, Int.ofNat 1759314033119, Int.negSucc 1635532460480, Int.ofNat 315377993810, Int.ofNat 469678928233, Int.negSucc 482234597017,
    Int.ofNat 210059920454, Int.negSucc 10549527932, Int.negSucc 53819664276, Int.ofNat 47137316215, Int.negSucc 25531147936, Int.ofNat 10601121553, Int.negSucc 3572135698, Int.ofNat 1010311857,
    Int.negSucc 240330989, Int.ofNat 48211115, Int.negSucc 7882300, Int.ofNat 981053, Int.negSucc 62721, Int.negSucc 8613, Int.ofNat 4138, Int.negSucc 929,
    Int.ofNat 156, Int.negSucc 22, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 350795278107306444223, Int.negSucc 741346783472900448941, Int.ofNat 849138916482285760081, Int.negSucc 958153217135199076279, Int.ofNat 933145376426196646613, Int.negSucc 673308303464580835587, Int.ofNat 240171271289821680983, Int.ofNat 163395099987743545034,
    Int.negSucc 362525370970446428577, Int.ofNat 342176778891171912917, Int.negSucc 214957534010916189039, Int.ofNat 96700937318020049125, Int.negSucc 31614408565541145740, Int.ofNat 7490729102964513620, Int.negSucc 1083705520857380567, Int.negSucc 134460139140050136,
    Int.ofNat 83427145571004224, Int.ofNat 78342538778204192, Int.negSucc 53372643623898743, Int.negSucc 15338952724881166, Int.ofNat 19729915957557146, Int.negSucc 135582205413306, Int.negSucc 5321026776925316, Int.ofNat 1754904713874039,
    Int.ofNat 1384147473020393, Int.negSucc 1174391781804421, Int.negSucc 656131077599532, Int.ofNat 600564829154406, Int.ofNat 515458157134547, Int.negSucc 216798549128991, Int.negSucc 371738107554674, Int.negSucc 3782802408558,
    Int.ofNat 204685047670303, Int.ofNat 90867889538448, Int.negSucc 74806482195121, Int.negSucc 91877933612234, Int.ofNat 4329092469636, Int.ofNat 59877320943839, Int.ofNat 20345100905083, Int.negSucc 29418036129583,
    Int.negSucc 22098152109232, Int.ofNat 11519302492977, Int.ofNat 17001063223386, Int.negSucc 4183451677342, Int.negSucc 11836807411801, Int.ofNat 2666018780763, Int.ofNat 7731205839742, Int.negSucc 3383553772363,
    Int.negSucc 3890240725434, Int.ofNat 3719326067697, Int.ofNat 337015765725, Int.negSucc 2183916257653, Int.ofNat 1236693286506, Int.ofNat 132432777566, Int.negSucc 601786155261, Int.ofNat 398052569540,
    Int.negSucc 99905831281, Int.negSucc 44405939981, Int.ofNat 62600442151, Int.negSucc 38080319067, Int.ofNat 16066977341, Int.negSucc 5019848639, Int.ofNat 1130295163, Int.negSucc 129742399,
    Int.negSucc 27087795, Int.ofNat 22440106, Int.negSucc 8379765, Int.ofNat 2335655, Int.negSucc 533574, Int.ofNat 104283, Int.negSucc 17695, Int.ofNat 2639,
    Int.negSucc 348, Int.ofNat 39, Int.negSucc 5, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.negSucc 98361276180591087349, Int.ofNat 216048185438968910928, Int.negSucc 268554357869693401968, Int.ofNat 319151529581775565076, Int.negSucc 296543882703531362935, Int.ofNat 153026056516579153113, Int.ofNat 66884072263044945298, Int.negSucc 247858334329453864274,
    Int.ofNat 303874907220776505375, Int.negSucc 244169040536446905427, Int.ofNat 142091496177289338554, Int.negSucc 61149175164559599104, Int.ofNat 19272394295561156958, Int.negSucc 4227649589879310070, Int.ofNat 502577547971754196, Int.negSucc 5218913679355349,
    Int.ofNat 62000095044639536, Int.negSucc 48278744811181056, Int.negSucc 13751555013660612, Int.ofNat 22580051968206297, Int.negSucc 311574311194220, Int.negSucc 6675954540353291, Int.ofNat 1908399104654005, Int.ofNat 1162804003876050,
    Int.negSucc 1415198797665327, Int.ofNat 29188933578147, Int.ofNat 962206338601128, Int.negSucc 31742148238045, Int.negSucc 637280549673168, Int.negSucc 130082754963978, Int.ofNat 365144601606807, Int.ofNat 193759087805274,
    Int.negSucc 150659533065028, Int.negSucc 156821893413804, Int.ofNat 21729147514848, Int.ofNat 88042093126296, Int.ofNat 28725724409389, Int.negSucc 35155686852784, Int.negSucc 34705360733642, Int.ofNat 7916755347170,
    Int.ofNat 26198190521263, Int.ofNat 1970880750895, Int.negSucc 17476915525607, Int.negSucc 3590377349111, Int.ofNat 11852938310226, Int.ofNat 1939214223355, Int.negSucc 8335902167322, Int.ofNat 746387613583,
    Int.ofNat 5075554066855, Int.negSucc 2682894462935, Int.negSucc 1467569901087, Int.ofNat 2259275217177, Int.negSucc 747585580736, Int.negSucc 472117538200, Int.ofNat 630203356890, Int.negSucc 293322376339,
    Int.ofNat 15566801986, Int.ofNat 74145708303, Int.negSucc 60620092999, Int.ofNat 29039853780, Int.negSucc 9438643098, Int.ofNat 1874695769, Int.ofNat 40903358, Int.negSucc 221017998,
    Int.ofNat 115116091, Int.negSucc 40545839, Int.ofNat 11414497, Int.negSucc 2703058, Int.ofNat 553650, Int.negSucc 99223, Int.ofNat 15709, Int.negSucc 2205,
    Int.ofNat 272, Int.negSucc 31, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 38652573295922322661, Int.ofNat 70909712712884276058, Int.negSucc 53209150960899968856, Int.ofNat 35357883486086609905, Int.negSucc 40123412573772918195, Int.ofNat 80352890149276291314, Int.negSucc 136889772690976934579, Int.ofNat 170415581046105096704,
    Int.negSucc 157912322135962926599, Int.ofNat 111139527723977605843, Int.negSucc 59758712967099301523, Int.ofNat 24339587255819724243, Int.negSucc 7311282725800680854, Int.ofNat 1528667218921313218, Int.negSucc 223122482956184243, Int.ofNat 66814441834344949,
    Int.negSucc 32555500616009493, Int.negSucc 12858448204916434, Int.ofNat 20098023070573358, Int.negSucc 483093700401245, Int.negSucc 6952516063064461, Int.ofNat 1928431892568333, Int.ofNat 1091644890342045, Int.negSucc 1182603763100863,
    Int.ofNat 521981444720875, Int.ofNat 721190422613421, Int.negSucc 667600277402532, Int.negSucc 540969407498622, Int.ofNat 426722867422588, Int.ofNat 433186054528069, Int.negSucc 161704432162056, Int.negSucc 313626097600316,
    Int.negSucc 1410656414977, Int.ofNat 188429702804495, Int.ofNat 59695986564517, Int.negSucc 88803171373707, Int.negSucc 59811979358023, Int.ofNat 28359612932038, Int.ofNat 41998021773424, Int.negSucc 388589892281,
    Int.negSucc 25362364078376, Int.negSucc 8477854255433, Int.ofNat 14909194339286, Int.ofNat 8740039123089, Int.negSucc 9774767746494, Int.negSucc 5881765184207, Int.ofNat 7480251951827, Int.ofNat 2044046032130,
    Int.negSucc 5424554810843, Int.ofNat 1224071681946, Int.ofNat 2322200509255, Int.negSucc 1994674493203, Int.ofNat 216648415099, Int.ofNat 687030772057, Int.negSucc 570516737514, Int.ofNat 179858156120,
    Int.ofNat 43858061548, Int.negSucc 83203083312, Int.ofNat 51955514290, Int.negSucc 20506257062, Int.ofNat 5194398956, Int.negSucc 385031289, Int.negSucc 394693393, Int.ofNat 264083913,
    Int.negSucc 105114478, Int.ofNat 32395881, Int.negSucc 8288300, Int.ofNat 1821232, Int.negSucc 348913, Int.ofNat 58953, Int.negSucc 8828, Int.ofNat 1174,
    Int.negSucc 141, Int.ofNat 13, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 62927995269009887345, Int.negSucc 124710714290412139968, Int.ofNat 121238644165116062954, Int.negSucc 116177118988313422719, Int.ofNat 111006888176561984799, Int.negSucc 105139607548474043082, Int.ofNat 94657194510341908436, Int.negSucc 76311022232708390959,
    Int.ofNat 52328532744516851163, Int.negSucc 29431404118107872183, Int.ofNat 13219264409278444400, Int.negSucc 4625905165810568591, Int.ofNat 1226174881410150803, Int.negSucc 251606248182234286, Int.ofNat 62140863907369583, Int.negSucc 20010825790516515,
    Int.negSucc 10859134619237870, Int.ofNat 15784858196378646, Int.negSucc 247815934823680, Int.negSucc 6648785064966237, Int.ofNat 1853692574953084, Int.ofNat 1123739544428111, Int.negSucc 782036501387833, Int.ofNat 677284398718082,
    Int.ofNat 128533825482233, Int.negSucc 943565322737233, Int.negSucc 3111621803512, Int.ofNat 788272073017355, Int.ofNat 60909790208844, Int.negSucc 537745663692073, Int.negSucc 134382471060986, Int.ofNat 296789663592847,
    Int.ofNat 163394909029021, Int.negSucc 119406348552018, Int.negSucc 141125660896725, Int.ofNat 19714498784241, Int.ofNat 93628898525259, Int.ofNat 19761702754798, Int.negSucc 49783412766466, Int.negSucc 26514018850984,
    Int.ofNat 22179816951338, Int.ofNat 21547482367602, Int.negSucc 9326478524182, Int.negSucc 15038181439639, Int.ofNat 5251711924390, Int.ofNat 9591327302572, Int.negSucc 4924749932863, Int.negSucc 4731804994743,
    Int.ofNat 4757541737028, Int.ofNat 464109779651, Int.negSucc 2766380337996, Int.ofNat 1448599822549, Int.ofNat 282822502560, Int.negSucc 777446182388, Int.ofNat 448698490165, Int.negSucc 70471211978,
    Int.negSucc 80885444048, Int.ofNat 79275206246, Int.negSucc 39953651958, Int.ofNat 13191501331, Int.negSucc 2423149106, Int.negSucc 229395431, Int.ofNat 405654638, Int.negSucc 198530217,
    Int.ofNat 68542540, Int.negSucc 18995106, Int.ofNat 4445540, Int.negSucc 897720, Int.ofNat 158785, Int.negSucc 24765, Int.ofNat 3425, Int.negSucc 423,
    Int.ofNat 45, Int.negSucc 7, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 39726509169301884890, Int.ofNat 79282373850996760723, Int.negSucc 78570936750880911507, Int.ofNat 76213050650828300764, Int.negSucc 69880541879410647939, Int.ofNat 57588510631880283292, Int.negSucc 40254554693050785419, Int.ofNat 22216186099749019239,
    Int.negSucc 8459076590326844002, Int.ofNat 1164644572257907658, Int.ofNat 1021388833780784464, Int.negSucc 875565868779427255, Int.ofNat 354006075103117172, Int.negSucc 81197763224378618, Int.ofNat 11307354598375890, Int.negSucc 9899306056743268,
    Int.ofNat 9615466629411936, Int.ofNat 299718599106033, Int.negSucc 5585488527848855, Int.ofNat 2024050229933794, Int.ofNat 1112012403819652, Int.negSucc 811010609111886, Int.ofNat 662053745264153, Int.negSucc 312487481354940,
    Int.negSucc 879858491833833, Int.ofNat 601667470843800, Int.ofNat 721102548881632, Int.negSucc 491677186521729, Int.negSucc 564005927578829, Int.ofNat 293555069384229, Int.ofNat 421790721112358, Int.negSucc 112888206615443,
    Int.negSucc 274757959617710, Int.negSucc 5106555796109, Int.ofNat 145851105652322, Int.ofNat 52096925211467, Int.negSucc 59858003836598, Int.negSucc 53122147897898, Int.ofNat 16406714746756, Int.ofNat 38408806131106,
    Int.negSucc 88186049179, Int.negSucc 24629189419630, Int.negSucc 3420434679892, Int.ofNat 15857686314601, Int.ofNat 2006947679260, Int.negSucc 10625321772708, Int.ofNat 922124977208, Int.ofNat 6367160719977,
    Int.negSucc 3137104239033, Int.negSucc 2002056464653, Int.ofNat 2726624346055, Int.negSucc 733808114749, Int.negSucc 679797164808, Int.ofNat 748094832858, Int.negSucc 293616996067, Int.negSucc 21584178162,
    Int.ofNat 98543323092, Int.negSucc 67228142323, Int.ofNat 27820028275, Int.negSucc 7271073225, Int.ofNat 667368134, Int.ofNat 475392373, Int.negSucc 328880010, Int.ofNat 129854339,
    Int.negSucc 38923765, Int.ofNat 9596204, Int.negSucc 2005115, Int.ofNat 361571, Int.negSucc 56614, Int.ofNat 7726, Int.negSucc 920, Int.ofNat 93,
    Int.negSucc 11, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 15449868019977973955, Int.negSucc 30498808912717245077, Int.ofNat 29278713020274523382, Int.negSucc 26974836126423577079, Int.ofNat 22980824647608722285, Int.negSucc 17021299372422796343, Int.ofNat 10001926677871115589, Int.negSucc 3808031436722956808,
    Int.negSucc 13842388079875958, Int.ofNat 1320179115618186630, Int.negSucc 1128253243544857765, Int.ofNat 567233134173597797, Int.negSucc 192196101150572619, Int.ofNat 47042406722408213, Int.negSucc 12661166057453797, Int.ofNat 4963545970095385,
    Int.ofNat 1512615737545767, Int.negSucc 4344667443594365, Int.ofNat 1642700748559729, Int.ofNat 1170004777099025, Int.negSucc 1158411948675502, Int.ofNat 672945210468749, Int.negSucc 316344530420570, Int.negSucc 819176488263601,
    Int.ofNat 970924027156859, Int.ofNat 475777743504214, Int.negSucc 925820694512775, Int.negSucc 262102347869928, Int.ofNat 675607652776989, Int.ofNat 210455322238464, Int.negSucc 431429253276287, Int.negSucc 197248266727412,
    Int.ofNat 237256167411603, Int.ofNat 160794874631189, Int.negSucc 104133280958365, Int.negSucc 109534021028110, Int.ofNat 29374170252989, Int.ofNat 65122966553995, Int.ofNat 3191978235852, Int.negSucc 35844323142888,
    Int.negSucc 12495811999981, Int.ofNat 19776856920403, Int.ofNat 11892291513100, Int.negSucc 12270556848688, Int.negSucc 8000657042230, Int.ofNat 9065905542853, Int.ofNat 3210441659452, Int.negSucc 6635626825827,
    Int.ofNat 916148161218, Int.ofNat 3100668909788, Int.negSucc 2205883018584, Int.negSucc 24437229980, Int.ofNat 910152778945, Int.negSucc 615272200102, Int.ofNat 133647320661, Int.ofNat 86546289529,
    Int.negSucc 98259453931, Int.ofNat 51463875665, Int.negSucc 16997754274, Int.ofNat 3066478393, Int.ofNat 348802260, Int.negSucc 529148332, Int.ofNat 249401860, Int.negSucc 82442227,
    Int.ofNat 21768542, Int.negSucc 4793288, Int.ofNat 900334, Int.negSucc 145255, Int.ofNat 20179, Int.negSucc 2397, Int.ofNat 237, Int.negSucc 21,
    Int.ofNat 0, Int.negSucc 1, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LHA_bx0_p3 : List (List Int) := [
  [
    Int.negSucc 3583234376138740333, Int.ofNat 6717643006797472265, Int.negSucc 5443609163056859452, Int.ofNat 3653588248715826026, Int.negSucc 1937288382019794165, Int.ofNat 874685284876045354, Int.negSucc 616516450705598061, Int.ofNat 809676850296013700,
    Int.negSucc 960479478134817783, Int.ofNat 836188883109923326, Int.negSucc 530905949143271849, Int.ofNat 245036820031410373, Int.negSucc 79981412425218762, Int.ofNat 17201618066849720, Int.negSucc 2580533665938243, Int.ofNat 2180131440977047,
    Int.negSucc 2673539882944931, Int.ofNat 670855760695630, Int.ofNat 1442085411677160, Int.negSucc 1446063177250773, Int.ofNat 515129872131958, Int.ofNat 132720892959724, Int.negSucc 879001090174547, Int.ofNat 973076027259187,
    Int.ofNat 352323839787090, Int.negSucc 1145994029533461, Int.ofNat 71230677658635, Int.ofNat 874784519375431, Int.negSucc 176220509579294, Int.negSucc 585593730544773, Int.ofNat 108934088036553, Int.ofNat 383615410957416,
    Int.negSucc 17141093355896, Int.negSucc 243089616308094, Int.negSucc 37148158644581, Int.ofNat 139789954177401, Int.ofNat 51760411053936, Int.negSucc 69363603243652, Int.negSucc 44698680155863, Int.ofNat 29143436476768,
    Int.ofNat 31880601475444, Int.negSucc 10946780349103, Int.negSucc 20959612701021, Int.ofNat 5220344273720, Int.ofNat 13152988817344, Int.negSucc 4898589496429, Int.negSucc 6923642550261, Int.ofNat 5246577881570,
    Int.ofNat 1524370225506, Int.negSucc 3467962786400, Int.ofNat 1291769615270, Int.ofNat 670486569064, Int.negSucc 942169489663, Int.ofNat 412317784810, Int.ofNat 4998250304, Int.negSucc 118888288066,
    Int.ofNat 84516343802, Int.negSucc 34619629998, Int.ofNat 8642976800, Int.negSucc 463521859, Int.negSucc 753604831, Int.ofNat 462214362, Int.negSucc 173683066, Int.ofNat 50453618,
    Int.negSucc 12111847, Int.ofNat 2486010, Int.negSucc 443725, Int.ofNat 69898, Int.negSucc 9825, Int.ofNat 1243, Int.negSucc 145, Int.ofNat 13,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.ofNat 446312008917712477, Int.negSucc 673986955549297472, Int.ofNat 65191927956153221, Int.ofNat 702848748609135903, Int.negSucc 1181000336276467840, Int.ofNat 996108623461745068, Int.negSucc 228606310422522203, Int.negSucc 611754316916734633,
    Int.ofNat 1033344262612987251, Int.negSucc 941523916437757646, Int.ofNat 589776162037642116, Int.negSucc 266197429488403617, Int.ofNat 86706789649009387, Int.negSucc 20617343171046774, Int.ofNat 4268522916948009, Int.negSucc 1006356300584199,
    Int.negSucc 551343837665771, Int.ofNat 1499863334381367, Int.negSucc 1106190276349861, Int.ofNat 21885826334454, Int.ofNat 716014062700727, Int.negSucc 939651531433089, Int.ofNat 600526351320055, Int.ofNat 474458744509408,
    Int.negSucc 1144349664249020, Int.ofNat 203526197905214, Int.ofNat 936731070268874, Int.negSucc 482128153424411, Int.negSucc 574896066690276, Int.ofNat 447000405859522, Int.ofNat 343609970178614, Int.negSucc 295236756595449,
    Int.negSucc 232791765115949, Int.ofNat 146396978309427, Int.ofNat 166209008718950, Int.negSucc 48595906655943, Int.negSucc 110104485664667, Int.ofNat 2543246053989, Int.ofNat 65418470593939, Int.ofNat 11295244953182,
    Int.negSucc 36546834990318, Int.negSucc 11161764603111, Int.ofNat 21123957433438, Int.ofNat 6772234304424, Int.negSucc 13513995641495, Int.negSucc 1642931962888, Int.ofNat 8498960886538, Int.negSucc 2320678292874,
    Int.negSucc 3437975511431, Int.ofNat 2985262689708, Int.negSucc 221048681306, Int.negSucc 1074027929196, Int.ofNat 791093297935, Int.negSucc 187386414282, Int.negSucc 101795354417, Int.ofNat 121265627152,
    Int.negSucc 62451358435, Int.ofNat 19756617933, Int.negSucc 2947479489, Int.negSucc 767667602, Int.ofNat 755424008, Int.negSucc 329067756, Int.ofNat 104934772, Int.negSucc 27180752,
    Int.ofNat 5998679, Int.negSucc 1157598, Int.ofNat 199911, Int.negSucc 31482, Int.ofNat 4600, Int.negSucc 636, Int.ofNat 81, Int.negSucc 11,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.negSucc 206638671715407717, Int.ofNat 408050298263402550, Int.negSucc 394963378973966596, Int.ofNat 374857633129918734, Int.negSucc 338568979350263163, Int.ofNat 273971981303993757, Int.negSucc 183713977259209673, Int.ofNat 90553852961747921,
    Int.negSucc 21828103536563035, Int.negSucc 10770860308786557, Int.ofNat 15635189299178916, Int.negSucc 9358100033958147, Int.ofNat 3513937110605403, Int.negSucc 1034925524067741, Int.ofNat 659064222082351, Int.negSucc 864815814310129,
    Int.ofNat 860925527117004, Int.negSucc 214649488163077, Int.negSucc 640428050204397, Int.ofNat 964025093379505, Int.negSucc 668591127529522, Int.negSucc 1590221350486, Int.ofNat 721384136790755, Int.negSucc 927834677745688,
    Int.ofNat 71271798178529, Int.ofNat 937586100830078, Int.negSucc 587572548694446, Int.negSucc 525859656357625, Int.ofNat 652733352720052, Int.ofNat 206441333443159, Int.negSucc 509216255155472, Int.negSucc 81177512281167,
    Int.ofNat 327728952629583, Int.ofNat 59101488034057, Int.negSucc 180487875403474, Int.negSucc 57526219192759, Int.ofNat 87277736903108, Int.ofNat 49213086295458, Int.negSucc 38951006023709, Int.negSucc 36214997815631,
    Int.ofNat 17851697173187, Int.ofNat 24219952456255, Int.negSucc 10287779782849, Int.negSucc 14920582472814, Int.ofNat 8372984022245, Int.ofNat 7332988414931, Int.negSucc 7292730863938, Int.negSucc 1104343043096,
    Int.ofNat 4288582930061, Int.negSucc 1825870253370, Int.negSucc 738587488963, Int.ofNat 1166469878128, Int.negSucc 515422158942, Int.negSucc 9050852460, Int.ofNat 147793464809, Int.negSucc 100854156052,
    Int.ofNat 39131798772, Int.negSucc 8524846014, Int.negSucc 179491653, Int.ofNat 1088308834, Int.negSucc 564142511, Int.ofNat 194527077, Int.negSucc 52484697, Int.ofNat 11746761,
    Int.negSucc 2235726, Int.ofNat 368115, Int.negSucc 52871, Int.ofNat 6659, Int.negSucc 740, Int.ofNat 71, Int.negSucc 7, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 178611906147837150, Int.negSucc 409324152116998159, Int.ofNat 554333387977175792, Int.negSucc 720323705966383953, Int.ofNat 756403218877081243, Int.negSucc 543706341845048597, Int.ofNat 137933487455305994, Int.ofNat 249511768046679482,
    Int.negSucc 432173730235892355, Int.ofNat 391244561688645986, Int.negSucc 243213059629183901, Int.ofNat 109265007637683930, Int.negSucc 35593602801629681, Int.ofNat 8400795188741053, Int.negSucc 1440157548016687, Int.negSucc 48122177998527,
    Int.ofNat 534837730516779, Int.negSucc 778959527882739, Int.ofNat 585513184320160, Int.negSucc 30169727098032, Int.negSucc 541329203734454, Int.ofNat 786654408851348, Int.negSucc 490495503326090, Int.negSucc 261391905533615,
    Int.ofNat 874250378339328, Int.negSucc 482235470364999, Int.negSucc 525802426956921, Int.ofNat 712938132888541, Int.ofNat 104937127587874, Int.negSucc 595174654212310, Int.ofNat 94235801824246, Int.ofNat 406885938439363,
    Int.negSucc 118691017970046, Int.negSucc 254045068483838, Int.ofNat 76951415848995, Int.ofNat 150298465443497, Int.negSucc 32988879387821, Int.negSucc 86138464959739, Int.ofNat 6964256604819, Int.ofNat 49152650181812,
    Int.ofNat 2732145433131, Int.negSucc 29002076742183, Int.negSucc 3101500201714, Int.ofNat 18054561368610, Int.negSucc 367592791046, Int.negSucc 10694322855906, Int.ofNat 3732525466128, Int.ofNat 4086033418345,
    Int.negSucc 3830562171993, Int.ofNat 318182880210, Int.ofNat 1336000648090, Int.negSucc 960975839845, Int.ofNat 203103759535, Int.ofNat 138510657151, Int.negSucc 146254541647, Int.ofNat 69828732143,
    Int.negSucc 19417715301, Int.ofNat 1718691950, Int.ofNat 1389250763, Int.negSucc 924752336, Int.ofNat 349131013, Int.negSucc 98055863, Int.ofNat 21903887, Int.negSucc 3902362,
    Int.ofNat 523037, Int.negSucc 37178, Int.negSucc 5244, Int.ofNat 2825, Int.negSucc 726, Int.ofNat 140, Int.negSucc 25, Int.ofNat 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 24426300994211246, Int.ofNat 64449446053946927, Int.negSucc 107720862364261988, Int.ofNat 156314828128296984, Int.negSucc 164090973675010697, Int.ofNat 96922024393148819, Int.ofNat 23818390280385983, Int.negSucc 130814415068586315,
    Int.ofNat 169465474198243590, Int.negSucc 140080722705704361, Int.ofNat 83010136345608303, Int.negSucc 36025049311336576, Int.ofNat 11179997923890486, Int.negSucc 2185097015045476, Int.negSucc 72355947324785, Int.ofNat 396174479492590,
    Int.negSucc 227938701432716, Int.negSucc 117787500529238, Int.ofNat 498387577988813, Int.negSucc 634873512125975, Int.ofNat 428665711563834, Int.ofNat 59672208512459, Int.negSucc 564454902017456, Int.ofNat 676447552439377,
    Int.negSucc 176287084113592, Int.negSucc 575141839172161, Int.ofNat 652800660618000, Int.ofNat 104868914939146, Int.negSucc 608272239190326, Int.ofNat 196656235535346, Int.ofNat 392518476494106, Int.negSucc 266771081708983,
    Int.negSucc 229931735712475, Int.ofNat 219241766245466, Int.ofNat 140637022041218, Int.negSucc 142358723037019, Int.negSucc 90072072280986, Int.ofNat 78369292976057, Int.ofNat 57187640693652, Int.negSucc 39141219499041,
    Int.negSucc 34906256394323, Int.ofNat 20375006024043, Int.ofNat 19963286753236, Int.negSucc 13201901264085, Int.negSucc 9267821104720, Int.ofNat 9791840292797, Int.ofNat 1382103292030, Int.negSucc 5448276178987,
    Int.ofNat 2169510900896, Int.ofNat 1020405027440, Int.negSucc 1429378191971, Int.ofNat 567089717510, Int.ofNat 55305697719, Int.negSucc 187149689507, Int.ofNat 113611253214, Int.negSucc 38638327827,
    Int.ofNat 6259654032, Int.ofNat 1376389955, Int.negSucc 1433454264, Int.ofNat 615892985, Int.negSucc 187789646, Int.ofNat 45027393, Int.negSucc 8669541, Int.ofNat 1303851,
    Int.negSucc 128358, Int.negSucc 2263, Int.ofNat 4946, Int.negSucc 1518, Int.ofNat 329, Int.negSucc 60, Int.ofNat 7, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 49133769503379530, Int.ofNat 114667046875603542, Int.negSucc 160174211093319623, Int.ofNat 212444027955079282, Int.negSucc 225322357089243335, Int.ofNat 162625222661114619, Int.negSucc 41105576543219105, Int.negSucc 75312262199722517,
    Int.ofNat 130254751134084496, Int.negSucc 117897749008732992, Int.ofNat 73326525910270902, Int.negSucc 32961705522605654, Int.ofNat 10731561845970079, Int.negSucc 2433883485325722, Int.ofNat 235565806352977, Int.ofNat 286555778442665,
    Int.negSucc 427590311482387, Int.ofNat 404769233602908, Int.negSucc 221836689265251, Int.negSucc 129293490962163, Int.ofNat 434322169692916, Int.negSucc 537469157853522, Int.ofNat 292911045188622, Int.ofNat 210353553084489,
    Int.negSucc 585511636632872, Int.ofNat 446972861944606, Int.ofNat 206583080069897, Int.negSucc 595153300099906, Int.ofNat 196546040258988, Int.ofNat 371196691909472, Int.negSucc 338158515803388, Int.negSucc 155315629100378,
    Int.ofNat 306501106535440, Int.ofNat 60341078776046, Int.negSucc 220816004029608, Int.negSucc 34241212590590, Int.ofNat 138688778861815, Int.ofNat 25287100932086, Int.negSucc 79628145898686, Int.negSucc 16960779825412,
    Int.ofNat 44398410336974, Int.ofNat 8468721009186, Int.negSucc 25489164961606, Int.negSucc 979982510763, Int.ofNat 14266555797258, Int.negSucc 4067138277852, Int.negSucc 5545174188014, Int.ofNat 4554753675623,
    Int.negSucc 56383157592, Int.negSucc 1738261141940, Int.ofNat 1081624868423, Int.negSucc 145661201750, Int.negSucc 202832651745, Int.ofNat 169090639816, Int.negSucc 69191414235, Int.ofNat 15236040087,
    Int.ofNat 520677133, Int.negSucc 2027887590, Int.ofNat 1019428177, Int.negSucc 341598031, Int.ofNat 90243599, Int.negSucc 20122787, Int.ofNat 4022660, Int.negSucc 770882,
    Int.ofNat 151976, Int.negSucc 31739, Int.ofNat 6787, Int.negSucc 1405, Int.ofNat 268, Int.negSucc 48, Int.ofNat 5, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 22683188493465841, Int.negSucc 58764172500451747, Int.ofNat 95974952519215477, Int.negSucc 138353481378057916, Int.ofNat 147679749769898833, Int.negSucc 95022237185244942, Int.negSucc 3414202126763530, Int.ofNat 93232073512303767,
    Int.negSucc 128977035945773355, Int.ofNat 109173193923592303, Int.negSucc 65509993547103200, Int.ofNat 28621237633798278, Int.negSucc 8937903631059584, Int.ofNat 1803641618718144, Int.negSucc 102826568857038, Int.negSucc 98908377979039,
    Int.negSucc 55405954386815, Int.ofNat 231836870064575, Int.negSucc 366878159305389, Int.ofNat 364043778321870, Int.negSucc 162610381123155, Int.negSucc 133987400668977, Int.ofNat 421993681956936, Int.negSucc 431581910027985,
    Int.ofNat 109006913303540, Int.ofNat 343596930037922, Int.negSucc 509275067918017, Int.ofNat 94292472699435, Int.ofNat 392527826348818, Int.negSucc 338193561155641, Int.negSucc 116479270253901, Int.ofNat 336360821092306,
    Int.negSucc 34443707988337, Int.negSucc 244169874206428, Int.ofNat 59932315817544, Int.ofNat 155509061042448, Int.negSucc 42105281281819, Int.negSucc 92734375143642, Int.ofNat 24942581420868, Int.ofNat 53077358780468,
    Int.negSucc 16470423442640, Int.negSucc 29054528819722, Int.ofNat 13440517434774, Int.ofNat 13608765293521, Int.negSucc 11303695209325, Int.negSucc 2975157520065, Int.ofNat 6818472915816, Int.negSucc 2061913802072,
    Int.negSucc 1633046176139, Int.ofNat 1694240381108, Int.negSucc 505426507145, Int.negSucc 163585124456, Int.ofNat 230845931780, Int.negSucc 113864141252, Int.ofNat 30876967796, Int.negSucc 1880142491,
    Int.negSucc 2633850426, Int.ofNat 1592960251, Int.negSucc 577245813, Int.ofNat 160811225, Int.negSucc 37815550, Int.ofNat 8199245, Int.negSucc 1809568, Int.ofNat 435962,
    Int.negSucc 112078, Int.ofNat 28468, Int.negSucc 6735, Int.ofNat 1440, Int.negSucc 278, Int.ofNat 45, Int.negSucc 8, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.ofNat 10590735518270404, Int.negSucc 23057836946001812, Int.ofNat 28221417680850276, Int.negSucc 34186345252664474, Int.ofNat 35634461677892770, Int.negSucc 28247187937179822, Int.ofNat 13444945179491925, Int.ofNat 1644140775130433,
    Int.negSucc 10274716334212933, Int.ofNat 10996034231240007, Int.negSucc 7345476617851294, Int.ofNat 3402721914377627, Int.negSucc 1077828720242238, Int.ofNat 134045471036298, Int.ofNat 158334403338234, Int.negSucc 235101280202983,
    Int.ofNat 238174957189499, Int.negSucc 139315753503771, Int.ofNat 1854404010792, Int.ofNat 193034449038583, Int.negSucc 314270061874902, Int.ofNat 296863743007618, Int.negSucc 112629795679434, Int.negSucc 197332326300304,
    Int.ofNat 383625898818274, Int.negSucc 295175914622385, Int.negSucc 81274475030971, Int.ofNat 406866129777573, Int.negSucc 266712254452788, Int.negSucc 155313321284261, Int.ofNat 336351588079721, Int.negSucc 75974812047890,
    Int.negSucc 237743735340486, Int.ofNat 146165695125719, Int.ofNat 131852721421823, Int.negSucc 121712954274363, Int.negSucc 68191227008801, Int.ofNat 79652130386410, Int.ofNat 35492879128656, Int.negSucc 48815772755260,
    Int.negSucc 17203724854518, Int.ofNat 30353263998207, Int.ofNat 4986001113377, Int.negSucc 18242275879765, Int.ofNat 2958766668269, Int.ofNat 8013606406229, Int.negSucc 4949298454486, Int.negSucc 839420911545,
    Int.ofNat 2291001162968, Int.negSucc 1048082395579, Int.negSucc 32884800663, Int.ofNat 287475302307, Int.negSucc 174262017300, Int.ofNat 55948782860, Int.negSucc 6956837745, Int.negSucc 3076572895,
    Int.ofNat 2397190297, Int.negSucc 945482790, Int.ofNat 273791375, Int.negSucc 63655608, Int.ofNat 12388311, Int.negSucc 2050933, Int.ofNat 288163, Int.negSucc 32237,
    Int.ofNat 1770, Int.ofNat 478, Int.negSucc 239, Int.ofNat 68, Int.negSucc 18, Int.ofNat 2, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LHA_bx0_p4 : List (List Int) := [
  [
    Int.negSucc 11291924332250687, Int.ofNat 29548843962181805, Int.negSucc 48894815238296962, Int.ofNat 70983898232038811, Int.negSucc 76031867356383533, Int.ofNat 49052347120000817, Int.ofNat 1649982178987336, Int.negSucc 47980881190172947,
    Int.ofNat 66464655567625903, Int.negSucc 56272897183232117, Int.ofNat 33772401151484006, Int.negSucc 14748681753578172, Int.ofNat 4625716364926741, Int.negSucc 974973599574572, Int.ofNat 135636846021827, Int.negSucc 56069055191118,
    Int.ofNat 132213205123752, Int.negSucc 200667369155525, Int.ofNat 206135551374460, Int.negSucc 150611613571814, Int.negSucc 1246994519109, Int.ofNat 163375240928090, Int.negSucc 274784301890617, Int.ofNat 237197743546966,
    Int.negSucc 17193170344039, Int.negSucc 232724179697500, Int.ofNat 327755880598336, Int.negSucc 118721306375416, Int.negSucc 229929981739779, Int.ofNat 306499681265974, Int.negSucc 34448838070137, Int.negSucc 237733547393689,
    Int.ofNat 180727251343319, Int.ofNat 103012763548888, Int.negSucc 184300468756963, Int.negSucc 21660194643772, Int.ofNat 131292492630274, Int.negSucc 5871174667517, Int.negSucc 79863125884966, Int.ofNat 11193508382674,
    Int.ofNat 44888343560585, Int.negSucc 12278004235829, Int.negSucc 22429474370704, Int.ofNat 12147504419738, Int.ofNat 7195881257767, Int.negSucc 8422938726898, Int.ofNat 851630355084, Int.ofNat 2713616093874,
    Int.negSucc 1767389684607, Int.ofNat 223931345781, Int.ofNat 322393341652, Int.negSucc 249368463625, Int.ofNat 92870392911, Int.negSucc 16117392766, Int.negSucc 2958704988, Int.ofNat 3407572186,
    Int.negSucc 1486661353, Int.ofNat 457908035, Int.negSucc 110517556, Int.ofNat 20860831, Int.negSucc 2414953, Int.negSucc 295761, Int.ofNat 328780, Int.negSucc 145181,
    Int.ofNat 48876, Int.negSucc 13860, Int.ofNat 3414, Int.negSucc 745, Int.ofNat 142, Int.negSucc 26, Int.ofNat 2, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.negSucc 533234619413961, Int.negSucc 934988648955090, Int.ofNat 6525806783188214, Int.negSucc 12913245825407358, Int.ofNat 14476302332760742, Int.negSucc 7057762881062161, Int.negSucc 6668137208476618, Int.ofNat 18579785512179039,
    Int.negSucc 22212493676492096, Int.ofNat 17837046596706324, Int.negSucc 10446583767269801, Int.ofNat 4556399609871725, Int.negSucc 1515872629657384, Int.ofNat 434808610634022, Int.negSucc 183464919556955, Int.ofNat 115046207009890,
    Int.negSucc 74515574766792, Int.negSucc 2029970393039, Int.ofNat 89070706918581, Int.negSucc 156660840954978, Int.ofNat 188582233696109, Int.negSucc 119459278652610, Int.negSucc 5161683275565, Int.ofNat 160860752739094,
    Int.negSucc 243104458043496, Int.ofNat 146364512484798, Int.ofNat 59135055960979, Int.negSucc 254041373353740, Int.ofNat 219227139503333, Int.ofNat 60343212623388, Int.negSucc 244172780196259, Int.ofNat 146165497528455,
    Int.ofNat 103019639619458, Int.negSucc 207805672813617, Int.ofNat 14501045112923, Int.ofNat 166826389792837, Int.negSucc 54150555529532, Int.negSucc 102964767771973, Int.ofNat 49861251797581, Int.ofNat 53541263941922,
    Int.negSucc 35980782305949, Int.negSucc 22185607678540, Int.ofNat 23596212140344, Int.ofNat 3803509262293, Int.negSucc 12001845517444, Int.ofNat 3502659283705, Int.ofNat 2798050842004, Int.negSucc 2622878833672,
    Int.ofNat 631136298225, Int.ofNat 316854839086, Int.negSucc 335803015627, Int.ofNat 143363997083, Int.negSucc 30676321051, Int.negSucc 1886134353, Int.ofNat 4577249747, Int.negSucc 2207268592,
    Int.ofNat 717605259, Int.negSucc 182117920, Int.ofNat 37582525, Int.negSucc 5905001, Int.ofNat 345844, Int.ofNat 250326, Int.negSucc 155979, Int.ofNat 61533,
    Int.negSucc 19634, Int.ofNat 5362, Int.negSucc 1284, Int.ofNat 270, Int.negSucc 53, Int.ofNat 7, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.ofNat 4238402403641066, Int.negSucc 11051467654019838, Int.ofNat 18160660498979750, Int.negSucc 26301273988001957, Int.ofNat 28148363158013534, Int.negSucc 18229064050599467, Int.negSucc 450815096051178, Int.ofNat 17514760521348491,
    Int.negSucc 24361883070438440, Int.ofNat 20642525883934708, Int.negSucc 12402026971948003, Int.ofNat 5426985940939572, Int.negSucc 1724119801645508, Int.ofNat 406202167640614, Int.negSucc 103316700680569, Int.ofNat 92949932909293,
    Int.negSucc 100582072295661, Int.ofNat 118328982055019, Int.negSucc 76890991907970, Int.ofNat 21923055534421, Int.ofNat 59752385645456, Int.negSucc 141173357208067, Int.ofNat 145827376151953, Int.negSucc 104070665494705,
    Int.negSucc 37121578543882, Int.ofNat 166161677628510, Int.negSucc 180494556960601, Int.ofNat 76964568177342, Int.ofNat 140631034046345, Int.negSucc 220808323478070, Int.ofNat 59938062064274, Int.ofNat 131843276141380,
    Int.negSucc 184302456815476, Int.ofNat 14505078118240, Int.ofNat 179316465387022, Int.negSucc 86393909609024, Int.negSucc 116020493060297, Int.ofNat 86897337867229, Int.ofNat 56053266607288, Int.negSucc 61441675543713,
    Int.negSucc 17588268137694, Int.ofNat 35673506889379, Int.negSucc 2008394550963, Int.negSucc 15171379573941, Int.ofNat 6969665091139, Int.ofNat 2429980216187, Int.negSucc 3542433415149, Int.ofNat 1192330234131,
    Int.ofNat 253450442414, Int.negSucc 427311298643, Int.ofNat 208032068790, Int.negSucc 51974530619, Int.ofNat 638319509, Int.ofNat 5885978008, Int.negSucc 3165037331, Int.ofNat 1076180717,
    Int.negSucc 277529112, Int.ofNat 57564521, Int.negSucc 10149711, Int.ofNat 1970019, Int.negSucc 674985, Int.ofNat 325925, Int.negSucc 146539, Int.ofNat 55850,
    Int.negSucc 18135, Int.ofNat 5091, Int.negSucc 1254, Int.ofNat 270, Int.negSucc 53, Int.ofNat 7, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.negSucc 842857896523780, Int.ofNat 3779900263365076, Int.negSucc 9605650192701806, Int.ofNat 16289585737654637, Int.negSucc 17945754039709700, Int.ofNat 10200330915178558, Int.ofNat 4342199048106861, Int.negSucc 17258338424518003,
    Int.ofNat 21752077708148340, Int.negSucc 17828983159179421, Int.ofNat 10574683786051320, Int.negSucc 4627096065578617, Int.ofNat 1524420275799125, Int.negSucc 383528912112627, Int.ofNat 105777892582261, Int.negSucc 25576361873562,
    Int.negSucc 11977956074750, Int.ofNat 45676215115728, Int.negSucc 92374872627831, Int.ofNat 88178652122940, Int.negSucc 88740327026172, Int.ofNat 19712102984025, Int.ofNat 52077506093163, Int.negSucc 109556620039863,
    Int.ofNat 139800049148688, Int.negSucc 48589116033240, Int.negSucc 57529989835132, Int.ofNat 150303992764479, Int.negSucc 142362246068934, Int.negSucc 34245371440231, Int.ofNat 155514269449585, Int.negSucc 121712982327957,
    Int.negSucc 21662794635259, Int.ofNat 166827314877858, Int.negSucc 86393782732581, Int.negSucc 120067349459691, Int.ofNat 109513229451700, Int.ofNat 55153836999007, Int.negSucc 82864391361809, Int.negSucc 10657449677780,
    Int.ofNat 46568444304185, Int.negSucc 9266394920511, Int.negSucc 17564882388075, Int.ofNat 10902727717771, Int.ofNat 1599785222785, Int.negSucc 4439962669723, Int.ofNat 1882937940258, Int.ofNat 123187811518,
    Int.negSucc 515938124114, Int.ofNat 285241715671, Int.negSucc 80641460720, Int.ofNat 5182304969, Int.ofNat 7153031034, Int.negSucc 4365927314, Int.ofNat 1575209740, Int.negSucc 422462198,
    Int.ofNat 88344897, Int.negSucc 14243744, Int.ofNat 2145935, Int.negSucc 848246, Int.ofNat 601649, Int.negSucc 347237, Int.ofNat 157138, Int.negSucc 58444,
    Int.ofNat 18458, Int.negSucc 5054, Int.ofNat 1213, Int.negSucc 258, Int.ofNat 47, Int.negSucc 9, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3
],
  [
    Int.negSucc 1347428930736790, Int.ofNat 3134256726565715, Int.negSucc 4290391150557284, Int.ofNat 5633629903274505, Int.negSucc 5873823107250878, Int.ofNat 4131505085871016, Int.negSucc 826809530792226, Int.negSucc 2248436031465623,
    Int.ofNat 3658070681656006, Int.negSucc 3237133215082109, Int.ofNat 1998815645424386, Int.negSucc 898299991237561, Int.ofNat 307644019290073, Int.negSucc 109532236039277, Int.ofNat 55362305879420, Int.negSucc 69460436112612,
    Int.ofNat 46973095282955, Int.negSucc 48035666177634, Int.ofNat 5241575558802, Int.ofNat 28617076969314, Int.negSucc 59859408913659, Int.ofNat 93652462065090, Int.negSucc 59839961123979, Int.ofNat 29348861434335,
    Int.ofNat 51750977589249, Int.negSucc 110085653897076, Int.ofNat 87277106502736, Int.negSucc 32992718730006, Int.negSucc 90067949628601, Int.ofNat 138684021517927, Int.negSucc 42107959168487, Int.negSucc 68186975316366,
    Int.ofNat 131293475250428, Int.negSucc 54151577088928, Int.negSucc 116020760465694, Int.ofNat 109512494854226, Int.ofNat 54335976204435, Int.negSucc 95079963066127, Int.negSucc 4563395218929, Int.ofNat 54714619278347,
    Int.negSucc 16370847594648, Int.negSucc 19073494309509, Int.ofNat 14799195169751, Int.ofNat 427174044254, Int.negSucc 5234753824271, Int.ofNat 2650553437993, Int.negSucc 70497311972, Int.negSucc 594252354122,
    Int.ofNat 371667006774, Int.negSucc 116300502535, Int.ofNat 11933552687, Int.ofNat 8258364426, Int.negSucc 5751903197, Int.ofNat 2190092451, Int.negSucc 616722985, Int.ofNat 139874666,
    Int.negSucc 26547914, Int.ofNat 4417698, Int.negSucc 681973, Int.ofNat 79692, Int.ofNat 17822, Int.negSucc 23463, Int.ofNat 13719, Int.negSucc 5949,
    Int.ofNat 2099, Int.negSucc 629, Int.ofNat 161, Int.negSucc 37, Int.ofNat 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 505461020278067, Int.negSucc 2296203274650818, Int.ofNat 5869560150189154, Int.negSucc 9978257310768255, Int.ofNat 11013325421663997, Int.negSucc 6298939945549047, Int.negSucc 2592398579336325, Int.ofNat 10498418617034553,
    Int.negSucc 13272670988749445, Int.ofNat 10886048093139927, Int.negSucc 6464739434517778, Int.ofNat 2819295653681656, Int.negSucc 921461050995873, Int.ofNat 210025167570436, Int.negSucc 38016683394973, Int.negSucc 15159568635407,
    Int.ofNat 35099382097798, Int.negSucc 42521706778227, Int.ofNat 60816367077469, Int.negSucc 35323628743549, Int.ofNat 28268846767725, Int.ofNat 19781261959142, Int.negSucc 53093781854092, Int.ofNat 65124706813668,
    Int.negSucc 69369811983099, Int.ofNat 2545856865941, Int.ofNat 49209763984265, Int.negSucc 86144683818784, Int.ofNat 78375347607803, Int.ofNat 25290484925163, Int.negSucc 92738182994749, Int.ofNat 79652362654576,
    Int.negSucc 5870634199198, Int.negSucc 102965982371018, Int.ofNat 86898312945110, Int.ofNat 55154438766657, Int.negSucc 95080863752685, Int.negSucc 2152932412319, Int.ofNat 59047696566945, Int.negSucc 21556564243764,
    Int.negSucc 19841834925325, Int.ofNat 18102129875589, Int.negSucc 849410042171, Int.negSucc 5869634174596, Int.ofNat 3418533222236, Int.negSucc 308693957303, Int.negSucc 656237866539, Int.ofNat 461910819678,
    Int.negSucc 157618805758, Int.ofNat 20963288124, Int.ofNat 9115520568, Int.negSucc 7342595408, Int.ofNat 2934289776, Int.negSucc 847068598, Int.ofNat 196414939, Int.negSucc 41083878,
    Int.ofNat 9778456, Int.negSucc 2727433, Int.ofNat 419113, Int.ofNat 303401, Int.negSucc 348866, Int.ofNat 212212, Int.negSucc 96513, Int.ofNat 35844,
    Int.negSucc 11302, Int.ofNat 3087, Int.negSucc 743, Int.ofNat 155, Int.negSucc 30, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 443775473166196, Int.negSucc 575458684363320, Int.negSucc 343471928593228, Int.ofNat 1379023576355288, Int.negSucc 1697389360942940, Int.ofNat 601820165494461, Int.ofNat 1435373952250604, Int.negSucc 3193926896661602,
    Int.ofNat 3636546710214259, Int.negSucc 2866954207126355, Int.ofNat 1643183555800153, Int.negSucc 690085716452908, Int.ofNat 196123658846411, Int.negSucc 13190717885637, Int.negSucc 20203792155450, Int.ofNat 34942294939494,
    Int.negSucc 11176075103190, Int.ofNat 8305418100434, Int.ofNat 20356514713707, Int.negSucc 34696975622913, Int.ofNat 42003351172905, Int.negSucc 49782582363746, Int.ofNat 16401674667235, Int.ofNat 3192916433119,
    Int.negSucc 44697254998005, Int.ofNat 65416160551005, Int.negSucc 38949135026448, Int.ofNat 6963917205461, Int.ofNat 57186016013437, Int.negSucc 79626195545548, Int.ofNat 24942704216777, Int.ofNat 35491926933925,
    Int.negSucc 79862832166829, Int.ofNat 49860896022190, Int.ofNat 56053274517072, Int.negSucc 82863718757149, Int.negSucc 4563531097216, Int.ofNat 59047296439272, Int.negSucc 23456825451542, Int.negSucc 20128566595538,
    Int.ofNat 20313986527359, Int.negSucc 1934366263889, Int.negSucc 6319215503056, Int.ofNat 4099806393515, Int.negSucc 558241433862, Int.negSucc 699958333019, Int.ofNat 549200503936, Int.negSucc 201620065256,
    Int.ofNat 31820785185, Int.ofNat 9533197170, Int.negSucc 9015711677, Int.ofNat 3808640746, Int.negSucc 1145013092, Int.ofNat 270886666, Int.negSucc 53414097, Int.ofNat 10468524,
    Int.negSucc 2796715, Int.ofNat 840228, Int.negSucc 75269, Int.negSucc 151158, Int.ofNat 140712, Int.negSucc 78978, Int.ofNat 34020, Int.negSucc 12105,
    Int.ofNat 3678, Int.negSucc 976, Int.ofNat 226, Int.negSucc 48, Int.ofNat 6, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3
],
  [
    Int.negSucc 205440312133367, Int.ofNat 971277263013852, Int.negSucc 2534412934221367, Int.ofNat 4334025453082344, Int.negSucc 4797091573979441, Int.ofNat 2750022402617235, Int.ofNat 1125320096565687, Int.negSucc 4575142320112697,
    Int.ofNat 5790811709710708, Int.negSucc 4749348487605775, Int.ofNat 2821738544686666, Int.negSucc 1224244200313706, Int.ofNat 394944869900103, Int.negSucc 77107695498873, Int.ofNat 2123735895068, Int.ofNat 23833193527918,
    Int.negSucc 29716543569561, Int.ofNat 27712888306642, Int.negSucc 30044303326176, Int.ofNat 8019160736241, Int.negSucc 332492061029, Int.negSucc 26528817582921, Int.ofNat 38391542849737, Int.negSucc 35841337605713,
    Int.ofNat 29146695472273, Int.ofNat 11291957909756, Int.negSucc 36212377049146, Int.ofNat 49156441431557, Int.negSucc 39144979408609, Int.negSucc 16962606245852, Int.ofNat 53079365185085, Int.negSucc 48816023614448,
    Int.ofNat 11193509025552, Int.ofNat 53542129489536, Int.negSucc 61442426339025, Int.negSucc 10657993255292, Int.ofNat 54715149732016, Int.negSucc 21556405496827, Int.negSucc 20128694821475, Int.ofNat 21091375282807,
    Int.negSucc 2557139904123, Int.negSucc 6581848715884, Int.ofNat 4609996076098, Int.negSucc 778859083047, Int.negSucc 726653419740, Int.ofNat 626673554380, Int.negSucc 244637028469, Int.ofNat 43505910292,
    Int.ofNat 9610626414, Int.negSucc 10674627354, Int.ofNat 4716659722, Int.negSucc 1471144540, Int.ofNat 368966914, Int.negSucc 79927676, Int.ofNat 14759564, Int.negSucc 910870,
    Int.negSucc 1262260, Int.ofNat 777521, Int.negSucc 132622, Int.negSucc 138464, Int.ofNat 153155, Int.negSucc 92791, Int.ofNat 42148, Int.negSucc 15647,
    Int.ofNat 4930, Int.negSucc 1349, Int.ofNat 321, Int.negSucc 70, Int.ofNat 11, Int.negSucc 4, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LHA_bx0_p5 : List (List Int) := [
  [
    Int.negSucc 213243076894315, Int.ofNat 12120108087918, Int.ofNat 1167390413037897, Int.negSucc 2511531617171740, Int.ofNat 2887235262586561, Int.negSucc 1411568930470723, Int.negSucc 1353209946914667, Int.ofNat 3775667971047072,
    Int.negSucc 4507705169993588, Int.ofNat 3618751890755589, Int.negSucc 2102621859898540, Int.ofNat 896853608586681, Int.negSucc 268446982064791, Int.ofNat 43831582348637, Int.ofNat 2876341512408, Int.negSucc 11403203458579,
    Int.negSucc 3993805165890, Int.ofNat 7455918150777, Int.negSucc 22455128832578, Int.ofNat 26233314457926, Int.negSucc 25346740831472, Int.ofNat 22169973891454, Int.negSucc 90069105615, Int.negSucc 12488674828882,
    Int.ofNat 31881723155777, Int.negSucc 36550205640593, Int.ofNat 17850351644049, Int.ofNat 2733677523469, Int.negSucc 34905967290114, Int.ofNat 44397740531652, Int.negSucc 16469604045299, Int.negSucc 17203918961936,
    Int.ofNat 44887552128826, Int.negSucc 35980167439895, Int.negSucc 17588089257329, Int.ofNat 46568010015542, Int.negSucc 16370675110496, Int.negSucc 19841743344150, Int.ofNat 20313844169106, Int.negSucc 2557058512060,
    Int.negSucc 6667856038949, Int.ofNat 4883064971247, Int.negSucc 930408872862, Int.negSucc 740326438210, Int.ofNat 687357736859, Int.negSucc 282245842255, Int.ofNat 54910640958, Int.ofNat 9344338776,
    Int.negSucc 12274634484, Int.ofNat 5665014838, Int.negSucc 1808215405, Int.ofNat 457436418, Int.negSucc 102412392, Int.ofNat 23240114, Int.negSucc 4156229, Int.negSucc 1066032,
    Int.ofNat 1582790, Int.negSucc 747356, Int.ofNat 71362, Int.ofNat 165162, Int.negSucc 155912, Int.ofNat 88722, Int.negSucc 38705, Int.ofNat 13929,
    Int.negSucc 4283, Int.ofNat 1144, Int.negSucc 271, Int.ofNat 55, Int.negSucc 11, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 116981883258694, Int.negSucc 362708817120468, Int.ofNat 726945148999790, Int.negSucc 1145645521196254, Int.ofNat 1254232229307412, Int.negSucc 770409273924893, Int.negSucc 151219423895341, Int.ofNat 984980125812115,
    Int.negSucc 1301892465154932, Int.ofNat 1083233751809286, Int.negSucc 648942126233628, Int.ofNat 277960484206754, Int.negSucc 85559065687580, Int.ofNat 6307547945710, Int.ofNat 11204253445447, Int.negSucc 19829045558511,
    Int.ofNat 19299020945647, Int.negSucc 15542668304611, Int.ofNat 11789536790868, Int.ofNat 1930045532389, Int.negSucc 8500055487203, Int.ofNat 21554240656030, Int.negSucc 24622585078934, Int.ofNat 19774481997160,
    Int.negSucc 10948133904685, Int.negSucc 11159850676351, Int.ofNat 24218981696966, Int.negSucc 29003710498925, Int.ofNat 20376513510310, Int.ofNat 8469381840237, Int.negSucc 29055344116541, Int.ofNat 30353467741253,
    Int.negSucc 12278033676238, Int.negSucc 22186035565807, Int.ofNat 35673844995826, Int.negSucc 9266128761362, Int.negSucc 19073709213516, Int.ofNat 18102041119855, Int.negSucc 1934350663910, Int.negSucc 6581836224827,
    Int.ofNat 4883150571429, Int.negSucc 984542813962, Int.negSucc 745772886037, Int.ofNat 726180655722, Int.negSucc 310115053670, Int.ofNat 64394195278, Int.ofNat 8878125731, Int.negSucc 13602056135,
    Int.ofNat 6545292970, Int.negSucc 2168460313, Int.ofNat 566425706, Int.negSucc 122695824, Int.ofNat 21984598, Int.negSucc 2590102, Int.negSucc 69685, Int.negSucc 65231,
    Int.ofNat 224097, Int.negSucc 154732, Int.ofNat 42310, Int.ofNat 15629, Int.negSucc 25232, Int.ofNat 16892, Int.negSucc 8104, Int.ofNat 3116,
    Int.negSucc 1011, Int.ofNat 280, Int.negSucc 70, Int.ofNat 13, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3
],
  [
    Int.ofNat 132634786363134, Int.ofNat 27990703888040, Int.negSucc 853741864966913, Int.ofNat 1798980702774203, Int.negSucc 2059226435522737, Int.ofNat 1023389994832197, Int.ofNat 922961825021026, Int.negSucc 2626977894892375,
    Int.ofNat 3149104793227589, Int.negSucc 2530328438581918, Int.ofNat 1471961850970039, Int.negSucc 628975435550581, Int.ofNat 189993302537448, Int.negSucc 35404819847854, Int.ofNat 2332121195307, Int.ofNat 762794251939,
    Int.ofNat 7492855719668, Int.negSucc 10675314237281, Int.ofNat 17377595549819, Int.negSucc 17518478883970, Int.ofNat 14889666098647, Int.negSucc 9316438413390, Int.negSucc 3416487771099, Int.ofNat 11885094565453,
    Int.negSucc 20961050447068, Int.ofNat 21127807151836, Int.negSucc 10287140576598, Int.negSucc 3102961013669, Int.ofNat 19963490940597, Int.negSucc 25488893663494, Int.ofNat 13439689051043, Int.ofNat 4986324686990,
    Int.negSucc 22428752299431, Int.ofNat 23595740768432, Int.negSucc 2008605710644, Int.negSucc 17564610040730, Int.ofNat 14799057968814, Int.negSucc 849421823314, Int.negSucc 6319038486823, Int.ofNat 4609887591499,
    Int.negSucc 930488261483, Int.negSucc 745677344537, Int.ofNat 739505558565, Int.negSucc 325077467788, Int.ofNat 70755391573, Int.ofNat 8485021336, Int.negSucc 14666506301, Int.ofNat 7267670469,
    Int.negSucc 2460847262, Int.ofNat 667853420, Int.negSucc 158804348, Int.ofNat 30791668, Int.ofNat 98903, Int.negSucc 3842019, Int.ofNat 979765, Int.ofNat 1033203,
    Int.negSucc 1141851, Int.ofNat 518143, Int.negSucc 43479, Int.negSucc 118647, Int.ofNat 110053, Int.negSucc 62277, Int.ofNat 27089, Int.negSucc 9739,
    Int.ofNat 2990, Int.negSucc 801, Int.ofNat 187, Int.negSucc 41, Int.ofNat 6, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 117359413714021, Int.ofNat 174963198148861, Int.negSucc 12863848739064, Int.negSucc 175581268764688, Int.ofNat 229768632868298, Int.negSucc 40852923927853, Int.negSucc 314689497139831, Int.ofNat 610340117318392,
    Int.negSucc 674249819972085, Int.ofNat 524777136895214, Int.negSucc 302094280070896, Int.ofNat 134052303674177, Int.negSucc 47419655286647, Int.ofNat 20765561932941, Int.negSucc 13504346011231, Int.ofNat 14052939407317,
    Int.negSucc 12040349683358, Int.ofNat 8779238558404, Int.negSucc 4254499433090, Int.negSucc 3582227987254, Int.ofNat 8744267241125, Int.negSucc 15040102582950, Int.ofNat 15856659570503, Int.negSucc 12269277762995,
    Int.ofNat 5220750993309, Int.ofNat 6771344618580, Int.negSucc 14920533706832, Int.ofNat 18055069826317, Int.negSucc 13202232045621, Int.negSucc 980070163599, Int.ofNat 13609007675153, Int.negSucc 18242431440039,
    Int.ofNat 12147489235954, Int.ofNat 3803667338587, Int.negSucc 15171467966963, Int.ofNat 10902660137716, Int.ofNat 427231660090, Int.negSucc 5869627399022, Int.ofNat 4099810287447, Int.negSucc 778851088183,
    Int.negSucc 740363183253, Int.ofNat 726176351657, Int.negSucc 325036237023, Int.ofNat 72998435916, Int.ofNat 8183702734, Int.negSucc 15329667085, Int.ofNat 7831223565, Int.negSucc 2714438181,
    Int.ofNat 740358698, Int.negSucc 173451048, Int.ofNat 37240543, Int.negSucc 5206016, Int.negSucc 1690841, Int.ofNat 1450392, Int.negSucc 82881, Int.negSucc 492618,
    Int.ofNat 389152, Int.negSucc 136940, Int.negSucc 9668, Int.ofNat 46144, Int.negSucc 35334, Int.ofNat 18268, Int.negSucc 7476, Int.ofNat 2560,
    Int.negSucc 758, Int.ofNat 193, Int.negSucc 45, Int.ofNat 7, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 62604680184403, Int.negSucc 20554886432359, Int.ofNat 428197860678334, Int.negSucc 895081866795391, Int.ofNat 1021234411256076, Int.negSucc 508071242301338, Int.negSucc 455010449558542, Int.ofNat 1296009418009697,
    Int.negSucc 1553403406907437, Int.ofNat 1246662232075259, Int.negSucc 724041760039416, Int.ofNat 308173920232081, Int.negSucc 92242343044836, Int.ofNat 17293940703820, Int.negSucc 1751814496121, Int.ofNat 1893906154951,
    Int.negSucc 6370919771824, Int.ofNat 9071326300137, Int.negSucc 12137476704178, Int.ofNat 11888772815601, Int.negSucc 9757439632383, Int.ofNat 5243900110598, Int.ofNat 2002908140605, Int.negSucc 7995490256202,
    Int.ofNat 13154148259536, Int.negSucc 13516860297208, Int.ofNat 8372839245084, Int.negSucc 366499413333, Int.negSucc 9268174166643, Int.ofNat 14266367773170, Int.negSucc 11303100923852, Int.ofNat 2958572088595,
    Int.ofNat 7195396888639, Int.negSucc 12001558954999, Int.ofNat 6969828377762, Int.ofNat 1599599957913, Int.negSucc 5234670154244, Int.ofNat 3418560368026, Int.negSucc 558381980301, Int.negSucc 726588994629,
    Int.ofNat 687443617770, Int.negSucc 310183706898, Int.ofNat 70729376329, Int.ofNat 8218029381, Int.negSucc 15533465349, Int.ofNat 8086956654, Int.negSucc 2879984618, Int.ofNat 821194490,
    Int.negSucc 196548129, Int.ofNat 32930700, Int.ofNat 1115448, Int.negSucc 1223860, Int.negSucc 2225867, Int.ofNat 2171105, Int.negSucc 494204, Int.negSucc 520046,
    Int.ofNat 566638, Int.negSucc 254593, Int.ofNat 19745, Int.ofNat 59635, Int.negSucc 54809, Int.ofNat 30914, Int.negSucc 13429, Int.ofNat 4820,
    Int.negSucc 1481, Int.ofNat 395, Int.negSucc 94, Int.ofNat 18, Int.negSucc 5, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3
],
  [
    Int.ofNat 114300351420845, Int.negSucc 124735187958164, Int.negSucc 161810727605583, Int.ofNat 492763954105023, Int.negSucc 585421310256138, Int.ofNat 237934350443381, Int.ofNat 418000653539250, Int.negSucc 979989203381827,
    Int.ofNat 1134666071714872, Int.negSucc 899763423597309, Int.ofNat 523736825656397, Int.negSucc 228802890231254, Int.ofNat 76819551712175, Int.negSucc 24371876668207, Int.ofNat 11570766022706, Int.negSucc 9872877416626,
    Int.ofNat 8343889156197, Int.negSucc 6107341358510, Int.ofNat 2671411943813, Int.ofNat 1941270346909, Int.negSucc 5880416460185, Int.ofNat 9591633653186, Int.negSucc 10626000267684, Int.ofNat 9065132300763,
    Int.negSucc 4898666106719, Int.negSucc 1642461453481, Int.ofNat 7333208033605, Int.negSucc 10694442698195, Int.ofNat 9791786710071, Int.negSucc 4067225063591, Int.negSucc 2975206885055, Int.ofNat 8013721036064,
    Int.negSucc 8422898988662, Int.ofNat 3502611248474, Int.ofNat 2429970409443, Int.negSucc 4439970416740, Int.ofNat 2650551758556, Int.negSucc 308671614230, Int.negSucc 699956208637, Int.ofNat 626657702696,
    Int.negSucc 282245730509, Int.ofNat 64401557647, Int.ofNat 8482338676, Int.negSucc 15332193507, Int.ofNat 8092213439, Int.negSucc 2917137676, Int.ofNat 844226112, Int.negSucc 216751717,
    Int.ofNat 45313095, Int.ofNat 838587, Int.negSucc 6047241, Int.ofNat 310270, Int.ofNat 2846372, Int.negSucc 1961650, Int.ofNat 176635, Int.ofNat 619762,
    Int.negSucc 524722, Int.ofNat 198911, Int.ofNat 4672, Int.negSucc 61207, Int.ofNat 49474, Int.negSucc 26398, Int.ofNat 11061, Int.negSucc 3872,
    Int.ofNat 1162, Int.negSucc 306, Int.ofNat 68, Int.negSucc 16, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 399534771404, Int.ofNat 39626524220140, Int.negSucc 152366763080767, Int.ofNat 281124056644587, Int.negSucc 314124351622023, Int.ofNat 168125138156200, Int.ofNat 104480279556397, Int.negSucc 343857018560545,
    Int.ofNat 420548116015225, Int.negSucc 338933924344552, Int.ofNat 195717195091796, Int.negSucc 81278283276798, Int.ofNat 22094628017063, Int.negSucc 2363792299216, Int.negSucc 709233725200, Int.negSucc 916426538625,
    Int.ofNat 3720563535404, Int.negSucc 5994258357972, Int.ofNat 7956686867886, Int.negSucc 8364705198107, Int.ofNat 7466096052565, Int.negSucc 4919086716463, Int.ofNat 925705676783, Int.ofNat 3207127437697,
    Int.negSucc 6924497374049, Int.ofNat 8500831769880, Int.negSucc 7292837840951, Int.ofNat 3731755926117, Int.ofNat 1382475773372, Int.negSucc 5544998255659, Int.ofNat 6818082050176, Int.negSucc 4949220660870,
    Int.ofNat 851910474287, Int.ofNat 2797891930860, Int.negSucc 3542534822808, Int.ofNat 1883069408846, Int.negSucc 70540573838, Int.negSucc 656286134384, Int.ofNat 549290023450, Int.negSucc 244657334184,
    Int.ofNat 54848174507, Int.ofNat 8917779293, Int.negSucc 14643867764, Int.ofNat 7805621632, Int.negSucc 2882390832, Int.ofNat 851308132, Int.negSucc 209692457, Int.ofNat 38278837,
    Int.negSucc 2193521, Int.ofNat 178645, Int.negSucc 1700272, Int.ofNat 923347, Int.ofNat 274628, Int.negSucc 525301, Int.ofNat 191334, Int.ofNat 84666,
    Int.negSucc 131273, Int.ofNat 68242, Int.negSucc 10458, Int.negSucc 12095, Int.ofNat 12810, Int.negSucc 7591, Int.ofNat 3387, Int.negSucc 1241,
    Int.ofNat 384, Int.negSucc 105, Int.ofNat 23, Int.negSucc 7, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 86021808641547, Int.ofNat 89473345102512, Int.ofNat 139049913955278, Int.negSucc 402674176349600, Int.ofNat 476606488066962, Int.negSucc 199054895395006, Int.negSucc 324937251672823, Int.ofNat 774859636878586,
    Int.negSucc 900316395403838, Int.ofNat 714645594439270, Int.negSucc 415982607989319, Int.ofNat 180977806400046, Int.negSucc 60114997892442, Int.ofNat 18037086961561, Int.negSucc 8228497836486, Int.ofNat 6969553737410,
    Int.negSucc 6424937461267, Int.ofNat 5353904861640, Int.negSucc 3397369737441, Int.ofNat 746015953168, Int.ofNat 2043471658951, Int.negSucc 4732267552922, Int.ofNat 6367605129340, Int.negSucc 6634898090321,
    Int.ofNat 5246640529997, Int.negSucc 2321088008749, Int.negSucc 1104522186299, Int.ofNat 4086114870440, Int.negSucc 5448209266545, Int.ofNat 4554829481435, Int.negSucc 2061882493313, Int.negSucc 839499504146,
    Int.ofNat 2713566839897, Int.negSucc 2622856798789, Int.ofNat 1192362310813, Int.ofNat 123200123921, Int.negSucc 594262108674, Int.ofNat 461895773402, Int.negSucc 201628436751, Int.ofNat 43515685621,
    Int.ofNat 9359830886, Int.negSucc 13608958473, Int.ofNat 7255027803, Int.negSucc 2709523101, Int.ofNat 827757118, Int.negSucc 219216509, Int.ofNat 36393917, Int.ofNat 7851923,
    Int.negSucc 3389240, Int.negSucc 5755279, Int.ofNat 5066525, Int.negSucc 108806, Int.negSucc 2237685, Int.ofNat 1487856, Int.negSucc 104760, Int.negSucc 496031,
    Int.ofNat 411001, Int.negSucc 153713, Int.negSucc 5222, Int.ofNat 48783, Int.negSucc 39157, Int.ofNat 20850, Int.negSucc 8738, Int.ofNat 3055,
    Int.negSucc 921, Int.ofNat 239, Int.negSucc 57, Int.ofNat 10, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2
]
]

private def st_LHA_bx0_p6 : List (List Int) := [
  [
    Int.ofNat 37275045438279, Int.negSucc 60872313367979, Int.ofNat 23127417260130, Int.ofNat 20588753553583, Int.negSucc 34270182072057, Int.negSucc 7093185454274, Int.ofNat 85738518540877, Int.negSucc 150289020839153,
    Int.ofNat 162435560945201, Int.negSucc 126156492536813, Int.ofNat 74326500327259, Int.negSucc 34500432727739, Int.ofNat 13945303902387, Int.negSucc 5988447121965, Int.ofNat 3056633268428, Int.negSucc 1213756910473,
    Int.negSucc 624696144021, Int.ofNat 2407966056678, Int.negSucc 4052897528346, Int.ofNat 5097386756240, Int.negSucc 5413635610822, Int.ofNat 4753587516724, Int.negSucc 3139996927553, Int.ofNat 918162153146,
    Int.ofNat 1524993673246, Int.negSucc 3439136834127, Int.ofNat 4288765335887, Int.negSucc 3830035086848, Int.ofNat 2169189389856, Int.negSucc 56543070119, Int.negSucc 1632794240604, Int.ofNat 2290986729619,
    Int.negSucc 1767540423591, Int.ofNat 631220607870, Int.ofNat 253505326473, Int.negSucc 516027695231, Int.ofNat 371686452030, Int.negSucc 157568431321, Int.ofNat 31771698325, Int.ofNat 9607076336,
    Int.negSucc 12237379537, Int.ofNat 6525724002, Int.negSucc 2473555429, Int.ofNat 757773798, Int.negSucc 198160392, Int.ofNat 38590018, Int.ofNat 964408, Int.negSucc 3274468,
    Int.negSucc 1681755, Int.ofNat 2944879, Int.negSucc 1017585, Int.negSucc 651308, Int.ofNat 845135, Int.negSucc 315961, Int.negSucc 93491, Int.ofNat 181181,
    Int.negSucc 106893, Int.ofNat 26960, Int.ofNat 9755, Int.negSucc 15374, Int.ofNat 10274, Int.negSucc 4983, Int.ofNat 1955, Int.negSucc 653,
    Int.ofNat 187, Int.negSucc 50, Int.ofNat 9, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 45690168808177, Int.negSucc 47287906306690, Int.negSucc 75171861003972, Int.ofNat 217050988766262, Int.negSucc 258167725441348, Int.ofNat 111085863509915, Int.ofNat 168728107010584, Int.negSucc 410067400640193,
    Int.ofNat 478387292722392, Int.negSucc 380148183111764, Int.ofNat 221044418285062, Int.negSucc 95624344880761, Int.ofNat 31241744537976, Int.negSucc 9013957587916, Int.ofNat 4241210876289, Int.negSucc 4056386219300,
    Int.ofNat 4361224768073, Int.negSucc 4340363598857, Int.ofNat 3770975174933, Int.negSucc 2688608144462, Int.ofNat 1221666284518, Int.ofNat 465297202850, Int.negSucc 2001507292564, Int.ofNat 3099706089340,
    Int.negSucc 3468120830776, Int.ofNat 2985756984269, Int.negSucc 1825800666787, Int.ofNat 318008031948, Int.ofNat 1020440050809, Int.negSucc 1738265801746, Int.ofNat 1694167963514, Int.negSucc 1048036815356,
    Int.ofNat 223989891793, Int.ofNat 316829588809, Int.negSucc 427342624587, Int.ofNat 285248060964, Int.negSucc 116292614078, Int.ofNat 20960473348, Int.ofNat 9543642093, Int.negSucc 10673660192,
    Int.ofNat 5646321808, Int.negSucc 2164315304, Int.ofNat 683174588, Int.negSucc 180304076, Int.ofNat 25426179, Int.ofNat 5823040, Int.ofNat 2499334, Int.negSucc 7597587,
    Int.ofNat 2260334, Int.ofNat 2891467, Int.negSucc 2578890, Int.ofNat 16848, Int.ofNat 1184940, Int.negSucc 777027, Int.ofNat 47316, Int.ofNat 266517,
    Int.negSucc 218932, Int.ofNat 81594, Int.ofNat 2904, Int.negSucc 26010, Int.ofNat 20852, Int.negSucc 11107, Int.ofNat 4652, Int.negSucc 1629,
    Int.ofNat 488, Int.negSucc 130, Int.ofNat 28, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 48099259079024, Int.ofNat 66748831763493, Int.ofNat 15058362128277, Int.negSucc 109958174031561, Int.ofNat 138629334873147, Int.negSucc 43827915944083, Int.negSucc 137002100705410, Int.ofNat 290818555352654,
    Int.negSucc 329887693644334, Int.ofNat 259994597223768, Int.negSucc 151699390497031, Int.ofNat 67105751285991, Int.negSucc 23569579687023, Int.ofNat 7976816405429, Int.negSucc 3854053366799, Int.ofNat 2620726398357,
    Int.negSucc 1716104136842, Int.ofNat 693957682885, Int.ofNat 431950626104, Int.negSucc 1481180458788, Int.ofNat 2315868991717, Int.negSucc 2764461863680, Int.ofNat 2728732903022, Int.negSucc 2207077218013,
    Int.ofNat 1291520705288, Int.negSucc 220526572640, Int.negSucc 738704474031, Int.ofNat 1335688753545, Int.negSucc 1429161474529, Int.ofNat 1081735984305, Int.negSucc 505564970449, Int.negSucc 32894518394,
    Int.ofNat 322461632481, Int.negSucc 335841485654, Int.ofNat 208008631897, Int.negSucc 80590168680, Int.ofNat 11925913213, Int.ofNat 9079490397, Int.negSucc 8993097359, Int.ofNat 4725701306,
    Int.negSucc 1826100581, Int.ofNat 574983861, Int.negSucc 154568153, Int.ofNat 27166197, Int.ofNat 5518071, Int.negSucc 1973944, Int.negSucc 6494020, Int.ofNat 5300382,
    Int.ofNat 810936, Int.negSucc 3368999, Int.ofNat 1613065, Int.ofNat 613699, Int.negSucc 1144786, Int.ofNat 531592, Int.ofNat 77502, Int.negSucc 259516,
    Int.ofNat 173727, Int.negSucc 52583, Int.negSucc 10613, Int.ofNat 23772, Int.negSucc 17120, Int.ofNat 8671, Int.negSucc 3522, Int.ofNat 1202,
    Int.negSucc 358, Int.ofNat 91, Int.negSucc 22, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.negSucc 8194767364678, Int.ofNat 4482449738195, Int.ofNat 28748424501715, Int.negSucc 67577537535836, Int.ofNat 79372499793668, Int.negSucc 39873218504016, Int.negSucc 36520178642768, Int.ofNat 103536534401005,
    Int.negSucc 124157945227445, Int.ofNat 99380045599319, Int.negSucc 57451776635301, Int.ofNat 24087441398680, Int.negSucc 7013573103623, Int.ofNat 1339572245051, Int.negSucc 467858281565, Int.ofNat 899855561127,
    Int.negSucc 1498581538886, Int.ofNat 1990359719022, Int.negSucc 2261892091282, Int.ofNat 2268066530836, Int.negSucc 1988697997912, Int.ofNat 1445810648511, Int.negSucc 734295363640, Int.negSucc 23917651116,
    Int.ofNat 671098985443, Int.negSucc 1074783045876, Int.ofNat 1166586536118, Int.negSucc 960767398714, Int.ofNat 566984832102, Int.negSucc 145717964310, Int.negSucc 163480558037, Int.ofNat 287455855514,
    Int.negSucc 249430186629, Int.ofNat 143393435154, Int.negSucc 51948732632, Int.ofNat 5160964210, Int.ofNat 8253867870, Int.negSucc 7327293729, Int.ofNat 3799305600, Int.negSucc 1479479002,
    Int.ofNat 473299413, Int.negSucc 123842221, Int.ofNat 18049362, Int.ofNat 1660093, Int.ofNat 3873483, Int.negSucc 5761527, Int.ofNat 907685, Int.ofNat 2477631,
    Int.negSucc 1580299, Int.negSucc 341475, Int.ofNat 815241, Int.negSucc 260902, Int.negSucc 184213, Int.ofNat 200679, Int.negSucc 48930, Int.negSucc 43167,
    Int.ofNat 47919, Int.negSucc 21086, Int.ofNat 1168, Int.ofNat 5329, Int.negSucc 4741, Int.ofNat 2634, Int.negSucc 1136, Int.ofNat 403,
    Int.negSucc 125, Int.ofNat 31, Int.negSucc 9, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 37160920396022, Int.negSucc 50708592601219, Int.negSucc 15094313398167, Int.ofNat 91940640144542, Int.negSucc 116191558156593, Int.ofNat 41340111780511, Int.ofNat 103305090018141, Int.negSucc 227354062452760,
    Int.ofNat 260017225520544, Int.negSucc 205286690496925, Int.ofNat 119324096006035, Int.negSucc 51982451937404, Int.ofNat 17388305847769, Int.negSucc 5241154547263, Int.ofNat 2385775694290, Int.negSucc 1944665421621,
    Int.ofNat 1823055972630, Int.negSucc 1598439626339, Int.ofNat 1224494837722, Int.negSucc 747235613909, Int.ofNat 219993936193, Int.ofNat 280931811347, Int.negSucc 679145385654, Int.ofNat 909485305371,
    Int.negSucc 941668206147, Int.ofNat 790817327814, Int.negSucc 515253813290, Int.ofNat 203121525704, Int.ofNat 55248553370, Int.negSucc 202869858427, Int.ofNat 230874493436, Int.negSucc 174249573216,
    Int.ofNat 92864843939, Int.negSucc 30670826187, Int.ofNat 638617748, Int.ofNat 7137277549, Int.negSucc 5748771625, Int.ofNat 2948451035, Int.negSucc 1151631813, Int.ofNat 365017958,
    Int.negSucc 98150327, Int.ofNat 18111291, Int.ofNat 1854608, Int.ofNat 2495789, Int.negSucc 7363392, Int.ofNat 2152641, Int.ofNat 4396953, Int.negSucc 3829114,
    Int.negSucc 574586, Int.ofNat 2523758, Int.negSucc 1243275, Int.negSucc 451835, Int.ofNat 879657, Int.negSucc 419708, Int.negSucc 52116, Int.ofNat 198679,
    Int.negSucc 135581, Int.ofNat 42147, Int.ofNat 7464, Int.negSucc 18211, Int.ofNat 13272, Int.negSucc 6767, Int.ofNat 2757, Int.negSucc 948,
    Int.ofNat 279, Int.negSucc 74, Int.ofNat 14, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 18259553639500, Int.ofNat 30457077993957, Int.negSucc 13560104357037, Int.negSucc 6323845129553, Int.ofNat 13339680647012, Int.ofNat 3890323475363, Int.negSucc 37774078718625, Int.ofNat 65843366238527,
    Int.negSucc 71010572467506, Int.ofNat 54973206598475, Int.negSucc 32051121218962, Int.ofNat 14514456253426, Int.negSucc 5520462497173, Int.ofNat 2230783834372, Int.negSucc 1249685634162, Int.ofNat 841662769991,
    Int.negSucc 501982343664, Int.ofNat 150587643657, Int.ofNat 188726786650, Int.negSucc 479061788639, Int.ofNat 682411385015, Int.negSucc 775073125949, Int.ofNat 748036044188, Int.negSucc 615048874932,
    Int.ofNat 411467508527, Int.negSucc 186612610210, Int.negSucc 9327401312, Int.ofNat 138440528233, Int.negSucc 187083422831, Int.ofNat 169150557180, Int.negSucc 113940250844, Int.ofNat 55952797975,
    Int.negSucc 16079403685, Int.negSucc 1905818229, Int.ofNat 5872844697, Int.negSucc 4348019631, Int.ofNat 2191644733, Int.negSucc 860771406, Int.ofNat 276277405, Int.negSucc 72133005,
    Int.ofNat 14209879, Int.negSucc 2830958, Int.ofNat 3366019, Int.negSucc 3220060, Int.negSucc 16460, Int.ofNat 2657685, Int.negSucc 1970979, Int.negSucc 373615,
    Int.ofNat 1509301, Int.negSucc 896704, Int.negSucc 134618, Int.ofNat 543081, Int.negSucc 355315, Int.ofNat 46742, Int.ofNat 103057, Int.negSucc 99940,
    Int.ofNat 46212, Int.negSucc 6359, Int.negSucc 8359, Int.ofNat 8778, Int.negSucc 5315, Int.ofNat 2451, Int.negSucc 938, Int.ofNat 303,
    Int.negSucc 88, Int.ofNat 19, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 18866315384914, Int.ofNat 27718832581725, Int.ofNat 107026855272, Int.negSucc 32313178496174, Int.ofNat 41765327193312, Int.negSucc 9085495385307, Int.negSucc 52442773910795, Int.ofNat 103822579503376,
    Int.negSucc 115264601183676, Int.ofNat 89440696641436, Int.negSucc 51062116082387, Int.ofNat 21518090629052, Int.negSucc 6529591549744, Int.ofNat 1379962814001, Int.negSucc 292762985370, Int.ofNat 283785516682,
    Int.negSucc 443716326647, Int.ofNat 575821608247, Int.negSucc 644478979804, Int.ofNat 644424233359, Int.negSucc 578030093010, Int.ofNat 455731263883, Int.negSucc 299927423158, Int.ofNat 138078256985,
    Int.ofNat 2695442609, Int.negSucc 100761256576, Int.ofNat 147254953411, Int.negSucc 145996998223, Int.ofNat 113547282728, Int.negSucc 69205361281, Int.ofNat 30913328961, Int.negSucc 6963528092,
    Int.negSucc 2983121679, Int.ofNat 4587123374, Int.negSucc 3155873652, Int.ofNat 1570553415, Int.negSucc 617560378, Int.ofNat 197338238, Int.negSucc 54428656, Int.ofNat 13288638,
    Int.negSucc 1934383, Int.ofNat 2269337, Int.negSucc 2927155, Int.negSucc 1088881, Int.ofNat 3606903, Int.negSucc 937257, Int.negSucc 2208124, Int.ofNat 1825181,
    Int.ofNat 321386, Int.negSucc 1211286, Int.ofNat 566111, Int.ofNat 234958, Int.negSucc 417644, Int.ofNat 189223, Int.ofNat 32397, Int.negSucc 96503,
    Int.ofNat 63573, Int.negSucc 18835, Int.negSucc 4181, Int.ofNat 8819, Int.negSucc 6291, Int.ofNat 3168, Int.negSucc 1282, Int.ofNat 435,
    Int.negSucc 130, Int.ofNat 31, Int.negSucc 8, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 17123818273555, Int.negSucc 28726919663985, Int.ofNat 13335426034906, Int.ofNat 4777363401337, Int.negSucc 11151958886204, Int.negSucc 4538461759221, Int.ofNat 35270900876126, Int.negSucc 60490870896986,
    Int.ofNat 64692183755349, Int.negSucc 49596278467926, Int.ofNat 28403694323223, Int.negSucc 12326919680061, Int.ofNat 4189679153191, Int.negSucc 1342806350239, Int.ofNat 654195053208, Int.negSucc 523639986827,
    Int.ofNat 469889054686, Int.negSucc 399183257965, Int.ofNat 305256238418, Int.negSucc 197492109480, Int.ofNat 88556923789, Int.ofNat 10837692068, Int.negSucc 87879865561, Int.ofNat 136130301667,
    Int.negSucc 152400246599, Int.ofNat 141708337438, Int.negSucc 111775668339, Int.ofNat 74905480968, Int.negSucc 40583310861, Int.ofNat 15824567636, Int.negSucc 2004550292, Int.negSucc 3055627226,
    Int.ofNat 3403946701, Int.negSucc 2204144793, Int.ofNat 1076612146, Int.negSucc 425320896, Int.ofNat 139392447, Int.negSucc 38079064, Int.ofNat 9896566, Int.negSucc 3159126,
    Int.ofNat 1148836, Int.negSucc 205826, Int.negSucc 1004892, Int.ofNat 1600273, Int.negSucc 326556, Int.negSucc 1344744, Int.ofNat 1285321, Int.ofNat 96228,
    Int.negSucc 941343, Int.ofNat 609605, Int.ofNat 96704, Int.negSucc 394892, Int.ofNat 254031, Int.negSucc 18798, Int.negSucc 92744, Int.ofNat 83637,
    Int.negSucc 36166, Int.ofNat 2470, Int.ofNat 9157, Int.negSucc 8638, Int.ofNat 5079, Int.negSucc 2319, Int.ofNat 877, Int.negSucc 287,
    Int.ofNat 79, Int.negSucc 21, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LHA_bx0_p7 : List (List Int) := [
  [
    Int.ofNat 4357538711006, Int.negSucc 7329699533419, Int.ofNat 3580184425951, Int.ofNat 387830636954, Int.negSucc 583589127411, Int.negSucc 5390292799360, Int.ofNat 14799588902325, Int.negSucc 21424911260523,
    Int.ofNat 21186933630105, Int.negSucc 15334176966074, Int.ofNat 8212379017425, Int.negSucc 3124439107471, Int.ofNat 669757020058, Int.ofNat 127446984556, Int.negSucc 264172110924, Int.ofNat 223253125280,
    Int.negSucc 146670686371, Int.ofNat 67973920456, Int.ofNat 4752177697, Int.negSucc 64865916628, Int.ofNat 108606302142, Int.negSucc 131872300003, Int.ofNat 136048043973, Int.negSucc 123014254593,
    Int.ofNat 99053273189, Int.negSucc 69957196895, Int.ofNat 42535083247, Int.negSucc 20705663394, Int.ofNat 6632973662, Int.ofNat 463282499, Int.negSucc 2647783709, Int.ofNat 2398347492,
    Int.negSucc 1472943121, Int.ofNat 711750166, Int.negSucc 281904594, Int.ofNat 92683906, Int.negSucc 26954939, Int.ofNat 7648254, Int.negSucc 1449897, Int.ofNat 279571,
    Int.negSucc 93818, Int.negSucc 1060332, Int.ofNat 1079368, Int.ofNat 578682, Int.negSucc 1368280, Int.ofNat 348975, Int.ofNat 718036, Int.negSucc 607093,
    Int.negSucc 54641, Int.ofNat 340173, Int.negSucc 173278, Int.negSucc 48838, Int.ofNat 106722, Int.negSucc 52627, Int.negSucc 3656, Int.ofNat 21623,
    Int.negSucc 15188, Int.ofNat 5061, Int.ofNat 373, Int.negSucc 1650, Int.ofNat 1236, Int.negSucc 632, Int.ofNat 252, Int.negSucc 88,
    Int.ofNat 24, Int.negSucc 7, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 3113312601108, Int.ofNat 6191532096541, Int.negSucc 6121685509706, Int.ofNat 6110386333354, Int.negSucc 6201855872572, Int.ofNat 6217944048632, Int.negSucc 5790857130996, Int.ofNat 4703340962192,
    Int.negSucc 3172746432430, Int.ofNat 1708549725645, Int.negSucc 701695954767, Int.ofNat 200189323224, Int.negSucc 24060498912, Int.negSucc 14820470145, Int.ofNat 14850945184, Int.negSucc 7382216487,
    Int.negSucc 655791051, Int.ofNat 7736656713, Int.negSucc 13335579487, Int.ofNat 16912223641, Int.negSucc 18107910936, Int.ofNat 17004268952, Int.negSucc 13995701986, Int.ofNat 9775614398,
    Int.negSucc 5254916500, Int.ofNat 1271051791, Int.ofNat 1550009798, Int.negSucc 2989653304, Int.ofNat 3189633454, Int.negSucc 2609795543, Int.ofNat 1736137169, Int.negSucc 965293395,
    Int.ofNat 451054492, Int.negSucc 179290477, Int.ofNat 60093907, Int.negSucc 17638894, Int.ofNat 4924208, Int.negSucc 822488, Int.negSucc 252413, Int.ofNat 282376,
    Int.negSucc 491156, Int.ofNat 264509, Int.ofNat 576880, Int.negSucc 802809, Int.ofNat 49249, Int.ofNat 583629, Int.negSucc 401663, Int.negSucc 104421,
    Int.ofNat 289408, Int.negSucc 130313, Int.negSucc 55719, Int.ofNat 98603, Int.negSucc 46792, Int.negSucc 4927, Int.ofNat 21284, Int.negSucc 14944,
    Int.ofNat 5061, Int.ofNat 345, Int.negSucc 1668, Int.ofNat 1274, Int.negSucc 663, Int.ofNat 271, Int.negSucc 96, Int.ofNat 26,
    Int.negSucc 8, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 914267615720, Int.negSucc 1802765653745, Int.ofNat 1726224439951, Int.negSucc 1599766119251, Int.ofNat 1420454065094, Int.negSucc 1182607207411, Int.ofNat 893225089931, Int.negSucc 588971929923,
    Int.ofNat 326916119298, Int.negSucc 149011125866, Int.ofNat 56910824414, Int.negSucc 21799620970, Int.ofNat 12237392850, Int.negSucc 10201396200, Int.ofNat 9451918265, Int.negSucc 8590567276,
    Int.ofNat 7419521775, Int.negSucc 5982026090, Int.ofNat 4342859517, Int.negSucc 2580762785, Int.ofNat 819553005, Int.ofNat 792685149, Int.negSucc 2125609058, Int.ofNat 3055831057,
    Int.negSucc 3517658309, Int.ofNat 3513336515, Int.negSucc 3123276185, Int.ofNat 2478824087, Int.negSucc 1753961926, Int.ofNat 1091988967, Int.negSucc 590448522, Int.ofNat 274207858,
    Int.negSucc 109304856, Int.ofNat 37179341, Int.negSucc 10900467, Int.ofNat 2836110, Int.negSucc 328963, Int.negSucc 326540, Int.ofNat 207398, Int.negSucc 69360,
    Int.negSucc 119280, Int.ofNat 424499, Int.negSucc 369136, Int.negSucc 120735, Int.ofNat 427791, Int.negSucc 222181, Int.negSucc 134548, Int.ofNat 231016,
    Int.negSucc 85389, Int.negSucc 61300, Int.ofNat 87687, Int.negSucc 38860, Int.negSucc 6763, Int.ofNat 20586, Int.negSucc 14230, Int.ofNat 4814,
    Int.ofNat 373, Int.negSucc 1668, Int.ofNat 1289, Int.negSucc 680, Int.ofNat 281, Int.negSucc 101, Int.ofNat 28, Int.negSucc 9,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.negSucc 155441440901, Int.ofNat 303315182729, Int.negSucc 281247976949, Int.ofNat 246504814557, Int.negSucc 202154141762, Int.ofNat 152707003912, Int.negSucc 104416904406, Int.ofNat 64139452744,
    Int.negSucc 36501363464, Int.ofNat 21454678881, Int.negSucc 15089726350, Int.ofNat 12767660170, Int.negSucc 11550243725, Int.ofNat 10297171386, Int.negSucc 8764874289, Int.ofNat 6959738372,
    Int.negSucc 4977611175, Int.ofNat 2941193626, Int.negSucc 993145061, Int.negSucc 720936527, Int.ofNat 2069529342, Int.negSucc 2968230643, Int.ofNat 3386325286, Int.negSucc 3361221249,
    Int.ofNat 2988955747, Int.negSucc 2404861168, Int.ofNat 1751396809, Int.negSucc 1149674364, Int.ofNat 675096948, Int.negSucc 351061001, Int.ofNat 160265248, Int.negSucc 63734591,
    Int.ofNat 21847137, Int.negSucc 6341145, Int.ofNat 1508395, Int.negSucc 120400, Int.negSucc 171172, Int.ofNat 18294, Int.ofNat 140124, Int.negSucc 203453,
    Int.ofNat 224940, Int.negSucc 88945, Int.negSucc 176064, Int.ofNat 272115, Int.negSucc 84474, Int.negSucc 141162, Int.ofNat 169759, Int.negSucc 43755,
    Int.negSucc 63807, Int.ofNat 74553, Int.negSucc 29688, Int.negSucc 8810, Int.ofNat 19514, Int.negSucc 13098, Int.ofNat 4341, Int.ofNat 456,
    Int.negSucc 1650, Int.ofNat 1274, Int.negSucc 680, Int.ofNat 286, Int.negSucc 103, Int.ofNat 29, Int.negSucc 9, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 19855685357, Int.negSucc 38480698135, Int.ofNat 34981596187, Int.negSucc 29740775532, Int.ofNat 23572228020, Int.negSucc 17426782526, Int.ofNat 12221398686, Int.negSucc 8539720516,
    Int.ofNat 6437294194, Int.negSucc 5472739506, Int.ofNat 5057463080, Int.negSucc 4756366531, Int.ofNat 4380412824, Int.negSucc 3876677237, Int.ofNat 3248856816, Int.negSucc 2519886382,
    Int.ofNat 1730866556, Int.negSucc 932459686, Int.ofNat 184389981, Int.ofNat 454855401, Int.negSucc 936088786, Int.ofNat 1230242360, Int.negSucc 1332395685, Int.ofNat 1266382454,
    Int.negSucc 1077959257, Int.ofNat 825958096, Int.negSucc 567594576, Int.ofNat 347359779, Int.negSucc 186728387, Int.ofNat 87352036, Int.negSucc 35229444, Int.ofNat 12192000,
    Int.negSucc 3516557, Int.ofNat 807097, Int.negSucc 105644, Int.ofNat 4835, Int.negSucc 101655, Int.ofNat 169853, Int.negSucc 136897, Int.ofNat 58952,
    Int.ofNat 49618, Int.negSucc 152556, Int.ofNat 138070, Int.ofNat 4933, Int.negSucc 126377, Int.ofNat 111148, Int.negSucc 9612, Int.negSucc 62185,
    Int.ofNat 60033, Int.negSucc 20218, Int.negSucc 10681, Int.ofNat 18061, Int.negSucc 11627, Int.ofNat 3695, Int.ofNat 578, Int.negSucc 1613,
    Int.ofNat 1236, Int.negSucc 663, Int.ofNat 281, Int.negSucc 103, Int.ofNat 30, Int.negSucc 10, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 2175810228, Int.ofNat 4210245705, Int.negSucc 3818319147, Int.ofNat 3257310389, Int.negSucc 2643930827, Int.ofNat 2091496244, Int.negSucc 1682879262, Int.ofNat 1438726061,
    Int.negSucc 1324464233, Int.ofNat 1274192930, Int.negSucc 1233505662, Int.ofNat 1171401587, Int.negSucc 1078044331, Int.ofNat 950813436, Int.negSucc 792667899, Int.ofNat 609839866,
    Int.negSucc 412567180, Int.ofNat 213987051, Int.negSucc 29224695, Int.negSucc 127046517, Int.ofNat 242753821, Int.negSucc 310897995, Int.ofNat 331000083, Int.negSucc 309717872,
    Int.ofNat 259161509, Int.negSucc 194533791, Int.ofNat 130195456, Int.negSucc 76912277, Int.ofNat 39321182, Int.negSucc 17172891, Int.ofNat 6269863, Int.negSucc 1900347,
    Int.ofNat 482140, Int.negSucc 138064, Int.ofNat 92641, Int.negSucc 113564, Int.ofNat 103856, Int.negSucc 38850, Int.negSucc 34981, Int.ofNat 83492,
    Int.negSucc 92321, Int.ofNat 40494, Int.ofNat 48921, Int.negSucc 96880, Int.ofNat 60362, Int.ofNat 14523, Int.negSucc 56327, Int.ofNat 45154,
    Int.negSucc 11349, Int.negSucc 12036, Int.ofNat 16246, Int.negSucc 9924, Int.ofNat 2938, Int.ofNat 721, Int.negSucc 1557, Int.ofNat 1173,
    Int.negSucc 632, Int.ofNat 271, Int.negSucc 101, Int.ofNat 29, Int.negSucc 10, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 223585761, Int.negSucc 434688212, Int.ofNat 401097591, Int.negSucc 355251704, Int.ofNat 309150157, Int.negSucc 272303667, Int.ofNat 249709009, Int.negSucc 239505453,
    Int.ofNat 236296612, Int.negSucc 233674227, Int.ofNat 227764943, Int.negSucc 216426839, Int.ofNat 199006984, Int.negSucc 175265540, Int.ofNat 145781953, Int.negSucc 111735028,
    Int.ofNat 75030440, Int.negSucc 38185180, Int.ofNat 4000793, Int.ofNat 24763485, Int.negSucc 45877509, Int.ofNat 58061206, Int.negSucc 61300547, Int.ofNat 56885831,
    Int.negSucc 47145922, Int.ofNat 34967269, Int.negSucc 23021776, Int.ofNat 13288833, Int.negSucc 6570752, Int.ofNat 2743265, Int.negSucc 954379, Int.ofNat 310996,
    Int.negSucc 132129, Int.ofNat 87029, Int.negSucc 61686, Int.ofNat 24381, Int.ofNat 24940, Int.negSucc 59042, Int.ofNat 59496, Int.negSucc 30730,
    Int.negSucc 15951, Int.ofNat 57585, Int.negSucc 61452, Int.ofNat 21163, Int.ofNat 28069, Int.negSucc 47031, Int.ofNat 31005, Int.negSucc 3810,
    Int.negSucc 12646, Int.ofNat 14135, Int.negSucc 8105, Int.ofNat 2143, Int.ofNat 860, Int.negSucc 1480, Int.ofNat 1089, Int.negSucc 587,
    Int.ofNat 252, Int.negSucc 96, Int.ofNat 28, Int.negSucc 9, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 22424072, Int.ofNat 43983516, Int.negSucc 41750337, Int.ofNat 38891257, Int.negSucc 36362136, Int.ofNat 34740330, Int.negSucc 34171279, Int.ofNat 34244878,
    Int.negSucc 34437856, Int.ofNat 34246968, Int.negSucc 33413259, Int.ofNat 31751043, Int.negSucc 29185785, Int.ofNat 25690437, Int.negSucc 21347077, Int.ofNat 16332067,
    Int.negSucc 10929623, Int.ofNat 5514478, Int.negSucc 499002, Int.negSucc 3706201, Int.ofNat 6774751, Int.negSucc 8522081, Int.ofNat 8952802, Int.negSucc 8263057,
    Int.ofNat 6806711, Int.negSucc 5013221, Int.ofNat 3274613, Int.negSucc 1880625, Int.ofNat 937334, Int.negSucc 412610, Int.ofNat 173294, Int.negSucc 82023,
    Int.ofNat 38233, Int.negSucc 5719, Int.negSucc 21601, Int.ofNat 39889, Int.negSucc 39818, Int.ofNat 19053, Int.ofNat 11210, Int.negSucc 36448,
    Int.ofNat 44569, Int.negSucc 28310, Int.negSucc 4843, Int.ofNat 32196, Int.negSucc 35730, Int.ofNat 18568, Int.ofNat 1926, Int.negSucc 12429,
    Int.ofNat 11831, Int.negSucc 6291, Int.ofNat 1376, Int.ofNat 975, Int.negSucc 1382, Int.ofNat 988, Int.negSucc 532, Int.ofNat 230,
    Int.negSucc 88, Int.ofNat 26, Int.negSucc 9, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
]
]

private def st_LHA_bx0_p8 : List (List Int) := [
  [
    Int.ofNat 2153263, Int.negSucc 4262568, Int.ofNat 4152095, Int.negSucc 4030724, Int.ofNat 3953005, Int.negSucc 3946672, Int.ofNat 3997905, Int.negSucc 4067611,
    Int.ofNat 4111470, Int.negSucc 4096991, Int.ofNat 4001150, Int.negSucc 3807286, Int.ofNat 3504868, Int.negSucc 3091491, Int.ofNat 2576508, Int.negSucc 1980248,
    Int.ofNat 1338059, Int.negSucc 692260, Int.ofNat 94069, Int.ofNat 409749, Int.negSucc 779136, Int.ofNat 993636, Int.negSucc 1052993, Int.ofNat 980827,
    Int.negSucc 818765, Int.ofNat 615754, Int.negSucc 416925, Int.ofNat 254747, Int.negSucc 139240, Int.ofNat 66901, Int.negSucc 23845, Int.negSucc 3315,
    Int.ofNat 20577, Int.negSucc 27199, Int.ofNat 22824, Int.negSucc 8411, Int.negSucc 11521, Int.ofNat 27842, Int.negSucc 32521, Int.ofNat 23158,
    Int.negSucc 3133, Int.negSucc 18341, Int.ofNat 29307, Int.negSucc 24089, Int.ofNat 8557, Int.ofNat 5688, Int.negSucc 11448, Int.ofNat 9466,
    Int.negSucc 4589, Int.ofNat 694, Int.ofNat 1048, Int.negSucc 1264, Int.ofNat 878, Int.negSucc 469, Int.ofNat 203, Int.negSucc 77,
    Int.ofNat 24, Int.negSucc 8, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 208044, Int.ofNat 416026, Int.negSucc 412298, Int.ofNat 412751, Int.negSucc 415119, Int.ofNat 424426, Int.negSucc 433937, Int.ofNat 444813,
    Int.negSucc 449697, Int.ofNat 450048, Int.negSucc 440106, Int.ofNat 421262, Int.negSucc 389574, Int.ofNat 346815, Int.negSucc 292133, Int.ofNat 228531,
    Int.negSucc 158979, Int.ofNat 87711, Int.negSucc 20557, Int.negSucc 38294, Int.ofNat 83267, Int.negSucc 112593, Int.ofNat 124338, Int.negSucc 120804,
    Int.ofNat 104685, Int.negSucc 80867, Int.ofNat 54016, Int.negSucc 28442, Int.ofNat 6946, Int.ofNat 8126, Int.negSucc 16063, Int.ofNat 16550,
    Int.negSucc 9992, Int.negSucc 1364, Int.ofNat 13766, Int.negSucc 22915, Int.ofNat 24629, Int.negSucc 17269, Int.ofNat 3321, Int.ofNat 11776,
    Int.negSucc 21829, Int.ofNat 22329, Int.negSucc 13602, Int.ofNat 1310, Int.ofNat 7584, Int.negSucc 9883, Int.ofNat 7182, Int.negSucc 3087,
    Int.ofNat 135, Int.ofNat 1072, Int.negSucc 1130, Int.ofNat 760, Int.negSucc 404, Int.ofNat 176, Int.negSucc 68, Int.ofNat 20,
    Int.negSucc 7, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 25855, Int.negSucc 51882, Int.ofNat 52366, Int.negSucc 53370, Int.ofNat 54746, Int.negSucc 56607, Int.ofNat 58297, Int.negSucc 59981,
    Int.ofNat 60661, Int.negSucc 60811, Int.ofNat 59140, Int.negSucc 56472, Int.ofNat 51387, Int.negSucc 45116, Int.ofNat 36453, Int.negSucc 27022,
    Int.ofNat 16195, Int.negSucc 5765, Int.negSucc 4145, Int.ofNat 12038, Int.negSucc 17344, Int.ofNat 19440, Int.negSucc 18036, Int.ofNat 13790,
    Int.negSucc 7298, Int.ofNat 257, Int.ofNat 5954, Int.negSucc 9690, Int.ofNat 9934, Int.negSucc 6342, Int.negSucc 323, Int.ofNat 8476,
    Int.negSucc 15743, Int.ofNat 19598, Int.negSucc 18374, Int.ofNat 11765, Int.negSucc 1329, Int.negSucc 9592, Int.ofNat 17166, Int.negSucc 18760,
    Int.ofNat 14014, Int.negSucc 5295, Int.negSucc 3222, Int.ofNat 7934, Int.negSucc 7979, Int.ofNat 5108, Int.negSucc 1847, Int.negSucc 277,
    Int.ofNat 1047, Int.negSucc 985, Int.ofNat 642, Int.negSucc 339, Int.ofNat 146, Int.negSucc 57, Int.ofNat 17, Int.negSucc 7,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 4276, Int.negSucc 9680, Int.ofNat 8478, Int.negSucc 9479, Int.ofNat 8197, Int.negSucc 8993, Int.ofNat 7652, Int.negSucc 8174,
    Int.ofNat 6830, Int.negSucc 7014, Int.ofNat 5752, Int.negSucc 5562, Int.ofNat 4469, Int.negSucc 3887, Int.ofNat 2961, Int.negSucc 1946,
    Int.ofNat 1020, Int.ofNat 497, Int.negSucc 1699, Int.ofNat 3671, Int.negSucc 5191, Int.ofNat 7112, Int.negSucc 8261, Int.ofNat 8902,
    Int.negSucc 8216, Int.ofNat 6115, Int.negSucc 2450, Int.negSucc 2478, Int.ofNat 7940, Int.negSucc 12855, Int.ofNat 15956, Int.negSucc 16174,
    Int.ofNat 12941, Int.negSucc 6629, Int.negSucc 1440, Int.ofNat 9230, Int.negSucc 14525, Int.ofNat 15721, Int.negSucc 12602, Int.ofNat 6444,
    Int.ofNat 387, Int.negSucc 5416, Int.ofNat 7190, Int.negSucc 5991, Int.ofNat 3345, Int.negSucc 889, Int.negSucc 548, Int.ofNat 975,
    Int.negSucc 836, Int.ofNat 528, Int.negSucc 277, Int.ofNat 119, Int.negSucc 47, Int.ofNat 14, Int.negSucc 6, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1119, Int.ofNat 3348, Int.negSucc 2565, Int.ofNat 3974, Int.negSucc 3455, Int.ofNat 5022, Int.negSucc 4622, Int.ofNat 6097,
    Int.negSucc 5609, Int.ofNat 6655, Int.negSucc 5847, Int.ofNat 6122, Int.negSucc 4844, Int.ofNat 4149, Int.negSucc 2449, Int.ofNat 938,
    Int.ofNat 811, Int.negSucc 2509, Int.ofNat 3592, Int.negSucc 4462, Int.ofNat 4050, Int.negSucc 3139, Int.ofNat 800, Int.ofNat 2050,
    Int.negSucc 5716, Int.ofNat 9260, Int.negSucc 12331, Int.ofNat 14103, Int.negSucc 14079, Int.ofNat 11899, Int.negSucc 7670, Int.ofNat 1944,
    Int.ofNat 4242, Int.negSucc 9599, Int.ofNat 12877, Int.negSucc 13282, Int.ofNat 10750, Int.negSucc 6111, Int.ofNat 810, Int.ofNat 3553,
    Int.negSucc 5852, Int.ofNat 5820, Int.negSucc 4138, Int.ofNat 1943, Int.negSucc 211, Int.negSucc 687, Int.ofNat 869, Int.negSucc 690,
    Int.ofNat 423, Int.negSucc 219, Int.ofNat 94, Int.negSucc 38, Int.ofNat 11, Int.negSucc 5, Int.negSucc 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9474, Int.ofNat 18791, Int.negSucc 18568, Int.ofNat 18017, Int.negSucc 17412, Int.ofNat 16437, Int.negSucc 15443, Int.ofNat 14032,
    Int.negSucc 12665, Int.ofNat 10861, Int.negSucc 9188, Int.ofNat 7104, Int.negSucc 5244, Int.ofNat 3050, Int.negSucc 1135, Int.negSucc 1005,
    Int.ofNat 2899, Int.negSucc 4917, Int.ofNat 6785, Int.negSucc 8661, Int.ofNat 10439, Int.negSucc 12003, Int.ofNat 13290, Int.negSucc 13953,
    Int.ofNat 13881, Int.negSucc 12715, Int.ofNat 10406, Int.negSucc 6922, Int.ofNat 2559, Int.ofNat 2185, Int.negSucc 6615, Int.ofNat 9959,
    Int.negSucc 11588, Int.ofNat 11161, Int.negSucc 8807, Int.ofNat 5098, Int.negSucc 978, Int.negSucc 2549, Int.ofNat 4692, Int.negSucc 5172,
    Int.ofNat 4239, Int.negSucc 2573, Int.ofNat 914, Int.ofNat 220, Int.negSucc 720, Int.ofNat 743, Int.negSucc 553, Int.ofNat 328,
    Int.negSucc 169, Int.ofNat 73, Int.negSucc 29, Int.ofNat 8, Int.negSucc 4, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6245, Int.negSucc 13075, Int.ofNat 12330, Int.negSucc 12720, Int.ofNat 11773, Int.negSucc 11867, Int.ofNat 10627, Int.negSucc 10270,
    Int.ofNat 8634, Int.negSucc 7662, Int.ofNat 5571, Int.negSucc 3901, Int.ofNat 1415, Int.ofNat 858, Int.negSucc 3496, Int.ofNat 6028,
    Int.negSucc 8374, Int.ofNat 10559, Int.negSucc 12033, Int.ofNat 13144, Int.negSucc 13190, Int.ofNat 12633, Int.negSucc 10955, Int.ofNat 8588,
    Int.negSucc 5406, Int.ofNat 1812, Int.ofNat 1938, Int.negSucc 5416, Int.ofNat 8185, Int.negSucc 9873, Int.ofNat 10202, Int.negSucc 9126,
    Int.ofNat 6834, Int.negSucc 3784, Int.ofNat 572, Int.ofNat 2152, Int.negSucc 3907, Int.ofNat 4465, Int.negSucc 3955, Int.ofNat 2751,
    Int.negSucc 1367, Int.ofNat 224, Int.ofNat 449, Int.negSucc 679, Int.ofNat 609, Int.negSucc 428, Int.ofNat 249, Int.negSucc 127,
    Int.ofNat 54, Int.negSucc 22, Int.ofNat 5, Int.negSucc 4, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5380, Int.negSucc 10188, Int.ofNat 10666, Int.negSucc 10006, Int.ofNat 10389, Int.negSucc 9663, Int.ofNat 9956, Int.negSucc 9209,
    Int.ofNat 9419, Int.negSucc 8722, Int.ofNat 8860, Int.negSucc 8285, Int.ofNat 8336, Int.negSucc 7911, Int.ofNat 7800, Int.negSucc 7424,
    Int.ofNat 6983, Int.negSucc 6405, Int.ofNat 5399, Int.negSucc 4284, Int.ofNat 2558, Int.negSucc 752, Int.negSucc 1538, Int.ofNat 3730,
    Int.negSucc 5936, Int.ofNat 7669, Int.negSucc 8825, Int.ofNat 9121, Int.negSucc 8511, Int.ofNat 7021, Int.negSucc 4866, Int.ofNat 2355,
    Int.ofNat 98, Int.negSucc 2122, Int.ofNat 3413, Int.negSucc 3860, Int.ofNat 3519, Int.negSucc 2639, Int.ofNat 1535, Int.negSucc 529,
    Int.negSucc 182, Int.ofNat 530, Int.negSucc 591, Int.ofNat 480, Int.negSucc 323, Int.ofNat 181, Int.negSucc 93, Int.ofNat 38,
    Int.negSucc 17, Int.ofNat 3, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHA_bx0_p9 : List (List Int) := [
  [
    Int.negSucc 10216, Int.ofNat 20262, Int.negSucc 20236, Int.ofNat 19858, Int.negSucc 19600, Int.ofNat 18948, Int.negSucc 18376, Int.ofNat 17361,
    Int.negSucc 16381, Int.ofNat 14932, Int.negSucc 13484, Int.ofNat 11599, Int.negSucc 9709, Int.ofNat 7488, Int.negSucc 5293, Int.ofNat 2942,
    Int.negSucc 682, Int.negSucc 1519, Int.ofNat 3553, Int.negSucc 5331, Int.ofNat 6849, Int.negSucc 7954, Int.ofNat 8693, Int.negSucc 8914,
    Int.ofNat 8664, Int.negSucc 7865, Int.ofNat 6588, Int.negSucc 4902, Int.ofNat 2960, Int.negSucc 973, Int.negSucc 836, Int.ofNat 2241,
    Int.negSucc 3101, Int.ofNat 3349, Int.negSucc 3057, Int.ofNat 2366, Int.negSucc 1500, Int.ofNat 660, Int.negSucc 13, Int.negSucc 377,
    Int.ofNat 514, Int.negSucc 484, Int.ofNat 363, Int.negSucc 235, Int.ofNat 129, Int.negSucc 67, Int.ofNat 27, Int.negSucc 13,
    Int.ofNat 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5241, Int.negSucc 10651, Int.ofNat 10364, Int.negSucc 10393, Int.ofNat 9956, Int.negSucc 9786, Int.ofNat 9133, Int.negSucc 8675,
    Int.ofNat 7729, Int.negSucc 6891, Int.ofNat 5606, Int.negSucc 4356, Int.ofNat 2765, Int.negSucc 1177, Int.negSucc 557, Int.ofNat 2253,
    Int.negSucc 3841, Int.ofNat 5281, Int.negSucc 6362, Int.ofNat 7150, Int.negSucc 7421, Int.ofNat 7301, Int.negSucc 6666, Int.ofNat 5671,
    Int.negSucc 4334, Int.ofNat 2814, Int.negSucc 1242, Int.negSucc 237, Int.ofNat 1473, Int.negSucc 2368, Int.ofNat 2843, Int.negSucc 2903,
    Int.ofNat 2590, Int.negSucc 2024, Int.ofNat 1330, Int.negSucc 658, Int.ofNat 105, Int.ofNat 254, Int.negSucc 428, Int.ofNat 444,
    Int.negSucc 374, Int.ofNat 263, Int.negSucc 166, Int.ofNat 89, Int.negSucc 45, Int.ofNat 18, Int.negSucc 10, Int.ofNat 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1928, Int.negSucc 3628, Int.ofNat 3857, Int.negSucc 3626, Int.ofNat 3851, Int.negSucc 3629, Int.ofNat 3847, Int.negSucc 3650,
    Int.ofNat 3857, Int.negSucc 3706, Int.ofNat 3900, Int.negSucc 3820, Int.ofNat 3987, Int.negSucc 3977, Int.ofNat 4082, Int.negSucc 4094,
    Int.ofNat 4060, Int.negSucc 3982, Int.ofNat 3708, Int.negSucc 3393, Int.ofNat 2805, Int.negSucc 2171, Int.ofNat 1306, Int.negSucc 439,
    Int.negSucc 489, Int.ofNat 1304, Int.negSucc 1977, Int.ofNat 2405, Int.negSucc 2572, Int.ofNat 2465, Int.negSucc 2135, Int.ofNat 1646,
    Int.negSucc 1095, Int.ofNat 561, Int.negSucc 123, Int.negSucc 187, Int.ofNat 349, Int.negSucc 396, Int.ofNat 353, Int.negSucc 276,
    Int.ofNat 184, Int.negSucc 113, Int.ofNat 59, Int.negSucc 30, Int.ofNat 10, Int.negSucc 6, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5045, Int.ofNat 9940, Int.negSucc 10020, Int.ofNat 9795, Int.negSucc 9783, Int.ofNat 9455, Int.negSucc 9307, Int.ofNat 8833,
    Int.negSucc 8499, Int.ofNat 7848, Int.negSucc 7294, Int.ofNat 6470, Int.negSucc 5710, Int.ofNat 4766, Int.negSucc 3866, Int.ofNat 2901,
    Int.negSucc 1976, Int.ofNat 1102, Int.negSucc 271, Int.negSucc 426, Int.ofNat 1075, Int.negSucc 1560, Int.ofNat 1979, Int.negSucc 2239,
    Int.ofNat 2397, Int.negSucc 2407, Int.ofNat 2288, Int.negSucc 2042, Int.ofNat 1688, Int.negSucc 1271, Int.ofNat 828, Int.negSucc 423,
    Int.ofNat 80, Int.ofNat 157, Int.negSucc 297, Int.ofNat 341, Int.negSucc 325, Int.ofNat 263, Int.negSucc 193, Int.ofNat 124,
    Int.negSucc 75, Int.ofNat 38, Int.negSucc 19, Int.ofNat 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3911, Int.negSucc 7792, Int.ofNat 7760, Int.negSucc 7656, Int.ofNat 7540, Int.negSucc 7332, Int.ofNat 7090, Int.negSucc 6734,
    Int.ofNat 6319, Int.negSucc 5775, Int.ofNat 5160, Int.negSucc 4422, Int.ofNat 3624, Int.negSucc 2747, Int.ofNat 1850, Int.negSucc 952,
    Int.ofNat 98, Int.ofNat 663, Int.negSucc 1313, Int.ofNat 1800, Int.negSucc 2139, Int.ofNat 2294, Int.negSucc 2307, Int.ofNat 2173,
    Int.negSucc 1945, Int.ofNat 1632, Int.negSucc 1284, Int.ofNat 916, Int.negSucc 572, Int.ofNat 262, Int.negSucc 18, Int.negSucc 160,
    Int.ofNat 260, Int.negSucc 301, Int.ofNat 284, Int.negSucc 244, Int.ofNat 183, Int.negSucc 129, Int.ofNat 79, Int.negSucc 48,
    Int.ofNat 23, Int.negSucc 13, Int.ofNat 3, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1390, Int.ofNat 2804, Int.negSucc 2752, Int.ofNat 2743, Int.negSucc 2655, Int.ofNat 2599, Int.negSucc 2457, Int.ofNat 2332,
    Int.negSucc 2115, Int.ofNat 1898, Int.negSucc 1596, Int.ofNat 1282, Int.negSucc 904, Int.ofNat 517, Int.negSucc 107, Int.negSucc 293,
    Int.ofNat 656, Int.negSucc 981, Int.ofNat 1215, Int.negSucc 1380, Int.ofNat 1425, Int.negSucc 1395, Int.ofNat 1259, Int.negSucc 1069,
    Int.ofNat 827, Int.negSucc 576, Int.ofNat 329, Int.negSucc 117, Int.negSucc 55, Int.ofNat 169, Int.negSucc 239, Int.ofNat 260,
    Int.negSucc 251, Int.ofNat 213, Int.negSucc 171, Int.ofNat 122, Int.negSucc 84, Int.ofNat 48, Int.negSucc 30, Int.ofNat 13,
    Int.negSucc 9, Int.ofNat 1, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 388, Int.ofNat 734, Int.negSucc 775, Int.ofNat 730, Int.negSucc 767, Int.ofNat 722, Int.negSucc 755, Int.ofNat 708,
    Int.negSucc 735, Int.ofNat 690, Int.negSucc 710, Int.ofNat 673, Int.negSucc 685, Int.ofNat 660, Int.negSucc 663, Int.ofNat 645,
    Int.negSucc 632, Int.ofNat 613, Int.negSucc 575, Int.ofNat 533, Int.negSucc 461, Int.ofNat 382, Int.negSucc 278, Int.ofNat 171,
    Int.negSucc 60, Int.negSucc 43, Int.ofNat 125, Int.negSucc 190, Int.ofNat 220, Int.negSucc 231, Int.ofNat 213, Int.negSucc 187,
    Int.ofNat 147, Int.negSucc 113, Int.ofNat 76, Int.negSucc 51, Int.ofNat 29, Int.negSucc 17, Int.ofNat 8, Int.negSucc 5,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 977, Int.negSucc 1929, Int.ofNat 1943, Int.negSucc 1898, Int.ofNat 1893, Int.negSucc 1827, Int.ofNat 1793, Int.negSucc 1696,
    Int.ofNat 1625, Int.negSucc 1493, Int.ofNat 1377, Int.negSucc 1214, Int.ofNat 1058, Int.negSucc 877, Int.ofNat 702, Int.negSucc 529,
    Int.ofNat 362, Int.negSucc 223, Int.ofNat 90, Int.ofNat 2, Int.negSucc 88, Int.ofNat 135, Int.negSucc 183, Int.ofNat 201,
    Int.negSucc 219, Int.ofNat 219, Int.negSucc 218, Int.ofNat 201, Int.negSucc 184, Int.ofNat 154, Int.negSucc 127, Int.ofNat 95,
    Int.negSucc 71, Int.ofNat 45, Int.negSucc 31, Int.ofNat 15, Int.negSucc 11, Int.ofNat 3, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHA_bx0_M : List (List Int) := st_LHA_bx0_p0 ++ st_LHA_bx0_p1 ++ st_LHA_bx0_p2 ++ st_LHA_bx0_p3 ++ st_LHA_bx0_p4 ++ st_LHA_bx0_p5 ++ st_LHA_bx0_p6 ++ st_LHA_bx0_p7 ++ st_LHA_bx0_p8 ++ st_LHA_bx0_p9
def st_LHA_bx0 : List (List Int) × Nat := (st_LHA_bx0_M, 1655832213791541333)
private theorem cert_LHA_bx0_join :
    bTube2DEq (bsSum4IntTube2D st_LHA_bxc0 st_LHA_bxc1 st_LHA_bxc2 st_LHA_bxc3) st_LHA_bx0 = true := by decide +kernel

theorem cert_LHA_bx0 :
    bTube2DEq (fStageBCxHalf false 0 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs) st_LHA_bx0 = true := by
  unfold fStageBCxHalf
  simp only [Nat.add_eq, Nat.reduceAdd]
  with_reducible rw [eq_of_bTube2DEq cert_LHA_bxc0, eq_of_bTube2DEq cert_LHA_bxc1, eq_of_bTube2DEq cert_LHA_bxc2, eq_of_bTube2DEq cert_LHA_bxc3]
  exact cert_LHA_bx0_join

end TruthMines.UnconditionalPrimeGaps

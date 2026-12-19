import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_C2b0

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc5_p0 : List (List Int) := [
  [
    Int.ofNat 5355447551337, Int.negSucc 9447232403431, Int.ofNat 6277850525852, Int.negSucc 2663909848566, Int.ofNat 2140385516, Int.ofNat 1115532024255, Int.negSucc 1003102620719, Int.ofNat 407651532727,
    Int.ofNat 67959181750, Int.negSucc 227369140401, Int.ofNat 174667405749, Int.negSucc 75694063612, Int.ofNat 15589187485, Int.ofNat 2663775905, Int.negSucc 3024422700, Int.ofNat 1004176515,
    Int.negSucc 238799454, Int.ofNat 104305355, Int.negSucc 46314688, Int.ofNat 2586845, Int.ofNat 9528317, Int.negSucc 4135449, Int.negSucc 1445733, Int.ofNat 1280902,
    Int.ofNat 890441, Int.negSucc 937955, Int.negSucc 18142, Int.ofNat 1155224, Int.negSucc 519297, Int.ofNat 10373, Int.ofNat 381859, Int.negSucc 831252,
    Int.negSucc 218446, Int.ofNat 131182, Int.negSucc 451360, Int.ofNat 334296, Int.ofNat 752961, Int.negSucc 347605, Int.negSucc 654224, Int.ofNat 211197,
    Int.ofNat 490379, Int.ofNat 35569, Int.negSucc 168907, Int.negSucc 23926, Int.ofNat 41479, Int.negSucc 22802, Int.negSucc 52414, Int.negSucc 17865,
    Int.ofNat 13807, Int.ofNat 12716, Int.ofNat 466, Int.negSucc 3570, Int.negSucc 370, Int.ofNat 2651, Int.ofNat 2703, Int.ofNat 1178,
    Int.negSucc 96, Int.negSucc 459, Int.negSucc 362, Int.negSucc 173, Int.negSucc 48, Int.negSucc 6, Int.ofNat 5, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1185373379123, Int.negSucc 2409117653735, Int.ofNat 2445277078453, Int.negSucc 2309594323202, Int.ofNat 1890368013423, Int.negSucc 1243076416911, Int.ofNat 567580938584, Int.negSucc 72648743598,
    Int.negSucc 154796336929, Int.ofNat 172332898226, Int.negSucc 101819376848, Int.ofNat 36059127630, Int.negSucc 4868705805, Int.negSucc 2059815594, Int.ofNat 1177809128, Int.negSucc 182592841,
    Int.ofNat 14475152, Int.negSucc 37788599, Int.ofNat 21574445, Int.ofNat 1338530, Int.negSucc 6972147, Int.ofNat 2063716, Int.ofNat 2859625, Int.negSucc 3477386,
    Int.ofNat 1356450, Int.ofNat 701416, Int.negSucc 648628, Int.ofNat 1432841, Int.negSucc 455032, Int.ofNat 212139, Int.ofNat 374822, Int.negSucc 1619047,
    Int.negSucc 231894, Int.ofNat 154668, Int.negSucc 970957, Int.ofNat 771585, Int.ofNat 1506164, Int.negSucc 761848, Int.negSucc 1292748, Int.ofNat 457798,
    Int.ofNat 969206, Int.ofNat 56739, Int.negSucc 333111, Int.negSucc 44787, Int.ofNat 81791, Int.negSucc 47466, Int.negSucc 103895, Int.negSucc 34624,
    Int.ofNat 27010, Int.ofNat 25772, Int.ofNat 795, Int.negSucc 7292, Int.negSucc 619, Int.ofNat 5317, Int.ofNat 5421, Int.ofNat 2288,
    Int.negSucc 174, Int.negSucc 932, Int.negSucc 724, Int.negSucc 336, Int.negSucc 101, Int.negSucc 8, Int.ofNat 9, Int.ofNat 7,
    Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10044596558032, Int.ofNat 17631439487576, Int.negSucc 11486135880269, Int.ofNat 4527370353310, Int.ofNat 525028133624, Int.negSucc 2553305166960, Int.ofNat 2207445269918, Int.negSucc 956658432509,
    Int.negSucc 32228865691, Int.ofNat 386902572948, Int.negSucc 313806133360, Int.ofNat 137268323666, Int.negSucc 26841584891, Int.negSucc 6639266669, Int.ofNat 6568113767, Int.negSucc 2163805436,
    Int.ofNat 459641958, Int.negSucc 173212703, Int.ofNat 86962152, Int.negSucc 11217101, Int.negSucc 16221371, Int.ofNat 8059827, Int.ofNat 4164867, Int.negSucc 6081972,
    Int.ofNat 1635678, Int.ofNat 1634934, Int.negSucc 976970, Int.ofNat 1118735, Int.negSucc 229193, Int.ofNat 295110, Int.ofNat 179202, Int.negSucc 1610620,
    Int.negSucc 115148, Int.ofNat 96476, Int.negSucc 986281, Int.ofNat 858536, Int.ofNat 1478591, Int.negSucc 837787, Int.negSucc 1265105, Int.ofNat 509764,
    Int.ofNat 957581, Int.ofNat 30262, Int.negSucc 332652, Int.negSucc 37161, Int.ofNat 81163, Int.negSucc 50828, Int.negSucc 103327, Int.negSucc 32450,
    Int.ofNat 27678, Int.ofNat 25513, Int.ofNat 285, Int.negSucc 7336, Int.negSucc 418, Int.ofNat 5391, Int.ofNat 5390, Int.ofNat 2199,
    Int.negSucc 208, Int.negSucc 942, Int.negSucc 718, Int.negSucc 326, Int.negSucc 98, Int.negSucc 6, Int.ofNat 8, Int.ofNat 7,
    Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3635496031099, Int.ofNat 7439856545399, Int.negSucc 7605177088590, Int.ofNat 7080329177196, Int.negSucc 5514350285293, Int.ofNat 3264217999117, Int.negSucc 1137067445084, Int.negSucc 208368750601,
    Int.ofNat 649953368495, Int.negSucc 517819478971, Int.ofNat 235639459488, Int.negSucc 46460791536, Int.negSucc 17358656660, Int.ofNat 17372482478, Int.negSucc 6245601549, Int.ofNat 1032258668,
    Int.negSucc 132981656, Int.ofNat 134937258, Int.negSucc 61838015, Int.negSucc 10437873, Int.ofNat 20780151, Int.negSucc 4929206, Int.negSucc 4523464, Int.ofNat 1882965,
    Int.ofNat 2694714, Int.negSucc 1993228, Int.negSucc 192967, Int.ofNat 2364840, Int.negSucc 1048625, Int.ofNat 30875, Int.ofNat 597400, Int.negSucc 1661453,
    Int.negSucc 311399, Int.ofNat 188755, Int.negSucc 848739, Int.ofNat 833040, Int.ofNat 1393738, Int.negSucc 863272, Int.negSucc 1223947, Int.ofNat 550507,
    Int.ofNat 951121, Int.ofNat 535, Int.negSucc 340280, Int.negSucc 26347, Int.ofNat 81990, Int.negSucc 54888, Int.negSucc 103770, Int.negSucc 29404,
    Int.ofNat 30188, Int.ofNat 24223, Int.negSucc 528, Int.negSucc 7192, Int.negSucc 183, Int.ofNat 5551, Int.ofNat 5272, Int.ofNat 2123,
    Int.negSucc 313, Int.negSucc 940, Int.negSucc 700, Int.negSucc 322, Int.negSucc 85, Int.negSucc 8, Int.ofNat 10, Int.ofNat 6,
    Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8643730324664, Int.negSucc 15127360271488, Int.ofNat 9688370892479, Int.negSucc 3439651120924, Int.negSucc 1204406111722, Int.ofNat 3140407405708, Int.negSucc 2817765144196, Int.ofNat 1513047373639,
    Int.negSucc 353780707728, Int.negSucc 202592872826, Int.ofNat 270851491006, Int.negSucc 151285629753, Int.ofNat 44889713817, Int.negSucc 1082294328, Int.negSucc 5271729062, Int.ofNat 2295479186,
    Int.negSucc 433208907, Int.ofNat 68105476, Int.negSucc 52145072, Int.ofNat 24575810, Int.ofNat 983650, Int.negSucc 6964662, Int.ofNat 3098805, Int.negSucc 203395,
    Int.ofNat 481209, Int.negSucc 486930, Int.ofNat 322111, Int.ofNat 1502414, Int.negSucc 989449, Int.ofNat 427414, Int.ofNat 276132, Int.negSucc 1775306,
    Int.negSucc 59584, Int.ofNat 136584, Int.negSucc 891677, Int.ofNat 984652, Int.ofNat 1335127, Int.negSucc 1014979, Int.negSucc 1159454, Int.ofNat 662611,
    Int.ofNat 921681, Int.negSucc 60362, Int.negSucc 337472, Int.negSucc 7764, Int.ofNat 79734, Int.negSucc 62791, Int.negSucc 102157, Int.negSucc 24049,
    Int.ofNat 31564, Int.ofNat 23240, Int.negSucc 1568, Int.negSucc 7212, Int.ofNat 268, Int.ofNat 5710, Int.ofNat 5177, Int.ofNat 1922,
    Int.negSucc 393, Int.negSucc 953, Int.negSucc 684, Int.negSucc 299, Int.negSucc 78, Int.negSucc 4, Int.ofNat 10, Int.ofNat 6,
    Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 5014052879689, Int.negSucc 10304316005610, Int.ofNat 10641838811233, Int.negSucc 10036840503347, Int.ofNat 7933918324730, Int.negSucc 4782274235981, Int.ofNat 1714822308684, Int.ofNat 288362107170,
    Int.negSucc 988752766254, Int.ofNat 820431203825, Int.negSucc 396313640530, Int.ofNat 93975835585, Int.ofNat 18383058147, Int.negSucc 25626180017, Int.ofNat 9907566426, Int.negSucc 1525406226,
    Int.negSucc 14244344, Int.negSucc 104317572, Int.ofNat 95795119, Int.negSucc 6049141, Int.negSucc 24755828, Int.ofNat 11261934, Int.ofNat 5086300, Int.negSucc 7466787,
    Int.ofNat 2056229, Int.ofNat 1763156, Int.negSucc 817130, Int.ofNat 883712, Int.negSucc 331037, Int.ofNat 480997, Int.negSucc 240459, Int.negSucc 1637059,
    Int.ofNat 206284, Int.negSucc 57340, Int.negSucc 854901, Int.ofNat 1207149, Int.ofNat 1185710, Int.negSucc 1199357, Int.negSucc 1033208, Int.ofNat 792777,
    Int.ofNat 863334, Int.negSucc 131325, Int.negSucc 326540, Int.ofNat 13592, Int.ofNat 74841, Int.negSucc 72154, Int.negSucc 99042, Int.negSucc 17496,
    Int.ofNat 32877, Int.ofNat 22076, Int.negSucc 2919, Int.negSucc 7200, Int.ofNat 884, Int.ofNat 5896, Int.ofNat 5027, Int.ofNat 1662,
    Int.negSucc 475, Int.negSucc 974, Int.negSucc 659, Int.negSucc 271, Int.negSucc 73, Int.ofNat 2, Int.ofNat 9, Int.ofNat 7,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6737161662914, Int.ofNat 11813752713010, Int.negSucc 7552469629706, Int.ofNat 2461087987296, Int.ofNat 1577916082682, Int.negSucc 3491280027257, Int.ofNat 3376394445363, Int.negSucc 2154019280346,
    Int.ofNat 851619407980, Int.negSucc 50178478983, Int.negSucc 209586359304, Int.ofNat 171642739879, Int.negSucc 71808442112, Int.ofNat 12960052428, Int.ofNat 3111545960, Int.negSucc 2442869225,
    Int.ofNat 403581063, Int.ofNat 89084856, Int.negSucc 11394628, Int.negSucc 31916209, Int.ofNat 14832171, Int.ofNat 2594110, Int.negSucc 5152674, Int.negSucc 202190,
    Int.ofNat 3652220, Int.negSucc 1708506, Int.negSucc 103485, Int.ofNat 1922726, Int.negSucc 1081444, Int.ofNat 303765, Int.negSucc 10540, Int.negSucc 1655121,
    Int.ofNat 134009, Int.negSucc 26966, Int.negSucc 672891, Int.ofNat 1261410, Int.ofNat 983352, Int.negSucc 1300603, Int.negSucc 888633, Int.ofNat 897418,
    Int.ofNat 802330, Int.negSucc 202185, Int.negSucc 318992, Int.ofNat 38155, Int.ofNat 69551, Int.negSucc 81796, Int.negSucc 96045, Int.negSucc 10172,
    Int.ofNat 35716, Int.ofNat 19528, Int.negSucc 4503, Int.negSucc 6798, Int.ofNat 1524, Int.ofNat 6098, Int.ofNat 4773, Int.ofNat 1429,
    Int.negSucc 628, Int.negSucc 969, Int.negSucc 621, Int.negSucc 251, Int.negSucc 55, Int.ofNat 2, Int.ofNat 11, Int.ofNat 6,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4990098096544, Int.ofNat 10269552366450, Int.negSucc 10643654052916, Int.ofNat 10082184107319, Int.negSucc 7995545617220, Int.ofNat 4804907477490, Int.negSucc 1654320385260, Int.negSucc 426581265119,
    Int.ofNat 1152225231472, Int.negSucc 950641679651, Int.ofNat 467202605597, Int.negSucc 116514133775, Int.negSucc 18470700230, Int.ofNat 29568118040, Int.negSucc 11491701741, Int.ofNat 1418130368,
    Int.ofNat 321722324, Int.ofNat 20503030, Int.negSucc 112694717, Int.ofNat 23102064, Int.ofNat 18715745, Int.negSucc 11623715, Int.negSucc 1141587, Int.ofNat 3078705,
    Int.ofNat 1329821, Int.negSucc 2323396, Int.ofNat 1107378, Int.ofNat 1628342, Int.negSucc 1477897, Int.ofNat 548079, Int.negSucc 177123, Int.negSucc 1694356,
    Int.ofNat 291457, Int.negSucc 69455, Int.negSucc 546566, Int.ofNat 1379835, Int.ofNat 745545, Int.negSucc 1439146, Int.negSucc 691986, Int.ofNat 1024275,
    Int.ofNat 705934, Int.negSucc 286580, Int.negSucc 296724, Int.ofNat 66888, Int.ofNat 59225, Int.negSucc 93220, Int.negSucc 90489, Int.negSucc 1072,
    Int.ofNat 37517, Int.ofNat 16502, Int.negSucc 6028, Int.negSucc 6308, Int.ofNat 2285, Int.ofNat 6282, Int.ofNat 4468, Int.ofNat 1123,
    Int.negSucc 767, Int.negSucc 958, Int.negSucc 581, Int.negSucc 222, Int.negSucc 40, Int.ofNat 4, Int.ofNat 11, Int.ofNat 5,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc5_p1 : List (List Int) := [
  [
    Int.ofNat 4499929378125, Int.negSucc 7830873662339, Int.ofNat 4796894341746, Int.negSucc 1092999266406, Int.negSucc 1932462390155, Int.ofNat 3408132701411, Int.negSucc 3283218934400, Int.ofNat 2191279176708,
    Int.negSucc 961613823172, Int.ofNat 141476983158, Int.ofNat 170050282956, Int.negSucc 165803278824, Int.ofNat 74046598428, Int.negSucc 12906920211, Int.negSucc 4577625116, Int.ofNat 3178509866,
    Int.negSucc 339061691, Int.negSucc 283495454, Int.ofNat 74070712, Int.ofNat 42522230, Int.negSucc 30125167, Int.ofNat 1279445, Int.ofNat 8850789, Int.negSucc 4931037,
    Int.ofNat 192157, Int.ofNat 1048317, Int.ofNat 808587, Int.ofNat 122448, Int.negSucc 862132, Int.ofNat 949793, Int.negSucc 910552, Int.negSucc 1567276,
    Int.ofNat 708216, Int.negSucc 278303, Int.negSucc 472257, Int.ofNat 1591469, Int.ofNat 459035, Int.negSucc 1613874, Int.negSucc 429946, Int.ofNat 1166415,
    Int.ofNat 562628, Int.negSucc 379216, Int.negSucc 253408, Int.ofNat 96883, Int.ofNat 42258, Int.negSucc 105833, Int.negSucc 80957, Int.ofNat 9339,
    Int.ofNat 37280, Int.ofNat 13628, Int.negSucc 7584, Int.negSucc 5759, Int.ofNat 3256, Int.ofNat 6366, Int.ofNat 4127, Int.ofNat 724,
    Int.negSucc 857, Int.negSucc 953, Int.negSucc 536, Int.negSucc 181, Int.negSucc 34, Int.ofNat 11, Int.ofNat 10, Int.ofNat 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4315054280970, Int.negSucc 8917573772392, Int.ofNat 9315756878992, Int.negSucc 8864457934447, Int.ofNat 7004066241711, Int.negSucc 4119568576295, Int.ofNat 1273081076579, Int.ofNat 578369551552,
    Int.negSucc 1173431545908, Int.ofNat 920011637333, Int.negSucc 428780233945, Int.ofNat 87959522050, Int.ofNat 33582359744, Int.negSucc 34260835107, Int.ofNat 11026356308, Int.ofNat 25827581,
    Int.negSucc 1065131698, Int.ofNat 91644967, Int.ofNat 179810398, Int.negSucc 62823150, Int.negSucc 17448000, Int.ofNat 20620598, Int.negSucc 2926882, Int.negSucc 6188127,
    Int.ofNat 5002405, Int.negSucc 182550, Int.negSucc 410198, Int.ofNat 714078, Int.negSucc 573246, Int.ofNat 484137, Int.negSucc 1149703, Int.negSucc 1131719,
    Int.ofNat 724042, Int.negSucc 474134, Int.negSucc 126748, Int.ofNat 1658277, Int.ofNat 17773, Int.negSucc 1655535, Int.negSucc 87008, Int.ofNat 1232973,
    Int.ofNat 382978, Int.negSucc 445137, Int.negSucc 199415, Int.ofNat 120621, Int.ofNat 20574, Int.negSucc 115038, Int.negSucc 69423, Int.ofNat 18997,
    Int.ofNat 37500, Int.ofNat 9531, Int.negSucc 9107, Int.negSucc 4670, Int.ofNat 4187, Int.ofNat 6395, Int.ofNat 3639, Int.ofNat 375,
    Int.negSucc 980, Int.negSucc 922, Int.negSucc 474, Int.negSucc 150, Int.negSucc 19, Int.ofNat 12, Int.ofNat 9, Int.ofNat 4,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3073371490968, Int.ofNat 5396271532186, Int.negSucc 3373290098022, Int.ofNat 723038265925, Int.ofNat 1669480127648, Int.negSucc 3036688128427, Int.ofNat 3108999545954, Int.negSucc 2229471986430,
    Int.ofNat 1079798683179, Int.negSucc 229749550367, Int.negSucc 136175857862, Int.ofNat 160703495596, Int.negSucc 73277376254, Int.ofNat 10199160154, Int.ofNat 6701599434, Int.negSucc 3381070428,
    Int.negSucc 331737905, Int.ofNat 763407123, Int.negSucc 193399299, Int.negSucc 69681770, Int.ofNat 60497539, Int.negSucc 7470770, Int.negSucc 14110085, Int.ofNat 8160457,
    Int.ofNat 3769542, Int.negSucc 5266473, Int.ofNat 1969735, Int.ofNat 1563415, Int.negSucc 1836468, Int.ofNat 422317, Int.negSucc 810557, Int.negSucc 1063095,
    Int.ofNat 587259, Int.negSucc 363881, Int.ofNat 211783, Int.ofNat 1490867, Int.negSucc 392491, Int.negSucc 1553643, Int.ofNat 247769, Int.ofNat 1233256,
    Int.ofNat 194643, Int.negSucc 492474, Int.negSucc 137879, Int.ofNat 140194, Int.negSucc 4873, Int.negSucc 122164, Int.negSucc 55622, Int.ofNat 29126,
    Int.ofNat 36517, Int.ofNat 4444, Int.negSucc 10091, Int.negSucc 3220, Int.ofNat 5076, Int.ofNat 6289, Int.ofNat 3076, Int.ofNat 29,
    Int.negSucc 1102, Int.negSucc 859, Int.negSucc 411, Int.negSucc 121, Int.negSucc 2, Int.ofNat 11, Int.ofNat 10, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3221904522558, Int.ofNat 6744814513155, Int.negSucc 7257472079696, Int.ofNat 7147752897160, Int.negSucc 5860151492570, Int.ofNat 3609284275285, Int.negSucc 1237643885628, Int.negSucc 402424292072,
    Int.ofNat 994896197065, Int.negSucc 820466923979, Int.ofNat 396362227629, Int.negSucc 85874538800, Int.negSucc 28310592931, Int.ofNat 28897220408, Int.negSucc 6996027205, Int.negSucc 2244498680,
    Int.ofNat 1711371519, Int.ofNat 7761250, Int.negSucc 368385861, Int.ofNat 148438467, Int.ofNat 84437, Int.negSucc 27751026, Int.ofNat 14126228, Int.ofNat 1681211,
    Int.negSucc 4305789, Int.ofNat 405925, Int.ofNat 3130854, Int.negSucc 1544282, Int.negSucc 1003282, Int.ofNat 1213424, Int.negSucc 1788819, Int.negSucc 799209,
    Int.ofNat 1068567, Int.negSucc 573528, Int.ofNat 339262, Int.ofNat 1497369, Int.negSucc 791296, Int.negSucc 1491376, Int.ofNat 635875, Int.ofNat 1222125,
    Int.negSucc 48762, Int.negSucc 526627, Int.negSucc 46612, Int.ofNat 151342, Int.negSucc 39913, Int.negSucc 126265, Int.negSucc 36120, Int.ofNat 38736,
    Int.ofNat 31903, Int.ofNat 22, Int.negSucc 10458, Int.negSucc 1724, Int.ofNat 5988, Int.ofNat 6013, Int.ofNat 2486, Int.negSucc 391,
    Int.negSucc 1129, Int.negSucc 799, Int.negSucc 350, Int.negSucc 79, Int.ofNat 1, Int.ofNat 15, Int.ofNat 8, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2366270396115, Int.negSucc 4321288292280, Int.ofNat 3117251070732, Int.negSucc 1310481676986, Int.negSucc 617188397480, Int.ofNat 2014461882767, Int.negSucc 2438599627775, Int.ofNat 1955695522124,
    Int.negSucc 1062372442714, Int.ofNat 301582843055, Int.ofNat 72332444635, Int.negSucc 128177969035, Int.ofNat 61788710851, Int.negSucc 7543126708, Int.negSucc 6316038035, Int.ofNat 2194839921,
    Int.ofNat 1213718806, Int.negSucc 1052895759, Int.ofNat 164690698, Int.ofNat 134836446, Int.negSucc 93315114, Int.ofNat 25606094, Int.ofNat 7512232, Int.negSucc 12344595,
    Int.ofNat 4602896, Int.ofNat 2009822, Int.negSucc 657358, Int.negSucc 1118619, Int.ofNat 346903, Int.ofNat 157394, Int.negSucc 2074247, Int.ofNat 137601,
    Int.ofNat 877164, Int.negSucc 785311, Int.ofNat 818503, Int.ofNat 1245760, Int.negSucc 1306154, Int.negSucc 1175188, Int.ofNat 1048787, Int.ofNat 1052286,
    Int.negSucc 300324, Int.negSucc 492023, Int.ofNat 47447, Int.ofNat 139815, Int.negSucc 76167, Int.negSucc 121129, Int.negSucc 14834, Int.ofNat 45029,
    Int.ofNat 26409, Int.negSucc 4388, Int.negSucc 10396, Int.ofNat 155, Int.ofNat 6773, Int.ofNat 5538, Int.ofNat 1794, Int.negSucc 733,
    Int.negSucc 1139, Int.negSucc 724, Int.negSucc 277, Int.negSucc 48, Int.ofNat 7, Int.ofNat 16, Int.ofNat 6, Int.ofNat 3,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1957766944857, Int.negSucc 4196474667352, Int.ofNat 4755187259795, Int.negSucc 4964010530423, Int.ofNat 4346822359138, Int.negSucc 2951126023879, Int.ofNat 1309876598146, Int.negSucc 48977098116,
    Int.negSucc 520483757558, Int.ofNat 513862540896, Int.negSucc 268592961642, Int.ofNat 61595199048, Int.ofNat 19273221214, Int.negSucc 19189260439, Int.ofNat 2866105448, Int.ofNat 3001759545,
    Int.negSucc 1404427192, Int.negSucc 311643059, Int.ofNat 437888338, Int.negSucc 113179993, Int.negSucc 22621026, Int.ofNat 33607424, Int.negSucc 23018427, Int.ofNat 6745094,
    Int.ofNat 6596366, Int.negSucc 5981438, Int.ofNat 1547094, Int.ofNat 461751, Int.negSucc 977167, Int.negSucc 270995, Int.negSucc 1338806, Int.ofNat 407334,
    Int.ofNat 450177, Int.negSucc 520976, Int.ofNat 1170966, Int.ofNat 674310, Int.negSucc 1622792, Int.negSucc 659752, Int.ofNat 1333402, Int.ofNat 769235,
    Int.negSucc 502614, Int.negSucc 409136, Int.ofNat 128273, Int.ofNat 112741, Int.negSucc 109737, Int.negSucc 107890, Int.ofNat 6480, Int.ofNat 48303,
    Int.ofNat 20328, Int.negSucc 9271, Int.negSucc 9360, Int.ofNat 2435, Int.ofNat 7159, Int.ofNat 4896, Int.ofNat 1052, Int.negSucc 979,
    Int.negSucc 1151, Int.negSucc 612, Int.negSucc 205, Int.negSucc 30, Int.ofNat 19, Int.ofNat 12, Int.ofNat 7, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1886991854354, Int.ofNat 3609214080975, Int.negSucc 3033193203712, Int.ofNat 1950170628353, Int.negSucc 518287110137, Int.negSucc 801237807526, Int.ofNat 1523123339068, Int.negSucc 1492294796089,
    Int.ofNat 970617731332, Int.negSucc 391528353036, Int.ofNat 40636232359, Int.ofNat 59899636321, Int.negSucc 37304495521, Int.ofNat 4428373220, Int.ofNat 4233345016, Int.negSucc 765463253,
    Int.negSucc 1431373651, Int.ofNat 788682714, Int.ofNat 36657013, Int.negSucc 155965772, Int.ofNat 45673362, Int.ofNat 70368, Int.negSucc 7904393, Int.ofNat 12558511,
    Int.negSucc 5715051, Int.negSucc 2389064, Int.ofNat 4278105, Int.negSucc 2176854, Int.negSucc 676403, Int.ofNat 150475, Int.negSucc 1518763, Int.ofNat 723636,
    Int.ofNat 420615, Int.negSucc 385895, Int.ofNat 1268022, Int.ofNat 139244, Int.negSucc 1752963, Int.negSucc 100707, Int.ofNat 1508802, Int.ofNat 422635,
    Int.negSucc 667516, Int.negSucc 285287, Int.ofNat 202872, Int.ofNat 66311, Int.negSucc 139816, Int.negSucc 86543, Int.ofNat 28489, Int.ofNat 48553,
    Int.ofNat 11192, Int.negSucc 12551, Int.negSucc 7177, Int.ofNat 4400, Int.ofNat 7309, Int.ofNat 4053, Int.ofNat 365, Int.negSucc 1223,
    Int.negSucc 1071, Int.negSucc 498, Int.negSucc 147, Int.negSucc 3, Int.ofNat 20, Int.ofNat 11, Int.ofNat 5, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 925436326082, Int.ofNat 2069369235816, Int.negSucc 2577392643241, Int.ofNat 3010155867840, Int.negSucc 2995173866187, Int.ofNat 2395250396531, Int.negSucc 1414982390583, Int.ofNat 464239912042,
    Int.ofNat 124912376651, Int.negSucc 291202912072, Int.ofNat 203825999745, Int.negSucc 72896531201, Int.ofNat 4233280700, Int.ofNat 6550637747, Int.ofNat 148977389, Int.negSucc 2548283553,
    Int.ofNat 813859877, Int.ofNat 370759309, Int.negSucc 252598765, Int.negSucc 17572092, Int.ofNat 32367988, Int.ofNat 4573785, Int.ofNat 1502103, Int.negSucc 3455152,
    Int.negSucc 4218459, Int.ofNat 5031043, Int.ofNat 625067, Int.negSucc 3872477, Int.ofNat 1258660, Int.negSucc 308509, Int.negSucc 1713450, Int.ofNat 1345517,
    Int.ofNat 289212, Int.negSucc 327184, Int.ofNat 1247302, Int.negSucc 392388, Int.negSucc 1673288, Int.ofNat 497140, Int.ofNat 1520098, Int.ofNat 17831,
    Int.negSucc 755183, Int.negSucc 118874, Int.ofNat 250211, Int.ofNat 876, Int.negSucc 159186, Int.negSucc 55969, Int.ofNat 48573, Int.ofNat 43302,
    Int.ofNat 1202, Int.negSucc 13733, Int.negSucc 4494, Int.ofNat 6162, Int.ofNat 7125, Int.ofNat 3044, Int.negSucc 278, Int.negSucc 1391,
    Int.negSucc 925, Int.negSucc 400, Int.negSucc 90, Int.ofNat 18, Int.ofNat 15, Int.ofNat 13, Int.ofNat 2, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc5_p2 : List (List Int) := [
  [
    Int.ofNat 1491859329269, Int.negSucc 2967756592324, Int.ofNat 2778543245806, Int.negSucc 2167851302710, Int.ofNat 1115943581668, Int.ofNat 40633583305, Int.negSucc 835324835006, Int.ofNat 1028326645954,
    Int.negSucc 752015706500, Int.ofNat 342381144840, Int.negSucc 61187220240, Int.negSucc 35381406790, Int.ofNat 28542612041, Int.negSucc 5648677384, Int.negSucc 1759887276, Int.ofNat 122522234,
    Int.ofNat 978551135, Int.negSucc 378540704, Int.negSucc 77537440, Int.ofNat 19592508, Int.ofNat 48750151, Int.ofNat 20456, Int.negSucc 24779472, Int.ofNat 5618485,
    Int.ofNat 6156056, Int.negSucc 670567, Int.negSucc 3046379, Int.negSucc 556084, Int.ofNat 1623301, Int.negSucc 2072963, Int.negSucc 570930, Int.ofNat 1971346,
    Int.negSucc 544809, Int.negSucc 34643, Int.ofNat 1357840, Int.negSucc 1107291, Int.negSucc 1430944, Int.ofNat 1211820, Int.ofNat 1328495, Int.negSucc 470551,
    Int.negSucc 714955, Int.ofNat 93094, Int.ofNat 241556, Int.negSucc 80242, Int.negSucc 157545, Int.negSucc 15672, Int.ofNat 60241, Int.ofNat 32457,
    Int.negSucc 6209, Int.negSucc 14076, Int.negSucc 1305, Int.ofNat 7793, Int.ofNat 6407, Int.ofNat 1963, Int.negSucc 889, Int.negSucc 1368,
    Int.negSucc 810, Int.negSucc 284, Int.negSucc 34, Int.ofNat 19, Int.ofNat 20, Int.ofNat 8, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 242050067292, Int.negSucc 622530575255, Int.ofNat 984372548389, Int.negSucc 1411653321826, Int.ofNat 1681810256794, Int.negSucc 1619221895178, Int.ofNat 1219400822816, Int.negSucc 665951852300,
    Int.ofNat 201498866498, Int.ofNat 38307937928, Int.negSucc 81613384636, Int.ofNat 41725202691, Int.negSucc 6615874548, Int.negSucc 2137235076, Int.negSucc 472763406, Int.ofNat 1645145463,
    Int.negSucc 600903099, Int.negSucc 50527101, Int.negSucc 5349900, Int.ofNat 25394948, Int.ofNat 75698169, Int.negSucc 69776774, Int.negSucc 7316757, Int.ofNat 32675755,
    Int.negSucc 8686795, Int.negSucc 6749919, Int.ofNat 2676994, Int.ofNat 589326, Int.negSucc 1001446, Int.negSucc 1706917, Int.ofNat 1157876, Int.ofNat 1158449,
    Int.negSucc 1005740, Int.ofNat 803121, Int.ofNat 813218, Int.negSucc 1794699, Int.negSucc 620611, Int.ofNat 1747516, Int.ofNat 773209, Int.negSucc 841963,
    Int.negSucc 502005, Int.ofNat 260071, Int.ofNat 171036, Int.negSucc 147576, Int.negSucc 131843, Int.ofNat 22257, Int.ofNat 63327, Int.ofNat 20233,
    Int.negSucc 13097, Int.negSucc 12633, Int.ofNat 2539, Int.ofNat 8677, Int.ofNat 5239, Int.ofNat 864, Int.negSucc 1290, Int.negSucc 1309,
    Int.negSucc 655, Int.negSucc 168, Int.negSucc 4, Int.ofNat 24, Int.ofNat 19, Int.ofNat 4, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1078027836275, Int.ofNat 2207639185048, Int.negSucc 2247609519666, Int.ofNat 2041298546833, Int.negSucc 1466106516837, Int.ofNat 656472516634, Int.ofNat 74123529940, Int.negSucc 465230521977,
    Int.ofNat 484070648708, Int.negSucc 298925511907, Int.ofNat 110107387543, Int.negSucc 13164160445, Int.negSucc 7211025563, Int.ofNat 1682681854, Int.ofNat 1553173405, Int.negSucc 517952017,
    Int.negSucc 331867793, Int.ofNat 219742991, Int.negSucc 126247475, Int.ofNat 162431209, Int.negSucc 57737367, Int.negSucc 78021559, Int.ofNat 76871116, Int.negSucc 1614759,
    Int.negSucc 29164532, Int.ofNat 12159242, Int.ofNat 2819092, Int.negSucc 5169251, Int.ofNat 735068, Int.negSucc 34414, Int.ofNat 457323, Int.ofNat 658272,
    Int.negSucc 362092, Int.ofNat 790794, Int.negSucc 107517, Int.negSucc 1655126, Int.ofNat 291929, Int.ofNat 1751552, Int.ofNat 161065, Int.negSucc 977803,
    Int.negSucc 248161, Int.ofNat 355023, Int.ofNat 79306, Int.negSucc 196019, Int.negSucc 92070, Int.ofNat 56400, Int.ofNat 59793, Int.ofNat 5399,
    Int.negSucc 18723, Int.negSucc 8118, Int.ofNat 6041, Int.ofNat 8450, Int.ofNat 3903, Int.negSucc 131, Int.negSucc 1534, Int.negSucc 1209,
    Int.negSucc 435, Int.negSucc 98, Int.ofNat 15, Int.ofNat 33, Int.ofNat 8, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 225043210810, Int.negSucc 391174942312, Int.ofNat 174664198490, Int.ofNat 234923072894, Int.negSucc 732600621330, Int.ofNat 1082277951405, Int.negSucc 1096189689811, Int.ofNat 797561174446,
    Int.negSucc 392672823866, Int.ofNat 91662106405, Int.ofNat 33688416064, Int.negSucc 41079886970, Int.ofNat 16584217185, Int.negSucc 2949991041, Int.ofNat 957478258, Int.negSucc 1250981616,
    Int.ofNat 753142670, Int.negSucc 282960803, Int.ofNat 95306273, Int.ofNat 92700250, Int.negSucc 189927833, Int.ofNat 84903068, Int.ofNat 53375685, Int.negSucc 67517231,
    Int.ofNat 9385729, Int.ofNat 20063581, Int.negSucc 13352828, Int.negSucc 712311, Int.ofNat 3720579, Int.negSucc 2476748, Int.ofNat 1211805, Int.ofNat 1101932,
    Int.negSucc 931793, Int.ofNat 711251, Int.negSucc 387692, Int.negSucc 1478024, Int.ofNat 1002789, Int.ofNat 1638684, Int.negSucc 480349, Int.negSucc 1016117,
    Int.ofNat 84600, Int.ofNat 401118, Int.negSucc 62106, Int.negSucc 219312, Int.negSucc 28478, Int.ofNat 82739, Int.ofNat 43438, Int.negSucc 10159,
    Int.negSucc 18306, Int.negSucc 2956, Int.ofNat 8288, Int.ofNat 7784, Int.ofNat 2356, Int.negSucc 989, Int.negSucc 1642, Int.negSucc 956,
    Int.negSucc 282, Int.negSucc 39, Int.ofNat 38, Int.ofNat 24, Int.ofNat 8, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 701906523331, Int.negSucc 1470028002299, Int.ofNat 1589631208262, Int.negSucc 1586587948483, Int.ofNat 1328462805638, Int.negSucc 841462621594, Int.ofNat 304069009216, Int.ofNat 80507342031,
    Int.negSucc 223691267880, Int.ofNat 184870115463, Int.negSucc 88675965794, Int.ofNat 22055310098, Int.negSucc 117398953, Int.negSucc 252796404, Int.negSucc 1390958437, Int.ofNat 815067106,
    Int.negSucc 11812698, Int.negSucc 233575055, Int.ofNat 294994690, Int.negSucc 227547793, Int.ofNat 5799633, Int.ofNat 144721135, Int.negSucc 92022777, Int.negSucc 21507406,
    Int.ofNat 49256641, Int.negSucc 14906479, Int.negSucc 12171790, Int.ofNat 10311868, Int.negSucc 1891219, Int.negSucc 2441427, Int.ofNat 3648180, Int.negSucc 696458,
    Int.negSucc 1049730, Int.ofNat 1290109, Int.negSucc 1137488, Int.negSucc 1044475, Int.ofNat 1878650, Int.ofNat 1060717, Int.negSucc 1163621, Int.negSucc 727762,
    Int.ofNat 437111, Int.ofNat 292142, Int.negSucc 210209, Int.negSucc 179824, Int.ofNat 40977, Int.ofNat 86961, Int.ofNat 19554, Int.negSucc 19926,
    Int.negSucc 14264, Int.ofNat 1570, Int.ofNat 9946, Int.ofNat 6411, Int.ofNat 643, Int.negSucc 1546, Int.negSucc 1554, Int.negSucc 672,
    Int.negSucc 174, Int.ofNat 22, Int.ofNat 41, Int.ofNat 12, Int.ofNat 11, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 408289181537, Int.ofNat 812169748176, Int.negSucc 733757531739, Int.ofNat 472289900200, Int.negSucc 34905168177, Int.negSucc 407186721216, Int.ofNat 644970299878, Int.negSucc 602674785158,
    Int.ofNat 382178647969, Int.negSucc 154051602289, Int.ofNat 22190570684, Int.ofNat 15193922760, Int.negSucc 10375701697, Int.ofNat 2405213423, Int.negSucc 536029203, Int.ofNat 853380684,
    Int.negSucc 752869447, Int.ofNat 393982344, Int.negSucc 79117662, Int.negSucc 170059742, Int.ofNat 220960766, Int.negSucc 60130209, Int.negSucc 84521832, Int.ofNat 72874931,
    Int.ofNat 1728309, Int.negSucc 30579431, Int.ofNat 11237878, Int.ofNat 5370718, Int.negSucc 6435741, Int.ofNat 2369227, Int.ofNat 2234053, Int.negSucc 2307230,
    Int.ofNat 550996, Int.ofNat 728452, Int.negSucc 1882170, Int.ofNat 276608, Int.ofNat 2203526, Int.negSucc 51170, Int.negSucc 1421321, Int.negSucc 162691,
    Int.ofNat 589422, Int.ofNat 68984, Int.negSucc 282777, Int.negSucc 96578, Int.ofNat 91622, Int.ofNat 70798, Int.negSucc 2942, Int.negSucc 23436,
    Int.negSucc 9672, Int.ofNat 6852, Int.ofNat 10296, Int.ofNat 4053, Int.negSucc 683, Int.negSucc 1820, Int.negSucc 1281, Int.negSucc 476,
    Int.negSucc 32, Int.ofNat 42, Int.ofNat 27, Int.ofNat 17, Int.ofNat 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 339673779831, Int.ofNat 726568194689, Int.negSucc 843091557370, Int.ofNat 956915227871, Int.negSucc 973775904133, Int.ofNat 833626226221, Int.negSucc 562979508330, Int.ofNat 266333830861,
    Int.negSucc 52343673510, Int.negSucc 39022544906, Int.ofNat 43355486730, Int.negSucc 20363098231, Int.ofNat 5186022382, Int.negSucc 1454779423, Int.ofNat 1390154062, Int.negSucc 900755035,
    Int.ofNat 174630982, Int.ofNat 223681706, Int.negSucc 328420353, Int.ofNat 205920388, Int.ofNat 35259082, Int.negSucc 154114089, Int.ofNat 73868469, Int.ofNat 35370950,
    Int.negSucc 48569155, Int.ofNat 4397291, Int.ofNat 15274492, Int.negSucc 6700166, Int.negSucc 2221708, Int.ofNat 4111834, Int.negSucc 560357, Int.negSucc 1493625,
    Int.ofNat 1229899, Int.negSucc 549169, Int.negSucc 1418481, Int.ofNat 1561702, Int.ofNat 1609569, Int.negSucc 1061463, Int.negSucc 1160685, Int.ofNat 379365,
    Int.ofNat 523487, Int.negSucc 161333, Int.negSucc 278102, Int.ofNat 3786, Int.ofNat 116770, Int.ofNat 41578, Int.negSucc 21715, Int.negSucc 22574,
    Int.negSucc 2006, Int.ofNat 10802, Int.ofNat 8599, Int.ofNat 1720, Int.negSucc 1597, Int.negSucc 1801, Int.negSucc 998, Int.negSucc 242,
    Int.ofNat 55, Int.ofNat 28, Int.ofNat 30, Int.ofNat 11, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 461782898095, Int.negSucc 951498402829, Int.ofNat 967395813489, Int.negSucc 837756639091, Int.ofNat 506830213437, Int.negSucc 73872315526, Int.negSucc 273168368877, Int.ofNat 404384259081,
    Int.negSucc 335358126997, Int.ofNat 184556028957, Int.negSucc 63102424212, Int.ofNat 7857226525, Int.ofNat 3139427570, Int.negSucc 1163752269, Int.ofNat 108594341, Int.negSucc 483254767,
    Int.ofNat 619233861, Int.negSucc 369368825, Int.ofNat 50104534, Int.ofNat 176547968, Int.negSucc 190550755, Int.ofNat 33061228, Int.ofNat 81296655, Int.negSucc 57812636,
    Int.negSucc 10311652, Int.ofNat 24250146, Int.negSucc 3476045, Int.negSucc 6143122, Int.ofNat 2553452, Int.ofNat 2275960, Int.negSucc 1290343, Int.negSucc 682785,
    Int.ofNat 681474, Int.negSucc 961701, Int.negSucc 229567, Int.ofNat 2008152, Int.ofNat 480779, Int.negSucc 1574616, Int.negSucc 549231, Int.ofNat 727984,
    Int.ofNat 285716, Int.negSucc 340355, Int.negSucc 197285, Int.ofNat 100875, Int.ofNat 110372, Int.ofNat 4657, Int.negSucc 34248, Int.negSucc 14861,
    Int.ofNat 6857, Int.ofNat 11137, Int.ofNat 6003, Int.negSucc 106, Int.negSucc 2180, Int.negSucc 1583, Int.negSucc 668, Int.negSucc 6,
    Int.ofNat 36, Int.ofNat 41, Int.ofNat 27, Int.negSucc 3, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc5_p3 : List (List Int) := [
  [
    Int.ofNat 36989398056, Int.negSucc 90412967179, Int.ofNat 174774655945, Int.negSucc 367175840415, Int.ofNat 609114458893, Int.negSucc 752333098495, Int.ofNat 688253504688, Int.negSucc 451666871530,
    Int.ofNat 184484676931, Int.negSucc 9863953252, Int.negSucc 47675676112, Int.ofNat 38140249416, Int.negSucc 16447865494, Int.ofNat 4978634417, Int.negSucc 1808693230, Int.ofNat 941856091,
    Int.negSucc 271479294, Int.negSucc 167356369, Int.ofNat 286861413, Int.negSucc 163425102, Int.negSucc 43322408, Int.ofNat 127187007, Int.negSucc 55063966, Int.negSucc 31966706,
    Int.ofNat 34203964, Int.negSucc 346176, Int.negSucc 8848001, Int.ofNat 990876, Int.ofNat 2630349, Int.ofNat 1190223, Int.negSucc 2043228, Int.negSucc 537505,
    Int.ofNat 885436, Int.negSucc 806012, Int.ofNat 522812, Int.ofNat 1816564, Int.negSucc 593501, Int.negSucc 1610179, Int.ofNat 184097, Int.ofNat 843793,
    Int.negSucc 71634, Int.negSucc 427701, Int.negSucc 41199, Int.ofNat 168751, Int.ofNat 66734, Int.negSucc 32807, Int.negSucc 31865, Int.negSucc 1716,
    Int.ofNat 10745, Int.ofNat 9728, Int.ofNat 3545, Int.negSucc 1817, Int.negSucc 2315, Int.negSucc 1147, Int.negSucc 305, Int.ofNat 54,
    Int.ofNat 51, Int.ofNat 41, Int.ofNat 7, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 372043847309, Int.ofNat 776059944663, Int.negSucc 824977871330, Int.ofNat 791499189192, Int.negSucc 613799793492, Int.ofNat 328461048293, Int.negSucc 48480193080, Int.negSucc 121497676578,
    Int.ofNat 155889430419, Int.negSucc 106652408935, Int.ofNat 45051208150, Int.negSucc 9582327021, Int.negSucc 461858891, Int.ofNat 425365714, Int.ofNat 131576175, Int.ofNat 190887953,
    Int.negSucc 410155567, Int.ofNat 282275519, Int.negSucc 41003557, Int.negSucc 135533644, Int.ofNat 144719559, Int.negSucc 29374554, Int.negSucc 58924003, Int.ofNat 43267423,
    Int.ofNat 3085341, Int.negSucc 12723782, Int.ofNat 2609943, Int.ofNat 368046, Int.ofNat 2864605, Int.negSucc 213020, Int.negSucc 3576709, Int.ofNat 1385477,
    Int.ofNat 1107181, Int.negSucc 1369357, Int.ofNat 1313400, Int.ofNat 1397283, Int.negSucc 1698111, Int.negSucc 1156545, Int.ofNat 985816, Int.ofNat 606717,
    Int.negSucc 488804, Int.negSucc 332106, Int.ofNat 154326, Int.ofNat 160954, Int.negSucc 3397, Int.negSucc 48753, Int.negSucc 15747, Int.ofNat 7511,
    Int.ofNat 10883, Int.ofNat 8245, Int.ofNat 553, Int.negSucc 3031, Int.negSucc 1789, Int.negSucc 696, Int.negSucc 76, Int.ofNat 70,
    Int.ofNat 78, Int.ofNat 10, Int.ofNat 2, Int.ofNat 7, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 109386722936, Int.negSucc 224667024967, Int.ofNat 209988674027, Int.negSucc 116144499595, Int.negSucc 66234530742, Int.ofNat 265582856010, Int.negSucc 379649446588, Int.ofNat 359810515127,
    Int.negSucc 245076072505, Int.ofNat 117872672807, Int.negSucc 35450429099, Int.ofNat 3245128092, Int.ofNat 2181553366, Int.negSucc 1204236084, Int.ofNat 702977720, Int.negSucc 547799619,
    Int.ofNat 213036812, Int.ofNat 93507353, Int.negSucc 200908312, Int.ofNat 123934124, Int.ofNat 20626498, Int.negSucc 92728279, Int.ofNat 49563319, Int.ofNat 13333360,
    Int.negSucc 23469523, Int.ofNat 7261063, Int.ofNat 53425, Int.ofNat 572589, Int.ofNat 3580945, Int.negSucc 5278270, Int.negSucc 709426, Int.ofNat 3832424,
    Int.negSucc 1594669, Int.negSucc 809673, Int.ofNat 2773319, Int.negSucc 376669, Int.negSucc 2444438, Int.ofNat 280461, Int.ofNat 1357519, Int.negSucc 154058,
    Int.negSucc 654387, Int.negSucc 10047, Int.ofNat 247206, Int.ofNat 67896, Int.negSucc 50940, Int.negSucc 36369, Int.negSucc 1575, Int.ofNat 11053,
    Int.ofNat 11786, Int.ofNat 4499, Int.negSucc 2359, Int.negSucc 2806, Int.negSucc 1182, Int.negSucc 345, Int.ofNat 19, Int.ofNat 148,
    Int.ofNat 18, Int.ofNat 2, Int.ofNat 14, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 220563418949, Int.negSucc 461789050607, Int.ofNat 516093597236, Int.negSucc 574119166543, Int.ofNat 583545495302, Int.negSucc 501311567201, Int.ofNat 335966179566, Int.negSucc 150904627226,
    Int.ofNat 17047031261, Int.ofNat 38261755745, Int.negSucc 37527991492, Int.ofNat 19307461453, Int.negSucc 6450180373, Int.ofNat 1776112548, Int.negSucc 622147038, Int.ofNat 106345922,
    Int.ofNat 183162474, Int.negSucc 192413623, Int.ofNat 48088114, Int.ofNat 86339895, Int.negSucc 113744673, Int.ofNat 37063636, Int.ofNat 36504136, Int.negSucc 39298342,
    Int.ofNat 10048960, Int.ofNat 5408267, Int.negSucc 5788806, Int.ofNat 6903005, Int.negSucc 4213587, Int.negSucc 4320325, Int.ofNat 5597968, Int.ofNat 17650,
    Int.negSucc 3078166, Int.ofNat 2607347, Int.ofNat 1584108, Int.negSucc 2747421, Int.negSucc 1051054, Int.ofNat 1607701, Int.ofNat 564539, Int.negSucc 755136,
    Int.negSucc 334373, Int.ofNat 239980, Int.ofNat 179572, Int.negSucc 17282, Int.negSucc 58831, Int.negSucc 20193, Int.ofNat 8752, Int.ofNat 15180,
    Int.ofNat 8439, Int.negSucc 207, Int.negSucc 3116, Int.negSucc 2144, Int.negSucc 704, Int.negSucc 107, Int.ofNat 164, Int.ofNat 98,
    Int.negSucc 27, Int.ofNat 30, Int.negSucc 3, Int.negSucc 4, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 230459545139, Int.ofNat 483144469524, Int.negSucc 496033314564, Int.ofNat 399652350382, Int.negSucc 165731408795, Int.negSucc 114674481568, Int.ofNat 303114851462, Int.negSucc 328305853018,
    Int.ofNat 230239878032, Int.negSucc 105279842993, Int.ofNat 23130321090, Int.ofNat 6104210245, Int.negSucc 7090329161, Int.ofNat 2715144294, Int.negSucc 766493400, Int.ofNat 415685955,
    Int.negSucc 212055824, Int.negSucc 30174285, Int.ofNat 141110651, Int.negSucc 102096783, Int.negSucc 6608922, Int.ofNat 72063700, Int.negSucc 49804350, Int.ofNat 569356,
    Int.ofNat 19831881, Int.negSucc 13783179, Int.ofNat 6556455, Int.ofNat 204347, Int.negSucc 8078625, Int.ofNat 5876376, Int.ofNat 2327556, Int.negSucc 4500280,
    Int.ofNat 1500281, Int.ofNat 2979062, Int.negSucc 1998660, Int.negSucc 2152829, Int.ofNat 1031306, Int.ofNat 1256537, Int.negSucc 379442, Int.negSucc 673596,
    Int.ofNat 23412, Int.ofNat 290720, Int.ofNat 85214, Int.negSucc 72404, Int.negSucc 53925, Int.ofNat 1247, Int.ofNat 20419, Int.ofNat 11969,
    Int.ofNat 1632, Int.negSucc 1526, Int.negSucc 3028, Int.negSucc 1735, Int.negSucc 143, Int.ofNat 131, Int.ofNat 153, Int.negSucc 12,
    Int.ofNat 28, Int.ofNat 4, Int.negSucc 10, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 73279601334, Int.ofNat 150782273712, Int.negSucc 188223073781, Int.ofNat 288894385980, Int.negSucc 418154629555, Int.ofNat 483615849325, Int.negSucc 421040855180, Int.ofNat 258915908331,
    Int.negSucc 89598930878, Int.negSucc 13145738651, Int.ofNat 40686113126, Int.negSucc 28728802888, Int.ofNat 12102790140, Int.negSucc 3562951228, Int.ofNat 995539295, Int.negSucc 308823697,
    Int.negSucc 16539703, Int.ofNat 116723681, Int.negSucc 50178983, Int.negSucc 52555092, Int.ofNat 88775354, Int.negSucc 39567485, Int.negSucc 22598203, Int.ofNat 39023982,
    Int.negSucc 18526837, Int.negSucc 757739, Int.ofNat 9164032, Int.negSucc 11658235, Int.ofNat 4092335, Int.ofNat 5598703, Int.negSucc 5614570, Int.ofNat 222697,
    Int.ofNat 3840795, Int.negSucc 1071570, Int.negSucc 2545031, Int.ofNat 37052, Int.ofNat 1445278, Int.ofNat 398800, Int.negSucc 763511, Int.negSucc 423987,
    Int.ofNat 301406, Int.ofNat 274762, Int.negSucc 51337, Int.negSucc 108213, Int.negSucc 13992, Int.ofNat 26680, Int.ofNat 16139, Int.ofNat 3146,
    Int.ofNat 229, Int.negSucc 2224, Int.negSucc 3382, Int.negSucc 661, Int.ofNat 368, Int.ofNat 54, Int.ofNat 70, Int.ofNat 23,
    Int.ofNat 6, Int.negSucc 6, Int.ofNat 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 211615040526, Int.negSucc 444175253243, Int.ofNat 475124898278, Int.negSucc 450204388767, Int.ofNat 332086114667, Int.negSucc 150604083540, Int.negSucc 17611532404, Int.ofNat 108380993002,
    Int.negSucc 113052895208, Int.ofNat 70820624692, Int.negSucc 27621147362, Int.ofNat 4775111940, Int.ofNat 1098004636, Int.negSucc 749366061, Int.ofNat 161452111, Int.negSucc 134300091,
    Int.ofNat 115614329, Int.negSucc 1238492, Int.negSucc 76843406, Int.ofNat 67799410, Int.negSucc 1272894, Int.negSucc 50471348, Int.ofNat 46539567, Int.negSucc 8739032,
    Int.negSucc 16791527, Int.ofNat 18975461, Int.negSucc 11306475, Int.negSucc 1506516, Int.ofNat 10146701, Int.negSucc 6394232, Int.negSucc 1473077, Int.ofNat 5104101,
    Int.negSucc 843373, Int.negSucc 2547701, Int.negSucc 457961, Int.ofNat 925655, Int.ofNat 1108868, Int.negSucc 331787, Int.negSucc 957331, Int.ofNat 57882,
    Int.ofNat 531400, Int.ofNat 58179, Int.negSucc 187882, Int.negSucc 48655, Int.ofNat 38379, Int.ofNat 21719, Int.ofNat 3351, Int.ofNat 1581,
    Int.ofNat 149, Int.negSucc 4471, Int.negSucc 2178, Int.ofNat 638, Int.ofNat 143, Int.ofNat 6, Int.ofNat 71, Int.ofNat 30,
    Int.negSucc 32, Int.ofNat 11, Int.ofNat 4, Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 44779478101, Int.ofNat 100935786069, Int.negSucc 106751627596, Int.ofNat 54122028585, Int.ofNat 71116172050, Int.negSucc 216353932907, Int.ofNat 301132293570, Int.negSucc 284825060447,
    Int.ofNat 195214423825, Int.negSucc 95163281311, Int.ofNat 29328924195, Int.negSucc 2811830918, Int.negSucc 1992788565, Int.ofNat 1084303227, Int.negSucc 401098257, Int.ofNat 203009313,
    Int.negSucc 53825972, Int.negSucc 37370095, Int.ofNat 30207482, Int.ofNat 24360786, Int.negSucc 54854465, Int.ofNat 33514924, Int.ofNat 12413214, Int.negSucc 34273680,
    Int.ofNat 22345998, Int.negSucc 2194369, Int.negSucc 12102984, Int.ofNat 14267236, Int.negSucc 4209828, Int.negSucc 5306117, Int.ofNat 7075046, Int.negSucc 537740,
    Int.negSucc 3330968, Int.negSucc 22515, Int.ofNat 269720, Int.ofNat 1187503, Int.ofNat 545054, Int.negSucc 1277034, Int.negSucc 501220, Int.ofNat 754866,
    Int.ofNat 305135, Int.negSucc 274358, Int.negSucc 122718, Int.ofNat 58821, Int.ofNat 31865, Int.negSucc 310, Int.ofNat 3633, Int.ofNat 2904,
    Int.negSucc 4543, Int.negSucc 3844, Int.ofNat 148, Int.ofNat 540, Int.negSucc 37, Int.ofNat 32, Int.ofNat 114, Int.negSucc 64,
    Int.ofNat 4, Int.ofNat 20, Int.negSucc 17, Int.ofNat 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc5_p4 : List (List Int) := [
  [
    Int.negSucc 117332683974, Int.ofNat 242858735732, Int.negSucc 279676543566, Int.ofNat 351995926221, Int.negSucc 419743436277, Int.ofNat 414793291613, Int.negSucc 308991846220, Int.ofNat 148724770256,
    Int.negSucc 13955763554, Int.negSucc 49086460254, Int.ofNat 50980055690, Int.negSucc 29310439845, Int.ofNat 11276363936, Int.negSucc 3148856075, Int.ofNat 783685739, Int.negSucc 200508707,
    Int.ofNat 17479402, Int.ofNat 13713623, Int.ofNat 15598125, Int.negSucc 29934929, Int.ofNat 7119777, Int.ofNat 28785492, Int.negSucc 36935484, Int.ofNat 11484499,
    Int.ofNat 13890954, Int.negSucc 21305514, Int.ofNat 12507906, Int.ofNat 3136054, Int.negSucc 10670123, Int.ofNat 7921096, Int.ofNat 1426435, Int.negSucc 5548360,
    Int.ofNat 890929, Int.ofNat 427111, Int.ofNat 284466, Int.ofNat 1496282, Int.negSucc 1047958, Int.negSucc 1339864, Int.ofNat 800556, Int.ofNat 726743,
    Int.negSucc 331151, Int.negSucc 262651, Int.ofNat 85599, Int.ofNat 57949, Int.negSucc 11642, Int.ofNat 3334, Int.ofNat 8922, Int.negSucc 4583,
    Int.negSucc 5769, Int.negSucc 306, Int.ofNat 526, Int.ofNat 155, Int.negSucc 20, Int.ofNat 134, Int.negSucc 11, Int.negSucc 65,
    Int.ofNat 64, Int.negSucc 27, Int.ofNat 0, Int.ofNat 7, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 111426426241, Int.negSucc 238690787209, Int.ofNat 255380375454, Int.negSucc 213203945145, Int.ofNat 88999453557, Int.ofNat 71682902388, Int.negSucc 188594964777, Int.ofNat 212586212468,
    Int.negSucc 158830015029, Int.ofNat 81733044944, Int.negSucc 25993053256, Int.ofNat 2191425300, Int.ofNat 2184832658, Int.negSucc 1088401806, Int.ofNat 310603644, Int.negSucc 167935566,
    Int.ofNat 92621282, Int.negSucc 6359277, Int.negSucc 19071816, Int.negSucc 4471741, Int.ofNat 29179196, Int.negSucc 23252526, Int.negSucc 8154668, Int.ofNat 26919486,
    Int.negSucc 19848121, Int.ofNat 1365737, Int.ofNat 13349378, Int.negSucc 13139408, Int.ofNat 4416877, Int.ofNat 5661348, Int.negSucc 7934146, Int.ofNat 734419,
    Int.ofNat 2092763, Int.negSucc 1214686, Int.ofNat 1857093, Int.negSucc 108335, Int.negSucc 2255358, Int.ofNat 535380, Int.ofNat 1313377, Int.negSucc 317197,
    Int.negSucc 485731, Int.ofNat 112492, Int.ofNat 110668, Int.negSucc 32019, Int.negSucc 3595, Int.ofNat 20575, Int.negSucc 4291, Int.negSucc 9321,
    Int.ofNat 405, Int.ofNat 70, Int.negSucc 60, Int.ofNat 382, Int.ofNat 25, Int.ofNat 1, Int.negSucc 79, Int.ofNat 77,
    Int.negSucc 25, Int.negSucc 9, Int.ofNat 16, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 88636427076, Int.negSucc 179457322149, Int.ofNat 189570885064, Int.negSucc 209962796219, Int.ofNat 229018557425, Int.negSucc 224438726725, Int.ofNat 183295367310, Int.negSucc 116878023153,
    Int.ofNat 52646127500, Int.negSucc 11915078567, Int.negSucc 3256435599, Int.ofNat 4140308976, Int.negSucc 1800553537, Int.ofNat 575643313, Int.negSucc 281424228, Int.ofNat 139774477,
    Int.negSucc 14274069, Int.negSucc 24961879, Int.ofNat 4636385, Int.ofNat 12931346, Int.negSucc 5339326, Int.negSucc 17520826, Int.ofNat 23991271, Int.negSucc 7075401,
    Int.negSucc 11768116, Int.ofNat 18604787, Int.negSucc 8967448, Int.negSucc 3397607, Int.ofNat 10074553, Int.negSucc 8031547, Int.negSucc 1807050, Int.ofNat 5042852,
    Int.negSucc 2200389, Int.ofNat 795937, Int.ofNat 1462885, Int.negSucc 2777847, Int.negSucc 236397, Int.ofNat 1983045, Int.negSucc 129630, Int.negSucc 815397,
    Int.ofNat 115614, Int.ofNat 208028, Int.negSucc 59151, Int.negSucc 22301, Int.ofNat 36339, Int.negSucc 573, Int.negSucc 15041, Int.ofNat 718,
    Int.ofNat 1038, Int.negSucc 1489, Int.ofNat 956, Int.ofNat 366, Int.negSucc 359, Int.ofNat 31, Int.ofNat 93, Int.negSucc 42,
    Int.negSucc 11, Int.ofNat 20, Int.negSucc 9, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 150709032133, Int.ofNat 318355174304, Int.negSucc 331984526717, Int.ofNat 276018189286, Int.negSucc 136958953841, Int.negSucc 22216548094, Int.ofNat 119449065099, Int.negSucc 124282563247,
    Int.ofNat 70935154099, Int.negSucc 14782297716, Int.negSucc 13237374076, Int.ofNat 15540981313, Int.negSucc 8328499087, Int.ofNat 2668646462, Int.negSucc 575213814, Int.ofNat 190671733,
    Int.negSucc 109463626, Int.ofNat 25116588, Int.ofNat 14223602, Int.negSucc 7586380, Int.negSucc 11700080, Int.ofNat 13336275, Int.ofNat 5241422, Int.negSucc 17755207,
    Int.ofNat 14606104, Int.ofNat 810840, Int.negSucc 11444170, Int.ofNat 10669321, Int.negSucc 3794998, Int.negSucc 6120931, Int.ofNat 7233849, Int.negSucc 1189724,
    Int.negSucc 1760688, Int.ofNat 2853392, Int.negSucc 2294127, Int.negSucc 1492482, Int.ofNat 2478685, Int.ofNat 351264, Int.negSucc 1232711, Int.ofNat 47148,
    Int.ofNat 369010, Int.negSucc 86906, Int.negSucc 59450, Int.ofNat 57091, Int.ofNat 6135, Int.negSucc 21999, Int.ofNat 355, Int.ofNat 2990,
    Int.negSucc 3276, Int.ofNat 935, Int.ofNat 1395, Int.negSucc 854, Int.negSucc 81, Int.ofNat 306, Int.negSucc 107, Int.negSucc 43,
    Int.ofNat 57, Int.negSucc 22, Int.negSucc 0, Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 37645383159, Int.negSucc 88345954682, Int.ofNat 91888578452, Int.negSucc 25227019860, Int.negSucc 114698204317, Int.ofNat 253334767946, Int.negSucc 304611552494, Int.ofNat 247958390922,
    Int.negSucc 136609732305, Int.ofNat 40911955603, Int.ofNat 6072868999, Int.negSucc 14307162618, Int.ofNat 8201761342, Int.negSucc 2761195137, Int.ofNat 727953713, Int.negSucc 263214529,
    Int.ofNat 93481095, Int.ofNat 4841128, Int.negSucc 26378960, Int.ofNat 9501515, Int.ofNat 4576637, Int.ofNat 2337347, Int.negSucc 10028348, Int.ofNat 6105432,
    Int.ofNat 7120206, Int.negSucc 13610827, Int.ofNat 6596084, Int.ofNat 2621688, Int.negSucc 9449234, Int.ofNat 6814230, Int.ofNat 1985658, Int.negSucc 4845151,
    Int.ofNat 3039913, Int.negSucc 449391, Int.negSucc 2929844, Int.ofNat 2396865, Int.ofNat 1256945, Int.negSucc 1648899, Int.negSucc 210854, Int.ofNat 626836,
    Int.negSucc 83750, Int.negSucc 141043, Int.ofNat 84274, Int.ofNat 20316, Int.negSucc 31550, Int.negSucc 61, Int.ofNat 4502, Int.negSucc 4342,
    Int.ofNat 439, Int.ofNat 2348, Int.negSucc 939, Int.negSucc 471, Int.ofNat 527, Int.negSucc 76, Int.negSucc 126, Int.ofNat 85,
    Int.negSucc 10, Int.negSucc 16, Int.ofNat 12, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 57234325304, Int.negSucc 117895278985, Int.ofNat 154170257875, Int.negSucc 251659358548, Int.ofNat 367369602094, Int.negSucc 404716613259, Int.ofNat 311640596128, Int.negSucc 137847113042,
    Int.negSucc 14820271770, Int.ofNat 83310977557, Int.negSucc 77613578296, Int.ofNat 44103954104, Int.negSucc 17196854960, Int.ofNat 4792173609, Int.negSucc 1092362301, Int.ofNat 266556980,
    Int.negSucc 39450010, Int.negSucc 29156567, Int.ofNat 23402078, Int.ofNat 2073981, Int.negSucc 8570931, Int.ofNat 2305114, Int.ofNat 254692, Int.ofNat 5289044,
    Int.negSucc 8521666, Int.ofNat 480354, Int.ofNat 6944885, Int.negSucc 8738234, Int.ofNat 3331558, Int.ofNat 5468135, Int.negSucc 6412893, Int.ofNat 1446068,
    Int.ofNat 2082116, Int.negSucc 3730142, Int.ofNat 1521175, Int.ofNat 2361075, Int.negSucc 1872442, Int.negSucc 698505, Int.ofNat 962831, Int.negSucc 17739,
    Int.negSucc 291386, Int.ofNat 120229, Int.ofNat 53213, Int.negSucc 52524, Int.negSucc 229, Int.ofNat 9587, Int.negSucc 7625, Int.negSucc 58,
    Int.ofNat 4015, Int.negSucc 1422, Int.negSucc 706, Int.ofNat 621, Int.ofNat 11, Int.negSucc 145, Int.negSucc 2, Int.ofNat 83,
    Int.negSucc 57, Int.ofNat 11, Int.ofNat 10, Int.negSucc 11, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 70459747493, Int.ofNat 155978415829, Int.negSucc 179380655612, Int.ofNat 164629070023, Int.negSucc 83446017608, Int.negSucc 42376949746, Int.ofNat 152068127090, Int.negSucc 193641875387,
    Int.ofNat 163052259503, Int.negSucc 98458612686, Int.ofNat 42150318679, Int.negSucc 11759053507, Int.ofNat 1622465181, Int.ofNat 61398404, Int.negSucc 82180138, Int.ofNat 91125923,
    Int.negSucc 68421921, Int.ofNat 13217618, Int.ofNat 18561347, Int.negSucc 15599562, Int.ofNat 1465272, Int.ofNat 3349036, Int.ofNat 399898, Int.negSucc 3247048,
    Int.negSucc 3132411, Int.ofNat 7458702, Int.negSucc 4522493, Int.negSucc 1527461, Int.ofNat 7079338, Int.negSucc 5157484, Int.negSucc 1465101, Int.ofNat 4044945,
    Int.negSucc 3110462, Int.negSucc 41242, Int.ofNat 3113733, Int.negSucc 1621918, Int.negSucc 1312355, Int.ofNat 1225692, Int.ofNat 145584, Int.negSucc 489586,
    Int.ofNat 148426, Int.ofNat 113523, Int.negSucc 89075, Int.negSucc 2960, Int.ofNat 23983, Int.negSucc 15433, Int.negSucc 2211, Int.ofNat 8649,
    Int.negSucc 2997, Int.negSucc 1305, Int.ofNat 1229, Int.negSucc 115, Int.negSucc 113, Int.negSucc 105, Int.ofNat 173, Int.negSucc 78,
    Int.negSucc 12, Int.ofNat 38, Int.negSucc 27, Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 52337210963, Int.ofNat 100785332194, Int.negSucc 101603205470, Int.ofNat 126825829895, Int.negSucc 172453414039, Int.ofNat 206067216684, Int.negSucc 196039266502, Int.ofNat 141907171743,
    Int.negSucc 73205432701, Int.ofNat 21638055019, Int.ofNat 1809124089, Int.negSucc 5762365558, Int.ofNat 3225154327, Int.negSucc 1100043651, Int.ofNat 345166539, Int.negSucc 127948546,
    Int.ofNat 21434319, Int.ofNat 21303850, Int.negSucc 15187384, Int.negSucc 3143054, Int.ofNat 8303467, Int.negSucc 3845024, Int.negSucc 866740, Int.negSucc 1654035,
    Int.ofNat 3978128, Int.negSucc 66428, Int.negSucc 4144946, Int.ofNat 5550835, Int.negSucc 2068806, Int.negSucc 3806108, Int.ofNat 4441184, Int.negSucc 1371223,
    Int.negSucc 1655085, Int.ofNat 3191689, Int.negSucc 914515, Int.negSucc 1897486, Int.ofNat 1314481, Int.ofNat 419932, Int.negSucc 713807, Int.ofNat 143484,
    Int.ofNat 216891, Int.negSucc 140299, Int.negSucc 18513, Int.ofNat 52945, Int.negSucc 24083, Int.negSucc 11476, Int.ofNat 17404, Int.negSucc 3141,
    Int.negSucc 4829, Int.ofNat 3086, Int.ofNat 52, Int.negSucc 662, Int.ofNat 73, Int.ofNat 210, Int.negSucc 99, Int.negSucc 40,
    Int.ofNat 69, Int.negSucc 39, Int.ofNat 10, Int.ofNat 2, Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc5_p5 : List (List Int) := [
  [
    Int.ofNat 78587292889, Int.negSucc 165365643819, Int.ofNat 174512522102, Int.negSucc 156354844242, Int.ofNat 102751790580, Int.negSucc 36225726123, Int.negSucc 11145971766, Int.ofNat 25008977793,
    Int.negSucc 15139787041, Int.ofNat 670678760, Int.ofNat 6569723919, Int.negSucc 6214706901, Int.ofNat 3174121036, Int.negSucc 993401816, Int.ofNat 218780892, Int.negSucc 85291402,
    Int.ofNat 47807816, Int.negSucc 6252618, Int.negSucc 14236554, Int.ofNat 10039943, Int.negSucc 448097, Int.negSucc 3479777, Int.ofNat 1090280, Int.ofNat 1242013,
    Int.ofNat 1673562, Int.negSucc 3891182, Int.ofNat 2331152, Int.ofNat 1011024, Int.negSucc 4385370, Int.ofNat 3145396, Int.ofNat 741811, Int.negSucc 2648107,
    Int.ofNat 2440132, Int.ofNat 83819, Int.negSucc 2229693, Int.ofNat 1129397, Int.ofNat 765740, Int.negSucc 893359, Int.ofNat 73738, Int.ofNat 358310,
    Int.negSucc 188953, Int.negSucc 58483, Int.ofNat 96712, Int.negSucc 28267, Int.negSucc 30667, Int.ofNat 28859, Int.ofNat 575, Int.negSucc 11905,
    Int.ofNat 5088, Int.ofNat 1757, Int.negSucc 2197, Int.ofNat 267, Int.ofNat 575, Int.negSucc 320, Int.negSucc 46, Int.ofNat 144,
    Int.negSucc 85, Int.ofNat 19, Int.ofNat 8, Int.negSucc 11, Int.ofNat 6, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 21309708397, Int.negSucc 36692158217, Int.ofNat 20320863200, Int.negSucc 1613141816, Int.negSucc 3566137301, Int.negSucc 15337795562, Int.ofNat 49323553329, Int.negSucc 75165754134,
    Int.ofNat 76622091727, Int.negSucc 57132041726, Int.ofNat 32124334055, Int.negSucc 13728762039, Int.ofNat 4437287273, Int.negSucc 1041995509, Int.ofNat 129918571, Int.ofNat 20760162,
    Int.negSucc 5268206, Int.negSucc 11514535, Int.ofNat 7013515, Int.ofNat 2009140, Int.negSucc 5034062, Int.ofNat 3135917, Int.ofNat 58965, Int.ofNat 114501,
    Int.negSucc 1305363, Int.negSucc 249852, Int.ofNat 2012795, Int.negSucc 2980630, Int.ofNat 1229497, Int.ofNat 2041479, Int.negSucc 2684444, Int.ofNat 1250286,
    Int.ofNat 1014470, Int.negSucc 2236073, Int.ofNat 713983, Int.ofNat 1146321, Int.negSucc 1000879, Int.negSucc 90035, Int.ofNat 544333, Int.negSucc 211753,
    Int.negSucc 143714, Int.ofNat 152910, Int.negSucc 16821, Int.negSucc 62337, Int.ofNat 38769, Int.ofNat 10313, Int.negSucc 20608, Int.ofNat 4746,
    Int.ofNat 5567, Int.negSucc 3858, Int.negSucc 377, Int.ofNat 1511, Int.negSucc 602, Int.negSucc 188, Int.ofNat 309, Int.negSucc 141,
    Int.ofNat 9, Int.ofNat 28, Int.negSucc 21, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 75193484235, Int.ofNat 156490963692, Int.negSucc 169440408569, Int.ofNat 175797777855, Int.negSucc 161868898109, Int.ofNat 123705890951, Int.negSucc 71822636735, Int.ofNat 24926130559,
    Int.ofNat 3066352165, Int.negSucc 11175720491, Int.ofNat 8180604215, Int.negSucc 3376078664, Int.ofNat 808122471, Int.negSucc 143164533, Int.ofNat 67403389, Int.negSucc 18757561,
    Int.negSucc 17818896, Int.ofNat 14898731, Int.ofNat 1261593, Int.negSucc 8241405, Int.ofNat 4692303, Int.ofNat 1832023, Int.negSucc 3621864, Int.ofNat 734304,
    Int.ofNat 42581, Int.ofNat 810488, Int.negSucc 1187706, Int.ofNat 84007, Int.ofNat 2147962, Int.negSucc 2077431, Int.ofNat 96337, Int.ofNat 1652397,
    Int.negSucc 1898992, Int.ofNat 98977, Int.ofNat 1494918, Int.negSucc 953345, Int.negSucc 383690, Int.ofNat 744928, Int.negSucc 161059, Int.negSucc 287593,
    Int.ofNat 202691, Int.ofNat 26951, Int.negSucc 106260, Int.ofNat 40860, Int.ofNat 28324, Int.negSucc 30047, Int.ofNat 1665, Int.ofNat 10790,
    Int.negSucc 5032, Int.negSucc 1788, Int.ofNat 2555, Int.negSucc 575, Int.negSucc 565, Int.ofNat 488, Int.negSucc 106, Int.negSucc 76,
    Int.ofNat 76, Int.negSucc 29, Int.ofNat 1, Int.ofNat 5, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 90376287435, Int.negSucc 197770831774, Int.ofNat 204907613083, Int.negSucc 126998111918, Int.negSucc 41705732809, Int.ofNat 213820488315, Int.negSucc 288055974013, Int.ofNat 239298658527,
    Int.negSucc 127025433968, Int.ofNat 29789442907, Int.ofNat 15742191684, Int.negSucc 20471889221, Int.ofNat 11024605362, Int.negSucc 3592002804, Int.ofNat 823081273, Int.negSucc 246485115,
    Int.ofNat 107094290, Int.negSucc 12491270, Int.negSucc 23958491, Int.ofNat 13283277, Int.ofNat 5763762, Int.negSucc 10162275, Int.ofNat 1606323, Int.ofNat 3783189,
    Int.negSucc 1798663, Int.negSucc 775177, Int.ofNat 669032, Int.ofNat 1350063, Int.negSucc 1545549, Int.negSucc 472102, Int.ofNat 1879004, Int.negSucc 1380027,
    Int.negSucc 540431, Int.ofNat 1694434, Int.negSucc 713932, Int.negSucc 763608, Int.ofNat 895156, Int.negSucc 2077, Int.negSucc 484254, Int.ofNat 219357,
    Int.ofNat 119616, Int.negSucc 157922, Int.ofNat 24490, Int.ofNat 57844, Int.negSucc 37840, Int.negSucc 5992, Int.ofNat 17457, Int.negSucc 5575,
    Int.negSucc 3626, Int.ofNat 3391, Int.negSucc 315, Int.negSucc 877, Int.ofNat 464, Int.ofNat 51, Int.negSucc 165, Int.ofNat 76,
    Int.ofNat 1, Int.negSucc 21, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7912503620, Int.ofNat 23338449836, Int.ofNat 60477057, Int.negSucc 118860866573, Int.ofNat 299267376173, Int.negSucc 413891238711, Int.ofNat 368962124565, Int.negSucc 197993063424,
    Int.ofNat 19309260349, Int.ofNat 76653537931, Int.negSucc 84548180057, Int.ofNat 51981941220, Int.negSucc 21399573758, Int.ofNat 6152443231, Int.negSucc 1400406465, Int.ofNat 374441226,
    Int.negSucc 99817854, Int.negSucc 14649973, Int.ofNat 28284120, Int.negSucc 2153023, Int.negSucc 12848985, Int.ofNat 5590870, Int.ofNat 5001370, Int.negSucc 4737824,
    Int.negSucc 189204, Int.ofNat 1992798, Int.negSucc 219120, Int.negSucc 1031147, Int.negSucc 140420, Int.ofNat 1366882, Int.negSucc 862803, Int.negSucc 752263,
    Int.ofNat 1503099, Int.negSucc 415847, Int.negSucc 951278, Int.ofNat 901719, Int.ofNat 161106, Int.negSucc 646583, Int.ofNat 209999, Int.ofNat 233826,
    Int.negSucc 212046, Int.negSucc 8399, Int.ofNat 99344, Int.negSucc 42309, Int.negSucc 22475, Int.ofNat 28066, Int.negSucc 4664, Int.negSucc 8089,
    Int.ofNat 5572, Int.negSucc 296, Int.negSucc 1247, Int.ofNat 504, Int.ofNat 100, Int.negSucc 96, Int.negSucc 57, Int.ofNat 94,
    Int.negSucc 48, Int.ofNat 4, Int.ofNat 11, Int.negSucc 10, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 53232244149, Int.ofNat 115034369114, Int.negSucc 136230248129, Int.ofNat 153352173999, Int.negSucc 140581614028, Int.ofNat 84166306123, Int.negSucc 2242295025, Int.negSucc 65079959629,
    Int.ofNat 89075676881, Int.negSucc 73201972633, Int.ofNat 42217211081, Int.negSucc 17542276749, Int.ofNat 5248136500, Int.negSucc 1193254433, Int.ofNat 254763326, Int.negSucc 37171572,
    Int.negSucc 22091509, Int.ofNat 16139595, Int.ofNat 2151667, Int.negSucc 7916580, Int.ofNat 2018513, Int.ofNat 4313137, Int.negSucc 3110797, Int.negSucc 890492,
    Int.ofNat 1863664, Int.negSucc 364190, Int.negSucc 606397, Int.negSucc 60121, Int.ofNat 734249, Int.negSucc 261055, Int.negSucc 722295, Int.ofNat 940431,
    Int.negSucc 8140, Int.negSucc 861733, Int.ofNat 614453, Int.ofNat 300940, Int.negSucc 621896, Int.ofNat 125079, Int.ofNat 302730, Int.negSucc 219130,
    Int.negSucc 49383, Int.ofNat 133194, Int.negSucc 39152, Int.negSucc 44836, Int.ofNat 40717, Int.negSucc 1042, Int.negSucc 16529, Int.ofNat 9436,
    Int.ofNat 379, Int.negSucc 2757, Int.ofNat 1065, Int.ofNat 148, Int.negSucc 131, Int.negSucc 156, Int.ofNat 200, Int.negSucc 86,
    Int.negSucc 9, Int.ofNat 37, Int.negSucc 29, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 12327112024, Int.ofNat 14527549127, Int.ofNat 7781899348, Int.negSucc 21339561382, Int.ofNat 5326731972, Int.ofNat 41533623175, Int.negSucc 94389931485, Int.ofNat 121059359292,
    Int.negSucc 109158869316, Int.ofNat 73076200150, Int.negSucc 36645247716, Int.ofNat 13587002037, Int.negSucc 3639594087, Int.ofNat 682766749, Int.negSucc 59171787, Int.negSucc 34818825,
    Int.ofNat 21248131, Int.ofNat 913239, Int.negSucc 5730197, Int.ofNat 1334264, Int.ofNat 2585751, Int.negSucc 2042738, Int.negSucc 762131, Int.ofNat 1615095,
    Int.negSucc 449994, Int.negSucc 433252, Int.ofNat 153631, Int.ofNat 237907, Int.negSucc 31614, Int.negSucc 408755, Int.ofNat 445431, Int.ofNat 127699,
    Int.negSucc 568528, Int.ofNat 312628, Int.ofNat 301975, Int.negSucc 467650, Int.ofNat 39372, Int.ofNat 301379, Int.negSucc 188381, Int.negSucc 82795,
    Int.ofNat 150929, Int.negSucc 27743, Int.negSucc 69720, Int.ofNat 50994, Int.ofNat 8417, Int.negSucc 28955, Int.ofNat 12403, Int.ofNat 4369,
    Int.negSucc 6333, Int.ofNat 1578, Int.ofNat 1071, Int.negSucc 734, Int.negSucc 159, Int.ofNat 390, Int.negSucc 182, Int.negSucc 18,
    Int.ofNat 76, Int.negSucc 53, Int.ofNat 22, Int.negSucc 4, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 26940879335, Int.negSucc 50408572968, Int.ofNat 51786703650, Int.negSucc 77535637400, Int.ofNat 126320425650, Int.negSucc 169293991712, Int.ofNat 174603629571, Int.negSucc 136417640409,
    Int.ofNat 78009106723, Int.negSucc 29050651172, Int.ofNat 3354810007, Int.ofNat 3600773383, Int.negSucc 2702307636, Int.ofNat 994698122, Int.negSucc 255808647, Int.ofNat 73295306,
    Int.negSucc 22850160, Int.ofNat 151180, Int.ofNat 5141117, Int.negSucc 1739945, Int.negSucc 1655755, Int.ofNat 1049351, Int.ofNat 922803, Int.negSucc 1070988,
    Int.negSucc 11465, Int.ofNat 488909, Int.negSucc 264026, Int.ofNat 13795, Int.negSucc 16131, Int.ofNat 145933, Int.ofNat 10313, Int.negSucc 243730,
    Int.ofNat 171912, Int.ofNat 143737, Int.negSucc 278625, Int.ofNat 30296, Int.ofNat 221736, Int.negSucc 149622, Int.negSucc 83661, Int.ofNat 147248,
    Int.negSucc 14655, Int.negSucc 89741, Int.ofNat 55495, Int.ofNat 23411, Int.negSucc 43387, Int.ofNat 12770, Int.ofNat 12047, Int.negSucc 11191,
    Int.ofNat 1058, Int.ofNat 3267, Int.negSucc 1665, Int.negSucc 507, Int.ofNat 936, Int.negSucc 374, Int.negSucc 100, Int.ofNat 206,
    Int.negSucc 124, Int.ofNat 37, Int.ofNat 3, Int.negSucc 11, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc5_p6 : List (List Int) := [
  [
    Int.ofNat 509016864, Int.ofNat 3496762056, Int.negSucc 30367805238, Int.ofNat 91120186346, Int.negSucc 155720872602, Int.ofNat 168696068091, Int.negSucc 107923878810, Int.ofNat 11155113258,
    Int.ofNat 61419735871, Int.negSucc 80540731837, Int.ofNat 60436268566, Int.negSucc 31335317803, Int.ofNat 11632071953, Int.negSucc 3106215345, Int.ofNat 631019047, Int.negSucc 124855217,
    Int.ofNat 24440831, Int.ofNat 4001169, Int.negSucc 6845368, Int.ofNat 445389, Int.ofNat 2621927, Int.negSucc 492631, Int.negSucc 1264916, Int.ofNat 436509,
    Int.ofNat 635034, Int.negSucc 593727, Int.ofNat 58291, Int.ofNat 225505, Int.negSucc 26703, Int.negSucc 79039, Int.negSucc 94672, Int.ofNat 171896,
    Int.ofNat 5618, Int.negSucc 186008, Int.ofNat 86466, Int.ofNat 127128, Int.negSucc 128959, Int.negSucc 56913, Int.ofNat 127671, Int.negSucc 1817,
    Int.negSucc 101357, Int.ofNat 51289, Int.ofNat 42495, Int.negSucc 55847, Int.ofNat 8487, Int.ofNat 22231, Int.negSucc 15192, Int.negSucc 1309,
    Int.ofNat 6109, Int.negSucc 2022, Int.negSucc 1559, Int.ofNat 1682, Int.negSucc 380, Int.negSucc 412, Int.ofNat 444, Int.negSucc 199,
    Int.ofNat 21, Int.ofNat 36, Int.negSucc 32, Int.ofNat 16, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 23714039022, Int.ofNat 45067042311, Int.negSucc 44222203183, Int.ofNat 55944331585, Int.negSucc 81357108580, Int.ofNat 106248847361, Int.negSucc 112069971741, Int.ofNat 92472834464,
    Int.negSucc 58231078317, Int.ofNat 26589673077, Int.negSucc 7624556918, Int.ofNat 512146826, Int.ofNat 629633556, Int.negSucc 324647953, Int.ofNat 114194041, Int.negSucc 50583507,
    Int.ofNat 15875368, Int.ofNat 3517121, Int.negSucc 5681985, Int.ofNat 572958, Int.ofNat 2657877, Int.negSucc 1233217, Int.negSucc 1311899, Int.ofNat 1355380,
    Int.ofNat 91095, Int.negSucc 655361, Int.ofNat 234108, Int.ofNat 265288, Int.negSucc 153510, Int.negSucc 267180, Int.ofNat 282993, Int.ofNat 86522,
    Int.negSucc 324733, Int.ofNat 137584, Int.ofNat 176961, Int.negSucc 181610, Int.negSucc 59572, Int.ofNat 138852, Int.ofNat 18290, Int.negSucc 119608,
    Int.ofNat 35617, Int.ofNat 70494, Int.negSucc 63398, Int.negSucc 4337, Int.ofNat 34831, Int.negSucc 16597, Int.negSucc 6234, Int.ofNat 9424,
    Int.negSucc 1767, Int.negSucc 2992, Int.ofNat 2298, Int.negSucc 119, Int.negSucc 827, Int.ofNat 613, Int.negSucc 161, Int.negSucc 67,
    Int.ofNat 91, Int.negSucc 48, Int.ofNat 14, Int.negSucc 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 75874552511, Int.negSucc 162071775856, Int.ofNat 166376426086, Int.negSucc 118955835458, Int.ofNat 15826817504, Int.ofNat 91185972858, Int.negSucc 141874893871, Int.ofNat 120838766611,
    Int.negSucc 62058175105, Int.ofNat 10577799629, Int.ofNat 12570704298, Int.negSucc 13445927982, Int.ofNat 6997823236, Int.negSucc 2238040988, Int.ofNat 479758754, Int.negSucc 131663477,
    Int.ofNat 66197611, Int.negSucc 14721299, Int.negSucc 11844961, Int.ofNat 10013269, Int.ofNat 1164072, Int.negSucc 5617248, Int.ofNat 1731204, Int.ofNat 2272660,
    Int.negSucc 1784043, Int.negSucc 340972, Int.ofNat 1004581, Int.negSucc 159617, Int.negSucc 638637, Int.ofNat 354269, Int.ofNat 368882, Int.negSucc 525239,
    Int.ofNat 51737, Int.ofNat 376431, Int.negSucc 259202, Int.negSucc 129267, Int.ofNat 200505, Int.ofNat 41971, Int.negSucc 148184, Int.ofNat 9276,
    Int.ofNat 106505, Int.negSucc 61044, Int.negSucc 29706, Int.ofNat 49038, Int.negSucc 12850, Int.negSucc 14627, Int.ofNat 12771, Int.negSucc 592,
    Int.negSucc 4679, Int.ofNat 2685, Int.ofNat 267, Int.negSucc 1129, Int.ofNat 608, Int.negSucc 32, Int.negSucc 156, Int.ofNat 112,
    Int.negSucc 36, Int.negSucc 1, Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 34216294888, Int.ofNat 77771563596, Int.negSucc 62857841904, Int.negSucc 38884872577, Int.ofNat 202860944002, Int.negSucc 317740886649, Int.ofNat 296682830347, Int.negSucc 162665480773,
    Int.ofNat 15405982869, Int.ofNat 65614135450, Int.negSucc 72806946852, Int.ofNat 45147972607, Int.negSucc 18738911268, Int.ofNat 5402300517, Int.negSucc 1215119455, Int.ofNat 328462534,
    Int.negSucc 97704613, Int.negSucc 7372333, Int.ofNat 26584953, Int.negSucc 5410329, Int.negSucc 9772040, Int.ofNat 5924627, Int.ofNat 3065414, Int.negSucc 4104102,
    Int.negSucc 73298, Int.ofNat 2072059, Int.negSucc 767198, Int.negSucc 849497, Int.ofNat 688378, Int.ofNat 412247, Int.negSucc 697004, Int.ofNat 14900,
    Int.ofNat 559681, Int.negSucc 362042, Int.negSucc 200967, Int.ofNat 326117, Int.ofNat 16154, Int.negSucc 193404, Int.ofNat 18008, Int.ofNat 130207,
    Int.negSucc 56653, Int.negSucc 58597, Int.ofNat 61428, Int.negSucc 1071, Int.negSucc 28850, Int.ofNat 15885, Int.ofNat 3495, Int.negSucc 8206,
    Int.ofNat 3301, Int.ofNat 941, Int.negSucc 1552, Int.ofNat 589, Int.ofNat 68, Int.negSucc 152, Int.ofNat 46, Int.ofNat 14,
    Int.negSucc 15, Int.ofNat 1, Int.ofNat 4, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 62109819567, Int.ofNat 129341596853, Int.negSucc 137722032510, Int.ofNat 132678030562, Int.negSucc 100156817958, Int.ofNat 42801268666, Int.ofNat 17624131762, Int.negSucc 55365698157,
    Int.ofNat 60289421533, Int.negSucc 42778840750, Int.ofNat 21201965519, Int.negSucc 7114290806, Int.ofNat 1462024855, Int.negSucc 198430225, Int.ofNat 74896248, Int.negSucc 18926215,
    Int.negSucc 23508185, Int.ofNat 18881240, Int.ofNat 566893, Int.negSucc 8227213, Int.ofNat 3113688, Int.ofNat 3248941, Int.negSucc 2973648, Int.negSucc 732281,
    Int.ofNat 1911823, Int.negSucc 447336, Int.negSucc 794432, Int.ofNat 515865, Int.ofNat 368826, Int.negSucc 493443, Int.negSucc 126692, Int.ofNat 514628,
    Int.negSucc 238986, Int.negSucc 250733, Int.ofNat 320850, Int.ofNat 14244, Int.negSucc 192315, Int.ofNat 30584, Int.ofNat 112158, Int.negSucc 38262,
    Int.negSucc 68903, Int.ofNat 53491, Int.ofNat 18462, Int.negSucc 41879, Int.ofNat 14680, Int.ofNat 11591, Int.negSucc 13648, Int.ofNat 3775,
    Int.ofNat 2464, Int.negSucc 2431, Int.ofNat 522, Int.ofNat 330, Int.negSucc 181, Int.negSucc 94, Int.ofNat 144, Int.negSucc 66,
    Int.negSucc 3, Int.ofNat 25, Int.negSucc 20, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 31092627412, Int.negSucc 75141767866, Int.ofNat 86736497798, Int.negSucc 49072452103, Int.negSucc 45027563848, Int.ofNat 145283901878, Int.negSucc 189718500768, Int.ofNat 160072176577,
    Int.negSucc 90002948600, Int.ofNat 27222982426, Int.ofNat 4388667081, Int.negSucc 10125475418, Int.ofNat 5913359633, Int.negSucc 2008528478, Int.ofNat 495382421, Int.negSucc 161180200,
    Int.ofNat 64752879, Int.negSucc 3700278, Int.negSucc 15097553, Int.ofNat 6523899, Int.ofNat 3978988, Int.negSucc 4661732, Int.negSucc 466936, Int.ofNat 2670990,
    Int.negSucc 758747, Int.negSucc 1035870, Int.ofNat 796027, Int.ofNat 232020, Int.negSucc 510625, Int.negSucc 48716, Int.ofNat 451460, Int.negSucc 198402,
    Int.negSucc 256452, Int.ofNat 321574, Int.ofNat 531, Int.negSucc 210583, Int.ofNat 78970, Int.ofNat 89631, Int.negSucc 51331, Int.negSucc 49761,
    Int.ofNat 38678, Int.ofNat 30970, Int.negSucc 45303, Int.ofNat 5437, Int.ofNat 23922, Int.negSucc 18545, Int.ofNat 1118, Int.ofNat 6422,
    Int.negSucc 3814, Int.negSucc 74, Int.ofNat 1020, Int.negSucc 227, Int.negSucc 378, Int.ofNat 351, Int.negSucc 97, Int.negSucc 58,
    Int.ofNat 80, Int.negSucc 48, Int.ofNat 18, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9373731599, Int.negSucc 11192259809, Int.ofNat 15323446247, Int.negSucc 72137902284, Int.ofNat 171243912357, Int.negSucc 246326322433, Int.ofNat 239303503315, Int.negSucc 156264648539,
    Int.ofNat 55156839728, Int.ofNat 10857478708, Int.negSucc 29957896171, Int.ofNat 22108424508, Int.negSucc 9932878062, Int.ofNat 3000175463, Int.negSucc 694442658, Int.ofNat 189897453,
    Int.negSucc 57561133, Int.negSucc 2650682, Int.ofNat 14669603, Int.negSucc 3670199, Int.negSucc 4993554, Int.ofNat 3323238, Int.ofNat 1478588, Int.negSucc 2084394,
    Int.negSucc 107947, Int.ofNat 1128958, Int.negSucc 441381, Int.negSucc 390259, Int.ofNat 343027, Int.ofNat 163714, Int.negSucc 266586, Int.negSucc 62144,
    Int.ofNat 266929, Int.negSucc 99304, Int.negSucc 157003, Int.ofNat 156944, Int.ofNat 24998, Int.negSucc 93305, Int.ofNat 16572, Int.ofNat 25138,
    Int.ofNat 11754, Int.negSucc 29135, Int.negSucc 4521, Int.ofNat 31189, Int.negSucc 19238, Int.negSucc 4667, Int.ofNat 12128, Int.negSucc 5216,
    Int.negSucc 1459, Int.ofNat 2157, Int.negSucc 168, Int.negSucc 881, Int.ofNat 570, Int.ofNat 31, Int.negSucc 280, Int.ofNat 219,
    Int.negSucc 86, Int.ofNat 4, Int.ofNat 19, Int.negSucc 16, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9539157264, Int.negSucc 15614260419, Int.negSucc 13821146254, Int.ofNat 88170511558, Int.negSucc 171909277529, Int.ofNat 193785788483, Int.negSucc 122995162646, Int.ofNat 5322312540,
    Int.ofNat 83355090262, Int.negSucc 105419310945, Int.ofNat 78407395133, Int.negSucc 40491793714, Int.ofNat 14972438992, Int.negSucc 3984361698, Int.ofNat 825865587, Int.negSucc 181889028,
    Int.ofNat 39565995, Int.ofNat 7654225, Int.negSucc 11769293, Int.ofNat 311187, Int.ofNat 5193922, Int.negSucc 1611523, Int.negSucc 2011559, Int.ofNat 1247009,
    Int.ofNat 663300, Int.negSucc 916386, Int.ofNat 20463, Int.ofNat 517176, Int.negSucc 190328, Int.negSucc 235085, Int.ofNat 147018, Int.ofNat 133891,
    Int.negSucc 154668, Int.negSucc 53247, Int.ofNat 166964, Int.negSucc 41921, Int.negSucc 108475, Int.ofNat 85203, Int.ofNat 9481, Int.negSucc 26586,
    Int.ofNat 1497, Int.negSucc 8517, Int.ofNat 25350, Int.negSucc 13243, Int.negSucc 10248, Int.ofNat 15212, Int.negSucc 4412, Int.negSucc 3749,
    Int.ofNat 3105, Int.ofNat 425, Int.negSucc 1659, Int.ofNat 716, Int.ofNat 347, Int.negSucc 611, Int.ofNat 361, Int.negSucc 79,
    Int.negSucc 48, Int.ofNat 61, Int.negSucc 36, Int.ofNat 14, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc5_p7 : List (List Int) := [
  [
    Int.ofNat 8553689423, Int.negSucc 22452320705, Int.ofNat 25158625867, Int.negSucc 1238207969, Int.negSucc 53668884754, Int.ofNat 113408953456, Int.negSucc 142348258543, Int.ofNat 126135401796,
    Int.negSucc 80993965982, Int.ofNat 35681742543, Int.negSucc 8154129521, Int.negSucc 1491859764, Int.ofNat 2085934915, Int.negSucc 835003014, Int.ofNat 194469422, Int.negSucc 59340686,
    Int.ofNat 32894573, Int.negSucc 8065583, Int.negSucc 6054878, Int.ofNat 5612631, Int.ofNat 494701, Int.negSucc 2957011, Int.ofNat 720069, Int.ofNat 1294105,
    Int.negSucc 842189, Int.negSucc 329992, Int.ofNat 616948, Int.negSucc 81170, Int.negSucc 343366, Int.ofNat 161759, Int.ofNat 167386, Int.negSucc 161230,
    Int.negSucc 64451, Int.ofNat 163276, Int.negSucc 20145, Int.negSucc 140803, Int.ofNat 100923, Int.ofNat 32357, Int.negSucc 63712, Int.ofNat 16688,
    Int.negSucc 683, Int.ofNat 13327, Int.negSucc 6053, Int.negSucc 13245, Int.ofNat 14917, Int.negSucc 1839, Int.negSucc 6072, Int.ofNat 3482,
    Int.ofNat 1347, Int.negSucc 2398, Int.ofNat 699, Int.ofNat 743, Int.negSucc 899, Int.ofNat 405, Int.ofNat 5, Int.negSucc 136,
    Int.ofNat 104, Int.negSucc 45, Int.ofNat 9, Int.ofNat 1, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4602893798, Int.ofNat 10108964129, Int.ofNat 1786668583, Int.negSucc 45274300418, Int.ofNat 104884066155, Int.negSucc 136041857065, Int.ofNat 110635620508, Int.negSucc 46219215445,
    Int.negSucc 13761324971, Int.ofNat 40482208029, Int.negSucc 36458086773, Int.ofNat 20779079222, Int.negSucc 8197087177, Int.ofNat 2275211736, Int.negSucc 485944335, Int.ofNat 118958390,
    Int.negSucc 33481894, Int.negSucc 2501251, Int.ofNat 9292065, Int.negSucc 1888481, Int.negSucc 3472588, Int.ofNat 1969824, Int.ofNat 1106489, Int.negSucc 1313881,
    Int.negSucc 116397, Int.ofNat 724287, Int.negSucc 218064, Int.negSucc 346528, Int.ofNat 257141, Int.ofNat 128437, Int.negSucc 201248, Int.negSucc 7237,
    Int.ofNat 131935, Int.negSucc 28147, Int.negSucc 124882, Int.ofNat 99716, Int.ofNat 44334, Int.negSucc 92407, Int.ofNat 28869, Int.ofNat 13960,
    Int.negSucc 4582, Int.negSucc 594, Int.negSucc 10603, Int.ofNat 11554, Int.ofNat 64, Int.negSucc 6526, Int.ofNat 2822, Int.ofNat 2229,
    Int.negSucc 2666, Int.ofNat 334, Int.ofNat 1218, Int.negSucc 1110, Int.ofNat 358, Int.ofNat 134, Int.negSucc 225, Int.ofNat 133,
    Int.negSucc 41, Int.negSucc 0, Int.ofNat 9, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6534512765, Int.ofNat 13227902630, Int.negSucc 13856210541, Int.ofNat 13989932230, Int.negSucc 10517816766, Int.ofNat 1263126093, Int.ofNat 11063894286, Int.negSucc 20041591372,
    Int.ofNat 21264624868, Int.negSucc 15950012379, Int.ofNat 8809446106, Int.negSucc 3582163476, Int.ofNat 1062827405, Int.negSucc 244267419, Int.ofNat 58135491, Int.negSucc 14422214,
    Int.negSucc 1524292, Int.ofNat 3906525, Int.negSucc 559376, Int.negSucc 1599177, Int.ofNat 809216, Int.ofNat 599324, Int.negSucc 632283, Int.negSucc 109986,
    Int.ofNat 373321, Int.negSucc 80920, Int.negSucc 192672, Int.ofNat 121090, Int.ofNat 97931, Int.negSucc 130414, Int.ofNat 4295, Int.ofNat 59485,
    Int.ofNat 41, Int.negSucc 72743, Int.ofNat 42001, Int.ofNat 53289, Int.negSucc 78419, Int.ofNat 20747, Int.ofNat 20695, Int.negSucc 13752,
    Int.ofNat 3368, Int.negSucc 7235, Int.ofNat 6913, Int.ofNat 1561, Int.negSucc 5503, Int.ofNat 1517, Int.ofNat 2690, Int.negSucc 2373,
    Int.negSucc 191, Int.ofNat 1575, Int.negSucc 1187, Int.ofNat 260, Int.ofNat 261, Int.negSucc 301, Int.ofNat 155, Int.negSucc 35,
    Int.negSucc 11, Int.ofNat 16, Int.negSucc 9, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3321208805, Int.ofNat 6722802697, Int.negSucc 6968239289, Int.ofNat 7410142024, Int.negSucc 8018840204, Int.ofNat 8475102342, Int.negSucc 8197411864, Int.ofNat 6830957055,
    Int.negSucc 4689484862, Int.ofNat 2561675199, Int.negSucc 1078720451, Int.ofNat 341922795, Int.negSucc 84463617, Int.ofNat 19899466, Int.negSucc 4366923, Int.negSucc 637707,
    Int.ofNat 1167629, Int.negSucc 70454, Int.negSucc 518508, Int.ofNat 208669, Int.ofNat 243240, Int.negSucc 212595, Int.negSucc 73140, Int.ofNat 154058,
    Int.negSucc 27414, Int.negSucc 63825, Int.ofNat 19433, Int.ofNat 70716, Int.negSucc 74234, Int.ofNat 7955, Int.ofNat 22651, Int.ofNat 122,
    Int.negSucc 20215, Int.negSucc 3826, Int.ofNat 47934, Int.negSucc 49706, Int.ofNat 6637, Int.ofNat 22345, Int.negSucc 15951, Int.ofNat 4460,
    Int.negSucc 3739, Int.ofNat 2932, Int.ofNat 2025, Int.negSucc 3649, Int.ofNat 190, Int.ofNat 2611, Int.negSucc 1646, Int.negSucc 764,
    Int.ofNat 1766, Int.negSucc 1121, Int.ofNat 117, Int.ofNat 374, Int.negSucc 355, Int.ofNat 165, Int.negSucc 26, Int.negSucc 22,
    Int.ofNat 22, Int.negSucc 12, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1599539847, Int.negSucc 3163730327, Int.ofNat 3054788500, Int.negSucc 2863822880, Int.ofNat 2574390264, Int.negSucc 2167080079, Int.ofNat 1649247663, Int.negSucc 1088849733,
    Int.ofNat 597761071, Int.negSucc 261979644, Int.ofNat 88733649, Int.negSucc 23507530, Int.ofNat 5530225, Int.negSucc 1081438, Int.negSucc 202363, Int.ofNat 286183,
    Int.ofNat 9069, Int.negSucc 135991, Int.ofNat 45619, Int.ofNat 65388, Int.negSucc 36732, Int.negSucc 53086, Int.ofNat 75044, Int.negSucc 28676,
    Int.ofNat 3132, Int.negSucc 19823, Int.ofNat 43127, Int.negSucc 33288, Int.negSucc 1872, Int.ofNat 19429, Int.negSucc 14410, Int.ofNat 11389,
    Int.negSucc 21310, Int.ofNat 32087, Int.negSucc 22407, Int.negSucc 4738, Int.ofNat 20178, Int.negSucc 13624, Int.ofNat 3461, Int.negSucc 1056,
    Int.ofNat 589, Int.ofNat 1520, Int.negSucc 1718, Int.negSucc 676, Int.ofNat 2019, Int.negSucc 698, Int.negSucc 1251, Int.ofNat 1763,
    Int.negSucc 927, Int.negSucc 54, Int.ofNat 465, Int.negSucc 383, Int.ofNat 161, Int.negSucc 14, Int.negSucc 32, Int.ofNat 28,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 333002160, Int.ofNat 649809374, Int.negSucc 602216141, Int.ofNat 526512372, Int.negSucc 428585673, Int.ofNat 318027666, Int.negSucc 208789676, Int.ofNat 116920976,
    Int.negSucc 53633599, Int.ofNat 19436317, Int.negSucc 5519847, Int.ofNat 1316214, Int.negSucc 241668, Int.negSucc 38615, Int.ofNat 41175, Int.ofNat 25673,
    Int.negSucc 55669, Int.ofNat 32009, Int.negSucc 15962, Int.ofNat 24399, Int.negSucc 48789, Int.ofNat 47997, Int.negSucc 29932, Int.ofNat 16961,
    Int.negSucc 15787, Int.ofNat 13340, Int.negSucc 871, Int.negSucc 16730, Int.ofNat 25550, Int.negSucc 23110, Int.ofNat 19746, Int.negSucc 18287,
    Int.ofNat 14410, Int.negSucc 3726, Int.negSucc 10216, Int.ofNat 15682, Int.negSucc 9497, Int.ofNat 1908, Int.ofNat 273, Int.negSucc 147,
    Int.ofNat 579, Int.negSucc 317, Int.negSucc 873, Int.ofNat 1090, Int.ofNat 231, Int.negSucc 1543, Int.ofNat 1572, Int.negSucc 643,
    Int.negSucc 227, Int.ofNat 522, Int.negSucc 382, Int.ofNat 145, Int.negSucc 0, Int.negSucc 41, Int.ofNat 32, Int.negSucc 15,
    Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 46386787, Int.negSucc 89535559, Int.ofNat 80321685, Int.negSucc 66444461, Int.ofNat 50015411, Int.negSucc 33519578, Int.ofNat 19442101, Int.negSucc 9407760,
    Int.ofNat 3673488, Int.negSucc 1136944, Int.ofNat 301610, Int.negSucc 77635, Int.ofNat 26985, Int.negSucc 29091, Int.ofNat 42513, Int.negSucc 48103,
    Int.ofNat 40332, Int.negSucc 36800, Int.ofNat 33245, Int.negSucc 34141, Int.ofNat 24916, Int.negSucc 13783, Int.ofNat 2193, Int.ofNat 4230,
    Int.negSucc 11254, Int.ofNat 18663, Int.negSucc 24520, Int.ofNat 25305, Int.negSucc 20247, Int.ofNat 13922, Int.negSucc 7869, Int.ofNat 1329,
    Int.ofNat 5523, Int.negSucc 10660, Int.ofNat 10711, Int.negSucc 5730, Int.ofNat 900, Int.ofNat 405, Int.ofNat 41, Int.negSucc 183,
    Int.ofNat 269, Int.negSucc 480, Int.ofNat 82, Int.ofNat 939, Int.negSucc 1584, Int.ofNat 1234, Int.negSucc 321, Int.negSucc 377,
    Int.ofNat 541, Int.negSucc 354, Int.ofNat 118, Int.ofNat 15, Int.negSucc 48, Int.ofNat 35, Int.negSucc 16, Int.ofNat 5,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4928753, Int.ofNat 9414757, Int.negSucc 8210969, Int.ofNat 6460414, Int.negSucc 4542433, Int.ofNat 2777828, Int.negSucc 1454351, Int.ofNat 629669,
    Int.negSucc 240567, Int.ofNat 91600, Int.negSucc 53697, Int.ofNat 40729, Int.negSucc 39872, Int.ofNat 38691, Int.negSucc 34043, Int.ofNat 29461,
    Int.negSucc 20372, Int.ofNat 16281, Int.negSucc 6629, Int.ofNat 889, Int.ofNat 9466, Int.negSucc 14757, Int.ofNat 20037, Int.negSucc 22112,
    Int.ofNat 23087, Int.negSucc 21596, Int.ofNat 17225, Int.negSucc 11011, Int.ofNat 4357, Int.ofNat 1044, Int.negSucc 5363, Int.ofNat 8056,
    Int.negSucc 8597, Int.ofNat 6728, Int.negSucc 3313, Int.ofNat 643, Int.negSucc 14, Int.ofNat 355, Int.negSucc 391, Int.ofNat 117,
    Int.ofNat 222, Int.negSucc 748, Int.ofNat 1308, Int.negSucc 1387, Int.ofNat 813, Int.negSucc 14, Int.negSucc 480, Int.ofNat 520,
    Int.negSucc 306, Int.ofNat 85, Int.ofNat 29, Int.negSucc 52, Int.ofNat 36, Int.negSucc 16, Int.ofNat 5, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc5_p8 : List (List Int) := [
  [
    Int.ofNat 439160, Int.negSucc 829010, Int.ofNat 711086, Int.negSucc 537721, Int.ofNat 366617, Int.negSucc 215560, Int.ofNat 119462, Int.negSucc 61413,
    Int.ofNat 40633, Int.negSucc 28101, Int.ofNat 24956, Int.negSucc 18678, Int.ofNat 15017, Int.negSucc 8894, Int.ofNat 2984, Int.ofNat 2600,
    Int.negSucc 8922, Int.ofNat 12974, Int.negSucc 18362, Int.ofNat 20424, Int.negSucc 22857, Int.ofNat 21778, Int.negSucc 20294, Int.ofNat 16724,
    Int.negSucc 12291, Int.ofNat 7111, Int.negSucc 1743, Int.negSucc 2630, Int.ofNat 5704, Int.negSucc 7209, Int.ofNat 7341, Int.negSucc 6182,
    Int.ofNat 4216, Int.negSucc 2116, Int.ofNat 707, Int.negSucc 303, Int.ofNat 295, Int.negSucc 34, Int.negSucc 452, Int.ofNat 904,
    Int.negSucc 1230, Int.ofNat 1323, Int.negSucc 1020, Int.ofNat 386, Int.ofNat 233, Int.negSucc 526, Int.ofNat 465, Int.negSucc 243,
    Int.ofNat 49, Int.ofNat 41, Int.negSucc 54, Int.ofNat 35, Int.negSucc 15, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 39824, Int.ofNat 60273, Int.negSucc 64975, Int.ofNat 35932, Int.negSucc 35963, Int.ofNat 10944, Int.negSucc 15251, Int.negSucc 1111,
    Int.negSucc 4686, Int.negSucc 6619, Int.ofNat 3841, Int.negSucc 11334, Int.ofNat 12290, Int.negSucc 15659, Int.ofNat 19332, Int.negSucc 18536,
    Int.ofNat 23017, Int.negSucc 18945, Int.ofNat 22084, Int.negSucc 16138, Int.ofNat 16352, Int.negSucc 10181, Int.ofNat 7679, Int.negSucc 2699,
    Int.negSucc 840, Int.ofNat 3816, Int.negSucc 6101, Int.ofNat 6732, Int.negSucc 6744, Int.ofNat 5718, Int.negSucc 4328, Int.ofNat 2777,
    Int.negSucc 1458, Int.ofNat 571, Int.negSucc 114, Int.negSucc 199, Int.ofNat 615, Int.negSucc 1053, Int.ofNat 1316, Int.negSucc 1320,
    Int.ofNat 1064, Int.negSucc 581, Int.ofNat 18, Int.ofNat 394, Int.negSucc 513, Int.ofNat 386, Int.negSucc 175, Int.ofNat 16,
    Int.ofNat 50, Int.negSucc 52, Int.ofNat 32, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 577, Int.ofNat 20006, Int.negSucc 2792, Int.ofNat 21854, Int.negSucc 6469, Int.ofNat 23605, Int.negSucc 10437, Int.ofNat 24180,
    Int.negSucc 14346, Int.ofNat 23669, Int.negSucc 17959, Int.ofNat 21944, Int.negSucc 20355, Int.ofNat 18776, Int.negSucc 20419, Int.ofNat 14208,
    Int.negSucc 17415, Int.ofNat 8685, Int.negSucc 11510, Int.ofNat 2945, Int.negSucc 4094, Int.negSucc 2049, Int.ofNat 2513, Int.negSucc 5380,
    Int.ofNat 6237, Int.negSucc 6403, Int.ofNat 6411, Int.negSucc 5206, Int.ofNat 4263, Int.negSucc 2872, Int.ofNat 1733, Int.negSucc 753,
    Int.ofNat 35, Int.ofNat 475, Int.negSucc 870, Int.ofNat 1200, Int.negSucc 1396, Int.ofNat 1362, Int.negSucc 1092, Int.ofNat 659,
    Int.negSucc 169, Int.negSucc 245, Int.ofNat 464, Int.negSucc 453, Int.ofNat 293, Int.negSucc 110, Int.negSucc 11, Int.ofNat 54,
    Int.negSucc 49, Int.ofNat 28, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 11336, Int.negSucc 17596, Int.ofNat 22637, Int.negSucc 17574, Int.ofNat 22376, Int.negSucc 17306, Int.ofNat 21589, Int.negSucc 16551,
    Int.ofNat 19993, Int.negSucc 15081, Int.ofNat 17328, Int.negSucc 12686, Int.ofNat 13466, Int.negSucc 9289, Int.ofNat 8582, Int.negSucc 5095,
    Int.ofNat 3246, Int.negSucc 649, Int.negSucc 1640, Int.ofNat 3214, Int.negSucc 5094, Int.ofNat 5627, Int.negSucc 6469, Int.ofNat 6097,
    Int.negSucc 5795, Int.ofNat 4823, Int.negSucc 3815, Int.ofNat 2670, Int.negSucc 1586, Int.ofNat 637, Int.ofNat 138, Int.negSucc 722,
    Int.ofNat 1131, Int.negSucc 1379, Int.ofNat 1467, Int.negSucc 1376, Int.ofNat 1098, Int.negSucc 687, Int.ofNat 239, Int.ofNat 145,
    Int.negSucc 389, Int.ofNat 453, Int.negSucc 364, Int.ofNat 201, Int.negSucc 54, Int.negSucc 30, Int.ofNat 54, Int.negSucc 43,
    Int.ofNat 24, Int.negSucc 9, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 13282, Int.negSucc 4443, Int.negSucc 25933, Int.negSucc 4211, Int.negSucc 23983, Int.negSucc 3715, Int.negSucc 20607, Int.negSucc 2924,
    Int.negSucc 15776, Int.negSucc 1882, Int.negSucc 9713, Int.negSucc 787, Int.negSucc 3053, Int.negSucc 5, Int.ofNat 3142, Int.ofNat 48,
    Int.ofNat 7632, Int.negSucc 814, Int.ofNat 9500, Int.negSucc 2270, Int.ofNat 8690, Int.negSucc 3474, Int.ofNat 6136, Int.negSucc 3545,
    Int.ofNat 3217, Int.negSucc 2300, Int.ofNat 912, Int.negSucc 474, Int.negSucc 567, Int.ofNat 944, Int.negSucc 1366, Int.ofNat 1519,
    Int.negSucc 1518, Int.ofNat 1354, Int.negSucc 1056, Int.ofNat 668, Int.negSucc 258, Int.negSucc 95, Int.ofNat 331, Int.negSucc 424,
    Int.ofNat 386, Int.negSucc 262, Int.ofNat 120, Int.negSucc 11, Int.negSucc 42, Int.ofNat 50, Int.negSucc 36, Int.ofNat 19,
    Int.negSucc 7, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7037, Int.ofNat 14314, Int.ofNat 13503, Int.ofNat 13925, Int.ofNat 11774, Int.ofNat 13057, Int.ofNat 8891, Int.ofNat 11591,
    Int.ofNat 4965, Int.ofNat 9483, Int.ofNat 343, Int.ofNat 6887, Int.negSucc 4297, Int.ofNat 4221, Int.negSucc 8007, Int.ofNat 2072,
    Int.negSucc 9827, Int.ofNat 916, Int.negSucc 9267, Int.ofNat 754, Int.negSucc 6700, Int.ofNat 998, Int.negSucc 3325, Int.ofNat 851,
    Int.negSucc 493, Int.ofNat 11, Int.ofNat 1107, Int.negSucc 1028, Int.ofNat 1640, Int.negSucc 1531, Int.ofNat 1519, Int.negSucc 1280,
    Int.ofNat 966, Int.negSucc 597, Int.ofNat 229, Int.ofNat 83, Int.negSucc 298, Int.ofNat 394, Int.negSucc 381, Int.ofNat 290,
    Int.negSucc 167, Int.ofNat 55, Int.ofNat 17, Int.negSucc 46, Int.ofNat 44, Int.negSucc 29, Int.ofNat 15, Int.negSucc 5,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2150, Int.negSucc 6662, Int.ofNat 4443, Int.negSucc 6631, Int.ofNat 4846, Int.negSucc 6529, Int.ofNat 5434, Int.negSucc 6289,
    Int.ofNat 6080, Int.negSucc 5847, Int.ofNat 6598, Int.negSucc 5169, Int.ofNat 6769, Int.negSucc 4276, Int.ofNat 6381, Int.negSucc 3243,
    Int.ofNat 5319, Int.negSucc 2167, Int.ofNat 3656, Int.negSucc 1118, Int.ofNat 1700, Int.negSucc 132, Int.negSucc 81, Int.ofNat 733,
    Int.negSucc 1261, Int.ofNat 1331, Int.negSucc 1670, Int.ofNat 1479, Int.negSucc 1431, Int.ofNat 1127, Int.negSucc 828, Int.ofNat 482,
    Int.negSucc 161, Int.negSucc 103, Int.ofNat 284, Int.negSucc 369, Int.ofNat 364, Int.negSucc 294, Int.ofNat 191, Int.negSucc 87,
    Int.ofNat 9, Int.ofNat 33, Int.negSucc 44, Int.ofNat 36, Int.negSucc 22, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7227, Int.negSucc 4275, Int.negSucc 14245, Int.negSucc 3910, Int.negSucc 13578, Int.negSucc 3161, Int.negSucc 12359, Int.negSucc 2019,
    Int.negSucc 10501, Int.negSucc 547, Int.negSucc 8016, Int.ofNat 1055, Int.negSucc 5097, Int.ofNat 2434, Int.negSucc 2150, Int.ofNat 3149,
    Int.ofNat 299, Int.ofNat 2882, Int.ofNat 1824, Int.ofNat 1686, Int.ofNat 2330, Int.ofNat 95, Int.ofNat 2111, Int.negSucc 1119,
    Int.ofNat 1614, Int.negSucc 1459, Int.ofNat 1101, Int.negSucc 1036, Int.ofNat 578, Int.negSucc 363, Int.ofNat 59, Int.ofNat 143,
    Int.negSucc 285, Int.ofNat 348, Int.negSucc 342, Int.ofNat 283, Int.negSucc 196, Int.ofNat 105, Int.negSucc 30, Int.negSucc 17,
    Int.ofNat 38, Int.negSucc 38, Int.ofNat 28, Int.negSucc 16, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc5_p9 : List (List Int) := [
  [
    Int.ofNat 5982, Int.ofNat 7302, Int.ofNat 11693, Int.ofNat 6916, Int.ofNat 10849, Int.ofNat 6107, Int.ofNat 9375, Int.ofNat 4843,
    Int.ofNat 7246, Int.ofNat 3165, Int.ofNat 4555, Int.ofNat 1262, Int.ofNat 1597, Int.negSucc 494, Int.negSucc 1125, Int.negSucc 1636,
    Int.negSucc 3031, Int.negSucc 1817, Int.negSucc 3721, Int.negSucc 1081, Int.negSucc 3240, Int.ofNat 39, Int.negSucc 2109, Int.ofNat 807,
    Int.negSucc 998, Int.ofNat 823, Int.negSucc 274, Int.ofNat 322, Int.ofNat 109, Int.negSucc 156, Int.ofNat 301, Int.negSucc 327,
    Int.ofNat 315, Int.negSucc 261, Int.ofNat 187, Int.negSucc 108, Int.ofNat 41, Int.ofNat 5, Int.negSucc 30, Int.ofNat 36,
    Int.negSucc 31, Int.ofNat 21, Int.negSucc 11, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1636, Int.negSucc 3300, Int.negSucc 3133, Int.negSucc 3173, Int.negSucc 2715, Int.negSucc 2904, Int.negSucc 2016, Int.negSucc 2475,
    Int.negSucc 1059, Int.negSucc 1897, Int.ofNat 76, Int.negSucc 1233, Int.ofNat 1229, Int.negSucc 609, Int.ofNat 2162, Int.negSucc 181,
    Int.ofNat 2632, Int.negSucc 51, Int.ofNat 2499, Int.negSucc 175, Int.ofNat 1843, Int.negSucc 355, Int.ofNat 964, Int.negSucc 361,
    Int.ofNat 217, Int.negSucc 135, Int.negSucc 200, Int.ofNat 153, Int.negSucc 327, Int.ofNat 287, Int.negSucc 286, Int.ofNat 231,
    Int.negSucc 167, Int.ofNat 101, Int.negSucc 44, Int.ofNat 1, Int.ofNat 23, Int.negSucc 32, Int.ofNat 30, Int.negSucc 23,
    Int.ofNat 14, Int.negSucc 7, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1715, Int.negSucc 1442, Int.negSucc 3422, Int.negSucc 1328, Int.negSucc 3383, Int.negSucc 1093, Int.negSucc 3278, Int.negSucc 732,
    Int.negSucc 3063, Int.negSucc 254, Int.negSucc 2706, Int.ofNat 290, Int.negSucc 2205, Int.ofNat 807, Int.negSucc 1610, Int.ofNat 1163,
    Int.negSucc 1009, Int.ofNat 1237, Int.negSucc 496, Int.ofNat 995, Int.negSucc 129, Int.ofNat 538, Int.ofNat 96, Int.ofNat 71,
    Int.ofNat 221, Int.negSucc 217, Int.ofNat 268, Int.negSucc 280, Int.ofNat 235, Int.negSucc 199, Int.ofNat 139, Int.negSucc 86,
    Int.ofNat 39, Int.negSucc 3, Int.negSucc 18, Int.ofNat 28, Int.negSucc 28, Int.ofNat 23, Int.negSucc 16, Int.ofNat 9,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2538, Int.ofNat 3203, Int.ofNat 5004, Int.ofNat 3021, Int.ofNat 4772, Int.ofNat 2639, Int.ofNat 4340, Int.ofNat 2044,
    Int.ofNat 3672, Int.ofNat 1251, Int.ofNat 2768, Int.ofNat 341, Int.ofNat 1704, Int.negSucc 523, Int.ofNat 643, Int.negSucc 1129,
    Int.negSucc 202, Int.negSucc 1296, Int.negSucc 663, Int.negSucc 1004, Int.negSucc 717, Int.negSucc 450, Int.negSucc 519, Int.ofNat 42,
    Int.negSucc 289, Int.ofNat 252, Int.negSucc 153, Int.ofNat 204, Int.negSucc 84, Int.ofNat 80, Int.negSucc 26, Int.ofNat 2,
    Int.ofNat 16, Int.negSucc 24, Int.ofNat 26, Int.negSucc 22, Int.ofNat 16, Int.negSucc 10, Int.ofNat 6, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1675, Int.negSucc 2345, Int.negSucc 3288, Int.negSucc 2221, Int.negSucc 3091, Int.negSucc 1963, Int.negSucc 2736, Int.negSucc 1559,
    Int.negSucc 2205, Int.negSucc 1019, Int.negSucc 1512, Int.negSucc 399, Int.negSucc 725, Int.ofNat 189, Int.ofNat 23, Int.ofNat 603,
    Int.ofNat 572, Int.ofNat 724, Int.ofNat 800, Int.ofNat 547, Int.ofNat 708, Int.ofNat 212, Int.ofNat 437, Int.negSucc 64,
    Int.ofNat 180, Int.negSucc 151, Int.ofNat 42, Int.negSucc 89, Int.negSucc 2, Int.negSucc 8, Int.negSucc 18, Int.ofNat 21,
    Int.negSucc 23, Int.ofNat 20, Int.negSucc 16, Int.ofNat 11, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 514, Int.ofNat 762, Int.ofNat 1000, Int.ofNat 725, Int.ofNat 913, Int.ofNat 646, Int.ofNat 762, Int.ofNat 524,
    Int.ofNat 546, Int.ofNat 360, Int.ofNat 277, Int.ofNat 175, Int.negSucc 11, Int.ofNat 1, Int.negSucc 268, Int.negSucc 115,
    Int.negSucc 430, Int.negSucc 143, Int.negSucc 457, Int.negSucc 88, Int.negSucc 358, Int.negSucc 0, Int.negSucc 198, Int.ofNat 57,
    Int.negSucc 62, Int.ofNat 52, Int.ofNat 7, Int.ofNat 13, Int.ofNat 24, Int.negSucc 15, Int.ofNat 21, Int.negSucc 17,
    Int.ofNat 14, Int.negSucc 10, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 196, Int.ofNat 294, Int.ofNat 394, Int.ofNat 279, Int.ofNat 398, Int.ofNat 245, Int.ofNat 400, Int.ofNat 192,
    Int.ofNat 391, Int.ofNat 120, Int.ofNat 365, Int.ofNat 33, Int.ofNat 319, Int.negSucc 56, Int.ofNat 256, Int.negSucc 128,
    Int.ofNat 184, Int.negSucc 164, Int.ofNat 115, Int.negSucc 153, Int.ofNat 59, Int.negSucc 104, Int.ofNat 21, Int.negSucc 44,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 14, Int.ofNat 16, Int.negSucc 16, Int.ofNat 15, Int.negSucc 12, Int.ofNat 9,
    Int.negSucc 6, Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 402, Int.negSucc 625, Int.negSucc 795, Int.negSucc 594, Int.negSucc 767, Int.negSucc 529, Int.negSucc 712, Int.negSucc 425,
    Int.negSucc 620, Int.negSucc 285, Int.negSucc 490, Int.negSucc 119, Int.negSucc 330, Int.ofNat 45, Int.negSucc 164, Int.ofNat 172,
    Int.negSucc 25, Int.ofNat 226, Int.ofNat 55, Int.ofNat 198, Int.ofNat 73, Int.ofNat 116, Int.ofNat 50, Int.ofNat 31,
    Int.ofNat 21, Int.negSucc 13, Int.ofNat 8, Int.negSucc 19, Int.ofNat 6, Int.negSucc 9, Int.ofNat 4, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_ccc5_M : List (List Int) := st_LHB_ccc5_p0 ++ st_LHB_ccc5_p1 ++ st_LHB_ccc5_p2 ++ st_LHB_ccc5_p3 ++ st_LHB_ccc5_p4 ++ st_LHB_ccc5_p5 ++ st_LHB_ccc5_p6 ++ st_LHB_ccc5_p7 ++ st_LHB_ccc5_p8 ++ st_LHB_ccc5_p9
def st_LHB_ccc5 : List (List Int) × Nat := (st_LHB_ccc5_M, 154572651202705664)
private theorem cert_LHB_ccc5_s0 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 0 (st_LHB_ccc5).1 153977502596495109 = true := by decide +kernel
private theorem cert_LHB_ccc5_s1 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 16 (st_LHB_ccc5).1 8729195290114 = true := by decide +kernel
private theorem cert_LHB_ccc5_s2 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 32 (st_LHB_ccc5).1 127087841143 = true := by decide +kernel
private theorem cert_LHB_ccc5_s3 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 48 (st_LHB_ccc5).1 11833375691 = true := by decide +kernel
private theorem cert_LHB_ccc5_s4 :
    bsCheckConv80Slice (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) 64 (st_LHB_ccc5).1 281508 = true := by decide +kernel
private theorem cert_LHB_ccc5_sj :
    bsCheckConv80Join (bsPrepC2 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs) st_LHB_ccc5 153977502596495109 8729195290114 127087841143 11833375691 281508 = true := by decide +kernel

theorem cert_LHB_ccc5 :
    bTube2DEq (fStageC2Chunk false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc5 = true :=
  cert_fStageC2Chunk_split5 false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs st_LHB_ccc5
    153977502596495109 8729195290114 127087841143 11833375691 281508 cert_LHB_ccc5_s0 cert_LHB_ccc5_s1 cert_LHB_ccc5_s2 cert_LHB_ccc5_s3 cert_LHB_ccc5_s4 cert_LHB_ccc5_sj

end TruthMines.UnconditionalPrimeGaps

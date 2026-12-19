import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_ccc4_p0 : List (List Int) := [
  [
    Int.ofNat 302870722503, Int.negSucc 562741729869, Int.ofNat 446948643925, Int.negSucc 292536528801, Int.ofNat 140990967522, Int.negSucc 25782798312, Int.negSucc 37784801837, Int.ofNat 53895619587,
    Int.negSucc 39694346388, Int.ofNat 15349005924, Int.ofNat 4216929009, Int.negSucc 12846021033, Int.ofNat 11862994712, Int.negSucc 6184932962, Int.ofNat 510395322, Int.ofNat 2709102564,
    Int.negSucc 3329895964, Int.ofNat 2447856883, Int.negSucc 1253322879, Int.ofNat 414715845, Int.negSucc 47223083, Int.negSucc 23438578, Int.negSucc 2893252, Int.ofNat 20769303,
    Int.negSucc 12759575, Int.negSucc 2408116, Int.ofNat 10264596, Int.negSucc 8745348, Int.ofNat 3740171, Int.ofNat 561085, Int.negSucc 2340139, Int.ofNat 2367343,
    Int.negSucc 1646094, Int.ofNat 594966, Int.ofNat 72014, Int.negSucc 678684, Int.ofNat 713095, Int.negSucc 603942, Int.ofNat 319851, Int.ofNat 147114,
    Int.negSucc 409440, Int.ofNat 715973, Int.negSucc 458257, Int.negSucc 204704, Int.ofNat 808680, Int.negSucc 920891, Int.negSucc 20272, Int.ofNat 1089842,
    Int.negSucc 1047479, Int.negSucc 194939, Int.ofNat 1393792, Int.negSucc 778020, Int.negSucc 997325, Int.ofNat 1538820, Int.ofNat 606008, Int.negSucc 2116839,
    Int.negSucc 1085087, Int.ofNat 1775322, Int.ofNat 1825535, Int.negSucc 335006, Int.negSucc 1472446, Int.negSucc 813708, Int.ofNat 267003, Int.ofNat 698675,
    Int.ofNat 438639, Int.negSucc 13170, Int.negSucc 239387, Int.negSucc 213487, Int.negSucc 90737, Int.ofNat 19026, Int.ofNat 57719, Int.ofNat 43501,
    Int.ofNat 22008, Int.ofNat 4829, Int.negSucc 2102, Int.negSucc 2550, Int.negSucc 2025, Int.negSucc 838, Int.negSucc 402, Int.negSucc 113
],
  [
    Int.ofNat 249417961099, Int.negSucc 470952626826, Int.ofNat 394499020247, Int.negSucc 288484591670, Int.ofNat 177115843599, Int.negSucc 81966251912, Int.ofNat 16049285716, Int.ofNat 18210803118,
    Int.negSucc 27024346193, Int.ofNat 20847741119, Int.negSucc 9799030292, Int.ofNat 644017182, Int.ofNat 3978490652, Int.negSucc 4563071017, Int.ofNat 3002484574, Int.negSucc 1108024284,
    Int.negSucc 130301631, Int.ofNat 552743789, Int.negSucc 462636170, Int.ofNat 226754671, Int.negSucc 61560814, Int.ofNat 8153993, Int.negSucc 15708666, Int.ofNat 27226252,
    Int.negSucc 19375983, Int.ofNat 280440, Int.ofNat 15090634, Int.negSucc 17532922, Int.ofNat 10680283, Int.negSucc 1071442, Int.negSucc 4734841, Int.ofNat 5650210,
    Int.negSucc 3631651, Int.ofNat 883137, Int.ofNat 268061, Int.negSucc 804367, Int.ofNat 586994, Int.negSucc 874043, Int.ofNat 1183471, Int.negSucc 688394,
    Int.negSucc 211981, Int.ofNat 1640147, Int.negSucc 1667117, Int.ofNat 200271, Int.ofNat 1598422, Int.negSucc 2287615, Int.ofNat 398933, Int.ofNat 2096552,
    Int.negSucc 2333997, Int.negSucc 128240, Int.ofNat 2737506, Int.negSucc 1689054, Int.negSucc 1866560, Int.ofNat 3080361, Int.ofNat 1125449, Int.negSucc 4209077,
    Int.negSucc 2124978, Int.ofNat 3546984, Int.ofNat 3635882, Int.negSucc 677507, Int.negSucc 2958679, Int.negSucc 1625708, Int.ofNat 560992, Int.ofNat 1399703,
    Int.ofNat 859921, Int.negSucc 24014, Int.negSucc 477917, Int.negSucc 432602, Int.negSucc 175551, Int.ofNat 39312, Int.ofNat 113155, Int.ofNat 88975,
    Int.ofNat 42753, Int.ofNat 9503, Int.negSucc 3864, Int.negSucc 5491, Int.negSucc 3782, Int.negSucc 1799, Int.negSucc 743, Int.negSucc 245
],
  [
    Int.negSucc 347551488971, Int.ofNat 637744229164, Int.negSucc 484624871467, Int.ofNat 284445503459, Int.negSucc 95284429778, Int.negSucc 37909755038, Int.ofNat 97574188517, Int.negSucc 94259081496,
    Int.ofNat 55771429129, Int.negSucc 11891666544, Int.negSucc 17535589993, Int.ofNat 26732010196, Int.negSucc 20803559340, Int.ofNat 9052815183, Int.ofNat 902952665, Int.negSucc 5788906486,
    Int.ofNat 6138634005, Int.negSucc 4205822558, Int.ofNat 2041657037, Int.negSucc 640408925, Int.ofNat 56565146, Int.ofNat 61150106, Int.negSucc 36946634, Int.ofNat 15343074,
    Int.negSucc 10568124, Int.ofNat 4177600, Int.ofNat 8525334, Int.negSucc 16414837, Int.ofNat 14022629, Int.negSucc 4132142, Int.negSucc 4280053, Int.ofNat 6702642,
    Int.negSucc 4312224, Int.ofNat 657299, Int.ofNat 561784, Int.negSucc 363270, Int.negSucc 378180, Int.negSucc 288026, Int.ofNat 1619482, Int.negSucc 1818036,
    Int.ofNat 658458, Int.ofNat 1701734, Int.negSucc 2506910, Int.ofNat 1028306, Int.ofNat 1436233, Int.negSucc 2774111, Int.ofNat 996897, Int.ofNat 1901838,
    Int.negSucc 2605628, Int.ofNat 250079, Int.ofNat 2628541, Int.negSucc 1875774, Int.negSucc 1659524, Int.ofNat 3092257, Int.ofNat 961582, Int.negSucc 4193693,
    Int.negSucc 2012950, Int.ofNat 3579165, Int.ofNat 3591887, Int.negSucc 733127, Int.negSucc 2990534, Int.negSucc 1594911, Int.ofNat 620797, Int.ofNat 1398695,
    Int.ofNat 828792, Int.negSucc 26541, Int.negSucc 482458, Int.negSucc 437164, Int.negSucc 163799, Int.ofNat 41285, Int.ofNat 111249, Int.ofNat 90995,
    Int.ofNat 40432, Int.ofNat 9279, Int.negSucc 3670, Int.negSucc 5914, Int.negSucc 3446, Int.negSucc 1930, Int.negSucc 657, Int.negSucc 266
],
  [
    Int.negSucc 605381109829, Int.ofNat 1132100477261, Int.negSucc 919229200086, Int.ofNat 632212638536, Int.negSucc 344715980110, Int.ofNat 117550584179, Int.ofNat 19293438229, Int.negSucc 69762220024,
    Int.ofNat 61345471333, Int.negSucc 28428039293, Int.negSucc 2095727004, Int.ofNat 17526488247, Int.negSucc 17976871075, Int.ofNat 10303318857, Int.negSucc 1805753089, Int.negSucc 3384290697,
    Int.ofNat 4706667730, Int.negSucc 3653346075, Int.ofNat 1986258066, Int.negSucc 743669688, Int.ofNat 144063859, Int.ofNat 28195234, Int.negSucc 36932243, Int.ofNat 22164086,
    Int.negSucc 13127174, Int.ofNat 3060542, Int.ofNat 9802820, Int.negSucc 16260828, Int.ofNat 13023198, Int.negSucc 3466531, Int.negSucc 4182205, Int.ofNat 6232063,
    Int.negSucc 4088832, Int.ofNat 829159, Int.ofNat 366623, Int.negSucc 547299, Int.ofNat 143349, Int.negSucc 659308, Int.ofNat 1445132, Int.negSucc 1192095,
    Int.ofNat 113459, Int.ofNat 1727174, Int.negSucc 2062976, Int.ofNat 538267, Int.ofNat 1576197, Int.negSucc 2561630, Int.ofNat 712976, Int.ofNat 2036816,
    Int.negSucc 2571574, Int.ofNat 155600, Int.ofNat 2721593, Int.negSucc 1962739, Int.negSucc 1641066, Int.ofNat 3226772, Int.ofNat 791866, Int.negSucc 4302056,
    Int.negSucc 1809113, Int.ofNat 3705858, Int.ofNat 3483105, Int.negSucc 873510, Int.negSucc 3001143, Int.negSucc 1514959, Int.ofNat 671880, Int.ofNat 1401759,
    Int.ofNat 808639, Int.negSucc 57632, Int.negSucc 490811, Int.negSucc 426291, Int.negSucc 158589, Int.ofNat 46648, Int.ofNat 113556, Int.ofNat 88138,
    Int.ofNat 39848, Int.ofNat 8408, Int.negSucc 4121, Int.negSucc 5668, Int.negSucc 3546, Int.negSucc 1797, Int.negSucc 669, Int.negSucc 243
],
  [
    Int.negSucc 291490546169, Int.ofNat 572811563593, Int.negSucc 540717324221, Int.ofNat 483769834406, Int.negSucc 401894512903, Int.ofNat 301425432967, Int.negSucc 195351655408, Int.ofNat 99675026439,
    Int.negSucc 27752423733, Int.negSucc 14344278535, Int.ofNat 29122004582, Int.negSucc 25318971684, Int.ofNat 13526001501, Int.negSucc 2152779943, Int.negSucc 4586578600, Int.ofNat 6366424652,
    Int.negSucc 5040628332, Int.ofNat 2788515074, Int.negSucc 1007606576, Int.ofNat 107230255, Int.ofNat 126548567, Int.negSucc 70485694, Int.negSucc 15682567, Int.ofNat 43214063,
    Int.negSucc 25124369, Int.negSucc 1089531, Int.ofNat 15810745, Int.negSucc 16235552, Int.ofNat 9848668, Int.negSucc 2048894, Int.negSucc 3101644, Int.ofNat 4908494,
    Int.negSucc 4181265, Int.ofNat 1806347, Int.negSucc 40514, Int.negSucc 1285751, Int.ofNat 1274039, Int.negSucc 1015991, Int.ofNat 698939, Int.negSucc 57141,
    Int.negSucc 380948, Int.ofNat 1238863, Int.negSucc 1176367, Int.ofNat 77721, Int.ofNat 1300010, Int.negSucc 1983908, Int.ofNat 444432, Int.ofNat 1860766,
    Int.negSucc 2278298, Int.ofNat 83268, Int.ofNat 2604927, Int.negSucc 1907186, Int.negSucc 1585221, Int.ofNat 3259230, Int.ofNat 654836, Int.negSucc 4426417,
    Int.negSucc 1598195, Int.ofNat 3925587, Int.ofNat 3332670, Int.negSucc 1105802, Int.negSucc 2987498, Int.negSucc 1394238, Int.ofNat 725865, Int.ofNat 1410136,
    Int.ofNat 781912, Int.negSucc 105068, Int.negSucc 499694, Int.negSucc 409738, Int.negSucc 152605, Int.ofNat 54304, Int.ofNat 116981, Int.ofNat 83545,
    Int.ofNat 39340, Int.ofNat 7194, Int.negSucc 4837, Int.negSucc 5193, Int.negSucc 3773, Int.negSucc 1563, Int.negSucc 710, Int.negSucc 201
],
  [
    Int.ofNat 380225974472, Int.negSucc 683025612935, Int.ofNat 477017353133, Int.negSucc 209985771365, Int.negSucc 37366944406, Int.ofNat 202497335702, Int.negSucc 261190461183, Int.ofNat 229083704170,
    Int.negSucc 146888358775, Int.ofNat 58901161856, Int.ofNat 4336190815, Int.negSucc 32778683433, Int.ofNat 33119166512, Int.negSucc 19506588803, Int.ofNat 4723278958, Int.ofNat 4410060985,
    Int.negSucc 7032923890, Int.ofNat 5595860853, Int.negSucc 3009705202, Int.ofNat 1040114965, Int.negSucc 118433977, Int.negSucc 83285646, Int.ofNat 21346136, Int.ofNat 38419672,
    Int.negSucc 35463487, Int.ofNat 5534001, Int.ofNat 15686842, Int.negSucc 18163814, Int.ofNat 11072391, Int.negSucc 2707839, Int.negSucc 2458667, Int.ofNat 4420487,
    Int.negSucc 4271721, Int.ofNat 2382406, Int.negSucc 646522, Int.negSucc 997674, Int.ofNat 1341342, Int.negSucc 1222533, Int.ofNat 919231, Int.negSucc 226154,
    Int.negSucc 278709, Int.ofNat 1239509, Int.negSucc 1334099, Int.ofNat 306082, Int.ofNat 1158361, Int.negSucc 2064786, Int.ofNat 708176, Int.ofNat 1670849,
    Int.negSucc 2362852, Int.ofNat 356558, Int.ofNat 2466214, Int.negSucc 2082363, Int.negSucc 1329421, Int.ofNat 3316062, Int.ofNat 336514, Int.negSucc 4490629,
    Int.negSucc 1273624, Int.ofNat 4113004, Int.ofNat 3138151, Int.negSucc 1352329, Int.negSucc 2990872, Int.negSucc 1249671, Int.ofNat 821459, Int.ofNat 1408585,
    Int.ofNat 730316, Int.negSucc 149988, Int.negSucc 509443, Int.negSucc 396746, Int.negSucc 137865, Int.ofNat 62915, Int.ofNat 117934, Int.ofNat 80836,
    Int.ofNat 37073, Int.ofNat 5841, Int.negSucc 5206, Int.negSucc 5134, Int.negSucc 3679, Int.negSucc 1467, Int.negSucc 675, Int.negSucc 182
],
  [
    Int.ofNat 677423134132, Int.negSucc 1282155633306, Int.ofNat 1081431700661, Int.negSucc 799029000694, Int.ofNat 495492898552, Int.negSucc 227386132206, Int.ofNat 32437882739, Int.ofNat 77192032732,
    Int.negSucc 112443851466, Int.ofNat 98226635447, Int.negSucc 62239312532, Int.ofNat 26129921915, Int.negSucc 1457118899, Int.negSucc 9606348381, Int.ofNat 10675918485, Int.negSucc 7068140057,
    Int.ofNat 2948838524, Int.negSucc 309619143, Int.negSucc 659949399, Int.ofNat 624480527, Int.negSucc 296487007, Int.ofNat 62962540, Int.ofNat 6902136, Int.ofNat 7554580,
    Int.negSucc 24220795, Int.ofNat 16544778, Int.ofNat 4012705, Int.negSucc 17090561, Int.ofNat 16742997, Int.negSucc 7438035, Int.negSucc 1652017, Int.ofNat 5637918,
    Int.negSucc 5032124, Int.ofNat 2157103, Int.negSucc 536172, Int.negSucc 153495, Int.ofNat 31571, Int.negSucc 588218, Int.ofNat 1653344, Int.negSucc 1760283,
    Int.ofNat 822320, Int.ofNat 1360344, Int.negSucc 2459752, Int.ofNat 1413460, Int.ofNat 907541, Int.negSucc 2696599, Int.ofNat 1574756, Int.ofNat 1323270,
    Int.negSucc 2741179, Int.ofNat 993546, Int.ofNat 2232517, Int.negSucc 2432829, Int.negSucc 870565, Int.ofNat 3357230, Int.negSucc 145152, Int.negSucc 4483184,
    Int.negSucc 829310, Int.ofNat 4258218, Int.ofNat 2875756, Int.negSucc 1595878, Int.negSucc 2997132, Int.negSucc 1094403, Int.ofNat 963282, Int.ofNat 1398373,
    Int.ofNat 643281, Int.negSucc 186411, Int.negSucc 516731, Int.negSucc 391414, Int.negSucc 111638, Int.ofNat 71948, Int.ofNat 115032, Int.ofNat 81113,
    Int.ofNat 32484, Int.ofNat 4503, Int.negSucc 5098, Int.negSucc 5617, Int.negSucc 3170, Int.negSucc 1559, Int.negSucc 544, Int.negSucc 194
],
  [
    Int.ofNat 329343553044, Int.negSucc 668855456153, Int.ofNat 687556546294, Int.negSucc 686359370673, Int.ofNat 637027394011, Int.negSucc 528412970513, Int.ofNat 373943390870, Int.negSucc 206076951515,
    Int.ofNat 61586321004, Int.ofNat 33864771633, Int.negSucc 74105081912, Int.ofNat 70885487482, Int.negSucc 45075806921, Int.ofNat 16370130810, Int.ofNat 3396336203, Int.negSucc 11415914751,
    Int.ofNat 10900151678, Int.negSucc 6834581010, Int.ofNat 2930665048, Int.negSucc 669441914, Int.negSucc 111855677, Int.ofNat 155717246, Int.negSucc 45201323, Int.ofNat 977443,
    Int.negSucc 11068206, Int.ofNat 18280293, Int.negSucc 4172206, Int.negSucc 13234342, Int.ofNat 18298937, Int.negSucc 10279999, Int.negSucc 314578, Int.ofNat 5574024,
    Int.negSucc 5205029, Int.ofNat 2184784, Int.negSucc 653976, Int.ofNat 183798, Int.negSucc 263713, Int.negSucc 528039, Int.ofNat 1841113, Int.negSucc 1967699,
    Int.ofNat 890593, Int.ofNat 1408542, Int.negSucc 2567883, Int.ofNat 1482377, Int.ofNat 903125, Int.negSucc 2769999, Int.ofNat 1714041, Int.ofNat 1266070,
    Int.negSucc 2882768, Int.ofNat 1239659, Int.ofNat 2179491, Int.negSucc 2722431, Int.negSucc 543107, Int.ofNat 3495402, Int.negSucc 692151, Int.negSucc 4519657,
    Int.negSucc 242680, Int.ofNat 4406792, Int.ofNat 2513625, Int.negSucc 1871387, Int.negSucc 2970272, Int.negSucc 892728, Int.ofNat 1104449, Int.ofNat 1372065,
    Int.ofNat 555770, Int.negSucc 236510, Int.negSucc 525844, Int.negSucc 373481, Int.negSucc 87425, Int.ofNat 81638, Int.ofNat 114336, Int.ofNat 78184,
    Int.ofNat 28568, Int.ofNat 2969, Int.negSucc 5364, Int.negSucc 5688, Int.negSucc 2876, Int.negSucc 1517, Int.negSucc 459, Int.negSucc 186
]
]

private def st_LHA_ccc4_p1 : List (List Int) := [
  [
    Int.negSucc 295221558551, Int.ofNat 512220142213, Int.negSucc 304568275154, Int.ofNat 37154260083, Int.ofNat 206309397328, Int.negSucc 360297345823, Int.ofNat 398891651950, Int.negSucc 338402629137,
    Int.ofNat 222871504572, Int.negSucc 101733565867, Int.ofNat 10742681529, Int.ofNat 36566968495, Int.negSucc 46149127906, Int.ofNat 33966965534, Int.negSucc 16023033516, Int.ofNat 2321312190,
    Int.ofNat 4138224011, Int.negSucc 4992343826, Int.ofNat 3314736049, Int.negSucc 1443647286, Int.ofNat 334473793, Int.ofNat 48737199, Int.negSucc 76771458, Int.ofNat 32951320,
    Int.negSucc 13324010, Int.ofNat 10618434, Int.negSucc 2908820, Int.negSucc 8663427, Int.ofNat 14758810, Int.negSucc 10802001, Int.ofNat 2182781, Int.ofNat 4008864,
    Int.negSucc 5468504, Int.ofNat 3156250, Int.negSucc 995092, Int.negSucc 363804, Int.ofNat 492307, Int.negSucc 619302, Int.ofNat 1179023, Int.negSucc 1168313,
    Int.ofNat 690822, Int.ofNat 860381, Int.negSucc 1879984, Int.ofNat 1291937, Int.ofNat 486247, Int.negSucc 2266841, Int.ofNat 1690084, Int.ofNat 888040,
    Int.negSucc 2630510, Int.ofNat 1427905, Int.ofNat 1855704, Int.negSucc 2771461, Int.negSucc 167721, Int.ofNat 3425569, Int.negSucc 1181206, Int.negSucc 4477335,
    Int.ofNat 330590, Int.ofNat 4595511, Int.ofNat 2088842, Int.negSucc 2236889, Int.negSucc 2870053, Int.negSucc 627283, Int.ofNat 1210406, Int.ofNat 1337392,
    Int.ofNat 472565, Int.negSucc 307572, Int.negSucc 530722, Int.negSucc 341531, Int.negSucc 68103, Int.ofNat 92794, Int.ofNat 115832, Int.ofNat 71197,
    Int.ofNat 25964, Int.ofNat 1147, Int.negSucc 6090, Int.negSucc 5157, Int.negSucc 2942, Int.negSucc 1257, Int.negSucc 462, Int.negSucc 143
],
  [
    Int.negSucc 622236751929, Int.ofNat 1187721455379, Int.negSucc 1026924983581, Int.ofNat 789045226501, Int.negSucc 514057842016, Int.ofNat 247196759702, Int.negSucc 28932891823, Int.negSucc 114650630069,
    Int.ofNat 177564567863, Int.negSucc 173243869128, Int.ofNat 127660066195, Int.negSucc 69215888394, Int.ofNat 19689083693, Int.ofNat 10401227827, Int.negSucc 21159774851, Int.ofNat 19042145186,
    Int.negSucc 11801872743, Int.ofNat 4996578517, Int.negSucc 931059667, Int.negSucc 545586224, Int.ofNat 586410102, Int.negSucc 231789403, Int.negSucc 10984779, Int.ofNat 69993867,
    Int.negSucc 41208429, Int.ofNat 8903794, Int.ofNat 4932029, Int.negSucc 7989626, Int.ofNat 9573983, Int.negSucc 9193116, Int.ofNat 5159590, Int.ofNat 677554,
    Int.negSucc 5044132, Int.ofNat 4953219, Int.negSucc 2438022, Int.negSucc 593735, Int.ofNat 1690389, Int.negSucc 1209977, Int.ofNat 609470, Int.negSucc 158798,
    Int.ofNat 324095, Int.ofNat 243404, Int.negSucc 1013434, Int.ofNat 1044584, Int.negSucc 63545, Int.negSucc 1575385, Int.ofNat 1619804, Int.ofNat 367685,
    Int.negSucc 2204474, Int.ofNat 1595702, Int.ofNat 1396467, Int.negSucc 2704510, Int.ofNat 246898, Int.ofNat 3234846, Int.negSucc 1683316, Int.negSucc 4343460,
    Int.ofNat 961975, Int.ofNat 4743142, Int.ofNat 1575509, Int.negSucc 2619083, Int.negSucc 2710659, Int.negSucc 321492, Int.ofNat 1306370, Int.ofNat 1281366,
    Int.ofNat 379275, Int.negSucc 381860, Int.negSucc 531356, Int.negSucc 302737, Int.negSucc 47543, Int.ofNat 103676, Int.ofNat 116759, Int.ofNat 62991,
    Int.ofNat 23275, Int.negSucc 737, Int.negSucc 6795, Int.negSucc 4521, Int.negSucc 3024, Int.negSucc 967, Int.negSucc 474, Int.negSucc 96
],
  [
    Int.negSucc 343545364004, Int.ofNat 708176540765, Int.negSucc 754600608492, Int.ofNat 785183671165, Int.negSucc 757077183785, Int.ofNat 649086847658, Int.negSucc 473128912446, Int.ofNat 268545795118,
    Int.negSucc 83678472164, Int.negSucc 44713625745, Int.ofNat 103898452659, Int.negSucc 105027191262, Int.ofNat 73042513685, Int.negSucc 33609851194, Int.ofNat 3716096007, Int.ofNat 11010336767,
    Int.negSucc 13378685029, Int.ofNat 9491795095, Int.negSucc 4583040621, Int.ofNat 1269780695, Int.ofNat 113915005, Int.negSucc 313037796, Int.ofNat 127036588, Int.ofNat 23719532,
    Int.negSucc 56253817, Int.ofNat 30400615, Int.negSucc 2144846, Int.negSucc 10341380, Int.ofNat 12596328, Int.negSucc 10304387, Int.ofNat 5666038, Int.negSucc 381875,
    Int.negSucc 3957836, Int.ofNat 4779855, Int.negSucc 3401055, Int.ofNat 893040, Int.ofNat 699310, Int.negSucc 1211551, Int.ofNat 1511850, Int.negSucc 1272714,
    Int.ofNat 924367, Int.ofNat 393707, Int.negSucc 1737375, Int.ofNat 1789131, Int.negSucc 367855, Int.negSucc 1834076, Int.ofNat 2270285, Int.negSucc 161115,
    Int.negSucc 2263495, Int.ofNat 2195566, Int.ofNat 870369, Int.negSucc 2854359, Int.ofNat 915764, Int.ofNat 2952493, Int.negSucc 2365740, Int.negSucc 3996620,
    Int.ofNat 1709294, Int.ofNat 4718078, Int.ofNat 967261, Int.negSucc 2925394, Int.negSucc 2506198, Int.negSucc 19743, Int.ofNat 1422393, Int.ofNat 1205710,
    Int.ofNat 246169, Int.negSucc 438767, Int.negSucc 518950, Int.negSucc 273407, Int.negSucc 16813, Int.ofNat 114321, Int.ofNat 111391, Int.ofNat 58365,
    Int.ofNat 18522, Int.negSucc 2589, Int.negSucc 6681, Int.negSucc 4535, Int.negSucc 2638, Int.negSucc 897, Int.negSucc 391, Int.negSucc 83
],
  [
    Int.ofNat 187051208771, Int.negSucc 310864014429, Int.ofNat 142057287779, Int.ofNat 77782582653, Int.negSucc 281405051214, Int.ofNat 413266214284, Int.negSucc 447268649806, Int.ofNat 391347694502,
    Int.negSucc 278819064332, Int.ofNat 152017396376, Int.negSucc 46135157414, Int.negSucc 20448592771, Int.ofNat 47118682572, Int.negSucc 45251077171, Int.ofNat 29974728932, Int.negSucc 13537468935,
    Int.ofNat 2338396761, Int.ofNat 2567983550, Int.negSucc 3132661109, Int.ofNat 1909282879, Int.negSucc 643778905, Int.negSucc 17259861, Int.ofNat 153044357, Int.negSucc 65867416,
    Int.negSucc 22514917, Int.ofNat 44702632, Int.negSucc 22594773, Int.negSucc 3799114, Int.ofNat 15976087, Int.negSucc 14442047, Int.ofNat 7114455, Int.negSucc 730349,
    Int.negSucc 3186362, Int.ofNat 3942608, Int.negSucc 3532056, Int.ofNat 2173944, Int.negSucc 684840, Int.negSucc 687167, Int.ofNat 2097094, Int.negSucc 2317076,
    Int.ofNat 1582095, Int.ofNat 396909, Int.negSucc 2234160, Int.ofNat 2312989, Int.negSucc 600345, Int.negSucc 1926643, Int.ofNat 2636445, Int.negSucc 532607,
    Int.negSucc 2236158, Int.ofNat 2588037, Int.ofNat 462429, Int.negSucc 2967942, Int.ofNat 1508532, Int.ofNat 2678667, Int.negSucc 3112701, Int.negSucc 3539316,
    Int.ofNat 2592886, Int.ofNat 4513378, Int.ofNat 243117, Int.negSucc 3125712, Int.negSucc 2252665, Int.ofNat 284450, Int.ofNat 1545318, Int.ofNat 1090611,
    Int.ofNat 93688, Int.negSucc 477235, Int.negSucc 502572, Int.negSucc 242781, Int.ofNat 19713, Int.ofNat 121462, Int.ofNat 103695, Int.ofNat 54729,
    Int.ofNat 12566, Int.negSucc 4016, Int.negSucc 6292, Int.negSucc 4767, Int.negSucc 2025, Int.negSucc 946, Int.negSucc 254, Int.negSucc 94
],
  [
    Int.ofNat 460432160969, Int.negSucc 887755745209, Int.ofNat 789339389040, Int.negSucc 630902117874, Int.ofNat 427415470954, Int.negSucc 206333642705, Int.ofNat 3691125158, Int.ofNat 146245703547,
    Int.negSucc 222952092589, Int.ofNat 226815860381, Int.negSucc 177624981112, Int.ofNat 105301863972, Int.negSucc 37873835095, Int.negSucc 7521676678, Int.ofNat 27197186023, Int.negSucc 27477480671,
    Int.ofNat 18447009447, Int.negSucc 8532189700, Int.ofNat 1998594786, Int.ofNat 669914591, Int.negSucc 926692828, Int.ofNat 395210854, Int.ofNat 10888300, Int.negSucc 100436304,
    Int.ofNat 30873437, Int.ofNat 32392992, Int.negSucc 36000672, Int.ofNat 8629583, Int.ofNat 12884183, Int.negSucc 16251669, Int.ofNat 8941679, Int.negSucc 1866993,
    Int.negSucc 1989380, Int.ofNat 2833114, Int.negSucc 3247219, Int.ofNat 2926658, Int.negSucc 1668401, Int.negSucc 187282, Int.ofNat 2255257, Int.negSucc 2732536,
    Int.ofNat 1826277, Int.ofNat 332362, Int.negSucc 2295579, Int.ofNat 2421755, Int.negSucc 751055, Int.negSucc 1785973, Int.ofNat 2745922, Int.negSucc 862478,
    Int.negSucc 2058002, Int.ofNat 2861397, Int.negSucc 17165, Int.negSucc 2938906, Int.ofNat 2119447, Int.ofNat 2201663, Int.negSucc 3811509, Int.negSucc 2853343,
    Int.ofNat 3433961, Int.ofNat 4148974, Int.negSucc 520499, Int.negSucc 3285588, Int.negSucc 1909563, Int.ofNat 621981, Int.ofNat 1607338, Int.ofNat 947309,
    Int.negSucc 48147, Int.negSucc 519872, Int.negSucc 477025, Int.negSucc 199745, Int.ofNat 50118, Int.ofNat 127111, Int.ofNat 96844, Int.ofNat 48035,
    Int.ofNat 7832, Int.negSucc 5318, Int.negSucc 6171, Int.negSucc 4537, Int.negSucc 1670, Int.negSucc 862, Int.negSucc 177, Int.negSucc 86
],
  [
    Int.ofNat 314350730096, Int.negSucc 648423780026, Int.ofNat 692236940276, Int.negSucc 722329919286, Int.ofNat 698643790497, Int.negSucc 600121006924, Int.ofNat 435898680003, Int.negSucc 241328910300,
    Int.ofNat 61961987916, Int.ofNat 65515730507, Int.negSucc 126023946551, Int.ofNat 127633184482, Int.negSucc 93346526884, Int.ofNat 48893371057, Int.negSucc 12880475658, Int.negSucc 7124390412,
    Int.ofNat 12762800610, Int.negSucc 10113111636, Int.ofNat 5161664761, Int.negSucc 1408207633, Int.negSucc 269848579, Int.ofNat 504285818, Int.negSucc 222973219, Int.negSucc 6116297,
    Int.ofNat 53444985, Int.negSucc 8454990, Int.negSucc 26728763, Int.ofNat 22832695, Int.negSucc 510460, Int.negSucc 14414634, Int.ofNat 13909672, Int.negSucc 5856156,
    Int.negSucc 1627218, Int.ofNat 3958677, Int.negSucc 3297113, Int.ofNat 1836933, Int.negSucc 875913, Int.ofNat 491646, Int.ofNat 602568, Int.negSucc 1584882,
    Int.ofNat 2128495, Int.negSucc 1153104, Int.negSucc 995178, Int.ofNat 2390495, Int.negSucc 1883771, Int.negSucc 563618, Int.ofNat 2598268, Int.negSucc 1829602,
    Int.negSucc 1066909, Int.ofNat 2899737, Int.negSucc 942177, Int.negSucc 2333942, Int.ofNat 2612201, Int.ofNat 1304446, Int.negSucc 4166801, Int.negSucc 1964645,
    Int.ofNat 4055626, Int.ofNat 3692980, Int.negSucc 1284506, Int.negSucc 3424351, Int.negSucc 1459015, Int.ofNat 991266, Int.ofNat 1586474, Int.ofNat 771201,
    Int.negSucc 166054, Int.negSucc 563353, Int.negSucc 446774, Int.negSucc 140837, Int.ofNat 72599, Int.ofNat 129004, Int.ofNat 92678, Int.ofNat 37430,
    Int.ofNat 4683, Int.negSucc 6260, Int.negSucc 6555, Int.negSucc 3664, Int.negSucc 1688, Int.negSucc 594, Int.negSucc 186, Int.negSucc 50
],
  [
    Int.negSucc 66242310998, Int.ofNat 87938856106, Int.ofNat 31571080693, Int.negSucc 188565712820, Int.ofNat 335092991142, Int.negSucc 428839027060, Int.ofNat 446521706729, Int.negSucc 389794886849,
    Int.ofNat 281918116953, Int.negSucc 157220789598, Int.ofNat 48114609917, Int.ofNat 25020202025, Int.negSucc 57634406000, Int.ofNat 58207824365, Int.negSucc 41438814626, Int.ofNat 21159799578,
    Int.negSucc 5932345950, Int.negSucc 1732089035, Int.ofNat 3473901518, Int.negSucc 2348379964, Int.ofNat 796133166, Int.ofNat 89767853, Int.negSucc 274744538, Int.ofNat 142407147,
    Int.negSucc 8391243, Int.negSucc 25768721, Int.ofNat 2004542, Int.ofNat 18383251, Int.negSucc 13686517, Int.negSucc 3192671, Int.ofNat 13168881, Int.negSucc 11384533,
    Int.ofNat 2804238, Int.ofNat 3565798, Int.negSucc 4969585, Int.ofNat 2794127, Int.negSucc 202265, Int.negSucc 523744, Int.ofNat 562208, Int.negSucc 457027,
    Int.ofNat 1024131, Int.negSucc 1214357, Int.ofNat 72150, Int.ofNat 1418925, Int.negSucc 1924147, Int.ofNat 374074, Int.ofNat 1881518, Int.negSucc 2089842,
    Int.negSucc 242277, Int.ofNat 2566173, Int.negSucc 1509907, Int.negSucc 1705484, Int.ofNat 2881886, Int.ofNat 413432, Int.negSucc 4405479, Int.negSucc 937996,
    Int.ofNat 4628605, Int.ofNat 3014016, Int.negSucc 2092446, Int.negSucc 3396555, Int.negSucc 912571, Int.ofNat 1305601, Int.ofNat 1507121, Int.ofNat 588796,
    Int.negSucc 287831, Int.negSucc 597317, Int.negSucc 395615, Int.negSucc 83699, Int.ofNat 90361, Int.ofNat 131444, Int.ofNat 84780, Int.ofNat 26965,
    Int.ofNat 2404, Int.negSucc 7483, Int.negSucc 6468, Int.negSucc 2876, Int.negSucc 1695, Int.negSucc 324, Int.negSucc 212, Int.negSucc 10
],
  [
    Int.negSucc 327605248497, Int.ofNat 638639875054, Int.negSucc 584059232308, Int.ofNat 482173047070, Int.negSucc 331325331780, Int.ofNat 147369231943, Int.ofNat 36408935167, Int.negSucc 180584870622,
    Int.ofNat 256021339456, Int.negSucc 256112766463, Int.ofNat 198221369429, Int.negSucc 114240853878, Int.ofNat 36139465025, Int.ofNat 15795206639, Int.negSucc 37054333414, Int.ofNat 35299439976,
    Int.negSucc 22866337135, Int.ofNat 10035887678, Int.negSucc 1881542555, Int.negSucc 1241075172, Int.ofNat 1337737955, Int.negSucc 525720106, Int.negSucc 46769884, Int.ofNat 177889895,
    Int.negSucc 92285499, Int.ofNat 9206126, Int.ofNat 8273873, Int.ofNat 5595810, Int.negSucc 11124851, Int.ofNat 1461405, Int.ofNat 8980121, Int.negSucc 11070849,
    Int.ofNat 5168398, Int.ofNat 1140491, Int.negSucc 4158693, Int.ofNat 3927040, Int.negSucc 2129193, Int.ofNat 763638, Int.ofNat 822598, Int.negSucc 1945947,
    Int.ofNat 2450453, Int.negSucc 1666483, Int.negSucc 612741, Int.ofNat 2574674, Int.negSucc 2708657, Int.ofNat 486154, Int.ofNat 2463489, Int.negSucc 3016670,
    Int.ofNat 355375, Int.ofNat 2835055, Int.negSucc 2492127, Int.negSucc 1000951, Int.ofNat 3314410, Int.negSucc 846211, Int.negSucc 4404939, Int.ofNat 420387,
    Int.ofNat 4901931, Int.ofNat 2070061, Int.negSucc 2779206, Int.negSucc 3182966, Int.negSucc 349653, Int.ofNat 1558144, Int.ofNat 1404811, Int.ofNat 374435,
    Int.negSucc 419439, Int.negSucc 588490, Int.negSucc 336867, Int.negSucc 38814, Int.ofNat 115967, Int.ofNat 127675, Int.ofNat 71924, Int.ofNat 21057,
    Int.negSucc 1882, Int.negSucc 7931, Int.negSucc 5719, Int.negSucc 2726, Int.negSucc 1256, Int.negSucc 305, Int.negSucc 141, Int.negSucc 11
]
]

private def st_LHA_ccc4_p2 : List (List Int) := [
  [
    Int.negSucc 225705559669, Int.ofNat 474373075443, Int.negSucc 528779190464, Int.ofNat 578424987500, Int.negSucc 583363965259, Int.ofNat 519451510445, Int.negSucc 389818560595, Int.ofNat 223164420431,
    Int.negSucc 60673102665, Int.negSucc 61276421594, Int.ofNat 124196231622, Int.negSucc 131136408305, Int.ofNat 100927339908, Int.negSucc 57457060814, Int.ofNat 19770759496, Int.ofNat 2966388891,
    Int.negSucc 10922906498, Int.ofNat 9532425011, Int.negSucc 4933072510, Int.ofNat 1122304438, Int.ofNat 619114173, Int.negSucc 781802420, Int.ofNat 351618669, Int.ofNat 6217268,
    Int.negSucc 112990428, Int.ofNat 72214357, Int.negSucc 17130852, Int.negSucc 457954, Int.negSucc 4652971, Int.ofNat 6020593, Int.ofNat 1525844, Int.negSucc 9863146,
    Int.ofNat 9965285, Int.negSucc 3652856, Int.negSucc 3054592, Int.ofNat 5581058, Int.negSucc 3519576, Int.ofNat 657954, Int.ofNat 1386681, Int.negSucc 1632468,
    Int.ofNat 1209400, Int.negSucc 874721, Int.ofNat 13239, Int.ofNat 1021935, Int.negSucc 1683441, Int.ofNat 1014541, Int.ofNat 1042336, Int.negSucc 2215895,
    Int.ofNat 887991, Int.ofNat 1790136, Int.negSucc 2245828, Int.negSucc 388889, Int.ofNat 2925946, Int.negSucc 1501366, Int.negSucc 4253427, Int.ofNat 1579991,
    Int.ofNat 5229722, Int.ofNat 865669, Int.negSucc 3488957, Int.negSucc 2649588, Int.ofNat 232064, Int.ofNat 1677306, Int.ofNat 1274834, Int.ofNat 152038,
    Int.negSucc 544913, Int.negSucc 553333, Int.negSucc 267100, Int.ofNat 1361, Int.ofNat 137305, Int.ofNat 121441, Int.ofNat 56623, Int.ofNat 16355,
    Int.negSucc 5796, Int.negSucc 8205, Int.negSucc 4580, Int.negSucc 2810, Int.negSucc 684, Int.negSucc 381, Int.negSucc 40, Int.negSucc 28
],
  [
    Int.ofNat 55602627364, Int.negSucc 89339467357, Int.ofNat 27689986889, Int.ofNat 61834263111, Int.negSucc 160045362860, Int.ofNat 243574035391, Int.negSucc 290967762562, Int.ofNat 289982847020,
    Int.negSucc 242563233388, Int.ofNat 164454421704, Int.negSucc 79085872275, Int.ofNat 8499449815, Int.ofNat 34294025198, Int.negSucc 48152140640, Int.ofNat 41252459174, Int.negSucc 25368128611,
    Int.ofNat 10309300302, Int.negSucc 994924805, Int.negSucc 2343894416, Int.ofNat 2037073544, Int.negSucc 658947773, Int.negSucc 282977132, Int.ofNat 478324014, Int.negSucc 259395293,
    Int.ofNat 17155050, Int.ofNat 80508339, Int.negSucc 63055852, Int.ofNat 19033055, Int.ofNat 1473143, Int.negSucc 774742, Int.negSucc 2690030, Int.negSucc 1254050,
    Int.ofNat 7002069, Int.negSucc 7969260, Int.ofNat 2905536, Int.ofNat 3590695, Int.negSucc 5843906, Int.ofNat 3848054, Int.ofNat 473132, Int.negSucc 3196441,
    Int.ofNat 3080936, Int.negSucc 1321343, Int.negSucc 1032926, Int.ofNat 2304178, Int.negSucc 2081540, Int.ofNat 627861, Int.ofNat 1675402, Int.negSucc 2721676,
    Int.ofNat 1139564, Int.ofNat 1924004, Int.negSucc 2906021, Int.ofNat 319487, Int.ofNat 2994941, Int.negSucc 2823034, Int.negSucc 3643565, Int.ofNat 3175753,
    Int.ofNat 4805689, Int.negSucc 479739, Int.negSucc 3766201, Int.negSucc 2070195, Int.ofNat 767000, Int.ofNat 1781382, Int.ofNat 1056137, Int.negSucc 88677,
    Int.negSucc 622088, Int.negSucc 498689, Int.negSucc 199523, Int.ofNat 43524, Int.ofNat 153165, Int.ofNat 108367, Int.ofNat 43475, Int.ofNat 11319,
    Int.negSucc 9279, Int.negSucc 7530, Int.negSucc 3881, Int.negSucc 2593, Int.negSucc 287, Int.negSucc 411, Int.ofNat 33, Int.negSucc 42
],
  [
    Int.ofNat 154986206398, Int.negSucc 306437033646, Int.ofNat 291212572168, Int.negSucc 254162485258, Int.ofNat 188283515851, Int.negSucc 97489827599, Int.negSucc 1769065784, Int.ofNat 86395891926,
    Int.negSucc 136722189890, Int.ofNat 145034209451, Int.negSucc 118039559955, Int.ofNat 72510122010, Int.negSucc 27113062852, Int.negSucc 5021563835, Int.ofNat 19655068607, Int.negSucc 20148945752,
    Int.ofNat 13408339733, Int.negSucc 5766329949, Int.ofNat 712349364, Int.ofNat 1196315601, Int.negSucc 1081177250, Int.ofNat 336679393, Int.ofNat 189624937, Int.negSucc 302308205,
    Int.ofNat 173423165, Int.negSucc 19591911, Int.negSucc 54214641, Int.ofNat 53064236, Int.negSucc 24506267, Int.ofNat 2095755, Int.ofNat 5079027, Int.negSucc 4938995,
    Int.ofNat 3827798, Int.negSucc 4020705, Int.ofNat 3785934, Int.negSucc 1310493, Int.negSucc 1700272, Int.ofNat 4085394, Int.negSucc 3559730, Int.ofNat 869234,
    Int.ofNat 2040921, Int.negSucc 3577609, Int.ofNat 2228813, Int.ofNat 688452, Int.negSucc 2956135, Int.ofNat 2911151, Int.negSucc 21652, Int.negSucc 2900765,
    Int.ofNat 2840142, Int.ofNat 420542, Int.negSucc 3095810, Int.ofNat 1780231, Int.ofNat 1949269, Int.negSucc 3815367, Int.negSucc 2236850, Int.ofNat 4249024,
    Int.ofNat 3955772, Int.negSucc 1644523, Int.negSucc 3857031, Int.negSucc 1422758, Int.ofNat 1315051, Int.ofNat 1814360, Int.ofNat 720263, Int.negSucc 315298,
    Int.negSucc 615108, Int.negSucc 457136, Int.negSucc 138053, Int.ofNat 107152, Int.ofNat 145290, Int.ofNat 92093, Int.ofNat 38870, Int.negSucc 427,
    Int.negSucc 8762, Int.negSucc 6594, Int.negSucc 4302, Int.negSucc 1289, Int.negSucc 614, Int.negSucc 115, Int.negSucc 37, Int.negSucc 7
],
  [
    Int.ofNat 146655880204, Int.negSucc 303174528502, Int.ofNat 324644139759, Int.negSucc 337785095149, Int.ofNat 321684874795, Int.negSucc 265864776081, Int.ofNat 176264839228, Int.negSucc 72960834310,
    Int.negSucc 18756865563, Int.ofNat 79037416708, Int.negSucc 100599573797, Int.ofNat 89489482341, Int.negSucc 60163146553, Int.ofNat 28197182232, Int.negSucc 4383800237, Int.negSucc 7550075860,
    Int.ofNat 9649451140, Int.negSucc 6560913260, Int.ofNat 2545021662, Int.ofNat 78261429, Int.negSucc 924390092, Int.ofNat 676425429, Int.negSucc 157528403, Int.negSucc 163141285,
    Int.ofNat 212492350, Int.negSucc 117477699, Int.ofNat 13518941, Int.ofNat 38206717, Int.negSucc 42290379, Int.ofNat 24505466, Int.negSucc 6640282, Int.negSucc 4254494,
    Int.ofNat 7678032, Int.negSucc 6755267, Int.ofNat 4307377, Int.negSucc 1408665, Int.negSucc 451068, Int.ofNat 2113358, Int.negSucc 2643905, Int.ofNat 2020227,
    Int.negSucc 417971, Int.negSucc 1765875, Int.ofNat 2370701, Int.negSucc 1038249, Int.negSucc 1256940, Int.ofNat 2719575, Int.negSucc 1209174, Int.negSucc 1714160,
    Int.ofNat 2927418, Int.negSucc 717173, Int.negSucc 2490886, Int.ofNat 2456156, Int.ofNat 826558, Int.negSucc 4303070, Int.negSucc 734566, Int.ofNat 5090351,
    Int.ofNat 2810776, Int.negSucc 2826259, Int.negSucc 3692801, Int.negSucc 553873, Int.ofNat 1776810, Int.ofNat 1615660, Int.ofNat 397612, Int.negSucc 456151,
    Int.negSucc 641951, Int.negSucc 383845, Int.negSucc 44909, Int.ofNat 128993, Int.ofNat 140626, Int.ofNat 81690, Int.ofNat 23058, Int.negSucc 4251,
    Int.negSucc 8969, Int.negSucc 6607, Int.negSucc 3129, Int.negSucc 1117, Int.negSucc 414, Int.negSucc 66, Int.negSucc 33, Int.ofNat 0
],
  [
    Int.ofNat 46298001871, Int.negSucc 108345555816, Int.ofNat 151707045068, Int.negSucc 211350869422, Int.ofNat 270069661565, Int.negSucc 308568991551, Int.ofNat 311382792380, Int.negSucc 272909406510,
    Int.ofNat 200459994507, Int.negSucc 112133736183, Int.ofNat 29978569706, Int.ofNat 28411882330, Int.negSucc 55794703751, Int.ofNat 56089705926, Int.negSucc 40393378678, Int.ofNat 20905955332,
    Int.negSucc 6031152426, Int.negSucc 1387619776, Int.ofNat 2834640917, Int.negSucc 1480220011, Int.negSucc 69749164, Int.ofNat 706020401, Int.negSucc 535643338, Int.ofNat 115281951,
    Int.ofNat 149291661, Int.negSucc 176892684, Int.ofNat 83201679, Int.ofNat 3753219, Int.negSucc 35976498, Int.ofNat 28575112, Int.negSucc 13030382, Int.ofNat 3197262,
    Int.ofNat 1219041, Int.negSucc 4300623, Int.ofNat 6540604, Int.negSucc 5399205, Int.ofNat 1816168, Int.ofNat 2582324, Int.negSucc 4341788, Int.ofNat 2897198,
    Int.negSucc 39130, Int.negSucc 2560201, Int.ofNat 2696985, Int.negSucc 750198, Int.negSucc 1657897, Int.ofNat 2989982, Int.negSucc 1399740, Int.negSucc 1695282,
    Int.ofNat 3395491, Int.negSucc 1500707, Int.negSucc 2292676, Int.ofNat 3224402, Int.negSucc 416382, Int.negSucc 4617287, Int.ofNat 1234352, Int.ofNat 5514760,
    Int.ofNat 1075635, Int.negSucc 3710565, Int.negSucc 3030954, Int.ofNat 237248, Int.ofNat 2019061, Int.ofNat 1423918, Int.ofNat 40460, Int.negSucc 622843,
    Int.negSucc 567618, Int.negSucc 299901, Int.ofNat 8156, Int.ofNat 169340, Int.ofNat 124403, Int.ofNat 60473, Int.ofNat 18570, Int.negSucc 11908,
    Int.negSucc 7884, Int.negSucc 5215, Int.negSucc 3318, Int.negSucc 141, Int.negSucc 666, Int.ofNat 140, Int.negSucc 93, Int.ofNat 26
],
  [
    Int.negSucc 172098771652, Int.ofNat 344165634183, Int.negSucc 336190893558, Int.ofNat 302350436562, Int.negSucc 228138943689, Int.ofNat 115022475232, Int.ofNat 15980175676, Int.negSucc 132113026832,
    Int.ofNat 203586201682, Int.negSucc 216801315701, Int.ofNat 179112147941, Int.negSucc 113423169617, Int.ofNat 46594613576, Int.ofNat 1732515862, Int.negSucc 24661625386, Int.ofNat 26659331381,
    Int.negSucc 17752522192, Int.ofNat 7340601774, Int.negSucc 621998382, Int.negSucc 1629136076, Int.ofNat 1165961970, Int.negSucc 69158280, Int.negSucc 505244359, Int.ofNat 435885282,
    Int.negSucc 108237053, Int.negSucc 122515231, Int.ofNat 152630729, Int.negSucc 68160175, Int.negSucc 14713489, Int.ofNat 42372940, Int.negSucc 28384728, Int.ofNat 5929987,
    Int.ofNat 5283489, Int.negSucc 5589728, Int.ofNat 3498567, Int.negSucc 2870541, Int.ofNat 3436480, Int.negSucc 1934879, Int.negSucc 1289351, Int.ofNat 4024541,
    Int.negSucc 4136274, Int.ofNat 966585, Int.ofNat 2478134, Int.negSucc 3626350, Int.ofNat 1595498, Int.ofNat 2055465, Int.negSucc 3235585, Int.ofNat 1010105,
    Int.ofNat 2491163, Int.negSucc 3135297, Int.negSucc 237787, Int.ofNat 2940780, Int.negSucc 2268132, Int.negSucc 3418210, Int.ofNat 2893607, Int.ofNat 4924346,
    Int.negSucc 344410, Int.negSucc 4300103, Int.negSucc 2385612, Int.ofNat 1241875, Int.ofNat 2152248, Int.ofNat 907459, Int.negSucc 219808, Int.negSucc 636890,
    Int.negSucc 570351, Int.negSucc 191089, Int.ofNat 103544, Int.ofNat 149129, Int.ofNat 115695, Int.ofNat 52181, Int.negSucc 2139, Int.negSucc 7982,
    Int.negSucc 8455, Int.negSucc 5532, Int.negSucc 1078, Int.negSucc 1013, Int.ofNat 19, Int.negSucc 92, Int.ofNat 7, Int.negSucc 2
],
  [
    Int.negSucc 137739541719, Int.ofNat 289188211178, Int.negSucc 324251153077, Int.ofNat 364419130349, Int.negSucc 388678766921, Int.ofNat 378785988487, Int.negSucc 326482799584, Int.ofNat 237471811630,
    Int.negSucc 130034109440, Int.ofNat 28424314689, Int.ofNat 46229998783, Int.negSucc 83368712204, Int.ofNat 85458337809, Int.negSucc 64772829712, Int.ofNat 36726900285, Int.negSucc 13393349576,
    Int.ofNat 141090001, Int.ofNat 3872660751, Int.negSucc 2710667376, Int.ofNat 417541965, Int.ofNat 821226229, Int.negSucc 762423806, Int.ofNat 150370793, Int.ofNat 291098753,
    Int.negSucc 325766196, Int.ofNat 117920427, Int.ofNat 75662937, Int.negSucc 129092687, Int.ofNat 70834935, Int.ofNat 7065066, Int.negSucc 43414171, Int.ofNat 33932803,
    Int.negSucc 7439631, Int.negSucc 9886567, Int.ofNat 11641490, Int.negSucc 4888127, Int.negSucc 256914, Int.ofNat 1156513, Int.ofNat 156300, Int.negSucc 268851,
    Int.negSucc 1509403, Int.ofNat 2452918, Int.negSucc 1399848, Int.negSucc 1090302, Int.ofNat 2451241, Int.negSucc 835127, Int.negSucc 1379949, Int.ofNat 1757260,
    Int.ofNat 558721, Int.negSucc 2437361, Int.ofNat 715990, Int.ofNat 1823335, Int.negSucc 2885325, Int.negSucc 2224024, Int.ofNat 4159915, Int.ofNat 4242957,
    Int.negSucc 2154483, Int.negSucc 4600631, Int.negSucc 1068855, Int.ofNat 2001778, Int.ofNat 1828751, Int.ofNat 533438, Int.negSucc 393178, Int.negSucc 743901,
    Int.negSucc 469479, Int.negSucc 45218, Int.ofNat 118964, Int.ofNat 148519, Int.ofNat 111387, Int.ofNat 23482, Int.negSucc 7108, Int.negSucc 6085,
    Int.negSucc 10773, Int.negSucc 2857, Int.negSucc 850, Int.negSucc 1088, Int.ofNat 416, Int.negSucc 292, Int.ofNat 116, Int.negSucc 44
],
  [
    Int.ofNat 69530146542, Int.negSucc 137896451368, Int.ofNat 128884390411, Int.negSucc 99955834225, Int.ofNat 42873793708, Int.ofNat 37710192572, Int.negSucc 122901817502, Int.ofNat 187245112389,
    Int.negSucc 210927682400, Int.ofNat 189295383630, Int.negSucc 134382631229, Int.ofNat 68206588966, Int.negSucc 12214496701, Int.negSucc 21188853251, Int.ofNat 31239264530, Int.negSucc 25575815878,
    Int.ofNat 14262934623, Int.negSucc 4748744379, Int.negSucc 103923416, Int.ofNat 1076311612, Int.negSucc 348077597, Int.negSucc 356499864, Int.ofNat 442244191, Int.negSucc 134037797,
    Int.negSucc 151472589, Int.ofNat 210464024, Int.negSucc 98849901, Int.negSucc 31644686, Int.ofNat 83127645, Int.negSucc 56178805, Int.ofNat 3378876, Int.ofNat 29104063,
    Int.negSucc 28677644, Int.ofNat 9725428, Int.ofNat 8502305, Int.negSucc 14581763, Int.ofNat 9637781, Int.negSucc 529579, Int.negSucc 5722430, Int.ofNat 6450553,
    Int.negSucc 3364452, Int.negSucc 618756, Int.ofNat 2847295, Int.negSucc 2945803, Int.ofNat 1298451, Int.ofNat 1194996, Int.negSucc 2506342, Int.ofNat 1877642,
    Int.ofNat 1085356, Int.negSucc 3316713, Int.ofNat 1386648, Int.ofNat 1656851, Int.negSucc 3985318, Int.negSucc 632797, Int.ofNat 5629860, Int.ofNat 2396413,
    Int.negSucc 3939414, Int.negSucc 3777194, Int.ofNat 194183, Int.ofNat 2191868, Int.ofNat 1621766, Int.ofNat 187712, Int.negSucc 735967, Int.negSucc 673010,
    Int.negSucc 275932, Int.negSucc 22812, Int.ofNat 156734, Int.ofNat 172186, Int.ofNat 60084, Int.ofNat 13392, Int.negSucc 2741, Int.negSucc 16304,
    Int.negSucc 4514, Int.negSucc 2371, Int.negSucc 1839, Int.ofNat 529, Int.negSucc 473, Int.ofNat 173, Int.negSucc 66, Int.ofNat 19
]
]

private def st_LHA_ccc4_p3 : List (List Int) := [
  [
    Int.ofNat 84493262706, Int.negSucc 173207975501, Int.ofNat 182772556579, Int.negSucc 189688606594, Int.ofNat 184536893988, Int.negSucc 160769844082, Int.ofNat 118082182301, Int.negSucc 63268561549,
    Int.ofNat 8003995404, Int.ofNat 35601808222, Int.negSucc 59634693857, Int.ofNat 63032122064, Int.negSucc 51107181479, Int.ofNat 32467139716, Int.negSucc 15096599878, Int.ofNat 3590364303,
    Int.ofNat 1436669666, Int.negSucc 2037331360, Int.ofNat 922028102, Int.ofNat 45348530, Int.negSucc 280009358, Int.ofNat 54494194, Int.ofNat 173102700, Int.negSucc 186114346,
    Int.ofNat 46457698, Int.ofNat 82387163, Int.negSucc 108718911, Int.ofNat 51244589, Int.ofNat 17822492, Int.negSucc 46928494, Int.ofNat 32736553, Int.negSucc 1738272,
    Int.negSucc 18881343, Int.ofNat 20090997, Int.negSucc 8019505, Int.negSucc 5369937, Int.ofNat 11794825, Int.negSucc 9608456, Int.ofNat 2521620, Int.ofNat 4320620,
    Int.negSucc 7094316, Int.ofNat 5065397, Int.negSucc 618922, Int.negSucc 3461252, Int.ofNat 4376109, Int.negSucc 1793679, Int.negSucc 1641098, Int.ofNat 3456881,
    Int.negSucc 1238886, Int.negSucc 2561332, Int.ofNat 2608539, Int.negSucc 120558, Int.negSucc 3988754, Int.ofNat 1697431, Int.ofNat 5711977, Int.ofNat 168297,
    Int.negSucc 4831840, Int.negSucc 2747003, Int.ofNat 1287538, Int.ofNat 2447433, Int.ofNat 1121104, Int.negSucc 343308, Int.negSucc 750665, Int.negSucc 551571,
    Int.negSucc 227803, Int.ofNat 90968, Int.ofNat 192090, Int.ofNat 119368, Int.ofNat 51645, Int.ofNat 4833, Int.negSucc 15310, Int.negSucc 8987,
    Int.negSucc 4844, Int.negSucc 2357, Int.negSucc 246, Int.negSucc 252, Int.negSucc 5, Int.ofNat 3, Int.negSucc 9, Int.ofNat 4
],
  [
    Int.ofNat 26903719599, Int.negSucc 57256442902, Int.ofNat 66292734485, Int.negSucc 77333902986, Int.ofNat 85566051567, Int.negSucc 86503072326, Int.ofNat 77659366022, Int.negSucc 59663146552,
    Int.ofNat 36228635494, Int.negSucc 12831728028, Int.negSucc 5374102757, Int.ofNat 15450685851, Int.negSucc 17474183700, Int.ofNat 13964261209, Int.negSucc 8371892286, Int.ofNat 3512576680,
    Int.negSucc 690629922, Int.negSucc 231753516, Int.ofNat 136659083, Int.ofNat 124330648, Int.negSucc 153157212, Int.negSucc 14195486, Int.ofNat 170000500, Int.negSucc 183485705,
    Int.ofNat 75870061, Int.ofNat 45468740, Int.negSucc 97307790, Int.ofNat 70217958, Int.negSucc 10500653, Int.negSucc 31537954, Int.ofNat 36956514, Int.negSucc 17168695,
    Int.negSucc 4526841, Int.ofNat 14263803, Int.negSucc 11227673, Int.ofNat 2777707, Int.ofNat 3803709, Int.negSucc 5868110, Int.ofNat 4042283, Int.negSucc 527232,
    Int.negSucc 2455096, Int.ofNat 3632074, Int.negSucc 2489358, Int.negSucc 485277, Int.ofNat 2771786, Int.negSucc 2708027, Int.ofNat 293032, Int.ofNat 2756961,
    Int.negSucc 2326967, Int.negSucc 1192968, Int.ofNat 2618136, Int.negSucc 1714214, Int.negSucc 2957652, Int.ofNat 3816400, Int.ofNat 4762730, Int.negSucc 2144453,
    Int.negSucc 5117792, Int.negSucc 1249184, Int.ofNat 2364280, Int.ofNat 2123096, Int.ofNat 467447, Int.negSucc 525859, Int.negSucc 803606, Int.negSucc 489343,
    Int.negSucc 28407, Int.ofNat 135049, Int.ofNat 160362, Int.ofNat 124123, Int.ofNat 20565, Int.negSucc 11279, Int.negSucc 6605, Int.negSucc 12768,
    Int.negSucc 2549, Int.negSucc 684, Int.negSucc 1226, Int.ofNat 602, Int.negSucc 373, Int.ofNat 157, Int.negSucc 58, Int.ofNat 18
],
  [
    Int.ofNat 31374875335, Int.negSucc 62759784476, Int.ofNat 64851973493, Int.negSucc 73141066968, Int.ofNat 89243449512, Int.negSucc 108920559531, Int.ofNat 122839314531, Int.negSucc 121348820579,
    Int.ofNat 100241619103, Int.negSucc 63679072958, Int.ofNat 22397520308, Int.ofNat 11613685474, Int.negSucc 30645228115, Int.ofNat 33938059845, Int.negSucc 26491702170, Int.ofNat 15409372268,
    Int.negSucc 6247664577, Int.ofNat 1253470308, Int.ofNat 200206650, Int.ofNat 34841248, Int.negSucc 417403426, Int.ofNat 359645703, Int.negSucc 20687257, Int.negSucc 242175816,
    Int.ofNat 256798422, Int.negSucc 99186988, Int.negSucc 62027316, Int.ofNat 119727656, Int.negSucc 78355560, Int.ofNat 5923394, Int.ofNat 38579522, Int.negSucc 37938177,
    Int.ofNat 12728451, Int.ofNat 9932484, Int.negSucc 15668330, Int.ofNat 7110772, Int.ofNat 3510159, Int.negSucc 7988602, Int.ofNat 4886341, Int.ofNat 1271129,
    Int.negSucc 4768715, Int.ofNat 4309813, Int.negSucc 1252952, Int.negSucc 2263676, Int.ofNat 3422359, Int.negSucc 2421140, Int.negSucc 25101, Int.ofNat 2998817,
    Int.negSucc 2929780, Int.negSucc 562129, Int.ofNat 2625537, Int.negSucc 2746100, Int.negSucc 1582860, Int.ofNat 5492928, Int.ofNat 2952051, Int.negSucc 4484763,
    Int.negSucc 4271146, Int.ofNat 583977, Int.ofNat 2593320, Int.ofNat 1688239, Int.ofNat 71371, Int.negSucc 931794, Int.negSucc 718657, Int.negSucc 206795,
    Int.negSucc 17509, Int.ofNat 164097, Int.ofNat 204361, Int.ofNat 53626, Int.ofNat 4009, Int.negSucc 13, Int.negSucc 20777, Int.negSucc 5232,
    Int.negSucc 762, Int.negSucc 2658, Int.ofNat 903, Int.negSucc 403, Int.ofNat 48, Int.ofNat 31, Int.negSucc 30, Int.ofNat 15
],
  [
    Int.negSucc 49959864282, Int.ofNat 103899915938, Int.negSucc 110655465692, Int.ofNat 107904967020, Int.negSucc 84136575952, Int.ofNat 36428155548, Int.ofNat 26385463455, Int.negSucc 87020189617,
    Int.ofNat 127637774557, Int.negSucc 137920481038, Int.ofNat 119101938155, Int.negSucc 82227394334, Int.ofNat 42186811143, Int.negSucc 11053719357, Int.negSucc 5918227120, Int.ofNat 10303408515,
    Int.negSucc 7503852128, Int.ofNat 3037431935, Int.negSucc 139706517, Int.negSucc 596593978, Int.ofNat 131660622, Int.ofNat 393476617, Int.negSucc 453071263, Int.ofNat 155786432,
    Int.ofNat 148613047, Int.negSucc 241304708, Int.ofNat 138775401, Int.ofNat 13285595, Int.negSucc 93268155, Int.ofNat 77768812, Int.negSucc 15232079, Int.negSucc 32917243,
    Int.ofNat 39937202, Int.negSucc 15829891, Int.negSucc 12250334, Int.ofNat 23027426, Int.negSucc 14458354, Int.negSucc 2614841, Int.ofNat 13580933, Int.negSucc 11847718,
    Int.ofNat 1941209, Int.ofNat 7312287, Int.negSucc 9045950, Int.ofNat 3183479, Int.ofNat 3722317, Int.negSucc 6657571, Int.ofNat 3715674, Int.ofNat 2412491,
    Int.negSucc 5458916, Int.ofNat 2462443, Int.ofNat 1968296, Int.negSucc 4726266, Int.ofNat 1530102, Int.ofNat 6324620, Int.negSucc 556443, Int.negSucc 5381615,
    Int.negSucc 2494928, Int.ofNat 1606712, Int.ofNat 2851725, Int.ofNat 1177691, Int.negSucc 778960, Int.negSucc 900174, Int.negSucc 398644, Int.negSucc 231339,
    Int.ofNat 80985, Int.ofNat 265729, Int.ofNat 111567, Int.ofNat 25816, Int.ofNat 18132, Int.negSucc 23732, Int.negSucc 14792, Int.ofNat 1606,
    Int.negSucc 5209, Int.ofNat 302, Int.ofNat 560, Int.negSucc 790, Int.ofNat 503, Int.negSucc 242, Int.ofNat 94, Int.negSucc 30
],
  [
    Int.negSucc 90199528367, Int.ofNat 181782655890, Int.negSucc 186381433905, Int.ofNat 194225354829, Int.negSucc 202322321931, Int.ofNat 203646931345, Int.negSucc 189586595877, Int.ofNat 154939272937,
    Int.negSucc 102209259897, Int.ofNat 42004723739, Int.ofNat 11202271979, Int.negSucc 45595663057, Int.ofNat 57011890840, Int.negSucc 49719997626, Int.ofNat 33051361227, Int.negSucc 16330681524,
    Int.ofNat 5091898648, Int.negSucc 201070492, Int.negSucc 520732562, Int.negSucc 152040933, Int.ofNat 520924135, Int.negSucc 273060260, Int.negSucc 155324586, Int.ofNat 337924525,
    Int.negSucc 212081034, Int.negSucc 20207701, Int.ofNat 150856639, Int.negSucc 125240682, Int.ofNat 22019137, Int.ofNat 56532296, Int.negSucc 64313868, Int.ofNat 23083773,
    Int.ofNat 21531792, Int.negSucc 37402686, Int.ofNat 22851891, Int.ofNat 3090008, Int.negSucc 20882263, Int.ofNat 20161833, Int.negSucc 6483277, Int.negSucc 7995304,
    Int.ofNat 13571478, Int.negSucc 7892049, Int.negSucc 1907186, Int.ofNat 7265832, Int.negSucc 5644749, Int.negSucc 875181, Int.ofNat 5110315, Int.negSucc 3103887,
    Int.negSucc 1983769, Int.ofNat 3903443, Int.negSucc 1778785, Int.negSucc 2803627, Int.ofNat 4382837, Int.ofNat 4141222, Int.negSucc 2900446, Int.negSucc 5244641,
    Int.negSucc 980889, Int.ofNat 3066699, Int.ofNat 2463933, Int.negSucc 15056, Int.negSucc 894833, Int.negSucc 705597, Int.negSucc 432830, Int.negSucc 32035,
    Int.ofNat 213520, Int.ofNat 179272, Int.ofNat 91030, Int.ofNat 24824, Int.negSucc 14073, Int.negSucc 18127, Int.negSucc 7379, Int.negSucc 2263,
    Int.negSucc 2131, Int.ofNat 444, Int.negSucc 32, Int.negSucc 265, Int.ofNat 253, Int.negSucc 158, Int.ofNat 76, Int.negSucc 30
],
  [
    Int.ofNat 19766394934, Int.negSucc 40865806600, Int.ofNat 40984344068, Int.negSucc 31141917140, Int.ofNat 4483970477, Int.ofNat 37843173026, Int.negSucc 85326234494, Int.ofNat 122498742625,
    Int.negSucc 136517251922, Int.ofNat 123431960951, Int.negSucc 89676857609, Int.ofNat 48328247762, Int.negSucc 12662416514, Int.negSucc 9303538048, Int.ofNat 16733510756, Int.negSucc 14175559716,
    Int.ofNat 7865845654, Int.negSucc 2491864890, Int.negSucc 138178003, Int.ofNat 524604837, Int.negSucc 31384383, Int.negSucc 318245482, Int.ofNat 248966250, Int.ofNat 11135058,
    Int.negSucc 173897391, Int.ofNat 145369673, Int.negSucc 17349300, Int.negSucc 79038702, Int.ofNat 86440687, Int.negSucc 32259659, Int.negSucc 22849022, Int.ofNat 42514096,
    Int.negSucc 26805215, Int.negSucc 653934, Int.ofNat 17887921, Int.negSucc 17820464, Int.ofNat 5261953, Int.ofNat 7248441, Int.negSucc 11813125, Int.ofNat 6973839,
    Int.ofNat 2140738, Int.negSucc 7568815, Int.ofNat 6161652, Int.negSucc 515511, Int.negSucc 4316729, Int.ofNat 3645906, Int.ofNat 265419, Int.negSucc 2794048,
    Int.ofNat 856449, Int.ofNat 1951982, Int.negSucc 2345200, Int.negSucc 375167, Int.ofNat 4935210, Int.ofNat 2008756, Int.negSucc 4882960, Int.negSucc 4442887,
    Int.ofNat 1364764, Int.ofNat 3541960, Int.ofNat 1375253, Int.negSucc 615886, Int.negSucc 983984, Int.negSucc 615867, Int.negSucc 204405, Int.ofNat 77609,
    Int.ofNat 224309, Int.ofNat 165778, Int.ofNat 47255, Int.ofNat 7487, Int.negSucc 19285, Int.negSucc 18269, Int.negSucc 734, Int.negSucc 4407,
    Int.negSucc 235, Int.ofNat 766, Int.negSucc 888, Int.ofNat 562, Int.negSucc 272, Int.ofNat 105, Int.negSucc 33, Int.ofNat 8
],
  [
    Int.ofNat 60641118084, Int.negSucc 125999647290, Int.ofNat 136710195632, Int.negSucc 144751293476, Int.ofNat 140460189710, Int.negSucc 117989660877, Int.ofNat 78451398467, Int.negSucc 29884162128,
    Int.negSucc 15940911784, Int.ofNat 48326022853, Int.negSucc 61758479986, Int.ofNat 57458714672, Int.negSucc 41895365929, Int.ofNat 23333498795, Int.negSucc 8327451173, Int.negSucc 223754081,
    Int.ofNat 2919362090, Int.negSucc 2248253336, Int.ofNat 728534201, Int.ofNat 212373508, Int.negSucc 345913559, Int.ofNat 89986242, Int.ofNat 113468813, Int.negSucc 110356601,
    Int.negSucc 6190107, Int.ofNat 88826746, Int.negSucc 77418701, Int.ofNat 10344110, Int.ofNat 44702507, Int.negSucc 53169485, Int.ofNat 27115455, Int.ofNat 3018892,
    Int.negSucc 16245133, Int.ofNat 12916102, Int.negSucc 4080676, Int.negSucc 828690, Int.negSucc 320903, Int.ofNat 2592999, Int.negSucc 2831406, Int.negSucc 439781,
    Int.ofNat 4305189, Int.negSucc 5314073, Int.ofNat 2949928, Int.ofNat 1430682, Int.negSucc 4365146, Int.ofNat 3003471, Int.ofNat 408895, Int.negSucc 3372985,
    Int.ofNat 1605282, Int.ofNat 2121719, Int.negSucc 3157070, Int.ofNat 1431214, Int.ofNat 5673766, Int.negSucc 1353421, Int.negSucc 6251779, Int.negSucc 1873267,
    Int.ofNat 3039182, Int.ofNat 3088170, Int.ofNat 431273, Int.negSucc 1246589, Int.negSucc 870101, Int.negSucc 280946, Int.negSucc 159170, Int.ofNat 161085,
    Int.ofNat 287745, Int.ofNat 76541, Int.ofNat 17061, Int.ofNat 13900, Int.negSucc 36724, Int.negSucc 9902, Int.ofNat 4230, Int.negSucc 7745,
    Int.ofNat 2628, Int.ofNat 21, Int.negSucc 1026, Int.ofNat 936, Int.negSucc 564, Int.ofNat 267, Int.negSucc 106, Int.ofNat 36
],
  [
    Int.ofNat 25039309656, Int.negSucc 48179073746, Int.ofNat 45813697754, Int.negSucc 50159156156, Int.ofNat 65879127497, Int.negSucc 90027538567, Int.ofNat 112128513009, Int.negSucc 119661891152,
    Int.ofNat 105372707890, Int.negSucc 71653168028, Int.ofNat 29332244943, Int.ofNat 8060291265, Int.negSucc 30833775637, Int.ofNat 36740620157, Int.negSucc 30231106015, Int.ofNat 18681194540,
    Int.negSucc 8328367893, Int.ofNat 2085293739, Int.ofNat 257844625, Int.negSucc 424371169, Int.ofNat 37525553, Int.ofNat 132879039, Int.negSucc 54957702, Int.negSucc 45524876,
    Int.ofNat 42538813, Int.ofNat 24947031, Int.negSucc 65948192, Int.ofNat 44399216, Int.ofNat 6927221, Int.negSucc 38643694, Int.ofNat 32297610, Int.negSucc 5073359,
    Int.negSucc 14621140, Int.ofNat 14433190, Int.negSucc 1347349, Int.negSucc 8991050, Int.ofNat 7437343, Int.ofNat 1919876, Int.negSucc 10016296, Int.ofNat 8739385,
    Int.negSucc 64429, Int.negSucc 8414886, Int.ofNat 10087193, Int.negSucc 3544849, Int.negSucc 4732995, Int.ofNat 7745117, Int.negSucc 4307753, Int.negSucc 3089387,
    Int.ofNat 5059459, Int.negSucc 1185719, Int.negSucc 2525016, Int.ofNat 5040422, Int.ofNat 2904026, Int.negSucc 4610447, Int.negSucc 4947347, Int.ofNat 402501,
    Int.ofNat 4092423, Int.ofNat 2239954, Int.negSucc 1040827, Int.negSucc 1187237, Int.negSucc 417119, Int.negSucc 387238, Int.ofNat 41741, Int.ofNat 345100,
    Int.ofNat 121060, Int.ofNat 53609, Int.ofNat 46030, Int.negSucc 45135, Int.negSucc 20378, Int.ofNat 6300, Int.negSucc 10367, Int.ofNat 1478,
    Int.ofNat 1320, Int.negSucc 1740, Int.ofNat 1057, Int.negSucc 435, Int.ofNat 118, Int.negSucc 11, Int.negSucc 9, Int.ofNat 6
]
]

private def st_LHA_ccc4_p4 : List (List Int) := [
  [
    Int.negSucc 24717182337, Int.ofNat 52546080964, Int.negSucc 59100747205, Int.ofNat 62283574754, Int.negSucc 55034437609, Int.ofNat 34117508818, Int.negSucc 2336624473, Int.negSucc 32285693168,
    Int.ofNat 59943443162, Int.negSucc 73319016373, Int.ofNat 70516991073, Int.negSucc 55308172507, Int.ofNat 34817417001, Int.negSucc 16113590188, Int.ofNat 3508074806, Int.ofNat 2283146612,
    Int.negSucc 3173839432, Int.ofNat 1898001186, Int.negSucc 514896881, Int.negSucc 149385629, Int.ofNat 202369419, Int.negSucc 59412044, Int.negSucc 10959390, Int.negSucc 12223688,
    Int.ofNat 38341402, Int.negSucc 13375189, Int.negSucc 36535577, Int.ofNat 58379883, Int.negSucc 31991870, Int.negSucc 16996841, Int.ofNat 47382217, Int.negSucc 39902281,
    Int.ofNat 6440806, Int.ofNat 24886393, Int.negSucc 32956390, Int.ofNat 17976300, Int.ofNat 5088671, Int.negSucc 18576255, Int.ofNat 15072947, Int.negSucc 2372590,
    Int.negSucc 8644351, Int.ofNat 9103204, Int.negSucc 1131333, Int.negSucc 5321890, Int.ofNat 5840782, Int.negSucc 416331, Int.negSucc 5184354, Int.ofNat 3127955,
    Int.ofNat 569852, Int.negSucc 1850199, Int.ofNat 2021742, Int.ofNat 3250809, Int.ofNat 135372, Int.negSucc 5133045, Int.negSucc 4104788, Int.ofNat 3309967,
    Int.ofNat 4477231, Int.negSucc 131540, Int.negSucc 1400848, Int.negSucc 626592, Int.negSucc 628281, Int.negSucc 111676, Int.ofNat 343232, Int.ofNat 151089,
    Int.ofNat 100013, Int.ofNat 94703, Int.negSucc 39155, Int.negSucc 37704, Int.ofNat 7015, Int.negSucc 10351, Int.negSucc 3678, Int.ofNat 4513,
    Int.negSucc 2619, Int.ofNat 524, Int.ofNat 406, Int.negSucc 507, Int.ofNat 328, Int.negSucc 158, Int.ofNat 62, Int.negSucc 20
],
  [
    Int.negSucc 24749731111, Int.ofNat 48406162014, Int.negSucc 46511332630, Int.ofNat 46787049817, Int.negSucc 51145067408, Int.ofNat 58333944310, Int.negSucc 64032972611, Int.ofNat 63202209363,
    Int.negSucc 53161138582, Int.ofNat 35358110822, Int.negSucc 14738883819, Int.negSucc 2803320143, Int.ofNat 13240436220, Int.negSucc 15892627371, Int.ofNat 12981202654, Int.negSucc 7902013978,
    Int.ofNat 3423525600, Int.negSucc 779046622, Int.negSucc 179160599, Int.ofNat 223938646, Int.negSucc 44437679, Int.negSucc 51853823, Int.ofNat 58818386, Int.negSucc 52211177,
    Int.ofNat 59601599, Int.negSucc 54037596, Int.ofNat 16108465, Int.ofNat 36635180, Int.negSucc 67108792, Int.ofNat 53854265, Int.negSucc 10686039, Int.negSucc 31295758,
    Int.ofNat 45977888, Int.negSucc 30063406, Int.ofNat 738855, Int.ofNat 22324560, Int.negSucc 26047652, Int.ofNat 13336824, Int.ofNat 3458096, Int.negSucc 14189000,
    Int.ofNat 12484228, Int.negSucc 3895027, Int.negSucc 3593891, Int.ofNat 6937384, Int.negSucc 3991110, Int.ofNat 269774, Int.ofNat 752245, Int.negSucc 2621583,
    Int.ofNat 2177640, Int.ofNat 283648, Int.negSucc 63519, Int.ofNat 4272296, Int.negSucc 2120784, Int.negSucc 7518713, Int.ofNat 320410, Int.ofNat 5452422,
    Int.ofNat 1861840, Int.negSucc 956141, Int.negSucc 1213511, Int.negSucc 878872, Int.negSucc 123220, Int.ofNat 178388, Int.ofNat 129507, Int.ofNat 214891,
    Int.ofNat 122225, Int.negSucc 29751, Int.negSucc 23871, Int.negSucc 10881, Int.negSucc 13329, Int.ofNat 21, Int.ofNat 123, Int.negSucc 644,
    Int.ofNat 326, Int.negSucc 148, Int.ofNat 103, Int.negSucc 87, Int.ofNat 62, Int.negSucc 35, Int.ofNat 16, Int.negSucc 6
],
  [
    Int.ofNat 5677968663, Int.negSucc 10591703774, Int.ofNat 8607447821, Int.negSucc 6152933734, Int.ofNat 4002932703, Int.negSucc 2572813079, Int.ofNat 1790452692, Int.negSucc 1274992704,
    Int.ofNat 659084883, Int.ofNat 165001446, Int.negSucc 1024556216, Int.ofNat 1631918649, Int.negSucc 1799954233, Int.ofNat 1548460611, Int.negSucc 1067563362, Int.ofNat 584715486,
    Int.negSucc 250883598, Int.ofNat 97553290, Int.negSucc 72665497, Int.ofNat 99372621, Int.negSucc 119649286, Int.ofNat 107746483, Int.negSucc 62066822, Int.negSucc 1137337,
    Int.ofNat 59850303, Int.negSucc 90671333, Int.ofNat 83491991, Int.negSucc 44496159, Int.negSucc 5324261, Int.ofNat 41794980, Int.negSucc 52538127, Int.ofNat 38202816,
    Int.negSucc 12495994, Int.negSucc 10501865, Int.ofNat 22283372, Int.negSucc 20517310, Int.ofNat 11153823, Int.ofNat 488510, Int.negSucc 8596404, Int.ofNat 9603468,
    Int.negSucc 6114355, Int.negSucc 211217, Int.ofNat 5130372, Int.negSucc 4738008, Int.ofNat 2291402, Int.ofNat 2177084, Int.negSucc 5345317, Int.ofNat 2443341,
    Int.ofNat 1962455, Int.negSucc 3528246, Int.ofNat 4458072, Int.ofNat 2196695, Int.negSucc 7441641, Int.negSucc 3695225, Int.ofNat 4033255, Int.ofNat 4139750,
    Int.ofNat 548864, Int.negSucc 1773873, Int.negSucc 1326461, Int.negSucc 105054, Int.negSucc 4134, Int.ofNat 50726, Int.ofNat 316742, Int.ofNat 158193,
    Int.negSucc 7160, Int.ofNat 2342, Int.negSucc 27811, Int.negSucc 23355, Int.ofNat 4703, Int.negSucc 2823, Int.negSucc 1058, Int.ofNat 1452,
    Int.negSucc 845, Int.ofNat 311, Int.negSucc 73, Int.ofNat 10, Int.negSucc 4, Int.ofNat 5, Int.negSucc 4, Int.ofNat 2
],
  [
    Int.negSucc 12585959387, Int.ofNat 22594325299, Int.negSucc 17112882316, Int.ofNat 13843852070, Int.negSucc 17010156247, Int.ofNat 26699152796, Int.negSucc 38378538174, Int.ofNat 45473504077,
    Int.negSucc 43249611878, Int.ofNat 31485414233, Int.negSucc 14390550179, Int.negSucc 1913147184, Int.ofNat 12577033707, Int.negSucc 15998986120, Int.ofNat 13740892975, Int.negSucc 8925908948,
    Int.ofNat 4358736373, Int.negSucc 1448031234, Int.ofNat 209174308, Int.ofNat 50943856, Int.negSucc 18314128, Int.ofNat 24420120, Int.negSucc 85623791, Int.ofNat 114605125,
    Int.negSucc 70958475, Int.negSucc 6640708, Int.ofNat 61589818, Int.negSucc 66518237, Int.ofNat 36214112, Int.negSucc 2395364, Int.negSucc 15657517, Int.ofNat 15454691,
    Int.negSucc 9680743, Int.ofNat 6888976, Int.negSucc 7659087, Int.ofNat 7624905, Int.negSucc 597471, Int.negSucc 9202965, Int.ofNat 15157613, Int.negSucc 12022769,
    Int.negSucc 76700, Int.ofNat 11139675, Int.negSucc 13253484, Int.ofNat 6683306, Int.ofNat 4541463, Int.negSucc 9371926, Int.ofNat 5022607, Int.ofNat 1823650,
    Int.negSucc 4498777, Int.ofNat 2787993, Int.ofNat 3500821, Int.negSucc 4102621, Int.negSucc 5403346, Int.negSucc 214496, Int.ofNat 4974193, Int.ofNat 3503218,
    Int.negSucc 1767512, Int.negSucc 2197875, Int.negSucc 83518, Int.negSucc 113731, Int.negSucc 141838, Int.ofNat 416140, Int.ofNat 216487, Int.negSucc 14238,
    Int.ofNat 57106, Int.negSucc 21382, Int.negSucc 59115, Int.ofNat 11916, Int.ofNat 2929, Int.negSucc 10382, Int.ofNat 5627, Int.negSucc 351,
    Int.negSucc 1623, Int.ofNat 1319, Int.negSucc 523, Int.ofNat 41, Int.ofNat 101, Int.negSucc 89, Int.ofNat 48, Int.negSucc 20
],
  [
    Int.ofNat 18757765876, Int.negSucc 38172271062, Int.ofNat 39646438800, Int.negSucc 40446595626, Int.ofNat 38282180346, Int.negSucc 30828407083, Int.ofNat 17017810597, Int.ofNat 1799311890,
    Int.negSucc 21737988479, Int.ofNat 37697894682, Int.negSucc 45574808263, Int.ofNat 44118085848, Int.negSucc 35355344064, Int.ofNat 23380796174, Int.negSucc 12321836004, Int.ofNat 4675100362,
    Int.negSucc 817211300, Int.negSucc 354904797, Int.ofNat 317650850, Int.negSucc 92215824, Int.ofNat 29628474, Int.negSucc 60987882, Int.ofNat 52545292, Int.ofNat 17239669,
    Int.negSucc 77316425, Int.ofNat 72467558, Int.negSucc 14379569, Int.negSucc 39841296, Int.ofNat 47435141, Int.negSucc 11875497, Int.negSucc 31177163, Int.ofNat 45699949,
    Int.negSucc 25019141, Int.negSucc 11563559, Int.ofNat 35625387, Int.negSucc 31830584, Int.ofNat 8073713, Int.ofNat 16133367, Int.negSucc 22859513, Int.ofNat 11499579,
    Int.ofNat 5210903, Int.negSucc 12803330, Int.ofNat 7334327, Int.ofNat 3479762, Int.negSucc 8408691, Int.ofNat 4849376, Int.ofNat 2356100, Int.negSucc 4588121,
    Int.ofNat 3561321, Int.ofNat 74618, Int.negSucc 1077830, Int.negSucc 2237854, Int.negSucc 5606445, Int.ofNat 2765124, Int.ofNat 7267021, Int.negSucc 627884,
    Int.negSucc 3266671, Int.negSucc 186208, Int.negSucc 241724, Int.negSucc 397159, Int.ofNat 570602, Int.ofNat 255142, Int.negSucc 88789, Int.ofNat 165946,
    Int.ofNat 23026, Int.negSucc 133980, Int.ofNat 20454, Int.ofNat 26127, Int.negSucc 34208, Int.ofNat 11088, Int.ofNat 6398, Int.negSucc 9451,
    Int.ofNat 5149, Int.negSucc 875, Int.negSucc 991, Int.ofNat 1144, Int.negSucc 730, Int.ofNat 350, Int.negSucc 137, Int.ofNat 45
],
  [
    Int.ofNat 25880675273, Int.negSucc 48419729624, Int.ofNat 41423371760, Int.negSucc 37696362493, Int.ofNat 43049848554, Int.negSucc 57739183134, Int.ofNat 75581021438, Int.negSucc 87211011060,
    Int.ofNat 85351325452, Int.negSucc 68782794241, Int.ofNat 42748030940, Int.negSucc 15876596183, Int.negSucc 4223784561, Int.ofNat 14115001586, Int.negSucc 14980780793, Int.ofNat 10767593262,
    Int.negSucc 5576515438, Int.ofNat 1878369134, Int.negSucc 187803066, Int.negSucc 173315341, Int.ofNat 78643274, Int.negSucc 13278907, Int.ofNat 39284579, Int.negSucc 51245385,
    Int.negSucc 1648673, Int.ofNat 70542150, Int.negSucc 84518756, Int.ofNat 29827051, Int.ofNat 46716469, Int.negSucc 83869528, Int.ofNat 58491610, Int.ofNat 5045516,
    Int.negSucc 59917044, Int.ofNat 70072412, Int.negSucc 35590972, Int.negSucc 16842670, Int.ofNat 51319317, Int.negSucc 48148004, Int.ofNat 16816159, Int.ofNat 19501029,
    Int.negSucc 34952215, Int.ofNat 24823021, Int.negSucc 2370699, Int.negSucc 15586961, Int.ofNat 17356321, Int.negSucc 7028674, Int.negSucc 3192065, Int.ofNat 9856421,
    Int.negSucc 5834285, Int.negSucc 1319533, Int.ofNat 4086600, Int.negSucc 9126461, Int.negSucc 1855476, Int.ofNat 9710826, Int.ofNat 1629777, Int.negSucc 3415741,
    Int.negSucc 710072, Int.negSucc 789482, Int.negSucc 378493, Int.ofNat 813752, Int.ofNat 83998, Int.negSucc 143891, Int.ofNat 360966, Int.ofNat 32919,
    Int.negSucc 210377, Int.ofNat 48040, Int.ofNat 34353, Int.negSucc 57487, Int.ofNat 20763, Int.ofNat 9833, Int.negSucc 15608, Int.ofNat 8241,
    Int.negSucc 1018, Int.negSucc 1867, Int.ofNat 1853, Int.negSucc 1044, Int.ofNat 424, Int.negSucc 129, Int.ofNat 27, Int.negSucc 2
],
  [
    Int.negSucc 27239178743, Int.ofNat 53648417320, Int.negSucc 51596681137, Int.ofNat 49081095767, Int.negSucc 46051597637, Int.ofNat 41098432953, Int.negSucc 32201268624, Int.ofNat 18400693885,
    Int.negSucc 1144749314, Int.negSucc 15812435196, Int.ofNat 28071266843, Int.negSucc 32778054171, Int.ofNat 29966164326, Int.negSucc 22272044538, Int.ofNat 13367948565, Int.negSucc 6177710226,
    Int.ofNat 1902272302, Int.negSucc 162453885, Int.negSucc 149384786, Int.ofNat 19953557, Int.ofNat 73296351, Int.negSucc 73544935, Int.ofNat 63224551, Int.negSucc 72829018,
    Int.ofNat 63406495, Int.negSucc 3453241, Int.negSucc 81829480, Int.ofNat 132744893, Int.negSucc 108950980, Int.ofNat 25208098, Int.ofNat 65211713, Int.negSucc 108454382,
    Int.ofNat 85632372, Int.negSucc 20314652, Int.negSucc 44385633, Int.ofNat 70016805, Int.negSucc 49504676, Int.ofNat 3858264, Int.ofNat 34700630, Int.negSucc 41200838,
    Int.ofNat 20232679, Int.ofNat 9987427, Int.negSucc 26907232, Int.ofNat 20119285, Int.negSucc 2322770, Int.negSucc 13281211, Int.ofNat 17335159, Int.negSucc 4951079,
    Int.negSucc 5846856, Int.ofNat 8884900, Int.negSucc 8218363, Int.negSucc 6692702, Int.ofNat 8817909, Int.ofNat 4483498, Int.negSucc 1900928, Int.negSucc 1664286,
    Int.negSucc 1761767, Int.negSucc 129580, Int.ofNat 1025725, Int.negSucc 146470, Int.negSucc 158106, Int.ofNat 509210, Int.ofNat 60624, Int.negSucc 240569,
    Int.ofNat 40782, Int.ofNat 41808, Int.negSucc 63219, Int.ofNat 12571, Int.ofNat 19691, Int.negSucc 17309, Int.ofNat 3301, Int.ofNat 4498,
    Int.negSucc 4545, Int.ofNat 1891, Int.ofNat 22, Int.negSucc 626, Int.ofNat 535, Int.negSucc 298, Int.ofNat 129, Int.negSucc 46
],
  [
    Int.negSucc 13187239445, Int.ofNat 26071867563, Int.negSucc 25760990358, Int.ofNat 26741729944, Int.negSucc 29900872264, Int.ofNat 34746470250, Int.negSucc 39308117587, Int.ofNat 41025930578,
    Int.negSucc 38118017823, Int.ofNat 30587608790, Int.negSucc 20276645735, Int.ofNat 9965577640, Int.negSucc 2079049397, Int.negSucc 2262615140, Int.ofNat 3414283610, Int.negSucc 2647645561,
    Int.ofNat 1335615368, Int.negSucc 346391810, Int.negSucc 87027371, Int.ofNat 143124608, Int.negSucc 76949357, Int.ofNat 25429625, Int.ofNat 5035497, Int.negSucc 48824626,
    Int.ofNat 103288520, Int.negSucc 131486668, Int.ofNat 98383389, Int.negSucc 13043346, Int.negSucc 79303153, Int.ofNat 128528583, Int.negSucc 109692869, Int.ofNat 40401106,
    Int.ofNat 40059608, Int.negSucc 88870801, Int.ofNat 84445629, Int.negSucc 38540019, Int.negSucc 20691791, Int.ofNat 56726271, Int.negSucc 53170177, Int.ofNat 21372800,
    Int.ofNat 17451595, Int.negSucc 34939085, Int.ofNat 25216057, Int.negSucc 3723118, Int.negSucc 16389488, Int.ofNat 18285669, Int.negSucc 3951650, Int.negSucc 6311828,
    Int.ofNat 9788894, Int.negSucc 5433800, Int.negSucc 8302708, Int.ofNat 5267781, Int.ofNat 5440792, Int.ofNat 1528931, Int.negSucc 1868328, Int.negSucc 3604974,
    Int.ofNat 28111, Int.ofNat 1517582, Int.negSucc 472802, Int.negSucc 237042, Int.ofNat 721875, Int.ofNat 64573, Int.negSucc 285187, Int.ofNat 81521,
    Int.ofNat 35957, Int.negSucc 95618, Int.ofNat 25824, Int.ofNat 29469, Int.negSucc 29343, Int.ofNat 6016, Int.ofNat 8393, Int.negSucc 8806,
    Int.ofNat 3743, Int.ofNat 106, Int.negSucc 1369, Int.ofNat 1181, Int.negSucc 667, Int.ofNat 294, Int.negSucc 107, Int.ofNat 33
]
]

private def st_LHA_ccc4_p5 : List (List Int) := [
  [
    Int.ofNat 7164133878, Int.negSucc 15464841012, Int.ofNat 17674890520, Int.negSucc 18170025466, Int.ofNat 14470667397, Int.negSucc 6160841187, Int.negSucc 4616469894, Int.ofNat 14205389758,
    Int.negSucc 19334487540, Int.ofNat 18718066003, Int.negSucc 13478794470, Int.ofNat 6317208986, Int.negSucc 39799085, Int.negSucc 3650656714, Int.ofNat 4570239277, Int.negSucc 3634818558,
    Int.ofNat 2082486467, Int.negSucc 806467790, Int.ofNat 124010127, Int.ofNat 90011245, Int.negSucc 102933466, Int.ofNat 99804052, Int.negSucc 124456763, Int.ofNat 133373795,
    Int.negSucc 92098819, Int.ofNat 6149436, Int.ofNat 79378677, Int.negSucc 124051219, Int.ofNat 112991108, Int.negSucc 58360562, Int.negSucc 7512698, Int.ofNat 58293577,
    Int.negSucc 73983783, Int.ofNat 53581098, Int.negSucc 12677111, Int.negSucc 28599953, Int.ofNat 45920463, Int.negSucc 34540873, Int.ofNat 5127329, Int.ofNat 23528310,
    Int.negSucc 30306085, Int.ofNat 16014159, Int.ofNat 5649272, Int.negSucc 20856873, Int.ofNat 16301196, Int.negSucc 1521118, Int.negSucc 8720591, Int.ofNat 10557916,
    Int.negSucc 4181669, Int.negSucc 4976655, Int.ofNat 1551870, Int.ofNat 2496893, Int.ofNat 6123439, Int.negSucc 305131, Int.negSucc 6209337, Int.negSucc 127189,
    Int.ofNat 2144124, Int.negSucc 883673, Int.negSucc 136687, Int.ofNat 912892, Int.negSucc 132780, Int.negSucc 205240, Int.ofNat 212898, Int.negSucc 82684,
    Int.negSucc 118789, Int.ofNat 88297, Int.ofNat 2923, Int.negSucc 39301, Int.ofNat 23178, Int.ofNat 471, Int.negSucc 9264, Int.ofNat 6660,
    Int.negSucc 1920, Int.negSucc 648, Int.ofNat 1141, Int.negSucc 801, Int.ofNat 402, Int.negSucc 162, Int.ofNat 55, Int.negSucc 16
],
  [
    Int.ofNat 11859109833, Int.negSucc 24544675185, Int.ofNat 26716391669, Int.negSucc 29239367826, Int.ofNat 30425452121, Int.negSucc 28294373597, Int.ofNat 21481890740, Int.negSucc 10215009310,
    Int.negSucc 3325352456, Int.ofNat 15688879300, Int.negSucc 23623054251, Int.ofNat 25527663179, Int.negSucc 22046381002, Int.ofNat 15522197455, Int.negSucc 8714661208, Int.ofNat 3584942786,
    Int.negSucc 755009450, Int.negSucc 242474019, Int.ofNat 297889484, Int.negSucc 128453624, Int.ofNat 42331873, Int.negSucc 38924083, Int.ofNat 25692436, Int.ofNat 31595455,
    Int.negSucc 98679494, Int.ofNat 125723062, Int.negSucc 99877436, Int.ofNat 42634989, Int.ofNat 14137494, Int.negSucc 51960543, Int.ofNat 68146019, Int.negSucc 64412091,
    Int.ofNat 43841988, Int.negSucc 9699410, Int.negSucc 26803730, Int.ofNat 49785715, Int.negSucc 48428516, Int.ofNat 23090528, Int.ofNat 9624132, Int.negSucc 31283616,
    Int.ofNat 31060167, Int.negSucc 13480616, Int.negSucc 6811626, Int.ofNat 16315938, Int.negSucc 13040359, Int.ofNat 2637040, Int.ofNat 5207401, Int.negSucc 8071428,
    Int.ofNat 2992958, Int.ofNat 744193, Int.negSucc 4242734, Int.ofNat 10138270, Int.ofNat 3314249, Int.negSucc 8759337, Int.negSucc 829181, Int.ofNat 2475234,
    Int.negSucc 1163522, Int.ofNat 379019, Int.ofNat 874822, Int.negSucc 603569, Int.ofNat 141480, Int.ofNat 405746, Int.negSucc 366550, Int.negSucc 91375,
    Int.ofNat 201017, Int.negSucc 75988, Int.negSucc 42113, Int.ofNat 59270, Int.negSucc 22317, Int.negSucc 7806, Int.ofNat 14248, Int.negSucc 8196,
    Int.ofNat 1707, Int.ofNat 1239, Int.negSucc 1590, Int.ofNat 1046, Int.negSucc 513, Int.ofNat 206, Int.negSucc 70, Int.ofNat 21
],
  [
    Int.ofNat 13411930450, Int.negSucc 22351167605, Int.ofNat 12613214878, Int.negSucc 6177400947, Int.ofNat 10714302540, Int.negSucc 27699286149, Int.ofNat 51000685519, Int.negSucc 70155865222,
    Int.ofNat 76143299862, Int.negSucc 66071519080, Int.ofNat 44168974016, Int.negSucc 18945644360, Int.negSucc 1373903667, Int.ofNat 12397613306, Int.negSucc 14451644782, Int.ofNat 10990344576,
    Int.negSucc 6032570793, Int.ofNat 2233057083, Int.negSucc 353197160, Int.negSucc 127373112, Int.ofNat 56555611, Int.ofNat 24054719, Int.ofNat 10056843, Int.negSucc 70686690,
    Int.ofNat 77797766, Int.negSucc 38646626, Int.negSucc 583590, Int.ofNat 12780154, Int.negSucc 11403023, Int.ofNat 16737954, Int.negSucc 32081015, Int.ofNat 40763473,
    Int.negSucc 25480229, Int.negSucc 8668355, Int.ofNat 41555078, Int.negSucc 48816693, Int.ofNat 25183451, Int.ofNat 12218428, Int.negSucc 39452729, Int.ofNat 37396311,
    Int.negSucc 12431944, Int.negSucc 17412770, Int.ofNat 31421630, Int.negSucc 21829456, Int.ofNat 924967, Int.ofNat 16600507, Int.negSucc 20828588, Int.ofNat 6739173,
    Int.ofNat 5177723, Int.negSucc 11450630, Int.ofNat 11690733, Int.ofNat 7650294, Int.negSucc 9764240, Int.negSucc 2027437, Int.ofNat 1819885, Int.negSucc 957898,
    Int.ofNat 1409105, Int.ofNat 368479, Int.negSucc 1225848, Int.ofNat 798878, Int.ofNat 555705, Int.negSucc 775958, Int.ofNat 20030, Int.ofNat 328284,
    Int.negSucc 202342, Int.negSucc 27695, Int.ofNat 106273, Int.negSucc 56783, Int.negSucc 4861, Int.ofNat 25286, Int.negSucc 16693, Int.ofNat 3959,
    Int.ofNat 2271, Int.negSucc 3003, Int.ofNat 1829, Int.negSucc 760, Int.ofNat 221, Int.negSucc 35, Int.negSucc 5, Int.ofNat 7
],
  [
    Int.negSucc 30490294554, Int.ofNat 58061284203, Int.negSucc 51807041826, Int.ofNat 47643324461, Int.negSucc 49270676239, Int.ofNat 55124534681, Int.negSucc 58740409690, Int.ofNat 52917038281,
    Int.negSucc 34713165185, Int.ofNat 7800352750, Int.ofNat 19372280056, Int.negSucc 38198585908, Int.ofNat 44249404779, Int.negSucc 38781956305, Int.ofNat 27023576027, Int.negSucc 14846715416,
    Int.ofNat 6036567865, Int.negSucc 1463790628, Int.negSucc 32435509, Int.ofNat 132775210, Int.ofNat 12403218, Int.negSucc 20436529, Int.negSucc 48993936, Int.ofNat 76039801,
    Int.negSucc 45946423, Int.ofNat 10192076, Int.ofNat 4801549, Int.negSucc 14039487, Int.ofNat 39635649, Int.negSucc 72514083, Int.ofNat 78656557, Int.negSucc 39526279,
    Int.negSucc 30830239, Int.ofNat 87788928, Int.negSucc 93336110, Int.ofNat 46407175, Int.ofNat 24194661, Int.negSucc 70483395, Int.ofNat 67602592, Int.negSucc 26753966,
    Int.negSucc 24642488, Int.ofNat 47257643, Int.negSucc 33992641, Int.ofNat 4022077, Int.ofNat 24179106, Int.negSucc 26572067, Int.ofNat 6059092, Int.ofNat 8771204,
    Int.negSucc 16629958, Int.ofNat 10440783, Int.ofNat 11716485, Int.negSucc 9472105, Int.negSucc 2977281, Int.ofNat 515944, Int.negSucc 965950, Int.ofNat 2894170,
    Int.negSucc 117323, Int.negSucc 2145724, Int.ofNat 1558244, Int.ofNat 831695, Int.negSucc 1300223, Int.ofNat 123357, Int.ofNat 532835, Int.negSucc 368006,
    Int.negSucc 44041, Int.ofNat 195367, Int.negSucc 95648, Int.negSucc 25126, Int.ofNat 54997, Int.negSucc 26270, Int.negSucc 2784, Int.ofNat 11611,
    Int.negSucc 7823, Int.ofNat 2317, Int.ofNat 558, Int.negSucc 1146, Int.ofNat 823, Int.negSucc 420, Int.ofNat 172, Int.negSucc 59
],
  [
    Int.negSucc 4253123375, Int.ofNat 5769056910, Int.ofNat 256254147, Int.negSucc 4206852471, Int.ofNat 543756189, Int.ofNat 13224171716, Int.negSucc 34776467618, Int.ofNat 57674877408,
    Int.negSucc 74188020977, Int.ofNat 78793585332, Int.negSucc 70538509856, Int.ofNat 53098213948, Int.negSucc 32704617403, Int.ofNat 15196395398, Int.negSucc 3823610613, Int.negSucc 1301538477,
    Int.ofNat 2172429182, Int.negSucc 1274965885, Int.ofNat 329938796, Int.ofNat 47959587, Int.negSucc 4528539, Int.negSucc 123361097, Int.ofNat 157590752, Int.negSucc 105318666,
    Int.ofNat 43461251, Int.ofNat 2803849, Int.negSucc 43746449, Int.ofNat 90981222, Int.negSucc 121495725, Int.ofNat 99008334, Int.negSucc 24412363, Int.negSucc 69145770,
    Int.ofNat 121174848, Int.negSucc 100597834, Int.ofNat 25245243, Int.ofNat 59450120, Int.negSucc 94747774, Int.ofNat 67505131, Int.negSucc 3160674, Int.negSucc 55800054,
    Int.ofNat 65260682, Int.negSucc 31017079, Int.negSucc 15975214, Int.ofNat 46058950, Int.negSucc 34484299, Int.ofNat 1485549, Int.ofNat 20652699, Int.negSucc 24863019,
    Int.ofNat 8422927, Int.ofNat 13514453, Int.negSucc 9546183, Int.negSucc 1326886, Int.negSucc 1451446, Int.negSucc 2530008, Int.ofNat 5473033, Int.negSucc 344490,
    Int.negSucc 3735250, Int.ofNat 2660926, Int.ofNat 1179626, Int.negSucc 2127274, Int.ofNat 437331, Int.ofNat 813220, Int.negSucc 725088, Int.negSucc 613,
    Int.ofNat 361320, Int.negSucc 209074, Int.negSucc 41633, Int.ofNat 118897, Int.negSucc 59998, Int.negSucc 7951, Int.ofNat 30052, Int.negSucc 20390,
    Int.ofNat 5699, Int.ofNat 2153, Int.negSucc 3693, Int.ofNat 2637, Int.negSucc 1358, Int.ofNat 564, Int.negSucc 198, Int.ofNat 60
],
  [
    Int.ofNat 38276326342, Int.negSucc 71288603478, Int.ofNat 59635341533, Int.negSucc 51051664713, Int.ofNat 53488210687, Int.negSucc 67474593799, Int.ofNat 85147185958, Int.negSucc 94843169250,
    Int.ofNat 88085276051, Int.negSucc 64467037885, Int.ofNat 31558250637, Int.negSucc 415669235, Int.negSucc 20192009103, Int.ofNat 27362612592, Int.negSucc 23955815084, Int.ofNat 15676432352,
    Int.negSucc 7672692561, Int.ofNat 2554816993, Int.negSucc 403401247, Int.ofNat 1504720, Int.negSucc 122357490, Int.ofNat 158425197, Int.negSucc 42732741, Int.negSucc 88702382,
    Int.ofNat 158831346, Int.negSucc 175030274, Int.ofNat 163180622, Int.negSucc 119528710, Int.ofNat 28817525, Int.ofNat 87877993, Int.negSucc 177726267, Int.ofNat 185329850,
    Int.negSucc 101847963, Int.negSucc 24621195, Int.ofNat 123937042, Int.negSucc 142307107, Int.ofNat 81687960, Int.ofNat 11044261, Int.negSucc 77334213, Int.ofNat 81955505,
    Int.negSucc 36246599, Int.negSucc 18730435, Int.ofNat 46481218, Int.negSucc 33689997, Int.ofNat 1371997, Int.ofNat 21157999, Int.negSucc 20893401, Int.ofNat 5890687,
    Int.ofNat 11098230, Int.negSucc 10569709, Int.ofNat 2695081, Int.negSucc 3316487, Int.negSucc 5774586, Int.ofNat 8371459, Int.ofNat 102085, Int.negSucc 5410103,
    Int.ofNat 3569258, Int.ofNat 1326728, Int.negSucc 2785990, Int.ofNat 960400, Int.ofNat 884209, Int.negSucc 1141636, Int.ofNat 191760, Int.ofNat 484590,
    Int.negSucc 368348, Int.negSucc 14405, Int.ofNat 172841, Int.negSucc 101207, Int.negSucc 4973, Int.ofNat 43615, Int.negSucc 30223, Int.ofNat 7798,
    Int.ofNat 3783, Int.negSucc 5498, Int.ofNat 3538, Int.negSucc 1590, Int.ofNat 539, Int.negSucc 135, Int.ofNat 20, Int.ofNat 1
],
  [
    Int.negSucc 22495079353, Int.ofNat 42658041459, Int.negSucc 37359896232, Int.ofNat 32710659130, Int.negSucc 31025735892, Int.ofNat 31014876511, Int.negSucc 28352349491, Int.ofNat 18815503680,
    Int.negSucc 1682800839, Int.negSucc 19120824870, Int.ofNat 36963751697, Int.negSucc 46147747334, Int.ofNat 44825868781, Int.negSucc 35466412904, Int.ofNat 22961663110, Int.negSucc 11879076329,
    Int.ofNat 4605707876, Int.negSucc 1130525338, Int.ofNat 81497661, Int.ofNat 13645176, Int.negSucc 6353666, Int.ofNat 104863425, Int.negSucc 217257343, Int.ofNat 248415620,
    Int.negSucc 198586685, Int.ofNat 107515567, Int.negSucc 2361906, Int.negSucc 102932977, Int.ofNat 185357301, Int.negSucc 203361299, Int.ofNat 136807489, Int.negSucc 7151186,
    Int.negSucc 120304105, Int.ofNat 176006081, Int.negSucc 135784373, Int.ofNat 27828928, Int.ofNat 77917759, Int.negSucc 121356321, Int.ofNat 88831481, Int.negSucc 9692748,
    Int.negSucc 56235589, Int.ofNat 72913256, Int.negSucc 41109167, Int.negSucc 9045544, Int.ofNat 37368711, Int.negSucc 32610430, Int.ofNat 10315625, Int.ofNat 14616893,
    Int.negSucc 16793645, Int.ofNat 7185086, Int.negSucc 2511375, Int.negSucc 11382302, Int.ofNat 10478430, Int.ofNat 2531337, Int.negSucc 7285664, Int.ofNat 3513189,
    Int.ofNat 1760564, Int.negSucc 3130029, Int.ofNat 1362613, Int.ofNat 883132, Int.negSucc 1546142, Int.ofNat 399317, Int.ofNat 632142, Int.negSucc 541926,
    Int.negSucc 12364, Int.ofNat 251175, Int.negSucc 135263, Int.negSucc 25141, Int.ofNat 69892, Int.negSucc 36245, Int.negSucc 564, Int.ofNat 12996,
    Int.negSucc 9567, Int.ofNat 3420, Int.ofNat 14, Int.negSucc 903, Int.ofNat 718, Int.negSucc 376, Int.ofNat 155, Int.negSucc 53
],
  [
    Int.negSucc 15215993413, Int.ofNat 28657577730, Int.negSucc 24765079082, Int.ofNat 22210888112, Int.negSucc 24424408086, Int.ofNat 32664940051, Int.negSucc 44984718732, Int.ofNat 56910559789,
    Int.negSucc 63507927484, Int.ofNat 61724840971, Int.negSucc 51757753119, Int.ofNat 36772098849, Int.negSucc 21240929558, Int.ofNat 8912670668, Int.negSucc 1480070204, Int.negSucc 1509250860,
    Int.ofNat 1754709344, Int.negSucc 1030442723, Int.ofNat 424350699, Int.negSucc 224596827, Int.ofNat 255707981, Int.negSucc 279059149, Int.ofNat 198431017, Int.negSucc 49839392,
    Int.negSucc 97920249, Int.ofNat 204625678, Int.negSucc 257333228, Int.ofNat 246432696, Int.negSucc 163453252, Int.ofNat 23384425, Int.ofNat 126017788, Int.negSucc 217544150,
    Int.ofNat 208091608, Int.negSucc 105115176, Int.negSucc 33840860, Int.ofNat 132578518, Int.negSucc 147395959, Int.ofNat 81674659, Int.ofNat 13313999, Int.negSucc 76398614,
    Int.ofNat 81889841, Int.negSucc 35591558, Int.negSucc 18939213, Int.ofNat 43219410, Int.negSucc 35644616, Int.ofNat 5652140, Int.ofNat 21331702, Int.negSucc 20073277,
    Int.ofNat 9997273, Int.ofNat 1442142, Int.negSucc 18632563, Int.ofNat 11654046, Int.ofNat 6685901, Int.negSucc 9355668, Int.ofNat 2703149, Int.ofNat 2296974,
    Int.negSucc 3224939, Int.ofNat 1914820, Int.ofNat 686096, Int.negSucc 2106489, Int.ofNat 814015, Int.ofNat 821520, Int.negSucc 866555, Int.ofNat 30304,
    Int.ofNat 395144, Int.negSucc 225139, Int.negSucc 47119, Int.ofNat 124450, Int.negSucc 60215, Int.negSucc 8596, Int.ofNat 29367, Int.negSucc 19365,
    Int.ofNat 5362, Int.ofNat 1827, Int.negSucc 3167, Int.ofNat 2225, Int.negSucc 1125, Int.ofNat 459, Int.negSucc 158, Int.ofNat 47
]
]

private def st_LHA_ccc4_p6 : List (List Int) := [
  [
    Int.ofNat 27509767033, Int.negSucc 51986602767, Int.ofNat 45110259763, Int.negSucc 39473057926, Int.ofNat 39335169634, Int.negSucc 44986534483, Int.ofNat 52265030866, Int.negSucc 55078795831,
    Int.ofNat 49154538529, Int.negSucc 34593717476, Int.ofNat 15703953480, Int.ofNat 1516156855, Int.negSucc 12493788933, Int.ofNat 15940570019, Int.negSucc 13657891614, Int.ofNat 8883026032,
    Int.negSucc 4410369413, Int.ofNat 1589640505, Int.negSucc 380795278, Int.ofNat 89209148, Int.negSucc 53015443, Int.negSucc 27967918, Int.ofNat 161350038, Int.negSucc 261561007,
    Int.ofNat 275714821, Int.negSucc 217197783, Int.ofNat 107875670, Int.ofNat 21674331, Int.negSucc 144385844, Int.ofNat 221226601, Int.negSucc 212066294, Int.ofNat 119298797,
    Int.ofNat 23347893, Int.negSucc 142781872, Int.ofNat 180278144, Int.negSucc 127738343, Int.ofNat 14779406, Int.ofNat 84755604, Int.negSucc 120753716, Int.ofNat 87265878,
    Int.negSucc 8173682, Int.negSucc 55227665, Int.ofNat 70047641, Int.negSucc 44088095, Int.negSucc 5504691, Int.ofNat 37575157, Int.negSucc 32356661, Int.ofNat 11829661,
    Int.ofNat 10142065, Int.negSucc 24560475, Int.ofNat 10845412, Int.ofNat 11628682, Int.negSucc 10794318, Int.ofNat 993440, Int.ofNat 2666471, Int.negSucc 2676947,
    Int.ofNat 2527820, Int.ofNat 9368, Int.negSucc 2600061, Int.ofNat 1522795, Int.ofNat 863479, Int.negSucc 1292118, Int.ofNat 192186, Int.ofNat 529086,
    Int.negSucc 361466, Int.negSucc 39342, Int.ofNat 178357, Int.negSucc 93626, Int.negSucc 9951, Int.ofNat 43112, Int.negSucc 28427, Int.ofNat 7268,
    Int.ofNat 3279, Int.negSucc 4872, Int.ofNat 3198, Int.negSucc 1498, Int.ofNat 552, Int.negSucc 164, Int.ofNat 39, Int.negSucc 7
],
  [
    Int.negSucc 11052149387, Int.ofNat 20489813228, Int.negSucc 16742759000, Int.ofNat 13278084190, Int.negSucc 11867915838, Int.ofNat 12166876023, Int.negSucc 11855577939, Int.ofNat 8350348880,
    Int.negSucc 771074087, Int.negSucc 9212251426, Int.ofNat 18268758633, Int.negSucc 23292078153, Int.ofNat 23056642490, Int.negSucc 18585421813, Int.ofNat 12282811870, Int.negSucc 6505609736,
    Int.ofNat 2571438737, Int.negSucc 570227094, Int.negSucc 136246182, Int.ofNat 277660530, Int.negSucc 297199009, Int.ofNat 311532572, Int.negSucc 293507859, Int.ofNat 202561662,
    Int.negSucc 61878217, Int.negSucc 87417335, Int.ofNat 202785014, Int.negSucc 255987337, Int.ofNat 237773834, Int.negSucc 143875793, Int.ofNat 7927733, Int.ofNat 122878559,
    Int.negSucc 193142562, Int.ofNat 169881772, Int.negSucc 76025202, Int.negSucc 41196376, Int.ofNat 116954153, Int.negSucc 116170703, Int.ofNat 56428257, Int.ofNat 23327777,
    Int.negSucc 71715670, Int.ofNat 63282529, Int.negSucc 21532972, Int.negSucc 24436389, Int.ofNat 45338598, Int.negSucc 27281201, Int.negSucc 3561005, Int.ofNat 19758382,
    Int.negSucc 24451798, Int.ofNat 7637920, Int.ofNat 16630897, Int.negSucc 11562424, Int.negSucc 1370771, Int.ofNat 3173069, Int.negSucc 1783270, Int.ofNat 3011210,
    Int.negSucc 859854, Int.negSucc 3045902, Int.ofNat 2376505, Int.ofNat 856576, Int.negSucc 1798939, Int.ofNat 401939, Int.ofNat 690567, Int.negSucc 525760,
    Int.negSucc 38485, Int.ofNat 246854, Int.negSucc 126126, Int.negSucc 21406, Int.ofNat 62388, Int.negSucc 35266, Int.ofNat 4089, Int.ofNat 8176,
    Int.negSucc 7422, Int.ofNat 3522, Int.negSucc 920, Int.negSucc 53, Int.ofNat 208, Int.negSucc 135, Int.ofNat 61, Int.negSucc 21
],
  [
    Int.negSucc 7347872175, Int.ofNat 14527292335, Int.negSucc 14170613483, Int.ofNat 14056286890, Int.negSucc 14721681568, Int.ofNat 16554894169, Int.negSucc 19446904741, Int.ofNat 22648661751,
    Int.negSucc 24934055700, Int.ofNat 25132193664, Int.negSucc 22705298331, Int.ofNat 18063026270, Int.negSucc 12383385146, Int.ofNat 7052096928, Int.negSucc 3074486148, Int.ofNat 747217017,
    Int.ofNat 228709870, Int.negSucc 432712322, Int.ofNat 349056295, Int.negSucc 239877316, Int.ofNat 149774463, Int.negSucc 53902114, Int.negSucc 61731786, Int.ofNat 175444641,
    Int.negSucc 243932927, Int.ofNat 252770315, Int.negSucc 192561829, Int.ofNat 87278072, Int.ofNat 38395465, Int.negSucc 148658012, Int.ofNat 199699527, Int.negSucc 179125052,
    Int.ofNat 85342627, Int.ofNat 34318066, Int.negSucc 124052562, Int.ofNat 149611062, Int.negSucc 94693745, Int.ofNat 4730283, Int.ofNat 70845303, Int.negSucc 99033570,
    Int.ofNat 61036900, Int.negSucc 505939, Int.negSucc 44532498, Int.ofNat 57917841, Int.negSucc 26126552, Int.negSucc 13467427, Int.ofNat 26579256, Int.negSucc 25593545,
    Int.ofNat 4123607, Int.ofNat 20218430, Int.negSucc 11835567, Int.negSucc 3366844, Int.ofNat 3712952, Int.negSucc 1103272, Int.ofNat 3590583, Int.negSucc 1751700,
    Int.negSucc 3643669, Int.ofNat 3443334, Int.ofNat 869031, Int.negSucc 2505173, Int.ofNat 702478, Int.ofNat 937208, Int.negSucc 787773, Int.negSucc 34497,
    Int.ofNat 365015, Int.negSucc 188096, Int.negSucc 39160, Int.ofNat 99185, Int.negSucc 51027, Int.negSucc 205, Int.ofNat 17539, Int.negSucc 13065,
    Int.ofNat 4761, Int.negSucc 59, Int.negSucc 1199, Int.ofNat 978, Int.negSucc 520, Int.ofNat 218, Int.negSucc 76, Int.ofNat 23
],
  [
    Int.ofNat 11555200458, Int.negSucc 22206167365, Int.ofNat 20105621571, Int.negSucc 18235119633, Int.ofNat 17830091430, Int.negSucc 19069894052, Int.ofNat 20870175397, Int.negSucc 21528461799,
    Int.ofNat 19719446830, Int.negSucc 15290790319, Int.ofNat 9301770439, Int.negSucc 3448628824, Int.negSucc 832623541, Int.ofNat 2929262387, Int.negSucc 3153738574, Int.ofNat 2321674879,
    Int.negSucc 1266158073, Int.ofNat 472048564, Int.negSucc 45818710, Int.negSucc 129695823, Int.ofNat 208161033, Int.negSucc 255516595, Int.ofNat 281108687, Int.negSucc 251579504,
    Int.ofNat 170220105, Int.negSucc 50772189, Int.negSucc 72859386, Int.ofNat 165156133, Int.negSucc 210021229, Int.ofNat 184855172, Int.negSucc 106862998, Int.negSucc 2693226,
    Int.ofNat 100728327, Int.negSucc 141942765, Int.ofNat 121864867, Int.negSucc 46108075, Int.negSucc 36841186, Int.ofNat 82930814, Int.negSucc 81247669, Int.ofNat 31308239,
    Int.ofNat 23633820, Int.negSucc 49003469, Int.ofNat 43156613, Int.negSucc 7699755, Int.negSucc 24778123, Int.ofNat 27704717, Int.negSucc 14947192, Int.negSucc 4391702,
    Int.ofNat 19883450, Int.negSucc 11589264, Int.negSucc 4415454, Int.ofNat 4223974, Int.negSucc 963465, Int.ofNat 4253578, Int.negSucc 2489771, Int.negSucc 4358764,
    Int.ofNat 4633917, Int.ofNat 860405, Int.negSucc 3349870, Int.ofNat 1118616, Int.ofNat 1218208, Int.negSucc 1144528, Int.ofNat 2851, Int.ofNat 514872,
    Int.negSucc 285554, Int.negSucc 49634, Int.ofNat 146652, Int.negSucc 76932, Int.negSucc 1364, Int.ofNat 28084, Int.negSucc 20521, Int.ofNat 6997,
    Int.ofNat 513, Int.negSucc 2342, Int.ofNat 1788, Int.negSucc 925, Int.ofNat 378, Int.negSucc 129, Int.ofNat 38, Int.negSucc 9
],
  [
    Int.negSucc 5674689726, Int.ofNat 10639961545, Int.negSucc 8981850674, Int.ofNat 7413868115, Int.negSucc 6790392498, Int.ofNat 7120620998, Int.negSucc 7563487919, Int.ofNat 6996332386,
    Int.negSucc 4815450044, Int.ofNat 1349424245, Int.ofNat 2314163806, Int.negSucc 4969606075, Int.ofNat 5929621508, Int.negSucc 5283856268, Int.ofNat 3709522173, Int.negSucc 2004587339,
    Int.ofNat 723708112, Int.negSucc 15297356, Int.negSucc 239182450, Int.ofNat 260721913, Int.negSucc 197710796, Int.ofNat 117081152, Int.negSucc 26993960, Int.negSucc 71188094,
    Int.ofNat 154057424, Int.negSucc 205618396, Int.ofNat 201078451, Int.negSucc 147942755, Int.ofNat 56856671, Int.ofNat 46130573, Int.negSucc 124632999, Int.ofNat 160091575,
    Int.negSucc 131473424, Int.ofNat 57270454, Int.ofNat 30555907, Int.negSucc 97307656, Int.ofNat 106336075, Int.negSucc 67180724, Int.ofNat 2903802, Int.ofNat 53569707,
    Int.negSucc 64913954, Int.ofNat 41334131, Int.negSucc 1603463, Int.negSucc 33296899, Int.ofNat 33580058, Int.negSucc 13054166, Int.negSucc 4449483, Int.ofNat 19344839,
    Int.negSucc 13720110, Int.negSucc 4542023, Int.ofNat 5144463, Int.negSucc 1795441, Int.ofNat 4817865, Int.negSucc 2604740, Int.negSucc 5275491, Int.ofNat 5702129,
    Int.ofNat 974919, Int.negSucc 4273578, Int.ofNat 1562412, Int.ofNat 1545100, Int.negSucc 1563385, Int.ofNat 51702, Int.ofNat 693294, Int.negSucc 404787,
    Int.negSucc 61314, Int.ofNat 203598, Int.negSucc 106993, Int.negSucc 3969, Int.ofNat 40702, Int.negSucc 28295, Int.ofNat 8438, Int.ofNat 1808,
    Int.negSucc 3705, Int.ofNat 2475, Int.negSucc 1120, Int.ofNat 379, Int.negSucc 93, Int.ofNat 13, Int.ofNat 1, Int.negSucc 2
],
  [
    Int.negSucc 415898833, Int.ofNat 1088211282, Int.negSucc 1682009463, Int.ofNat 2244026026, Int.negSucc 2490355740, Int.ofNat 2464641937, Int.negSucc 2478491051, Int.ofNat 2873233980,
    Int.negSucc 3706735525, Int.ofNat 4694520828, Int.negSucc 5345334938, Int.ofNat 5293488946, Int.negSucc 4478887274, Int.ofNat 3188429056, Int.negSucc 1838959717, Int.ofNat 785607265,
    Int.negSucc 163484313, Int.negSucc 79037167, Int.ofNat 90583743, Int.negSucc 12406820, Int.negSucc 80409263, Int.ofNat 149746415, Int.negSucc 196786483, Int.ofNat 206026167,
    Int.negSucc 180071055, Int.ofNat 116110140, Int.negSucc 27888678, Int.negSucc 58300437, Int.ofNat 126864327, Int.negSucc 149147893, Int.ofNat 127982054, Int.negSucc 66456172,
    Int.negSucc 12752798, Int.ofNat 73207918, Int.negSucc 101185932, Int.ofNat 78957523, Int.negSucc 26437347, Int.negSucc 25839042, Int.ofNat 59859660, Int.negSucc 51848138,
    Int.ofNat 19464896, Int.ofNat 13105484, Int.negSucc 34634591, Int.ofNat 26138703, Int.negSucc 3507432, Int.negSucc 10449746, Int.ofNat 17738741, Int.negSucc 10544588,
    Int.negSucc 4638317, Int.ofNat 6908272, Int.negSucc 3742445, Int.ofNat 5048621, Int.negSucc 1691815, Int.negSucc 6499791, Int.ofNat 6445487, Int.ofNat 1380332,
    Int.negSucc 5279794, Int.ofNat 1976903, Int.ofNat 1957910, Int.negSucc 2061945, Int.ofNat 108572, Int.ofNat 919616, Int.negSucc 561576, Int.negSucc 74675,
    Int.ofNat 280003, Int.negSucc 148042, Int.negSucc 8358, Int.ofNat 58979, Int.negSucc 38912, Int.ofNat 9488, Int.ofNat 4527, Int.negSucc 6012,
    Int.ofNat 3397, Int.negSucc 1176, Int.ofNat 174, Int.ofNat 87, Int.negSucc 87, Int.ofNat 45, Int.negSucc 17, Int.ofNat 5
],
  [
    Int.ofNat 2434036775, Int.negSucc 4855246753, Int.ofNat 4817191430, Int.negSucc 4745664642, Int.ofNat 4662568633, Int.negSucc 4598082852, Int.ofNat 4576125669, Int.negSucc 4557992867,
    Int.ofNat 4450290038, Int.negSucc 4137332793, Int.ofNat 3561710953, Int.negSucc 2769415221, Int.ofNat 1899851003, Int.negSucc 1126190178, Int.ofNat 566952592, Int.negSucc 258628183,
    Int.ofNat 143921347, Int.negSucc 142202347, Int.ofNat 168474685, Int.negSucc 184386858, Int.ofNat 170301393, Int.negSucc 130980276, Int.ofNat 72578544, Int.negSucc 1135151,
    Int.negSucc 66890514, Int.ofNat 123827025, Int.negSucc 148626204, Int.ofNat 139254096, Int.negSucc 93882557, Int.ofNat 24222035, Int.ofNat 45304119, Int.negSucc 99065840,
    Int.ofNat 112482328, Int.negSucc 86460339, Int.ofNat 31839030, Int.ofNat 31295001, Int.negSucc 69501905, Int.ofNat 74127253, Int.negSucc 44675146, Int.negSucc 2850333,
    Int.ofNat 35830313, Int.negSucc 45747895, Int.ofNat 30260045, Int.ofNat 780481, Int.negSucc 19567042, Int.ofNat 21838967, Int.negSucc 14317021, Int.negSucc 3596807,
    Int.ofNat 11677791, Int.negSucc 6168803, Int.ofNat 4436770, Int.ofNat 416635, Int.negSucc 7866458, Int.ofNat 6568249, Int.ofNat 2187603, Int.negSucc 6266548,
    Int.ofNat 2260866, Int.ofNat 2459906, Int.negSucc 2614464, Int.ofNat 171312, Int.ofNat 1190395, Int.negSucc 764696, Int.negSucc 80207, Int.ofNat 377592,
    Int.negSucc 208558, Int.negSucc 9008, Int.ofNat 83263, Int.negSucc 55451, Int.ofNat 12559, Int.ofNat 7904, Int.negSucc 9521, Int.ofNat 5040,
    Int.negSucc 1434, Int.negSucc 78, Int.ofNat 363, Int.negSucc 256, Int.ofNat 123, Int.negSucc 48, Int.ofNat 15, Int.negSucc 4
],
  [
    Int.negSucc 1995779917, Int.ofNat 3892964032, Int.negSucc 3654352496, Int.ofNat 3393080704, Int.negSucc 3227811652, Int.ofNat 3182389106, Int.negSucc 3186825719, Int.ofNat 3097783710,
    Int.negSucc 2807280546, Int.ofNat 2285076318, Int.negSucc 1623393497, Int.ofNat 962656813, Int.negSucc 448240276, Int.ofNat 141079671, Int.negSucc 30954255, Int.ofNat 39406048,
    Int.negSucc 86911414, Int.ofNat 115093053, Int.negSucc 103500023, Int.ofNat 62370854, Int.negSucc 3178703, Int.negSucc 52001691, Int.ofNat 100599838, Int.negSucc 127616366,
    Int.ofNat 133219075, Int.negSucc 111963084, Int.ofNat 66494774, Int.negSucc 10945509, Int.negSucc 47292473, Int.ofNat 84494999, Int.negSucc 96784277, Int.ofNat 77598952,
    Int.negSucc 33481372, Int.negSucc 13624377, Int.ofNat 53556498, Int.negSucc 64227031, Int.ofNat 47194846, Int.negSucc 15095912, Int.negSucc 22045462, Int.ofNat 38049264,
    Int.negSucc 33076607, Int.ofNat 14641444, Int.ofNat 11140821, Int.negSucc 21364959, Int.ofNat 16843140, Int.negSucc 7574693, Int.negSucc 7454947, Int.ofNat 12642084,
    Int.negSucc 6596305, Int.ofNat 2414905, Int.ofNat 3537580, Int.negSucc 8947793, Int.ofNat 5737060, Int.ofNat 3448949, Int.negSucc 7046220, Int.ofNat 2238797,
    Int.ofNat 3060469, Int.negSucc 3139804, Int.ofNat 191935, Int.ofNat 1498425, Int.negSucc 993888, Int.negSucc 85190, Int.ofNat 494201, Int.negSucc 286043,
    Int.negSucc 6425, Int.ofNat 113465, Int.negSucc 78058, Int.ofNat 17865, Int.ofNat 11886, Int.negSucc 14312, Int.ofNat 7501, Int.negSucc 1951,
    Int.negSucc 356, Int.ofNat 730, Int.negSucc 492, Int.ofNat 236, Int.negSucc 92, Int.ofNat 30, Int.negSucc 8, Int.ofNat 2
]
]

private def st_LHA_ccc4_p7 : List (List Int) := [
  [
    Int.ofNat 1048016810, Int.negSucc 1983670241, Int.ofNat 1714553102, Int.negSucc 1454975912, Int.ofNat 1341803134, Int.negSucc 1396288885, Int.ofNat 1500079355, Int.negSucc 1483742025,
    Int.ofNat 1232408531, Int.negSucc 763904331, Int.ofNat 212651133, Int.ofNat 250629839, Int.negSucc 508005913, Int.ofNat 547762016, Int.negSucc 438490448, Int.ofNat 286729887,
    Int.negSucc 165322659, Int.ofNat 107651504, Int.negSucc 96037473, Int.ofNat 105853026, Int.negSucc 109656374, Int.ofNat 97954310, Int.negSucc 70440764, Int.ofNat 29761866,
    Int.ofNat 13427775, Int.negSucc 55945973, Int.ofNat 84037581, Int.negSucc 94106518, Int.ofNat 80565246, Int.negSucc 45513348, Int.ofNat 1387850, Int.ofNat 43002962,
    Int.negSucc 68884460, Int.ofNat 70829487, Int.negSucc 48371121, Int.ofNat 8507636, Int.ofNat 28010255, Int.negSucc 50092843, Int.ofNat 47978318, Int.negSucc 23373103,
    Int.negSucc 5604131, Int.ofNat 28035584, Int.negSucc 32778925, Int.ofNat 18006447, Int.ofNat 739122, Int.negSucc 14398230, Int.ofNat 18935385, Int.negSucc 8811958,
    Int.negSucc 2584152, Int.ofNat 6969234, Int.negSucc 9163388, Int.ofNat 3798126, Int.ofNat 5034620, Int.negSucc 7392802, Int.ofNat 1764882, Int.ofNat 3743090,
    Int.negSucc 3539392, Int.ofNat 110695, Int.ofNat 1835792, Int.negSucc 1218370, Int.negSucc 105628, Int.ofNat 628257, Int.negSucc 373455, Int.negSucc 5034,
    Int.ofNat 150175, Int.negSucc 105317, Int.ofNat 23894, Int.ofNat 17174, Int.negSucc 20314, Int.ofNat 10391, Int.negSucc 2392, Int.negSucc 817,
    Int.ofNat 1207, Int.negSucc 758, Int.ofNat 343, Int.negSucc 123, Int.ofNat 36, Int.negSucc 8, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 131394560, Int.ofNat 209225767, Int.negSucc 80785250, Int.negSucc 35498660, Int.ofNat 79674239, Int.negSucc 48932675, Int.ofNat 16057715, Int.negSucc 58081849,
    Int.ofNat 216627757, Int.negSucc 447482003, Int.ofNat 666611920, Int.negSucc 781528510, Int.ofNat 761846195, Int.negSucc 629465836, Int.ofNat 453263312, Int.negSucc 293017890,
    Int.ofNat 183429336, Int.negSucc 123409149, Int.ofNat 90814798, Int.negSucc 67371684, Int.ofNat 36578869, Int.negSucc 3198627, Int.negSucc 33427960, Int.ofNat 61395957,
    Int.negSucc 78785996, Int.ofNat 80816112, Int.negSucc 65106731, Int.ofNat 38519113, Int.negSucc 1475335, Int.negSucc 30515594, Int.ofNat 53265448, Int.negSucc 58360251,
    Int.ofNat 43267284, Int.negSucc 18554215, Int.negSucc 12591182, Int.ofNat 33093267, Int.negSucc 37825953, Int.ofNat 28629242, Int.negSucc 5450993, Int.negSucc 13360159,
    Int.ofNat 23201664, Int.negSucc 21708357, Int.ofNat 6421977, Int.ofNat 6513760, Int.negSucc 13058003, Int.ofNat 13863959, Int.negSucc 3083303, Int.negSucc 5650064,
    Int.ofNat 7814900, Int.negSucc 7995547, Int.ofNat 927884, Int.ofNat 6581260, Int.negSucc 7081359, Int.ofNat 798384, Int.ofNat 4423775, Int.negSucc 3708737,
    Int.negSucc 111742, Int.ofNat 2177517, Int.negSucc 1403814, Int.negSucc 152364, Int.ofNat 774016, Int.negSucc 464477, Int.negSucc 6715, Int.ofNat 193189,
    Int.negSucc 136900, Int.ofNat 30356, Int.ofNat 24111, Int.negSucc 27739, Int.ofNat 13675, Int.negSucc 2585, Int.negSucc 1608, Int.ofNat 1849,
    Int.negSucc 1042, Int.ofNat 405, Int.negSucc 109, Int.ofNat 13, Int.ofNat 5, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0
],
  [
    Int.negSucc 324861706, Int.ofNat 652447278, Int.negSucc 656606275, Int.ofNat 658111978, Int.negSucc 654474492, Int.ofNat 651463678, Int.negSucc 654902936, Int.ofNat 664706384,
    Int.negSucc 668711398, Int.ofNat 647218467, Int.negSucc 585895100, Int.ofNat 482979973, Int.negSucc 356407794, Int.ofNat 228777192, Int.negSucc 124352263, Int.ofNat 49789533,
    Int.negSucc 5493389, Int.negSucc 21237130, Int.ofNat 36737767, Int.negSucc 47936720, Int.ofNat 53682616, Int.negSucc 52545849, Int.ofNat 44114006, Int.negSucc 26970662,
    Int.ofNat 6200621, Int.ofNat 17463262, Int.negSucc 36466242, Int.ofNat 48120816, Int.negSucc 48331036, Int.ofNat 35461740, Int.negSucc 14452982, Int.negSucc 11536067,
    Int.ofNat 32047470, Int.negSucc 41650954, Int.ofNat 37114423, Int.negSucc 18605310, Int.negSucc 4345448, Int.ofNat 24184195, Int.negSucc 32519009, Int.ofNat 25097241,
    Int.negSucc 8618653, Int.negSucc 9987503, Int.ofNat 21677202, Int.negSucc 19680778, Int.ofNat 9043122, Int.ofNat 3629629, Int.negSucc 13278465, Int.ofNat 11819568,
    Int.negSucc 4245739, Int.negSucc 2353336, Int.ofNat 7591928, Int.negSucc 5964122, Int.negSucc 573815, Int.ofNat 4962239, Int.negSucc 3550690, Int.negSucc 493221,
    Int.ofNat 2482322, Int.negSucc 1506625, Int.negSucc 236071, Int.ofNat 918893, Int.negSucc 547578, Int.negSucc 12960, Int.ofNat 239468, Int.negSucc 171253,
    Int.ofNat 37843, Int.ofNat 31828, Int.negSucc 36476, Int.ofNat 17771, Int.negSucc 2938, Int.negSucc 2561, Int.ofNat 2677, Int.negSucc 1425,
    Int.ofNat 496, Int.negSucc 91, Int.negSucc 19, Int.ofNat 26, Int.negSucc 14, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 286269849, Int.negSucc 570208913, Int.ofNat 559126302, Int.negSucc 543006156, Int.ofNat 517720034, Int.negSucc 487327826, Int.ofNat 447076928, Int.negSucc 400002260,
    Int.ofNat 340581546, Int.negSucc 273693731, Int.ofNat 198730637, Int.negSucc 126256537, Int.ofNat 60025109, Int.negSucc 8711582, Int.negSucc 28129963, Int.ofNat 50570151,
    Int.negSucc 62105357, Int.ofNat 66432783, Int.negSucc 62865288, Int.ofNat 54966234, Int.negSucc 38932465, Int.ofNat 20333139, Int.ofNat 2787226, Int.negSucc 23751175,
    Int.ofNat 40822228, Int.negSucc 50729860, Int.ofNat 49175719, Int.negSucc 39846482, Int.ofNat 19894392, Int.ofNat 1482785, Int.negSucc 21944133, Int.ofNat 35149688,
    Int.negSucc 35501064, Int.ofNat 27489146, Int.negSucc 9236815, Int.negSucc 8585507, Int.ofNat 20657950, Int.negSucc 25177524, Int.ofNat 16380876, Int.negSucc 4446801,
    Int.negSucc 7792542, Int.ofNat 15690383, Int.negSucc 12041788, Int.ofNat 5021915, Int.ofNat 3094302, Int.negSucc 10190961, Int.ofNat 7043656, Int.negSucc 1604196,
    Int.negSucc 3089923, Int.ofNat 7616672, Int.negSucc 4078960, Int.negSucc 2120056, Int.ofNat 5196444, Int.negSucc 3018931, Int.negSucc 1012800, Int.ofNat 2705161,
    Int.negSucc 1489841, Int.negSucc 366899, Int.ofNat 1051705, Int.negSucc 608919, Int.negSucc 29033, Int.ofNat 287205, Int.negSucc 205311, Int.ofNat 44991,
    Int.ofNat 40272, Int.negSucc 46144, Int.ofNat 22479, Int.negSucc 3426, Int.negSucc 3653, Int.ofNat 3677, Int.negSucc 1910, Int.ofNat 619,
    Int.negSucc 71, Int.negSucc 61, Int.ofNat 54, Int.negSucc 28, Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 108824549, Int.ofNat 215129731, Int.negSucc 206865365, Int.ofNat 193921438, Int.negSucc 175821985, Int.ofNat 154186915, Int.negSucc 128666245, Int.ofNat 101679236,
    Int.negSucc 73175409, Int.ofNat 46785517, Int.negSucc 22671759, Int.ofNat 4779874, Int.ofNat 8113445, Int.negSucc 13740893, Int.ofNat 15378772, Int.negSucc 12326808,
    Int.ofNat 7815358, Int.negSucc 1493078, Int.negSucc 4995110, Int.ofNat 11047664, Int.negSucc 16338646, Int.ofNat 18692501, Int.negSucc 19074358, Int.ofNat 15074370,
    Int.negSucc 8951769, Int.ofNat 181051, Int.ofNat 8737640, Int.negSucc 15521046, Int.ofNat 19292258, Int.negSucc 16998059, Int.ofNat 10706126, Int.negSucc 586155,
    Int.negSucc 9812417, Int.ofNat 16330420, Int.negSucc 17999732, Int.ofNat 12242704, Int.negSucc 2237545, Int.negSucc 7797822, Int.ofNat 15223443, Int.negSucc 14496459,
    Int.ofNat 7876675, Int.ofNat 1352679, Int.negSucc 10386506, Int.ofNat 12210301, Int.negSucc 7942720, Int.ofNat 1686820, Int.ofNat 6447930, Int.negSucc 8346788,
    Int.ofNat 5040559, Int.negSucc 1686116, Int.negSucc 3503269, Int.ofNat 4978695, Int.negSucc 2136502, Int.negSucc 1599086, Int.ofNat 2793803, Int.negSucc 1330687,
    Int.negSucc 543943, Int.ofNat 1158521, Int.negSucc 635183, Int.negSucc 59682, Int.ofNat 334174, Int.negSucc 235438, Int.ofNat 49993, Int.ofNat 49482,
    Int.negSucc 56223, Int.ofNat 27453, Int.negSucc 3961, Int.negSucc 4861, Int.ofNat 4821, Int.negSucc 2484, Int.ofNat 773, Int.negSucc 52,
    Int.negSucc 112, Int.ofNat 90, Int.negSucc 45, Int.ofNat 18, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 14164844, Int.negSucc 26822056, Int.ofNat 24823567, Int.negSucc 20137385, Int.ofNat 15640208, Int.negSucc 9384217, Int.ofNat 4523030, Int.ofNat 752370,
    Int.negSucc 3261859, Int.ofNat 4847890, Int.negSucc 2865283, Int.negSucc 589015, Int.ofNat 6940101, Int.negSucc 14048606, Int.ofNat 21899256, Int.negSucc 29165908,
    Int.ofNat 34535182, Int.negSucc 38195260, Int.ofNat 37707508, Int.negSucc 34891386, Int.ofNat 26996427, Int.negSucc 17173999, Int.ofNat 4030378, Int.ofNat 9039425,
    Int.negSucc 20720159, Int.ofNat 29383682, Int.negSucc 31510189, Int.ofNat 28994801, Int.negSucc 19017389, Int.ofNat 6424130, Int.ofNat 7642959, Int.negSucc 19330230,
    Int.ofNat 23968693, Int.negSucc 23062051, Int.ofNat 13764983, Int.negSucc 1783182, Int.negSucc 9429285, Int.ofNat 17326791, Int.negSucc 16156916, Int.ofNat 10313702,
    Int.negSucc 652684, Int.negSucc 8636980, Int.ofNat 11053354, Int.negSucc 9101972, Int.ofNat 2934754, Int.ofNat 4833085, Int.negSucc 6608008, Int.ofNat 5048852,
    Int.negSucc 972322, Int.negSucc 4373294, Int.ofNat 4237804, Int.negSucc 1009000, Int.negSucc 2139771, Int.ofNat 2700481, Int.negSucc 1028758, Int.negSucc 751534,
    Int.ofNat 1223217, Int.negSucc 616038, Int.negSucc 107393, Int.ofNat 377443, Int.negSucc 257819, Int.ofNat 50931, Int.ofNat 59503, Int.negSucc 66089,
    Int.ofNat 32231, Int.negSucc 4395, Int.negSucc 6168, Int.ofNat 6063, Int.negSucc 3123, Int.ofNat 952, Int.negSucc 31, Int.negSucc 171,
    Int.ofNat 133, Int.negSucc 67, Int.ofNat 27, Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2475924, Int.ofNat 4296880, Int.negSucc 4258368, Int.ofNat 3011131, Int.negSucc 2673433, Int.ofNat 1379663, Int.negSucc 1450709, Int.ofNat 828056,
    Int.negSucc 1944178, Int.ofNat 2450559, Int.negSucc 4701269, Int.ofNat 6137318, Int.negSucc 8804387, Int.ofNat 10312537, Int.negSucc 12151298, Int.ofNat 12698197,
    Int.negSucc 12565057, Int.ofNat 11463383, Int.negSucc 8883250, Int.ofNat 6167242, Int.negSucc 1863439, Int.negSucc 1401153, Int.ofNat 5309167, Int.negSucc 7281113,
    Int.ofNat 8254479, Int.negSucc 7585582, Int.ofNat 4813166, Int.negSucc 2167939, Int.negSucc 1877614, Int.ofNat 3868411, Int.negSucc 5028007, Int.ofNat 4360032,
    Int.negSucc 1452253, Int.negSucc 572349, Int.ofNat 3372736, Int.negSucc 3664981, Int.ofNat 1983464, Int.negSucc 388782, Int.negSucc 3062739, Int.ofNat 3467209,
    Int.negSucc 2386170, Int.ofNat 860504, Int.ofNat 2990776, Int.negSucc 3890271, Int.ofNat 2788896, Int.negSucc 2238126, Int.negSucc 1954861, Int.ofNat 3379042,
    Int.negSucc 2532573, Int.ofNat 3029022, Int.ofNat 184796, Int.negSucc 2508029, Int.ofNat 2398507, Int.negSucc 611033, Int.negSucc 959656, Int.ofNat 1229712,
    Int.negSucc 546569, Int.negSucc 170949, Int.ofNat 413200, Int.negSucc 268948, Int.ofNat 46192, Int.ofNat 70260, Int.negSucc 75045, Int.ofNat 36283,
    Int.negSucc 4545, Int.negSucc 7556, Int.ofNat 7344, Int.negSucc 3788, Int.ofNat 1141, Int.negSucc 9, Int.negSucc 237, Int.ofNat 181,
    Int.negSucc 92, Int.ofNat 37, Int.negSucc 12, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9431240, Int.negSucc 18821176, Int.ofNat 18256519, Int.negSucc 17611043, Int.ofNat 16458473, Int.negSucc 15215792, Int.ofNat 13479984, Int.negSucc 11604807,
    Int.ofNat 9239147, Int.negSucc 6642514, Int.ofNat 3591475, Int.negSucc 245547, Int.negSucc 3364096, Int.ofNat 7165755, Int.negSucc 10752950, Int.ofNat 14154619,
    Int.negSucc 16578793, Int.ofNat 18218516, Int.negSucc 18085112, Int.ofNat 16628054, Int.negSucc 13083831, Int.ofNat 8219358, Int.negSucc 2031343, Int.negSucc 4506839,
    Int.ofNat 10380297, Int.negSucc 14859104, Int.ofNat 16410244, Int.negSucc 15251802, Int.ofNat 10599268, Int.negSucc 3973116, Int.negSucc 3618198, Int.ofNat 10205117,
    Int.negSucc 13652952, Int.ofNat 13519669, Int.negSucc 8949830, Int.ofNat 2094649, Int.ofNat 5203253, Int.negSucc 10314290, Int.ofNat 10959146, Int.negSucc 7677758,
    Int.ofNat 1266659, Int.ofNat 4936977, Int.negSucc 8167276, Int.ofNat 7547825, Int.negSucc 3130863, Int.negSucc 1911706, Int.ofNat 4995742, Int.negSucc 4942982,
    Int.ofNat 1946674, Int.ofNat 1229343, Int.negSucc 2599505, Int.ofNat 1897969, Int.negSucc 131079, Int.negSucc 1129229, Int.ofNat 1165808, Int.negSucc 429206,
    Int.negSucc 244764, Int.ofNat 436945, Int.negSucc 266151, Int.ofNat 34876, Int.ofNat 81418, Int.negSucc 82360, Int.ofNat 39081, Int.negSucc 4224,
    Int.negSucc 9008, Int.ofNat 8593, Int.negSucc 4433, Int.ofNat 1323, Int.ofNat 16, Int.negSucc 307, Int.ofNat 234, Int.negSucc 120,
    Int.ofNat 49, Int.negSucc 17, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc4_p8 : List (List Int) := [
  [
    Int.negSucc 5832367, Int.ofNat 11918228, Int.negSucc 11231043, Int.ofNat 11054517, Int.negSucc 9894092, Int.ofNat 9252085, Int.negSucc 7558254, Int.ofNat 6390013,
    Int.negSucc 4126452, Int.ofNat 2399665, Int.ofNat 351338, Int.negSucc 2533374, Int.ofNat 5438864, Int.negSucc 7711413, Int.ofNat 10100711, Int.negSucc 11792312,
    Int.ofNat 12750746, Int.negSucc 13039347, Int.ofNat 11790573, Int.negSucc 10121577, Int.ofNat 6655934, Int.negSucc 3307518, Int.negSucc 1089810, Int.ofNat 4698497,
    Int.negSucc 7668132, Int.ofNat 9478551, Int.negSucc 9003764, Int.ofNat 7744886, Int.negSucc 4116167, Int.ofNat 714224, Int.ofNat 2956549, Int.negSucc 5640557,
    Int.ofNat 5964679, Int.negSucc 5601417, Int.ofNat 2738283, Int.negSucc 36924, Int.negSucc 2133905, Int.ofNat 4010963, Int.negSucc 2976112, Int.ofNat 2023508,
    Int.negSucc 206151, Int.negSucc 1847099, Int.ofNat 1460600, Int.negSucc 1244736, Int.ofNat 335964, Int.ofNat 1733700, Int.negSucc 853655, Int.ofNat 325728,
    Int.ofNat 346794, Int.negSucc 2367930, Int.ofNat 1253203, Int.ofNat 339152, Int.negSucc 1221395, Int.ofNat 1027653, Int.negSucc 274516, Int.negSucc 319353,
    Int.ofNat 444104, Int.negSucc 248117, Int.ofNat 17123, Int.ofNat 92302, Int.negSucc 87324, Int.ofNat 40175, Int.negSucc 3286, Int.negSucc 10490,
    Int.ofNat 9736, Int.negSucc 5005, Int.ofNat 1478, Int.ofNat 51, Int.negSucc 381, Int.ofNat 290, Int.negSucc 150, Int.ofNat 62,
    Int.negSucc 22, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1758661, Int.ofNat 3321424, Int.negSucc 3434337, Int.ofNat 3140171, Int.negSucc 3156560, Int.ofNat 2725357, Int.negSucc 2607441, Int.ofNat 1992509,
    Int.negSucc 1692172, Int.ofNat 864977, Int.negSucc 348552, Int.negSucc 663349, Int.ofNat 1375253, Int.negSucc 2440588, Int.ofNat 3220555, Int.negSucc 4067519,
    Int.ofNat 4643746, Int.negSucc 4886033, Int.ofNat 4881239, Int.negSucc 4172946, Int.ofNat 3286756, Int.negSucc 1619915, Int.negSucc 52008, Int.ofNat 2048970,
    Int.negSucc 3751509, Int.ofNat 4861835, Int.negSucc 5365785, Int.ofNat 4523042, Int.negSucc 3041429, Int.ofNat 535907, Int.ofNat 2092113, Int.negSucc 4154290,
    Int.ofNat 5465080, Int.negSucc 4814670, Int.ofNat 3019848, Int.negSucc 149129, Int.negSucc 3027636, Int.ofNat 4562057, Int.negSucc 4958422, Int.ofNat 3031051,
    Int.ofNat 168260, Int.negSucc 2614983, Int.ofNat 4478255, Int.negSucc 3871751, Int.ofNat 1306538, Int.ofNat 551706, Int.negSucc 2767730, Int.ofNat 2888852,
    Int.negSucc 1236046, Int.ofNat 556646, Int.ofNat 724271, Int.negSucc 1208369, Int.ofNat 823217, Int.negSucc 100351, Int.negSucc 382966, Int.ofNat 431043,
    Int.negSucc 215314, Int.negSucc 5766, Int.ofNat 101903, Int.negSucc 89325, Int.ofNat 39268, Int.negSucc 1663, Int.negSucc 11948, Int.ofNat 10695,
    Int.negSucc 5452, Int.ofNat 1582, Int.ofNat 98, Int.negSucc 456, Int.ofNat 345, Int.negSucc 180, Int.ofNat 75, Int.negSucc 27,
    Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3643590, Int.negSucc 7301246, Int.ofNat 7017257, Int.negSucc 6753352, Int.ofNat 6166701, Int.negSucc 5579940, Int.ofNat 4634476, Int.negSucc 3669074,
    Int.ofNat 2326461, Int.negSucc 966444, Int.negSucc 727423, Int.ofNat 2384832, Int.negSucc 4219165, Int.ofNat 5888081, Int.negSucc 7431340, Int.ofNat 8613018,
    Int.negSucc 9256655, Int.ofNat 9348293, Int.negSucc 8532948, Int.ofNat 7129131, Int.negSucc 4758273, Int.ofNat 2078476, Int.ofNat 1074517, Int.negSucc 3921448,
    Int.ofNat 6237606, Int.negSucc 7589193, Int.ofNat 7454379, Int.negSucc 6213109, Int.ofNat 3468296, Int.negSucc 372373, Int.negSucc 2886648, Int.ofNat 5261196,
    Int.negSucc 6032309, Int.ofNat 5401665, Int.negSucc 2896797, Int.negSucc 30235, Int.ofNat 2859896, Int.negSucc 4598517, Int.ofNat 4228290, Int.negSucc 2671024,
    Int.negSucc 67319, Int.ofNat 2455360, Int.negSucc 3266458, Int.ofNat 2816941, Int.negSucc 859020, Int.negSucc 1268101, Int.ofNat 2033766, Int.negSucc 1848818,
    Int.ofNat 518204, Int.ofNat 963598, Int.negSucc 1082431, Int.ofNat 573130, Int.ofNat 70852, Int.negSucc 424085, Int.ofNat 396182, Int.negSucc 170181,
    Int.negSucc 31430, Int.ofNat 109005, Int.negSucc 87934, Int.ofNat 36270, Int.ofNat 608, Int.negSucc 13306, Int.ofNat 11397, Int.negSucc 5730,
    Int.ofNat 1619, Int.ofNat 159, Int.negSucc 530, Int.ofNat 397, Int.negSucc 208, Int.ofNat 88, Int.negSucc 32, Int.ofNat 10,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 909500, Int.ofNat 1953823, Int.negSucc 1746013, Int.ofNat 1810801, Int.negSucc 1519299, Int.ofNat 1508283, Int.negSucc 1121600, Int.ofNat 1025042,
    Int.negSucc 544174, Int.ofNat 358729, Int.ofNat 184593, Int.negSucc 441469, Int.ofNat 967715, Int.negSucc 1244785, Int.ofNat 1624643, Int.negSucc 1836249,
    Int.ofNat 1922965, Int.negSucc 1973130, Int.ofNat 1679660, Int.negSucc 1512710, Int.ofNat 909595, Int.negSucc 563464, Int.negSucc 79347, Int.ofNat 465455,
    Int.negSucc 789492, Int.ofNat 1046685, Int.negSucc 872821, Int.ofNat 912692, Int.negSucc 461753, Int.ofNat 316313, Int.negSucc 62546, Int.negSucc 186229,
    Int.ofNat 44891, Int.negSucc 306982, Int.ofNat 150878, Int.negSucc 247447, Int.ofNat 474240, Int.negSucc 218589, Int.ofNat 449590, Int.negSucc 59941,
    Int.negSucc 327994, Int.ofNat 325164, Int.negSucc 801197, Int.ofNat 584638, Int.negSucc 119745, Int.ofNat 292739, Int.ofNat 447076, Int.negSucc 555550,
    Int.ofNat 330631, Int.negSucc 859804, Int.ofNat 307959, Int.ofNat 216270, Int.negSucc 434183, Int.ofNat 340878, Int.negSucc 116975, Int.negSucc 56799,
    Int.ofNat 112401, Int.negSucc 83000, Int.ofNat 31336, Int.ofNat 3377, Int.negSucc 14464, Int.ofNat 11783, Int.negSucc 5805, Int.ofNat 1575,
    Int.ofNat 237, Int.negSucc 599, Int.ofNat 443, Int.negSucc 234, Int.ofNat 100, Int.negSucc 36, Int.ofNat 11, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1304432, Int.ofNat 2506745, Int.negSucc 2489884, Int.ofNat 2263393, Int.negSucc 2118013, Int.ofNat 1750128, Int.negSucc 1457174, Int.ofNat 931734,
    Int.negSucc 477859, Int.negSucc 197648, Int.ofNat 794246, Int.negSucc 1557403, Int.ofNat 2214512, Int.negSucc 2918830, Int.ofNat 3466196, Int.negSucc 3878866,
    Int.ofNat 4072276, Int.negSucc 3934401, Int.ofNat 3543035, Int.negSucc 2715280, Int.ofNat 1690361, Int.negSucc 346467, Int.negSucc 999395, Int.ofNat 2272709,
    Int.negSucc 3249737, Int.ofNat 3653607, Int.negSucc 3532220, Int.ofNat 2631704, Int.negSucc 1291966, Int.negSucc 372480, Int.ofNat 1986136, Int.negSucc 2996557,
    Int.ofNat 3373915, Int.negSucc 2667916, Int.ofNat 1260937, Int.ofNat 449791, Int.negSucc 2148149, Int.ofNat 2797324, Int.negSucc 2616579, Int.ofNat 1386905,
    Int.ofNat 467040, Int.negSucc 1730631, Int.ofNat 2426989, Int.negSucc 1949149, Int.ofNat 450911, Int.ofNat 582700, Int.negSucc 1467172, Int.ofNat 1411675,
    Int.negSucc 472480, Int.ofNat 62200, Int.ofNat 317416, Int.negSucc 409948, Int.ofNat 269708, Int.negSucc 61232, Int.negSucc 78634, Int.ofNat 111168,
    Int.negSucc 74720, Int.ofNat 24856, Int.ofNat 6392, Int.negSucc 15309, Int.ofNat 11809, Int.negSucc 5662, Int.ofNat 1447, Int.ofNat 329,
    Int.negSucc 662, Int.ofNat 481, Int.negSucc 254, Int.ofNat 109, Int.negSucc 40, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1197123, Int.negSucc 2386141, Int.ofNat 2280860, Int.negSucc 2157537, Int.ofNat 1928592, Int.negSucc 1677883, Int.ofNat 1309605, Int.negSucc 919382,
    Int.ofNat 406634, Int.ofNat 115769, Int.negSucc 742866, Int.ofNat 1344541, Int.negSucc 1992939, Int.ofNat 2552469, Int.negSucc 3051945, Int.ofNat 3380625,
    Int.negSucc 3510350, Int.ofNat 3404972, Int.negSucc 2986559, Int.ofNat 2346573, Int.negSucc 1394966, Int.ofNat 365802, Int.ofNat 784078, Int.negSucc 1754696,
    Int.ofNat 2498502, Int.negSucc 2832728, Int.ofNat 2639130, Int.negSucc 2046541, Int.ofNat 963835, Int.ofNat 169228, Int.negSucc 1308400, Int.ofNat 2038697,
    Int.negSucc 2188400, Int.ofNat 1825355, Int.negSucc 830996, Int.negSucc 223168, Int.ofNat 1208131, Int.negSucc 1719170, Int.ofNat 1475763, Int.negSucc 846990,
    Int.negSucc 189260, Int.ofNat 999028, Int.negSucc 1221001, Int.ofNat 997922, Int.negSucc 214878, Int.negSucc 539184, Int.ofNat 769513, Int.negSucc 682597,
    Int.ofNat 155198, Int.ofNat 364118, Int.negSucc 354301, Int.ofNat 189952, Int.negSucc 8904, Int.negSucc 94134, Int.ofNat 104906, Int.negSucc 63662,
    Int.ofNat 17413, Int.ofNat 9342, Int.negSucc 15737, Int.ofNat 11459, Int.negSucc 5307, Int.ofNat 1240, Int.ofNat 432, Int.negSucc 713,
    Int.ofNat 509, Int.negSucc 269, Int.ofNat 116, Int.negSucc 43, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 128935, Int.ofNat 306567, Int.negSucc 248000, Int.ofNat 288080, Int.negSucc 217784, Int.ofNat 249279, Int.negSucc 166223, Int.ofNat 188045,
    Int.negSucc 94266, Int.ofNat 104894, Int.negSucc 8062, Int.ofNat 6535, Int.ofNat 78529, Int.negSucc 91803, Int.ofNat 145065, Int.negSucc 168228,
    Int.ofNat 172151, Int.negSucc 202465, Int.ofNat 154884, Int.negSucc 188344, Int.ofNat 113150, Int.negSucc 140884, Int.ofNat 82703, Int.negSucc 85511,
    Int.ofNat 79086, Int.negSucc 30742, Int.ofNat 61145, Int.ofNat 44803, Int.negSucc 42571, Int.ofNat 151699, Int.negSucc 217354, Int.ofNat 219778,
    Int.negSucc 278126, Int.ofNat 122361, Int.negSucc 37025, Int.negSucc 136028, Int.ofNat 334819, Int.negSucc 294197, Int.ofNat 330593, Int.negSucc 106814,
    Int.negSucc 152203, Int.ofNat 237079, Int.negSucc 416500, Int.ofNat 308767, Int.negSucc 62091, Int.ofNat 55301, Int.ofNat 214480, Int.negSucc 236388,
    Int.ofNat 114328, Int.negSucc 275844, Int.ofNat 110351, Int.ofNat 34668, Int.negSucc 101479, Int.ofNat 93891, Int.negSucc 50723, Int.ofNat 9706,
    Int.ofNat 11900, Int.negSucc 15669, Int.ofNat 10746, Int.negSucc 4764, Int.ofNat 971, Int.ofNat 537, Int.negSucc 751, Int.ofNat 524,
    Int.negSucc 276, Int.ofNat 120, Int.negSucc 45, Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 472180, Int.ofNat 897930, Int.negSucc 891389, Int.ofNat 790347, Int.negSucc 727419, Int.ofNat 566547, Int.negSucc 441135, Int.ofNat 217083,
    Int.negSucc 26932, Int.negSucc 252256, Int.ofNat 494947, Int.negSucc 797574, Int.ofNat 1053746, Int.negSucc 1314588, Int.ofNat 1510932, Int.negSucc 1634269,
    Int.ofNat 1672948, Int.negSucc 1561950, Int.ofNat 1359956, Int.negSucc 978119, Int.ofNat 535390, Int.ofNat 20838, Int.negSucc 557770, Int.ofNat 1035546,
    Int.negSucc 1384292, Int.ofNat 1476297, Int.negSucc 1368306, Int.ofNat 948626, Int.negSucc 381338, Int.negSucc 281669, Int.ofNat 900719, Int.negSucc 1239240,
    Int.ofNat 1330078, Int.negSucc 987947, Int.ofNat 395303, Int.ofNat 273888, Int.negSucc 920769, Int.ofNat 1115454, Int.negSucc 994286, Int.ofNat 482099,
    Int.ofNat 258187, Int.negSucc 718270, Int.ofNat 954778, Int.negSucc 742296, Int.ofNat 134810, Int.ofNat 240031, Int.negSucc 556258, Int.ofNat 525491,
    Int.negSucc 156058, Int.ofNat 39418, Int.ofNat 65693, Int.negSucc 100166, Int.ofNat 79081, Int.negSucc 37018, Int.ofNat 2447, Int.ofNat 13786,
    Int.negSucc 15070, Int.ofNat 9715, Int.negSucc 4076, Int.ofNat 661, Int.ofNat 637, Int.negSucc 773, Int.ofNat 526, Int.negSucc 276,
    Int.ofNat 121, Int.negSucc 45, Int.ofNat 15, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc4_p9 : List (List Int) := [
  [
    Int.ofNat 401231, Int.negSucc 785358, Int.ofNat 756626, Int.negSucc 693032, Int.ofNat 615238, Int.negSucc 501536, Int.ofNat 370013, Int.negSucc 203924,
    Int.ofNat 18544, Int.ofNat 193228, Int.negSucc 418871, Int.ofNat 650938, Int.negSucc 879587, Int.ofNat 1080396, Int.negSucc 1246771, Int.ofNat 1341746,
    Int.negSucc 1363957, Int.ofNat 1279269, Int.negSucc 1094959, Int.ofNat 804957, Int.negSucc 427741, Int.ofNat 8039, Int.ofNat 427589, Int.negSucc 787537,
    Int.ofNat 1049901, Int.negSucc 1127345, Int.ofNat 1020698, Int.negSucc 730159, Int.ofNat 286606, Int.ofNat 179097, Int.negSucc 625369, Int.ofNat 874365,
    Int.negSucc 910991, Int.ofNat 700802, Int.negSucc 272428, Int.negSucc 171797, Int.ofNat 587106, Int.negSucc 744671, Int.ofNat 628346, Int.negSucc 319862,
    Int.negSucc 150164, Int.ofNat 466327, Int.negSucc 570714, Int.ofNat 446356, Int.negSucc 71222, Int.negSucc 214133, Int.ofNat 344595, Int.negSucc 311373,
    Int.ofNat 71738, Int.ofNat 82538, Int.negSucc 91058, Int.ofNat 61961, Int.negSucc 23721, Int.negSucc 3743, Int.ofNat 14809, Int.negSucc 13962,
    Int.ofNat 8439, Int.negSucc 3298, Int.ofNat 337, Int.ofNat 723, Int.negSucc 776, Int.ofNat 515, Int.negSucc 269, Int.ofNat 118,
    Int.negSucc 45, Int.ofNat 15, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 102725, Int.ofNat 211706, Int.negSucc 193636, Int.ofNat 188237, Int.negSucc 157383, Int.ofNat 139748, Int.negSucc 95136, Int.ofNat 64862,
    Int.negSucc 7211, Int.negSucc 34221, Int.ofNat 100118, Int.negSucc 147222, Int.ofNat 210254, Int.negSucc 252024, Int.ofNat 294489, Int.negSucc 315322,
    Int.ofNat 317133, Int.negSucc 302087, Int.ofNat 250988, Int.negSucc 195400, Int.ofNat 100502, Int.negSucc 19532, Int.negSucc 81319, Int.ofNat 152306,
    Int.negSucc 204601, Int.ofNat 226661, Int.negSucc 194959, Int.ofNat 154461, Int.negSucc 60855, Int.negSucc 12062, Int.ofNat 89758, Int.negSucc 137999,
    Int.ofNat 131175, Int.negSucc 117898, Int.ofNat 44747, Int.ofNat 11428, Int.negSucc 56943, Int.ofNat 96891, Int.negSucc 63163, Int.ofNat 44187,
    Int.ofNat 3155, Int.negSucc 52175, Int.ofNat 36396, Int.negSucc 31735, Int.ofNat 319, Int.ofNat 60928, Int.negSucc 32692, Int.ofNat 22091,
    Int.ofNat 6278, Int.negSucc 76132, Int.ofNat 44285, Int.negSucc 11889, Int.negSucc 8426, Int.ofNat 14899, Int.negSucc 12423, Int.ofNat 7012,
    Int.negSucc 2490, Int.ofNat 27, Int.ofNat 786, Int.negSucc 760, Int.ofNat 492, Int.negSucc 255, Int.ofNat 112, Int.negSucc 43,
    Int.ofNat 14, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 83756, Int.ofNat 154241, Int.negSucc 156761, Int.ofNat 132369, Int.negSucc 123597, Int.ofNat 87158, Int.negSucc 66053, Int.ofNat 17247,
    Int.ofNat 16493, Int.negSucc 75434, Int.ofNat 119338, Int.negSucc 181188, Int.ofNat 227609, Int.negSucc 278346, Int.ofNat 313028, Int.negSucc 332831,
    Int.ofNat 336799, Int.negSucc 306571, Int.ofNat 263808, Int.negSucc 178163, Int.ofNat 88985, Int.ofNat 29017, Int.negSucc 135309, Int.ofNat 230587,
    Int.negSucc 297617, Int.ofNat 306419, Int.negSucc 280399, Int.ofNat 181227, Int.negSucc 62003, Int.negSucc 81037, Int.ofNat 209403, Int.negSucc 272256,
    Int.ofNat 288536, Int.negSucc 201904, Int.ofNat 72249, Int.ofNat 74459, Int.negSucc 215963, Int.ofNat 245821, Int.negSucc 218471, Int.ofNat 96899,
    Int.ofNat 70139, Int.negSucc 163821, Int.ofNat 218971, Int.negSucc 166011, Int.ofNat 26300, Int.ofNat 44156, Int.negSucc 121276, Int.ofNat 114305,
    Int.negSucc 32652, Int.ofNat 27750, Int.negSucc 2308, Int.negSucc 11390, Int.ofNat 14112, Int.negSucc 10578, Int.ofNat 5537, Int.negSucc 1712,
    Int.negSucc 245, Int.ofNat 820, Int.negSucc 725, Int.ofNat 458, Int.negSucc 235, Int.ofNat 103, Int.negSucc 40, Int.ofNat 13,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 109950, Int.negSucc 210200, Int.ofNat 205521, Int.negSucc 181201, Int.ofNat 161331, Int.negSucc 121450, Int.ofNat 85209, Int.negSucc 29524,
    Int.negSucc 22872, Int.ofNat 91502, Int.negSucc 155723, Int.ofNat 228397, Int.negSucc 293057, Int.ofNat 352757, Int.negSucc 398187, Int.ofNat 421251,
    Int.negSucc 422999, Int.ofNat 387192, Int.negSucc 326954, Int.ofNat 226796, Int.negSucc 109433, Int.negSucc 27380, Int.ofNat 160284, Int.negSucc 270438,
    Int.ofNat 347727, Int.negSucc 360401, Int.ofNat 321983, Int.negSucc 215274, Int.ofNat 71676, Int.ofNat 83422, Int.negSucc 226290, Int.ofNat 297625,
    Int.negSucc 306681, Int.ofNat 221628, Int.negSucc 76461, Int.negSucc 75203, Int.ofNat 217595, Int.negSucc 256652, Int.ofNat 216981, Int.negSucc 100259,
    Int.negSucc 67369, Int.ofNat 167844, Int.negSucc 209073, Int.ofNat 158875, Int.negSucc 21109, Int.negSucc 63857, Int.ofNat 119963, Int.negSucc 109184,
    Int.ofNat 24941, Int.ofNat 4603, Int.negSucc 12667, Int.ofNat 12611, Int.negSucc 8579, Int.ofNat 4113, Int.negSucc 1013, Int.negSucc 462,
    Int.ofNat 823, Int.negSucc 674, Int.ofNat 415, Int.negSucc 212, Int.ofNat 93, Int.negSucc 36, Int.ofNat 12, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 62931, Int.ofNat 121975, Int.negSucc 117347, Int.ofNat 104871, Int.negSucc 91243, Int.ofNat 69724, Int.negSucc 46485, Int.ofNat 15879,
    Int.ofNat 16639, Int.negSucc 54603, Int.ofNat 93541, Int.negSucc 133719, Int.ofNat 172041, Int.negSucc 204772, Int.ofNat 230743, Int.negSucc 242802,
    Int.ofNat 242331, Int.negSucc 221575, Int.ofNat 184822, Int.negSucc 128725, Int.ofNat 59853, Int.ofNat 15726, Int.negSucc 91503, Int.ofNat 151657,
    Int.negSucc 193554, Int.ofNat 200319, Int.negSucc 176152, Int.ofNat 118868, Int.negSucc 37830, Int.negSucc 44735, Int.ofNat 121692, Int.negSucc 159907,
    Int.ofNat 161633, Int.negSucc 118247, Int.ofNat 39107, Int.ofNat 39495, Int.negSucc 112098, Int.ofNat 134280, Int.negSucc 109705, Int.ofNat 51580,
    Int.ofNat 34251, Int.negSucc 87225, Int.ofNat 103518, Int.negSucc 78603, Int.ofNat 8625, Int.ofNat 39047, Int.negSucc 60698, Int.ofNat 54044,
    Int.negSucc 10080, Int.negSucc 12490, Int.ofNat 10631, Int.negSucc 6584, Int.ofNat 2824, Int.negSucc 429, Int.negSucc 614, Int.ofNat 795,
    Int.negSucc 610, Int.ofNat 367, Int.negSucc 185, Int.ofNat 81, Int.negSucc 31, Int.ofNat 11, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 16660, Int.negSucc 33222, Int.ofNat 30975, Int.negSucc 28546, Int.ofNat 23813, Int.negSucc 18972, Int.ofNat 11622, Int.negSucc 4395,
    Int.negSucc 5392, Int.ofNat 14528, Int.negSucc 25830, Int.ofNat 35540, Int.negSucc 46273, Int.ofNat 54118, Int.negSucc 60995, Int.ofNat 63715,
    Int.negSucc 63012, Int.ofNat 57731, Int.negSucc 47174, Int.ofNat 33475, Int.negSucc 14789, Int.negSucc 3324, Int.ofNat 22922, Int.negSucc 37172,
    Int.ofNat 47057, Int.negSucc 48892, Int.ofNat 41741, Int.negSucc 29166, Int.ofNat 8826, Int.ofNat 9335, Int.negSucc 26969, Int.ofNat 35847,
    Int.negSucc 34782, Int.ofNat 26658, Int.negSucc 8292, Int.negSucc 7841, Int.ofNat 22228, Int.negSucc 28303, Int.ofNat 21186, Int.negSucc 10863,
    Int.negSucc 6166, Int.ofNat 17845, Int.negSucc 18481, Int.ofNat 14263, Int.negSucc 785, Int.negSucc 11411, Int.ofNat 11719, Int.negSucc 9959,
    Int.ofNat 782, Int.ofNat 8433, Int.negSucc 4734, Int.ofNat 1733, Int.ofNat 20, Int.negSucc 698, Int.ofNat 740, Int.negSucc 537,
    Int.ofNat 315, Int.negSucc 158, Int.ofNat 69, Int.negSucc 27, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5705, Int.negSucc 10162, Int.ofNat 10593, Int.negSucc 8495, Int.ofNat 8077, Int.negSucc 5062, Int.ofNat 3728, Int.ofNat 210,
    Int.negSucc 2477, Int.ofNat 7140, Int.negSucc 10154, Int.ofNat 14943, Int.negSucc 18142, Int.ofNat 21938, Int.negSucc 24272, Int.ofNat 25523,
    Int.negSucc 25595, Int.ofNat 22852, Int.negSucc 19483, Int.ofNat 12435, Int.negSucc 5664, Int.negSucc 3719, Int.ofNat 11675, Int.negSucc 18920,
    Int.ofNat 23800, Int.negSucc 23886, Int.ofNat 21623, Int.negSucc 13123, Int.ofNat 3757, Int.ofNat 7780, Int.negSucc 17704, Int.ofNat 22140,
    Int.negSucc 23169, Int.ofNat 15372, Int.negSucc 4889, Int.negSucc 7053, Int.ofNat 18364, Int.negSucc 19908, Int.ofNat 17557, Int.negSucc 7023,
    Int.negSucc 6653, Int.ofNat 13695, Int.negSucc 18197, Int.ofNat 13310, Int.negSucc 1674, Int.negSucc 3214, Int.ofNat 9822, Int.negSucc 8941,
    Int.ofNat 2248, Int.negSucc 3132, Int.ofNat 870, Int.ofNat 332, Int.negSucc 721, Int.ofNat 665, Int.negSucc 460, Int.ofNat 264,
    Int.negSucc 131, Int.ofNat 57, Int.negSucc 22, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10109, Int.ofNat 19002, Int.negSucc 18704, Int.ofNat 15949, Int.negSucc 14070, Int.ofNat 9698, Int.negSucc 6144, Int.ofNat 173,
    Int.ofNat 4995, Int.negSucc 12202, Int.ofNat 18500, Int.negSucc 25940, Int.ofNat 32169, Int.negSucc 38013, Int.ofNat 42158, Int.negSucc 43944,
    Int.ofNat 43561, Int.negSucc 39089, Int.ofNat 32434, Int.negSucc 21376, Int.ofNat 9119, Int.ofNat 5324, Int.negSucc 18788, Int.ofNat 29809,
    Int.negSucc 37202, Int.ofNat 37534, Int.negSucc 32916, Int.ofNat 20818, Int.negSucc 5622, Int.negSucc 10775, Int.ofNat 25391, Int.negSucc 32010,
    Int.ofNat 32371, Int.negSucc 22301, Int.ofNat 6662, Int.ofNat 9461, Int.negSucc 24369, Int.ofNat 27419, Int.negSucc 22780, Int.ofNat 9604,
    Int.ofNat 8501, Int.negSucc 18521, Int.ofNat 22723, Int.negSucc 16688, Int.ofNat 1522, Int.ofNat 6692, Int.negSucc 12776, Int.ofNat 11301,
    Int.negSucc 2124, Int.ofNat 240, Int.ofNat 518, Int.negSucc 693, Int.ofNat 577, Int.negSucc 382, Int.ofNat 215, Int.negSucc 106,
    Int.ofNat 46, Int.negSucc 18, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_LHA_ccc4_M : List (List Int) := st_LHA_ccc4_p0 ++ st_LHA_ccc4_p1 ++ st_LHA_ccc4_p2 ++ st_LHA_ccc4_p3 ++ st_LHA_ccc4_p4 ++ st_LHA_ccc4_p5 ++ st_LHA_ccc4_p6 ++ st_LHA_ccc4_p7 ++ st_LHA_ccc4_p8 ++ st_LHA_ccc4_p9
def st_LHA_ccc4 : List (List Int) × Nat := (st_LHA_ccc4_M, 178120339906841)
private theorem cert_LHA_ccc4_s0 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 0 (st_LHA_ccc4).1 9670885288295 = true := by decide +kernel
private theorem cert_LHA_ccc4_s1 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 16 (st_LHA_ccc4).1 69606686956 = true := by decide +kernel
private theorem cert_LHA_ccc4_s2 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 32 (st_LHA_ccc4).1 1722496809 = true := by decide +kernel
private theorem cert_LHA_ccc4_s3 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 48 (st_LHA_ccc4).1 337637311 = true := by decide +kernel
private theorem cert_LHA_ccc4_s4 :
    bsCheckConv80Slice (bsPrepC2 false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) 64 (st_LHA_ccc4).1 42405528 = true := by decide +kernel
private theorem cert_LHA_ccc4_sj :
    bsCheckConv80Join (bsPrepC2 false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_LHA_ccc4 9670885288295 69606686956 1722496809 337637311 42405528 = true := by decide +kernel

theorem cert_LHA_ccc4 :
    bTube2DEq (fStageC2Chunk false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_ccc4 = true :=
  cert_fStageC2Chunk_split5 false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs st_LHA_ccc4
    9670885288295 69606686956 1722496809 337637311 42405528 cert_LHA_ccc4_s0 cert_LHA_ccc4_s1 cert_LHA_ccc4_s2 cert_LHA_ccc4_s3 cert_LHA_ccc4_s4 cert_LHA_ccc4_sj

end TruthMines.UnconditionalPrimeGaps

import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_Cd_l3d3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LHA_l3d_c4_fst_p0 : List (List Int) := [
  [
    Int.ofNat 313833638374, Int.negSucc 243281343618, Int.negSucc 348381806345, Int.ofNat 383499682674, Int.negSucc 9294063971, Int.negSucc 185042359389, Int.ofNat 82722505856, Int.ofNat 43263789190,
    Int.negSucc 52334946976, Int.ofNat 11175832429, Int.ofNat 9769368525, Int.negSucc 8690647450, Int.ofNat 3538876055, Int.negSucc 907864358, Int.ofNat 142514969, Int.negSucc 25809543,
    Int.negSucc 2032400, Int.ofNat 15341164, Int.ofNat 8336072, Int.negSucc 12775554, Int.negSucc 5390294, Int.ofNat 6879669, Int.ofNat 2390447, Int.negSucc 2755774,
    Int.negSucc 1020387, Int.ofNat 1004485, Int.ofNat 409722, Int.negSucc 419159, Int.negSucc 90024, Int.ofNat 179462, Int.negSucc 23637, Int.negSucc 63369,
    Int.ofNat 35025, Int.ofNat 9166, Int.negSucc 16823, Int.ofNat 7703, Int.negSucc 103, Int.negSucc 2849, Int.ofNat 2555, Int.negSucc 1520,
    Int.ofNat 981, Int.negSucc 516, Int.negSucc 131, Int.ofNat 417, Int.negSucc 678, Int.ofNat 950, Int.negSucc 1123, Int.ofNat 2068,
    Int.negSucc 3393, Int.ofNat 3092, Int.ofNat 1516, Int.negSucc 9157, Int.ofNat 10752, Int.ofNat 2181, Int.negSucc 26062, Int.ofNat 44107
],
  [
    Int.ofNat 169126124476, Int.negSucc 131585538933, Int.negSucc 187232052579, Int.ofNat 207175634240, Int.negSucc 5528013993, Int.negSucc 100341190711, Int.ofNat 45455845264, Int.ofNat 23265057667,
    Int.negSucc 28750621059, Int.ofNat 6567834717, Int.ofNat 4962011096, Int.negSucc 4591206082, Int.ofNat 1886250972, Int.negSucc 477126240, Int.ofNat 80474641, Int.negSucc 16587597,
    Int.negSucc 3472885, Int.ofNat 4378498, Int.ofNat 6174274, Int.negSucc 2104132, Int.negSucc 4553056, Int.ofNat 1057705, Int.ofNat 2405129, Int.negSucc 599024,
    Int.negSucc 1027859, Int.ofNat 345674, Int.ofNat 379719, Int.negSucc 199804, Int.negSucc 113368, Int.ofNat 109290, Int.ofNat 10419, Int.negSucc 44652,
    Int.ofNat 15531, Int.ofNat 7215, Int.negSucc 8965, Int.ofNat 2954, Int.ofNat 835, Int.negSucc 1260, Int.ofNat 571, Int.negSucc 43,
    Int.negSucc 158, Int.ofNat 161, Int.negSucc 60, Int.negSucc 23, Int.ofNat 82, Int.negSucc 174, Int.ofNat 258, Int.negSucc 349,
    Int.ofNat 252, Int.ofNat 319, Int.negSucc 1047, Int.ofNat 1019, Int.ofNat 330, Int.negSucc 2157, Int.ofNat 3194, Int.negSucc 3514
],
  [
    Int.negSucc 392479544779, Int.ofNat 303787292838, Int.ofNat 436250193881, Int.negSucc 479266567161, Int.ofNat 11114651518, Int.ofNat 231058763218, Int.negSucc 102815267353, Int.negSucc 54157140528,
    Int.ofNat 65023037671, Int.negSucc 13529802164, Int.negSucc 12466123763, Int.ofNat 10944967795, Int.negSucc 4445738640, Int.ofNat 1143021893, Int.negSucc 174799513, Int.ofNat 32612112,
    Int.ofNat 2052503, Int.negSucc 23472863, Int.negSucc 11329377, Int.ofNat 20383586, Int.ofNat 7226191, Int.negSucc 11299893, Int.negSucc 2989506, Int.ofNat 4660807,
    Int.ofNat 1143117, Int.negSucc 1704180, Int.negSucc 389875, Int.ofNat 655286, Int.ofNat 30844, Int.negSucc 240314, Int.ofNat 64252, Int.ofNat 71256,
    Int.negSucc 50816, Int.negSucc 7136, Int.ofNat 20848, Int.negSucc 10835, Int.ofNat 972, Int.ofNat 3556, Int.negSucc 3534, Int.ofNat 2226,
    Int.negSucc 1511, Int.ofNat 845, Int.ofNat 148, Int.negSucc 586, Int.ofNat 976, Int.negSucc 1437, Int.ofNat 1719, Int.negSucc 3009,
    Int.ofNat 4519, Int.negSucc 3477, Int.negSucc 2861, Int.ofNat 11839, Int.negSucc 12189, Int.negSucc 4096, Int.ofNat 30609, Int.negSucc 48854
],
  [
    Int.negSucc 211409746090, Int.ofNat 164339875631, Int.ofNat 234167509785, Int.negSucc 258766273726, Int.ofNat 6762404402, Int.ofNat 125148494784, Int.negSucc 56482839601, Int.negSucc 29092290925,
    Int.ofNat 35736203681, Int.negSucc 8017186118, Int.negSucc 6309161679, Int.ofNat 5771088622, Int.negSucc 2364164848, Int.ofNat 601540470, Int.negSucc 99355652, Int.ofNat 18942132,
    Int.ofNat 2983281, Int.negSucc 6598094, Int.negSucc 6360629, Int.ofNat 4307781, Int.ofNat 4469431, Int.negSucc 2182688, Int.negSucc 2259266, Int.ofNat 933225,
    Int.ofNat 992997, Int.negSucc 406416, Int.negSucc 399656, Int.ofNat 217507, Int.ofNat 124518, Int.negSucc 120979, Int.negSucc 10170, Int.ofNat 51359,
    Int.negSucc 18784, Int.negSucc 9069, Int.ofNat 11264, Int.negSucc 3988, Int.negSucc 819, Int.ofNat 1781, Int.negSucc 1112, Int.ofNat 420,
    Int.negSucc 109, Int.negSucc 34, Int.ofNat 124, Int.negSucc 134, Int.ofNat 155, Int.negSucc 133, Int.ofNat 115, Int.negSucc 350,
    Int.ofNat 907, Int.negSucc 1321, Int.ofNat 226, Int.ofNat 2733, Int.negSucc 4524, Int.ofNat 705, Int.ofNat 8715, Int.negSucc 16649
],
  [
    Int.ofNat 492847440869, Int.negSucc 381865699673, Int.negSucc 547365047273, Int.ofNat 602183272249, Int.negSucc 14382581434, Int.negSucc 290562539256, Int.ofNat 129744133417, Int.ofNat 67966305432,
    Int.negSucc 82061348594, Int.ofNat 17405979511, Int.ofNat 15422848850, Int.negSucc 13673287023, Int.ofNat 5565533746, Int.negSucc 1426963690, Int.ofNat 222531605, Int.negSucc 41948858,
    Int.negSucc 3807479, Int.ofNat 25972919, Int.ofNat 14564701, Int.negSucc 21644610, Int.negSucc 9588562, Int.ofNat 11884006, Int.ofNat 4257740, Int.negSucc 4951244,
    Int.negSucc 1716905, Int.ofNat 1870507, Int.ofNat 618314, Int.negSucc 760593, Int.negSucc 102599, Int.ofNat 302106, Int.negSucc 56538, Int.negSucc 97595,
    Int.ofNat 59737, Int.ofNat 11698, Int.negSucc 26260, Int.ofNat 12636, Int.negSucc 527, Int.negSucc 4331, Int.ofNat 3952, Int.negSucc 2340,
    Int.ofNat 1508, Int.negSucc 819, Int.negSucc 164, Int.ofNat 585, Int.negSucc 969, Int.ofNat 1408, Int.negSucc 1661, Int.ofNat 2976,
    Int.negSucc 4672, Int.ofNat 3991, Int.ofNat 2249, Int.negSucc 11920, Int.ofNat 13340, Int.ofNat 2931, Int.negSucc 31150, Int.ofNat 51211
],
  [
    Int.ofNat 612390681932, Int.negSucc 476039749733, Int.negSucc 678313148999, Int.ofNat 749554955911, Int.negSucc 19579177947, Int.negSucc 362506202746, Int.ofNat 163595907170, Int.ofNat 84276963146,
    Int.negSucc 103512126824, Int.ofNat 23217791473, Int.ofNat 18279233842, Int.negSucc 16718426062, Int.ofNat 6848233726, Int.negSucc 1742760890, Int.ofNat 287964653, Int.negSucc 54519497,
    Int.negSucc 8484512, Int.ofNat 18799618, Int.ofNat 18115889, Int.negSucc 12193026, Int.negSucc 12741644, Int.ofNat 6104121, Int.ofNat 6499586, Int.negSucc 2588030,
    Int.negSucc 2903931, Int.ofNat 1140170, Int.ofNat 1184269, Int.negSucc 624927, Int.negSucc 370558, Int.ofNat 351345, Int.ofNat 31089, Int.negSucc 149556,
    Int.ofNat 54590, Int.ofNat 26507, Int.negSucc 32790, Int.ofNat 11634, Int.ofNat 2285, Int.negSucc 5137, Int.ofNat 3261, Int.negSucc 1288,
    Int.ofNat 411, Int.negSucc 0, Int.negSucc 297, Int.ofNat 357, Int.negSucc 447, Int.ofNat 426, Int.negSucc 390, Int.ofNat 1110,
    Int.negSucc 2815, Int.ofNat 4128, Int.negSucc 987, Int.negSucc 7829, Int.ofNat 13421, Int.negSucc 2478, Int.negSucc 25270, Int.ofNat 48901
],
  [
    Int.negSucc 116823193816, Int.ofNat 89471529057, Int.ofNat 130972748177, Int.negSucc 141860393804, Int.ofNat 2259490725, Int.ofNat 67887564822, Int.negSucc 29151764523, Int.negSucc 16227122390,
    Int.ofNat 18409400056, Int.negSucc 3054500916, Int.negSucc 4251732916, Int.ofNat 3423863949, Int.negSucc 1364627634, Int.ofNat 358636201, Int.negSucc 44973349, Int.ofNat 8415753,
    Int.negSucc 1591668, Int.negSucc 15332417, Int.negSucc 3518310, Int.ofNat 15129785, Int.ofNat 1765432, Int.negSucc 8721877, Int.negSucc 202667, Int.ofNat 3609361,
    Int.negSucc 121605, Int.negSucc 1251787, Int.ofNat 141597, Int.ofNat 397398, Int.negSucc 142370, Int.negSucc 87490, Int.ofNat 82192, Int.ofNat 3823,
    Int.negSucc 27347, Int.ofNat 5362, Int.ofNat 6073, Int.negSucc 5716, Int.ofNat 2084, Int.ofNat 1199, Int.negSucc 2040, Int.ofNat 1629,
    Int.negSucc 1318, Int.ofNat 853, Int.negSucc 6, Int.negSucc 398, Int.ofNat 742, Int.negSucc 1216, Int.ofNat 1509, Int.negSucc 2428,
    Int.ofNat 3078, Int.negSucc 1429, Int.negSucc 3179, Int.ofNat 7577, Int.negSucc 5222, Int.negSucc 4951, Int.ofNat 16498, Int.negSucc 21989
],
  [
    Int.negSucc 588088214646, Int.ofNat 456863929301, Int.ofNat 651723223263, Int.negSucc 719559964589, Int.ofNat 18491782961, Int.ofNat 347833289794, Int.negSucc 156653572489, Int.negSucc 80962498349,
    Int.ofNat 99112636624, Int.negSucc 21998835265, Int.negSucc 17719196297, Int.ofNat 16105542534, Int.negSucc 6588869059, Int.ofNat 1679434599, Int.negSucc 274360665, Int.ofNat 51785943,
    Int.ofNat 7356004, Int.negSucc 20598694, Int.negSucc 17284003, Int.ofNat 14534915, Int.ofNat 11976363, Int.negSucc 7522114, Int.negSucc 5941417, Int.ofNat 3151211,
    Int.ofNat 2608537, Int.negSucc 1303570, Int.negSucc 1048559, Int.ofNat 651685, Int.ofNat 309260, Int.negSucc 339072, Int.negSucc 11693, Int.ofNat 137949,
    Int.negSucc 55646, Int.negSucc 23353, Int.ofNat 31427, Int.negSucc 11888, Int.negSucc 1683, Int.ofNat 5010, Int.negSucc 3459, Int.ofNat 1547,
    Int.negSucc 663, Int.ofNat 171, Int.ofNat 293, Int.negSucc 437, Int.ofNat 596, Int.negSucc 675, Int.ofNat 707, Int.negSucc 1594,
    Int.ofNat 3338, Int.negSucc 4157, Int.ofNat 61, Int.ofNat 9300, Int.negSucc 13924, Int.ofNat 938, Int.ofNat 28349, Int.negSucc 52267
]
]

private def cd_LHA_l3d_c4_fst_p1 : List (List Int) := [
  [
    Int.negSucc 18648220226, Int.ofNat 15686223144, Int.ofNat 19250179650, Int.negSucc 23811743090, Int.ofNat 1909893251, Int.ofNat 12133911472, Int.negSucc 6785496524, Int.negSucc 2430734514,
    Int.ofNat 4326681207, Int.negSucc 1918015909, Int.ofNat 117241742, Int.ofNat 302184456, Int.negSucc 156928515, Int.ofNat 30279723, Int.negSucc 17523370, Int.ofNat 3171668,
    Int.ofNat 2927867, Int.ofNat 9791138, Int.negSucc 283096, Int.negSucc 10842459, Int.ofNat 783196, Int.ofNat 6447708, Int.negSucc 991757, Int.negSucc 2686226,
    Int.ofNat 632525, Int.ofNat 902383, Int.negSucc 347132, Int.negSucc 239838, Int.ofNat 198834, Int.ofNat 11576, Int.negSucc 80107, Int.ofNat 25865,
    Int.ofNat 13937, Int.negSucc 10239, Int.ofNat 1133, Int.ofNat 2787, Int.negSucc 2339, Int.ofNat 7, Int.ofNat 1116, Int.negSucc 1160,
    Int.ofNat 1075, Int.negSucc 767, Int.ofNat 94, Int.ofNat 245, Int.negSucc 527, Int.ofNat 954, Int.negSucc 1214, Int.ofNat 1838,
    Int.negSucc 2011, Int.ofNat 339, Int.ofNat 2771, Int.negSucc 4404, Int.ofNat 1206, Int.ofNat 4463, Int.negSucc 7104, Int.ofNat 5642
],
  [
    Int.ofNat 752244845095, Int.negSucc 584297805590, Int.negSucc 833756808143, Int.ofNat 920344547820, Int.negSucc 23547095563, Int.negSucc 444855334700, Int.ofNat 200249912036, Int.ofNat 103575222053,
    Int.negSucc 126693411045, Int.ofNat 28049565301, Int.ofNat 22715527041, Int.negSucc 20616791628, Int.ofNat 8432020236, Int.negSucc 2149797464, Int.ofNat 350350758, Int.negSucc 66192252,
    Int.negSucc 9272086, Int.ofNat 27047942, Int.ofNat 22185352, Int.negSucc 19312079, Int.negSucc 15357149, Int.ofNat 10045393, Int.ofNat 7602160, Int.negSucc 4219855,
    Int.negSucc 3332825, Int.ofNat 1743124, Int.ofNat 1331771, Int.negSucc 859519, Int.negSucc 384109, Int.ofNat 438040, Int.ofNat 8621, Int.negSucc 175334,
    Int.ofNat 72761, Int.ofNat 29083, Int.negSucc 40240, Int.ofNat 15490, Int.ofNat 1938, Int.negSucc 6388, Int.ofNat 4503, Int.negSucc 2070,
    Int.ofNat 946, Int.negSucc 307, Int.negSucc 338, Int.ofNat 551, Int.negSucc 780, Int.ofNat 924, Int.negSucc 985, Int.ofNat 2150,
    Int.negSucc 4382, Int.ofNat 5359, Int.negSucc 83, Int.negSucc 11797, Int.ofNat 17571, Int.negSucc 1203, Int.negSucc 35429, Int.ofNat 65169
],
  [
    Int.ofNat 508011978053, Int.negSucc 396019312091, Int.negSucc 561369537768, Int.ofNat 622707149658, Int.negSucc 17476357429, Int.negSucc 301721347430, Int.ofNat 137383272322, Int.ofNat 69785424251,
    Int.negSucc 86962148381, Int.ofNat 20389927645, Int.ofNat 14535122632, Int.negSucc 13675822609, Int.ofNat 5632466219, Int.negSucc 1424754187, Int.ofNat 247128787, Int.negSucc 46287703,
    Int.negSucc 9335407, Int.ofNat 5743646, Int.ofNat 14462701, Int.ofNat 454902, Int.negSucc 10692603, Int.negSucc 1224208, Int.ofNat 6019176, Int.ofNat 509244,
    Int.negSucc 2891164, Int.ofNat 31742, Int.ofNat 1276129, Int.negSucc 263201, Int.negSucc 487364, Int.ofNat 267767, Int.ofNat 101768, Int.negSucc 144011,
    Int.ofNat 30255, Int.ofNat 31117, Int.negSucc 27385, Int.ofNat 6706, Int.ofNat 4013, Int.negSucc 4145, Int.ofNat 1614, Int.ofNat 3,
    Int.negSucc 626, Int.ofNat 681, Int.negSucc 319, Int.ofNat 67, Int.ofNat 106, Int.negSucc 506, Int.ofNat 766, Int.negSucc 721,
    Int.negSucc 573, Int.ofNat 3212, Int.negSucc 3365, Int.negSucc 2669, Int.ofNat 10343, Int.negSucc 6062, Int.negSucc 15491, Int.ofNat 37350
],
  [
    Int.negSucc 456890466531, Int.ofNat 354172181810, Int.ofNat 507249214138, Int.negSucc 558417567847, Int.ofNat 13514674502, Int.ofNat 269566073918, Int.negSucc 120571858143, Int.negSucc 62989481361,
    Int.ofNat 76258495552, Int.negSucc 16320879650, Int.negSucc 14194929294, Int.ofNat 12644356435, Int.negSucc 5152276025, Int.ofNat 1318858289, Int.negSucc 207540283, Int.ofNat 39690962,
    Int.ofNat 4268055, Int.negSucc 22740878, Int.negSucc 13977152, Int.ofNat 18459122, Int.ofNat 9365312, Int.negSucc 10119609, Int.negSucc 4276936, Int.ofNat 4277182,
    Int.ofNat 1734544, Int.negSucc 1656027, Int.negSucc 623031, Int.ofNat 690588, Int.ofNat 117413, Int.negSucc 282679, Int.ofNat 43890, Int.ofNat 93886,
    Int.negSucc 53979, Int.negSucc 11726, Int.ofNat 24306, Int.negSucc 11287, Int.ofNat 170, Int.ofNat 3939, Int.negSucc 3405, Int.ofNat 1917,
    Int.negSucc 1170, Int.ofNat 607, Int.ofNat 158, Int.negSucc 471, Int.ofNat 761, Int.negSucc 1086, Int.ofNat 1264, Int.negSucc 2297,
    Int.ofNat 3687, Int.negSucc 3294, Int.negSucc 1530, Int.ofNat 9311, Int.negSucc 10814, Int.negSucc 1726, Int.ofNat 23986, Int.negSucc 39836
],
  [
    Int.negSucc 787702618252, Int.ofNat 613258136448, Int.ofNat 871387320342, Int.negSucc 964914154524, Int.ofNat 26220780671, Int.ofNat 467151189578, Int.negSucc 211856179976, Int.negSucc 108297218793,
    Int.ofNat 134074817345, Int.negSucc 30822455674, Int.negSucc 22979114147, Int.ofNat 21340892377, Int.negSucc 8767894688, Int.ofNat 2223620856, Int.negSucc 377357380, Int.ofNat 71314155,
    Int.ofNat 13030858, Int.negSucc 15937019, Int.negSucc 23081702, Int.ofNat 6756869, Int.ofNat 16704819, Int.negSucc 2566567, Int.negSucc 9001708, Int.ofNat 1127561,
    Int.ofNat 4177803, Int.negSucc 723792, Int.negSucc 1775154, Int.ofNat 600380, Int.ofNat 626472, Int.negSucc 435086, Int.negSucc 102637, Int.ofNat 209419,
    Int.negSucc 57999, Int.negSucc 41554, Int.ofNat 42310, Int.negSucc 12498, Int.negSucc 4716, Int.ofNat 6479, Int.negSucc 3232, Int.ofNat 713,
    Int.ofNat 319, Int.negSucc 590, Int.ofNat 437, Int.negSucc 246, Int.ofNat 141, Int.ofNat 216, Int.negSucc 467, Int.ofNat 54,
    Int.ofNat 1963, Int.negSucc 4966, Int.ofNat 3520, Int.ofNat 6269, Int.negSucc 15912, Int.ofNat 6782, Int.ofNat 25892, Int.negSucc 56708
],
  [
    Int.ofNat 94821754004, Int.negSucc 73228630779, Int.negSucc 105605717093, Int.ofNat 115679387997, Int.negSucc 2500473857, Int.negSucc 55715467509, Int.ofNat 24626534344, Int.ofNat 13103846288,
    Int.negSucc 15564178401, Int.ofNat 3114465978, Int.ofNat 3097752155, Int.negSucc 2670832343, Int.ofNat 1081253747, Int.negSucc 278582995, Int.ofNat 41035080, Int.negSucc 8202145,
    Int.negSucc 455082, Int.ofNat 7208330, Int.ofNat 3236676, Int.negSucc 6443549, Int.negSucc 2071329, Int.ofNat 3675958, Int.ofNat 810626, Int.negSucc 1575722,
    Int.negSucc 261881, Int.ofNat 589682, Int.ofNat 57152, Int.negSucc 213967, Int.ofNat 22032, Int.ofNat 66389, Int.negSucc 28818, Int.negSucc 14659,
    Int.ofNat 15160, Int.ofNat 18, Int.negSucc 4968, Int.ofNat 3066, Int.negSucc 550, Int.negSucc 828, Int.ofNat 942, Int.negSucc 628,
    Int.ofNat 448, Int.negSucc 271, Int.negSucc 17, Int.ofNat 144, Int.negSucc 255, Int.ofNat 406, Int.negSucc 491, Int.ofNat 806,
    Int.negSucc 1067, Int.ofNat 598, Int.ofNat 910, Int.negSucc 2511, Int.ofNat 1965, Int.ofNat 1248, Int.negSucc 5036, Int.ofNat 6753
],
  [
    Int.ofNat 546393872979, Int.negSucc 423478165049, Int.negSucc 606675326389, Int.ofNat 667685211752, Int.negSucc 16082619690, Int.negSucc 322204507211, Int.ofNat 143992731750, Int.ofNat 75336965659,
    Int.negSucc 91083286568, Int.ofNat 19410502231, Int.ofNat 17035365979, Int.negSucc 15139378535, Int.ofNat 6164788044, Int.negSucc 1580315735, Int.ofNat 247646271, Int.negSucc 46118152,
    Int.negSucc 4176360, Int.ofNat 27550586, Int.ofNat 15643755, Int.negSucc 22788446, Int.negSucc 10292180, Int.ofNat 12407745, Int.ofNat 4619858, Int.negSucc 5115357,
    Int.negSucc 1913463, Int.ofNat 1925225, Int.ofNat 718926, Int.negSucc 797745, Int.negSucc 138695, Int.ofNat 328243, Int.negSucc 52003, Int.negSucc 110262,
    Int.ofNat 64010, Int.ofNat 14357, Int.negSucc 29209, Int.ofNat 13688, Int.negSucc 367, Int.negSucc 4825, Int.ofNat 4334, Int.negSucc 2552,
    Int.ofNat 1639, Int.negSucc 886, Int.negSucc 182, Int.ofNat 643, Int.negSucc 1067, Int.ofNat 1534, Int.negSucc 1809, Int.ofNat 3283,
    Int.negSucc 5279, Int.ofNat 4714, Int.ofNat 2269, Int.negSucc 13575, Int.ofNat 15744, Int.ofNat 2994, Int.negSucc 36725, Int.ofNat 61450
],
  [
    Int.ofNat 710092582075, Int.negSucc 555622382044, Int.negSucc 782272660338, Int.ofNat 872220559254, Int.negSucc 26719116973, Int.negSucc 423781086384, Int.ofNat 195293854261, Int.ofNat 97302290047,
    Int.negSucc 123649408433, Int.ofNat 30649278823, Int.ofNat 19121101345, Int.negSucc 18748670283, Int.ofNat 7783528041, Int.negSucc 1949511056, Int.ofNat 360385228, Int.negSucc 69369231,
    Int.negSucc 18839344, Int.negSucc 9127600, Int.ofNat 21533315, Int.ofNat 19678244, Int.negSucc 17009803, Int.negSucc 12760157, Int.ofNat 10397378, Int.ofNat 5126943,
    Int.negSucc 5097155, Int.negSucc 1388060, Int.ofNat 2291430, Int.ofNat 19984, Int.negSucc 979661, Int.ofNat 347805, Int.ofNat 270585, Int.negSucc 237919,
    Int.ofNat 16785, Int.ofNat 58392, Int.negSucc 38090, Int.ofNat 3805, Int.ofNat 9710, Int.negSucc 5443, Int.negSucc 136, Int.ofNat 2415,
    Int.negSucc 3115, Int.ofNat 2571, Int.negSucc 693, Int.negSucc 380, Int.ofNat 1233, Int.negSucc 2656, Int.ofNat 3552, Int.negSucc 4909,
    Int.ofNat 4011, Int.ofNat 2325, Int.negSucc 9283, Int.ofNat 6792, Int.ofNat 7898, Int.negSucc 16223, Int.ofNat 1174, Int.ofNat 22654
]
]

private def cd_LHA_l3d_c4_fst_p2 : List (List Int) := [
  [
    Int.negSucc 1296192239505, Int.ofNat 1010221898941, Int.ofNat 1432737692456, Int.negSucc 1588946569765, Int.ofNat 44359030615, Int.ofNat 770066724414, Int.negSucc 350589209618, Int.negSucc 178061542629,
    Int.ofNat 221827869349, Int.negSucc 51930485201, Int.negSucc 37137812177, Int.ofNat 34909670452, Int.negSucc 14382028421, Int.ofNat 3632014216, Int.negSucc 628022078, Int.ofNat 124365679,
    Int.ofNat 27002595, Int.negSucc 19388573, Int.negSucc 42682313, Int.ofNat 2418174, Int.ofNat 31631944, Int.ofNat 316049, Int.negSucc 17153617, Int.ofNat 483518,
    Int.ofNat 7633137, Int.negSucc 892638, Int.negSucc 3093339, Int.ofNat 921968, Int.ofNat 1119540, Int.negSucc 727345, Int.negSucc 214598, Int.ofNat 362087,
    Int.negSucc 85470, Int.negSucc 72754, Int.ofNat 68502, Int.negSucc 17382, Int.negSucc 10287, Int.ofNat 10303, Int.negSucc 3454, Int.negSucc 820,
    Int.ofNat 2500, Int.negSucc 2495, Int.ofNat 1106, Int.negSucc 123, Int.negSucc 631, Int.ofNat 1964, Int.negSucc 2836, Int.ofNat 3555,
    Int.negSucc 1880, Int.negSucc 3943, Int.ofNat 7511, Int.negSucc 254, Int.negSucc 14600, Int.ofNat 15091, Int.ofNat 11431, Int.negSucc 41199
],
  [
    Int.negSucc 222857289479, Int.ofNat 171644811112, Int.ofNat 248557636608, Int.negSucc 271087813346, Int.ofNat 5308179479, Int.ofNat 129982951383, Int.negSucc 56646027519, Int.negSucc 30913400724,
    Int.ofNat 35933595507, Int.negSucc 6689680072, Int.negSucc 7635424856, Int.ofNat 6388097271, Int.negSucc 2558356315, Int.ofNat 673542923, Int.negSucc 95554563, Int.ofNat 8678075,
    Int.negSucc 5230475, Int.negSucc 15082311, Int.ofNat 1114364, Int.ofNat 15265854, Int.negSucc 1810980, Int.negSucc 7547960, Int.ofNat 888287, Int.ofNat 2377378,
    Int.ofNat 246701, Int.negSucc 723901, Int.negSucc 352225, Int.ofNat 332664, Int.ofNat 58123, Int.negSucc 127411, Int.ofNat 49902, Int.ofNat 34585,
    Int.negSucc 36830, Int.negSucc 3891, Int.ofNat 14406, Int.negSucc 9363, Int.ofNat 3357, Int.ofNat 2148, Int.negSucc 3960, Int.ofNat 3618,
    Int.negSucc 3438, Int.ofNat 2726, Int.negSucc 844, Int.negSucc 282, Int.ofNat 1290, Int.negSucc 2564, Int.ofNat 3280, Int.negSucc 5630,
    Int.ofNat 8893, Int.negSucc 8795, Int.ofNat 174, Int.ofNat 15615, Int.negSucc 21097, Int.negSucc 1495, Int.ofNat 47477, Int.negSucc 84998
],
  [
    Int.negSucc 523404168651, Int.ofNat 409662623609, Int.ofNat 576599537161, Int.negSucc 643312563018, Int.ofNat 19954616644, Int.ofNat 312759579870, Int.negSucc 144505432057, Int.negSucc 71588385859,
    Int.ofNat 91325033328, Int.negSucc 22784374393, Int.negSucc 13977749430, Int.ofNat 13778159772, Int.negSucc 5737040524, Int.ofNat 1428180119, Int.negSucc 261919434, Int.ofNat 60801488,
    Int.ofNat 18446490, Int.negSucc 916779, Int.negSucc 24349775, Int.negSucc 7823662, Int.ofNat 18316232, Int.ofNat 4140111, Int.negSucc 9164641, Int.negSucc 883706,
    Int.ofNat 3209769, Int.ofNat 41421, Int.negSucc 1053921, Int.ofNat 142818, Int.ofNat 477231, Int.negSucc 243556, Int.negSucc 156870, Int.ofNat 157369,
    Int.negSucc 8992, Int.negSucc 36752, Int.ofNat 24048, Int.negSucc 726, Int.negSucc 9398, Int.ofNat 4479, Int.ofNat 1255, Int.negSucc 3673,
    Int.ofNat 4789, Int.negSucc 4468, Int.ofNat 2065, Int.negSucc 430, Int.negSucc 987, Int.ofNat 3088, Int.negSucc 4215, Int.ofNat 6371,
    Int.negSucc 8182, Int.ofNat 6284, Int.negSucc 943, Int.negSucc 4856, Int.ofNat 4306, Int.ofNat 2051, Int.negSucc 8271, Int.ofNat 11569
],
  [
    Int.ofNat 1234230514863, Int.negSucc 960828755434, Int.negSucc 1365564387517, Int.ofNat 1512177194734, Int.negSucc 41235756321, Int.negSucc 732096522882, Int.ofNat 332235823783, Int.ofNat 169496088558,
    Int.negSucc 210010558866, Int.ofNat 48258930294, Int.ofNat 36010105053, Int.negSucc 33429684738, Int.ofNat 13749243226, Int.negSucc 3479261228, Int.ofNat 583137836, Int.negSucc 123958003,
    Int.negSucc 25266095, Int.ofNat 39160499, Int.ofNat 47259648, Int.negSucc 24225009, Int.negSucc 33207058, Int.ofNat 13946834, Int.ofNat 15165658, Int.negSucc 6710121,
    Int.negSucc 5154139, Int.ofNat 2653173, Int.ofNat 1635763, Int.negSucc 1134476, Int.negSucc 560700, Int.ofNat 633488, Int.ofNat 87858, Int.negSucc 291509,
    Int.ofNat 84374, Int.ofNat 55176, Int.negSucc 59979, Int.ofNat 16796, Int.ofNat 10560, Int.negSucc 11263, Int.ofNat 3933, Int.ofNat 1247,
    Int.negSucc 3926, Int.ofNat 4727, Int.negSucc 3251, Int.ofNat 1808, Int.negSucc 557, Int.negSucc 1514, Int.ofNat 2497, Int.negSucc 3069,
    Int.ofNat 3072, Int.negSucc 3324, Int.ofNat 8820, Int.negSucc 17200, Int.ofNat 16110, Int.ofNat 8706, Int.negSucc 51397, Int.ofNat 81273
],
  [
    Int.ofNat 214930259882, Int.negSucc 167296210821, Int.negSucc 237808496075, Int.ofNat 263150698956, Int.negSucc 6788366167, Int.negSucc 127731327253, Int.ofNat 57704223283, Int.ofNat 29826404462,
    Int.negSucc 36770814035, Int.ofNat 8501773777, Int.ofNat 6240602880, Int.negSucc 5829488322, Int.ofNat 2383426441, Int.negSucc 606460984, Int.ofNat 112973082, Int.negSucc 9853313,
    Int.negSucc 992579, Int.negSucc 11983926, Int.negSucc 2520320, Int.ofNat 15365931, Int.ofNat 9613, Int.negSucc 11333483, Int.ofNat 3439369, Int.ofNat 5081135,
    Int.negSucc 3670386, Int.negSucc 1106892, Int.ofNat 2033007, Int.negSucc 180680, Int.negSucc 661513, Int.ofNat 249319, Int.ofNat 86995, Int.negSucc 108005,
    Int.ofNat 34894, Int.ofNat 18487, Int.negSucc 19209, Int.ofNat 7558, Int.negSucc 3120, Int.ofNat 309, Int.ofNat 1505, Int.negSucc 2481,
    Int.ofNat 3689, Int.negSucc 4429, Int.ofNat 3341, Int.negSucc 2184, Int.ofNat 1040, Int.ofNat 653, Int.negSucc 1153, Int.ofNat 1866,
    Int.negSucc 4918, Int.ofNat 12197, Int.negSucc 21505, Int.ofNat 19810, Int.ofNat 1182, Int.negSucc 31128, Int.ofNat 49105, Int.negSucc 48650
],
  [
    Int.ofNat 156723837423, Int.negSucc 123515227536, Int.negSucc 171426832048, Int.ofNat 192997022318, Int.negSucc 7263240668, Int.negSucc 93432684953, Int.ofNat 44007634325, Int.ofNat 21063281245,
    Int.negSucc 27681465721, Int.ofNat 7340259185, Int.ofNat 3874442008, Int.negSucc 4012579663, Int.ofNat 1691040422, Int.negSucc 424001910, Int.ofNat 74448203, Int.negSucc 19996199,
    Int.negSucc 4557436, Int.ofNat 7366822, Int.ofNat 8235829, Int.negSucc 7190061, Int.negSucc 4091480, Int.ofNat 5429780, Int.negSucc 827504, Int.negSucc 1991442,
    Int.ofNat 2082520, Int.negSucc 158232, Int.negSucc 1062470, Int.ofNat 464534, Int.ofNat 146866, Int.negSucc 151651, Int.ofNat 80918, Int.negSucc 6240,
    Int.negSucc 37773, Int.ofNat 16876, Int.negSucc 701, Int.negSucc 6125, Int.ofNat 8617, Int.negSucc 4056, Int.negSucc 531, Int.ofNat 2905,
    Int.negSucc 4739, Int.ofNat 5663, Int.negSucc 4115, Int.ofNat 2651, Int.negSucc 1267, Int.negSucc 1072, Int.ofNat 1834, Int.negSucc 2122,
    Int.ofNat 3068, Int.negSucc 7763, Int.ofNat 20780, Int.negSucc 31964, Int.ofNat 19849, Int.ofNat 30190, Int.negSucc 101318, Int.ofNat 149757
],
  [
    Int.negSucc 1845412109024, Int.ofNat 1436555897803, Int.ofNat 2041404725563, Int.negSucc 2260030478240, Int.ofNat 61633792016, Int.ofNat 1093106278115, Int.negSucc 495414869046, Int.negSucc 253427475162,
    Int.ofNat 313356478781, Int.negSucc 71632748631, Int.negSucc 54130751990, Int.ofNat 50068017292, Int.negSucc 20559825510, Int.ofNat 5227689746, Int.negSucc 871379162, Int.ofNat 167005368,
    Int.ofNat 26545078, Int.negSucc 54862496, Int.negSucc 54823020, Int.ofNat 37039226, Int.ofNat 36752657, Int.negSucc 19650748, Int.negSucc 16122154, Int.ofNat 7675347,
    Int.ofNat 5809816, Int.negSucc 2356006, Int.negSucc 2322983, Int.ofNat 1060564, Int.ofNat 972606, Int.negSucc 783589, Int.negSucc 206687, Int.ofNat 424543,
    Int.negSucc 104567, Int.negSucc 95511, Int.ofNat 91812, Int.negSucc 25148, Int.negSucc 15386, Int.ofNat 18408, Int.negSucc 8638, Int.ofNat 878,
    Int.ofNat 3329, Int.negSucc 5437, Int.ofNat 4850, Int.negSucc 3670, Int.ofNat 2650, Int.negSucc 327, Int.negSucc 467, Int.negSucc 1610,
    Int.ofNat 6263, Int.negSucc 5885, Int.negSucc 17370, Int.ofNat 57501, Int.negSucc 63812, Int.negSucc 22994, Int.ofNat 187922, Int.negSucc 317636
],
  [
    Int.ofNat 1478689704838, Int.negSucc 1148079538164, Int.negSucc 1639233743772, Int.ofNat 1808336522368, Int.negSucc 46087109390, Int.negSucc 872963697552, Int.ofNat 392290934979, Int.ofNat 203398970996,
    Int.negSucc 248056901166, Int.ofNat 54292785517, Int.ofNat 45100718914, Int.negSucc 40647774992, Int.ofNat 16604584255, Int.negSucc 4248815212, Int.ofNat 675817577, Int.negSucc 128445790,
    Int.negSucc 13487925, Int.ofNat 70177262, Int.ofNat 43267461, Int.negSucc 58520030, Int.negSucc 27285623, Int.ofNat 32692450, Int.ofNat 10225401, Int.negSucc 13037066,
    Int.negSucc 3016113, Int.ofNat 4123719, Int.ofNat 1018575, Int.negSucc 1436661, Int.negSucc 305785, Int.ofNat 663406, Int.negSucc 27862, Int.negSucc 283825,
    Int.ofNat 120299, Int.ofNat 53883, Int.negSucc 73209, Int.ofNat 27937, Int.ofNat 6706, Int.negSucc 15347, Int.ofNat 10242, Int.negSucc 3932,
    Int.ofNat 214, Int.ofNat 2397, Int.negSucc 3776, Int.ofNat 3753, Int.negSucc 3703, Int.ofNat 2939, Int.negSucc 3006, Int.ofNat 6576,
    Int.negSucc 11267, Int.ofNat 6657, Int.ofNat 21869, Int.negSucc 61641, Int.ofNat 59321, Int.ofNat 31374, Int.negSucc 183370, Int.ofNat 294299
]
]

private def cd_LHA_l3d_c4_fst_p3 : List (List Int) := [
  [
    Int.negSucc 19840698103, Int.ofNat 12555854044, Int.ofNat 25031316128, Int.negSucc 21318665049, Int.negSucc 2279416044, Int.ofNat 7860980899, Int.negSucc 91938450, Int.negSucc 2872917146,
    Int.negSucc 41673038, Int.ofNat 2576652995, Int.negSucc 2428640550, Int.ofNat 1092241790, Int.negSucc 352410298, Int.ofNat 129474484, Int.ofNat 18462144, Int.negSucc 8827481,
    Int.negSucc 12538848, Int.negSucc 33315983, Int.ofNat 4467121, Int.ofNat 38956488, Int.negSucc 6868935, Int.negSucc 22997698, Int.ofNat 7054866, Int.ofNat 8490024,
    Int.negSucc 4220477, Int.negSucc 1960163, Int.ofNat 1800619, Int.ofNat 168464, Int.negSucc 658075, Int.ofNat 138502, Int.ofNat 172004, Int.negSucc 87301,
    Int.negSucc 11023, Int.ofNat 16919, Int.negSucc 2709, Int.negSucc 5202, Int.ofNat 2769, Int.ofNat 3004, Int.negSucc 4592, Int.ofNat 3397,
    Int.negSucc 1987, Int.ofNat 23, Int.ofNat 2050, Int.negSucc 2786, Int.ofNat 3320, Int.negSucc 3730, Int.ofNat 4466, Int.negSucc 7757,
    Int.ofNat 10083, Int.negSucc 2024, Int.negSucc 22899, Int.ofNat 48284, Int.negSucc 35020, Int.negSucc 36647, Int.ofNat 136341, Int.negSucc 201896
],
  [
    Int.ofNat 592982749880, Int.negSucc 459848019940, Int.negSucc 657680813481, Int.ofNat 724042373738, Int.negSucc 17893490808, Int.negSucc 348506079913, Int.ofNat 155560551296, Int.ofNat 81636688144,
    Int.negSucc 98510365425, Int.ofNat 20880093382, Int.ofNat 18581924160, Int.negSucc 16450234839, Int.ofNat 6681585362, Int.negSucc 1732284457, Int.ofNat 267442595, Int.negSucc 36858816,
    Int.ofNat 4133667, Int.ofNat 28965792, Int.ofNat 5332874, Int.negSucc 27931474, Int.negSucc 1028321, Int.ofNat 14413112, Int.negSucc 1019829, Int.negSucc 4382675,
    Int.ofNat 291623, Int.ofNat 794384, Int.ofNat 264822, Int.negSucc 217097, Int.negSucc 167345, Int.ofNat 161312, Int.ofNat 13998, Int.negSucc 99047,
    Int.ofNat 39853, Int.ofNat 27592, Int.negSucc 31260, Int.ofNat 12762, Int.ofNat 1211, Int.negSucc 7268, Int.ofNat 6685, Int.negSucc 4222,
    Int.ofNat 2609, Int.negSucc 797, Int.negSucc 1295, Int.ofNat 2212, Int.negSucc 2999, Int.ofNat 3535, Int.negSucc 4198, Int.ofNat 8096,
    Int.negSucc 13634, Int.ofNat 11422, Int.ofNat 11975, Int.negSucc 49042, Int.ofNat 53620, Int.ofNat 20315, Int.negSucc 155974, Int.ofNat 262492
],
  [
    Int.negSucc 160822371752, Int.ofNat 123945863786, Int.ofNat 178960366867, Int.negSucc 195080780928, Int.ofNat 3986683754, Int.ofNat 92848527870, Int.negSucc 40155515981, Int.negSucc 22266943073,
    Int.ofNat 25590167805, Int.negSucc 4585842922, Int.negSucc 5640645468, Int.ofNat 4645501174, Int.negSucc 1843102748, Int.ofNat 501204619, Int.negSucc 68564257, Int.negSucc 5242140,
    Int.negSucc 10953708, Int.negSucc 8815554, Int.ofNat 10856867, Int.ofNat 12031647, Int.negSucc 9675158, Int.negSucc 5066126, Int.ofNat 5142093, Int.ofNat 319818,
    Int.negSucc 1303284, Int.ofNat 556213, Int.negSucc 56624, Int.negSucc 224048, Int.ofNat 107267, Int.ofNat 34769, Int.negSucc 18277, Int.ofNat 14628,
    Int.negSucc 8369, Int.negSucc 12033, Int.ofNat 11149, Int.negSucc 6064, Int.ofNat 2049, Int.ofNat 2803, Int.negSucc 4563, Int.ofNat 4151,
    Int.negSucc 3753, Int.ofNat 2574, Int.negSucc 282, Int.negSucc 1051, Int.ofNat 2221, Int.negSucc 3459, Int.ofNat 4358, Int.negSucc 7940,
    Int.ofNat 13227, Int.negSucc 12718, Int.negSucc 4388, Int.ofNat 34592, Int.negSucc 42577, Int.negSucc 10214, Int.ofNat 114847, Int.negSucc 201028
],
  [
    Int.negSucc 1865141757672, Int.ofNat 1450584840293, Int.ofNat 2065512978822, Int.negSucc 2284439839358, Int.ofNat 60533017653, Int.ofNat 1106027856715, Int.negSucc 500593941374, Int.negSucc 256477578924,
    Int.ofNat 316443907785, Int.negSucc 71835037967, Int.negSucc 55041017853, Int.ofNat 50721939744, Int.negSucc 20831960569, Int.ofNat 5270717372, Int.negSucc 877517403, Int.ofNat 189405193,
    Int.ofNat 39510774, Int.negSucc 63055870, Int.negSucc 74752434, Int.ofNat 38471428, Int.ofNat 53839064, Int.negSucc 21914931, Int.negSucc 26184159, Int.ofNat 11265583,
    Int.ofNat 9796512, Int.negSucc 5168018, Int.negSucc 3159666, Int.ofNat 2379705, Int.ofNat 864936, Int.negSucc 1156603, Int.negSucc 35369, Int.ofNat 453922,
    Int.negSucc 170003, Int.negSucc 69645, Int.ofNat 94214, Int.negSucc 31744, Int.negSucc 10668, Int.ofNat 15014, Int.negSucc 6278, Int.negSucc 498,
    Int.ofNat 3615, Int.negSucc 4189, Int.ofNat 2606, Int.negSucc 1070, Int.negSucc 197, Int.ofNat 2100, Int.negSucc 3284, Int.ofNat 4600,
    Int.negSucc 5282, Int.ofNat 3471, Int.negSucc 1165, Int.ofNat 385, Int.negSucc 2542, Int.ofNat 5799, Int.negSucc 9564, Int.ofNat 16838
],
  [
    Int.ofNat 585946989066, Int.negSucc 453796368231, Int.negSucc 651332925207, Int.ofNat 716517235991, Int.negSucc 17127861086, Int.negSucc 346048329511, Int.ofNat 154882391703, Int.ofNat 80591349267,
    Int.negSucc 97583297304, Int.ofNat 20700354572, Int.ofNat 18315313986, Int.negSucc 16239099877, Int.ofNat 6635769864, Int.negSucc 1683762987, Int.ofNat 253890145, Int.negSucc 71369832,
    Int.negSucc 14305051, Int.ofNat 50651379, Int.ofNat 36729554, Int.negSucc 43233681, Int.negSucc 24722522, Int.ofNat 27360005, Int.ofNat 8731679, Int.negSucc 13077958,
    Int.negSucc 1017679, Int.ofNat 4781235, Int.negSucc 636773, Int.negSucc 1411032, Int.ofNat 459181, Int.ofNat 365945, Int.negSucc 193476, Int.negSucc 73583,
    Int.ofNat 73308, Int.negSucc 4163, Int.negSucc 22788, Int.ofNat 12039, Int.ofNat 3065, Int.negSucc 5911, Int.ofNat 2438, Int.ofNat 961,
    Int.negSucc 3163, Int.ofNat 4130, Int.negSucc 3281, Int.ofNat 2074, Int.negSucc 934, Int.negSucc 606, Int.ofNat 1239, Int.negSucc 2180,
    Int.ofNat 5718, Int.negSucc 12699, Int.ofNat 18695, Int.negSucc 11559, Int.negSucc 9656, Int.ofNat 23527, Int.negSucc 8860, Int.negSucc 21859
],
  [
    Int.ofNat 244263119271, Int.negSucc 190471413401, Int.negSucc 269909367399, Int.ofNat 299442476590, Int.negSucc 8063065497, Int.negSucc 145664173539, Int.ofNat 66233988937, Int.ofNat 33879551091,
    Int.negSucc 42209639706, Int.ofNat 10071617788, Int.ofNat 6866324542, Int.negSucc 6557355344, Int.ofNat 2693126473, Int.negSucc 679886193, Int.ofNat 131695177, Int.negSucc 12943368,
    Int.negSucc 2944011, Int.negSucc 17389726, Int.negSucc 1843571, Int.ofNat 22043260, Int.negSucc 1192333, Int.negSucc 15542018, Int.ofNat 4938456, Int.ofNat 6705572,
    Int.negSucc 4728438, Int.negSucc 1443620, Int.ofNat 2529632, Int.negSucc 203788, Int.negSucc 827251, Int.ofNat 305098, Int.ofNat 117447, Int.negSucc 133909,
    Int.ofNat 39065, Int.ofNat 22783, Int.negSucc 22211, Int.ofNat 8006, Int.negSucc 3188, Int.ofNat 725, Int.ofNat 1105, Int.negSucc 2347,
    Int.ofNat 3886, Int.negSucc 4981, Int.ofNat 4033, Int.negSucc 2833, Int.ofNat 1619, Int.ofNat 232, Int.negSucc 695, Int.ofNat 1041,
    Int.negSucc 4116, Int.ofNat 13340, Int.negSucc 27238, Int.ofNat 28999, Int.negSucc 3777, Int.negSucc 39948, Int.ofNat 74658, Int.negSucc 84000
],
  [
    Int.ofNat 1853492056266, Int.negSucc 1441594695768, Int.negSucc 2051783268587, Int.ofNat 2268825681307, Int.negSucc 60559080354, Int.negSucc 1096594850274, Int.ofNat 495593056798, Int.ofNat 254652136032,
    Int.negSucc 313425083091, Int.ofNat 70624311408, Int.ofNat 55101106613, Int.negSucc 50510536145, Int.ofNat 20705055823, Int.negSucc 5276576094, Int.ofNat 864982479, Int.negSucc 165618288,
    Int.negSucc 23207901, Int.ofNat 67285072, Int.ofNat 54936479, Int.negSucc 50724501, Int.negSucc 35909857, Int.ofNat 27782695, Int.ofNat 14736264, Int.negSucc 10950001,
    Int.negSucc 4863509, Int.ofNat 3348272, Int.ofNat 1844896, Int.negSucc 1284135, Int.negSucc 742696, Int.ofNat 784435, Int.ofNat 124780, Int.negSucc 398136,
    Int.ofNat 117792, Int.ofNat 86375, Int.negSucc 91491, Int.ofNat 28151, Int.ofNat 13471, Int.negSucc 18974, Int.ofNat 10112, Int.negSucc 2137,
    Int.negSucc 2368, Int.ofNat 4974, Int.negSucc 5121, Int.ofNat 4254, Int.negSucc 3481, Int.ofNat 1483, Int.negSucc 955, Int.ofNat 3897,
    Int.negSucc 8935, Int.ofNat 6208, Int.ofNat 22674, Int.negSucc 67292, Int.ofNat 69291, Int.ofNat 31374, Int.negSucc 211449, Int.ofNat 348569
],
  [
    Int.negSucc 942087762581, Int.ofNat 730297889632, Int.ofNat 1045430894370, Int.negSucc 1150583680323, Int.ofNat 28240499998, Int.ofNat 554034887495, Int.negSucc 247375085317, Int.negSucc 129614970696,
    Int.ofNat 156432080086, Int.negSucc 33066997910, Int.negSucc 29572345304, Int.ofNat 26145963771, Int.negSucc 10632203291, Int.ofNat 2745538719, Int.negSucc 418375613, Int.ofNat 71651180,
    Int.negSucc 480260, Int.negSucc 57886181, Int.negSucc 20441157, Int.ofNat 54575614, Int.ofNat 10065784, Int.negSucc 30600180, Int.negSucc 1052353, Int.ofNat 11277381,
    Int.negSucc 761106, Int.negSucc 2906765, Int.ofNat 281494, Int.ofNat 730378, Int.negSucc 68647, Int.negSucc 287969, Int.ofNat 63440, Int.ofNat 134956,
    Int.negSucc 70152, Int.negSucc 31529, Int.ofNat 45184, Int.negSucc 19297, Int.negSucc 3443, Int.ofNat 11705, Int.negSucc 9283, Int.ofNat 4641,
    Int.negSucc 1498, Int.negSucc 1363, Int.ofNat 3559, Int.negSucc 4083, Int.ofNat 4466, Int.negSucc 4254, Int.ofNat 4787, Int.negSucc 9407,
    Int.ofNat 14809, Int.negSucc 8016, Int.negSucc 26668, Int.ofNat 72519, Int.negSucc 66885, Int.negSucc 41265, Int.ofNat 218311, Int.negSucc 347731
]
]

private def cd_LHA_l3d_c4_fst_p4 : List (List Int) := [
  [
    Int.negSucc 1324231212421, Int.ofNat 1031099497732, Int.ofNat 1465531247711, Int.negSucc 1623735121866, Int.ofNat 43967893047, Int.ofNat 788072199876, Int.negSucc 358420730997, Int.negSucc 182203514884,
    Int.ofNat 226624606567, Int.negSucc 52783032806, Int.negSucc 38108743355, Int.ofNat 35731995907, Int.negSucc 14730316110, Int.ofNat 3694354899, Int.negSucc 640701148, Int.ofNat 145874766,
    Int.ofNat 39592946, Int.negSucc 24266912, Int.negSucc 60934998, Int.ofNat 758739, Int.ofNat 47472601, Int.ofNat 70640, Int.negSucc 26707662, Int.ofNat 3003391,
    Int.ofNat 11541787, Int.negSucc 3229870, Int.negSucc 3999832, Int.ofNat 2081364, Int.ofNat 1085819, Int.negSucc 1073836, Int.negSucc 78469, Int.ofNat 398031,
    Int.negSucc 143249, Int.negSucc 51905, Int.ofNat 71497, Int.negSucc 22999, Int.negSucc 6405, Int.ofNat 7176, Int.negSucc 1072, Int.negSucc 2279,
    Int.ofNat 2902, Int.negSucc 1396, Int.negSucc 1029, Int.ofNat 2383, Int.negSucc 3397, Int.ofNat 4393, Int.negSucc 5668, Int.ofNat 9624,
    Int.negSucc 12795, Int.ofNat 4363, Int.ofNat 23652, Int.negSucc 54265, Int.ofNat 41869, Int.ofNat 43455, Int.negSucc 172867, Int.ofNat 268450
],
  [
    Int.ofNat 758205867966, Int.negSucc 586393360471, Int.negSucc 844284654516, Int.ofNat 927380392446, Int.negSucc 20825244279, Int.negSucc 449005811023, Int.ofNat 200508451638, Int.ofNat 104706029549,
    Int.negSucc 126379681385, Int.ofNat 26615867701, Int.ofNat 23822571800, Int.negSucc 21073946441, Int.ofNat 8610483913, Int.negSucc 2166206013, Int.ofNat 334600523, Int.negSucc 100468018,
    Int.negSucc 26129145, Int.ofNat 57911509, Int.ofNat 55048446, Int.negSucc 42868641, Int.negSucc 40736068, Int.ofNat 27379479, Int.ofNat 19185848, Int.negSucc 15210113,
    Int.negSucc 6003495, Int.ofNat 7121680, Int.ofNat 903481, Int.negSucc 2737785, Int.ofNat 303121, Int.ofNat 824412, Int.negSucc 321519, Int.negSucc 152184,
    Int.ofNat 152307, Int.negSucc 18225, Int.negSucc 35983, Int.ofNat 22625, Int.negSucc 2351, Int.negSucc 3580, Int.ofNat 1677, Int.ofNat 772,
    Int.negSucc 1732, Int.ofNat 1245, Int.negSucc 148, Int.negSucc 843, Int.ofNat 1692, Int.negSucc 2150, Int.ofNat 2874, Int.negSucc 6197,
    Int.ofNat 12876, Int.negSucc 15512, Int.negSucc 2554, Int.ofNat 42329, Int.negSucc 59301, Int.negSucc 11803, Int.ofNat 172398, Int.negSucc 316729
],
  [
    Int.negSucc 636265931072, Int.ofNat 490032138581, Int.ofNat 710897344497, Int.negSucc 776526138573, Int.ofNat 15372380548, Int.ofNat 374670599005, Int.negSucc 165098183000, Int.negSucc 87966607344,
    Int.ofNat 103883889360, Int.negSucc 20156010226, Int.negSucc 21193243869, Int.ofNat 18045917395, Int.negSucc 7319814265, Int.ofNat 1859066018, Int.negSucc 260660637, Int.ofNat 85277760,
    Int.ofNat 17868187, Int.negSucc 74357460, Int.negSucc 50019541, Int.ofNat 63910282, Int.ofNat 34955237, Int.negSucc 40306492, Int.negSucc 13846727, Int.ofNat 20058196,
    Int.ofNat 2741931, Int.negSucc 8144422, Int.ofNat 546493, Int.ofNat 2700529, Int.negSucc 811819, Int.negSucc 656816, Int.ofNat 431585, Int.ofNat 65154,
    Int.negSucc 144282, Int.ofNat 34386, Int.ofNat 26343, Int.negSucc 22416, Int.ofNat 3784, Int.ofNat 4372, Int.negSucc 3379, Int.ofNat 481,
    Int.ofNat 1257, Int.negSucc 1858, Int.ofNat 1667, Int.negSucc 896, Int.ofNat 156, Int.ofNat 317, Int.negSucc 711, Int.ofNat 2495,
    Int.negSucc 8653, Int.ofNat 16858, Int.negSucc 12911, Int.negSucc 15025, Int.ofNat 43024, Int.negSucc 12627, Int.negSucc 96855, Int.ofNat 210258
],
  [
    Int.ofNat 1065363821369, Int.negSucc 825124639415, Int.negSucc 1183968764760, Int.ofNat 1302244223427, Int.negSucc 30965990653, Int.negSucc 628677925240, Int.ofNat 280978444896, Int.ofNat 146724415045,
    Int.negSucc 177322523887, Int.ofNat 37531977118, Int.ofNat 33373982416, Int.negSucc 29557503487, Int.ofNat 12055261671, Int.negSucc 3072639694, Int.ofNat 469518217, Int.negSucc 113175338,
    Int.negSucc 18462800, Int.ofNat 77158722, Int.ofNat 51934016, Int.negSucc 65300233, Int.negSucc 34855613, Int.ofNat 39614765, Int.ofNat 13255180, Int.negSucc 18309695,
    Int.negSucc 2789610, Int.ofNat 6804897, Int.negSucc 43408, Int.negSucc 2225236, Int.ofNat 384243, Int.ofNat 675424, Int.negSucc 262067, Int.negSucc 167501,
    Int.ofNat 134941, Int.ofNat 5314, Int.negSucc 48260, Int.ofNat 24736, Int.ofNat 2268, Int.negSucc 10007, Int.ofNat 6236, Int.negSucc 1287,
    Int.negSucc 1705, Int.ofNat 3304, Int.negSucc 3390, Int.ofNat 2578, Int.negSucc 1798, Int.ofNat 700, Int.negSucc 302, Int.ofNat 515,
    Int.ofNat 1644, Int.negSucc 9394, Int.ofNat 20653, Int.negSucc 21191, Int.ofNat 676, Int.ofNat 25825, Int.negSucc 31578, Int.ofNat 14218
],
  [
    Int.ofNat 721409369723, Int.negSucc 561954698951, Int.negSucc 798004599612, Int.ofNat 884469222218, Int.negSucc 23937625466, Int.negSucc 429471292022, Int.ofNat 195292133655, Int.ofNat 99471448130,
    Int.negSucc 123756436027, Int.ofNat 29004597431, Int.ofNat 20640225924, Int.negSucc 19441591420, Int.ofNat 8005005268, Int.negSucc 2012757137, Int.ofNat 359829919, Int.negSucc 67173110,
    Int.negSucc 17380860, Int.negSucc 4493413, Int.ofNat 21739900, Int.ofNat 17247092, Int.negSucc 18983866, Int.negSucc 12505005, Int.ofNat 14109974, Int.ofNat 4312674,
    Int.negSucc 8215918, Int.ofNat 18380, Int.ofNat 3590788, Int.negSucc 942008, Int.negSucc 1099464, Int.ofNat 657532, Int.ofNat 130812, Int.negSucc 264185,
    Int.ofNat 86213, Int.ofNat 39797, Int.negSucc 46227, Int.ofNat 15447, Int.ofNat 50, Int.negSucc 2399, Int.ofNat 1473, Int.negSucc 1115,
    Int.ofNat 2070, Int.negSucc 3477, Int.ofNat 3595, Int.negSucc 3124, Int.ofNat 2516, Int.negSucc 1403, Int.ofNat 1504, Int.negSucc 2614,
    Int.ofNat 1126, Int.ofNat 9552, Int.negSucc 30701, Int.ofNat 42392, Int.negSucc 16912, Int.negSucc 48261, Int.ofNat 120232, Int.negSucc 159729
],
  [
    Int.negSucc 1817527530982, Int.ofNat 1410741469803, Int.ofNat 2016686267299, Int.negSucc 2224778862112, Int.ofNat 55306727168, Int.ofNat 1077512538350, Int.negSucc 485043965071, Int.negSucc 250687483618,
    Int.ofNat 306674091834, Int.negSucc 67913825732, Int.negSucc 54834449893, Int.ofNat 49824888909, Int.negSucc 20406866326, Int.ofNat 5157890962, Int.negSucc 850461729, Int.ofNat 189188514,
    Int.ofNat 42341534, Int.negSucc 65421492, Int.negSucc 79782509, Int.ofNat 36425966, Int.ofNat 60720093, Int.negSucc 19972225, Int.negSucc 33441323, Int.ofNat 12168782,
    Int.ofNat 14588494, Int.negSucc 7280007, Int.negSucc 4904173, Int.ofNat 3767686, Int.ofNat 989389, Int.negSucc 1590714, Int.ofNat 157984, Int.ofNat 484997,
    Int.negSucc 259944, Int.negSucc 40015, Int.ofNat 100732, Int.negSucc 44856, Int.ofNat 1380, Int.ofNat 9768, Int.negSucc 6505, Int.ofNat 2472,
    Int.negSucc 1746, Int.ofNat 2840, Int.negSucc 3042, Int.ofNat 3074, Int.negSucc 2878, Int.ofNat 1904, Int.negSucc 2407, Int.ofNat 4921,
    Int.negSucc 7042, Int.negSucc 887, Int.ofNat 29616, Int.negSucc 62269, Int.ofNat 48837, Int.ofNat 53407, Int.negSucc 218533, Int.ofNat 347365
],
  [
    Int.ofNat 438660797751, Int.negSucc 336243587435, Int.negSucc 492774781091, Int.ofNat 535472459005, Int.negSucc 8446402208, Int.negSucc 259562411095, Int.ofNat 113443070900, Int.ofNat 61092446143,
    Int.negSucc 71226004037, Int.ofNat 13150617371, Int.ofNat 15050192770, Int.negSucc 12597728316, Int.ofNat 5107823382, Int.negSucc 1270640774, Int.ofNat 177298520, Int.negSucc 78842340,
    Int.negSucc 25149987, Int.ofNat 57311964, Int.ofNat 53556349, Int.negSucc 42918589, Int.negSucc 41132280, Int.ofNat 28273176, Int.ofNat 20359204, Int.negSucc 16820648,
    Int.negSucc 6612466, Int.ofNat 8470613, Int.ofNat 795183, Int.negSucc 3314041, Int.ofNat 605972, Int.ofNat 878420, Int.negSucc 482811, Int.negSucc 80012,
    Int.ofNat 175185, Int.negSucc 52477, Int.negSucc 21331, Int.ofNat 23597, Int.negSucc 9132, Int.ofNat 1298, Int.negSucc 33, Int.ofNat 522,
    Int.negSucc 185, Int.negSucc 1218, Int.ofNat 2091, Int.negSucc 2689, Int.ofNat 3167, Int.negSucc 2572, Int.ofNat 3100, Int.negSucc 7816,
    Int.ofNat 17321, Int.negSucc 19425, Int.negSucc 12905, Int.ofNat 76874, Int.negSucc 97183, Int.negSucc 28458, Int.ofNat 293757, Int.negSucc 523504
],
  [
    Int.ofNat 235777008491, Int.negSucc 187231118732, Int.negSucc 255472827649, Int.ofNat 289816961367, Int.negSucc 11964399231, Int.negSucc 140004162017, Int.ofNat 66202761178, Int.ofNat 32021035902,
    Int.negSucc 42489393613, Int.ofNat 11966377077, Int.ofNat 5350756441, Int.negSucc 5911426563, Int.ofNat 2461604208, Int.negSucc 649211293, Int.ofNat 141572446, Int.ofNat 16283855,
    Int.ofNat 13001008, Int.negSucc 39465267, Int.negSucc 30744876, Int.ofNat 35030705, Int.ofNat 23259897, Int.negSucc 25217928, Int.negSucc 9215567, Int.ofNat 14697667,
    Int.ofNat 817384, Int.negSucc 6605318, Int.ofNat 1511420, Int.ofNat 2068455, Int.negSucc 1170581, Int.negSucc 285050, Int.ofNat 463009, Int.negSucc 114289,
    Int.negSucc 77850, Int.ofNat 72977, Int.negSucc 19110, Int.negSucc 5603, Int.ofNat 7085, Int.negSucc 4616, Int.ofNat 3313, Int.negSucc 2854,
    Int.ofNat 2693, Int.negSucc 1747, Int.ofNat 186, Int.ofNat 1035, Int.negSucc 2179, Int.ofNat 2724, Int.negSucc 3416, Int.ofNat 8106,
    Int.negSucc 18789, Int.ofNat 25994, Int.negSucc 3903, Int.negSucc 54343, Int.ofNat 87696, Int.ofNat 1323, Int.negSucc 221082, Int.ofNat 421161
]
]

private def cd_LHA_l3d_c4_fst_p5 : List (List Int) := [
  [
    Int.negSucc 2722137921, Int.ofNat 4488726112, Int.negSucc 209399333, Int.negSucc 4376780933, Int.ofNat 2507313740, Int.ofNat 2670051678, Int.negSucc 3137311707, Int.negSucc 302591036,
    Int.ofNat 2430468152, Int.negSucc 2193035411, Int.ofNat 1067723700, Int.negSucc 270828485, Int.ofNat 81257353, Int.negSucc 15935016, Int.negSucc 26516287, Int.negSucc 20943940,
    Int.negSucc 6808985, Int.ofNat 37199233, Int.ofNat 21874804, Int.negSucc 35471110, Int.negSucc 14565729, Int.ofNat 23961518, Int.ofNat 3662440, Int.negSucc 11993491,
    Int.ofNat 1301898, Int.ofNat 4420411, Int.negSucc 1711932, Int.negSucc 1110020, Int.ofNat 887162, Int.ofNat 97097, Int.negSucc 278680, Int.ofNat 72916,
    Int.ofNat 37583, Int.negSucc 37145, Int.ofNat 8227, Int.ofNat 3265, Int.negSucc 982, Int.negSucc 410, Int.negSucc 531, Int.ofNat 1808,
    Int.negSucc 2977, Int.ofNat 3413, Int.negSucc 2462, Int.ofNat 1344, Int.negSucc 251, Int.negSucc 946, Int.ofNat 1468, Int.negSucc 3313,
    Int.ofNat 9077, Int.negSucc 17370, Int.ofNat 17409, Int.ofNat 3565, Int.negSucc 31179, Int.ofNat 22083, Int.ofNat 44203, Int.negSucc 118718
],
  [
    Int.ofNat 1390186526525, Int.negSucc 1082522040635, Int.negSucc 1538014394779, Int.ofNat 1703759378030, Int.negSucc 46138176724, Int.negSucc 826141647069, Int.ofNat 375183368006, Int.ofNat 191382017231,
    Int.negSucc 237526295582, Int.ofNat 55107535658, Int.ofNat 40183211771, Int.negSucc 37568486885, Int.ofNat 15455604493, Int.negSucc 3899524189, Int.ofNat 677611743, Int.negSucc 131779287,
    Int.negSucc 30158854, Int.ofNat 13509880, Int.ofNat 45093229, Int.ofNat 7404380, Int.negSucc 35693419, Int.negSucc 7335003, Int.ofNat 22381810, Int.ofNat 1790660,
    Int.negSucc 11508872, Int.ofNat 1178761, Int.ofNat 4804390, Int.negSucc 1560278, Int.negSucc 1506138, Int.ofNat 1027691, Int.ofNat 189283, Int.negSucc 432229,
    Int.ofNat 136482, Int.ofNat 71094, Int.negSucc 80466, Int.ofNat 25618, Int.ofNat 4679, Int.negSucc 8078, Int.ofNat 3853, Int.negSucc 1057,
    Int.ofNat 882, Int.negSucc 2003, Int.ofNat 2607, Int.negSucc 2614, Int.ofNat 2393, Int.negSucc 1970, Int.ofNat 2452, Int.negSucc 3651,
    Int.ofNat 1508, Int.ofNat 10393, Int.negSucc 30279, Int.ofNat 37021, Int.negSucc 8039, Int.negSucc 49652, Int.ofNat 102343, Int.negSucc 125805
],
  [
    Int.negSucc 2796338386146, Int.ofNat 2173218303166, Int.ofNat 3099086723825, Int.negSucc 3424412493200, Int.ofNat 88451973378, Int.ofNat 1658674092927, Int.negSucc 749279846309, Int.negSucc 385130435571,
    Int.ofNat 473783676200, Int.negSucc 106730208352, Int.negSucc 83095724442, Int.ofNat 76249915488, Int.negSucc 31286562624, Int.ofNat 7906937662, Int.negSucc 1319484718, Int.ofNat 285776650,
    Int.ofNat 63015912, Int.negSucc 87511734, Int.negSucc 114970530, Int.ofNat 45956877, Int.ofNat 86201574, Int.negSucc 24809442, Int.negSucc 46238423, Int.ofNat 14831967,
    Int.ofNat 19679899, Int.negSucc 8653282, Int.negSucc 6782269, Int.ofNat 4579113, Int.ofNat 1651151, Int.negSucc 2125435, Int.ofNat 39956, Int.ofNat 740061,
    Int.negSucc 326368, Int.negSucc 89474, Int.ofNat 150523, Int.negSucc 58064, Int.negSucc 6677, Int.ofNat 18001, Int.negSucc 9232, Int.ofNat 1579,
    Int.ofNat 788, Int.ofNat 60, Int.negSucc 1429, Int.ofNat 2421, Int.negSucc 3017, Int.ofNat 3363, Int.negSucc 4606, Int.ofNat 7739,
    Int.negSucc 9341, Int.negSucc 938, Int.ofNat 29808, Int.negSucc 57540, Int.ofNat 38583, Int.ofNat 57040, Int.negSucc 199922, Int.ofNat 309050
],
  [
    Int.ofNat 967961660507, Int.negSucc 747266307213, Int.negSucc 1079594098395, Int.ofNat 1183071846316, Int.negSucc 24979122823, Int.negSucc 572526674040, Int.ofNat 254305017599, Int.ofNat 133912226306,
    Int.negSucc 160259045876, Int.ofNat 32785504992, Int.ofNat 31084576895, Int.negSucc 27116295415, Int.ofNat 11048256344, Int.negSucc 2783460854, Int.ofNat 420342606, Int.negSucc 129385933,
    Int.negSucc 33056068, Int.ofNat 82008291, Int.ofNat 72892018, Int.negSucc 62094888, Int.negSucc 54223168, Int.ofNat 39280692, Int.ofNat 25941632, Int.negSucc 21691821,
    Int.negSucc 8403467, Int.ofNat 10275602, Int.ofNat 1304762, Int.negSucc 3996251, Int.ofNat 495301, Int.ofNat 1168904, Int.negSucc 506864, Int.negSucc 188849,
    Int.ofNat 224849, Int.negSucc 35985, Int.negSucc 47434, Int.ofNat 33724, Int.negSucc 6806, Int.negSucc 3619, Int.ofNat 2854, Int.negSucc 216,
    Int.negSucc 621, Int.negSucc 165, Int.ofNat 952, Int.negSucc 1768, Int.ofNat 2439, Int.negSucc 2237, Int.ofNat 2904, Int.negSucc 7147,
    Int.ofNat 16123, Int.negSucc 19401, Int.negSucc 7657, Int.ofNat 65226, Int.negSucc 87295, Int.negSucc 22044, Int.ofNat 262979, Int.negSucc 477214
],
  [
    Int.ofNat 2643989308679, Int.negSucc 2062579395072, Int.negSucc 2919266736893, Int.ofNat 3240737808585, Int.negSucc 92590060808, Int.negSucc 1569521198034, Int.ofNat 715345132905, Int.ofNat 363077084709,
    Int.negSucc 453204010782, Int.ofNat 106944665850, Int.ofNat 75191158699, Int.negSucc 71032605565, Int.ofNat 29247636746, Int.negSucc 7423924123, Int.ofNat 1299001650, Int.negSucc 213035360,
    Int.negSucc 34486622, Int.ofNat 7270976, Int.ofNat 49005716, Int.ofNat 19420167, Int.negSucc 35598066, Int.negSucc 19401354, Int.ofNat 22586959, Int.ofNat 10985794,
    Int.negSucc 13384546, Int.negSucc 3792665, Int.ofNat 7177093, Int.negSucc 61573, Int.negSucc 3087890, Int.ofNat 1140974, Int.ofNat 761108, Int.negSucc 770686,
    Int.ofNat 107731, Int.ofNat 195709, Int.negSucc 147492, Int.ofNat 31630, Int.ofNat 22392, Int.negSucc 23351, Int.ofNat 11120, Int.negSucc 3034,
    Int.negSucc 71, Int.ofNat 1154, Int.negSucc 1064, Int.ofNat 1034, Int.negSucc 1282, Int.ofNat 178, Int.ofNat 377, Int.ofNat 3595,
    Int.negSucc 17636, Int.ofNat 34824, Int.negSucc 18891, Int.negSucc 51872, Int.ofNat 111611, Int.negSucc 28031, Int.negSucc 228230, Int.ofNat 471007
],
  [
    Int.negSucc 3854458639706, Int.ofNat 3000131685504, Int.ofNat 4264963453613, Int.negSucc 4721280332283, Int.ofNat 127337157370, Int.ofNat 2285899897828, Int.negSucc 1035996475105, Int.negSucc 530145401788,
    Int.ofNat 655668548489, Int.negSucc 150312283823, Int.negSucc 112739093207, Int.ofNat 104526939240, Int.negSucc 42930353704, Int.ofNat 10885626204, Int.negSucc 1846141811, Int.ofNat 349899496,
    Int.ofNat 64860892, Int.negSucc 77806217, Int.negSucc 114468038, Int.ofNat 31399718, Int.ofNat 83854740, Int.negSucc 11282863, Int.negSucc 46337501, Int.ofNat 5460297,
    Int.ofNat 21986461, Int.negSucc 4057100, Int.negSucc 9279231, Int.ofNat 3327360, Int.ofNat 3138132, Int.negSucc 2262484, Int.negSucc 455619, Int.ofNat 1040017,
    Int.negSucc 310022, Int.negSucc 196419, Int.ofNat 209864, Int.negSucc 65046, Int.negSucc 19733, Int.ofNat 30254, Int.negSucc 15886, Int.ofNat 4351,
    Int.negSucc 8, Int.negSucc 804, Int.ofNat 439, Int.ofNat 52, Int.negSucc 132, Int.ofNat 1040, Int.negSucc 2077, Int.ofNat 404,
    Int.ofNat 9163, Int.negSucc 25945, Int.ofNat 26837, Int.ofNat 12059, Int.negSucc 63371, Int.ofNat 47998, Int.ofNat 65625, Int.negSucc 182261
],
  [
    Int.ofNat 1657675629870, Int.negSucc 1286738652034, Int.negSucc 1839046896695, Int.ofNat 2028855938990, Int.negSucc 50717445039, Int.negSucc 982063309472, Int.ofNat 442017876010, Int.ofNat 228482497043,
    Int.negSucc 279419082176, Int.ofNat 61762293053, Int.ofNat 50098526694, Int.negSucc 45459387273, Int.ofNat 18614169649, Int.negSucc 4713183001, Int.ofNat 770727310, Int.negSucc 170333252,
    Int.negSucc 35613532, Int.ofNat 66148993, Int.ofNat 71021189, Int.negSucc 41936950, Int.negSucc 52612268, Int.ofNat 23672964, Int.ofNat 27378723, Int.negSucc 12819901,
    Int.negSucc 11230033, Int.ofNat 6617086, Int.ofNat 3621373, Int.negSucc 3152458, Int.negSucc 708775, Int.ofNat 1313677, Int.negSucc 139571, Int.negSucc 412179,
    Int.ofNat 217152, Int.ofNat 38605, Int.negSucc 88672, Int.ofNat 38508, Int.ofNat 1073, Int.negSucc 10637, Int.ofNat 6635, Int.negSucc 2068,
    Int.ofNat 540, Int.negSucc 759, Int.ofNat 934, Int.negSucc 1233, Int.ofNat 1353, Int.negSucc 1131, Int.ofNat 1636, Int.negSucc 3105,
    Int.ofNat 4499, Int.negSucc 588, Int.negSucc 14588, Int.ofNat 32806, Int.negSucc 26892, Int.negSucc 29411, Int.ofNat 125037, Int.negSucc 203836
],
  [
    Int.ofNat 1271698387998, Int.negSucc 993601977312, Int.negSucc 1401884300281, Int.ofNat 1559272432651, Int.negSucc 46405313074, Int.negSucc 754989293699, Int.ofNat 345380814724, Int.ofNat 174349504471,
    Int.negSucc 218936224786, Int.ofNat 52583206032, Int.ofNat 35517938553, Int.negSucc 33956985004, Int.ofNat 14003306369, Int.negSucc 3561922641, Int.ofNat 632479122, Int.negSucc 92416587,
    Int.negSucc 11575196, Int.negSucc 7645237, Int.ofNat 12969430, Int.ofNat 17492223, Int.negSucc 8374201, Int.negSucc 14916456, Int.ofNat 6028989, Int.ofNat 9048939,
    Int.negSucc 4654285, Int.negSucc 3974330, Int.ofNat 3209486, Int.ofNat 860872, Int.negSucc 1674048, Int.ofNat 333723, Int.ofNat 514639, Int.negSucc 371404,
    Int.ofNat 5830, Int.ofNat 115207, Int.negSucc 70177, Int.ofNat 9550, Int.ofNat 15046, Int.negSucc 13102, Int.ofNat 5831, Int.negSucc 1355,
    Int.negSucc 694, Int.ofNat 1848, Int.negSucc 1857, Int.ofNat 1778, Int.negSucc 1816, Int.ofNat 728, Int.negSucc 481, Int.ofNat 3794,
    Int.negSucc 13290, Int.ofNat 21427, Int.negSucc 1853, Int.negSucc 53340, Int.ofNat 86265, Int.negSucc 421, Int.negSucc 213350, Int.ofNat 405924
]
]

private def cd_LHA_l3d_c4_fst_p6 : List (List Int) := [
  [
    Int.negSucc 2449971328374, Int.ofNat 1908846065824, Int.ofNat 2708146768539, Int.negSucc 3001555109513, Int.ofNat 83213294120, Int.ofNat 1453006134933, Int.negSucc 660038548958, Int.negSucc 336646310286,
    Int.ofNat 417913202359, Int.negSucc 96931622220, Int.negSucc 70875037673, Int.ofNat 66188197678, Int.negSucc 27207686969, Int.ofNat 6909670423, Int.negSucc 1183737986, Int.ofNat 208172845,
    Int.ofNat 34199257, Int.negSucc 34134262, Int.negSucc 58053528, Int.ofNat 8504461, Int.ofNat 41404112, Int.ofNat 795491, Int.negSucc 23206426, Int.negSucc 1757883,
    Int.ofNat 11882965, Int.ofNat 272617, Int.negSucc 5722698, Int.ofNat 982759, Int.ofNat 2276381, Int.negSucc 1174750, Int.negSucc 481965, Int.ofNat 665595,
    Int.negSucc 140756, Int.negSucc 152166, Int.ofNat 133219, Int.negSucc 34714, Int.negSucc 17420, Int.ofNat 21449, Int.negSucc 10900, Int.ofNat 2985,
    Int.ofNat 347, Int.negSucc 1626, Int.ofNat 1645, Int.negSucc 1410, Int.ofNat 1406, Int.negSucc 336, Int.negSucc 210, Int.negSucc 2796,
    Int.ofNat 12732, Int.negSucc 23783, Int.ofNat 9638, Int.ofNat 42642, Int.negSucc 82420, Int.ofNat 16312, Int.ofNat 170923, Int.negSucc 342630
],
  [
    Int.ofNat 1773082035695, Int.negSucc 1380114288949, Int.negSucc 1961758752231, Int.ofNat 2171621382927, Int.negSucc 58672774619, Int.negSucc 1051120438819, Int.ofNat 476283900822, Int.ofNat 243823826850,
    Int.negSucc 301450623304, Int.ofNat 69032616395, Int.ofNat 51919353934, Int.negSucc 48097630231, Int.ofNat 19748381832, Int.negSucc 5013604557, Int.ofNat 847892079, Int.negSucc 157510435,
    Int.negSucc 27283591, Int.ofNat 36902364, Int.ofNat 49702090, Int.negSucc 16876763, Int.negSucc 35793530, Int.ofNat 6454524, Int.ofNat 19422717, Int.negSucc 2593403,
    Int.negSucc 9236488, Int.ofNat 1595184, Int.ofNat 4011385, Int.negSucc 1346915, Int.negSucc 1412110, Int.ofNat 975906, Int.ofNat 223829, Int.negSucc 468397,
    Int.ofNat 133323, Int.ofNat 93125, Int.negSucc 95957, Int.ofNat 29189, Int.ofNat 9718, Int.negSucc 14650, Int.ofNat 7915, Int.negSucc 2353,
    Int.ofNat 79, Int.ofNat 653, Int.negSucc 727, Int.ofNat 569, Int.negSucc 574, Int.ofNat 79, Int.ofNat 310, Int.ofNat 1138,
    Int.negSucc 6411, Int.ofNat 13208, Int.negSucc 8194, Int.negSucc 17242, Int.ofNat 40314, Int.negSucc 15095, Int.negSucc 68466, Int.ofNat 146349
],
  [
    Int.negSucc 519152963885, Int.ofNat 403264596340, Int.ofNat 575523971980, Int.negSucc 635443867882, Int.ofNat 16221499100, Int.ofNat 307498358392, Int.negSucc 138596617815, Int.negSucc 71509839170,
    Int.ofNat 87652537776, Int.negSucc 19526867759, Int.negSucc 15585937857, Int.ofNat 14203443843, Int.negSucc 5817661673, Int.ofNat 1475902171, Int.negSucc 242980431, Int.ofNat 50234977,
    Int.ofNat 9529338, Int.negSucc 18100912, Int.negSucc 19189150, Int.ofNat 11311563, Int.ofNat 14024062, Int.negSucc 6059521, Int.negSucc 7324833, Int.ofNat 3070295,
    Int.ofNat 3131131, Int.negSucc 1554763, Int.negSucc 1114548, Int.ofNat 786367, Int.ofNat 274872, Int.negSucc 364961, Int.ofNat 10657, Int.ofNat 129635,
    Int.negSucc 58654, Int.negSucc 16887, Int.ofNat 27911, Int.negSucc 11099, Int.negSucc 1012, Int.ofNat 3724, Int.negSucc 2338, Int.ofNat 833,
    Int.negSucc 271, Int.ofNat 187, Int.negSucc 116, Int.ofNat 140, Int.negSucc 120, Int.ofNat 72, Int.negSucc 176, Int.ofNat 196,
    Int.ofNat 193, Int.negSucc 1529, Int.ofNat 3419, Int.negSucc 3648, Int.ofNat 181, Int.ofNat 6833, Int.negSucc 14797, Int.ofNat 20739
],
  [
    Int.negSucc 316461100719, Int.ofNat 247136087877, Int.ofNat 349023773913, Int.negSucc 387970943254, Int.ofNat 11416116779, Int.ofNat 187837086099, Int.negSucc 85827955306, Int.negSucc 43397315983,
    Int.ofNat 54389300845, Int.negSucc 12983561039, Int.negSucc 8895060499, Int.ofNat 8467517705, Int.negSucc 3490143328, Int.ofNat 887480661, Int.negSucc 156364697, Int.ofNat 23899879,
    Int.ofNat 3205283, Int.ofNat 407056, Int.negSucc 4178925, Int.negSucc 2985305, Int.ofNat 2759020, Int.ofNat 2792262, Int.negSucc 1736462, Int.negSucc 1769186,
    Int.ofNat 1163237, Int.ofNat 791261, Int.negSucc 751353, Int.negSucc 155015, Int.ofNat 383462, Int.negSucc 91926, Int.negSucc 115139, Int.ofNat 90075,
    Int.negSucc 3926, Int.negSucc 26922, Int.ofNat 17237, Int.negSucc 2648, Int.negSucc 3586, Int.ofNat 3224, Int.negSucc 1430, Int.ofNat 293,
    Int.ofNat 238, Int.negSucc 524, Int.ofNat 500, Int.negSucc 450, Int.ofNat 431, Int.negSucc 141, Int.ofNat 65, Int.negSucc 800,
    Int.ofNat 2917, Int.negSucc 4683, Int.ofNat 108, Int.ofNat 12437, Int.negSucc 19662, Int.negSucc 244, Int.ofNat 49037, Int.negSucc 92670
],
  [
    Int.ofNat 549984606811, Int.negSucc 428586396322, Int.negSucc 607822527314, Int.ofNat 673819302100, Int.negSucc 18779977301, Int.negSucc 326150779833, Int.ofNat 148211963687, Int.ofNat 75553422671,
    Int.negSucc 93848075016, Int.ofNat 21805716353, Int.ofNat 15883988267, Int.negSucc 14849382163, Int.ofNat 6104730972, Int.negSucc 1551168962, Int.ofNat 265933237, Int.negSucc 46051113,
    Int.negSucc 7259467, Int.ofNat 7320341, Int.ofNat 12356980, Int.negSucc 1816833, Int.negSucc 8693385, Int.negSucc 270762, Int.ofNat 4826760, Int.ofNat 533476,
    Int.negSucc 2498309, Int.negSucc 176453, Int.ofNat 1243151, Int.negSucc 163744, Int.negSucc 514433, Int.ofNat 247580, Int.ofNat 116024, Int.negSucc 148351,
    Int.ofNat 28554, Int.ofNat 35335, Int.negSucc 29773, Int.ofNat 7437, Int.ofNat 4194, Int.negSucc 4974, Int.ofNat 2512, Int.negSucc 676,
    Int.negSucc 129, Int.ofNat 479, Int.negSucc 497, Int.ofNat 438, Int.negSucc 428, Int.ofNat 144, Int.negSucc 25, Int.ofNat 815,
    Int.negSucc 3227, Int.ofNat 5588, Int.negSucc 1363, Int.negSucc 11969, Int.ofNat 20937, Int.negSucc 2308, Int.negSucc 46631, Int.ofNat 90714
],
  [
    Int.negSucc 440622521732, Int.ofNat 343187678622, Int.ofNat 487196513743, Int.negSucc 539743020331, Int.ofNat 14843075468, Int.ofNat 261231254246, Int.negSucc 118551110280, Int.negSucc 60554606711,
    Int.ofNat 75052946499, Int.negSucc 17321041982, Int.negSucc 12808754864, Int.ofNat 11922709269, Int.negSucc 4898372821, Int.ofNat 1244556710, Int.negSucc 211909337, Int.ofNat 37682026,
    Int.ofNat 6083600, Int.negSucc 7425702, Int.negSucc 10810923, Int.ofNat 2847838, Int.ofNat 7652019, Int.negSucc 686014, Int.negSucc 4174779, Int.ofNat 60639,
    Int.ofNat 2075892, Int.negSucc 82885, Int.negSucc 979296, Int.ofNat 210670, Int.ofNat 382483, Int.negSucc 213946, Int.negSucc 77095, Int.ofNat 117087,
    Int.negSucc 26875, Int.negSucc 26166, Int.ofNat 23810, Int.negSucc 6491, Int.negSucc 2978, Int.ofNat 3878, Int.negSucc 2031, Int.ofNat 583,
    Int.ofNat 44, Int.negSucc 303, Int.ofNat 335, Int.negSucc 296, Int.ofNat 294, Int.negSucc 108, Int.ofNat 18, Int.negSucc 572,
    Int.ofNat 2281, Int.negSucc 4020, Int.ofNat 1242, Int.ofNat 7971, Int.negSucc 14466, Int.ofNat 2243, Int.ofNat 30721, Int.negSucc 60444
],
  [
    Int.ofNat 256222452873, Int.negSucc 199508685766, Int.negSucc 283378712544, Int.ofNat 313831015576, Int.negSucc 8568023742, Int.negSucc 151882342362, Int.ofNat 68875571862, Int.ofNat 35220076130,
    Int.negSucc 43599970992, Int.ofNat 10024480795, Int.ofNat 7474989664, Int.negSucc 6941399648, Int.ofNat 2850783039, Int.negSucc 724336522, Int.ofNat 122858183, Int.negSucc 22129434,
    Int.negSucc 3600782, Int.ofNat 4812331, Int.ofNat 6546865, Int.negSucc 2107216, Int.negSucc 4642491, Int.ofNat 688707, Int.ofNat 2510094, Int.negSucc 187583,
    Int.negSucc 1224652, Int.ofNat 116220, Int.ofNat 562799, Int.negSucc 146115, Int.negSucc 213013, Int.ofNat 128865, Int.ofNat 39968, Int.negSucc 67471,
    Int.ofNat 16822, Int.ofNat 14565, Int.negSucc 13830, Int.ofNat 3939, Int.ofNat 1614, Int.negSucc 2226, Int.ofNat 1192, Int.negSucc 356,
    Int.negSucc 4, Int.ofNat 151, Int.negSucc 178, Int.ofNat 158, Int.negSucc 160, Int.ofNat 65, Int.negSucc 15, Int.ofNat 318,
    Int.negSucc 1250, Int.ofNat 2208, Int.negSucc 744, Int.negSucc 4209, Int.ofNat 7771, Int.negSucc 1384, Int.negSucc 16052, Int.ofNat 31761
],
  [
    Int.negSucc 119891796242, Int.ofNat 93336169291, Int.ofNat 132622480941, Int.negSucc 146837622042, Int.ofNat 3988586685, Int.ofNat 71060067240, Int.negSucc 32207233634, Int.negSucc 16482594076,
    Int.ofNat 20386715689, Int.negSucc 4674737019, Int.negSucc 3506600362, Int.ofNat 3250795753, Int.negSucc 1334718280, Int.ofNat 339152575, Int.negSucc 57365599, Int.ofNat 10415986,
    Int.ofNat 1698825, Int.negSucc 2414137, Int.negSucc 3140045, Int.ofNat 1137377, Int.ofNat 2227925, Int.negSucc 418578, Int.negSucc 1197016, Int.ofNat 137097,
    Int.ofNat 577004, Int.negSucc 75817, Int.negSucc 260765, Int.ofNat 75662, Int.ofNat 96589, Int.negSucc 61620, Int.negSucc 17151, Int.ofNat 31352,
    Int.negSucc 8243, Int.negSucc 6609, Int.ofNat 6466, Int.negSucc 1895, Int.negSucc 718, Int.ofNat 1034, Int.negSucc 563, Int.ofNat 173,
    Int.negSucc 5, Int.negSucc 62, Int.ofNat 78, Int.negSucc 70, Int.ofNat 73, Int.negSucc 33, Int.ofNat 10, Int.negSucc 148,
    Int.ofNat 565, Int.negSucc 995, Int.ofNat 348, Int.ofNat 1855, Int.negSucc 3453, Int.ofNat 661, Int.ofNat 7002, Int.negSucc 13896
]
]

def cd_LHA_l3d_c4_fst_M : List (List Int) := cd_LHA_l3d_c4_fst_p0 ++ cd_LHA_l3d_c4_fst_p1 ++ cd_LHA_l3d_c4_fst_p2 ++ cd_LHA_l3d_c4_fst_p3 ++ cd_LHA_l3d_c4_fst_p4 ++ cd_LHA_l3d_c4_fst_p5 ++ cd_LHA_l3d_c4_fst_p6
def cd_LHA_l3d_c4_fst : List (List Int) × Nat := (cd_LHA_l3d_c4_fst_M, 6877489272243)

private def cd_LHA_l3d_c4_snd_p0 : List (List Int) := [
  [
    Int.ofNat 42574, Int.negSucc 81414, Int.ofNat 69682, Int.negSucc 42766, Int.ofNat 24489, Int.ofNat 31191, Int.negSucc 45148, Int.ofNat 127996,
    Int.negSucc 126180, Int.ofNat 218380, Int.negSucc 195638, Int.ofNat 256524, Int.negSucc 223005, Int.ofNat 201651, Int.negSucc 176685, Int.ofNat 61030,
    Int.negSucc 39684, Int.negSucc 84979, Int.ofNat 138976, Int.negSucc 134730, Int.ofNat 180778, Int.negSucc 59407, Int.negSucc 47731, Int.ofNat 79737,
    Int.negSucc 174581, Int.ofNat 95407, Int.ofNat 134476, Int.negSucc 142297, Int.negSucc 27346, Int.ofNat 79455, Int.negSucc 11893, Int.negSucc 25002,
    Int.ofNat 9831, Int.ofNat 4532, Int.negSucc 3372, Int.negSucc 284, Int.ofNat 719, Int.negSucc 86, Int.negSucc 101, Int.ofNat 31,
    Int.ofNat 8, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 658253, Int.ofNat 1212092, Int.negSucc 1264519, Int.ofNat 1083430, Int.negSucc 1094434, Int.ofNat 807796, Int.negSucc 772822, Int.ofNat 373376,
    Int.negSucc 275832, Int.negSucc 180664, Int.ofNat 358980, Int.negSucc 721890, Int.ofNat 964771, Int.negSucc 1028929, Int.ofNat 1209962, Int.negSucc 883922,
    Int.ofNat 740064, Int.negSucc 244659, Int.negSucc 332258, Int.ofNat 558417, Int.negSucc 957769, Int.ofNat 747216, Int.negSucc 144922, Int.negSucc 193365,
    Int.ofNat 712081, Int.negSucc 738660, Int.negSucc 182801, Int.ofNat 672010, Int.negSucc 174372, Int.negSucc 264417, Int.ofNat 152868, Int.ofNat 49221,
    Int.negSucc 58887, Int.ofNat 978, Int.ofNat 13721, Int.negSucc 3133, Int.negSucc 1985, Int.ofNat 928, Int.ofNat 139, Int.negSucc 158,
    Int.ofNat 9, Int.ofNat 17, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1342787, Int.negSucc 2464692, Int.ofNat 2627574, Int.negSucc 2321367, Int.ofNat 2416455, Int.negSucc 1979400, Int.ofNat 1954717, Int.negSucc 1362567,
    Int.ofNat 1136015, Int.negSucc 446009, Int.negSucc 44974, Int.ofNat 645635, Int.negSucc 1327833, Int.ofNat 1564273, Int.negSucc 2078048, Int.ofNat 1783191,
    Int.negSucc 1545831, Int.ofNat 892750, Int.ofNat 213127, Int.negSucc 750026, Int.ofNat 1493509, Int.negSucc 1479465, Int.ofNat 520488, Int.ofNat 131430,
    Int.negSucc 962183, Int.ofNat 1323809, Int.negSucc 93762, Int.negSucc 990915, Int.ofNat 500648, Int.ofNat 300486, Int.negSucc 302746, Int.negSucc 17148,
    Int.ofNat 96686, Int.negSucc 19429, Int.negSucc 18421, Int.ofNat 8211, Int.ofNat 1786, Int.negSucc 1784, Int.ofNat 67, Int.ofNat 243,
    Int.negSucc 53, Int.negSucc 19, Int.ofNat 9, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1550829, Int.ofNat 2846085, Int.negSucc 3053833, Int.ofNat 2727392, Int.negSucc 2864219, Int.ofNat 2418902, Int.negSucc 2408665, Int.ofNat 1811959,
    Int.negSucc 1541523, Int.ofNat 836860, Int.negSucc 223922, Int.negSucc 418953, Int.ofNat 1275955, Int.negSucc 1593535, Int.ofNat 2243020, Int.negSucc 2047259,
    Int.ofNat 1799944, Int.negSucc 1182889, Int.negSucc 61898, Int.ofNat 711429, Int.negSucc 1545376, Int.ofNat 1687603, Int.negSucc 688633, Int.negSucc 48259,
    Int.ofNat 924254, Int.negSucc 1457227, Int.ofNat 283843, Int.ofNat 997773, Int.negSucc 630898, Int.negSucc 255654, Int.ofNat 344923, Int.negSucc 11752,
    Int.negSucc 102369, Int.ofNat 28961, Int.ofNat 17565, Int.negSucc 10140, Int.negSucc 1195, Int.ofNat 2011, Int.negSucc 211, Int.negSucc 249,
    Int.ofNat 74, Int.ofNat 16, Int.negSucc 11, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 624918, Int.negSucc 1151100, Int.ofNat 1253923, Int.negSucc 1158916, Int.ofNat 1243707, Int.negSucc 1137079, Int.ofNat 1155384, Int.negSucc 1017098,
    Int.ofNat 902727, Int.negSucc 722525, Int.ofNat 429777, Int.negSucc 222489, Int.negSucc 196937, Int.ofNat 384133, Int.negSucc 712747, Int.ofNat 804365,
    Int.negSucc 746918, Int.ofNat 653835, Int.negSucc 197592, Int.negSucc 100515, Int.ofNat 416585, Int.negSucc 652754, Int.ofNat 381756, Int.negSucc 102461,
    Int.negSucc 166775, Int.ofNat 506362, Int.negSucc 305179, Int.negSucc 237129, Int.ofNat 308659, Int.ofNat 1363, Int.negSucc 131812, Int.ofNat 39380,
    Int.ofNat 30409, Int.negSucc 18691, Int.negSucc 2884, Int.ofNat 4754, Int.negSucc 483, Int.negSucc 746, Int.ofNat 232, Int.ofNat 64,
    Int.negSucc 44, Int.ofNat 0, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 127962, Int.ofNat 240891, Int.negSucc 260877, Int.ofNat 251105, Int.negSucc 270531, Int.ofNat 262242, Int.negSucc 269642, Int.ofNat 256243,
    Int.negSucc 235985, Int.ofNat 210293, Int.negSucc 150814, Int.ofNat 108957, Int.negSucc 19071, Int.negSucc 33908, Int.ofNat 110896, Int.negSucc 154678,
    Int.ofNat 158237, Int.negSucc 157022, Int.ofNat 77884, Int.negSucc 10987, Int.negSucc 57477, Int.ofNat 124938, Int.negSucc 93459, Int.ofNat 39595,
    Int.ofNat 14416, Int.negSucc 93002, Int.ofNat 77218, Int.ofNat 29246, Int.negSucc 64118, Int.ofNat 10270, Int.ofNat 24090, Int.negSucc 11152,
    Int.negSucc 4535, Int.ofNat 4300, Int.ofNat 73, Int.negSucc 974, Int.ofNat 201, Int.ofNat 134, Int.negSucc 61, Int.negSucc 8,
    Int.ofNat 10, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 427497, Int.negSucc 788302, Int.ofNat 832927, Int.negSucc 732943, Int.ofNat 755582, Int.negSucc 605914, Int.ofNat 594284, Int.negSucc 387059,
    Int.ofNat 319701, Int.negSucc 77235, Int.negSucc 63821, Int.ofNat 271234, Int.negSucc 468265, Int.ofNat 538454, Int.negSucc 689653, Int.ofNat 564652,
    Int.negSucc 490147, Int.ofNat 249048, Int.ofNat 103902, Int.negSucc 268640, Int.ofNat 515339, Int.negSucc 471325, Int.ofNat 146604, Int.ofNat 63366,
    Int.negSucc 353804, Int.ofNat 437251, Int.ofNat 17711, Int.negSucc 350195, Int.ofNat 142630, Int.ofNat 118381, Int.negSucc 95896, Int.negSucc 13692,
    Int.ofNat 32654, Int.negSucc 4368, Int.negSucc 6722, Int.ofNat 2398, Int.ofNat 782, Int.negSucc 571, Int.negSucc 12, Int.ofNat 84,
    Int.negSucc 13, Int.negSucc 7, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1066872, Int.ofNat 1958767, Int.negSucc 2094991, Int.ofNat 1862729, Int.negSucc 1947991, Int.ofNat 1623904, Int.negSucc 1610880, Int.ofNat 1173823,
    Int.negSucc 990502, Int.ofNat 477183, Int.negSucc 70220, Int.negSucc 388224, Int.ofNat 955480, Int.negSucc 1160737, Int.ofNat 1589517, Int.negSucc 1410213,
    Int.ofNat 1232435, Int.negSucc 765461, Int.negSucc 99058, Int.ofNat 536033, Int.negSucc 1116787, Int.ofNat 1164858, Int.negSucc 445835, Int.negSucc 64420,
    Int.ofNat 692394, Int.negSucc 1023004, Int.ofNat 140602, Int.ofNat 730385, Int.negSucc 416821, Int.negSucc 203685, Int.ofNat 238210, Int.ofNat 1634,
    Int.negSucc 73114, Int.ofNat 17882, Int.ofNat 13189, Int.negSucc 6760, Int.negSucc 1084, Int.ofNat 1395, Int.negSucc 105, Int.negSucc 180,
    Int.ofNat 47, Int.ofNat 13, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LHA_l3d_c4_snd_p1 : List (List Int) := [
  [
    Int.ofNat 449439, Int.negSucc 828744, Int.ofNat 928000, Int.negSucc 897919, Int.ofNat 994766, Int.negSucc 999451, Int.ofNat 1037607, Int.negSucc 1056032,
    Int.ofNat 963405, Int.negSucc 957168, Int.ofNat 687086, Int.negSucc 604314, Int.ofNat 211413, Int.negSucc 14416, Int.negSucc 298080, Int.ofNat 559951,
    Int.negSucc 558235, Int.ofNat 675164, Int.negSucc 393235, Int.ofNat 138501, Int.ofNat 58114, Int.negSucc 440017, Int.ofNat 393323, Int.negSucc 213871,
    Int.ofNat 128786, Int.ofNat 268144, Int.negSucc 452199, Int.ofNat 25674, Int.ofNat 290909, Int.negSucc 120915, Int.negSucc 87873, Int.ofNat 70267,
    Int.ofNat 9308, Int.negSucc 22068, Int.ofNat 2896, Int.ofNat 4275, Int.negSucc 1505, Int.negSucc 468, Int.ofNat 345, Int.ofNat 4,
    Int.negSucc 49, Int.ofNat 8, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 646412, Int.negSucc 1180143, Int.ofNat 1211317, Int.negSucc 982492, Int.ofNat 957902, Int.negSucc 580767, Int.ofNat 517454, Int.ofNat 4755,
    Int.negSucc 97833, Int.ofNat 673978, Int.negSucc 798339, Int.ofNat 1213292, Int.negSucc 1364620, Int.ofNat 1346003, Int.negSucc 1438670, Int.ofNat 901433,
    Int.negSucc 696878, Int.ofNat 17569, Int.ofNat 614571, Int.negSucc 789738, Int.ofNat 1200257, Int.negSucc 773229, Int.ofNat 9503, Int.ofNat 345782,
    Int.negSucc 949995, Int.ofNat 826899, Int.ofNat 408498, Int.negSucc 864624, Int.ofNat 109292, Int.ofNat 384444, Int.negSucc 161150, Int.negSucc 90339,
    Int.ofNat 71719, Int.ofNat 7394, Int.negSucc 18707, Int.ofNat 2327, Int.ofNat 3137, Int.negSucc 1002, Int.negSucc 315, Int.ofNat 200,
    Int.ofNat 8, Int.negSucc 25, Int.ofNat 3, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 770014, Int.ofNat 1409804, Int.negSucc 1490319, Int.ofNat 1288565, Int.negSucc 1322631, Int.ofNat 1020587, Int.negSucc 990725, Int.ofNat 579528,
    Int.negSucc 452974, Int.negSucc 14967, Int.ofNat 265294, Int.negSucc 645198, Int.ofNat 985352, Int.negSucc 1078728, Int.ofNat 1326586, Int.negSucc 1038015,
    Int.ofNat 871263, Int.negSucc 388293, Int.negSucc 278719, Int.ofNat 561168, Int.negSucc 1000888, Int.ofNat 868384, Int.negSucc 225537, Int.negSucc 160977,
    Int.ofNat 694931, Int.negSucc 815884, Int.negSucc 78458, Int.ofNat 683476, Int.negSucc 249835, Int.negSucc 243140, Int.ofNat 178911, Int.ofNat 33901,
    Int.negSucc 63077, Int.ofNat 6284, Int.ofNat 13498, Int.negSucc 4252, Int.negSucc 1697, Int.ofNat 1069, Int.ofNat 63, Int.negSucc 164,
    Int.ofNat 20, Int.ofNat 16, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 215472, Int.negSucc 396916, Int.ofNat 427499, Int.negSucc 387766, Int.ofNat 410242, Int.negSucc 358379, Int.ofNat 360093, Int.negSucc 290360,
    Int.ofNat 253094, Int.negSucc 167707, Int.ofNat 78237, Int.ofNat 5963, Int.negSucc 133271, Int.ofNat 186463, Int.negSucc 285641, Int.ofNat 280647,
    Int.negSucc 253907, Int.ofNat 187214, Int.negSucc 21491, Int.negSucc 73901, Int.ofNat 189087, Int.negSucc 230630, Int.ofNat 109581, Int.negSucc 9110,
    Int.negSucc 104703, Int.ofNat 192800, Int.negSucc 61063, Int.negSucc 118847, Int.ofNat 93264, Int.ofNat 23533, Int.negSucc 46702, Int.ofNat 5627,
    Int.ofNat 12847, Int.negSucc 4805, Int.negSucc 1933, Int.ofNat 1475, Int.ofNat 52, Int.negSucc 270, Int.ofNat 46, Int.ofNat 30,
    Int.negSucc 11, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 182814, Int.ofNat 336242, Int.negSucc 341306, Int.ofNat 276559, Int.negSucc 266087, Int.ofNat 155827, Int.negSucc 136599, Int.negSucc 18665,
    Int.ofNat 42038, Int.negSucc 215125, Int.ofNat 242437, Int.negSucc 367986, Int.ofNat 401162, Int.negSucc 395316, Int.ofNat 416736, Int.negSucc 252357,
    Int.ofNat 197189, Int.ofNat 9464, Int.negSucc 187036, Int.ofNat 234440, Int.negSucc 356454, Int.ofNat 218224, Int.ofNat 4711, Int.negSucc 106381,
    Int.ofNat 290697, Int.negSucc 240889, Int.negSucc 137918, Int.ofNat 260021, Int.negSucc 22581, Int.negSucc 119056, Int.ofNat 45028, Int.ofNat 29371,
    Int.negSucc 21050, Int.negSucc 2957, Int.ofNat 5669, Int.negSucc 549, Int.negSucc 984, Int.ofNat 283, Int.ofNat 105, Int.negSucc 59,
    Int.negSucc 3, Int.ofNat 8, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1134365, Int.negSucc 2079777, Int.ofNat 2178274, Int.negSucc 1858621, Int.ofNat 1882524, Int.negSucc 1385137, Int.ofNat 1323840, Int.negSucc 639096,
    Int.ofNat 461619, Int.ofNat 313130, Int.negSucc 637231, Int.ofNat 1245974, Int.negSucc 1680367, Int.ofNat 1779682, Int.negSucc 2092088, Int.ofNat 1534783,
    Int.negSucc 1268018, Int.ofNat 429731, Int.ofNat 577072, Int.negSucc 964811, Int.ofNat 1635549, Int.negSucc 1292157, Int.ofNat 250483, Int.ofNat 330097,
    Int.negSucc 1194703, Int.ofNat 1264467, Int.ofNat 280030, Int.negSucc 1139415, Int.ofNat 316383, Int.ofNat 441899, Int.negSucc 266377, Int.negSucc 79196,
    Int.ofNat 101032, Int.negSucc 3112, Int.negSucc 23216, Int.ofNat 5616, Int.ofNat 3290, Int.negSucc 1611, Int.negSucc 216, Int.ofNat 270,
    Int.negSucc 18, Int.negSucc 29, Int.ofNat 6, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 928224, Int.ofNat 1705219, Int.negSucc 1817491, Int.ofNat 1608603, Int.negSucc 1674784, Int.ofNat 1376660, Int.negSucc 1360313, Int.ofNat 955532,
    Int.negSucc 799324, Int.ofNat 325995, Int.ofNat 13760, Int.negSucc 428307, Int.ofNat 901119, Int.negSucc 1068397, Int.ofNat 1425759, Int.negSucc 1229117,
    Int.ofNat 1068754, Int.negSucc 622931, Int.negSucc 136943, Int.ofNat 509055, Int.negSucc 1022732, Int.ofNat 1018689, Int.negSucc 363431, Int.negSucc 85034,
    Int.ofNat 657202, Int.negSucc 910594, Int.ofNat 70339, Int.ofNat 677791, Int.negSucc 346490, Int.negSucc 203818, Int.ofNat 208252, Int.ofNat 10697,
    Int.negSucc 66219, Int.ofNat 13614, Int.ofNat 12541, Int.negSucc 5678, Int.negSucc 1195, Int.ofNat 1226, Int.negSucc 52, Int.negSucc 166,
    Int.ofNat 37, Int.ofNat 13, Int.negSucc 6, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 231887, Int.ofNat 420060, Int.negSucc 411335, Int.ofNat 293645, Int.negSucc 254697, Int.ofNat 47256, Int.negSucc 2169, Int.negSucc 287233,
    Int.ofNat 314457, Int.negSucc 625601, Int.ofNat 623039, Int.negSucc 825032, Int.ofNat 803852, Int.negSucc 739200, Int.ofNat 705507, Int.negSucc 342410,
    Int.ofNat 228688, Int.ofNat 171435, Int.negSucc 441874, Int.ofNat 468396, Int.negSucc 636873, Int.ofNat 303486, Int.ofNat 100863, Int.negSucc 245655,
    Int.ofNat 548238, Int.negSucc 377501, Int.negSucc 339835, Int.ofNat 475818, Int.ofNat 16650, Int.negSucc 240309, Int.ofNat 64573, Int.ofNat 67414,
    Int.negSucc 36525, Int.negSucc 9780, Int.ofNat 10917, Int.negSucc 146, Int.negSucc 2097, Int.ofNat 421, Int.ofNat 261, Int.negSucc 107,
    Int.negSucc 17, Int.ofNat 16, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LHA_l3d_c4_snd_p2 : List (List Int) := [
  [
    Int.ofNat 728073, Int.negSucc 1332677, Int.ofNat 1399321, Int.negSucc 1194313, Int.ofNat 1212950, Int.negSucc 897147, Int.ofNat 859176, Int.negSucc 426724,
    Int.ofNat 310326, Int.ofNat 177647, Int.negSucc 392687, Int.ofNat 776060, Int.negSucc 1063698, Int.ofNat 1128292, Int.negSucc 1333511, Int.ofNat 987530,
    Int.negSucc 814288, Int.ofNat 289616, Int.ofNat 357663, Int.negSucc 608799, Int.ofNat 1034393, Int.negSucc 830165, Int.ofNat 167998, Int.ofNat 203922,
    Int.negSucc 747147, Int.ofNat 805490, Int.ofNat 159487, Int.negSucc 717440, Int.ofNat 210649, Int.ofNat 274326, Int.negSucc 171498, Int.negSucc 47383,
    Int.ofNat 64166, Int.negSucc 2780, Int.negSucc 14563, Int.ofNat 3703, Int.ofNat 2025, Int.negSucc 1035, Int.negSucc 124, Int.ofNat 170,
    Int.negSucc 13, Int.negSucc 18, Int.ofNat 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 271325, Int.ofNat 499458, Int.negSucc 540581, Int.ofNat 493633, Int.negSucc 525252, Int.ofNat 467148, Int.negSucc 471245, Int.ofNat 394336,
    Int.negSucc 345686, Int.ofNat 250046, Int.negSucc 130949, Int.ofNat 31964, Int.ofNat 137263, Int.negSucc 209040, Int.ofNat 340317, Int.negSucc 351748,
    Int.ofNat 320266, Int.negSucc 253787, Int.ofNat 49039, Int.ofNat 74064, Int.negSucc 214578, Int.ofNat 286842, Int.negSucc 148066, Int.ofNat 24498,
    Int.ofNat 106473, Int.negSucc 232731, Int.ofNat 100222, Int.ofNat 130044, Int.negSucc 124415, Int.negSucc 17473, Int.ofNat 58173, Int.negSucc 11288,
    Int.negSucc 14937, Int.ofNat 6921, Int.ofNat 1937, Int.negSucc 1945, Int.ofNat 50, Int.ofNat 333, Int.negSucc 76, Int.negSucc 33,
    Int.ofNat 16, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 161542, Int.ofNat 294931, Int.negSucc 312219, Int.ofNat 268676, Int.negSucc 275787, Int.ofNat 210987, Int.negSucc 204301, Int.ofNat 116736,
    Int.negSucc 89495, Int.negSucc 9297, Int.ofNat 62509, Int.negSucc 141621, Int.ofNat 213172, Int.negSucc 230896, Int.ofNat 281914, Int.negSucc 219101,
    Int.ofNat 181885, Int.negSucc 79426, Int.negSucc 62312, Int.ofNat 120863, Int.negSucc 211999, Int.ofNat 183059, Int.negSucc 45787, Int.negSucc 35430,
    Int.ofNat 146344, Int.negSucc 171774, Int.negSucc 16517, Int.ofNat 144450, Int.negSucc 52910, Int.negSucc 51463, Int.ofNat 37905, Int.ofNat 7186,
    Int.negSucc 13370, Int.ofNat 1328, Int.ofNat 2862, Int.negSucc 900, Int.negSucc 360, Int.ofNat 226, Int.ofNat 13, Int.negSucc 34,
    Int.ofNat 4, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 557075, Int.ofNat 1020180, Int.negSucc 1055007, Int.ofNat 876090, Int.negSucc 868081, Int.ofNat 578139, Int.negSucc 533832, Int.ofNat 132079,
    Int.negSucc 49772, Int.negSucc 398547, Int.ofNat 525923, Int.negSucc 860446, Int.ofNat 1023992, Int.negSucc 1036890, Int.ofNat 1147495, Int.negSucc 764616,
    Int.ofNat 609741, Int.negSucc 96698, Int.negSucc 424257, Int.ofNat 591635, Int.negSucc 936231, Int.ofNat 650618, Int.negSucc 56320, Int.negSucc 239990,
    Int.ofNat 722206, Int.negSucc 673304, Int.negSucc 264346, Int.ofNat 667025, Int.negSucc 118106, Int.negSucc 283690, Int.ofNat 134810, Int.ofNat 61784,
    Int.negSucc 56539, Int.negSucc 3162, Int.ofNat 14126, Int.negSucc 2296, Int.negSucc 2248, Int.ofNat 829, Int.ofNat 203, Int.negSucc 155,
    Int.negSucc 0, Int.ofNat 19, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 732138, Int.negSucc 1344692, Int.ofNat 1420927, Int.negSucc 1237845, Int.ofNat 1272641, Int.negSucc 998365, Int.ofNat 973334, Int.negSucc 597286,
    Int.ofNat 479046, Int.negSucc 46221, Int.negSucc 192982, Int.ofNat 551992, Int.negSucc 880742, Int.ofNat 982669, Int.negSucc 1227637, Int.ofNat 978020,
    Int.negSucc 832498, Int.ofNat 392180, Int.ofNat 229095, Int.negSucc 502956, Int.ofNat 922728, Int.negSucc 817119, Int.ofNat 229160, Int.ofNat 134519,
    Int.negSucc 637972, Int.ofNat 764162, Int.ofNat 56757, Int.negSucc 628901, Int.ofNat 239895, Int.ofNat 219423, Int.negSucc 167490, Int.negSucc 28645,
    Int.ofNat 58248, Int.negSucc 6576, Int.negSucc 12279, Int.ofNat 4064, Int.ofNat 1499, Int.negSucc 999, Int.negSucc 44, Int.ofNat 151,
    Int.negSucc 21, Int.negSucc 14, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 638632, Int.negSucc 1166585, Int.ofNat 1198559, Int.negSucc 975750, Int.ofNat 953342, Int.negSucc 586993, Int.ofNat 525579, Int.negSucc 18327,
    Int.negSucc 74776, Int.ofNat 635172, Int.negSucc 762096, Int.ofNat 1167479, Int.negSucc 1322496, Int.ofNat 1308541, Int.negSucc 1404227, Int.ofNat 887027,
    Int.negSucc 687634, Int.ofNat 29516, Int.ofNat 589813, Int.negSucc 764363, Int.ofNat 1166151, Int.negSucc 758289, Int.ofNat 16147, Int.ofNat 330890,
    Int.negSucc 918431, Int.ofNat 807665, Int.ofNat 386821, Int.negSucc 838116, Int.ofNat 112038, Int.ofNat 370305, Int.negSucc 158095, Int.negSucc 86105,
    Int.ofNat 69719, Int.ofNat 6693, Int.negSucc 18065, Int.ofNat 2348, Int.ofNat 3005, Int.negSucc 981, Int.negSucc 297, Int.ofNat 194,
    Int.ofNat 6, Int.negSucc 24, Int.ofNat 3, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1063393, Int.ofNat 1950911, Int.negSucc 2047497, Int.ofNat 1756633, Int.negSucc 1785862, Int.ofNat 1336774, Int.negSucc 1284614, Int.ofNat 666572,
    Int.negSucc 499215, Int.negSucc 203071, Int.ofNat 517138, Int.negSucc 1076139, Int.ofNat 1500285, Int.negSucc 1607615, Int.ofNat 1916177, Int.negSucc 1433618,
    Int.ofNat 1194005, Int.negSucc 444212, Int.negSucc 488611, Int.ofNat 860704, Int.negSucc 1485329, Int.ofNat 1204828, Int.negSucc 259278, Int.negSucc 280942,
    Int.ofNat 1072690, Int.negSucc 1166670, Int.negSucc 218776, Int.ofNat 1030007, Int.negSucc 308903, Int.negSucc 390817, Int.ofNat 247949, Int.ofNat 66280,
    Int.negSucc 92184, Int.ofNat 4523, Int.ofNat 20793, Int.negSucc 5415, Int.negSucc 2862, Int.ofNat 1495, Int.ofNat 168, Int.negSucc 245,
    Int.ofNat 20, Int.ofNat 26, Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 113114, Int.ofNat 202989, Int.negSucc 192643, Int.ofNat 122461, Int.negSucc 93533, Int.negSucc 32448, Int.ofNat 62368, Int.negSucc 237810,
    Int.ofNat 250129, Int.negSucc 436170, Int.ofNat 420620, Int.negSucc 535488, Int.ofNat 500870, Int.negSucc 448381, Int.ofNat 408807, Int.negSucc 174061,
    Int.ofNat 102781, Int.ofNat 144010, Int.negSucc 291566, Int.ofNat 291498, Int.negSucc 378520, Int.ofNat 156318, Int.ofNat 85144, Int.negSucc 160662,
    Int.ofNat 333802, Int.negSucc 210004, Int.negSucc 227738, Int.ofNat 285823, Int.ofNat 25684, Int.negSucc 150338, Int.ofNat 33926, Int.ofNat 44145,
    Int.negSucc 21369, Int.negSucc 7043, Int.ofNat 6692, Int.ofNat 142, Int.negSucc 1336, Int.ofNat 227, Int.ofNat 175, Int.negSucc 64,
    Int.negSucc 12, Int.ofNat 10, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def cd_LHA_l3d_c4_snd_p3 : List (List Int) := [
  [
    Int.ofNat 687566, Int.negSucc 1259857, Int.ofNat 1315271, Int.negSucc 1113785, Int.ofNat 1121748, Int.negSucc 804640, Int.ofNat 762602, Int.negSucc 325490,
    Int.ofNat 219171, Int.ofNat 272969, Int.negSucc 459300, Int.ofNat 839679, Int.negSucc 1086687, Int.ofNat 1134251, Int.negSucc 1309050, Int.ofNat 934363,
    Int.negSucc 763800, Int.ofNat 221908, Int.ofNat 397791, Int.negSucc 624863, Int.ofNat 1035815, Int.negSucc 788723, Int.ofNat 129161, Int.ofNat 226365,
    Int.negSucc 768740, Int.ofNat 783766, Int.ofNat 211359, Int.negSucc 726281, Int.ofNat 179733, Int.ofNat 289894, Int.negSucc 162912, Int.negSucc 55540,
    Int.ofNat 63562, Int.negSucc 351, Int.negSucc 14977, Int.ofNat 3256, Int.ofNat 2203, Int.negSucc 990, Int.negSucc 162, Int.ofNat 171,
    Int.negSucc 8, Int.negSucc 19, Int.ofNat 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 144984, Int.ofNat 267955, Int.negSucc 289626, Int.ofNat 266352, Int.negSucc 283619, Int.ofNat 254935, Int.negSucc 257979, Int.ofNat 219283,
    Int.negSucc 194289, Int.ofNat 144708, Int.negSucc 81699, Int.ofNat 28355, Int.ofNat 62482, Int.negSucc 103801, Int.ofNat 175990, Int.negSucc 186418,
    Int.ofNat 172982, Int.negSucc 140049, Int.ofNat 33054, Int.ofNat 34207, Int.negSucc 111019, Int.ofNat 152578, Int.negSucc 82242, Int.ofNat 16025,
    Int.ofNat 55277, Int.negSucc 123478, Int.ofNat 54827, Int.ofNat 67374, Int.negSucc 66311, Int.negSucc 8216, Int.ofNat 30647, Int.negSucc 6326,
    Int.negSucc 7769, Int.ofNat 3731, Int.ofNat 977, Int.negSucc 1035, Int.ofNat 37, Int.ofNat 175, Int.negSucc 42, Int.negSucc 17,
    Int.ofNat 9, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 248865, Int.ofNat 455302, Int.negSucc 472419, Int.ofNat 393771, Int.negSucc 392047, Int.ofNat 265931, Int.negSucc 247190, Int.ofNat 73117,
    Int.negSucc 35387, Int.negSucc 158798, Int.ofNat 219238, Int.negSucc 364853, Int.ofNat 442804, Int.negSucc 450719, Int.ofNat 503525, Int.negSucc 341390,
    Int.ofNat 272939, Int.negSucc 52703, Int.negSucc 178668, Int.ofNat 255123, Int.negSucc 406777, Int.ofNat 289608, Int.negSucc 30457, Int.negSucc 100850,
    Int.ofNat 309907, Int.negSucc 296098, Int.negSucc 105925, Int.ofNat 288316, Int.negSucc 56666, Int.negSucc 120609, Int.ofNat 60079, Int.ofNat 25445,
    Int.negSucc 24679, Int.negSucc 954, Int.ofNat 6068, Int.negSucc 1075, Int.negSucc 946, Int.ofNat 368, Int.ofNat 81, Int.negSucc 67,
    Int.ofNat 0, Int.ofNat 8, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 114957, Int.negSucc 211307, Int.ofNat 223488, Int.negSucc 195402, Int.ofNat 201285, Int.negSucc 159401, Int.ofNat 155851, Int.negSucc 98365,
    Int.ofNat 79842, Int.negSucc 13365, Int.negSucc 24705, Int.ofNat 80467, Int.negSucc 133074, Int.ofNat 150154, Int.negSucc 189694, Int.ofNat 153139,
    Int.negSucc 131197, Int.ofNat 64319, Int.ofNat 32394, Int.negSucc 76022, Int.ofNat 141872, Int.negSucc 127886, Int.ofNat 37651, Int.ofNat 19254,
    Int.negSucc 97389, Int.ofNat 118868, Int.ofNat 6350, Int.negSucc 96426, Int.ofNat 38341, Int.ofNat 33041, Int.negSucc 26160, Int.negSucc 4026,
    Int.ofNat 8985, Int.negSucc 1125, Int.negSucc 1868, Int.ofNat 646, Int.ofNat 222, Int.negSucc 155, Int.negSucc 4, Int.ofNat 23,
    Int.negSucc 3, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 50208, Int.negSucc 91591, Int.ofNat 93944, Int.negSucc 75933, Int.ofNat 73859, Int.negSucc 44166, Int.ofNat 39064, Int.ofNat 1997,
    Int.negSucc 9328, Int.ofNat 54520, Int.negSucc 64091, Int.ofNat 96441, Int.negSucc 107877, Int.ofNat 105987, Int.negSucc 112720, Int.ofNat 70073,
    Int.negSucc 53744, Int.ofNat 284, Int.ofNat 49045, Int.negSucc 62320, Int.ofNat 94004, Int.negSucc 59974, Int.ofNat 38, Int.ofNat 27434,
    Int.negSucc 74382, Int.ofNat 64387, Int.ofNat 32391, Int.negSucc 67696, Int.ofNat 8290, Int.ofNat 30207, Int.negSucc 12537, Int.negSucc 7134,
    Int.ofNat 5606, Int.ofNat 597, Int.negSucc 1466, Int.ofNat 178, Int.ofNat 246, Int.negSucc 78, Int.negSucc 24, Int.ofNat 15,
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 43014, Int.ofNat 78906, Int.negSucc 82801, Int.ofNat 70999, Int.negSucc 72160, Int.ofNat 53926, Int.negSucc 51800, Int.ofNat 26709,
    Int.negSucc 19945, Int.negSucc 8552, Int.ofNat 21220, Int.negSucc 43874, Int.ofNat 60974, Int.negSucc 65261, Int.ofNat 77692, Int.negSucc 58025,
    Int.ofNat 48292, Int.negSucc 17828, Int.negSucc 19958, Int.ofNat 34986, Int.negSucc 60277, Int.ofNat 48783, Int.negSucc 10406, Int.negSucc 11476,
    Int.ofNat 43582, Int.negSucc 47278, Int.negSucc 9013, Int.ofNat 41820, Int.negSucc 12455, Int.negSucc 15901, Int.ofNat 10040, Int.ofNat 2711,
    Int.negSucc 3739, Int.ofNat 177, Int.ofNat 845, Int.negSucc 218, Int.negSucc 116, Int.ofNat 60, Int.ofNat 6, Int.negSucc 9,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2859, Int.ofNat 5115, Int.negSucc 4820, Int.ofNat 2964, Int.negSucc 2175, Int.negSucc 1164, Int.ofNat 1967, Int.negSucc 6613,
    Int.ofNat 6920, Int.negSucc 11831, Int.ofNat 11354, Int.negSucc 14354, Int.ofNat 13337, Int.negSucc 11878, Int.ofNat 10739, Int.negSucc 4453,
    Int.ofNat 2549, Int.ofNat 4002, Int.negSucc 7837, Int.ofNat 7759, Int.negSucc 9989, Int.ofNat 4014, Int.ofNat 2368, Int.negSucc 4314,
    Int.ofNat 8845, Int.negSucc 5473, Int.negSucc 6130, Int.ofNat 7557, Int.ofNat 750, Int.negSucc 4003, Int.ofNat 875, Int.ofNat 1184,
    Int.negSucc 562, Int.negSucc 191, Int.ofNat 177, Int.ofNat 4, Int.negSucc 35, Int.ofNat 5, Int.ofNat 4, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9999, Int.negSucc 18314, Int.ofNat 19104, Int.negSucc 16134, Int.ofNat 16223, Int.negSucc 11537, Int.ofNat 10903, Int.negSucc 4445,
    Int.ofNat 2902, Int.ofNat 4354, Int.negSucc 7024, Int.ofNat 12602, Int.negSucc 16127, Int.ofNat 16756, Int.negSucc 19233, Int.ofNat 13616,
    Int.negSucc 11087, Int.ofNat 3056, Int.ofNat 6008, Int.negSucc 9275, Int.ofNat 15267, Int.negSucc 11504, Int.ofNat 1777, Int.ofNat 3413,
    Int.negSucc 11376, Int.ofNat 11479, Int.ofNat 3251, Int.negSucc 10723, Int.ofNat 2566, Int.ofNat 4313, Int.negSucc 2378, Int.negSucc 840,
    Int.ofNat 935, Int.ofNat 1, Int.negSucc 221, Int.ofNat 46, Int.ofNat 32, Int.negSucc 14, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3d_c4_snd_p4 : List (List Int) := [
  [
    Int.negSucc 1473, Int.ofNat 2723, Int.negSucc 2946, Int.ofNat 2712, Int.negSucc 2891, Int.ofNat 2606, Int.negSucc 2639, Int.ofNat 2256,
    Int.negSucc 2001, Int.ofNat 1507, Int.negSucc 861, Int.ofNat 325, Int.ofNat 606, Int.negSucc 1030, Int.ofNat 1770, Int.negSucc 1893,
    Int.ofNat 1759, Int.negSucc 1440, Int.ofNat 356, Int.ofNat 329, Int.negSucc 1107, Int.ofNat 1548, Int.negSucc 845, Int.ofNat 174,
    Int.ofNat 539, Int.negSucc 1246, Int.ofNat 578, Int.ofNat 667, Int.negSucc 680, Int.negSucc 72, Int.ofNat 310, Int.negSucc 68,
    Int.negSucc 77, Int.ofNat 38, Int.ofNat 9, Int.negSucc 10, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1490, Int.ofNat 2724, Int.negSucc 2821, Int.ofNat 2338, Int.negSucc 2318, Int.ofNat 1539, Int.negSucc 1419, Int.ofNat 343,
    Int.negSucc 118, Int.negSucc 1077, Int.ofNat 1425, Int.negSucc 2313, Int.ofNat 2757, Int.negSucc 2784, Int.ofNat 3079, Int.negSucc 2052,
    Int.ofNat 1627, Int.negSucc 258, Int.negSucc 1143, Int.ofNat 1589, Int.negSucc 2503, Int.ofNat 1744, Int.negSucc 148, Int.negSucc 643,
    Int.ofNat 1921, Int.negSucc 1799, Int.negSucc 694, Int.ofNat 1779, Int.negSucc 322, Int.negSucc 754, Int.ofNat 362, Int.ofNat 163,
    Int.negSucc 151, Int.negSucc 7, Int.ofNat 37, Int.negSucc 6, Int.negSucc 5, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 525, Int.negSucc 966, Int.ofNat 1021, Int.negSucc 891, Int.ofNat 917, Int.negSucc 722, Int.ofNat 705, Int.negSucc 438,
    Int.ofNat 353, Int.negSucc 46, Int.negSucc 127, Int.ofNat 383, Int.negSucc 621, Int.ofNat 697, Int.negSucc 875, Int.ofNat 701,
    Int.negSucc 598, Int.ofNat 287, Int.ofNat 157, Int.negSucc 355, Int.ofNat 656, Int.negSucc 586, Int.ofNat 168, Int.ofNat 92,
    Int.negSucc 452, Int.ofNat 546, Int.ofNat 35, Int.negSucc 446, Int.ofNat 173, Int.ofNat 154, Int.negSucc 120, Int.negSucc 19,
    Int.ofNat 41, Int.negSucc 4, Int.negSucc 8, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 121, Int.negSucc 221, Int.ofNat 225, Int.negSucc 178, Int.ofNat 170, Int.negSucc 91, Int.ofNat 77, Int.ofNat 32,
    Int.negSucc 49, Int.ofNat 168, Int.negSucc 187, Int.ofNat 270, Int.negSucc 291, Int.ofNat 281, Int.negSucc 291, Int.ofNat 172,
    Int.negSucc 128, Int.negSucc 15, Int.ofNat 140, Int.negSucc 168, Int.ofNat 247, Int.negSucc 148, Int.negSucc 9, Int.ofNat 78,
    Int.negSucc 199, Int.ofNat 163, Int.ofNat 96, Int.negSucc 179, Int.ofNat 15, Int.ofNat 82, Int.negSucc 31, Int.negSucc 20,
    Int.ofNat 14, Int.ofNat 2, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 93, Int.ofNat 171, Int.negSucc 179, Int.ofNat 153, Int.negSucc 155, Int.ofNat 115, Int.negSucc 110, Int.ofNat 54,
    Int.negSucc 39, Int.negSucc 23, Int.ofNat 50, Int.negSucc 100, Int.ofNat 137, Int.negSucc 145, Int.ofNat 171, Int.negSucc 126,
    Int.ofNat 104, Int.negSucc 36, Int.negSucc 46, Int.ofNat 78, Int.negSucc 133, Int.ofNat 106, Int.negSucc 21, Int.negSucc 26,
    Int.ofNat 97, Int.negSucc 103, Int.negSucc 21, Int.ofNat 93, Int.negSucc 26, Int.negSucc 35, Int.ofNat 21, Int.ofNat 6,
    Int.negSucc 8, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 4, Int.negSucc 5, Int.ofNat 6, Int.negSucc 9, Int.ofNat 10, Int.negSucc 13,
    Int.ofNat 13, Int.negSucc 16, Int.ofNat 14, Int.negSucc 15, Int.ofNat 11, Int.negSucc 8, Int.ofNat 5, Int.ofNat 1,
    Int.negSucc 2, Int.ofNat 8, Int.negSucc 9, Int.ofNat 6, Int.negSucc 6, Int.negSucc 0, Int.ofNat 5, Int.negSucc 4,
    Int.ofNat 7, Int.negSucc 1, Int.negSucc 8, Int.ofNat 5, Int.ofNat 2, Int.negSucc 3, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10, Int.negSucc 19, Int.ofNat 19, Int.negSucc 16, Int.ofNat 16, Int.negSucc 11, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 2, Int.ofNat 5, Int.negSucc 8, Int.ofNat 14, Int.negSucc 17, Int.ofNat 18, Int.negSucc 20, Int.ofNat 14,
    Int.negSucc 11, Int.ofNat 2, Int.ofNat 6, Int.negSucc 10, Int.ofNat 16, Int.negSucc 12, Int.ofNat 1, Int.ofNat 3,
    Int.negSucc 12, Int.ofNat 12, Int.ofNat 3, Int.negSucc 11, Int.ofNat 2, Int.ofNat 4, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LHA_l3d_c4_snd_p5 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3d_c4_snd_p6 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

def cd_LHA_l3d_c4_snd_M : List (List Int) := cd_LHA_l3d_c4_snd_p0 ++ cd_LHA_l3d_c4_snd_p1 ++ cd_LHA_l3d_c4_snd_p2 ++ cd_LHA_l3d_c4_snd_p3 ++ cd_LHA_l3d_c4_snd_p4 ++ cd_LHA_l3d_c4_snd_p5 ++ cd_LHA_l3d_c4_snd_p6
def cd_LHA_l3d_c4_snd : List (List Int) × Nat := (cd_LHA_l3d_c4_snd_M, 847238)

def cd_LHA_l3d_c4 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LHA_l3d_c4_fst, cd_LHA_l3d_c4_snd)
theorem cert_cd_LHA_l3d_c4 :
    bTube2DPairEq (fBuildCdChunk false false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      cd_LHA_l3d_c4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Cd_l3b4

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l3b_c5_fst_p0 : List (List Int) := [
  [
    Int.negSucc 3205307580850, Int.ofNat 2966572112203, Int.ofNat 3588540134757, Int.negSucc 6260610363907, Int.ofNat 2852346203673, Int.ofNat 2122541013898, Int.negSucc 3730222533972, Int.ofNat 1997836382292,
    Int.ofNat 33048910947, Int.negSucc 694482357392, Int.ofNat 451548514119, Int.negSucc 139033567736, Int.ofNat 13371839883, Int.ofNat 6419212073, Int.negSucc 3216745735, Int.ofNat 751027835,
    Int.negSucc 105344900, Int.ofNat 7087895, Int.negSucc 2613137, Int.ofNat 1641728, Int.ofNat 607890, Int.ofNat 1270354, Int.negSucc 193662, Int.negSucc 3273596,
    Int.ofNat 1853896, Int.ofNat 1274367, Int.negSucc 1863331, Int.ofNat 989645, Int.ofNat 327529, Int.negSucc 917132, Int.ofNat 315223, Int.ofNat 175081,
    Int.negSucc 60309, Int.negSucc 18667, Int.negSucc 72944, Int.ofNat 17742, Int.ofNat 96513, Int.ofNat 91711, Int.negSucc 287704, Int.negSucc 195824,
    Int.ofNat 559794, Int.ofNat 395061, Int.negSucc 331551, Int.negSucc 3454894, Int.ofNat 11407190, Int.negSucc 30760336, Int.ofNat 28572112, Int.ofNat 199795190,
    Int.negSucc 928199270, Int.ofNat 1856492649, Int.negSucc 1673193967, Int.negSucc 893756550, Int.ofNat 5236767737, Int.negSucc 8936738995, Int.ofNat 10271142942, Int.negSucc 9912277338
],
  [
    Int.negSucc 815222427917, Int.ofNat 1368556593570, Int.negSucc 199009666792, Int.negSucc 1519406116625, Int.ofNat 1993978241232, Int.negSucc 644935551742, Int.negSucc 841085375556, Int.ofNat 1042149859512,
    Int.negSucc 385222773537, Int.negSucc 125533691974, Int.ofNat 209387050021, Int.negSucc 113371293081, Int.ofNat 36271323199, Int.negSucc 7423228548, Int.ofNat 912183306, Int.negSucc 36971288,
    Int.negSucc 7294035, Int.ofNat 714804, Int.negSucc 1119148, Int.ofNat 584985, Int.ofNat 424011, Int.ofNat 602036, Int.negSucc 20351, Int.negSucc 1631071,
    Int.ofNat 781268, Int.ofNat 753529, Int.negSucc 970012, Int.ofNat 434985, Int.ofNat 272178, Int.negSucc 465631, Int.ofNat 99980, Int.ofNat 85087,
    Int.ofNat 2945, Int.ofNat 4530, Int.negSucc 60402, Int.negSucc 30545, Int.ofNat 58532, Int.ofNat 172759, Int.negSucc 129635, Int.negSucc 392740,
    Int.ofNat 136802, Int.ofNat 682117, Int.ofNat 35510, Int.ofNat 2250796, Int.negSucc 22000445, Int.ofNat 91075498, Int.negSucc 262420436, Int.ofNat 417351206,
    Int.ofNat 109579756, Int.negSucc 2181094911, Int.ofNat 5246379862, Int.negSucc 6586223233, Int.ofNat 3846365037, Int.ofNat 1739423126, Int.negSucc 6499354244, Int.ofNat 8519117865
],
  [
    Int.ofNat 5346584309910, Int.negSucc 3747531598283, Int.negSucc 8159801971157, Int.ofNat 10585644085542, Int.negSucc 2278012215936, Int.negSucc 5856123989571, Int.ofNat 6432133274599, Int.negSucc 2288739641067,
    Int.negSucc 823865241587, Int.ofNat 1257612473283, Int.negSucc 567998709305, Int.ofNat 79269602608, Int.ofNat 41992275753, Int.negSucc 28418807794, Int.ofNat 8749713442, Int.negSucc 1698627194,
    Int.ofNat 213907839, Int.negSucc 14038014, Int.ofNat 3384154, Int.negSucc 2303741, Int.negSucc 522629, Int.negSucc 1464073, Int.ofNat 283697, Int.ofNat 3755058,
    Int.negSucc 2300154, Int.negSucc 1305358, Int.ofNat 2080807, Int.negSucc 1207156, Int.negSucc 213742, Int.ofNat 1021085, Int.negSucc 470823, Int.negSucc 180028,
    Int.ofNat 142911, Int.ofNat 33582, Int.ofNat 41053, Int.negSucc 114493, Int.negSucc 105890, Int.ofNat 197121, Int.ofNat 381469, Int.negSucc 434699,
    Int.negSucc 979600, Int.ofNat 586750, Int.ofNat 875629, Int.ofNat 12034818, Int.negSucc 69487684, Int.ofNat 251368749, Int.negSucc 592744296, Int.ofNat 404776729,
    Int.ofNat 2259682262, Int.negSucc 8485843442, Int.ofNat 14279884661, Int.negSucc 11351973091, Int.negSucc 3723518625, Int.ofNat 23145374520, Int.negSucc 35711282829, Int.ofNat 39019487117
],
  [
    Int.ofNat 5349175900336, Int.negSucc 3919827587996, Int.negSucc 7855098116536, Int.ofNat 10570606083032, Int.negSucc 2631638980768, Int.negSucc 5529556973149, Int.ofNat 6405178312035, Int.negSucc 2438347659188,
    Int.negSucc 714592024628, Int.ofNat 1243760963474, Int.negSucc 594404728563, Int.ofNat 100933575783, Int.ofNat 32892671036, Int.negSucc 25919031056, Int.ofNat 8273664447, Int.negSucc 1636172381,
    Int.ofNat 208624967, Int.negSucc 13784317, Int.ofNat 3480337, Int.negSucc 2306063, Int.negSucc 611676, Int.negSucc 1500951, Int.ofNat 232287, Int.ofNat 3929284,
    Int.negSucc 2311773, Int.negSucc 1437303, Int.ofNat 2199888, Int.negSucc 1226239, Int.negSucc 284944, Int.ofNat 1065289, Int.negSucc 465748, Int.negSucc 176486,
    Int.ofNat 137224, Int.ofNat 23493, Int.ofNat 51817, Int.negSucc 112892, Int.negSucc 110119, Int.ofNat 183657, Int.ofNat 382169, Int.negSucc 388017,
    Int.negSucc 966954, Int.ofNat 500608, Int.ofNat 856559, Int.ofNat 11290870, Int.negSucc 64155632, Int.ofNat 230480812, Int.negSucc 536899061, Int.ofNat 333526344,
    Int.ofNat 2171257463, Int.negSucc 7907499665, Int.ofNat 13087193627, Int.negSucc 10067549286, Int.negSucc 4138471861, Int.ofNat 22155226969, Int.negSucc 33655088370, Int.ofNat 36578514291
],
  [
    Int.negSucc 900243974660, Int.ofNat 1186348764673, Int.ofNat 368545788515, Int.negSucc 1716333204359, Int.ofNat 1530096980591, Int.negSucc 84440359169, Int.negSucc 986093072915, Int.ofNat 867853056578,
    Int.negSucc 216443702013, Int.negSucc 166132563807, Int.ofNat 181395538321, Int.negSucc 83970081808, Int.ofNat 22670251835, Int.negSucc 3406434964, Int.ofNat 91856809, Int.ofNat 79787836,
    Int.negSucc 18332005, Int.ofNat 1301725, Int.negSucc 1049397, Int.ofNat 630008, Int.ofNat 302514, Int.ofNat 586967, Int.negSucc 105343, Int.negSucc 1465985,
    Int.ofNat 822221, Int.ofNat 588316, Int.negSucc 843411, Int.ofNat 437884, Int.ofNat 172968, Int.negSucc 426124, Int.ofNat 114388, Int.ofNat 95587,
    Int.negSucc 5014, Int.negSucc 11326, Int.negSucc 44952, Int.negSucc 27276, Int.ofNat 47796, Int.ofNat 153946, Int.negSucc 122934, Int.negSucc 322438,
    Int.ofNat 153500, Int.ofNat 544555, Int.ofNat 14900, Int.ofNat 980609, Int.negSucc 13017094, Int.ofNat 55941444, Int.negSucc 168959427, Int.ofNat 300060044,
    Int.negSucc 45392660, Int.negSucc 1201346523, Int.ofNat 3243199570, Int.negSucc 4450683420, Int.ofNat 3196211195, Int.ofNat 16488142, Int.negSucc 2988942476, Int.ofNat 4371263889
],
  [
    Int.negSucc 5123544350854, Int.ofNat 4905599080107, Int.ofNat 5439803785569, Int.negSucc 9987971645914, Int.ofNat 4897874972597, Int.ofNat 3076424414858, Int.negSucc 5933679766344, Int.ofNat 3336083331170,
    Int.negSucc 52568119641, Int.negSucc 1096141723980, Int.ofNat 746834818871, Int.negSucc 242991309994, Int.ofNat 30128077749, Int.ofNat 7847936413, Int.negSucc 4680766526, Int.ofNat 1139742620,
    Int.negSucc 163227477, Int.ofNat 11094102, Int.negSucc 4259199, Int.ofNat 2611128, Int.ofNat 1061035, Int.ofNat 2053859, Int.negSucc 245410, Int.negSucc 5386267,
    Int.ofNat 2950677, Int.ofNat 2168108, Int.negSucc 3087000, Int.ofNat 1590572, Int.ofNat 598652, Int.negSucc 1502064, Int.ofNat 494147, Int.ofNat 271346,
    Int.negSucc 89587, Int.negSucc 17486, Int.negSucc 126205, Int.ofNat 29681, Int.ofNat 153494, Int.ofNat 149727, Int.negSucc 449303, Int.negSucc 339690,
    Int.ofNat 870365, Int.ofNat 681677, Int.negSucc 508283, Int.negSucc 4857311, Int.ofNat 13820592, Int.negSucc 32163807, Int.ofNat 1198443, Int.ofNat 371755608,
    Int.negSucc 1397120620, Int.ofNat 2478585111, Int.negSucc 1705673597, Int.negSucc 2422649560, Int.ofNat 8601263290, Int.negSucc 13342644538, Int.ofNat 14613241612, Int.negSucc 13744228690
],
  [
    Int.negSucc 1906795690184, Int.ofNat 2439979691147, Int.ofNat 912337433982, Int.negSucc 3644347911339, Int.ofNat 3092316255393, Int.negSucc 40954508576, Int.negSucc 2100375186026, Int.ofNat 1776145205660,
    Int.negSucc 413883315508, Int.negSucc 356452850664, Int.ofNat 372366895057, Int.negSucc 168430393135, Int.ofNat 44088317444, Int.negSucc 6137943154, Int.negSucc 11136247, Int.ofNat 196123063,
    Int.negSucc 41286779, Int.ofNat 3111325, Int.negSucc 1997335, Int.ofNat 1069141, Int.ofNat 684672, Int.ofNat 986533, Int.ofNat 9383, Int.negSucc 2743477,
    Int.ofNat 1295672, Int.ofNat 1260794, Int.negSucc 1621094, Int.ofNat 730250, Int.ofNat 445147, Int.negSucc 762284, Int.ofNat 181335, Int.ofNat 116937,
    Int.negSucc 9058, Int.ofNat 15727, Int.negSucc 85489, Int.negSucc 9823, Int.ofNat 68580, Int.ofNat 156943, Int.negSucc 171259, Int.negSucc 380281,
    Int.ofNat 262718, Int.ofNat 677277, Int.negSucc 57009, Int.ofNat 1059917, Int.negSucc 16219566, Int.ofNat 71769226, Int.negSucc 224171934, Int.ofNat 427508440,
    Int.negSucc 171945532, Int.negSucc 1393448834, Int.ofNat 4161181432, Int.negSucc 6091802757, Int.ofNat 4924129976, Int.negSucc 1050348892, Int.negSucc 2776247973, Int.ofNat 4666549600
],
  [
    Int.ofNat 4301702749694, Int.negSucc 2922039253300, Int.negSucc 6733735383732, Int.ofNat 8527832171041, Int.negSucc 1639903637853, Int.negSucc 4892093947052, Int.ofNat 5191724944871, Int.negSucc 1760083158500,
    Int.negSucc 723181901737, Int.ofNat 1020032527520, Int.negSucc 442848345706, Int.ofNat 52000989311, Int.ofNat 38760740933, Int.negSucc 24237145627, Int.ofNat 7301984773, Int.negSucc 1401206701,
    Int.ofNat 175013062, Int.negSucc 11386211, Int.ofNat 2705099, Int.negSucc 1905202, Int.negSucc 356377, Int.negSucc 1203058, Int.ofNat 308494, Int.ofNat 2977358,
    Int.negSucc 1930309, Int.negSucc 962290, Int.ofNat 1629812, Int.negSucc 996512, Int.negSucc 109749, Int.ofNat 820484, Int.negSucc 396479, Int.negSucc 164670,
    Int.ofNat 120909, Int.ofNat 41763, Int.ofNat 28978, Int.negSucc 83002, Int.negSucc 94815, Int.ofNat 131693, Int.ofNat 335872, Int.negSucc 313694,
    Int.negSucc 823947, Int.ofNat 415530, Int.ofNat 712820, Int.ofNat 9922927, Int.negSucc 56583792, Int.ofNat 204158343, Int.negSucc 479369586, Int.ofNat 317288965,
    Int.ofNat 1864453679, Int.negSucc 6927083723, Int.ofNat 11590603386, Int.negSucc 9112541399, Int.negSucc 3241523645, Int.ofNat 19069500831, Int.negSucc 29259017034, Int.ofNat 31906276136
]
]

private def cd_LL_l3b_c5_fst_p1 : List (List Int) := [
  [
    Int.ofNat 5309763076089, Int.negSucc 4214292092737, Int.negSucc 7211843390235, Int.ofNat 10454273979148, Int.negSucc 3279880296423, Int.negSucc 4865423982706, Int.ofNat 6301493907482, Int.negSucc 2701351384239,
    Int.negSucc 502444874531, Int.ofNat 1207967772839, Int.negSucc 639927250668, Int.ofNat 141300969569, Int.ofNat 15335629180, Int.negSucc 20958822616, Int.ofNat 7301462636, Int.negSucc 1504048842,
    Int.ofNat 196793163, Int.negSucc 13068223, Int.ofNat 3726020, Int.negSucc 2422809, Int.negSucc 734915, Int.negSucc 1678449, Int.ofNat 259072, Int.ofNat 4370704,
    Int.negSucc 2533916, Int.negSucc 1640768, Int.ofNat 2464825, Int.negSucc 1346411, Int.negSucc 363610, Int.ofNat 1200798, Int.negSucc 483509, Int.negSucc 211497,
    Int.ofNat 127173, Int.ofNat 25986, Int.ofNat 74314, Int.negSucc 85504, Int.negSucc 132215, Int.ofNat 75607, Int.ofNat 423779, Int.negSucc 156231,
    Int.negSucc 967811, Int.ofNat 115925, Int.ofNat 772629, Int.ofNat 9441467, Int.negSucc 49035036, Int.ofNat 170317297, Int.negSucc 372385389, Int.ofNat 108144837,
    Int.ofNat 1966524833, Int.negSucc 6298870796, Int.ofNat 9632352927, Int.negSucc 6174828545, Int.negSucc 5711986385, Int.ofNat 19764405760, Int.negSucc 28153813835, Int.ofNat 29892779605
],
  [
    Int.negSucc 153485626455, Int.ofNat 164673871570, Int.ofNat 130914784894, Int.negSucc 297041928606, Int.ofNat 182900673835, Int.ofNat 58603573390, Int.negSucc 174919879834, Int.ofNat 115061278194,
    Int.negSucc 12431013935, Int.negSucc 31723384237, Int.ofNat 25256713615, Int.negSucc 9574052214, Int.ofNat 1859098793, Int.negSucc 27119214, Int.negSucc 90157669, Int.ofNat 27547920,
    Int.negSucc 4305847, Int.ofNat 267668, Int.negSucc 182936, Int.ofNat 129767, Int.ofNat 23063, Int.ofNat 122487, Int.negSucc 44967, Int.negSucc 259353,
    Int.ofNat 181944, Int.ofNat 73068, Int.negSucc 136439, Int.ofNat 93843, Int.ofNat 10738, Int.negSucc 77611, Int.ofNat 18217, Int.ofNat 22368,
    Int.ofNat 4392, Int.negSucc 6124, Int.negSucc 2968, Int.negSucc 5971, Int.negSucc 10142, Int.ofNat 30237, Int.ofNat 11793, Int.negSucc 48807,
    Int.negSucc 17505, Int.ofNat 52894, Int.ofNat 51792, Int.negSucc 47949, Int.negSucc 210565, Int.ofNat 887379, Int.negSucc 3364346, Int.ofNat 8090863,
    Int.negSucc 7316027, Int.negSucc 15027845, Int.ofNat 63004478, Int.negSucc 108153926, Int.ofNat 108644673, Int.negSucc 56593687, Int.negSucc 10879115, Int.ofNat 53120135
],
  [
    Int.negSucc 5049422259887, Int.ofNat 4479934430475, Int.ofNat 6003240252201, Int.negSucc 9885699262653, Int.ofNat 4094810016924, Int.ofNat 3715566950184, Int.negSucc 5909755620148, Int.ofNat 2979722951491,
    Int.ofNat 174973134239, Int.negSucc 1109389137817, Int.ofNat 681247298554, Int.negSucc 194367905484, Int.ofNat 10697002545, Int.ofNat 12966170514, Int.negSucc 5612666141, Int.ofNat 1254974678,
    Int.negSucc 172182409, Int.ofNat 11643768, Int.negSucc 3888443, Int.ofNat 2397215, Int.ofNat 912710, Int.ofNat 1800259, Int.negSucc 176197, Int.negSucc 4783179,
    Int.ofNat 2602920, Int.ofNat 1917568, Int.negSucc 2730026, Int.ofNat 1411869, Int.ofNat 519784, Int.negSucc 1313763, Int.ofNat 448867, Int.ofNat 215738,
    Int.negSucc 90898, Int.negSucc 7616, Int.negSucc 95945, Int.ofNat 65986, Int.ofNat 102700, Int.ofNat 5384, Int.negSucc 343941, Int.negSucc 32249,
    Int.ofNat 789067, Int.ofNat 146619, Int.negSucc 548293, Int.negSucc 6911343, Int.ofNat 32296022, Int.negSucc 107272906, Int.ofNat 211948710, Int.ofNat 59612750,
    Int.negSucc 1571162625, Int.ofNat 4382213682, Int.negSucc 6022271263, Int.ofNat 2714936040, Int.ofNat 6043816679, Int.negSucc 15561049810, Int.ofNat 20730800418, Int.negSucc 21429862825
],
  [
    Int.negSucc 3223116162605, Int.ofNat 3100325342485, Int.ofNat 3396086382309, Int.negSucc 6281831155468, Int.ofNat 3112195632725, Int.ofNat 1905667539718, Int.negSucc 3729465481660, Int.ofNat 2112133751330,
    Int.negSucc 43911131769, Int.negSucc 687199607930, Int.ofNat 471526071099, Int.negSucc 154542634299, Int.ofNat 19694716248, Int.ofNat 4728446274, Int.negSucc 2904641801, Int.ofNat 711750849,
    Int.negSucc 102354735, Int.ofNat 7148201, Int.negSucc 2555907, Int.ofNat 1443215, Int.ofNat 734886, Int.ofNat 1121904, Int.ofNat 47115, Int.negSucc 3206010,
    Int.ofNat 1530128, Int.ofNat 1435114, Int.negSucc 1873123, Int.ofNat 865745, Int.ofNat 470330, Int.negSucc 860661, Int.ofNat 255851, Int.ofNat 102868,
    Int.negSucc 46791, Int.ofNat 24612, Int.negSucc 73987, Int.ofNat 56203, Int.ofNat 55997, Int.negSucc 33899, Int.negSucc 180204, Int.ofNat 12964,
    Int.ofNat 448970, Int.ofNat 53593, Int.negSucc 337385, Int.negSucc 3614238, Int.ofNat 16481738, Int.negSucc 53300808, Int.ofNat 98514447, Int.ofNat 68617187,
    Int.negSucc 884734307, Int.ofNat 2312382067, Int.negSucc 2991226078, Int.ofNat 998492434, Int.ofNat 3757434962, Int.negSucc 8712185297, Int.ofNat 11267677957, Int.negSucc 11507279972
],
  [
    Int.ofNat 2668029754120, Int.negSucc 2216940931968, Int.negSucc 3443975820848, Int.ofNat 5240935043558, Int.negSucc 1851791995337, Int.negSucc 2255193573888, Int.ofNat 3149781206140, Int.negSucc 1442721042086,
    Int.negSucc 190519426511, Int.ofNat 599939621356, Int.negSucc 337371456426, Int.ofNat 83768653757, Int.ofNat 2360780077, Int.negSucc 9063168086, Int.ofNat 3388394030, Int.negSucc 718783264,
    Int.ofNat 95610106, Int.negSucc 6207242, Int.ofNat 2087806, Int.negSucc 1445719, Int.negSucc 350362, Int.negSucc 1073413, Int.ofNat 317994, Int.ofNat 2547810,
    Int.negSucc 1659810, Int.negSucc 841354, Int.ofNat 1407499, Int.negSucc 851198, Int.negSucc 131285, Int.ofNat 734061, Int.negSucc 292975, Int.negSucc 178676,
    Int.ofNat 62929, Int.ofNat 44743, Int.ofNat 47583, Int.negSucc 1752, Int.negSucc 92275, Int.negSucc 109241, Int.ofNat 283365, Int.ofNat 188686,
    Int.negSucc 528914, Int.negSucc 360569, Int.ofNat 300558, Int.ofNat 3725161, Int.negSucc 13973422, Int.ofNat 42019941, Int.negSucc 63586042, Int.negSucc 133264801,
    Int.ofNat 901003790, Int.negSucc 2071518342, Int.ofNat 2317830876, Int.negSucc 52005978, Int.negSucc 4469538629, Int.ofNat 8765691618, Int.negSucc 10685825466, Int.ofNat 10612937238
],
  [
    Int.ofNat 4880228301070, Int.negSucc 4701195823059, Int.negSucc 5129769441953, Int.ofNat 9510189492841, Int.negSucc 4723985405345, Int.negSucc 2875616288940, Int.ofNat 5647032308579, Int.negSucc 3202286370077,
    Int.ofNat 68050284218, Int.ofNat 1041940123904, Int.negSucc 715862781234, Int.ofNat 235106978950, Int.negSucc 30230985039, Int.negSucc 7053524907, Int.ofNat 4377915610, Int.negSucc 1074995525,
    Int.ofNat 154540772, Int.negSucc 10473452, Int.ofNat 4104366, Int.negSucc 2537909, Int.negSucc 1010690, Int.negSucc 2004431, Int.ofNat 276272, Int.ofNat 5204934,
    Int.negSucc 2894002, Int.negSucc 2070412, Int.ofNat 2978466, Int.negSucc 1551373, Int.negSucc 558695, Int.ofNat 1459549, Int.negSucc 485119, Int.negSucc 275384,
    Int.ofNat 87975, Int.ofNat 24119, Int.ofNat 124136, Int.negSucc 17996, Int.negSucc 161081, Int.negSucc 178979, Int.ofNat 461685, Int.ofNat 393678,
    Int.negSucc 861499, Int.negSucc 771869, Int.ofNat 484868, Int.ofNat 4322638, Int.negSucc 9872460, Int.ofNat 16908237, Int.ofNat 38510387, Int.negSucc 417565177,
    Int.ofNat 1315610382, Int.negSucc 2033612227, Int.ofNat 833275410, Int.ofNat 3305589026, Int.negSucc 8782755941, Int.ofNat 12459132427, Int.negSucc 12950424052, Int.ofNat 11815615096
],
  [
    Int.ofNat 137119804938, Int.negSucc 1080078320560, Int.ofNat 1572157057576, Int.ofNat 154735660975, Int.negSucc 2091411059244, Int.ofNat 1748714309333, Int.negSucc 7692493814, Int.negSucc 914627794504,
    Int.ofNat 609953492023, Int.negSucc 49858963082, Int.negSucc 165963528879, Int.ofNat 127009862358, Int.negSucc 51590009178, Int.ofNat 13781855193, Int.negSucc 2548201015, Int.ofNat 321748995,
    Int.negSucc 25740791, Int.ofNat 1354459, Int.ofNat 788175, Int.negSucc 292892, Int.negSucc 456377, Int.negSucc 450000, Int.negSucc 70266, Int.ofNat 1331060,
    Int.negSucc 495832, Int.negSucc 728337, Int.ofNat 830552, Int.negSucc 297746, Int.negSucc 320381, Int.ofNat 381368, Int.negSucc 38066, Int.negSucc 58949,
    Int.negSucc 23987, Int.negSucc 19174, Int.ofNat 68319, Int.ofNat 47829, Int.negSucc 59485, Int.negSucc 215327, Int.ofNat 101411, Int.ofNat 507875,
    Int.negSucc 23911, Int.negSucc 878248, Int.negSucc 144337, Int.negSucc 4649929, Int.ofNat 37446738, Int.negSucc 149405278, Int.ofNat 409756898, Int.negSucc 567279434,
    Int.negSucc 485668556, Int.ofNat 3960271237, Int.negSucc 8567221176, Int.ofNat 9726958614, Int.negSucc 4061643605, Int.negSucc 5716890628, Int.ofNat 13422414329, Int.negSucc 16371993841
],
  [
    Int.negSucc 4968000718858, Int.ofNat 3601899334585, Int.ofNat 7365278903293, Int.negSucc 9821923535899, Int.ofNat 2364090902588, Int.ofNat 5210449586182, Int.negSucc 5955734373435, Int.ofNat 2230848965813,
    Int.ofNat 688752539769, Int.negSucc 1158592834846, Int.ofNat 546214157662, Int.negSucc 88868396886, Int.negSucc 32609261348, Int.ofNat 24640668405, Int.negSucc 7792773072, Int.ofNat 1533908484,
    Int.negSucc 194985530, Int.ofNat 12871336, Int.negSucc 3233583, Int.ofNat 2149107, Int.ofNat 541906, Int.ofNat 1411452, Int.negSucc 223085, Int.negSucc 3662186,
    Int.ofNat 2169569, Int.ofNat 1317947, Int.negSucc 2036643, Int.ofNat 1153687, Int.ofNat 257338, Int.negSucc 991032, Int.ofNat 420570, Int.ofNat 163100,
    Int.negSucc 115752, Int.negSucc 21944, Int.negSucc 40554, Int.ofNat 108352, Int.ofNat 63971, Int.negSucc 182258, Int.negSucc 280475, Int.ofNat 401012,
    Int.ofNat 802859, Int.negSucc 583498, Int.negSucc 708363, Int.negSucc 10845001, Int.ofNat 63595453, Int.negSucc 231569794, Int.ofNat 551078762, Int.negSucc 402019135,
    Int.negSucc 2003319462, Int.ofNat 7714542291, Int.negSucc 13152424575, Int.ofNat 10716666156, Int.ofNat 2865733997, Int.negSucc 20583146578, Int.ofNat 32164636419, Int.negSucc 35291460349
]
]

private def cd_LL_l3b_c5_fst_p2 : List (List Int) := [
  [
    Int.negSucc 5131102801117, Int.ofNat 3790745373264, Int.ofNat 7479221815634, Int.negSucc 10136114552875, Int.ofNat 2588308822054, Int.ofNat 5244163306910, Int.negSucc 6138391433327, Int.ofNat 2365998143176,
    Int.ofNat 665201829900, Int.negSucc 1190099261797, Int.ofNat 574731138948, Int.negSucc 100674016969, Int.negSucc 29915869293, Int.ofNat 24410257949, Int.negSucc 7849946177, Int.ofNat 1558087960,
    Int.negSucc 199181250, Int.ofNat 13224953, Int.negSucc 3314992, Int.ofNat 2156566, Int.ofNat 620296, Int.ofNat 1393821, Int.negSucc 161040, Int.negSucc 3735613,
    Int.ofNat 2125454, Int.ofNat 1415910, Int.negSucc 2105768, Int.ofNat 1138518, Int.ofNat 308018, Int.negSucc 1003419, Int.ofNat 433870, Int.ofNat 150694,
    Int.negSucc 130937, Int.negSucc 11763, Int.negSucc 51040, Int.ofNat 117522, Int.ofNat 103362, Int.negSucc 206879, Int.negSucc 354965, Int.ofNat 419744,
    Int.ofNat 919958, Int.negSucc 546886, Int.negSucc 843119, Int.negSucc 10823080, Int.ofNat 62201555, Int.negSucc 223982196, Int.ofNat 524083338, Int.negSucc 337026551,
    Int.negSucc 2077457111, Int.ofNat 7645966273, Int.negSucc 12727733756, Int.ofNat 9905516201, Int.ofNat 3777736383, Int.negSucc 21228190941, Int.ofNat 32424120683, Int.negSucc 35310567153
],
  [
    Int.ofNat 2687874692257, Int.negSucc 2179975073811, Int.negSucc 3566377999183, Int.ofNat 5286284390072, Int.negSucc 1755153597342, Int.negSucc 2375114346918, Int.ofNat 3182605800395, Int.negSucc 1406982714599,
    Int.negSucc 226198863426, Int.ofNat 608854011621, Int.negSucc 331654500832, Int.ofNat 77602501447, Int.ofNat 5239283777, Int.negSucc 9918810560, Int.ofNat 3564214596, Int.negSucc 743981186,
    Int.ofNat 98031937, Int.negSucc 6368192, Int.ofNat 2064884, Int.negSucc 1430158, Int.negSucc 331147, Int.negSucc 1056471, Int.ofNat 305310, Int.ofNat 2507959,
    Int.negSucc 1632167, Int.negSucc 821356, Int.ofNat 1378801, Int.negSucc 840472, Int.negSucc 127089, Int.ofNat 718227, Int.negSucc 282547, Int.negSucc 170382,
    Int.ofNat 57754, Int.ofNat 42082, Int.ofNat 41222, Int.negSucc 9329, Int.negSucc 68052, Int.negSucc 82628, Int.ofNat 235227, Int.ofNat 127155,
    Int.negSucc 476436, Int.negSucc 233048, Int.ofNat 268752, Int.ofNat 4168687, Int.negSucc 18292428, Int.ofNat 60065927, Int.negSucc 115484391, Int.negSucc 50776878,
    Int.ofNat 922023166, Int.negSucc 2500339484, Int.ofNat 3351073695, Int.negSucc 1350837486, Int.negSucc 3708082144, Int.ofNat 9101112382, Int.negSucc 11954129501, Int.ofNat 12275298620
],
  [
    Int.ofNat 3000919334850, Int.negSucc 3936593045025, Int.negSucc 1261061630700, Int.ofNat 5724144624349, Int.negSucc 5066441147590, Int.ofNat 251037371461, Int.ofNat 3288610706294, Int.negSucc 2879498046259,
    Int.ofNat 713543905056, Int.ofNat 552776336520, Int.negSucc 600829845286, Int.ofNat 277325783267, Int.negSucc 74552373908, Int.ofNat 11083732490, Int.negSucc 254508627, Int.negSucc 272841077,
    Int.ofNat 61975796, Int.negSucc 4823724, Int.ofNat 3196993, Int.negSucc 1637108, Int.negSucc 1135178, Int.negSucc 1565857, Int.negSucc 110145, Int.ofNat 4446489,
    Int.negSucc 1990774, Int.negSucc 2098652, Int.ofNat 2629709, Int.negSucc 1151998, Int.negSucc 782183, Int.ofNat 1218225, Int.negSucc 243336, Int.negSucc 159052,
    Int.negSucc 14174, Int.negSucc 44565, Int.ofNat 129871, Int.negSucc 227, Int.negSucc 33546, Int.negSucc 201301, Int.ofNat 110797, Int.ofNat 504480,
    Int.negSucc 207339, Int.negSucc 829842, Int.negSucc 73866, Int.negSucc 1581105, Int.ofNat 21278520, Int.negSucc 92429960, Int.ofNat 285409010, Int.negSucc 530777525,
    Int.ofNat 165998234, Int.ofNat 1871583764, Int.negSucc 5371900627, Int.ofNat 7677284891, Int.negSucc 5952408668, Int.ofNat 825404578, Int.ofNat 4116444166, Int.negSucc 6506010011
],
  [
    Int.ofNat 5645270666766, Int.negSucc 3807706168269, Int.negSucc 8885655996300, Int.ofNat 11194856539233, Int.negSucc 2098066622455, Int.negSucc 6469657432322, Int.ofNat 6816978751236, Int.negSucc 2287512408688,
    Int.negSucc 964364681891, Int.ofNat 1339448220894, Int.negSucc 576399419839, Int.ofNat 64643571180, Int.ofNat 52342891229, Int.negSucc 32208691201, Int.ofNat 9659212259, Int.negSucc 1848946310,
    Int.ofNat 230638963, Int.negSucc 15155440, Int.ofNat 3364802, Int.negSucc 2288535, Int.negSucc 523825, Int.negSucc 1356143, Int.ofNat 224751, Int.ofNat 3593454,
    Int.negSucc 2163150, Int.negSucc 1279396, Int.ofNat 2006448, Int.negSucc 1136024, Int.negSucc 204517, Int.ofNat 962255, Int.negSucc 490077, Int.negSucc 152471,
    Int.ofNat 173341, Int.ofNat 25670, Int.ofNat 39066, Int.negSucc 141120, Int.negSucc 148595, Int.ofNat 288222, Int.ofNat 469191, Int.negSucc 595505,
    Int.negSucc 1158604, Int.ofNat 765412, Int.ofNat 1118165, Int.ofNat 13427157, Int.negSucc 78387720, Int.ofNat 283491698, Int.negSucc 670135910, Int.ofNat 464453095,
    Int.ofNat 2532906548, Int.negSucc 9561286855, Int.ofNat 16133316104, Int.negSucc 12892990043, Int.negSucc 4061567644, Int.ofNat 25969723917, Int.negSucc 40191499961, Int.ofNat 43971727085
],
  [
    Int.negSucc 10127055899079, Int.ofNat 6428586860637, Int.ofNat 16668161242285, Int.negSucc 20129190886476, Int.ofNat 2927949940313, Int.ofNat 12388944066903, Int.negSucc 12302351170524, Int.ofNat 3750330950572,
    Int.ofNat 1993635229374, Int.negSucc 2440481682938, Int.ofNat 973886103692, Int.negSucc 65380676839, Int.negSucc 115330901989, Int.ofNat 63699036573, Int.negSucc 18459131111, Int.ofNat 3465847018,
    Int.negSucc 426111888, Int.ofNat 27284108, Int.negSucc 6221227, Int.ofNat 4675313, Int.ofNat 551542, Int.ofNat 2877902, Int.negSucc 1070075, Int.negSucc 6682472,
    Int.ofNat 4816067, Int.ofNat 1839055, Int.negSucc 3577150, Int.ofNat 2410014, Int.negSucc 31502, Int.negSucc 1889849, Int.ofNat 1021598, Int.ofNat 468568,
    Int.negSucc 327286, Int.negSucc 163581, Int.negSucc 53451, Int.ofNat 156898, Int.ofNat 306150, Int.negSucc 201719, Int.negSucc 997908, Int.ofNat 584746,
    Int.ofNat 2211073, Int.negSucc 677383, Int.negSucc 1837765, Int.negSucc 24442564, Int.ofNat 135061857, Int.negSucc 482729171, Int.ofNat 1116631535, Int.negSucc 654469676,
    Int.negSucc 4658939213, Int.ofNat 16693694179, Int.negSucc 27378628880, Int.ofNat 20671690607, Int.ofNat 9499797211, Int.negSucc 47434922211, Int.ofNat 71449591734, Int.negSucc 77413100614
],
  [
    Int.ofNat 4732142809888, Int.ofNat 574844944637, Int.negSucc 14267712676365, Int.ofNat 9830567384195, Int.ofNat 6024916445632, Int.negSucc 12693738519138, Int.ofNat 6375638339043, Int.ofNat 1359976962330,
    Int.negSucc 3225510335097, Int.ofNat 1437997819244, Int.ofNat 96028515665, Int.negSucc 424135560055, Int.ofNat 245472033898, Int.negSucc 82545092851, Int.ofNat 18710182032, Int.negSucc 2948202063,
    Int.ofNat 312661285, Int.negSucc 18948929, Int.ofNat 230846, Int.negSucc 1279196, Int.ofNat 1317801, Int.ofNat 299074, Int.ofNat 787524, Int.negSucc 1646672,
    Int.negSucc 508869, Int.ofNat 1727507, Int.negSucc 1263878, Int.negSucc 48586, Int.ofNat 1197157, Int.negSucc 474301, Int.negSucc 444852, Int.negSucc 23979,
    Int.ofNat 318318, Int.ofNat 157341, Int.negSucc 194287, Int.negSucc 245291, Int.negSucc 121627, Int.ofNat 863045, Int.ofNat 499583, Int.negSucc 2028613,
    Int.negSucc 1524702, Int.ofNat 3097844, Int.ofNat 1928928, Int.ofNat 28554756, Int.negSucc 192366106, Int.ofNat 730958062, Int.negSucc 1875473062, Int.ofNat 2037217911,
    Int.ofNat 4324257999, Int.negSucc 21858691386, Int.ofNat 41789304720, Int.negSucc 40894149823, Int.ofNat 5665270725, Int.ofNat 46260667032, Int.negSucc 83512068613, Int.ofNat 95767427275
],
  [
    Int.negSucc 10823348339623, Int.ofNat 5326402646222, Int.ofNat 20609635638109, Int.negSucc 21696830017778, Int.negSucc 58205139625, Int.ofNat 16216331415364, Int.negSucc 13417209717023, Int.ofNat 2666939770997,
    Int.ofNat 3117549649019, Int.negSucc 2734580511035, Int.ofNat 802142753539, Int.ofNat 126569597388, Int.negSucc 205971563726, Int.ofNat 90857725648, Int.negSucc 24080465576, Int.ofNat 4277561792,
    Int.negSucc 504550962, Int.ofNat 32063313, Int.negSucc 5247710, Int.ofNat 4312381, Int.ofNat 9289, Int.ofNat 2054285, Int.negSucc 1013198, Int.negSucc 4660582,
    Int.ofNat 3877109, Int.ofNat 892415, Int.negSucc 2388670, Int.ofNat 1868429, Int.negSucc 451294, Int.negSucc 1280012, Int.ofNat 1043497, Int.ofNat 329955,
    Int.negSucc 447963, Int.negSucc 169082, Int.ofNat 30571, Int.ofNat 283581, Int.ofNat 374924, Int.negSucc 696697, Int.negSucc 1165693, Int.ofNat 1604826,
    Int.ofNat 2738537, Int.negSucc 2144939, Int.negSucc 2727782, Int.negSucc 33790367, Int.ofNat 202876520, Int.negSucc 742838891, Int.ofNat 1796916488, Int.negSucc 1449794848,
    Int.negSucc 6024727211, Int.ofNat 24277043407, Int.negSucc 42325082758, Int.ofNat 35904575064, Int.ofNat 6165375854, Int.negSucc 62302242021, Int.ofNat 99722216000, Int.negSucc 110315924899
],
  [
    Int.ofNat 21258876930216, Int.negSucc 11088191073104, Int.negSucc 39347166467857, Int.ofNat 42542012999056, Int.negSucc 1178816255653, Int.negSucc 30644511248348, Int.ofNat 26244636977948, Int.negSucc 5782655180035,
    Int.negSucc 5722791195729, Int.ofNat 5319744132006, Int.negSucc 1672280781287, Int.negSucc 168947766621, Int.ofNat 371019715974, Int.negSucc 169221366962, Int.ofNat 45533044729, Int.negSucc 8169362351,
    Int.ofNat 971241796, Int.negSucc 62025543, Int.ofNat 10857804, Int.negSucc 8597310, Int.negSucc 281345, Int.negSucc 4406253, Int.ofNat 1839498, Int.ofNat 10216675,
    Int.negSucc 7940819, Int.negSucc 2303082, Int.ofNat 5293543, Int.negSucc 3917435, Int.ofNat 594775, Int.ofNat 2785575, Int.negSucc 1957598, Int.negSucc 646977,
    Int.ofNat 771680, Int.ofNat 292097, Int.negSucc 54039, Int.negSucc 559498, Int.negSucc 506741, Int.ofNat 1333359, Int.ofNat 1811213, Int.negSucc 3107877,
    Int.negSucc 4683370, Int.ofNat 4449251, Int.ofNat 4643857, Int.ofNat 64710190, Int.negSucc 395309989, Int.ofNat 1458269497, Int.negSucc 3563260838, Int.ofNat 3053550079,
    Int.ofNat 11267616783, Int.negSucc 46921159944, Int.ofNat 83063096717, Int.negSucc 72324310472, Int.negSucc 8078309825, Int.ofNat 117025461818, Int.negSucc 190511679521, Int.ofNat 211865091357
]
]

private def cd_LL_l3b_c5_fst_p3 : List (List Int) := [
  [
    Int.negSucc 13821729666188, Int.ofNat 4248588508920, Int.ofNat 30941892422906, Int.negSucc 28010503516014, Int.negSucc 5349811411248, Int.ofNat 25636305363253, Int.negSucc 17582241591999, Int.ofNat 1184717853410,
    Int.ofNat 5618788411614, Int.negSucc 3705192658430, Int.ofNat 631483460973, Int.ofNat 485945351706, Int.negSucc 399700868150, Int.ofNat 153682735326, Int.negSucc 37946280198, Int.ofNat 6410565312,
    Int.negSucc 725398118, Int.ofNat 45454177, Int.negSucc 4880319, Int.ofNat 4862894, Int.negSucc 1131453, Int.ofNat 1546018, Int.negSucc 1442249, Int.negSucc 2769964,
    Int.ofNat 3772822, Int.negSucc 632030, Int.negSucc 1041888, Int.ofNat 1686587, Int.negSucc 1360758, Int.negSucc 707373, Int.ofNat 1234466, Int.ofNat 262066,
    Int.negSucc 624274, Int.negSucc 256722, Int.ofNat 221971, Int.ofNat 507055, Int.ofNat 271761, Int.negSucc 1503966, Int.negSucc 1126987, Int.ofNat 3491465,
    Int.ofNat 3345829, Int.negSucc 5280906, Int.negSucc 3798455, Int.negSucc 56419669, Int.ofNat 366582831, Int.negSucc 1378428821, Int.ofNat 3475053632, Int.negSucc 3493049812,
    Int.negSucc 9062852478, Int.ofNat 42354589970, Int.negSucc 78685356547, Int.ofNat 73912519269, Int.negSucc 4004007851, Int.negSucc 95739254075, Int.ofNat 165678536886, Int.negSucc 187710223547
],
  [
    Int.ofNat 11415514512159, Int.negSucc 2896337787252, Int.negSucc 26664185123482, Int.ofNat 23207271017289, Int.ofNat 5681682558155, Int.negSucc 22351890169738, Int.ofNat 14627310547095, Int.negSucc 447276614178,
    Int.negSucc 5030586846491, Int.ofNat 3109175166266, Int.negSucc 426382487231, Int.negSucc 479412302569, Int.ofNat 362954410491, Int.negSucc 135967813896, Int.ofNat 33067247811, Int.negSucc 5522106155,
    Int.ofNat 618702284, Int.negSucc 38836090, Int.ofNat 3348550, Int.negSucc 3578099, Int.ofNat 1111026, Int.negSucc 709184, Int.ofNat 985729, Int.ofNat 1097433,
    Int.negSucc 2327370, Int.ofNat 911521, Int.ofNat 209546, Int.negSucc 985528, Int.ofNat 1227552, Int.ofNat 209634, Int.negSucc 969035, Int.negSucc 96179,
    Int.ofNat 559397, Int.ofNat 183959, Int.negSucc 218375, Int.negSucc 491976, Int.negSucc 245489, Int.ofNat 1528345, Int.ofNat 957479, Int.negSucc 3428835,
    Int.negSucc 2925879, Int.ofNat 5138949, Int.ofNat 3540951, Int.ofNat 49960430, Int.negSucc 329966509, Int.ofNat 1244451995, Int.negSucc 3154437205, Int.ofNat 3248659491,
    Int.ofNat 7941774013, Int.negSucc 37953328480, Int.ofNat 71107765698, Int.negSucc 67627128024, Int.ofNat 5414723399, Int.ofNat 84203762566, Int.negSucc 147493487651, Int.ofNat 167716522461
],
  [
    Int.negSucc 17462077674839, Int.ofNat 8342256495134, Int.ofNat 33705680495567, Int.negSucc 35036238321123, Int.negSucc 607537815686, Int.ofNat 26640824450423, Int.negSucc 21688707109322, Int.ofNat 4088109373913,
    Int.ofNat 5185026709423, Int.negSucc 4428854631944, Int.ofNat 1253840539996, Int.ofNat 236556229583, Int.negSucc 345830962837, Int.ofNat 150298940599, Int.negSucc 39559774594, Int.ofNat 6994899270,
    Int.negSucc 822644647, Int.ofNat 53155942, Int.negSucc 7839341, Int.ofNat 6008916, Int.ofNat 139591, Int.ofNat 2585639, Int.negSucc 683352, Int.negSucc 6672992,
    Int.ofNat 4783375, Int.ofNat 1648279, Int.negSucc 3438847, Int.ofNat 2446092, Int.negSucc 322664, Int.negSucc 1646476, Int.ofNat 1314689, Int.ofNat 184713,
    Int.negSucc 585292, Int.negSucc 95764, Int.ofNat 136529, Int.ofNat 673971, Int.ofNat 104690, Int.negSucc 1861858, Int.negSucc 790519, Int.ofNat 4052052,
    Int.ofNat 3190044, Int.negSucc 6278788, Int.negSucc 3821291, Int.negSucc 60210006, Int.ofNat 398294643, Int.negSucc 1503290457, Int.ofNat 3804457299, Int.negSucc 3893750895,
    Int.negSucc 9661320637, Int.ofNat 45907838227, Int.negSucc 85825967297, Int.ofNat 81368108621, Int.negSucc 5984589388, Int.negSucc 102326462756, Int.ofNat 178657322965, Int.negSucc 202943423133
],
  [
    Int.ofNat 4126822485472, Int.negSucc 584485545130, Int.negSucc 10476888183943, Int.ofNat 8445084416659, Int.ofNat 3008319556042, Int.negSucc 8971659121108, Int.ofNat 5368842754550, Int.ofNat 239613979634,
    Int.negSucc 2113935372880, Int.ofNat 1161749780588, Int.negSucc 82641218767, Int.negSucc 232144332834, Int.ofNat 155981945556, Int.negSucc 55975647100, Int.ofNat 13257687813, Int.negSucc 2168157558,
    Int.ofNat 238629814, Int.negSucc 15277159, Int.ofNat 793028, Int.negSucc 862148, Int.ofNat 539847, Int.ofNat 82846, Int.negSucc 8447, Int.negSucc 188688,
    Int.negSucc 196224, Int.ofNat 452972, Int.negSucc 295285, Int.negSucc 108052, Int.ofNat 364857, Int.negSucc 175318, Int.negSucc 142707, Int.ofNat 129255,
    Int.ofNat 106734, Int.negSucc 4679, Int.negSucc 158560, Int.negSucc 294578, Int.ofNat 277613, Int.ofNat 959777, Int.negSucc 412566, Int.negSucc 2128433,
    Int.negSucc 184617, Int.ofNat 3693343, Int.ofNat 750704, Int.ofNat 22889919, Int.negSucc 172889297, Int.ofNat 678367256, Int.negSucc 1812274568, Int.ofNat 2303146221,
    Int.ofNat 2916165192, Int.negSucc 18871336978, Int.ofNat 38810194443, Int.negSucc 41662010978, Int.ofNat 13216284330, Int.ofNat 32616518700, Int.negSucc 67372598307, Int.ofNat 79930070022
],
  [
    Int.ofNat 10574940053004, Int.negSucc 9103680214908, Int.negSucc 13077040321951, Int.ofNat 20735124587236, Int.negSucc 7994275301794, Int.negSucc 8326747797739, Int.ofNat 12428275446332, Int.negSucc 5993909335452,
    Int.negSucc 551531939095, Int.ofNat 2351044493224, Int.negSucc 1385708803727, Int.ofNat 372176937163, Int.negSucc 7577891678, Int.negSucc 31254859932, Int.ofNat 12538150961, Int.negSucc 2731357289,
    Int.ofNat 368798429, Int.negSucc 23885173, Int.ofNat 8442985, Int.negSucc 5872409, Int.negSucc 1532993, Int.negSucc 4335362, Int.ofNat 1370353, Int.ofNat 10304907,
    Int.negSucc 6757429, Int.negSucc 3450768, Int.ofNat 5755509, Int.negSucc 3425604, Int.negSucc 521858, Int.ofNat 3005959, Int.negSucc 1276349, Int.negSucc 772764,
    Int.ofNat 320813, Int.ofNat 202791, Int.ofNat 243495, Int.ofNat 48497, Int.negSucc 623019, Int.negSucc 625811, Int.ofNat 1640047, Int.ofNat 1217207,
    Int.negSucc 2718475, Int.negSucc 2502754, Int.ofNat 1656887, Int.ofNat 11729363, Int.negSucc 21983528, Int.ofNat 23155205, Int.ofNat 171781390, Int.negSucc 1249895577,
    Int.ofNat 3582641678, Int.negSucc 5037949601, Int.ofNat 983798485, Int.ofNat 10702757360, Int.negSucc 25050734781, Int.ofNat 33762094301, Int.negSucc 33950012649, Int.ofNat 30351710915
],
  [
    Int.negSucc 7082189566087, Int.ofNat 1970577597308, Int.ofNat 16228248409625, Int.negSucc 14375453866876, Int.negSucc 3173440199456, Int.ofNat 13541714646621, Int.negSucc 9047803645408, Int.ofNat 423356573274,
    Int.ofNat 3017740465038, Int.negSucc 1920084905965, Int.ofNat 293619699812, Int.ofNat 274723899956, Int.negSucc 215767819387, Int.ofNat 81781960743, Int.negSucc 20023710295, Int.ofNat 3361002202,
    Int.negSucc 377557891, Int.ofNat 22603737, Int.negSucc 2840250, Int.ofNat 3391424, Int.negSucc 928173, Int.ofNat 1380127, Int.negSucc 1786113, Int.negSucc 1748347,
    Int.ofNat 3299416, Int.negSucc 874245, Int.negSucc 610223, Int.ofNat 1348798, Int.negSucc 1276043, Int.negSucc 641942, Int.ofNat 1006403, Int.ofNat 477107,
    Int.negSucc 473529, Int.negSucc 328489, Int.ofNat 55666, Int.ofNat 55449, Int.ofNat 627167, Int.negSucc 95859, Int.negSucc 1659483, Int.ofNat 496461,
    Int.ofNat 2977243, Int.negSucc 182961, Int.negSucc 2602013, Int.negSucc 25324924, Int.ofNat 132479423, Int.negSucc 462843278, Int.ofNat 1040043866, Int.negSucc 448466684,
    Int.negSucc 4952919832, Int.ofNat 16651793175, Int.negSucc 26288645186, Int.ofNat 18245470725, Int.ofNat 12587036022, Int.negSucc 50069964143, Int.ofNat 73092701355, Int.negSucc 78335737485
],
  [
    Int.ofNat 10184533223331, Int.negSucc 2151095293477, Int.negSucc 24572387041056, Int.ofNat 20756394405817, Int.ofNat 5960639567678, Int.negSucc 20772661391670, Int.ofNat 13123898245476, Int.negSucc 24301888184,
    Int.negSucc 4762338109189, Int.ofNat 2807504099823, Int.negSucc 312686543532, Int.negSucc 483018712262, Int.ofNat 347047708804, Int.negSucc 127697395628, Int.ofNat 30722388812, Int.negSucc 5087449390,
    Int.ofNat 565780991, Int.negSucc 35495259, Int.ofNat 2378818, Int.negSucc 2846507, Int.ofNat 1083102, Int.negSucc 89313, Int.ofNat 767891, Int.negSucc 156660,
    Int.negSucc 1387737, Int.ofNat 1165732, Int.negSucc 387861, Int.negSucc 486213, Int.ofNat 1223531, Int.negSucc 141321, Int.negSucc 908113, Int.negSucc 13224,
    Int.ofNat 606236, Int.ofNat 158389, Int.negSucc 189358, Int.negSucc 470788, Int.negSucc 453544, Int.ofNat 1510004, Int.ofNat 1311159, Int.negSucc 3259369,
    Int.negSucc 3302022, Int.ofNat 4540358, Int.ofNat 3977825, Int.ofNat 45820851, Int.negSucc 296943182, Int.ofNat 1109265999, Int.negSucc 2779101551, Int.ofNat 2704239495,
    Int.ofNat 7602889352, Int.negSucc 34534808177, Int.ofNat 63443020979, Int.negSucc 58605984762, Int.ofNat 1089764099, Int.ofNat 80016910907, Int.negSucc 136467940288, Int.ofNat 154016237865
],
  [
    Int.negSucc 16771903455822, Int.ofNat 9515503651713, Int.ofNat 29652448619513, Int.negSucc 33473037570549, Int.ofNat 2521410615625, Int.ofNat 22687841298425, Int.negSucc 20567909437216, Int.ofNat 5233663334715,
    Int.ofNat 4016534749903, Int.negSucc 4128652494510, Int.ofNat 1435645470372, Int.ofNat 36280364564, Int.negSucc 251710819081, Int.ofNat 122193605080, Int.negSucc 33761107789, Int.ofNat 6160409435,
    Int.negSucc 742387216, Int.ofNat 48366264, Int.negSucc 8630613, Int.ofNat 6190266, Int.ofNat 794478, Int.ofNat 3155294, Int.negSucc 606221, Int.negSucc 8328803,
    Int.ofNat 5355084, Int.ofNat 2616569, Int.negSucc 4503784, Int.ofNat 2790611, Int.ofNat 136435, Int.negSucc 2146079, Int.ofNat 1328731, Int.ofNat 283894,
    Int.negSucc 530961, Int.negSucc 74285, Int.ofNat 23117, Int.ofNat 555317, Int.ofNat 223926, Int.negSucc 1403301, Int.negSucc 979204, Int.ofNat 3003813,
    Int.ofNat 3155095, Int.negSucc 4477746, Int.negSucc 3465542, Int.negSucc 49932785, Int.ofNat 318164532, Int.negSucc 1186353457, Int.ofNat 2946363729, Int.negSucc 2753565032,
    Int.negSucc 8465314734, Int.ofNat 37297589769, Int.negSucc 67668259002, Int.ofNat 61311332458, Int.ofNat 1417488878, Int.negSucc 88644754891, Int.ofNat 148675897810, Int.negSucc 166894608620
]
]

private def cd_LL_l3b_c5_fst_p4 : List (List Int) := [
  [
    Int.negSucc 101129071805, Int.ofNat 3461332074609, Int.negSucc 5983754722168, Int.ofNat 203080886761, Int.ofNat 7043710763180, Int.negSucc 6426380973200, Int.ofNat 471137648791, Int.ofNat 2989434493938,
    Int.negSucc 2154034013925, Int.ofNat 255753842897, Int.ofNat 533831973775, Int.negSucc 432517732489, Int.ofNat 180747494743, Int.negSucc 49468524429, Int.ofNat 9389105009, Int.negSucc 1226880104,
    Int.ofNat 104009796, Int.negSucc 6345969, Int.negSucc 2864902, Int.ofNat 1522517, Int.ofNat 1346602, Int.ofNat 1969312, Int.negSucc 443656, Int.negSucc 4840478,
    Int.ofNat 2610559, Int.ofNat 2164980, Int.negSucc 2925062, Int.ofNat 1356027, Int.ofNat 751923, Int.negSucc 1512359, Int.ofNat 334086, Int.ofNat 432733,
    Int.ofNat 16973, Int.negSucc 60706, Int.negSucc 271962, Int.negSucc 315301, Int.ofNat 466805, Int.ofNat 1237501, Int.negSucc 932476, Int.negSucc 2689341,
    Int.ofNat 686496, Int.ofNat 4740665, Int.ofNat 317242, Int.ofNat 19672415, Int.negSucc 172142215, Int.ofNat 697279072, Int.negSucc 1945957851, Int.ofNat 2839111169,
    Int.ofNat 1764388208, Int.negSucc 17849519022, Int.ofNat 40032339151, Int.negSucc 47142275883, Int.ofNat 22630513791, Int.ofNat 21975879428, Int.negSucc 58086205433, Int.ofNat 72440296047
],
  [
    Int.ofNat 14860944215140, Int.negSucc 11399128937791, Int.negSucc 20901446279781, Int.ofNat 29303727821361, Int.negSucc 8350710662317, Int.negSucc 14396083179003, Int.ofNat 17711390815349, Int.negSucc 7208304065722,
    Int.negSucc 1672509524176, Int.ofNat 3422478572417, Int.negSucc 1733730652441, Int.ofNat 346179136907, Int.ofNat 63935463358, Int.negSucc 64479548184, Int.ofNat 21547856375, Int.negSucc 4355829745,
    Int.ofNat 562185837, Int.negSucc 35483680, Int.ofNat 11119600, Int.negSucc 8391511, Int.negSucc 1398409, Int.negSucc 5850223, Int.ofNat 2541774, Int.ofNat 13041615,
    Int.negSucc 9605024, Int.negSucc 3670372, Int.ofNat 7112711, Int.negSucc 4709613, Int.negSucc 37976, Int.ofNat 3899836, Int.negSucc 1938578, Int.negSucc 1182842,
    Int.ofNat 557828, Int.ofNat 407483, Int.ofNat 280437, Int.ofNat 100927, Int.negSucc 1026855, Int.negSucc 919015, Int.ofNat 2688645, Int.ofNat 1653841,
    Int.negSucc 4405984, Int.negSucc 3548190, Int.ofNat 2835105, Int.ofNat 21304512, Int.negSucc 56238980, Int.ofNat 122278438, Int.ofNat 32598510, Int.negSucc 1628972081,
    Int.ofNat 5888144989, Int.negSucc 10172475330, Int.ofNat 6487785611, Int.ofNat 11133191578, Int.negSucc 36862752082, Int.ofNat 56149733446, Int.negSucc 60901903248, Int.ofNat 56978510744
],
  [
    Int.negSucc 6328690090836, Int.negSucc 777897689565, Int.ofNat 19097657423694, Int.negSucc 13147814211381, Int.negSucc 8076477639190, Int.ofNat 16993140034777, Int.negSucc 8527326070880, Int.negSucc 1826963996841,
    Int.ofNat 4319195189132, Int.negSucc 1923450997199, Int.negSucc 130088859163, Int.ofNat 568481575110, Int.negSucc 328800306282, Int.ofNat 110532751477, Int.negSucc 25048832162, Int.ofNat 3946153477,
    Int.negSucc 418114084, Int.ofNat 24868514, Int.negSucc 230326, Int.ofNat 1967142, Int.negSucc 1792300, Int.negSucc 440638, Int.negSucc 1472685, Int.ofNat 2568646,
    Int.ofNat 930102, Int.negSucc 2602344, Int.ofNat 1832286, Int.ofNat 49777, Int.negSucc 1884835, Int.ofNat 636111, Int.ofNat 875391, Int.ofNat 177057,
    Int.negSucc 621125, Int.negSucc 303696, Int.ofNat 178372, Int.ofNat 216868, Int.ofNat 750021, Int.negSucc 802334, Int.negSucc 1875682, Int.ofNat 1884993,
    Int.ofNat 3565658, Int.negSucc 2093891, Int.negSucc 3804513, Int.negSucc 34505857, Int.ofNat 204190186, Int.negSucc 740260729, Int.ofNat 1779491619, Int.negSucc 1372331661,
    Int.negSucc 6224098807, Int.ofNat 24531371910, Int.negSucc 42313075922, Int.ofNat 35225128285, Int.ofNat 7614687535, Int.negSucc 64217308073, Int.ofNat 101700215111, Int.negSucc 112171006315
],
  [
    Int.ofNat 4242737053619, Int.ofNat 759699966566, Int.negSucc 13233641574883, Int.ofNat 8845152965875, Int.ofNat 5893531586412, Int.negSucc 11833741996821, Int.ofNat 5751456786420, Int.ofNat 1422939278139,
    Int.negSucc 3033527286702, Int.ofNat 1298927104923, Int.ofNat 128292662398, Int.negSucc 412585954038, Int.ofNat 233396134422, Int.negSucc 77636870698, Int.ofNat 17467491699, Int.negSucc 2734594594,
    Int.ofNat 288944978, Int.negSucc 18756504, Int.negSucc 1212862, Int.ofNat 511882, Int.ofNat 769417, Int.ofNat 1966434, Int.negSucc 727852, Int.negSucc 3844356,
    Int.ofNat 2410145, Int.ofNat 1402465, Int.negSucc 2145161, Int.ofNat 1266854, Int.ofNat 579335, Int.negSucc 1307770, Int.negSucc 120433, Int.ofNat 488013,
    Int.ofNat 364218, Int.negSucc 94971, Int.negSucc 183132, Int.negSucc 485173, Int.negSucc 189089, Int.ofNat 1718171, Int.ofNat 452295, Int.negSucc 3376205,
    Int.negSucc 1691215, Int.ofNat 4834967, Int.ofNat 2911315, Int.ofNat 29511394, Int.negSucc 214538470, Int.ofNat 820629496, Int.negSucc 2135499584, Int.ofNat 2447116814,
    Int.ofNat 4477050387, Int.negSucc 24147813178, Int.ofNat 47165018211, Int.negSucc 47507462659, Int.ofNat 9310601512, Int.ofNat 48495490904, Int.negSucc 90789170728, Int.ofNat 105240680730
],
  [
    Int.negSucc 5285564074462, Int.ofNat 3221871754525, Int.ofNat 8940652571808, Int.negSucc 10524166445164, Int.ofNat 1262957967812, Int.ofNat 6709734687360, Int.negSucc 6439374808735, Int.ofNat 1848683793232,
    Int.ofNat 1114615548662, Int.negSucc 1276947591994, Int.ofNat 484446484238, Int.negSucc 16279381628, Int.negSucc 67491313846, Int.ofNat 35228674516, Int.negSucc 10012639277, Int.ofNat 1859025665,
    Int.negSucc 227700468, Int.ofNat 16115649, Int.negSucc 2253515, Int.ofNat 835800, Int.ofNat 671009, Int.ofNat 229267, Int.ofNat 1078007, Int.negSucc 2114828,
    Int.negSucc 26577, Int.ofNat 1457892, Int.negSucc 1275241, Int.ofNat 253933, Int.ofNat 727593, Int.negSucc 308890, Int.negSucc 19649, Int.negSucc 328040,
    Int.ofNat 1133, Int.ofNat 213232, Int.ofNat 72900, Int.ofNat 421407, Int.negSucc 474057, Int.negSucc 1259745, Int.ofNat 910068, Int.ofNat 2496520,
    Int.negSucc 408943, Int.negSucc 4376436, Int.negSucc 425156, Int.negSucc 19988585, Int.ofNat 165027441, Int.negSucc 657564376, Int.ofNat 1788746801, Int.negSucc 2414508014,
    Int.negSucc 2353306257, Int.ofNat 17703110396, Int.negSucc 37684182291, Int.ofNat 42053891915, Int.negSucc 16289826373, Int.negSucc 27190784243, Int.ofNat 61053858793, Int.negSucc 73805674863
],
  [
    Int.negSucc 11732360607523, Int.ofNat 8354018237908, Int.ofNat 17669130092858, Int.negSucc 23211423338958, Int.ofNat 5262914578128, Int.ofNat 12605042506651, Int.negSucc 14093182815970, Int.ofNat 5131699045380,
    Int.ofNat 1729897554375, Int.negSucc 2752556091170, Int.ofNat 1268005084586, Int.negSucc 190919019589, Int.negSucc 85096489692, Int.ofNat 60431598432, Int.negSucc 18831303315, Int.ofNat 3678496284,
    Int.negSucc 464317283, Int.ofNat 29154071, Int.negSucc 7927421, Int.ofNat 6219711, Int.ofNat 937477, Int.ofNat 3886402, Int.negSucc 1960479, Int.negSucc 8670079,
    Int.ofNat 6725374, Int.ofNat 2324781, Int.negSucc 4785793, Int.ofNat 3194638, Int.negSucc 221250, Int.negSucc 2630260, Int.ofNat 1639910, Int.ofNat 866896,
    Int.negSucc 617686, Int.negSucc 335641, Int.negSucc 238089, Int.negSucc 57289, Int.ofNat 1219446, Int.ofNat 591347, Int.negSucc 2933895, Int.negSucc 1171022,
    Int.ofNat 4659000, Int.ofNat 3185529, Int.negSucc 3533349, Int.negSucc 18136260, Int.ofNat 40737922, Int.negSucc 62577569, Int.negSucc 175801384, Int.ofNat 1747622245,
    Int.negSucc 5443577958, Int.ofNat 8339666996, Int.negSucc 3256281176, Int.negSucc 13923712682, Int.ofNat 36503033077, Int.negSucc 51592678046, Int.ofNat 53618780474, Int.negSucc 48998582848
],
  [
    Int.ofNat 14467576908154, Int.negSucc 6794688020211, Int.negSucc 28137239791477, Int.ofNat 29040523592240, Int.ofNat 748303699786, Int.negSucc 22301281457246, Int.ofNat 17990279592806, Int.negSucc 3282747237755,
    Int.negSucc 4373955874716, Int.ofNat 3681009139345, Int.negSucc 1021531275195, Int.negSucc 210684143222, Int.ofNat 292766386438, Int.negSucc 126250067710, Int.ofNat 33105273854, Int.negSucc 5838490417,
    Int.ofNat 684554510, Int.negSucc 43130173, Int.ofNat 6600404, Int.negSucc 5757195, Int.ofNat 106014, Int.negSucc 2423898, Int.ofNat 1603311, Int.ofNat 5315073,
    Int.negSucc 4992465, Int.negSucc 746204, Int.ofNat 2740218, Int.negSucc 2278417, Int.ofNat 895888, Int.ofNat 1518379, Int.negSucc 1603642, Int.negSucc 501556,
    Int.ofNat 784228, Int.ofNat 290187, Int.ofNat 8895, Int.negSucc 323291, Int.negSucc 1001668, Int.ofNat 782686, Int.ofNat 2579221, Int.negSucc 1731567,
    Int.negSucc 5017016, Int.ofNat 1553739, Int.ofNat 4872847, Int.ofNat 43828227, Int.negSucc 240884897, Int.ofNat 849447534, Int.negSucc 1940096324, Int.ofNat 996651079,
    Int.ofNat 8655968526, Int.negSucc 30055874607, Int.ofNat 48395624732, Int.negSucc 35135123391, Int.negSucc 19833445536, Int.ofNat 87877932560, Int.negSucc 130444271912, Int.ofNat 140707293343
],
  [
    Int.ofNat 9354400740762, Int.negSucc 10667844077325, Int.negSucc 6834506793304, Int.ofNat 18029423946899, Int.negSucc 12460415046452, Int.negSucc 2339504391473, Int.ofNat 10543513875357, Int.negSucc 7567369849362,
    Int.ofNat 1173054338777, Int.ofNat 1873061036225, Int.negSucc 1633100210070, Int.ofNat 662747126453, Int.negSucc 146923453504, Int.ofNat 10943681878, Int.ofNat 3718474624, Int.negSucc 1444698007,
    Int.ofNat 242451738, Int.negSucc 15335807, Int.ofNat 10683010, Int.negSucc 7416366, Int.negSucc 1988758, Int.negSucc 6640040, Int.ofNat 2388134, Int.ofNat 14722727,
    Int.negSucc 9969601, Int.negSucc 4670359, Int.ofNat 8078279, Int.negSucc 5065392, Int.negSucc 798953, Int.ofNat 4445894, Int.negSucc 1378850, Int.negSucc 1298707,
    Int.ofNat 58749, Int.ofNat 346252, Int.ofNat 354304, Int.ofNat 403125, Int.negSucc 375666, Int.negSucc 1947779, Int.ofNat 1200199, Int.ofNat 3652422,
    Int.negSucc 1469789, Int.negSucc 5745178, Int.negSucc 659707, Int.negSucc 4210889, Int.ofNat 98559647, Int.negSucc 436186533, Int.ofNat 1369269168, Int.negSucc 2624826095,
    Int.ofNat 1062793945, Int.ofNat 8551164443, Int.negSucc 25554966376, Int.ofNat 37433230457, Int.negSucc 30284169217, Int.ofNat 6423083571, Int.ofNat 17295588009, Int.negSucc 29130889842
]
]

private def cd_LL_l3b_c5_fst_p5 : List (List Int) := [
  [
    Int.negSucc 13765998142880, Int.ofNat 7243221868780, Int.ofNat 25365064866109, Int.negSucc 27536396926898, Int.ofNat 877659556709, Int.ofNat 19743113578400, Int.negSucc 16991034799595, Int.ofNat 3788009052109,
    Int.ofNat 3683103383721, Int.negSucc 3451843613441, Int.ofNat 1097771714858, Int.ofNat 99971105659, Int.negSucc 236623574394, Int.ofNat 108622048936, Int.negSucc 29302591732, Int.ofNat 5265605055,
    Int.negSucc 625216616, Int.ofNat 37446064, Int.negSucc 8474702, Int.ofNat 8061581, Int.negSucc 484324, Int.ofNat 4779180, Int.negSucc 3794742, Int.negSucc 8551182,
    Int.ofNat 9069158, Int.ofNat 587115, Int.negSucc 4227297, Int.ofNat 4065762, Int.negSucc 1617441, Int.negSucc 2810570, Int.ofNat 2150659, Int.ofNat 1317800,
    Int.negSucc 788293, Int.negSucc 666427, Int.negSucc 119255, Int.negSucc 169973, Int.ofNat 1357948, Int.ofNat 937352, Int.negSucc 3493482, Int.negSucc 1403675,
    Int.ofNat 5599064, Int.ofNat 3441663, Int.negSucc 3964938, Int.negSucc 31029805, Int.ofNat 109683799, Int.negSucc 313987034, Int.ofNat 425878465, Int.ofNat 1287267534,
    Int.negSucc 7534014907, Int.ofNat 16564251528, Int.negSucc 17433842316, Int.negSucc 2138246312, Int.ofNat 39088009117, Int.negSucc 73090908653, Int.ofNat 87518763812, Int.negSucc 86246213930
],
  [
    Int.negSucc 7241802821193, Int.ofNat 9638964550910, Int.ofNat 2792441332049, Int.negSucc 13795050228439, Int.ofNat 12498825467666, Int.negSucc 851542930325, Int.negSucc 7921933232985, Int.ofNat 7059885571649,
    Int.negSucc 1793116398244, Int.negSucc 1335485316167, Int.ofNat 1477065792870, Int.negSucc 688549173694, Int.ofNat 187665546969, Int.negSucc 28835908298, Int.ofNat 1011689230, Int.ofNat 606201616,
    Int.negSucc 144615238, Int.ofNat 10566027, Int.negSucc 9365842, Int.ofNat 5458080, Int.ofNat 2234568, Int.ofNat 5743083, Int.negSucc 789196, Int.negSucc 13822020,
    Int.ofNat 7690100, Int.ofNat 5215561, Int.negSucc 7605718, Int.ofNat 4280021, Int.ofNat 1684083, Int.negSucc 3909390, Int.ofNat 490848, Int.ofNat 751574,
    Int.ofNat 410519, Int.negSucc 31423, Int.negSucc 192386, Int.negSucc 134443, Int.negSucc 890579, Int.ofNat 1025120, Int.ofNat 1540145, Int.negSucc 1715133,
    Int.negSucc 2135599, Int.ofNat 1212731, Int.ofNat 3335967, Int.ofNat 2104364, Int.negSucc 15285932, Int.ofNat 38472543, Int.negSucc 68450773, Int.negSucc 93664896,
    Int.ofNat 861139582, Int.negSucc 2163916417, Int.ofNat 2684321458, Int.negSucc 681010892, Int.negSucc 3853002221, Int.ofNat 8617672655, Int.negSucc 11311990838, Int.ofNat 11846970134
],
  [
    Int.ofNat 10507836865191, Int.negSucc 5995220416391, Int.negSucc 18518418438124, Int.ofNat 20961839969437, Int.negSucc 1619774206843, Int.negSucc 14190823574308, Int.ofNat 12896814671803, Int.negSucc 3288007433480,
    Int.negSucc 2528553473747, Int.ofNat 2607716868502, Int.negSucc 914818999095, Int.negSucc 15629395358, Int.ofNat 155387674160, Int.negSucc 76004580579, Int.ofNat 21048514048, Int.negSucc 3845683217,
    Int.ofNat 461877486, Int.negSucc 26888292, Int.ofNat 8187077, Int.negSucc 7667367, Int.ofNat 680339, Int.negSucc 5559353, Int.ofNat 3935429, Int.ofNat 9659694,
    Int.negSucc 9753430, Int.negSucc 749900, Int.ofNat 4600447, Int.negSucc 4550394, Int.ofNat 1384060, Int.ofNat 3146382, Int.negSucc 1637472, Int.negSucc 1396032,
    Int.ofNat 302981, Int.ofNat 652149, Int.ofNat 26402, Int.ofNat 298986, Int.negSucc 331804, Int.negSucc 1373424, Int.ofNat 1380902, Int.ofNat 1921404,
    Int.negSucc 2289998, Int.negSucc 2764049, Int.ofNat 432950, Int.ofNat 22535545, Int.negSucc 88698738, Int.ofNat 289851220, Int.negSucc 546278239, Int.negSucc 296326169,
    Int.ofNat 4535612853, Int.negSucc 12077290212, Int.ofNat 15918612553, Int.negSucc 5896443502, Int.negSucc 18735320016, Int.ofNat 44608605680, Int.negSucc 57926522933, Int.ofNat 59072004644
],
  [
    Int.ofNat 6074928258141, Int.negSucc 7962225403351, Int.negSucc 2565680252470, Int.ofNat 11589385226192, Int.negSucc 10241862422941, Int.ofNat 492958829690, Int.ofNat 6660458968056, Int.negSucc 5823364210685,
    Int.ofNat 1438961542371, Int.ofNat 1120722597729, Int.negSucc 1215840873917, Int.ofNat 560741444092, Int.negSucc 150601895713, Int.ofNat 22344517506, Int.negSucc 496918350, Int.negSucc 555044695,
    Int.ofNat 126248582, Int.negSucc 10640134, Int.ofNat 6631992, Int.negSucc 2879961, Int.negSucc 2328494, Int.negSucc 3276857, Int.negSucc 953099, Int.ofNat 9699190,
    Int.negSucc 3634168, Int.negSucc 4759653, Int.ofNat 5587308, Int.negSucc 2386485, Int.negSucc 2081943, Int.ofNat 2481902, Int.ofNat 15926, Int.negSucc 67499,
    Int.negSucc 388838, Int.negSucc 254669, Int.ofNat 111467, Int.negSucc 199196, Int.ofNat 1014718, Int.ofNat 220545, Int.negSucc 1996474, Int.negSucc 474236,
    Int.ofNat 2392555, Int.ofNat 2056485, Int.negSucc 2425230, Int.ofNat 3611288, Int.negSucc 54494135, Int.ofNat 249134122, Int.negSucc 761634390, Int.ofNat 1410287891,
    Int.negSucc 473032990, Int.negSucc 4854574198, Int.ofNat 14074701131, Int.negSucc 20229975984, Int.ofNat 15860677595, Int.negSucc 2636518984, Int.negSucc 10027187371, Int.ofNat 16062664434
],
  [
    Int.negSucc 8770698576002, Int.ofNat 5287974850470, Int.ofNat 14943403362676, Int.negSucc 17463610465779, Int.ofNat 1938788230763, Int.ofNat 11297969502809, Int.negSucc 10716266771619, Int.ofNat 2991886321742,
    Int.ofNat 1928819592683, Int.negSucc 2153461166696, Int.ofNat 807586401449, Int.negSucc 23132325636, Int.negSucc 114473910679, Int.ofNat 59247574358, Int.negSucc 16768245253, Int.ofNat 3104703710,
    Int.negSucc 377030483, Int.ofNat 22734708, Int.negSucc 7126468, Int.ofNat 6036452, Int.negSucc 390805, Int.ofNat 4789057, Int.negSucc 2584423, Int.negSucc 8936697,
    Int.ofNat 7823864, Int.ofNat 1277144, Int.negSucc 4260091, Int.ofNat 3873378, Int.negSucc 616605, Int.negSucc 2712589, Int.ofNat 931937, Int.ofNat 945490,
    Int.ofNat 58093, Int.negSucc 389254, Int.ofNat 86398, Int.negSucc 85754, Int.negSucc 621581, Int.ofNat 642738, Int.ofNat 704432, Int.negSucc 430286,
    Int.negSucc 463261, Int.negSucc 674573, Int.ofNat 1574085, Int.negSucc 23239147, Int.ofNat 146594215, Int.negSucc 571393293, Int.ofNat 1481678303, Int.negSucc 1710781503,
    Int.negSucc 2957469672, Int.ofNat 16327349849, Int.negSucc 32132796721, Int.ofNat 32669422700, Int.negSucc 7015321493, Int.negSucc 31936723526, Int.ofNat 60205686857, Int.negSucc 69605679291
],
  [
    Int.negSucc 3731514971075, Int.ofNat 5798290211852, Int.negSucc 67760024108, Int.negSucc 7012772507797, Int.ofNat 8176700411922, Int.negSucc 2069697219152, Int.negSucc 3925323995349, Int.ofNat 4373598504069,
    Int.negSucc 1478391172943, Int.negSucc 603726702206, Int.ofNat 882601057663, Int.negSucc 458615639570, Int.ofNat 140881242081, Int.negSucc 27085546919, Int.ofNat 2858977074, Int.ofNat 4460140,
    Int.negSucc 49336241, Int.ofNat 5869584, Int.negSucc 3676296, Int.ofNat 772483, Int.ofNat 2255812, Int.ofNat 1075796, Int.ofNat 1689352, Int.negSucc 5281172,
    Int.ofNat 475790, Int.ofNat 3719433, Int.negSucc 3429830, Int.ofNat 690790, Int.ofNat 1932891, Int.negSucc 1203693, Int.negSucc 104219, Int.negSucc 259874,
    Int.ofNat 133413, Int.ofNat 337396, Int.negSucc 167197, Int.ofNat 240661, Int.negSucc 276683, Int.negSucc 528195, Int.ofNat 672914, Int.ofNat 671768,
    Int.negSucc 641764, Int.negSucc 1178418, Int.ofNat 259563, Int.ofNat 1545144, Int.ofNat 3945931, Int.negSucc 24427754, Int.ofNat 89725768, Int.negSucc 221435903,
    Int.ofNat 250870541, Int.ofNat 245585667, Int.negSucc 1467349523, Int.ofNat 2781754318, Int.negSucc 3106927937, Int.ofNat 2138322038, Int.negSucc 713449463, Int.negSucc 210609420
],
  [
    Int.ofNat 7398627298675, Int.negSucc 5186043907846, Int.negSucc 11292161832812, Int.ofNat 14647277192410, Int.negSucc 3142374032856, Int.negSucc 8119324115992, Int.ofNat 8908133455681, Int.negSucc 3160544320556,
    Int.negSucc 1152476191074, Int.ofNat 1749436662694, Int.negSucc 790039567222, Int.ofNat 110863396087, Int.ofNat 57882338354, Int.negSucc 39297389913, Int.ofNat 12103583543, Int.negSucc 2350158505,
    Int.ofNat 295734379, Int.negSucc 18999114, Int.ofNat 5769878, Int.negSucc 4123783, Int.negSucc 341263, Int.negSucc 3345744, Int.ofNat 1000530, Int.ofNat 7304637,
    Int.negSucc 5047183, Int.negSucc 1927308, Int.ofNat 3708986, Int.negSucc 2678366, Int.negSucc 208693, Int.ofNat 2043865, Int.negSucc 499725, Int.negSucc 453295,
    Int.negSucc 115735, Int.ofNat 116275, Int.negSucc 57112, Int.negSucc 103723, Int.ofNat 700139, Int.ofNat 28596, Int.negSucc 1079925, Int.negSucc 556685,
    Int.ofNat 906265, Int.ofNat 2050051, Int.negSucc 1302559, Int.ofNat 19413507, Int.negSucc 140545986, Int.ofNat 560386164, Int.negSucc 1504297460, Int.ofNat 1961907389,
    Int.ofNat 2184238995, Int.negSucc 15166828488, Int.ofNat 31728664898, Int.negSucc 34724938763, Int.ofNat 12249576954, Int.ofNat 24677171117, Int.negSucc 52857506199, Int.ofNat 63082730729
],
  [
    Int.ofNat 765890565634, Int.negSucc 3102867541001, Int.ofNat 3477577970068, Int.ofNat 1214002369675, Int.negSucc 5640292240933, Int.ofNat 4130813246958, Int.ofNat 463803127450, Int.negSucc 2568323732643,
    Int.ofNat 1541974297931, Int.negSucc 44136346091, Int.negSucc 471820796956, Int.ofNat 336055734408, Int.negSucc 131108404720, Int.ofNat 33745814885, Int.negSucc 5973354950, Int.ofNat 708806454,
    Int.negSucc 50024768, Int.ofNat 1269777, Int.ofNat 1133596, Int.ofNat 526922, Int.negSucc 1716769, Int.ofNat 218870, Int.negSucc 1466829, Int.ofNat 1771163,
    Int.ofNat 1085576, Int.negSucc 2257920, Int.ofNat 1536361, Int.ofNat 301762, Int.negSucc 1349247, Int.ofNat 326650, Int.ofNat 80211, Int.ofNat 277683,
    Int.ofNat 43754, Int.negSucc 260549, Int.ofNat 200292, Int.negSucc 105401, Int.negSucc 335414, Int.ofNat 238709, Int.ofNat 491287, Int.ofNat 68184,
    Int.negSucc 658939, Int.negSucc 814501, Int.ofNat 935987, Int.negSucc 9222636, Int.ofNat 69600695, Int.negSucc 285569251, Int.ofNat 800414317, Int.negSucc 1193744975,
    Int.negSucc 595071436, Int.ofNat 7056204371, Int.negSucc 16172561392, Int.ofNat 19438964248, Int.negSucc 9997306148, Int.negSucc 7693572687, Int.ofNat 22114915361, Int.negSucc 27856278609
]
]

private def cd_LL_l3b_c5_fst_p6 : List (List Int) := [
  [
    Int.negSucc 5331988327814, Int.ofNat 4783997423563, Int.ofNat 6242721530250, Int.negSucc 10432848651729, Int.ofNat 4434066197970, Int.ofNat 3821250798384, Int.negSucc 6231773758607, Int.ofNat 3192913580470,
    Int.ofNat 150969587186, Int.negSucc 1167436477580, Int.ofNat 727797839755, Int.negSucc 212095484957, Int.ofNat 14168612255, Int.ofNat 12902040382, Int.negSucc 5776042154, Int.ofNat 1305446618,
    Int.negSucc 180308482, Int.ofNat 12481157, Int.negSucc 4203660, Int.ofNat 2408260, Int.ofNat 996683, Int.ofNat 1966249, Int.ofNat 52777, Int.negSucc 5359196,
    Int.ofNat 2654402, Int.ofNat 2231241, Int.negSucc 3017079, Int.ofNat 1529099, Int.ofNat 728512, Int.negSucc 1415883, Int.ofNat 309061, Int.ofNat 149122,
    Int.ofNat 24526, Int.ofNat 46258, Int.negSucc 55194, Int.ofNat 131224, Int.negSucc 245404, Int.negSucc 185040, Int.ofNat 363366, Int.ofNat 423307,
    Int.negSucc 94694, Int.negSucc 1017928, Int.ofNat 184944, Int.negSucc 9250786, Int.ofNat 63894314, Int.negSucc 247655255, Int.ofNat 639589442, Int.negSucc 720996419,
    Int.negSucc 1359864991, Int.ofNat 7224081267, Int.negSucc 14042434363, Int.ofNat 14050361277, Int.negSucc 2575156136, Int.negSucc 14633258203, Int.ofNat 27077423672, Int.negSucc 31214730052
],
  [
    Int.ofNat 1403264144001, Int.ofNat 400218844113, Int.negSucc 4647499028196, Int.ofNat 2941405524107, Int.ofNat 2268838531938, Int.negSucc 4218900259484, Int.ofNat 1935979116199, Int.ofNat 608142529186,
    Int.negSucc 1112815681492, Int.ofNat 452098947073, Int.ofNat 60998032692, Int.negSucc 154152425308, Int.ofNat 84939584044, Int.negSucc 27848531901, Int.ofNat 6193107938, Int.negSucc 959278479,
    Int.ofNat 99714351, Int.negSucc 5558323, Int.ofNat 670785, Int.negSucc 1083816, Int.ofNat 779373, Int.negSucc 760976, Int.ofNat 822552, Int.ofNat 642709,
    Int.negSucc 1479925, Int.ofNat 675428, Int.ofNat 3652, Int.negSucc 679336, Int.ofNat 578848, Int.ofNat 234523, Int.negSucc 102755, Int.negSucc 187654,
    Int.negSucc 66064, Int.ofNat 130845, Int.negSucc 130523, Int.negSucc 10284, Int.ofNat 409139, Int.ofNat 20517, Int.negSucc 664975, Int.negSucc 432028,
    Int.ofNat 715134, Int.ofNat 1387578, Int.negSucc 833749, Int.ofNat 10471956, Int.negSucc 81841039, Int.ofNat 333329080, Int.negSucc 924510376, Int.ofNat 1335068968,
    Int.ofNat 860560551, Int.negSucc 8472100439, Int.ofNat 18926735706, Int.negSucc 22198028739, Int.ofNat 10509449855, Int.ofNat 10569415492, Int.negSucc 27472074086, Int.ofNat 34067986881
],
  [
    Int.ofNat 2872495562106, Int.negSucc 3499514168395, Int.negSucc 1693131150928, Int.ofNat 5511651915003, Int.negSucc 4298526753743, Int.negSucc 272377317267, Int.ofNat 3192561602987, Int.negSucc 2525229940273,
    Int.ofNat 515296481429, Int.ofNat 548254216275, Int.negSucc 532369946587, Int.ofNat 230941393454, Int.negSucc 56910619424, Int.ofNat 6639749482, Int.ofNat 514529980, Int.negSucc 361052431,
    Int.ofNat 68053311, Int.negSucc 5404853, Int.ofNat 2484991, Int.negSucc 1068180, Int.negSucc 1117240, Int.negSucc 903806, Int.negSucc 448764, Int.ofNat 3245109,
    Int.negSucc 1005061, Int.negSucc 1867109, Int.ofNat 2038241, Int.negSucc 656392, Int.negSucc 787086, Int.ofNat 832278, Int.negSucc 191075, Int.negSucc 13419,
    Int.ofNat 47735, Int.negSucc 93733, Int.ofNat 121843, Int.negSucc 71021, Int.negSucc 141942, Int.ofNat 74493, Int.ofNat 288998, Int.ofNat 52550,
    Int.negSucc 547953, Int.negSucc 342805, Int.ofNat 517558, Int.ofNat 23050, Int.ofNat 8848137, Int.negSucc 47635949, Int.ofNat 174346099, Int.negSucc 432467952,
    Int.ofNat 518195949, Int.ofNat 386619206, Int.negSucc 2729620347, Int.ofNat 5354803179, Int.negSucc 6164506127, Int.ofNat 4519093343, Int.negSucc 1987658393, Int.ofNat 354033461
],
  [
    Int.negSucc 2219349737466, Int.ofNat 1513366706998, Int.ofNat 3463737710345, Int.negSucc 4398890562580, Int.ofNat 856430453621, Int.ofNat 2515372988188, Int.negSucc 2678798364769, Int.ofNat 912066751421,
    Int.ofNat 371428172122, Int.negSucc 527294601854, Int.ofNat 230043446030, Int.negSucc 27761565127, Int.negSucc 19648935632, Int.ofNat 12414125755, Int.negSucc 3750215131, Int.ofNat 720713449,
    Int.negSucc 90102845, Int.ofNat 5851629, Int.negSucc 1582121, Int.ofNat 1104876, Int.ofNat 128190, Int.ofNat 838815, Int.negSucc 208480, Int.negSucc 1921650,
    Int.ofNat 1268370, Int.ofNat 552439, Int.negSucc 993720, Int.ofNat 678673, Int.ofNat 76481, Int.negSucc 526334, Int.ofNat 148432, Int.ofNat 101440,
    Int.ofNat 10235, Int.negSucc 22022, Int.ofNat 12253, Int.ofNat 46462, Int.negSucc 153346, Int.negSucc 67793, Int.ofNat 221377, Int.ofNat 246386,
    Int.negSucc 111140, Int.negSucc 641699, Int.ofNat 175384, Int.negSucc 5956946, Int.ofNat 42158087, Int.negSucc 165648514, Int.ofNat 437832831, Int.negSucc 539456614,
    Int.negSucc 758027066, Int.ofNat 4637572678, Int.negSucc 9399782616, Int.ofNat 9916013648, Int.negSucc 2826340029, Int.negSucc 8362407485, Int.ofNat 16714173169, Int.negSucc 19644043523
],
  [
    Int.negSucc 646234816551, Int.ofNat 1463097184443, Int.negSucc 842807106049, Int.negSucc 1160172577936, Int.ofNat 2366076405394, Int.negSucc 1247014438317, Int.negSucc 597851758736, Int.ofNat 1157802562257,
    Int.negSucc 552623254375, Int.negSucc 64588331071, Int.ofNat 222725556128, Int.negSucc 137501302380, Int.ofNat 48921543412, Int.negSucc 11453596359, Int.ofNat 1787566270, Int.negSucc 169568624,
    Int.ofNat 6019507, Int.ofNat 222060, Int.negSucc 763460, Int.ofNat 115765, Int.ofNat 660461, Int.ofNat 142554, Int.ofNat 375711, Int.negSucc 1071303,
    Int.negSucc 4048, Int.ofNat 906587, Int.negSucc 792235, Int.ofNat 65918, Int.ofNat 457025, Int.negSucc 263959, Int.ofNat 60449, Int.negSucc 34749,
    Int.negSucc 46530, Int.ofNat 66786, Int.negSucc 91908, Int.ofNat 11735, Int.ofNat 210092, Int.ofNat 18799, Int.negSucc 378920, Int.negSucc 236042,
    Int.ofNat 500573, Int.ofNat 721047, Int.negSucc 490675, Int.ofNat 3592241, Int.negSucc 32961469, Int.ofNat 139519419, Int.negSucc 406293211, Int.ofNat 668925269,
    Int.ofNat 70242640, Int.negSucc 3177779549, Int.ofNat 7944170289, Int.negSucc 10292627573, Int.ofNat 6516763053, Int.ofNat 1702612129, Int.negSucc 8848949221, Int.ofNat 11936013507
],
  [
    Int.ofNat 1798257534456, Int.negSucc 1987737831019, Int.negSucc 1427610809146, Int.ofNat 3474342979217, Int.negSucc 2270466358842, Int.negSucc 563780534053, Int.ofNat 2034821936690, Int.negSucc 1403544414138,
    Int.ofNat 191212748500, Int.ofNat 360978521056, Int.negSucc 302382776445, Int.ofNat 118881769859, Int.negSucc 24776767826, Int.ofNat 1164154861, Int.ofNat 893965559, Int.negSucc 301365216,
    Int.ofNat 48973288, Int.negSucc 3623420, Int.ofNat 1504781, Int.negSucc 749033, Int.negSucc 567406, Int.negSucc 602181, Int.negSucc 144033, Int.ofNat 1926662,
    Int.negSucc 756208, Int.negSucc 994535, Int.ofNat 1175328, Int.negSucc 450942, Int.negSucc 377512, Int.ofNat 508654, Int.negSucc 141479, Int.negSucc 38515,
    Int.ofNat 34509, Int.negSucc 33955, Int.ofNat 63666, Int.negSucc 33034, Int.negSucc 83289, Int.ofNat 15875, Int.ofNat 187395, Int.ofNat 54218,
    Int.negSucc 353148, Int.negSucc 217731, Int.ofNat 298807, Int.ofNat 747611, Int.ofNat 1136380, Int.negSucc 12787898, Int.ofNat 64813702, Int.negSucc 218958872,
    Int.ofNat 410845140, Int.negSucc 243136956, Int.negSucc 749035232, Int.ofNat 2369871783, Int.negSucc 3635620995, Int.ofNat 3765421250, Int.negSucc 3026204649, Int.ofNat 2286787253
],
  [
    Int.negSucc 864061946156, Int.ofNat 579823414787, Int.ofNat 1365513116616, Int.negSucc 1713728876790, Int.ofNat 314065968788, Int.ofNat 997384573879, Int.negSucc 1044562879430, Int.ofNat 346938628309,
    Int.ofNat 150608007903, Int.negSucc 206060565586, Int.ofNat 88112967421, Int.negSucc 9614973271, Int.negSucc 8152416100, Int.ofNat 4971584251, Int.negSucc 1486509885, Int.ofNat 284075888,
    Int.negSucc 35371549, Int.ofNat 2285655, Int.negSucc 607286, Int.ofNat 432212, Int.ofNat 45433, Int.ofNat 321165, Int.negSucc 89381, Int.negSucc 728481,
    Int.ofNat 493282, Int.ofNat 203041, Int.negSucc 376458, Int.ofNat 260843, Int.ofNat 21570, Int.negSucc 201183, Int.ofNat 62887, Int.ofNat 41577,
    Int.negSucc 119, Int.negSucc 10465, Int.ofNat 3806, Int.ofNat 16515, Int.negSucc 48730, Int.negSucc 22015, Int.ofNat 63476, Int.ofNat 85308,
    Int.negSucc 13325, Int.negSucc 219090, Int.ofNat 42286, Int.negSucc 2295023, Int.ofNat 15760286, Int.negSucc 61380472, Int.ofNat 160386022, Int.negSucc 189278258,
    Int.negSucc 309029138, Int.ofNat 1754566417, Int.negSucc 3481909762, Int.ofNat 3578541361, Int.negSucc 842674845, Int.negSucc 3363173583, Int.ofNat 6452478691, Int.negSucc 7507364267
],
  [
    Int.negSucc 399482268258, Int.ofNat 727902861188, Int.negSucc 201326529825, Int.negSucc 738008564767, Int.ofNat 1097096019852, Int.negSucc 429009677739, Int.negSucc 401051373546, Int.ofNat 561619094675,
    Int.negSucc 227458105363, Int.negSucc 55328261225, Int.ofNat 110808818381, Int.negSucc 62657886429, Int.ofNat 20807655706, Int.negSucc 4478549698, Int.ofNat 607830694, Int.negSucc 39311974,
    Int.negSucc 1841060, Int.ofNat 381904, Int.negSucc 424479, Int.ofNat 117048, Int.ofNat 298070, Int.ofNat 112434, Int.ofNat 145926, Int.negSucc 579328,
    Int.ofNat 77019, Int.ofNat 427189, Int.negSucc 405134, Int.ofNat 68923, Int.ofNat 201894, Int.negSucc 147630, Int.ofNat 38604, Int.negSucc 6608,
    Int.negSucc 21974, Int.ofNat 26574, Int.negSucc 41170, Int.ofNat 5241, Int.ofNat 91735, Int.ofNat 12725, Int.negSucc 170446, Int.negSucc 108049,
    Int.ofNat 232249, Int.ofNat 319128, Int.negSucc 217719, Int.ofNat 1352620, Int.negSucc 13279569, Int.ofNat 56941177, Int.negSucc 168366548, Int.ofNat 287501442,
    Int.negSucc 9384256, Int.negSucc 1248837560, Int.ofNat 3245718481, Int.negSucc 4332864034, Int.ofNat 2938086682, Int.ofNat 338067861, Int.negSucc 3265151482, Int.ofNat 4568709927
]
]

def cd_LL_l3b_c5_fst_M : List (List Int) := cd_LL_l3b_c5_fst_p0 ++ cd_LL_l3b_c5_fst_p1 ++ cd_LL_l3b_c5_fst_p2 ++ cd_LL_l3b_c5_fst_p3 ++ cd_LL_l3b_c5_fst_p4 ++ cd_LL_l3b_c5_fst_p5 ++ cd_LL_l3b_c5_fst_p6
def cd_LL_l3b_c5_fst : List (List Int) × Nat := (cd_LL_l3b_c5_fst_M, 334678562473961)

private def cd_LL_l3b_c5_snd_p0 : List (List Int) := [
  [
    Int.ofNat 57398, Int.negSucc 101259, Int.ofNat 110338, Int.negSucc 242927, Int.ofNat 77933, Int.negSucc 378387, Int.negSucc 45935, Int.ofNat 339409,
    Int.negSucc 27480, Int.negSucc 97891, Int.ofNat 15296, Int.ofNat 14785, Int.negSucc 3323, Int.negSucc 1245, Int.ofNat 399, Int.ofNat 43,
    Int.negSucc 23, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 56862, Int.negSucc 45797, Int.ofNat 20656, Int.ofNat 196812, Int.negSucc 212042, Int.ofNat 433902, Int.negSucc 307663, Int.negSucc 106935,
    Int.ofNat 182304, Int.negSucc 31280, Int.negSucc 34430, Int.ofNat 15080, Int.ofNat 1679, Int.negSucc 2192, Int.ofNat 267, Int.ofNat 110,
    Int.negSucc 27, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 7456, Int.negSucc 170045, Int.negSucc 28080, Int.negSucc 227199, Int.negSucc 1341, Int.negSucc 245941, Int.ofNat 169858, Int.ofNat 286556,
    Int.negSucc 138089, Int.negSucc 85994, Int.ofNat 44495, Int.ofNat 10813, Int.negSucc 7499, Int.negSucc 347, Int.ofNat 682, Int.negSucc 46,
    Int.negSucc 31, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 298761, Int.negSucc 100408, Int.ofNat 511567, Int.negSucc 283890, Int.ofNat 91605, Int.negSucc 525468, Int.negSucc 844764, Int.ofNat 633864,
    Int.ofNat 361367, Int.negSucc 240959, Int.negSucc 65887, Int.ofNat 51562, Int.ofNat 3915, Int.negSucc 6439, Int.ofNat 460, Int.ofNat 378,
    Int.negSucc 55, Int.negSucc 13, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 351889, Int.negSucc 37092, Int.negSucc 720725, Int.ofNat 542021, Int.negSucc 430645, Int.ofNat 1224080, Int.ofNat 880805, Int.negSucc 876368,
    Int.negSucc 348797, Int.ofNat 243946, Int.ofNat 74981, Int.negSucc 45155, Int.negSucc 8238, Int.ofNat 5865, Int.ofNat 178, Int.negSucc 414,
    Int.ofNat 19, Int.ofNat 18, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 622406, Int.negSucc 168734, Int.ofNat 1194962, Int.negSucc 1022844, Int.ofNat 578745, Int.negSucc 2006460, Int.negSucc 1506925, Int.ofNat 1714562,
    Int.ofNat 557073, Int.negSucc 529305, Int.negSucc 99026, Int.ofNat 98853, Int.ofNat 6370, Int.negSucc 11795, Int.ofNat 673, Int.ofNat 721,
    Int.negSucc 88, Int.negSucc 27, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 674225, Int.ofNat 217532, Int.negSucc 1342130, Int.ofNat 1385595, Int.negSucc 786443, Int.ofNat 2689704, Int.ofNat 1465137, Int.negSucc 2142880,
    Int.negSucc 473879, Int.ofNat 617182, Int.ofNat 76590, Int.negSucc 107394, Int.negSucc 3727, Int.ofNat 12239, Int.negSucc 834, Int.negSucc 739,
    Int.ofNat 94, Int.ofNat 28, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 480102, Int.negSucc 99234, Int.ofNat 996653, Int.negSucc 1033167, Int.ofNat 669686, Int.negSucc 2074173, Int.negSucc 1019496, Int.ofNat 1542817,
    Int.ofNat 320550, Int.negSucc 420990, Int.negSucc 55821, Int.ofNat 70830, Int.ofNat 4164, Int.negSucc 8138, Int.ofNat 327, Int.ofNat 519,
    Int.negSucc 50, Int.negSucc 21, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3b_c5_snd_p1 : List (List Int) := [
  [
    Int.negSucc 317970, Int.ofNat 283429, Int.negSucc 595842, Int.ofNat 826820, Int.negSucc 307472, Int.ofNat 1396576, Int.ofNat 577516, Int.negSucc 1259727,
    Int.negSucc 122729, Int.ofNat 380829, Int.negSucc 1394, Int.negSucc 64343, Int.ofNat 5480, Int.ofNat 6547, Int.negSucc 1144, Int.negSucc 321,
    Int.ofNat 82, Int.ofNat 9, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 381164, Int.ofNat 176920, Int.negSucc 660913, Int.ofNat 460833, Int.negSucc 154803, Int.ofNat 806809, Int.ofNat 1016964, Int.negSucc 923047,
    Int.negSucc 407797, Int.ofNat 335681, Int.ofNat 68327, Int.negSucc 68542, Int.negSucc 2673, Int.ofNat 8225, Int.negSucc 764, Int.negSucc 466,
    Int.ofNat 78, Int.ofNat 16, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 583941, Int.negSucc 317767, Int.ofNat 1110307, Int.negSucc 1229914, Int.ofNat 557177, Int.negSucc 2233348, Int.negSucc 1243382, Int.ofNat 1944757,
    Int.ofNat 382595, Int.negSucc 589581, Int.negSucc 48960, Int.ofNat 104002, Int.negSucc 1269, Int.negSucc 11456, Int.ofNat 1287, Int.ofNat 635,
    Int.negSucc 113, Int.negSucc 22, Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 9653, Int.negSucc 71772, Int.negSucc 99356, Int.ofNat 221757, Int.negSucc 239305, Int.ofNat 535013, Int.negSucc 94653, Int.negSucc 192164,
    Int.ofNat 76317, Int.ofNat 615, Int.negSucc 9981, Int.ofNat 6959, Int.negSucc 1059, Int.negSucc 942, Int.ofNat 352, Int.ofNat 19,
    Int.negSucc 24, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 234413, Int.ofNat 126533, Int.negSucc 437616, Int.ofNat 461172, Int.negSucc 198402, Int.ofNat 832743, Int.ofNat 518448, Int.negSucc 749171,
    Int.negSucc 168892, Int.ofNat 233031, Int.ofNat 23016, Int.negSucc 42054, Int.ofNat 240, Int.ofNat 4693, Int.negSucc 520, Int.negSucc 260,
    Int.ofNat 46, Int.ofNat 8, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 50560, Int.ofNat 14614, Int.ofNat 127529, Int.negSucc 160955, Int.ofNat 133790, Int.negSucc 353857, Int.negSucc 77767, Int.ofNat 201906,
    Int.ofNat 13220, Int.negSucc 40096, Int.negSucc 3727, Int.ofNat 4814, Int.ofNat 886, Int.negSucc 532, Int.negSucc 83, Int.ofNat 46,
    Int.ofNat 2, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 47892, Int.negSucc 28676, Int.ofNat 86570, Int.negSucc 88272, Int.ofNat 32573, Int.negSucc 154834, Int.negSucc 109273, Int.ofNat 148689,
    Int.ofNat 36964, Int.negSucc 48147, Int.negSucc 4978, Int.ofNat 8909, Int.negSucc 99, Int.negSucc 997, Int.ofNat 120, Int.ofNat 54,
    Int.negSucc 10, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 16199, Int.negSucc 1760, Int.negSucc 37541, Int.ofNat 42970, Int.negSucc 33378, Int.ofNat 92564, Int.ofNat 29853, Int.negSucc 57702,
    Int.negSucc 7815, Int.ofNat 13096, Int.ofNat 1698, Int.negSucc 1882, Int.negSucc 250, Int.ofNat 216, Int.ofNat 12, Int.negSucc 16,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c5_snd_p2 : List (List Int) := [
  [
    Int.negSucc 5915, Int.ofNat 4309, Int.negSucc 10097, Int.ofNat 9952, Int.negSucc 2399, Int.ofNat 16296, Int.ofNat 14014, Int.negSucc 17812,
    Int.negSucc 4923, Int.ofNat 6159, Int.ofNat 623, Int.negSucc 1178, Int.ofNat 30, Int.ofNat 131, Int.negSucc 18, Int.negSucc 6,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2791, Int.ofNat 128, Int.ofNat 6255, Int.negSucc 6837, Int.ofNat 5138, Int.negSucc 14600, Int.negSucc 5470, Int.ofNat 9475,
    Int.ofNat 1585, Int.negSucc 2266, Int.negSucc 328, Int.ofNat 345, Int.ofNat 41, Int.negSucc 40, Int.negSucc 1, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 457, Int.negSucc 464, Int.ofNat 687, Int.negSucc 640, Int.negSucc 65, Int.negSucc 842, Int.negSucc 1152, Int.ofNat 1314,
    Int.ofNat 426, Int.negSucc 515, Int.negSucc 46, Int.ofNat 104, Int.negSucc 5, Int.negSucc 11, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 319, Int.negSucc 4, Int.negSucc 701, Int.ofNat 744, Int.negSucc 548, Int.ofNat 1582, Int.ofNat 647, Int.negSucc 1052,
    Int.negSucc 197, Int.ofNat 259, Int.ofNat 40, Int.negSucc 40, Int.negSucc 4, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19, Int.ofNat 37, Int.negSucc 16, Int.ofNat 11, Int.ofNat 35, Int.negSucc 18, Int.ofNat 56, Int.negSucc 48,
    Int.negSucc 23, Int.ofNat 27, Int.ofNat 1, Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26, Int.negSucc 0, Int.ofNat 57, Int.negSucc 59, Int.ofNat 43, Int.negSucc 125, Int.negSucc 54, Int.ofNat 85,
    Int.ofNat 17, Int.negSucc 21, Int.negSucc 3, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.ofNat 2, Int.negSucc 4, Int.ofNat 7, Int.negSucc 0, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 7, Int.ofNat 3, Int.negSucc 5,
    Int.negSucc 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c5_snd_p3 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c5_snd_p4 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3b_c5_snd_p5 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3b_c5_snd_p6 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l3b_c5_snd_M : List (List Int) := cd_LL_l3b_c5_snd_p0 ++ cd_LL_l3b_c5_snd_p1 ++ cd_LL_l3b_c5_snd_p2 ++ cd_LL_l3b_c5_snd_p3 ++ cd_LL_l3b_c5_snd_p4 ++ cd_LL_l3b_c5_snd_p5 ++ cd_LL_l3b_c5_snd_p6
def cd_LL_l3b_c5_snd : List (List Int) × Nat := (cd_LL_l3b_c5_snd_M, 399884480)

def cd_LL_l3b_c5 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l3b_c5_fst, cd_LL_l3b_c5_snd)
theorem cert_cd_LL_l3b_c5 :
    bTube2DPairEq (fBuildCdChunk true false 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      cd_LL_l3b_c5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

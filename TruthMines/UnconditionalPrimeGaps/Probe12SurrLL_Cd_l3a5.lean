import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Cd_l3a4

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l3a_c5_fst_p0 : List (List Int) := [
  [
    Int.negSucc 374237474049, Int.ofNat 1265544450458, Int.negSucc 1149441046222, Int.negSucc 839977471134, Int.ofNat 2295725649749, Int.negSucc 1249853551402, Int.negSucc 639075422045, Int.ofNat 1163250912164,
    Int.negSucc 480562310097, Int.negSucc 157494058223, Int.ofNat 285917098428, Int.negSucc 166902570470, Int.ofNat 59260092797, Int.negSucc 14297819687, Int.ofNat 2395291745, Int.negSucc 268642299,
    Int.ofNat 18518501, Int.ofNat 1377186, Int.negSucc 1283518, Int.negSucc 3792779, Int.ofNat 4500754, Int.ofNat 521374, Int.negSucc 5562335, Int.ofNat 5290907,
    Int.ofNat 3796573, Int.negSucc 8516446, Int.negSucc 1590524, Int.ofNat 7722290, Int.ofNat 420038, Int.negSucc 5027962, Int.negSucc 150959, Int.ofNat 2613268,
    Int.ofNat 197706, Int.negSucc 1179601, Int.negSucc 231804, Int.ofNat 515828, Int.ofNat 201325, Int.negSucc 265703, Int.negSucc 137146, Int.ofNat 179347,
    Int.ofNat 57767, Int.negSucc 121020, Int.ofNat 11890, Int.ofNat 61103, Int.negSucc 38157, Int.negSucc 12557, Int.ofNat 21587, Int.negSucc 8787,
    Int.negSucc 4956, Int.negSucc 2094, Int.ofNat 17845, Int.negSucc 26034, Int.ofNat 15718, Int.ofNat 4192, Int.negSucc 17693, Int.ofNat 22232
],
  [
    Int.negSucc 265955863158, Int.ofNat 1204119027575, Int.negSucc 1459693558398, Int.negSucc 358065900976, Int.ofNat 2216782717725, Int.negSucc 1758746155568, Int.negSucc 47909320197, Int.ofNat 979543398822,
    Int.negSucc 653935081827, Int.ofNat 70492630167, Int.ofNat 158166704069, Int.negSucc 123835360799, Int.ofNat 50135438584, Int.negSucc 13217097251, Int.ofNat 2384114783, Int.negSucc 288145761,
    Int.ofNat 25785021, Int.negSucc 3955300, Int.ofNat 1188853, Int.negSucc 343000, Int.negSucc 4208585, Int.ofNat 5181422, Int.ofNat 1983251, Int.negSucc 6597948,
    Int.ofNat 620069, Int.ofNat 5114595, Int.negSucc 1233668, Int.negSucc 2962441, Int.ofNat 724660, Int.ofNat 1396856, Int.negSucc 205590, Int.negSucc 563160,
    Int.negSucc 23007, Int.ofNat 198728, Int.ofNat 68993, Int.negSucc 62702, Int.negSucc 55982, Int.ofNat 22364, Int.ofNat 36274, Int.negSucc 14326,
    Int.negSucc 20745, Int.ofNat 11615, Int.ofNat 8292, Int.negSucc 9098, Int.ofNat 520, Int.ofNat 4739, Int.negSucc 1974, Int.negSucc 705,
    Int.ofNat 2191, Int.negSucc 1180, Int.negSucc 249, Int.ofNat 1130, Int.negSucc 1129, Int.ofNat 405, Int.negSucc 747, Int.ofNat 1047
],
  [
    Int.ofNat 1661146096364, Int.negSucc 6551003805653, Int.ofNat 7069850628030, Int.ofNat 3001402091169, Int.negSucc 11988501385631, Int.ofNat 8215425534273, Int.ofNat 1596473647511, Int.negSucc 5636941014679,
    Int.ofNat 3093004909604, Int.ofNat 139709676490, Int.negSucc 1131436541518, Int.ofNat 757064296633, Int.negSucc 287697459748, Int.ofNat 72846729021, Int.negSucc 12727488115, Int.ofNat 1487961214,
    Int.negSucc 112663864, Int.ofNat 5264681, Int.ofNat 327473, Int.ofNat 8826949, Int.negSucc 4659256, Int.negSucc 8635910, Int.ofNat 9892621, Int.ofNat 2903098,
    Int.negSucc 9666120, Int.ofNat 905905, Int.ofNat 6708046, Int.negSucc 1852269, Int.negSucc 4024855, Int.ofNat 1519893, Int.ofNat 2312480, Int.negSucc 974806,
    Int.negSucc 1337764, Int.ofNat 565330, Int.ofNat 804331, Int.negSucc 347228, Int.negSucc 513013, Int.ofNat 274120, Int.ofNat 320328, Int.negSucc 249338,
    Int.negSucc 140454, Int.ofNat 200175, Int.negSucc 8675, Int.negSucc 115442, Int.ofNat 65411, Int.ofNat 20950, Int.negSucc 40760, Int.ofNat 16973,
    Int.ofNat 9481, Int.ofNat 1049, Int.negSucc 23429, Int.ofNat 38843, Int.negSucc 21752, Int.negSucc 946, Int.ofNat 17899, Int.negSucc 17456
],
  [
    Int.ofNat 2244422682530, Int.negSucc 9092530874691, Int.ofNat 10061370586217, Int.ofNat 3865724848960, Int.negSucc 16660925087733, Int.ofNat 11789239594576, Int.ofNat 1835004096362, Int.negSucc 7736780427091,
    Int.ofNat 4426135361642, Int.ofNat 44394392347, Int.negSucc 1493050104878, Int.ofNat 1027008502286, Int.negSucc 395060266883, Int.ofNat 100843477703, Int.negSucc 17736011451, Int.ofNat 2087699848,
    Int.negSucc 162420923, Int.ofNat 10948703, Int.negSucc 1062683, Int.ofNat 10084036, Int.negSucc 514400, Int.negSucc 15444375, Int.ofNat 8567924, Int.ofNat 11551541,
    Int.negSucc 10942340, Int.negSucc 6584590, Int.ofNat 8428499, Int.ofNat 3201495, Int.negSucc 5128957, Int.negSucc 1239198, Int.ofNat 2795111, Int.ofNat 274627,
    Int.negSucc 1484579, Int.ofNat 84654, Int.ofNat 828151, Int.negSucc 188387, Int.negSucc 510588, Int.ofNat 229040, Int.ofNat 316723, Int.negSucc 237668,
    Int.negSucc 134420, Int.ofNat 198593, Int.negSucc 15952, Int.negSucc 114657, Int.ofNat 68927, Int.ofNat 16788, Int.negSucc 41752, Int.ofNat 19031,
    Int.ofNat 7895, Int.ofNat 1627, Int.negSucc 22938, Int.ofNat 38537, Int.negSucc 20689, Int.negSucc 425, Int.ofNat 17432, Int.negSucc 15666
],
  [
    Int.ofNat 1082621118695, Int.negSucc 4692296979901, Int.ofNat 5499584648740, Int.ofNat 1624426438864, Int.negSucc 8625001858575, Int.ofNat 6561932050116, Int.ofNat 476601513954, Int.negSucc 3885545313196,
    Int.ofNat 2449071830487, Int.negSucc 161985050171, Int.negSucc 674920324042, Int.ofNat 500640239973, Int.negSucc 198626881853, Int.ofNat 51716103435, Int.negSucc 9241187966, Int.ofNat 1104969282,
    Int.negSucc 90085338, Int.ofNat 9491177, Int.negSucc 2142469, Int.ofNat 2406493, Int.ofNat 5827584, Int.negSucc 10842579, Int.negSucc 1471352, Int.ofNat 13999031,
    Int.negSucc 2135627, Int.negSucc 12837933, Int.ofNat 2666657, Int.ofNat 9196375, Int.negSucc 1786051, Int.negSucc 5260964, Int.ofNat 875682, Int.ofNat 2461907,
    Int.negSucc 333339, Int.negSucc 971167, Int.ofNat 102108, Int.ofNat 328772, Int.negSucc 35222, Int.negSucc 93948, Int.ofNat 18380, Int.ofNat 21024,
    Int.negSucc 2251, Int.ofNat 1948, Int.negSucc 8844, Int.negSucc 3848, Int.ofNat 7016, Int.negSucc 5842, Int.negSucc 3154, Int.ofNat 3720,
    Int.negSucc 1878, Int.ofNat 158, Int.ofNat 1634, Int.negSucc 764, Int.ofNat 2066, Int.ofNat 1683, Int.negSucc 2409, Int.ofNat 5879
],
  [
    Int.ofNat 171663415979, Int.negSucc 1137079514702, Int.ofNat 1701183588512, Int.negSucc 50665886311, Int.negSucc 2122331317186, Int.ofNat 2163205703872, Int.negSucc 448527297742, Int.negSucc 813094044267,
    Int.ofNat 791172117805, Int.negSucc 260929226594, Int.negSucc 48947357756, Int.ofNat 86116938407, Int.negSucc 41839661636, Int.ofNat 12142174891, Int.negSucc 2345323385, Int.ofNat 300905621,
    Int.negSucc 29250623, Int.ofNat 6802150, Int.negSucc 2349486, Int.negSucc 2779860, Int.ofNat 8535324, Int.negSucc 5886630, Int.negSucc 7389319, Int.ofNat 12706558,
    Int.ofNat 3885614, Int.negSucc 14098855, Int.negSucc 1652833, Int.ofNat 11039728, Int.ofNat 823058, Int.negSucc 6690419, Int.negSucc 591821, Int.ofNat 3323099,
    Int.ofNat 490640, Int.negSucc 1429788, Int.negSucc 382626, Int.ofNat 581217, Int.ofNat 269776, Int.negSucc 272762, Int.negSucc 170799, Int.ofNat 174797,
    Int.ofNat 80820, Int.negSucc 118825, Int.negSucc 3609, Int.ofNat 65192, Int.negSucc 32023, Int.negSucc 18924, Int.ofNat 21183, Int.negSucc 6336,
    Int.negSucc 7637, Int.negSucc 758, Int.ofNat 16312, Int.negSucc 24690, Int.ofNat 15605, Int.ofNat 2448, Int.negSucc 13783, Int.ofNat 17503
],
  [
    Int.ofNat 1357515937106, Int.negSucc 5852417713161, Int.ofNat 6830178990938, Int.ofNat 2060672756700, Int.negSucc 10753976266248, Int.ofNat 8138472094680, Int.ofNat 638675386507, Int.negSucc 4855562280197,
    Int.ofNat 3038339749076, Int.negSucc 184268711425, Int.negSucc 850883097066, Int.ofNat 627187972846, Int.negSucc 248223435783, Int.ofNat 64530388090, Int.negSucc 11516701684, Int.ofNat 1375986307,
    Int.negSucc 112595830, Int.ofNat 11694800, Int.negSucc 2451011, Int.ofNat 3350940, Int.ofNat 7182481, Int.negSucc 13875667, Int.negSucc 1631653, Int.ofNat 16560082,
    Int.negSucc 2608774, Int.negSucc 13906293, Int.ofNat 2849659, Int.ofNat 9288892, Int.negSucc 1621115, Int.negSucc 5066342, Int.ofNat 649756, Int.ofNat 2285531,
    Int.negSucc 195840, Int.negSucc 860964, Int.ofNat 49242, Int.ofNat 263406, Int.negSucc 23808, Int.negSucc 51804, Int.ofNat 17493, Int.negSucc 8838,
    Int.ofNat 2694, Int.ofNat 20220, Int.negSucc 18574, Int.negSucc 9940, Int.ofNat 15327, Int.negSucc 7126, Int.negSucc 6223, Int.ofNat 6085,
    Int.negSucc 2540, Int.ofNat 1270, Int.negSucc 1976, Int.ofNat 3853, Int.negSucc 446, Int.ofNat 13, Int.ofNat 2507, Int.negSucc 437
],
  [
    Int.ofNat 3775870705024, Int.negSucc 15620939074165, Int.ofNat 17611289406714, Int.ofNat 6247034698035, Int.negSucc 28649478979625, Int.ofNat 20759264468846, Int.ofNat 2652796320431, Int.negSucc 13175995710124,
    Int.ofNat 7777285938294, Int.negSucc 119130129322, Int.negSucc 2463796740741, Int.ofNat 1733229259014, Int.negSucc 673121012366, Int.ofNat 172895848864, Int.negSucc 30561294407, Int.ofNat 3617054085,
    Int.negSucc 288591891, Int.ofNat 23949025, Int.negSucc 3602711, Int.ofNat 14650082, Int.ofNat 7772420, Int.negSucc 32192162, Int.ofNat 7254314, Int.ofNat 29149923,
    Int.negSucc 14602239, Int.negSucc 18829323, Int.ofNat 11787187, Int.ofNat 9861962, Int.negSucc 6615308, Int.negSucc 4243896, Int.ofNat 3138005, Int.ofNat 1399327,
    Int.negSucc 1484119, Int.negSucc 231974, Int.ofNat 807257, Int.negSucc 164642, Int.negSucc 523758, Int.ofNat 291543, Int.ofNat 336144, Int.negSucc 312382,
    Int.negSucc 126558, Int.ofNat 255335, Int.negSucc 48726, Int.negSucc 137229, Int.ofNat 98135, Int.ofNat 10150, Int.negSucc 53516, Int.ofNat 28605,
    Int.ofNat 5069, Int.ofNat 5104, Int.negSucc 32667, Int.ofNat 52117, Int.negSucc 26966, Int.negSucc 3678, Int.ofNat 29722, Int.negSucc 29469
]
]

private def cd_LL_l3a_c5_fst_p1 : List (List Int) := [
  [
    Int.ofNat 4758146282333, Int.negSucc 19831348495832, Int.ofNat 22502434816330, Int.ofNat 7756509350662, Int.negSucc 36383481575014, Int.ofNat 26578598014402, Int.ofNat 3146737889101, Int.negSucc 16676495380344,
    Int.ofNat 9950482835021, Int.negSucc 237846518538, Int.negSucc 3083036622248, Int.ofNat 2186604769422, Int.negSucc 852080150068, Int.ofNat 219342432854, Int.negSucc 38839208794, Int.ofNat 4605224052,
    Int.negSucc 370420619, Int.ofNat 32712128, Int.negSucc 5469437, Int.ofNat 17395287, Int.ofNat 13723111, Int.negSucc 43354816, Int.ofNat 5991373, Int.ofNat 41512482,
    Int.negSucc 17015219, Int.negSucc 27993341, Int.ofNat 14284381, Int.ofNat 15198277, Int.negSucc 7896050, Int.negSucc 6817349, Int.ofNat 3547319, Int.ofNat 2438444,
    Int.negSucc 1556302, Int.negSucc 571926, Int.ofNat 807810, Int.negSucc 92621, Int.negSucc 527571, Int.ofNat 304932, Int.ofNat 342603, Int.negSucc 344088,
    Int.negSucc 119451, Int.ofNat 282017, Int.negSucc 67933, Int.negSucc 147583, Int.ofNat 113746, Int.ofNat 5148, Int.negSucc 59580, Int.ofNat 34128,
    Int.ofNat 2981, Int.ofNat 7136, Int.negSucc 37304, Int.ofNat 58683, Int.negSucc 29631, Int.negSucc 5069, Int.ofNat 35619, Int.negSucc 35641
],
  [
    Int.ofNat 3236944265839, Int.negSucc 13947483637588, Int.ofNat 16271274837845, Int.ofNat 4917663612719, Int.negSucc 25626335699688, Int.ofNat 19384486768921, Int.ofNat 1531165237742, Int.negSucc 11572287722082,
    Int.ofNat 7236210372706, Int.negSucc 434768820818, Int.negSucc 2029897027921, Int.ofNat 1495298178447, Int.negSucc 591654593985, Int.ofNat 153788912493, Int.negSucc 27442162403, Int.ofNat 3279454489,
    Int.negSucc 271344998, Int.ofNat 29265808, Int.negSucc 6269032, Int.ofNat 8356668, Int.ofNat 19885533, Int.negSucc 36302353, Int.negSucc 5049961, Int.ofNat 41542063,
    Int.negSucc 6757673, Int.negSucc 32184538, Int.ofNat 7303700, Int.ofNat 19704681, Int.negSucc 3741004, Int.negSucc 9982595, Int.ofNat 1158195, Int.ofNat 4236196,
    Int.negSucc 158425, Int.negSucc 1487279, Int.negSucc 45470, Int.ofNat 390517, Int.ofNat 20238, Int.negSucc 25403, Int.ofNat 611, Int.negSucc 64368,
    Int.ofNat 31660, Int.ofNat 63685, Int.negSucc 60006, Int.negSucc 22864, Int.ofNat 43992, Int.negSucc 19210, Int.negSucc 15919, Int.ofNat 16475,
    Int.negSucc 7751, Int.ofNat 5763, Int.negSucc 10882, Int.ofNat 15652, Int.negSucc 5085, Int.negSucc 3480, Int.ofNat 14996, Int.negSucc 14322
],
  [
    Int.ofNat 1150887613995, Int.negSucc 5458922196854, Int.ofNat 6840321775976, Int.ofNat 1354813119912, Int.negSucc 10069514159671, Int.ofNat 8319813506717, Int.negSucc 123658838917, Int.negSucc 4363267091681,
    Int.ofNat 3084225545380, Int.negSucc 453601628904, Int.negSucc 647783148969, Int.ofNat 540140140419, Int.negSucc 223491058618, Int.ofNat 59686433567, Int.negSucc 10874224792, Int.ofNat 1326712060,
    Int.negSucc 117990995, Int.ofNat 18181972, Int.negSucc 5005906, Int.negSucc 807475, Int.ofNat 18831816, Int.negSucc 20617390, Int.negSucc 11928513, Int.ofNat 29335690,
    Int.ofNat 2993049, Int.negSucc 25444262, Int.negSucc 243899, Int.ofNat 16765350, Int.ofNat 678499, Int.negSucc 9037840, Int.negSucc 1127973, Int.ofNat 4132107,
    Int.ofNat 1018381, Int.negSucc 1642719, Int.negSucc 705554, Int.ofNat 598385, Int.ofNat 437237, Int.negSucc 248297, Int.negSucc 261307, Int.ofNat 155621,
    Int.ofNat 139192, Int.negSucc 114961, Int.negSucc 39115, Int.ofNat 76897, Int.negSucc 19604, Int.negSucc 32145, Int.ofNat 21125, Int.negSucc 1225,
    Int.negSucc 13743, Int.ofNat 3407, Int.ofNat 11050, Int.negSucc 20026, Int.ofNat 14071, Int.negSucc 1934, Int.negSucc 3239, Int.ofNat 3525
],
  [
    Int.ofNat 788975940184, Int.negSucc 3614427364254, Int.ofNat 4419689120165, Int.ofNat 1028640943190, Int.negSucc 6657042144320, Int.ofNat 5338227334938, Int.ofNat 85352053215, Int.negSucc 2926642372374,
    Int.ofNat 1983055034892, Int.negSucc 234384325538, Int.negSucc 462949540333, Int.ofNat 368076576320, Int.negSucc 149839071450, Int.ofNat 39633275366, Int.negSucc 7167929344, Int.ofNat 868845676,
    Int.negSucc 76544593, Int.ofNat 10926767, Int.negSucc 2785228, Int.ofNat 526427, Int.ofNat 10818665, Int.negSucc 13238261, Int.negSucc 6071587, Int.ofNat 16808970,
    Int.ofNat 788127, Int.negSucc 13026681, Int.ofNat 308300, Int.ofNat 7684213, Int.ofNat 366988, Int.negSucc 3766458, Int.negSucc 745319, Int.ofNat 1591689,
    Int.ofNat 639104, Int.negSucc 580608, Int.negSucc 405770, Int.ofNat 183443, Int.ofNat 231242, Int.negSucc 63319, Int.negSucc 132782, Int.ofNat 40305,
    Int.ofNat 75242, Int.negSucc 36138, Int.negSucc 29978, Int.ofNat 31508, Int.negSucc 776, Int.negSucc 16809, Int.ofNat 7186, Int.ofNat 1856,
    Int.negSucc 7442, Int.ofNat 3149, Int.ofNat 945, Int.negSucc 4280, Int.ofNat 3755, Int.negSucc 2974, Int.ofNat 4369, Int.negSucc 6233
],
  [
    Int.ofNat 1573262282288, Int.negSucc 6410292159571, Int.ofNat 7130887884533, Int.ofNat 2678698738678, Int.negSucc 11746771341235, Int.ofNat 8368394206342, Int.ofNat 1235251820276, Int.negSucc 5439146436322,
    Int.ofNat 3138882398448, Int.ofNat 9388989013, Int.negSucc 1041033339806, Int.ofNat 720423348321, Int.negSucc 277851866100, Int.ofNat 71047168172, Int.negSucc 12511773699, Int.ofNat 1476328868,
    Int.negSucc 118599877, Int.ofNat 9540834, Int.negSucc 1193829, Int.ofNat 7100558, Int.ofNat 3108716, Int.negSucc 14422729, Int.ofNat 3940567, Int.ofNat 10594015,
    Int.negSucc 7145104, Int.negSucc 3735322, Int.ofNat 5295237, Int.negSucc 305870, Int.negSucc 2553089, Int.ofNat 1333656, Int.ofNat 990893, Int.negSucc 1074616,
    Int.negSucc 437591, Int.ofNat 648609, Int.ofNat 284777, Int.negSucc 379713, Int.negSucc 220447, Int.ofNat 260231, Int.ofNat 149498, Int.negSucc 206106,
    Int.negSucc 52354, Int.ofNat 147783, Int.negSucc 32278, Int.negSucc 72499, Int.ofNat 54934, Int.ofNat 6705, Int.negSucc 28381, Int.ofNat 15097,
    Int.ofNat 2561, Int.ofNat 4305, Int.negSucc 22233, Int.ofNat 32600, Int.negSucc 18030, Int.negSucc 4974, Int.ofNat 22821, Int.negSucc 26843
],
  [
    Int.ofNat 647109823459, Int.negSucc 2467064035256, Int.ofNat 2575432002033, Int.ofNat 1234336474327, Int.negSucc 4505475030190, Int.ofNat 2957539137795, Int.ofNat 733801455981, Int.negSucc 2151702523922,
    Int.ofNat 1116980015568, Int.ofNat 105419130593, Int.negSucc 453226746858, Int.ofNat 293395097605, Int.negSucc 109813393248, Int.ofNat 27520047182, Int.negSucc 4765910853, Int.ofNat 553216431,
    Int.negSucc 43219871, Int.ofNat 2074784, Int.ofNat 227567, Int.ofNat 4372108, Int.negSucc 1154967, Int.negSucc 5094125, Int.ofNat 4341620, Int.ofNat 538234,
    Int.negSucc 4937173, Int.ofNat 3793037, Int.ofNat 3274671, Int.negSucc 4829098, Int.negSucc 1543495, Int.ofNat 3595095, Int.ofNat 641913, Int.negSucc 2014754,
    Int.negSucc 339327, Int.ofNat 961858, Int.ofNat 246351, Int.negSucc 445278, Int.negSucc 187864, Int.ofNat 243070, Int.ofNat 124478, Int.negSucc 169227,
    Int.negSucc 49366, Int.ofNat 115547, Int.negSucc 16509, Int.negSucc 57586, Int.ofNat 38656, Int.ofNat 9844, Int.negSucc 21190, Int.ofNat 9688,
    Int.ofNat 3723, Int.ofNat 2857, Int.negSucc 17639, Int.ofNat 25610, Int.negSucc 14999, Int.negSucc 3888, Int.ofNat 17480, Int.negSucc 21620
],
  [
    Int.negSucc 2888897676954, Int.ofNat 12051993614382, Int.negSucc 13686146303418, Int.negSucc 4701257574981, Int.ofNat 22113093143715, Int.negSucc 16169953044118, Int.negSucc 1896091607904, Int.ofNat 10131805025171,
    Int.negSucc 6053657629074, Int.ofNat 151350875593, Int.ofNat 1870216411593, Int.negSucc 1327829571145, Int.ofNat 517655111341, Int.negSucc 133291726807, Int.ofNat 23608048791, Int.negSucc 2799302122,
    Int.ofNat 223603135, Int.negSucc 19165322, Int.ofNat 3084796, Int.negSucc 10300485, Int.negSucc 6898047, Int.ofNat 24577921, Int.negSucc 4138688, Int.negSucc 24117520,
    Int.ofNat 9849532, Int.ofNat 17550722, Int.negSucc 8195613, Int.negSucc 10575559, Int.ofNat 4707098, Int.ofNat 5295489, Int.negSucc 2274818, Int.negSucc 2150922,
    Int.ofNat 1068048, Int.ofNat 660037, Int.negSucc 559442, Int.negSucc 75107, Int.ofNat 353396, Int.negSucc 130470, Int.negSucc 225834, Int.ofNat 184066,
    Int.ofNat 83905, Int.negSucc 161439, Int.ofNat 33339, Int.ofNat 88917, Int.negSucc 64760, Int.negSucc 3895, Int.ofNat 35246, Int.negSucc 19585,
    Int.negSucc 2547, Int.negSucc 2872, Int.ofNat 19192, Int.negSucc 31864, Int.ofNat 15659, Int.ofNat 1305, Int.negSucc 16842, Int.ofNat 14634
],
  [
    Int.negSucc 6351421943597, Int.ofNat 26509161909659, Int.negSucc 30116028744693, Int.negSucc 10324458999802, Int.ofNat 48637934007023, Int.negSucc 35584851015890, Int.negSucc 4150656908608, Int.ofNat 22279176689878,
    Int.negSucc 13320511979481, Int.ofNat 339761416710, Int.ofNat 4109890946076, Int.negSucc 2919426822242, Int.ofNat 1138379281322, Int.negSucc 293162855478, Int.ofNat 51927977272, Int.negSucc 6159315842,
    Int.ofNat 495745672, Int.negSucc 44004345, Int.ofNat 7356089, Int.negSucc 22908232, Int.negSucc 18753338, Int.ofNat 57980659, Int.negSucc 7363250, Int.negSucc 55871245,
    Int.ofNat 21983368, Int.ofNat 37931968, Int.negSucc 18389765, Int.negSucc 20768474, Int.ofNat 10047245, Int.ofNat 9418619, Int.negSucc 4446880, Int.negSucc 3425802,
    Int.ofNat 1932084, Int.ofNat 840375, Int.negSucc 1008808, Int.ofNat 91661, Int.ofNat 669346, Int.negSucc 391067, Int.negSucc 438145, Int.ofNat 447881,
    Int.ofNat 149950, Int.negSucc 367445, Int.ofNat 92309, Int.ofNat 191098, Int.negSucc 149646, Int.negSucc 4940, Int.ofNat 77662, Int.negSucc 45050,
    Int.negSucc 3190, Int.negSucc 9512, Int.ofNat 48740, Int.negSucc 76508, Int.ofNat 38446, Int.ofNat 7012, Int.negSucc 47184, Int.ofNat 47283
]
]

private def cd_LL_l3a_c5_fst_p2 : List (List Int) := [
  [
    Int.negSucc 5046969814369, Int.ofNat 21470068654167, Int.negSucc 24786546804721, Int.negSucc 7884087813987, Int.ofNat 39424699545281, Int.negSucc 29433910222356, Int.negSucc 2755829697081, Int.ofNat 17904342066941,
    Int.negSucc 10998947117452, Int.ofNat 512341923208, Int.ofNat 3205810725970, Int.negSucc 2326684687457, Int.ofNat 915211728615, Int.negSucc 237009850778, Int.ofNat 42167846879, Int.negSucc 5025003133,
    Int.ofNat 412689031, Int.negSucc 41867061, Int.ofNat 8263647, Int.negSucc 15268012, Int.negSucc 25613132, Int.ofNat 53666748, Int.ofNat 2907873, Int.negSucc 57046535,
    Int.ofNat 13214054, Int.ofNat 41042111, Int.negSucc 12400567, Int.negSucc 23350831, Int.ofNat 6204492, Int.ofNat 11030802, Int.negSucc 2062096, Int.negSucc 4331783,
    Int.ofNat 506233, Int.ofNat 1329409, Int.negSucc 162603, Int.negSucc 198329, Int.ofNat 146066, Int.negSucc 158550, Int.negSucc 116531, Int.ofNat 229387,
    Int.ofNat 3572, Int.negSucc 186585, Int.ofNat 94825, Int.ofNat 82099, Int.negSucc 93467, Int.ofNat 17744, Int.ofNat 40324, Int.negSucc 30874,
    Int.ofNat 7177, Int.negSucc 9836, Int.ofNat 29247, Int.negSucc 42725, Int.ofNat 19347, Int.ofNat 7724, Int.negSucc 34497, Int.ofNat 36419
],
  [
    Int.negSucc 369069607643, Int.ofNat 2145288358338, Int.negSucc 3027027179015, Int.negSucc 122352424044, Int.ofNat 3984109165904, Int.negSucc 3794997911404, Int.ofNat 568309834295, Int.ofNat 1594168036191,
    Int.negSucc 1392039646108, Int.ofNat 381396494923, Int.ofNat 149284312598, Int.negSucc 179855276912, Int.ofNat 82012779113, Int.negSucc 23088141794, Int.ofNat 4367419394, Int.negSucc 552981466,
    Int.ofNat 57166155, Int.negSucc 13053457, Int.ofNat 4121172, Int.ofNat 3013609, Int.negSucc 17455666, Int.ofNat 15124654, Int.ofNat 12790401, Int.negSucc 22504333,
    Int.negSucc 4934833, Int.ofNat 18547498, Int.ofNat 2054278, Int.negSucc 11302371, Int.negSucc 1982397, Int.ofNat 5694452, Int.ofNat 1921178, Int.negSucc 2508055,
    Int.negSucc 1431625, Int.ofNat 991071, Int.ofNat 904350, Int.negSucc 380294, Int.negSucc 543112, Int.ofNat 196873, Int.ofNat 324122, Int.negSucc 159843,
    Int.negSucc 166091, Int.ofNat 135148, Int.ofNat 38684, Int.negSucc 93290, Int.ofNat 28813, Int.ofNat 32257, Int.negSucc 27383, Int.ofNat 4578,
    Int.ofNat 14476, Int.negSucc 4220, Int.negSucc 10827, Int.ofNat 22022, Int.negSucc 14182, Int.ofNat 3862, Int.ofNat 1052, Int.ofNat 2046
],
  [
    Int.ofNat 6392875543216, Int.negSucc 26523928806976, Int.ofNat 29978113549006, Int.ofNat 10517976605767, Int.negSucc 48653808350394, Int.ofNat 35365449041383, Int.ofNat 4390608528676, Int.negSucc 22347541701567,
    Int.ofNat 13246487899879, Int.negSucc 247504687003, Int.negSucc 4160199184034, Int.ofNat 2935864276100, Int.negSucc 1141679531020, Int.ofNat 293497498253, Int.negSucc 51915185324, Int.ofNat 6147842447,
    Int.negSucc 489851595, Int.ofNat 40872883, Int.negSucc 6335572, Int.ofNat 24027081, Int.ofNat 13230551, Int.negSucc 53686339, Int.ofNat 11584982, Int.ofNat 50541933,
    Int.negSucc 23901657, Int.negSucc 35092184, Int.ofNat 19664287, Int.ofNat 20161605, Int.negSucc 11369020, Int.negSucc 9622839, Int.ofNat 5568840, Int.ofNat 3672551,
    Int.negSucc 2659239, Int.negSucc 978894, Int.ofNat 1409662, Int.negSucc 34054, Int.negSucc 886284, Int.ofNat 384566, Int.ofNat 562415, Int.negSucc 469338,
    Int.negSucc 214945, Int.ofNat 399963, Int.negSucc 72973, Int.negSucc 220469, Int.ofNat 155145, Int.ofNat 15301, Int.negSucc 85874, Int.ofNat 45938,
    Int.ofNat 8260, Int.ofNat 6915, Int.negSucc 48533, Int.ofNat 79705, Int.negSucc 40329, Int.negSucc 3502, Int.ofNat 42091, Int.negSucc 38399
],
  [
    Int.ofNat 4197410049285, Int.negSucc 18318444934645, Int.ofNat 21589770032661, Int.ofNat 6194219955771, Int.negSucc 33676189476620, Int.ofNat 25800193248853, Int.ofNat 1675249566514, Int.negSucc 15122171189623,
    Int.ofNat 9621392015563, Int.negSucc 702859482113, Int.negSucc 2597851440109, Int.ofNat 1942952497410, Int.negSucc 773323746619, Int.ofNat 201751590253, Int.negSucc 36105229329, Int.ofNat 4327143593,
    Int.negSucc 360427577, Int.ofNat 40709441, Int.negSucc 9004360, Int.ofNat 8939523, Int.ofNat 29636275, Int.negSucc 48889222, Int.negSucc 10686567, Int.ofNat 58832193,
    Int.negSucc 5497253, Int.negSucc 47511929, Int.ofNat 7120695, Int.ofNat 30205414, Int.negSucc 3288155, Int.negSucc 15842571, Int.ofNat 554750, Int.ofNat 6969955,
    Int.ofNat 337571, Int.negSucc 2576910, Int.negSucc 370088, Int.ofNat 775400, Int.ofNat 210184, Int.negSucc 165069, Int.negSucc 108586, Int.ofNat 6413,
    Int.ofNat 93465, Int.ofNat 17543, Int.negSucc 82536, Int.ofNat 8508, Int.ofNat 39716, Int.negSucc 36101, Int.negSucc 8257, Int.ofNat 17631,
    Int.negSucc 14622, Int.ofNat 7168, Int.negSucc 5744, Int.ofNat 6979, Int.ofNat 1623, Int.negSucc 4303, Int.ofNat 13697, Int.negSucc 11840
],
  [
    Int.ofNat 3898470208475, Int.negSucc 16842531150974, Int.ofNat 19691230037663, Int.ofNat 5886167352625, Int.negSucc 30947537591473, Int.ofNat 23473270187272, Int.ofNat 1783197222516, Int.negSucc 13957981481604,
    Int.ofNat 8759898352403, Int.negSucc 550161197317, Int.negSucc 2438069443659, Int.ofNat 1801583081469, Int.negSucc 713718053776, Int.ofNat 185659801066, Int.negSucc 33148416664, Int.ofNat 3964716726,
    Int.negSucc 330890152, Int.ofNat 36871930, Int.negSucc 8015447, Int.ofNat 9939229, Int.ofNat 26855601, Int.negSucc 46550385, Int.negSucc 7887508, Int.ofNat 52498408,
    Int.negSucc 7701170, Int.negSucc 38963279, Int.ofNat 8462646, Int.ofNat 22585847, Int.negSucc 3881186, Int.negSucc 10862905, Int.ofNat 771857, Int.ofNat 4401822,
    Int.ofNat 218660, Int.negSucc 1459035, Int.negSucc 267733, Int.ofNat 330241, Int.ofNat 130113, Int.ofNat 23154, Int.negSucc 57194, Int.negSucc 94890,
    Int.ofNat 70561, Int.ofNat 76016, Int.negSucc 86536, Int.negSucc 18728, Int.ofNat 55621, Int.negSucc 27450, Int.negSucc 17432, Int.ofNat 20674,
    Int.negSucc 11728, Int.ofNat 9088, Int.negSucc 16441, Int.ofNat 21364, Int.negSucc 7713, Int.negSucc 7169, Int.ofNat 24451, Int.negSucc 27011
],
  [
    Int.negSucc 6736152371336, Int.ofNat 27573414192710, Int.negSucc 30796989407945, Int.negSucc 11377552033094, Int.ofNat 50547774008852, Int.negSucc 36194149219203, Int.negSucc 5126896457362, Int.ofNat 23360713477950,
    Int.negSucc 13574233409554, Int.ofNat 36605455806, Int.ofNat 4439001360506, Int.negSucc 3087131610050, Int.ofNat 1193136150626, Int.negSucc 305502497658, Int.ofNat 53864866551, Int.negSucc 6357616754,
    Int.ofNat 500689700, Int.negSucc 37581949, Int.ofNat 4727861, Int.negSucc 28214533, Int.negSucc 5787988, Int.ofNat 51530973, Int.negSucc 19533390, Int.negSucc 42950189,
    Int.ofNat 29423444, Int.ofNat 26513411, Int.negSucc 23093076, Int.negSucc 13613445, Int.ofNat 13577752, Int.ofNat 5705558, Int.negSucc 7010468, Int.negSucc 1705411,
    Int.ofNat 3573916, Int.ofNat 102937, Int.negSucc 1978334, Int.ofNat 419749, Int.ofNat 1242731, Int.negSucc 600397, Int.negSucc 780732, Int.ofNat 634781,
    Int.ofNat 317660, Int.negSucc 526499, Int.ofNat 66238, Int.ofNat 295532, Int.negSucc 190951, Int.negSucc 34665, Int.ofNat 110639, Int.negSucc 54031,
    Int.negSucc 16606, Int.negSucc 6787, Int.ofNat 63339, Int.negSucc 104200, Int.ofNat 55031, Int.ofNat 3714, Int.negSucc 52228, Int.ofNat 49089
],
  [
    Int.negSucc 85767151997, Int.ofNat 1977154281737, Int.negSucc 3823104954864, Int.ofNat 1132729100466, Int.ofNat 3763200822855, Int.negSucc 5105137202791, Int.ofNat 2105113614702, Int.ofNat 1109713755982,
    Int.negSucc 1837939021572, Int.ofNat 973392697272, Int.negSucc 183839619649, Int.negSucc 67054046646, Int.ofNat 57946593722, Int.negSucc 20187849628, Int.ofNat 4323510495, Int.negSucc 602255924,
    Int.ofNat 71721002, Int.negSucc 23734034, Int.ofNat 8570719, Int.ofNat 12384153, Int.negSucc 34283236, Int.ofNat 21088104, Int.ofNat 30791391, Int.negSucc 45212403,
    Int.negSucc 17424686, Int.ofNat 47814278, Int.ofNat 9004898, Int.negSucc 35965413, Int.negSucc 5606386, Int.ofNat 21289399, Int.ofNat 3999610, Int.negSucc 10481510,
    Int.negSucc 2833958, Int.ofNat 4513229, Int.ofNat 1913085, Int.negSucc 1862400, Int.negSucc 1245201, Int.ofNat 924862, Int.ofNat 769124, Int.negSucc 640433,
    Int.negSucc 368672, Int.ofNat 464240, Int.ofNat 32631, Int.negSucc 270076, Int.ofNat 123952, Int.ofNat 77681, Int.negSucc 86998, Int.ofNat 25364,
    Int.ofNat 32595, Int.negSucc 264, Int.negSucc 57334, Int.ofNat 91784, Int.negSucc 57125, Int.negSucc 3614, Int.ofNat 41862, Int.negSucc 48991
],
  [
    Int.negSucc 4930534271390, Int.ofNat 19940463993281, Int.negSucc 22032858675544, Int.negSucc 8513375721719, Int.ofNat 36529251435524, Int.negSucc 25800514639813, Int.negSucc 4071444727513, Int.ofNat 16973001116233,
    Int.negSucc 9685195462910, Int.negSucc 118503225503, Int.ofNat 3284667035034, Int.negSucc 2255293476001, Int.ofNat 866878715605, Int.negSucc 221170178199, Int.ofNat 38880131309, Int.negSucc 4578467005,
    Int.ofNat 362254024, Int.negSucc 25850244, Int.ofNat 2116014, Int.negSucc 23086218, Int.negSucc 2944095, Int.ofNat 39281904, Int.negSucc 16583384, Int.negSucc 25349580,
    Int.ofNat 22618109, Int.ofNat 6394537, Int.negSucc 15586230, Int.ofNat 3280878, Int.ofNat 7540453, Int.negSucc 4878955, Int.negSucc 3235469, Int.ofNat 3511014,
    Int.ofNat 1672002, Int.negSucc 2047110, Int.negSucc 1143616, Int.ofNat 1192560, Int.ofNat 860885, Int.negSucc 834903, Int.negSucc 575232, Int.ofNat 680432,
    Int.ofNat 219037, Int.negSucc 500103, Int.ofNat 87041, Int.ofNat 255306, Int.negSucc 179880, Int.negSucc 30005, Int.ofNat 96941, Int.negSucc 48356,
    Int.negSucc 12548, Int.negSucc 11005, Int.ofNat 70655, Int.negSucc 106325, Int.ofNat 59166, Int.ofNat 13863, Int.negSucc 69531, Int.ofNat 79770
]
]

private def cd_LL_l3a_c5_fst_p3 : List (List Int) := [
  [
    Int.ofNat 5529368486863, Int.negSucc 21864599513305, Int.ofNat 23657933792196, Int.ofNat 9940726382880, Int.negSucc 40013612367888, Int.ofNat 27512938910400, Int.ofNat 5232388423878, Int.negSucc 18788389108574,
    Int.ofNat 10353212380502, Int.ofNat 430440221000, Int.negSucc 3757301126316, Int.ofNat 2520825702906, Int.negSucc 959119693405, Int.ofNat 243053858295, Int.negSucc 42492566705, Int.ofNat 4973986230,
    Int.negSucc 381115225, Int.ofNat 19202572, Int.ofNat 1274516, Int.ofNat 29290029, Int.negSucc 12319865, Int.negSucc 32046864, Int.ofNat 30186800, Int.ofNat 9984291,
    Int.negSucc 29297586, Int.ofNat 7646790, Int.ofNat 18415369, Int.negSucc 12225481, Int.negSucc 9487034, Int.ofNat 9508122, Int.ofNat 4957400, Int.negSucc 5630783,
    Int.negSucc 3011994, Int.ofNat 2956416, Int.ofNat 2058073, Int.negSucc 1605618, Int.negSucc 1455445, Int.ofNat 1099897, Int.ofNat 944729, Int.negSucc 912167,
    Int.negSucc 396207, Int.ofNat 690384, Int.negSucc 67279, Int.negSucc 374127, Int.ofNat 232322, Int.ofNat 60912, Int.negSucc 135206, Int.ofNat 59767,
    Int.ofNat 26686, Int.ofNat 8277, Int.negSucc 89205, Int.ofNat 139793, Int.negSucc 79179, Int.negSucc 12472, Int.ofNat 79822, Int.negSucc 87955
],
  [
    Int.negSucc 1055371178690, Int.ofNat 2381593281916, Int.negSucc 736260349297, Int.negSucc 3301709860874, Int.ofNat 4196277298642, Int.negSucc 133489707702, Int.negSucc 3387070262603, Int.ofNat 2687389260106,
    Int.negSucc 139403639081, Int.negSucc 1154564847405, Int.ofNat 981821721282, Int.negSucc 450421844487, Int.ofNat 135901529190, Int.negSucc 28421728461, Int.ofNat 4100031986, Int.negSucc 377264178,
    Int.ofNat 1852633, Int.ofNat 22830800, Int.negSucc 11036049, Int.negSucc 19743149, Int.ofNat 41288403, Int.negSucc 17286835, Int.negSucc 39377465, Int.ofNat 52529506,
    Int.ofNat 21148917, Int.negSucc 62302412, Int.negSucc 7653362, Int.ofNat 49629537, Int.ofNat 2775835, Int.negSucc 30213255, Int.negSucc 2107471, Int.ofNat 15108372,
    Int.ofNat 2182422, Int.negSucc 6625772, Int.negSucc 1942562, Int.ofNat 2818273, Int.ofNat 1472952, Int.negSucc 1437246, Int.negSucc 961366, Int.ofNat 990604,
    Int.ofNat 437349, Int.negSucc 693707, Int.ofNat 11446, Int.ofNat 375733, Int.negSucc 202724, Int.negSucc 92299, Int.ofNat 126355, Int.negSucc 43833,
    Int.negSucc 38301, Int.negSucc 4683, Int.ofNat 92761, Int.negSucc 141566, Int.ofNat 86841, Int.ofNat 15717, Int.negSucc 82396, Int.ofNat 100609
],
  [
    Int.ofNat 3710894622959, Int.negSucc 14684064511735, Int.ofNat 15900718461464, Int.ofNat 6657792892568, Int.negSucc 26867234364797, Int.ofNat 18492601873805, Int.ofNat 3492858917241, Int.negSucc 12608093429452,
    Int.ofNat 6955253992421, Int.ofNat 283490750082, Int.negSucc 2519840554519, Int.ofNat 1691706067243, Int.negSucc 643861751116, Int.ofNat 163200361496, Int.negSucc 28535472549, Int.ofNat 3345013395,
    Int.negSucc 260425349, Int.ofNat 13297267, Int.ofNat 2137416, Int.ofNat 19995774, Int.negSucc 6955623, Int.negSucc 23529145, Int.ofNat 18161707, Int.ofNat 2552462,
    Int.negSucc 14937792, Int.ofNat 16100523, Int.ofNat 5152181, Int.negSucc 19792833, Int.ofNat 503665, Int.ofNat 14287614, Int.negSucc 1215438, Int.negSucc 7880574,
    Int.ofNat 228393, Int.ofNat 3801483, Int.ofNat 487168, Int.negSucc 1836205, Int.negSucc 653085, Int.ofNat 1065194, Int.ofNat 492825, Int.negSucc 771086,
    Int.negSucc 178496, Int.ofNat 525830, Int.negSucc 101416, Int.negSucc 250714, Int.ofNat 185070, Int.ofNat 31361, Int.negSucc 94695, Int.ofNat 46235,
    Int.ofNat 12390, Int.ofNat 12124, Int.negSucc 79328, Int.ofNat 113952, Int.negSucc 66119, Int.negSucc 23047, Int.ofNat 86471, Int.negSucc 106692
],
  [
    Int.negSucc 4325602892507, Int.ofNat 18205552650085, Int.negSucc 20831326482904, Int.negSucc 6908983026526, Int.ofNat 33411694163013, Int.negSucc 24667200241772, Int.negSucc 2621457706298, Int.ofNat 15245123844648,
    Int.negSucc 9225037129192, Int.ofNat 321653245666, Int.ofNat 2776471080007, Int.negSucc 1990705520382, Int.ofNat 779221842351, Int.negSucc 201166234710, Int.ofNat 35703427980, Int.negSucc 4246040945,
    Int.ofNat 342093805, Int.negSucc 29204657, Int.ofNat 3109141, Int.negSucc 14260255, Int.negSucc 10935920, Int.ofNat 36498173, Int.negSucc 2589091, Int.negSucc 31695994,
    Int.ofNat 6519113, Int.ofNat 17787057, Int.negSucc 1659261, Int.negSucc 7669153, Int.negSucc 1943471, Int.ofNat 2700129, Int.ofNat 2121943, Int.negSucc 640209,
    Int.negSucc 1047201, Int.negSucc 125610, Int.ofNat 223381, Int.ofNat 351795, Int.ofNat 123685, Int.negSucc 390884, Int.negSucc 152730, Int.ofNat 360452,
    Int.ofNat 19760, Int.negSucc 259186, Int.ofNat 101352, Int.ofNat 110875, Int.negSucc 112618, Int.ofNat 9600, Int.ofNat 48817, Int.negSucc 32083,
    Int.ofNat 3506, Int.negSucc 8732, Int.ofNat 39680, Int.negSucc 56149, Int.ofNat 29282, Int.ofNat 15202, Int.negSucc 50410, Int.ofNat 59105
],
  [
    Int.ofNat 101599802116, Int.negSucc 460945672249, Int.ofNat 559861562548, Int.ofNat 135303089716, Int.negSucc 847795876816, Int.ofNat 674372739428, Int.ofNat 16401763605, Int.negSucc 373827434755,
    Int.ofNat 250285055718, Int.negSucc 27368131796, Int.negSucc 60264184094, Int.ofNat 47296075252, Int.negSucc 19167991013, Int.ofNat 5057476645, Int.negSucc 913852913, Int.ofNat 111321809,
    Int.negSucc 7032460, Int.negSucc 1007009, Int.ofNat 1306133, Int.negSucc 152205, Int.negSucc 2939842, Int.ofNat 2749584, Int.ofNat 289618, Int.negSucc 4624935,
    Int.ofNat 3781655, Int.ofNat 4385363, Int.negSucc 5305920, Int.negSucc 2808689, Int.ofNat 4154631, Int.ofNat 1330723, Int.negSucc 2284000, Int.negSucc 516694,
    Int.ofNat 958908, Int.ofNat 195827, Int.negSucc 320823, Int.negSucc 86666, Int.ofNat 88338, Int.ofNat 48498, Int.negSucc 26596, Int.negSucc 32604,
    Int.ofNat 17503, Int.ofNat 15976, Int.negSucc 12801, Int.negSucc 1092, Int.ofNat 7784, Int.negSucc 3371, Int.negSucc 1057, Int.ofNat 1206,
    Int.negSucc 1147, Int.negSucc 22, Int.negSucc 2727, Int.ofNat 2734, Int.negSucc 1854, Int.negSucc 3883, Int.ofNat 6968, Int.negSucc 9541
],
  [
    Int.ofNat 983011385691, Int.negSucc 3485099437681, Int.ofNat 3357246390542, Int.ofNat 2084601841029, Int.negSucc 6344116326439, Int.ofNat 3743411396576, Int.ofNat 1468122244705, Int.negSucc 3141075820050,
    Int.ofNat 1429877725980, Int.ofNat 316857082434, Int.negSucc 727464933552, Int.ofNat 441360823994, Int.negSucc 159967908700, Int.ofNat 39186667788, Int.negSucc 6656440607, Int.ofNat 754462265,
    Int.negSucc 50402018, Int.negSucc 2461536, Int.ofNat 2011566, Int.ofNat 8239416, Int.negSucc 11041586, Int.negSucc 35064, Int.ofNat 13573145, Int.negSucc 8238243,
    Int.negSucc 10756316, Int.ofNat 10218619, Int.ofNat 7360670, Int.negSucc 7944966, Int.negSucc 4848626, Int.ofNat 4823409, Int.ofNat 3050111, Int.negSucc 2486950,
    Int.negSucc 1824237, Int.ofNat 1152706, Int.ofNat 1074815, Int.negSucc 543311, Int.negSucc 653617, Int.ofNat 338179, Int.ofNat 396790, Int.negSucc 279682,
    Int.negSucc 185157, Int.ofNat 222085, Int.ofNat 10702, Int.negSucc 133952, Int.ofNat 64702, Int.ofNat 32526, Int.negSucc 44725, Int.ofNat 15403,
    Int.ofNat 14271, Int.negSucc 342, Int.negSucc 24985, Int.ofNat 42392, Int.negSucc 24849, Int.ofNat 732, Int.ofNat 15968, Int.negSucc 15254
],
  [
    Int.negSucc 810832723559, Int.ofNat 1548139549292, Int.ofNat 29548102171, Int.negSucc 2761121984902, Int.ofNat 2687309315021, Int.ofNat 701139489801, Int.negSucc 2981015888578, Int.ofNat 1927592105067,
    Int.ofNat 179312468446, Int.negSucc 1055137531512, Int.ofNat 796102005268, Int.negSucc 341392852639, Int.ofNat 97060419028, Int.negSucc 19025295726, Int.ofNat 2522724892, Int.negSucc 197499384,
    Int.negSucc 11901256, Int.ofNat 21433890, Int.negSucc 9026775, Int.negSucc 17176722, Int.ofNat 37744126, Int.negSucc 17334457, Int.negSucc 36553909, Int.ofNat 44877426,
    Int.ofNat 22299660, Int.negSucc 49216069, Int.negSucc 12042210, Int.ofNat 37422009, Int.ofNat 7365109, Int.negSucc 22276710, Int.negSucc 5061482, Int.ofNat 11055297,
    Int.ofNat 3502383, Int.negSucc 4830771, Int.negSucc 2343521, Int.ofNat 2054470, Int.ofNat 1530320, Int.negSucc 1077051, Int.negSucc 949555, Int.ofNat 779883,
    Int.ofNat 448190, Int.negSucc 576402, Int.negSucc 28479, Int.ofNat 334840, Int.negSucc 160349, Int.negSucc 89555, Int.ofNat 109713, Int.negSucc 34640,
    Int.negSucc 38051, Int.negSucc 21, Int.ofNat 70163, Int.negSucc 113187, Int.ofNat 69170, Int.ofNat 4246, Int.negSucc 51763, Int.ofNat 58602
],
  [
    Int.ofNat 3563473243025, Int.negSucc 12717549772189, Int.ofNat 12349273033966, Int.ofNat 7484229210129, Int.negSucc 23151100447394, Int.ofNat 13808323865224, Int.ofNat 5204028826283, Int.negSucc 11420996071734,
    Int.ofNat 5265190487761, Int.ofNat 1099262430289, Int.negSucc 2624376291889, Int.ofNat 1601083387379, Int.negSucc 581983764562, Int.ofNat 142868312174, Int.negSucc 24310360167, Int.ofNat 2765742573,
    Int.negSucc 193529839, Int.negSucc 5572091, Int.ofNat 7288695, Int.ofNat 29941965, Int.negSucc 33588056, Int.negSucc 6992721, Int.ofNat 44414538, Int.negSucc 28059949,
    Int.negSucc 35071389, Int.ofNat 44382454, Int.ofNat 21234614, Int.negSucc 39163722, Int.negSucc 11746538, Int.ofNat 25287590, Int.ofNat 6783807, Int.negSucc 13255790,
    Int.negSucc 4301254, Int.ofNat 6100557, Int.ofNat 2883091, Int.negSucc 2774532, Int.negSucc 1949524, Int.ofNat 1560618, Int.ofNat 1233345, Int.negSucc 1160473,
    Int.negSucc 550316, Int.ofNat 849332, Int.negSucc 27375, Int.negSucc 469786, Int.ofNat 260406, Int.ofNat 103466, Int.negSucc 161982, Int.ofNat 61820,
    Int.ofNat 43482, Int.ofNat 7476, Int.negSucc 110783, Int.ofNat 172959, Int.negSucc 102433, Int.negSucc 13208, Int.ofNat 93138, Int.negSucc 107285
]
]

private def cd_LL_l3a_c5_fst_p4 : List (List Int) := [
  [
    Int.negSucc 5726114369458, Int.ofNat 22636370710792, Int.negSucc 24487192535737, Int.negSucc 10297517310850, Int.ofNat 41423443620466, Int.negSucc 28473866986826, Int.negSucc 5425196443037, Int.ofNat 19451816438827,
    Int.negSucc 10714180315222, Int.negSucc 449662152655, Int.ofNat 3891808172602, Int.negSucc 2610328059871, Int.ofNat 993050541043, Int.negSucc 251631536437, Int.ofNat 43987308084, Int.negSucc 5149624290,
    Int.ofNat 399328452, Int.negSucc 22555460, Int.negSucc 118980, Int.negSucc 30858378, Int.ofNat 7629771, Int.ofNat 38910194, Int.negSucc 29405040, Int.negSucc 15632437,
    Int.ofNat 32490717, Int.negSucc 6580559, Int.negSucc 21875495, Int.ofNat 14032835, Int.ofNat 11358218, Int.negSucc 11622369, Int.negSucc 5558104, Int.ofNat 6994388,
    Int.ofNat 3105192, Int.negSucc 3631021, Int.negSucc 2043950, Int.ofNat 1903284, Int.ofNat 1437658, Int.negSucc 1233741, Int.negSucc 932219, Int.ofNat 981030,
    Int.ofNat 382853, Int.negSucc 724908, Int.ofNat 84989, Int.ofNat 384168, Int.negSucc 246273, Int.negSucc 60857, Int.ofNat 140460, Int.negSucc 63856,
    Int.negSucc 25651, Int.negSucc 12046, Int.ofNat 98627, Int.negSucc 151174, Int.ofNat 85859, Int.ofNat 15717, Int.negSucc 90895, Int.ofNat 103503
],
  [
    Int.ofNat 3973093456271, Int.negSucc 16499646768622, Int.ofNat 18664329626785, Int.ofNat 6521853280358, Int.negSucc 30263930687238, Int.ofNat 22022484023048, Int.ofNat 2705607743357, Int.negSucc 13893170017354,
    Int.ofNat 8246493615905, Int.negSucc 162654958302, Int.negSucc 2583101569408, Int.ofNat 1824733718728, Int.negSucc 709894294088, Int.ofNat 182547708024, Int.negSucc 32295910039, Int.ofNat 3827413544,
    Int.negSucc 308193692, Int.ofNat 26496983, Int.negSucc 3798511, Int.ofNat 15120357, Int.ofNat 10464434, Int.negSucc 35961603, Int.ofNat 5560180, Int.ofNat 31486257,
    Int.negSucc 13325411, Int.negSucc 17944808, Int.ofNat 9897067, Int.ofNat 7562257, Int.negSucc 4558303, Int.negSucc 2332994, Int.ofNat 1637707, Int.ofNat 318900,
    Int.negSucc 680821, Int.ofNat 277571, Int.ofNat 460964, Int.negSucc 391901, Int.negSucc 385601, Int.ofNat 395327, Int.ofNat 271291, Int.negSucc 363447,
    Int.negSucc 86318, Int.ofNat 273888, Int.negSucc 73488, Int.negSucc 133802, Int.ofNat 109252, Int.ofNat 4280, Int.negSucc 54458, Int.ofNat 31462,
    Int.ofNat 2006, Int.ofNat 8023, Int.negSucc 39614, Int.ofNat 59039, Int.negSucc 31133, Int.negSucc 9091, Int.ofNat 41930, Int.negSucc 46943
],
  [
    Int.negSucc 417414133840, Int.ofNat 2356375048218, Int.negSucc 3275304330460, Int.negSucc 195497509223, Int.ofNat 4374277934275, Int.negSucc 4092755156133, Int.ofNat 547417141227, Int.ofNat 1770478031575,
    Int.negSucc 1504069561452, Int.ofNat 389754329548, Int.ofNat 179295955751, Int.negSucc 202325658316, Int.ofNat 90956405539, Int.negSucc 25421320791, Int.ofNat 4786674166, Int.negSucc 602093767,
    Int.ofNat 56814207, Int.negSucc 11102982, Int.ofNat 3222138, Int.ofNat 3350722, Int.negSucc 13151413, Int.ofNat 10525230, Int.ofNat 11089327, Int.negSucc 18659592,
    Int.negSucc 6438264, Int.ofNat 18385291, Int.ofNat 3999473, Int.negSucc 13373486, Int.negSucc 2891362, Int.ofNat 7794477, Int.ofNat 2025628, Int.negSucc 3795773,
    Int.negSucc 1292385, Int.ofNat 1603208, Int.ofNat 778048, Int.negSucc 634890, Int.negSucc 463518, Int.ofNat 296466, Int.ofNat 275163, Int.negSucc 198428,
    Int.negSucc 137368, Int.ofNat 145656, Int.ofNat 23116, Int.negSucc 89712, Int.ofNat 34532, Int.ofNat 29987, Int.negSucc 27630, Int.ofNat 6343,
    Int.ofNat 12516, Int.negSucc 912, Int.negSucc 17100, Int.ofNat 28355, Int.negSucc 18107, Int.ofNat 679, Int.ofNat 9743, Int.negSucc 11100
],
  [
    Int.negSucc 1796905246244, Int.ofNat 6765725727617, Int.negSucc 6971410319405, Int.negSucc 3497490060267, Int.ofNat 12351797315755, Int.negSucc 7970785708463, Int.negSucc 2153894249572, Int.ofNat 5936169032522,
    Int.negSucc 3016744100033, Int.negSucc 343113603465, Int.ofNat 1271238991898, Int.negSucc 813409010933, Int.ofNat 302757549512, Int.negSucc 75580976375, Int.ofNat 13048301850, Int.negSucc 1507211925,
    Int.ofNat 111848169, Int.negSucc 2670033, Int.negSucc 1368739, Int.negSucc 12340354, Int.ofNat 8795869, Int.ofNat 8627039, Int.negSucc 15664482, Int.ofNat 2692389,
    Int.ofNat 15031442, Int.negSucc 9751184, Int.negSucc 10482667, Int.ofNat 10036643, Int.ofNat 6184503, Int.negSucc 6972830, Int.negSucc 3431772, Int.ofNat 3848500,
    Int.ofNat 1948279, Int.negSucc 1856014, Int.negSucc 1178109, Int.ofNat 893637, Int.ofNat 754243, Int.negSucc 539633, Int.negSucc 469251, Int.ofNat 420568,
    Int.ofNat 207152, Int.negSucc 315546, Int.ofNat 13139, Int.ofNat 176476, Int.negSucc 99318, Int.negSucc 36435, Int.ofNat 61691, Int.negSucc 24695,
    Int.negSucc 15411, Int.negSucc 3214, Int.ofNat 40673, Int.negSucc 64279, Int.ofNat 37300, Int.ofNat 3662, Int.negSucc 33078, Int.ofNat 36691
],
  [
    Int.ofNat 2061754776127, Int.negSucc 8059643489795, Int.ofNat 8624998454476, Int.ofNat 3779807849663, Int.negSucc 14741493299669, Int.ofNat 9993019388267, Int.ofNat 2075282403871, Int.negSucc 6959246826490,
    Int.ofNat 3765165193456, Int.ofNat 216173250677, Int.negSucc 1414751215144, Int.ofNat 938359659178, Int.negSucc 355182146618, Int.ofNat 89694785395, Int.negSucc 15635406595, Int.ofNat 1824584615,
    Int.negSucc 139891148, Int.ofNat 6996356, Int.ofNat 228135, Int.ofNat 11798620, Int.negSucc 4413013, Int.negSucc 13039624, Int.ofNat 12447335, Int.ofNat 4201445,
    Int.negSucc 13527427, Int.ofNat 3259389, Int.ofNat 9653643, Int.negSucc 5422692, Int.negSucc 5527215, Int.ofNat 4326871, Int.ofNat 2920840, Int.negSucc 2580913,
    Int.negSucc 1602917, Int.ofNat 1332547, Int.ofNat 965713, Int.negSucc 695161, Int.negSucc 628474, Int.ofNat 454743, Int.ofNat 395300, Int.negSucc 368281,
    Int.negSucc 168869, Int.ofNat 278395, Int.negSucc 21829, Int.negSucc 153093, Int.ofNat 91762, Int.ofNat 27401, Int.negSucc 54863, Int.ofNat 23673,
    Int.ofNat 11682, Int.ofNat 3636, Int.negSucc 36330, Int.ofNat 57075, Int.negSucc 32477, Int.negSucc 3932, Int.ofNat 30883, Int.negSucc 33977
],
  [
    Int.negSucc 1397804427504, Int.ofNat 5525161436805, Int.negSucc 5976136520885, Int.negSucc 2514686323107, Int.ofNat 10111257821387, Int.negSucc 6949112431331, Int.negSucc 1325592276649, Int.ofNat 4748615995166,
    Int.negSucc 2615107176253, Int.negSucc 110073897194, Int.ofNat 950143813643, Int.negSucc 637219131307, Int.ofNat 242405764563, Int.negSucc 61421476230, Int.ofNat 10736778804, Int.negSucc 1256569883,
    Int.ofNat 97185682, Int.negSucc 5538472, Int.ofNat 118471, Int.negSucc 7510873, Int.ofNat 1850927, Int.ofNat 9455575, Int.negSucc 7316257, Int.negSucc 4331500,
    Int.ofNat 8407164, Int.negSucc 562923, Int.negSucc 6059697, Int.ofNat 2393169, Int.ofNat 3432644, Int.negSucc 2153515, Int.negSucc 1779109, Int.ofNat 1358640,
    Int.ofNat 961632, Int.negSucc 733151, Int.negSucc 577706, Int.ofNat 400723, Int.ofNat 378405, Int.negSucc 273380, Int.negSucc 239104, Int.ofNat 225693,
    Int.ofNat 100658, Int.negSucc 171371, Int.ofNat 15997, Int.ofNat 93658, Int.negSucc 57563, Int.negSucc 15647, Int.ofNat 33913, Int.negSucc 15069,
    Int.negSucc 6707, Int.negSucc 2425, Int.ofNat 22436, Int.negSucc 35195, Int.ofNat 19852, Int.ofNat 2566, Int.negSucc 19376, Int.ofNat 21207
],
  [
    Int.ofNat 708207005350, Int.negSucc 2813773545667, Int.ofNat 3058259558573, Int.ofNat 1262764548922, Int.negSucc 5150595327853, Int.ofNat 3561981684205, Int.ofNat 652388099836, Int.negSucc 2413124932013,
    Int.ofNat 1339724343827, Int.ofNat 47145312638, Int.negSucc 479266685709, Int.ofNat 323097639561, Int.negSucc 123195615050, Int.ofNat 31264104878, Int.negSucc 5472124960, Int.ofNat 641270574,
    Int.negSucc 49784546, Int.ofNat 2989534, Int.negSucc 123036, Int.ofNat 3689131, Int.negSucc 676911, Int.negSucc 4926183, Int.ofNat 3445267, Int.ofNat 2537784,
    Int.negSucc 4077110, Int.negSucc 105269, Int.ofNat 2953378, Int.negSucc 903372, Int.negSucc 1664594, Int.ofNat 901396, Int.ofNat 854667, Int.negSucc 592751,
    Int.negSucc 458414, Int.ofNat 329721, Int.ofNat 274933, Int.negSucc 185722, Int.negSucc 180673, Int.ofNat 130000, Int.ofNat 114436, Int.negSucc 108571,
    Int.negSucc 47804, Int.ofNat 82686, Int.negSucc 8345, Int.negSucc 45063, Int.ofNat 28047, Int.ofNat 7242, Int.negSucc 16404, Int.ofNat 7398,
    Int.ofNat 3117, Int.ofNat 1211, Int.negSucc 10832, Int.ofNat 16988, Int.negSucc 9536, Int.negSucc 1267, Int.ofNat 9424, Int.negSucc 10277
],
  [
    Int.negSucc 289681471259, Int.ofNat 1154250264247, Int.negSucc 1257936001697, Int.negSucc 513910447053, Int.ofNat 2113143012474, Int.negSucc 1466453216220, Int.negSucc 262423004167, Int.ofNat 988713180103,
    Int.negSucc 551393676582, Int.negSucc 17298399262, Int.ofNat 195546536180, Int.negSucc 132215012408, Int.ofNat 50478623973, Int.negSucc 12821387394, Int.ofNat 2245720785, Int.negSucc 263365477,
    Int.ofNat 20486180, Int.negSucc 1263545, Int.ofNat 64228, Int.negSucc 1481929, Int.ofNat 219726, Int.ofNat 2042929, Int.negSucc 1350178, Int.negSucc 1114304,
    Int.ofNat 1624770, Int.ofNat 132671, Int.negSucc 1179982, Int.ofNat 297103, Int.ofNat 663214, Int.negSucc 323725, Int.negSucc 338824, Int.ofNat 219635,
    Int.ofNat 180996, Int.negSucc 124871, Int.negSucc 108461, Int.ofNat 71819, Int.ofNat 71413, Int.negSucc 51150, Int.negSucc 45297, Int.ofNat 43053,
    Int.ofNat 18838, Int.negSucc 32860, Int.ofNat 3457, Int.ofNat 17884, Int.negSucc 11211, Int.negSucc 2806, Int.ofNat 6530, Int.negSucc 2970,
    Int.negSucc 1211, Int.negSucc 489, Int.ofNat 4303, Int.negSucc 6750, Int.ofNat 3777, Int.ofNat 508, Int.negSucc 3758, Int.ofNat 4087
]
]

private def cd_LL_l3a_c5_fst_p5 : List (List Int) := [
  [
    Int.ofNat 99142720355, Int.negSucc 395714056045, Int.ofNat 431949098994, Int.ofNat 175355131975, Int.negSucc 724513529799, Int.ofNat 503817616331, Int.ofNat 88913574615, Int.negSucc 338722663602,
    Int.ofNat 189404713298, Int.ofNat 5516404243, Int.negSucc 66825576783, Int.ofNat 45261803248, Int.negSucc 17293940235, Int.ofNat 4394855570, Int.negSucc 770103935, Int.ofNat 90352272,
    Int.negSucc 7035332, Int.ofNat 440221, Int.negSucc 24597, Int.ofNat 501592, Int.negSucc 64547, Int.negSucc 703793, Int.ofNat 450462, Int.ofNat 395924,
    Int.negSucc 547009, Int.negSucc 63465, Int.ofNat 397703, Int.negSucc 86614, Int.negSucc 223181, Int.ofNat 101258, Int.ofNat 113741, Int.negSucc 70281,
    Int.negSucc 60647, Int.ofNat 40584, Int.ofNat 36333, Int.negSucc 23686, Int.negSucc 23951, Int.ofNat 17074, Int.ofNat 15205, Int.negSucc 14451,
    Int.negSucc 6307, Int.ofNat 11048, Int.negSucc 1189, Int.negSucc 6010, Int.ofNat 3782, Int.ofNat 929, Int.negSucc 2198, Int.ofNat 1004,
    Int.ofNat 402, Int.ofNat 165, Int.negSucc 1445, Int.ofNat 2268, Int.negSucc 1267, Int.negSucc 171, Int.ofNat 1264, Int.negSucc 1372
],
  [
    Int.negSucc 28948690392, Int.ofNat 115647561186, Int.negSucc 126342059635, Int.negSucc 51121308312, Int.ofNat 211748626651, Int.negSucc 147403920707, Int.negSucc 25824668750, Int.ofNat 98955391222,
    Int.negSucc 55409905716, Int.negSucc 1549090508, Int.ofNat 19497198170, Int.negSucc 13217767602, Int.ofNat 5052371617, Int.negSucc 1284287669, Int.ofNat 225093611, Int.negSucc 26414898,
    Int.ofNat 2057596, Int.negSucc 129555, Int.ofNat 7506, Int.negSucc 145576, Int.ofNat 17549, Int.ofNat 205840, Int.negSucc 129881, Int.negSucc 117495,
    Int.ofNat 158217, Int.ofNat 21211, Int.negSucc 115028, Int.ofNat 22894, Int.ofNat 64504, Int.negSucc 27992, Int.negSucc 32855, Int.ofNat 19699,
    Int.ofNat 17515, Int.negSucc 11484, Int.negSucc 10496, Int.ofNat 6763, Int.ofNat 6924, Int.negSucc 4913, Int.negSucc 4397, Int.ofNat 4173,
    Int.ofNat 1822, Int.negSucc 3195, Int.ofNat 346, Int.ofNat 1738, Int.negSucc 1095, Int.negSucc 266, Int.ofNat 636, Int.negSucc 291,
    Int.negSucc 115, Int.negSucc 47, Int.ofNat 417, Int.negSucc 655, Int.ofNat 365, Int.ofNat 49, Int.negSucc 365, Int.ofNat 395
],
  [
    Int.ofNat 7308298508, Int.negSucc 29204207037, Int.ofNat 31913162906, Int.ofNat 12899565536, Int.negSucc 53473163334, Int.ofNat 37236503716, Int.ofNat 6508760010, Int.negSucc 24986125471,
    Int.ofNat 13997021465, Int.ofNat 386181551, Int.negSucc 4920998499, Int.ofNat 3337059816, Int.negSucc 1275722418, Int.ofNat 324309574, Int.negSucc 56844848, Int.ofNat 6671226,
    Int.negSucc 519617, Int.ofNat 32729, Int.negSucc 1894, Int.ofNat 36671, Int.negSucc 4438, Int.negSucc 51870, Int.ofNat 32699, Int.ofNat 29696,
    Int.negSucc 39778, Int.negSucc 5533, Int.ofNat 28892, Int.negSucc 5565, Int.negSucc 16198, Int.ofNat 6907, Int.ofNat 8256, Int.negSucc 4884,
    Int.negSucc 4406, Int.ofNat 2858, Int.ofNat 2642, Int.negSucc 1690, Int.negSucc 1744, Int.ofNat 1232, Int.ofNat 1107, Int.negSucc 1049,
    Int.negSucc 459, Int.ofNat 804, Int.negSucc 87, Int.negSucc 437, Int.ofNat 275, Int.ofNat 67, Int.negSucc 160, Int.ofNat 73,
    Int.ofNat 29, Int.ofNat 11, Int.negSucc 104, Int.ofNat 164, Int.negSucc 91, Int.negSucc 12, Int.ofNat 91, Int.negSucc 99
],
  [
    Int.negSucc 1614368489, Int.ofNat 6450601914, Int.negSucc 7048473750, Int.negSucc 2849831154, Int.ofNat 11811079498, Int.negSucc 8224029230, Int.negSucc 1438389278, Int.ofNat 5519093265,
    Int.negSucc 3091401186, Int.negSucc 85585271, Int.ofNat 1087095136, Int.negSucc 737133172, Int.ofNat 281788886, Int.negSucc 71633794, Int.ofNat 12555727, Int.negSucc 1473488,
    Int.ofNat 114732, Int.negSucc 7205, Int.ofNat 407, Int.negSucc 8101, Int.ofNat 1023, Int.ofNat 11415, Int.negSucc 7244, Int.negSucc 6511,
    Int.ofNat 8777, Int.ofNat 1195, Int.negSucc 6365, Int.ofNat 1235, Int.ofNat 3568, Int.negSucc 1523, Int.negSucc 1821, Int.ofNat 1076,
    Int.ofNat 973, Int.negSucc 629, Int.negSucc 584, Int.ofNat 372, Int.ofNat 386, Int.negSucc 272, Int.negSucc 245, Int.ofNat 231,
    Int.ofNat 101, Int.negSucc 177, Int.ofNat 19, Int.ofNat 96, Int.negSucc 60, Int.negSucc 14, Int.ofNat 35, Int.negSucc 16,
    Int.negSucc 6, Int.negSucc 2, Int.ofNat 23, Int.negSucc 36, Int.ofNat 20, Int.ofNat 2, Int.negSucc 20, Int.ofNat 21
],
  [
    Int.ofNat 315527414, Int.negSucc 1260548189, Int.ofNat 1377159144, Int.ofNat 557170733, Int.negSucc 2308051411, Int.ofNat 1606758481, Int.ofNat 281425005, Int.negSucc 1078596037,
    Int.ofNat 603989787, Int.ofNat 16858110, Int.negSucc 212504489, Int.ofNat 144068604, Int.negSucc 55069763, Int.ofNat 13998603, Int.negSucc 2453524, Int.ofNat 287922,
    Int.negSucc 22410, Int.ofNat 1402, Int.negSucc 76, Int.ofNat 1584, Int.negSucc 210, Int.negSucc 2221, Int.ofNat 1422, Int.ofNat 1259,
    Int.negSucc 1714, Int.negSucc 223, Int.ofNat 1241, Int.negSucc 246, Int.negSucc 695, Int.ofNat 299, Int.ofNat 355, Int.negSucc 211,
    Int.negSucc 190, Int.ofNat 123, Int.ofNat 114, Int.negSucc 72, Int.negSucc 75, Int.ofNat 53, Int.ofNat 48, Int.negSucc 45,
    Int.negSucc 19, Int.ofNat 34, Int.negSucc 3, Int.negSucc 18, Int.ofNat 11, Int.ofNat 2, Int.negSucc 6, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 4, Int.ofNat 7, Int.negSucc 3, Int.negSucc 0, Int.ofNat 3, Int.negSucc 4
],
  [
    Int.negSucc 55105005, Int.ofNat 220102330, Int.negSucc 240417814, Int.negSucc 97341919, Int.ofNat 403001249, Int.negSucc 280482391, Int.negSucc 49209263, Int.ofNat 188347948,
    Int.negSucc 105437167, Int.negSucc 2971100, Int.ofNat 37119312, Int.negSucc 25159966, Int.ofNat 9616427, Int.negSucc 2444323, Int.ofNat 428393, Int.negSucc 50269,
    Int.ofNat 3911, Int.negSucc 243, Int.ofNat 12, Int.negSucc 277, Int.ofNat 38, Int.ofNat 386, Int.negSucc 249, Int.negSucc 216,
    Int.ofNat 299, Int.ofNat 36, Int.negSucc 215, Int.ofNat 44, Int.ofNat 120, Int.negSucc 53, Int.negSucc 61, Int.ofNat 37,
    Int.ofNat 33, Int.negSucc 21, Int.negSucc 20, Int.ofNat 12, Int.ofNat 13, Int.negSucc 9, Int.negSucc 8, Int.ofNat 7,
    Int.ofNat 3, Int.negSucc 6, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8749695, Int.negSucc 34946301, Int.ofNat 38169836, Int.ofNat 15457577, Int.negSucc 63985305, Int.ofNat 44529754, Int.ofNat 7816107, Int.negSucc 29905072,
    Int.ofNat 16739338, Int.ofNat 473005, Int.negSucc 5894181, Int.ofNat 3994912, Int.negSucc 1526861, Int.ofNat 388094, Int.negSucc 68016, Int.ofNat 7981,
    Int.negSucc 620, Int.ofNat 38, Int.negSucc 1, Int.ofNat 43, Int.negSucc 6, Int.negSucc 60, Int.ofNat 39, Int.ofNat 33,
    Int.negSucc 47, Int.negSucc 4, Int.ofNat 33, Int.negSucc 7, Int.negSucc 18, Int.ofNat 8, Int.ofNat 9, Int.negSucc 6,
    Int.negSucc 5, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1348415, Int.ofNat 5398109, Int.negSucc 5908849, Int.negSucc 2372172, Int.ofNat 9884658, Int.negSucc 6898253, Int.negSucc 1187677, Int.ofNat 4614768,
    Int.negSucc 2592445, Int.negSucc 65413, Int.ofNat 906492, Int.negSucc 615863, Int.ofNat 235631, Int.negSucc 59934, Int.ofNat 10510, Int.negSucc 1234,
    Int.ofNat 96, Int.negSucc 5, Int.ofNat 0, Int.negSucc 6, Int.ofNat 0, Int.ofNat 9, Int.negSucc 5, Int.negSucc 5,
    Int.ofNat 6, Int.ofNat 0, Int.negSucc 4, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c5_fst_p6 : List (List Int) := [
  [
    Int.ofNat 240728, Int.negSucc 974175, Int.ofNat 1076997, Int.ofNat 415201, Int.negSucc 1784678, Int.ofNat 1261406, Int.ofNat 197997, Int.negSucc 829009,
    Int.ofNat 473496, Int.ofNat 5424, Int.negSucc 160282, Int.ofNat 110123, Int.negSucc 42340, Int.ofNat 10804, Int.negSucc 1899, Int.ofNat 223,
    Int.negSucc 17, Int.ofNat 1, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 58701, Int.ofNat 241825, Int.negSucc 271648, Int.negSucc 97866, Int.ofNat 443366, Int.negSucc 319794, Int.negSucc 42557, Int.ofNat 204263,
    Int.negSucc 119824, Int.ofNat 1231, Int.ofNat 38452, Int.negSucc 26925, Int.ofNat 10436, Int.negSucc 2677, Int.ofNat 472, Int.negSucc 55,
    Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 17442, Int.negSucc 72854, Int.ofNat 82824, Int.ofNat 28293, Int.negSucc 133653, Int.ofNat 97872, Int.ofNat 11311, Int.negSucc 61190,
    Int.ofNat 36623, Int.negSucc 961, Int.negSucc 11278, Int.ofNat 8017, Int.negSucc 3127, Int.ofNat 805, Int.negSucc 142, Int.ofNat 16,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5181, Int.ofNat 21822, Int.negSucc 24984, Int.negSucc 8262, Int.ofNat 40047, Int.negSucc 29589, Int.negSucc 3118, Int.ofNat 18266,
    Int.negSucc 11063, Int.ofNat 393, Int.ofNat 3323, Int.negSucc 2384, Int.ofNat 933, Int.negSucc 241, Int.ofNat 42, Int.negSucc 5,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1401, Int.negSucc 5934, Int.ofNat 6826, Int.ofNat 2208, Int.negSucc 10892, Int.ofNat 8095, Int.ofNat 798, Int.negSucc 4955,
    Int.ofNat 3025, Int.negSucc 126, Int.negSucc 893, Int.ofNat 645, Int.negSucc 253, Int.ofNat 65, Int.negSucc 11, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 334, Int.ofNat 1422, Int.negSucc 1642, Int.negSucc 522, Int.ofNat 2611, Int.negSucc 1949, Int.negSucc 182, Int.ofNat 1185,
    Int.negSucc 728, Int.ofNat 33, Int.ofNat 212, Int.negSucc 154, Int.ofNat 60, Int.negSucc 15, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 69, Int.negSucc 297, Int.ofNat 344, Int.ofNat 107, Int.negSucc 546, Int.ofNat 409, Int.ofNat 36, Int.negSucc 247,
    Int.ofNat 152, Int.negSucc 7, Int.negSucc 44, Int.ofNat 32, Int.negSucc 12, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 12, Int.ofNat 54, Int.negSucc 62, Int.negSucc 19, Int.ofNat 99, Int.negSucc 74, Int.negSucc 6, Int.ofNat 45,
    Int.negSucc 27, Int.ofNat 1, Int.ofNat 7, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def cd_LL_l3a_c5_fst_M : List (List Int) := cd_LL_l3a_c5_fst_p0 ++ cd_LL_l3a_c5_fst_p1 ++ cd_LL_l3a_c5_fst_p2 ++ cd_LL_l3a_c5_fst_p3 ++ cd_LL_l3a_c5_fst_p4 ++ cd_LL_l3a_c5_fst_p5 ++ cd_LL_l3a_c5_fst_p6
def cd_LL_l3a_c5_fst : List (List Int) × Nat := (cd_LL_l3a_c5_fst_M, 132925585879)

private def cd_LL_l3a_c5_snd_p0 : List (List Int) := [
  [
    Int.ofNat 870260, Int.negSucc 162710, Int.ofNat 1557446, Int.ofNat 69976, Int.ofNat 681653, Int.ofNat 471246, Int.negSucc 1273407, Int.ofNat 536331,
    Int.negSucc 2204441, Int.negSucc 313574, Int.ofNat 2122094, Int.negSucc 47212, Int.negSucc 786046, Int.ofNat 60285, Int.ofNat 170317, Int.negSucc 18858,
    Int.negSucc 24898, Int.ofNat 3573, Int.ofNat 2560, Int.negSucc 449, Int.negSucc 193, Int.ofNat 40, Int.ofNat 11, Int.negSucc 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 991774, Int.ofNat 104365, Int.negSucc 1748740, Int.negSucc 216494, Int.negSucc 681272, Int.negSucc 722780, Int.ofNat 1599039, Int.negSucc 687345,
    Int.ofNat 2564327, Int.ofNat 521678, Int.negSucc 2559101, Int.negSucc 9154, Int.ofNat 964575, Int.negSucc 58307, Int.negSucc 211859, Int.ofNat 21102,
    Int.ofNat 31316, Int.negSucc 4250, Int.negSucc 3249, Int.ofNat 550, Int.ofNat 247, Int.negSucc 50, Int.negSucc 14, Int.ofNat 3,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1467489, Int.negSucc 288022, Int.ofNat 2636208, Int.ofNat 50038, Int.ofNat 1182530, Int.ofNat 655403, Int.negSucc 2109029, Int.ofNat 820082,
    Int.negSucc 3724615, Int.negSucc 377697, Int.ofNat 3563239, Int.negSucc 150812, Int.negSucc 1315091, Int.ofNat 119538, Int.ofNat 283994, Int.negSucc 34622,
    Int.negSucc 41415, Int.ofNat 6345, Int.ofNat 4246, Int.negSucc 784, Int.negSucc 319, Int.ofNat 70, Int.ofNat 18, Int.negSucc 4,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1519078, Int.negSucc 350206, Int.ofNat 2691833, Int.ofNat 281491, Int.ofNat 1113549, Int.ofNat 1315283, Int.negSucc 2258548, Int.ofNat 1300367,
    Int.negSucc 3734339, Int.negSucc 1108903, Int.ofNat 3605338, Int.ofNat 193599, Int.negSucc 1341721, Int.ofNat 30540, Int.ofNat 292614, Int.negSucc 19888,
    Int.negSucc 42890, Int.ofNat 4496, Int.ofNat 4450, Int.negSucc 605, Int.negSucc 342, Int.ofNat 56, Int.ofNat 20, Int.negSucc 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 79486, Int.negSucc 44637, Int.ofNat 169465, Int.negSucc 192203, Int.ofNat 151098, Int.negSucc 381985, Int.negSucc 21294, Int.negSucc 215262,
    Int.negSucc 236615, Int.ofNat 441395, Int.ofNat 173354, Int.negSucc 229260, Int.negSucc 51967, Int.ofNat 63228, Int.ofNat 8714, Int.negSucc 11115,
    Int.negSucc 1010, Int.ofNat 1440, Int.ofNat 66, Int.negSucc 141, Int.negSucc 0, Int.ofNat 10, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5026897, Int.negSucc 946459, Int.ofNat 8897641, Int.ofNat 980027, Int.ofNat 3623084, Int.ofNat 4104131, Int.negSucc 7664725, Int.ofNat 4016340,
    Int.negSucc 12569242, Int.negSucc 3316108, Int.ofNat 12265352, Int.ofNat 440203, Int.negSucc 4583017, Int.ofNat 165621, Int.ofNat 1001634, Int.negSucc 79289,
    Int.negSucc 147225, Int.ofNat 17049, Int.ofNat 15270, Int.negSucc 2259, Int.negSucc 1170, Int.ofNat 209, Int.ofNat 68, Int.negSucc 14,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1785365, Int.ofNat 381984, Int.negSucc 3209083, Int.negSucc 108833, Int.negSucc 1452086, Int.negSucc 970132, Int.ofNat 2517299, Int.negSucc 1130471,
    Int.ofNat 4467550, Int.ofNat 687023, Int.negSucc 4242290, Int.ofNat 60891, Int.ofNat 1561294, Int.negSucc 109213, Int.negSucc 336698, Int.ofNat 35153,
    Int.ofNat 49024, Int.negSucc 6718, Int.negSucc 5031, Int.ofNat 846, Int.ofNat 380, Int.negSucc 76, Int.negSucc 21, Int.ofNat 5,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3011185, Int.ofNat 599805, Int.negSucc 5332211, Int.negSucc 583484, Int.negSucc 2182983, Int.negSucc 2506929, Int.ofNat 4556182, Int.negSucc 2456914,
    Int.ofNat 7492677, Int.ofNat 2056223, Int.negSucc 7288598, Int.negSucc 303403, Int.ofNat 2720124, Int.negSucc 86551, Int.negSucc 594097, Int.ofNat 44877,
    Int.ofNat 87254, Int.negSucc 9800, Int.negSucc 9050, Int.ofNat 1305, Int.ofNat 694, Int.negSucc 121, Int.negSucc 40, Int.ofNat 8,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c5_snd_p1 : List (List Int) := [
  [
    Int.ofNat 797011, Int.negSucc 176238, Int.ofNat 1430420, Int.ofNat 81634, Int.ofNat 643231, Int.ofNat 523143, Int.negSucc 1119607, Int.ofNat 567629,
    Int.negSucc 1973177, Int.negSucc 416481, Int.ofNat 1870075, Int.ofNat 29184, Int.negSucc 688202, Int.ofNat 32963, Int.ofNat 148533, Int.negSucc 12824,
    Int.negSucc 21631, Int.ofNat 2610, Int.ofNat 2224, Int.negSucc 338, Int.negSucc 168, Int.ofNat 30, Int.ofNat 9, Int.negSucc 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 725263, Int.negSucc 144459, Int.ofNat 1283790, Int.ofNat 143244, Int.ofNat 524148, Int.ofNat 610226, Int.negSucc 1099091, Int.ofNat 596004,
    Int.negSucc 1804003, Int.negSucc 502105, Int.ofNat 1755798, Int.ofNat 76272, Int.negSucc 655481, Int.ofNat 20042, Int.ofNat 143206, Int.negSucc 10681,
    Int.negSucc 21036, Int.ofNat 2345, Int.ofNat 2182, Int.negSucc 313, Int.negSucc 167, Int.ofNat 29, Int.ofNat 9, Int.negSucc 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 159413, Int.ofNat 35633, Int.negSucc 285916, Int.negSucc 20057, Int.negSucc 128252, Int.negSucc 114377, Int.ofNat 223372, Int.negSucc 120211,
    Int.ofNat 392445, Int.ofNat 95292, Int.negSucc 371506, Int.negSucc 12027, Int.ofNat 136700, Int.negSucc 4853, Int.negSucc 29514, Int.ofNat 2247,
    Int.ofNat 4298, Int.negSucc 479, Int.negSucc 442, Int.ofNat 63, Int.ofNat 33, Int.negSucc 5, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 100036, Int.ofNat 19516, Int.negSucc 176947, Int.negSucc 20361, Int.negSucc 71828, Int.negSucc 84895, Int.ofNat 152345, Int.negSucc 82451,
    Int.ofNat 249130, Int.ofNat 69829, Int.negSucc 242929, Int.negSucc 10707, Int.ofNat 90772, Int.negSucc 2748, Int.negSucc 19844, Int.ofNat 1477,
    Int.ofNat 2916, Int.negSucc 325, Int.negSucc 302, Int.ofNat 43, Int.ofNat 23, Int.negSucc 4, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18879, Int.negSucc 4183, Int.ofNat 33837, Int.ofNat 2731, Int.ofNat 15122, Int.ofNat 14349, Int.negSucc 26478, Int.ofNat 14748,
    Int.negSucc 46349, Int.negSucc 12251, Int.ofNat 43889, Int.ofNat 1915, Int.negSucc 16156, Int.ofNat 440, Int.ofNat 3490, Int.negSucc 242,
    Int.negSucc 508, Int.ofNat 53, Int.ofNat 52, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9081, Int.negSucc 1718, Int.ofNat 16050, Int.ofNat 1916, Int.ofNat 6470, Int.ofNat 7775, Int.negSucc 13916, Int.ofNat 7499,
    Int.negSucc 22658, Int.negSucc 6388, Int.ofNat 22146, Int.ofNat 985, Int.negSucc 8284, Int.ofNat 249, Int.ofNat 1812, Int.negSucc 135,
    Int.negSucc 266, Int.ofNat 29, Int.ofNat 27, Int.negSucc 3, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1491, Int.ofNat 323, Int.negSucc 2671, Int.negSucc 240, Int.negSucc 1187, Int.negSucc 1181, Int.ofNat 2099, Int.negSucc 1192,
    Int.ofNat 3659, Int.ofNat 1023, Int.negSucc 3469, Int.negSucc 178, Int.ofNat 1278, Int.negSucc 27, Int.negSucc 276, Int.ofNat 17,
    Int.ofNat 40, Int.negSucc 4, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 585, Int.ofNat 106, Int.negSucc 1034, Int.negSucc 128, Int.negSucc 414, Int.negSucc 506, Int.ofNat 903, Int.negSucc 484,
    Int.ofNat 1464, Int.ofNat 416, Int.negSucc 1434, Int.negSucc 64, Int.ofNat 537, Int.negSucc 16, Int.negSucc 117, Int.ofNat 8,
    Int.ofNat 17, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c5_snd_p2 : List (List Int) := [
  [
    Int.ofNat 84, Int.negSucc 17, Int.ofNat 150, Int.ofNat 14, Int.ofNat 66, Int.ofNat 68, Int.negSucc 119, Int.ofNat 68,
    Int.negSucc 206, Int.negSucc 60, Int.ofNat 196, Int.ofNat 11, Int.negSucc 72, Int.ofNat 1, Int.ofNat 15, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28, Int.negSucc 4, Int.ofNat 49, Int.ofNat 6, Int.ofNat 19, Int.ofNat 24, Int.negSucc 43, Int.ofNat 23,
    Int.negSucc 70, Int.negSucc 20, Int.ofNat 69, Int.ofNat 3, Int.negSucc 25, Int.ofNat 0, Int.ofNat 5, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 8, Int.ofNat 2, Int.negSucc 8, Int.negSucc 0, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c5_snd_p3 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c5_snd_p4 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c5_snd_p5 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c5_snd_p6 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l3a_c5_snd_M : List (List Int) := cd_LL_l3a_c5_snd_p0 ++ cd_LL_l3a_c5_snd_p1 ++ cd_LL_l3a_c5_snd_p2 ++ cd_LL_l3a_c5_snd_p3 ++ cd_LL_l3a_c5_snd_p4 ++ cd_LL_l3a_c5_snd_p5 ++ cd_LL_l3a_c5_snd_p6
def cd_LL_l3a_c5_snd : List (List Int) × Nat := (cd_LL_l3a_c5_snd_M, 241137337)

def cd_LL_l3a_c5 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l3a_c5_fst, cd_LL_l3a_c5_snd)
theorem cert_cd_LL_l3a_c5 :
    bTube2DPairEq (fBuildCdChunk true false 20 4 raw_sep_bL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      cd_LL_l3a_c5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

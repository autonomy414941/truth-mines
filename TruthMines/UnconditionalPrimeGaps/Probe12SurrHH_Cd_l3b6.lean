import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_Cd_l3b5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l3b_c6_fst_p0 : List (List Int) := [
  [
    Int.negSucc 13405412823186, Int.ofNat 15225078244223, Int.ofNat 6198645911799, Int.negSucc 15678958653282, Int.ofNat 9542415123419, Int.negSucc 365224130075, Int.negSucc 2717122122207, Int.ofNat 1236734949538,
    Int.ofNat 277555328049, Int.negSucc 458784964674, Int.ofNat 145260958397, Int.ofNat 24967705099, Int.negSucc 37414523918, Int.ofNat 15540212303, Int.negSucc 3856500509, Int.ofNat 641623991,
    Int.negSucc 71298554, Int.ofNat 4757695, Int.negSucc 298000, Int.negSucc 71158, Int.negSucc 49955, Int.ofNat 160186, Int.ofNat 171568, Int.negSucc 116828,
    Int.negSucc 149768, Int.ofNat 100088, Int.ofNat 59920, Int.negSucc 82966, Int.ofNat 4017, Int.ofNat 13347, Int.negSucc 22451, Int.ofNat 33937,
    Int.ofNat 12534, Int.negSucc 27622, Int.negSucc 8092, Int.ofNat 37304, Int.ofNat 41818, Int.negSucc 88302, Int.negSucc 161610, Int.ofNat 104942,
    Int.ofNat 428558, Int.ofNat 115504, Int.negSucc 409977, Int.negSucc 3272898, Int.ofNat 9868774, Int.negSucc 18674192, Int.negSucc 28128403, Int.ofNat 374556391,
    Int.negSucc 1145564477, Int.ofNat 1401940744, Int.ofNat 755288499, Int.negSucc 5492669768, Int.ofNat 9014847547, Int.negSucc 6621505796, Int.negSucc 1257237205, Int.ofNat 8304581818
],
  [
    Int.negSucc 41523780254696, Int.ofNat 46806153005426, Int.ofNat 19843974593461, Int.negSucc 48630331390197, Int.ofNat 28882117422484, Int.negSucc 497224325466, Int.negSucc 8497535488289, Int.ofNat 3602222677969,
    Int.ofNat 1017868645854, Int.negSucc 1434162779828, Int.ofNat 413725546783, Int.ofNat 101530597764, Int.negSucc 123999493407, Int.ofNat 49800029754, Int.negSucc 12151011002, Int.ofNat 1997112003,
    Int.negSucc 219586513, Int.ofNat 14604417, Int.negSucc 882966, Int.negSucc 177589, Int.negSucc 198508, Int.ofNat 371841, Int.ofNat 517736, Int.negSucc 410407,
    Int.negSucc 327422, Int.ofNat 264690, Int.ofNat 45249, Int.negSucc 53812, Int.ofNat 52184, Int.negSucc 30196, Int.negSucc 16932, Int.ofNat 22878,
    Int.negSucc 8101, Int.negSucc 22646, Int.negSucc 32807, Int.ofNat 43174, Int.ofNat 150725, Int.negSucc 59068, Int.negSucc 407753, Int.negSucc 19146,
    Int.ofNat 887726, Int.ofNat 533643, Int.negSucc 405178, Int.negSucc 9545532, Int.ofNat 33275436, Int.negSucc 84503891, Int.ofNat 23136671, Int.ofNat 851536613,
    Int.negSucc 3157560656, Int.ofNat 4755129217, Int.negSucc 138905031, Int.negSucc 12635426801, Int.ofNat 24065292070, Int.negSucc 19631536559, Int.negSucc 1874081149, Int.ofNat 22694357259
],
  [
    Int.negSucc 45042741109527, Int.ofNat 50725341894354, Int.ofNat 21611838123665, Int.negSucc 52760113852005, Int.ofNat 31239219985701, Int.negSucc 454460989206, Int.negSucc 9228503260631, Int.ofNat 3876868578713,
    Int.ofNat 1125297382883, Int.negSucc 1557439398787, Int.ofNat 443929528362, Int.ofNat 113376628275, Int.negSucc 135593935028, Int.ofNat 54243209773, Int.negSucc 13208253069, Int.ofNat 2167642871,
    Int.negSucc 238024319, Int.ofNat 15820547, Int.negSucc 952306, Int.negSucc 180300, Int.negSucc 222422, Int.ofNat 378858, Int.ofNat 561141, Int.negSucc 440349,
    Int.negSucc 344166, Int.ofNat 274986, Int.ofNat 40787, Int.negSucc 34053, Int.ofNat 55727, Int.negSucc 36373, Int.negSucc 10690, Int.ofNat 9447,
    Int.negSucc 13762, Int.negSucc 12236, Int.negSucc 36847, Int.ofNat 28933, Int.ofNat 160972, Int.negSucc 16671, Int.negSucc 406728, Int.negSucc 96514,
    Int.ofNat 838407, Int.ofNat 613122, Int.negSucc 230891, Int.negSucc 9891254, Int.ofNat 35217394, Int.negSucc 93283258, Int.ofNat 44646685, Int.ofNat 830863990,
    Int.negSucc 3213869764, Int.ofNat 5008254566, Int.negSucc 554384167, Int.negSucc 12406958733, Int.ofNat 24356724896, Int.negSucc 20167127053, Int.negSucc 1849503756, Int.ofNat 23448952866
],
  [
    Int.negSucc 30774921038086, Int.ofNat 34879223387170, Int.ofNat 14363134745942, Int.negSucc 36007546069809, Int.ofNat 21767040195663, Int.negSucc 707547919770, Int.negSucc 6254445921213, Int.ofNat 2791971302217,
    Int.ofNat 669826891449, Int.negSucc 1055921725048, Int.ofNat 325991457289, Int.ofNat 62315324096, Int.negSucc 87566951364, Int.ofNat 36019328405, Int.negSucc 8895790365, Int.ofNat 1474963197,
    Int.negSucc 163417113, Int.ofNat 10889534, Int.negSucc 676627, Int.negSucc 145441, Int.negSucc 124198, Int.ofNat 331166, Int.ofNat 392431, Int.negSucc 262189,
    Int.negSucc 325859, Int.ofNat 212229, Int.ofNat 122333, Int.negSucc 152593, Int.ofNat 9243, Int.ofNat 23401, Int.negSucc 38701, Int.ofNat 55923,
    Int.ofNat 19437, Int.negSucc 45714, Int.negSucc 18510, Int.ofNat 60637, Int.ofNat 88386, Int.negSucc 138707, Int.negSucc 312889, Int.ofNat 147481,
    Int.ofNat 803374, Int.ofNat 280118, Int.negSucc 650243, Int.negSucc 7044969, Int.ofNat 22724263, Int.negSucc 49515999, Int.negSucc 28654872, Int.ofNat 734372233,
    Int.negSucc 2411358037, Int.ofNat 3210854992, Int.ofNat 950545206, Int.negSucc 10858345533, Int.ofNat 18783945642, Int.negSucc 14342248159, Int.negSucc 2265941771, Int.ofNat 17586189570
],
  [
    Int.negSucc 37211460266170, Int.ofNat 42052343041311, Int.ofNat 17588530454214, Int.negSucc 43560542324377, Int.ofNat 26087057131150, Int.negSucc 637399252705, Int.negSucc 7590455078568, Int.ofNat 3297252701713,
    Int.ofNat 864317159764, Int.negSucc 1281252208753, Int.ofNat 381705647418, Int.ofNat 83672539471, Int.negSucc 108670625785, Int.ofNat 44125098560, Int.negSucc 10826980015, Int.ofNat 1786767152,
    Int.negSucc 197159776, Int.ofNat 13119244, Int.negSucc 804198, Int.negSucc 157298, Int.negSucc 166049, Int.ofNat 353116, Int.ofNat 470626, Int.negSucc 327189,
    Int.negSucc 351253, Int.ofNat 237491, Int.ofNat 105777, Int.negSucc 116274, Int.ofNat 21225, Int.ofNat 7197, Int.negSucc 28425, Int.ofNat 36716,
    Int.ofNat 8242, Int.negSucc 31311, Int.negSucc 25343, Int.ofNat 43557, Int.ofNat 111451, Int.negSucc 82598, Int.negSucc 333586, Int.ofNat 41141,
    Int.ofNat 782004, Int.ofNat 408514, Int.negSucc 433637, Int.negSucc 8076503, Int.ofNat 27584655, Int.negSucc 67583441, Int.ofNat 5492812, Int.ofNat 751147857,
    Int.negSucc 2682159109, Int.ofNat 3889182197, Int.ofNat 269956067, Int.negSucc 11198431078, Int.ofNat 20621768979, Int.negSucc 16392702721, Int.negSucc 2123131364, Int.ofNat 19763065002
],
  [
    Int.negSucc 49665971702196, Int.ofNat 55913402631540, Int.ofNat 23863574230395, Int.negSucc 58178748930116, Int.ofNat 34410443018581, Int.negSucc 468164126089, Int.negSucc 10179872191139, Int.ofNat 4262874219118,
    Int.ofNat 1249003173270, Int.negSucc 1717946724903, Int.ofNat 487595045243, Int.ofNat 126276961628, Int.negSucc 149934060549, Int.ofNat 59897440393, Int.negSucc 14574622100, Int.ofNat 2390604993,
    Int.negSucc 262383227, Int.ofNat 17425010, Int.negSucc 1049190, Int.negSucc 175199, Int.negSucc 249456, Int.ofNat 385676, Int.ofNat 621619, Int.negSucc 450601,
    Int.negSucc 396313, Int.ofNat 281474, Int.ofNat 70519, Int.negSucc 36514, Int.ofNat 44011, Int.negSucc 25648, Int.negSucc 5127, Int.negSucc 6301,
    Int.negSucc 15829, Int.ofNat 1306, Int.negSucc 38411, Int.ofNat 3635, Int.ofNat 153403, Int.ofNat 43186, Int.negSucc 356605, Int.negSucc 189170,
    Int.ofNat 689961, Int.ofNat 658740, Int.ofNat 65208, Int.negSucc 9939947, Int.ofNat 37014677, Int.negSucc 104404047, Int.ofNat 81599487, Int.ofNat 748617294,
    Int.negSucc 3145436677, Int.ofNat 5200168755, Int.negSucc 1265773310, Int.negSucc 11369149565, Int.ofNat 23647961216, Int.negSucc 20125385463, Int.negSucc 1669156231, Int.ofNat 23559037665
],
  [
    Int.negSucc 37453312925086, Int.ofNat 42350350989226, Int.ofNat 17657949857886, Int.negSucc 43839124979526, Int.ofNat 26303726161615, Int.negSucc 685836469092, Int.negSucc 7634041391440, Int.ofNat 3334605070345,
    Int.ofNat 858875234668, Int.negSucc 1288635475183, Int.ofNat 386697126686, Int.ofNat 82533527144, Int.negSucc 108812262584, Int.ofNat 44295919265, Int.negSucc 10882993259, Int.ofNat 1797672180,
    Int.negSucc 198521906, Int.ofNat 13199209, Int.negSucc 813866, Int.negSucc 136408, Int.negSucc 166041, Int.ofNat 334243, Int.ofNat 478717, Int.negSucc 282184,
    Int.negSucc 390971, Int.ofNat 219663, Int.ofNat 154359, Int.negSucc 142337, Int.negSucc 4048, Int.ofNat 33257, Int.negSucc 27456, Int.ofNat 28429,
    Int.ofNat 13319, Int.negSucc 22631, Int.negSucc 21462, Int.ofNat 20633, Int.ofNat 80294, Int.negSucc 40749, Int.negSucc 239221, Int.negSucc 5877,
    Int.ofNat 571426, Int.ofNat 359803, Int.negSucc 180205, Int.negSucc 7122076, Int.ofNat 25572917, Int.negSucc 67225075, Int.ofNat 30363972, Int.ofNat 603220696,
    Int.negSucc 2305138754, Int.ofNat 3528867463, Int.negSucc 207130958, Int.negSucc 9180524217, Int.ofNat 17654084404, Int.negSucc 14317514148, Int.negSucc 1895073115, Int.ofNat 17656290255
],
  [
    Int.negSucc 34388633169729, Int.ofNat 38958794380867, Int.ofNat 16078890556369, Int.negSucc 40238509505686, Int.ofNat 24292294322250, Int.negSucc 761958206845, Int.negSucc 6992411790901, Int.ofNat 3109401393778,
    Int.ofNat 755610520594, Int.negSucc 1180451838469, Int.ofNat 362600577771, Int.ofNat 70738033097, Int.negSucc 98218609739, Int.ofNat 40324487694, Int.negSucc 9949642097, Int.ofNat 1648545366,
    Int.negSucc 182537572, Int.ofNat 12140211, Int.negSucc 756212, Int.negSucc 122790, Int.negSucc 144446, Int.ofNat 319196, Int.ofNat 444354, Int.negSucc 229052,
    Int.negSucc 400164, Int.ofNat 200811, Int.ofNat 188541, Int.negSucc 178128, Int.negSucc 22416, Int.ofNat 55186, Int.negSucc 34174, Int.ofNat 36553,
    Int.ofNat 23074, Int.negSucc 27710, Int.negSucc 16845, Int.ofNat 20895, Int.ofNat 56234, Int.negSucc 54835, Int.negSucc 193187, Int.ofNat 30459,
    Int.ofNat 503615, Int.ofNat 282312, Int.negSucc 198274, Int.negSucc 6150814, Int.ofNat 21781588, Int.negSucc 55961864, Int.ofNat 18575878, Int.ofNat 536875487,
    Int.negSucc 1990646556, Int.ofNat 2956843281, Int.ofNat 59753741, Int.negSucc 8222661309, Int.ofNat 15368580745, Int.negSucc 12175320841, Int.negSucc 2044418394, Int.ofNat 15689240764
]
]

private def cd_HH_l3b_c6_fst_p1 : List (List Int) := [
  [
    Int.negSucc 49625011128425, Int.ofNat 55902649759046, Int.ofNat 23779598119995, Int.negSucc 58124265420370, Int.ofNat 34449537570823, Int.negSucc 531218940745, Int.negSucc 10163235487947, Int.ofNat 4282157242891,
    Int.ofNat 1232131404564, Int.negSucc 1715173645463, Int.ofNat 490786236582, Int.ofNat 123763471706, Int.negSucc 149001879469, Int.ofNat 59681979937, Int.negSucc 14542042304, Int.ofNat 2387617222,
    Int.negSucc 262281892, Int.ofNat 17402114, Int.negSucc 1054404, Int.negSucc 141950, Int.negSucc 248335, Int.ofNat 353030, Int.ofNat 628797, Int.negSucc 379893,
    Int.negSucc 451438, Int.ofNat 251878, Int.ofNat 141970, Int.negSucc 73453, Int.ofNat 5875, Int.ofNat 13358, Int.negSucc 3600, Int.negSucc 19900,
    Int.negSucc 7898, Int.ofNat 15219, Int.negSucc 33166, Int.negSucc 32066, Int.ofNat 107441, Int.ofNat 110299, Int.negSucc 213914, Int.negSucc 269329,
    Int.ofNat 363265, Int.ofNat 596967, Int.ofNat 460355, Int.negSucc 8341639, Int.ofNat 33201536, Int.negSucc 101654816, Int.ofNat 116606208, Int.ofNat 513342704,
    Int.negSucc 2515158854, Int.ofNat 4540142846, Int.negSucc 1923453509, Int.negSucc 8144633165, Int.ofNat 18712553962, Int.negSucc 16532576636, Int.negSucc 1429579364, Int.ofNat 20087821806
],
  [
    Int.negSucc 42431309650781, Int.ofNat 47885870942512, Int.ofNat 20174479621199, Int.negSucc 49682681965714, Int.ofNat 29621611766127, Int.negSucc 609971646214, Int.negSucc 8669939294595, Int.ofNat 3717514816200,
    Int.ofNat 1014661230346, Int.negSucc 1463296502413, Int.ofNat 428517707272, Int.ofNat 99887808315, Int.negSucc 125412857921, Int.ofNat 50622019739, Int.negSucc 12383552235, Int.ofNat 2039094542,
    Int.negSucc 224562828, Int.ofNat 14895162, Int.negSucc 913578, Int.negSucc 103061, Int.negSucc 203517, Int.ofNat 297800, Int.ofNat 545590, Int.negSucc 262132,
    Int.negSucc 451889, Int.ofNat 200452, Int.ofNat 199771, Int.negSucc 125612, Int.negSucc 30846, Int.ofNat 53135, Int.negSucc 10091, Int.negSucc 13051,
    Int.ofNat 6377, Int.ofNat 12742, Int.negSucc 21831, Int.negSucc 42008, Int.ofNat 50135, Int.ofNat 106334, Int.negSucc 84389, Int.negSucc 223025,
    Int.ofNat 133553, Int.ofNat 411606, Int.ofNat 543437, Int.negSucc 6116462, Int.ofNat 25755498, Int.negSucc 82702916, Int.ofNat 112179873, Int.ofNat 315470572,
    Int.negSucc 1781493969, Int.ofNat 3422026325, Int.negSucc 1840383204, Int.negSucc 5303129781, Int.ofNat 13210964695, Int.negSucc 11959647921, Int.negSucc 1182296201, Int.ofNat 15143483093
],
  [
    Int.negSucc 28905652767105, Int.ofNat 32819813857972, Int.ofNat 13383131697149, Int.negSucc 33809513611150, Int.ofNat 20557777035064, Int.negSucc 770776122384, Int.negSucc 5860682268717, Int.ofNat 2660509459674,
    Int.ofNat 602609556740, Int.negSucc 989485200850, Int.ofNat 312187759533, Int.ofNat 54503477661, Int.negSucc 80896119205, Int.ofNat 33553745955, Int.negSucc 8321032533, Int.ofNat 1383642455,
    Int.negSucc 153676889, Int.ofNat 10200571, Int.negSucc 647123, Int.negSucc 58501, Int.negSucc 117015, Int.ofNat 229745, Int.ofNat 385221, Int.negSucc 88706,
    Int.negSucc 424295, Int.ofNat 129637, Int.ofNat 269368, Int.negSucc 215330, Int.negSucc 75746, Int.ofNat 106444, Int.negSucc 29491, Int.ofNat 16672,
    Int.ofNat 33218, Int.negSucc 7495, Int.negSucc 5625, Int.negSucc 28654, Int.negSucc 21036, Int.ofNat 34869, Int.ofNat 37770, Int.negSucc 62395,
    Int.negSucc 15874, Int.ofNat 127909, Int.ofNat 340541, Int.negSucc 2985486, Int.ofNat 13089864, Int.negSucc 42711448, Int.ofNat 60912638, Int.ofNat 137357225,
    Int.negSucc 823385313, Int.ofNat 1577801215, Int.negSucc 789919201, Int.negSucc 2622528017, Int.ofNat 6295682776, Int.negSucc 5383413371, Int.negSucc 1406719303, Int.ofNat 8494671345
],
  [
    Int.negSucc 39336696027288, Int.ofNat 44375113783275, Int.ofNat 18736377547076, Int.negSucc 46062452098602, Int.ofNat 27426240058355, Int.negSucc 532765420470, Int.negSucc 8041708669891, Int.ofNat 3434530567335,
    Int.ofNat 948802973565, Int.negSucc 1357208344463, Int.ofNat 395370223492, Int.ofNat 93860201205, Int.negSucc 116686608210, Int.ofNat 47016202638, Int.negSucc 11490980152, Int.ofNat 1890838847,
    Int.negSucc 208111049, Int.ofNat 13785423, Int.negSucc 845925, Int.negSucc 64779, Int.negSucc 194261, Int.ofNat 235541, Int.ofNat 510192, Int.negSucc 195762,
    Int.negSucc 443688, Int.ofNat 157517, Int.ofNat 222230, Int.negSucc 118618, Int.negSucc 52798, Int.ofNat 70252, Int.negSucc 2083, Int.negSucc 33571,
    Int.ofNat 6767, Int.ofNat 30864, Int.negSucc 18361, Int.negSucc 76164, Int.ofNat 16786, Int.ofNat 180670, Int.ofNat 38385, Int.negSucc 322524,
    Int.negSucc 181885, Int.ofNat 377656, Int.ofNat 924892, Int.negSucc 4277944, Int.ofNat 20650338, Int.negSucc 75895695, Int.ofNat 141195551, Int.ofNat 68647886,
    Int.negSucc 1076706253, Int.ofNat 2617893837, Int.negSucc 2429104008, Int.negSucc 1825538325, Int.ofNat 7673611403, Int.negSucc 7842757798, Int.negSucc 837465653, Int.ofNat 10904798381
],
  [
    Int.negSucc 37168590827589, Int.ofNat 41874229560066, Int.ofNat 17803742240087, Int.negSucc 43533562020525, Int.ofNat 25809460856620, Int.negSucc 404859112299, Int.negSucc 7611007892863, Int.ofNat 3209653139108,
    Int.ofNat 921070343124, Int.negSucc 1284400670393, Int.ofNat 367928458334, Int.ofNat 92453984993, Int.negSucc 111516767909, Int.ofNat 44683630262, Int.negSucc 10889539285, Int.ofNat 1788088665,
    Int.negSucc 196436512, Int.ofNat 12989920, Int.negSucc 794864, Int.negSucc 28835, Int.negSucc 192261, Int.ofNat 172392, Int.ofNat 484098, Int.negSucc 147294,
    Int.negSucc 426856, Int.ofNat 118530, Int.ofNat 227430, Int.negSucc 91991, Int.negSucc 67050, Int.ofNat 76892, Int.ofNat 11314, Int.negSucc 59133,
    Int.ofNat 747, Int.ofNat 52582, Int.negSucc 14719, Int.negSucc 112269, Int.negSucc 12738, Int.ofNat 262640, Int.ofNat 157854, Int.negSucc 429919,
    Int.negSucc 494572, Int.ofNat 339922, Int.ofNat 1333674, Int.negSucc 2887105, Int.ofNat 17996511, Int.negSucc 77368141, Int.ofNat 184861464, Int.negSucc 162202221,
    Int.negSucc 529780024, Int.ofNat 2189705335, Int.negSucc 3372348274, Int.ofNat 1416057896, Int.ofNat 3231917931, Int.negSucc 5034276613, Int.negSucc 46976473, Int.ofNat 7327252910
],
  [
    Int.negSucc 14586474796073, Int.ofNat 16644636710915, Int.ofNat 6602562557273, Int.negSucc 17045836120380, Int.ofNat 10532290893127, Int.negSucc 537813839254, Int.negSucc 2938122788628, Int.ofNat 1396065463850,
    Int.ofNat 266922738100, Int.negSucc 496144123080, Int.ofNat 165974512896, Int.ofNat 21848292086, Int.negSucc 38924450219, Int.ofNat 16542283841, Int.negSucc 4150746153, Int.ofNat 695841063,
    Int.negSucc 77820547, Int.ofNat 5130365, Int.negSucc 340983, Int.ofNat 43001, Int.negSucc 55848, Int.ofNat 46190, Int.ofNat 211336, Int.ofNat 111466,
    Int.negSucc 338568, Int.ofNat 1261, Int.ofNat 295482, Int.negSucc 193164, Int.negSucc 122758, Int.ofNat 140492, Int.negSucc 11717, Int.negSucc 20034,
    Int.ofNat 34211, Int.ofNat 25769, Int.ofNat 9718, Int.negSucc 91728, Int.negSucc 114333, Int.ofNat 160123, Int.ofNat 335669, Int.negSucc 195403,
    Int.negSucc 721972, Int.negSucc 90228, Int.ofNat 1025578, Int.ofNat 1911248, Int.negSucc 1210053, Int.negSucc 17118120, Int.ofNat 109805033, Int.negSucc 440425789,
    Int.ofNat 927183244, Int.negSucc 568048674, Int.negSucc 1901385310, Int.ofNat 5654382938, Int.negSucc 7353319565, Int.ofNat 4832315864, Int.negSucc 58387632, Int.negSucc 3202648670
],
  [
    Int.negSucc 13503827179257, Int.ofNat 15315652171924, Int.ofNat 6282521363084, Int.negSucc 15797581474278, Int.ofNat 9571949864263, Int.negSucc 330367415356, Int.negSucc 2741461423197, Int.ofNat 1232028798423,
    Int.ofNat 288886302674, Int.negSucc 462758711125, Int.ofNat 144077610298, Int.ofNat 26620829843, Int.negSucc 38177753977, Int.ofNat 15754101091, Int.negSucc 3896924988, Int.ofNat 646738418,
    Int.negSucc 71709055, Int.ofNat 4711610, Int.negSucc 304597, Int.ofNat 56345, Int.negSucc 64738, Int.ofNat 3758, Int.ofNat 193307, Int.ofNat 99147,
    Int.negSucc 283036, Int.negSucc 15668, Int.ofNat 245042, Int.negSucc 127384, Int.negSucc 108187, Int.ofNat 116148, Int.ofNat 3095, Int.negSucc 44124,
    Int.ofNat 20903, Int.ofNat 43836, Int.ofNat 5964, Int.negSucc 111034, Int.negSucc 102590, Int.ofNat 222117, Int.ofNat 350650, Int.negSucc 302842,
    Int.negSucc 836717, Int.negSucc 13779, Int.ofNat 1257554, Int.ofNat 2303879, Int.negSucc 1884776, Int.negSucc 19777043, Int.ofNat 131866893, Int.negSucc 533709486,
    Int.ofNat 1120414281, Int.negSucc 656727436, Int.negSucc 2400804486, Int.ofNat 7009645361, Int.negSucc 9037679716, Int.ofNat 5796923677, Int.ofNat 278134997, Int.negSucc 4448807800
],
  [
    Int.negSucc 14730372820112, Int.ofNat 16505773930801, Int.ofNat 7218375577862, Int.negSucc 17268900252822, Int.ofNat 10057743486173, Int.negSucc 455810778, Int.negSucc 3036550890937, Int.ofNat 1214180636809,
    Int.ofNat 404889251400, Int.negSucc 512212824990, Int.ofNat 136607104739, Int.ofNat 42768901033, Int.negSucc 46246476065, Int.ofNat 18129290224, Int.negSucc 4367448225, Int.ofNat 710972719,
    Int.negSucc 77507361, Int.ofNat 5068474, Int.negSucc 309047, Int.ofNat 78502, Int.negSucc 94856, Int.negSucc 57767, Int.ofNat 201884, Int.ofNat 67845,
    Int.negSucc 223126, Int.negSucc 36241, Int.ofNat 176489, Int.negSucc 20380, Int.negSucc 88838, Int.ofNat 79934, Int.ofNat 31859, Int.negSucc 90623,
    Int.negSucc 4381, Int.ofNat 79636, Int.ofNat 1140, Int.negSucc 153918, Int.negSucc 91122, Int.ofNat 347115, Int.ofNat 405304, Int.negSucc 504427,
    Int.negSucc 1090376, Int.ofNat 95270, Int.ofNat 1769776, Int.ofNat 2538600, Int.ofNat 96406, Int.negSucc 36494666, Int.ofNat 197104170, Int.negSucc 706245376,
    Int.ofNat 1318808342, Int.negSucc 373111900, Int.negSucc 3839822687, Int.ofNat 9428386910, Int.negSucc 11049430758, Int.ofNat 6148874022, Int.ofNat 1346709885, Int.negSucc 5852941961
]
]

private def cd_HH_l3b_c6_fst_p2 : List (List Int) := [
  [
    Int.ofNat 11371972281689, Int.negSucc 12735206460353, Int.negSucc 5586331870995, Int.ofNat 13333624198055, Int.negSucc 7750654775505, Int.negSucc 13595946066, Int.ofNat 2346726736460, Int.negSucc 932755338822,
    Int.negSucc 316171797769, Int.ofNat 396003691970, Int.negSucc 104843183655, Int.negSucc 33486353921, Int.ofNat 35866356972, Int.negSucc 14030335625, Int.ofNat 3376305396, Int.negSucc 549377533,
    Int.ofNat 59874025, Int.negSucc 4035835, Int.ofNat 225205, Int.ofNat 154060, Int.ofNat 54958, Int.negSucc 210909, Int.negSucc 119409, Int.ofNat 326568,
    Int.negSucc 71900, Int.negSucc 166421, Int.ofNat 197809, Int.negSucc 84761, Int.negSucc 128860, Int.ofNat 122999, Int.ofNat 14062, Int.negSucc 53532,
    Int.ofNat 22116, Int.ofNat 53271, Int.ofNat 26092, Int.negSucc 126459, Int.negSucc 185035, Int.ofNat 234624, Int.ofNat 564145, Int.negSucc 253512,
    Int.negSucc 1282583, Int.negSucc 351097, Int.ofNat 1383342, Int.ofNat 7427717, Int.negSucc 19642821, Int.ofNat 26397767, Int.ofNat 115311205, Int.negSucc 973750087,
    Int.ofNat 2769130951, Int.negSucc 3148768515, Int.negSucc 2315488711, Int.ofNat 13610572069, Int.negSucc 21606400929, Int.ofNat 15928565480, Int.ofNat 1652611198, Int.negSucc 16948506388
],
  [
    Int.ofNat 24910478906952, Int.negSucc 27977439927390, Int.negSucc 12089971261121, Int.ofNat 29192440980245, Int.negSucc 17132024116634, Int.ofNat 115417141704, Int.ofNat 5121408515583, Int.negSucc 2095229647797,
    Int.negSucc 656277471468, Int.ofNat 864238489271, Int.negSucc 237815903819, Int.negSucc 67862656913, Int.ofNat 76720954229, Int.negSucc 30354452108, Int.ofNat 7348752988, Int.negSucc 1200976741,
    Int.ofNat 131391693, Int.negSucc 8769574, Int.ofNat 513605, Int.ofNat 173943, Int.ofNat 124472, Int.negSucc 282726, Int.negSucc 293222, Int.ofNat 399944,
    Int.ofNat 67871, Int.negSucc 218011, Int.ofNat 135837, Int.negSucc 61828, Int.negSucc 115516, Int.ofNat 106561, Int.ofNat 9601, Int.negSucc 36456,
    Int.ofNat 25087, Int.ofNat 38467, Int.ofNat 31630, Int.negSucc 96475, Int.negSucc 190368, Int.ofNat 161853, Int.ofNat 542315, Int.negSucc 131726,
    Int.negSucc 1195214, Int.negSucc 468472, Int.ofNat 1019382, Int.ofNat 9051311, Int.negSucc 28081693, Int.ofNat 57893949, Int.ofNat 53500417, Int.negSucc 987145265,
    Int.ofNat 3193800661, Int.negSucc 4258644317, Int.negSucc 1157788566, Int.ofNat 14093779504, Int.negSucc 24561841892, Int.ofNat 19250703599, Int.ofNat 1521525146, Int.negSucc 20726285824
],
  [
    Int.ofNat 19214421637565, Int.negSucc 21817341391467, Int.negSucc 8894360742091, Int.ofNat 22474266328826, Int.negSucc 13667431576402, Int.ofNat 513871467013, Int.ofNat 3895952763029, Int.negSucc 1769296371979,
    Int.negSucc 400257543229, Int.ofNat 657863400129, Int.negSucc 207704178244, Int.negSucc 36137395556, Int.ofNat 53746621939, Int.negSucc 22298953295, Int.ofNat 5530781271, Int.negSucc 919879234,
    Int.ofNat 102191776, Int.negSucc 6848638, Int.ofNat 424022, Int.ofNat 155149, Int.ofNat 66677, Int.negSucc 292080, Int.negSucc 236370, Int.ofNat 262196,
    Int.ofNat 152558, Int.negSucc 191633, Int.negSucc 721, Int.ofNat 91941, Int.negSucc 55635, Int.ofNat 28088, Int.ofNat 40595, Int.negSucc 79304,
    Int.negSucc 11894, Int.ofNat 68046, Int.ofNat 17121, Int.negSucc 114776, Int.negSucc 120869, Int.ofNat 253788, Int.ofNat 444966, Int.negSucc 319497,
    Int.negSucc 1140522, Int.negSucc 213047, Int.ofNat 1275315, Int.ofNat 7146081, Int.negSucc 19845166, Int.ofNat 29069762, Int.ofNat 101717920, Int.negSucc 918807807,
    Int.ofNat 2635782774, Int.negSucc 2994183923, Int.negSucc 2263631577, Int.ofNat 13129766234, Int.negSucc 20780407701, Int.ofNat 15104910713, Int.ofNat 2244169348, Int.negSucc 17358229566
],
  [
    Int.ofNat 37228286144287, Int.negSucc 42048396172545, Int.negSucc 17638246964309, Int.ofNat 43584487830712, Int.negSucc 26055042715002, Int.ofNat 596456911142, Int.ofNat 7599276755897, Int.negSucc 3283947174329,
    Int.negSucc 875008998875, Int.ofNat 1282726526962, Int.negSucc 379551444035, Int.negSucc 85273170043, Int.ofNat 109244529349, Int.negSucc 44252868797, Int.ofNat 10845243804, Int.negSucc 1788251000,
    Int.ofNat 197177655, Int.negSucc 13137550, Int.ofNat 799570, Int.ofNat 190470, Int.ofNat 166157, Int.negSucc 388211, Int.negSucc 464087, Int.ofNat 393531,
    Int.ofNat 302329, Int.negSucc 267124, Int.negSucc 41828, Int.ofNat 87099, Int.negSucc 56427, Int.ofNat 27719, Int.ofNat 32000, Int.negSucc 51926,
    Int.negSucc 2712, Int.ofNat 46353, Int.ofNat 30951, Int.negSucc 79569, Int.negSucc 156788, Int.ofNat 151222, Int.ofNat 476303, Int.negSucc 121155,
    Int.negSucc 1108769, Int.negSucc 477245, Int.ofNat 833554, Int.ofNat 9548163, Int.negSucc 30630921, Int.ofNat 67728629, Int.ofNat 34366085, Int.negSucc 982476056,
    Int.ofNat 3263898220, Int.negSucc 4427666953, Int.negSucc 1052208649, Int.ofNat 14369138042, Int.negSucc 25225190910, Int.ofNat 19559425842, Int.ofNat 2551735592, Int.negSucc 23096449376
],
  [
    Int.ofNat 53245799308385, Int.negSucc 59956464206586, Int.negSucc 25560110395542, Int.ofNat 62369801369994, Int.negSucc 36915359777492, Int.ofNat 525085188759, Int.ofNat 10910630116012, Int.negSucc 4578477033620,
    Int.negSucc 1333245336813, Int.ofNat 1841286912836, Int.negSucc 524058578699, Int.negSucc 134496457235, Int.ofNat 160445158751, Int.negSucc 64153992204, Int.ofNat 15617624176, Int.negSucc 2562553287,
    Int.ofNat 281339460, Int.negSucc 18681925, Int.ofNat 1126669, Int.ofNat 182716, Int.ofNat 266429, Int.negSucc 410023, Int.negSucc 668044, Int.ofNat 469603,
    Int.ofNat 437335, Int.negSucc 297369, Int.negSucc 90979, Int.ofNat 49546, Int.negSucc 39644, Int.ofNat 19213, Int.ofNat 6184, Int.ofNat 7626,
    Int.ofNat 14710, Int.negSucc 2695, Int.ofNat 40062, Int.ofNat 1098, Int.negSucc 155781, Int.negSucc 54156, Int.ofNat 358465, Int.ofNat 210324,
    Int.negSucc 689686, Int.negSucc 691234, Int.negSucc 123996, Int.ofNat 10387385, Int.negSucc 38982438, Int.ofNat 111036926, Int.negSucc 91823587, Int.negSucc 766633864,
    Int.ofNat 3269089485, Int.negSucc 5454208221, Int.ofNat 1432000731, Int.ofNat 11699136046, Int.negSucc 24559031022, Int.ofNat 20968948652, Int.ofNat 1777811829, Int.negSucc 24701519858
],
  [
    Int.ofNat 38598816747452, Int.negSucc 43670269087075, Int.negSucc 18153199314673, Int.ofNat 45175375115231, Int.negSucc 27155231539722, Int.ofNat 751059794226, Int.ofNat 7861739024907, Int.negSucc 3452469622647,
    Int.negSucc 874088480921, Int.ofNat 1327085980978, Int.negSucc 401020116207, Int.negSucc 83381068458, Int.ofNat 111577201195, Int.negSucc 45535010317, Int.ofNat 11201498892, Int.negSucc 1851924830,
    Int.ofNat 204669374, Int.negSucc 13588036, Int.ofNat 844625, Int.ofNat 102452, Int.ofNat 170855, Int.negSucc 303808, Int.negSucc 500856, Int.ofNat 215040,
    Int.ofNat 458598, Int.negSucc 192393, Int.negSucc 231501, Int.ofNat 179255, Int.ofNat 44186, Int.negSucc 73710, Int.ofNat 23570, Int.negSucc 11853,
    Int.negSucc 19328, Int.ofNat 6042, Int.ofNat 15038, Int.ofNat 19878, Int.negSucc 29312, Int.negSucc 35474, Int.ofNat 80203, Int.ofNat 92771,
    Int.negSucc 213042, Int.negSucc 280218, Int.negSucc 270929, Int.ofNat 5719871, Int.negSucc 23325595, Int.ofNat 70641408, Int.negSucc 79834435, Int.negSucc 358775664,
    Int.ofNat 1737447964, Int.negSucc 3091329276, Int.ofNat 1183070287, Int.ofNat 5860954342, Int.negSucc 13118325839, Int.ofNat 11385522917, Int.ofNat 1338176960, Int.negSucc 14442782009
],
  [
    Int.ofNat 31062488607353, Int.negSucc 35212032652916, Int.negSucc 14484712392328, Int.ofNat 36342514348127, Int.negSucc 21983543842638, Int.ofNat 726817839514, Int.ofNat 6310955525224, Int.negSucc 2822432997067,
    Int.negSucc 672876988962, Int.ofNat 1065400321415, Int.negSucc 329680793318, Int.negSucc 62443263697, Int.ofNat 88229928266, Int.negSucc 36323687983, Int.ofNat 8974784479, Int.negSucc 1488427808,
    Int.ofNat 164940902, Int.negSucc 10939517, Int.ofNat 688239, Int.ofNat 54115, Int.ofNat 134026, Int.negSucc 224827, Int.negSucc 412533, Int.ofNat 100176,
    Int.ofNat 436038, Int.negSucc 130196, Int.negSucc 270537, Int.ofNat 199632, Int.ofNat 77077, Int.negSucc 105156, Int.ofNat 23935, Int.negSucc 2757,
    Int.negSucc 29664, Int.negSucc 3635, Int.ofNat 8848, Int.ofNat 45663, Int.ofNat 17244, Int.negSucc 81684, Int.negSucc 56672, Int.ofNat 144633,
    Int.ofNat 106738, Int.negSucc 196091, Int.negSucc 542549, Int.ofNat 2865320, Int.negSucc 13220047, Int.ofNat 46697062, Int.negSucc 79477396, Int.negSucc 76555536,
    Int.ofNat 715308001, Int.negSucc 1558855637, Int.ofNat 1134657749, Int.ofNat 1811805283, Int.negSucc 5355147114, Int.ofNat 4813335889, Int.ofNat 1458911526, Int.negSucc 8275895347
],
  [
    Int.ofNat 40085558615317, Int.negSucc 45145261952872, Int.negSucc 19228645701895, Int.ofNat 46952811777721, Int.negSucc 27805900855695, Int.ofNat 409354758847, Int.ofNat 8211810435951, Int.negSucc 3451712693706,
    Int.negSucc 1000158896365, Int.ofNat 1385763328981, Int.negSucc 395246026798, Int.negSucc 100750026933, Int.ofNat 120617177241, Int.negSucc 48261926999, Int.ofNat 11752976431, Int.negSucc 1928832790,
    Int.ofNat 211798521, Int.negSucc 14003864, Int.ofNat 855775, Int.ofNat 29713, Int.ofNat 208830, Int.negSucc 181084, Int.negSucc 521278, Int.ofNat 161610,
    Int.ofNat 454036, Int.negSucc 126342, Int.negSucc 238335, Int.ofNat 90296, Int.ofNat 70084, Int.negSucc 79261, Int.negSucc 14712, Int.ofNat 66752,
    Int.ofNat 1682, Int.negSucc 58972, Int.ofNat 15675, Int.ofNat 123304, Int.ofNat 13663, Int.negSucc 289623, Int.negSucc 174499, Int.ofNat 471596,
    Int.ofNat 547598, Int.negSucc 363978, Int.negSucc 1465128, Int.ofNat 3162293, Int.negSucc 19929308, Int.ofNat 85723389, Int.negSucc 205503374, Int.ofNat 182277054,
    Int.ofNat 586676145, Int.negSucc 2443040134, Int.ofNat 3783926549, Int.negSucc 1631350280, Int.negSucc 3556164645, Int.ofNat 5647893439, Int.negSucc 126841938, Int.negSucc 7876061048
]
]

private def cd_HH_l3b_c6_fst_p3 : List (List Int) := [
  [
    Int.ofNat 8745158798357, Int.negSucc 9892942886341, Int.negSucc 4114967024016, Int.ofNat 10235062143180, Int.negSucc 6150026129042, Int.ofNat 168403301253, Int.ofNat 1780989358546, Int.negSucc 781310543441,
    Int.negSucc 198405284230, Int.ofNat 300531373875, Int.negSucc 90645767405, Int.negSucc 18998139720, Int.ofNat 25311163441, Int.negSucc 10322666494, Int.ofNat 2538399996, Int.negSucc 419435129,
    Int.ofNat 46327935, Int.negSucc 3002464, Int.ofNat 197629, Int.negSucc 107057, Int.ofNat 51938, Int.ofNat 87250, Int.negSucc 135857, Int.negSucc 178695,
    Int.ofNat 248829, Int.ofNat 74674, Int.negSucc 252688, Int.ofNat 97886, Int.ofNat 128976, Int.negSucc 127871, Int.negSucc 17470, Int.ofNat 74392,
    Int.negSucc 16720, Int.negSucc 69721, Int.negSucc 10315, Int.ofNat 155241, Int.ofNat 141480, Int.negSucc 322218, Int.negSucc 503939, Int.ofNat 437340,
    Int.ofNat 1241869, Int.ofNat 56724, Int.negSucc 1753803, Int.negSucc 4604080, Int.ofNat 7982877, Int.ofNat 12786535, Int.negSucc 173202380, Int.ofNat 851725476,
    Int.negSucc 1998300675, Int.ofNat 1600986527, Int.ofNat 3281603142, Int.negSucc 11515970076, Int.ofNat 15994348915, Int.negSucc 10793158109, Int.negSucc 955933864, Int.ofNat 9976119441
],
  [
    Int.negSucc 14021859313063, Int.ofNat 15633941984817, Int.ofNat 7013039133152, Int.negSucc 16452979943511, Int.ofNat 9425350951042, Int.ofNat 139845174995, Int.negSucc 2909181922089, Int.ofNat 1105650940480,
    Int.ofNat 420519146799, Int.negSucc 490762409270, Int.ofNat 122208826812, Int.ofNat 45997089511, Int.negSucc 45800194062, Int.ofNat 17623015030, Int.negSucc 4202908284, Int.ofNat 679223550,
    Int.negSucc 73570470, Int.ofNat 4931615, Int.negSucc 269840, Int.negSucc 148650, Int.negSucc 81728, Int.ofNat 196652, Int.ofNat 151116, Int.negSucc 355194,
    Int.ofNat 78693, Int.ofNat 166181, Int.negSucc 219086, Int.ofNat 129471, Int.ofNat 135815, Int.negSucc 136137, Int.negSucc 3346, Int.ofNat 28822,
    Int.negSucc 30654, Int.negSucc 34332, Int.negSucc 33683, Int.ofNat 101549, Int.ofNat 202871, Int.negSucc 157639, Int.negSucc 557910, Int.ofNat 107935,
    Int.ofNat 1168311, Int.ofNat 500267, Int.negSucc 1082528, Int.negSucc 7227395, Int.ofNat 19230857, Int.negSucc 30122826, Int.negSucc 93171530, Int.ofNat 888464965,
    Int.negSucc 2589726728, Int.ofNat 3044207529, Int.ofNat 1917733866, Int.negSucc 12444395380, Int.ofNat 20064678646, Int.negSucc 14821264242, Int.negSucc 1899205461, Int.ofNat 16607421359
],
  [
    Int.negSucc 25993201639034, Int.ofNat 29401776690312, Int.ofNat 12236946244143, Int.negSucc 30423527921370, Int.ofNat 18274250655870, Int.negSucc 493442712981, Int.negSucc 5296261496996, Int.ofNat 2320776962280,
    Int.ofNat 591777475004, Int.negSucc 894116683126, Int.ofNat 269460955855, Int.ofNat 56581448389, Int.negSucc 75286885792, Int.ofNat 30695149342, Int.negSucc 7547330141, Int.ofNat 1247471516,
    Int.negSucc 137840568, Int.ofNat 9217543, Int.negSucc 564900, Int.negSucc 188801, Int.negSucc 100167, Int.ofNat 346168, Int.ofNat 314800, Int.negSucc 355343,
    Int.negSucc 172126, Int.ofNat 238634, Int.negSucc 34808, Int.negSucc 63456, Int.ofNat 82392, Int.negSucc 56956, Int.negSucc 32566, Int.ofNat 80525,
    Int.negSucc 3748, Int.negSucc 70524, Int.negSucc 17167, Int.ofNat 128366, Int.ofNat 143814, Int.negSucc 280246, Int.negSucc 514769, Int.ofNat 370334,
    Int.ofNat 1331339, Int.ofNat 197106, Int.negSucc 1412226, Int.negSucc 9845022, Int.ofNat 31665278, Int.negSucc 62475750, Int.negSucc 68089328, Int.ofNat 1126362231,
    Int.negSucc 3617546366, Int.ofNat 4784579531, Int.ofNat 1429431119, Int.negSucc 16148939875, Int.ofNat 28041223455, Int.negSucc 22151852346, Int.negSucc 1066570627, Int.ofNat 22518787331
],
  [
    Int.negSucc 25169205989421, Int.ofNat 28519185369018, Int.ofNat 11759074267504, Int.negSucc 29449938901043, Int.ofNat 17789317669237, Int.negSucc 566613099859, Int.negSucc 5116758740459, Int.ofNat 2279081862277,
    Int.ofNat 550825878616, Int.negSucc 863842709351, Int.ofNat 265929975314, Int.ofNat 51421748134, Int.negSucc 71769963077, Int.ofNat 29489872804, Int.negSucc 7279347954, Int.ofNat 1206517894,
    Int.negSucc 133634872, Int.ofNat 8921356, Int.negSucc 545172, Int.negSucc 146902, Int.negSucc 107237, Int.ofNat 303679, Int.ofNat 318828, Int.negSucc 268523,
    Int.negSucc 230413, Int.ofNat 197855, Int.ofNat 57354, Int.negSucc 107491, Int.ofNat 32482, Int.negSucc 2600, Int.negSucc 42739, Int.ofNat 54904,
    Int.ofNat 21477, Int.negSucc 47679, Int.negSucc 30905, Int.ofNat 73693, Int.ofNat 134889, Int.negSucc 140742, Int.negSucc 414981, Int.ofNat 88677,
    Int.ofNat 929927, Int.ofNat 489046, Int.negSucc 792178, Int.negSucc 5898469, Int.ofNat 13828348, Int.negSucc 17352875, Int.negSucc 97498918, Int.ofNat 743301015,
    Int.negSucc 1979167946, Int.ofNat 1937143987, Int.ofNat 2497462331, Int.negSucc 10787799284, Int.ofNat 15797664124, Int.negSucc 10133338527, Int.negSucc 4150683759, Int.ofNat 16005913763
],
  [
    Int.negSucc 72003263119170, Int.ofNat 81147363335524, Int.ofNat 34438369492740, Int.negSucc 84328955387872, Int.ofNat 50052389892945, Int.negSucc 834250792074, Int.negSucc 14738410917680, Int.ofNat 6236202493819,
    Int.ofNat 1771964680881, Int.negSucc 2487409308946, Int.ofNat 715788129238, Int.ofNat 177132056634, Int.negSucc 215377606054, Int.ofNat 86428127045, Int.negSucc 21079146679, Int.ofNat 3463391720,
    Int.negSucc 380695900, Int.ofNat 25284283, Int.negSucc 1539927, Int.negSucc 249719, Int.negSucc 341769, Int.ofNat 570879, Int.ofNat 902841, Int.negSucc 611560,
    Int.negSucc 626432, Int.ofNat 407101, Int.ofNat 153505, Int.negSucc 110251, Int.ofNat 43496, Int.negSucc 12818, Int.negSucc 8023, Int.ofNat 10918,
    Int.negSucc 22722, Int.negSucc 11244, Int.negSucc 34913, Int.ofNat 16655, Int.ofNat 159850, Int.negSucc 6580, Int.negSucc 417883, Int.negSucc 75709,
    Int.ofNat 966775, Int.ofNat 581769, Int.negSucc 58759, Int.negSucc 15476228, Int.ofNat 62144438, Int.negSucc 177992242, Int.ofNat 166547163, Int.ofNat 1134246211,
    Int.negSucc 5091725916, Int.ofNat 8835263852, Int.negSucc 3085811956, Int.negSucc 17262842300, Int.ofNat 38142978173, Int.negSucc 34114362159, Int.ofNat 59999477, Int.ofNat 35108482295
],
  [
    Int.negSucc 24656425126511, Int.ofNat 27857831669316, Int.ofNat 11665237486814, Int.negSucc 28864040546941, Int.ofNat 17273501888871, Int.negSucc 411843044251, Int.negSucc 5030259367412, Int.ofNat 2180655035850,
    Int.ofNat 575224621538, Int.negSucc 848954845863, Int.ofNat 252179904482, Int.ofNat 55892135821, Int.negSucc 72151173405, Int.ofNat 29266719572, Int.negSucc 7177399384, Int.ofNat 1183904988,
    Int.negSucc 130578108, Int.ofNat 8617413, Int.negSucc 528302, Int.ofNat 25686, Int.negSucc 136861, Int.ofNat 78629, Int.ofNat 339114, Int.ofNat 3421,
    Int.negSucc 372394, Int.ofNat 37695, Int.ofNat 274251, Int.negSucc 129976, Int.negSucc 107136, Int.ofNat 121326, Int.negSucc 7464, Int.negSucc 63929,
    Int.ofNat 32712, Int.ofNat 57790, Int.negSucc 24607, Int.negSucc 134994, Int.negSucc 22981, Int.ofNat 324435, Int.ofNat 221412, Int.negSucc 589480,
    Int.negSucc 774833, Int.ofNat 543575, Int.ofNat 1568696, Int.ofNat 2473003, Int.negSucc 7981691, Int.negSucc 625395, Int.ofNat 88042119, Int.negSucc 530200346,
    Int.ofNat 1474082634, Int.negSucc 1745845081, Int.negSucc 977702682, Int.ofNat 6824339620, Int.negSucc 11458486864, Int.ofNat 10113875228, Int.negSucc 3619306699, Int.negSucc 2210640836
],
  [
    Int.negSucc 36258860812819, Int.ofNat 41130412121185, Int.ofNat 16857309590489, Int.negSucc 42417269865686, Int.ofNat 25714274526230, Int.negSucc 898055590228, Int.negSucc 7360532604782, Int.ofNat 3312602269385,
    Int.ofNat 773094920075, Int.negSucc 1242685722448, Int.ofNat 387718184348, Int.ofNat 70977401931, Int.negSucc 102350901264, Int.ofNat 42269300475, Int.negSucc 10459981659, Int.ofNat 1736661855,
    Int.negSucc 192631981, Int.ofNat 12774457, Int.negSucc 824843, Int.negSucc 63036, Int.negSucc 130114, Int.ofNat 265668, Int.ofNat 473902, Int.negSucc 98390,
    Int.negSucc 527707, Int.ofNat 155271, Int.ofNat 319164, Int.negSucc 252475, Int.negSucc 89794, Int.ofNat 118581, Int.negSucc 10146, Int.ofNat 26426,
    Int.ofNat 10857, Int.negSucc 11382, Int.ofNat 28513, Int.negSucc 28203, Int.negSucc 114382, Int.negSucc 27217, Int.ofNat 209810, Int.ofNat 199752,
    Int.negSucc 113714, Int.negSucc 480125, Int.ofNat 319725, Int.negSucc 6711399, Int.ofNat 38166126, Int.negSucc 125703875, Int.ofNat 214517080, Int.ofNat 261541438,
    Int.negSucc 2348474180, Int.ofNat 5354202880, Int.negSucc 4529409562, Int.negSucc 4659274260, Int.ofNat 17124844048, Int.negSucc 18978201647, Int.ofNat 4368826048, Int.ofNat 13292391421
],
  [
    Int.ofNat 15435197305452, Int.negSucc 17464739550341, Int.negSucc 7256778554970, Int.ofNat 18065476826023, Int.negSucc 10862076444732, Int.ofNat 302188910503, Int.ofNat 3144435840069, Int.negSucc 1381786636089,
    Int.negSucc 349225173809, Int.ofNat 531001665891, Int.negSucc 160690159198, Int.negSucc 33193424089, Int.ofNat 44576548807, Int.negSucc 18201265617, Int.ofNat 4478689988, Int.negSucc 740778728,
    Int.ofNat 81905136, Int.negSucc 5536768, Int.ofNat 351381, Int.ofNat 224939, Int.ofNat 20842, Int.negSucc 338942, Int.negSucc 157106, Int.ofNat 396551,
    Int.negSucc 16324, Int.negSucc 247550, Int.ofNat 206526, Int.negSucc 6959, Int.negSucc 158447, Int.ofNat 143443, Int.ofNat 15175, Int.negSucc 136880,
    Int.ofNat 44196, Int.ofNat 118393, Int.negSucc 21551, Int.negSucc 233998, Int.negSucc 111074, Int.ofNat 570971, Int.ofNat 599663, Int.negSucc 988049,
    Int.negSucc 1920732, Int.ofNat 576075, Int.ofNat 2642429, Int.ofNat 14933953, Int.negSucc 56966466, Int.ofNat 123802627, Int.ofNat 30541013, Int.negSucc 1675575807,
    Int.ofNat 5991354657, Int.negSucc 8986864837, Int.ofNat 333768971, Int.ofNat 23637993820, Int.negSucc 45771745960, Int.ofNat 40366597778, Int.negSucc 5372019428, Int.negSucc 29135748935
]
]

private def cd_HH_l3b_c6_fst_p4 : List (List Int) := [
  [
    Int.negSucc 11175412612300, Int.ofNat 12532006514958, Int.ofNat 5458924153997, Int.negSucc 13099870379092, Int.ofNat 7648934302926, Int.negSucc 17208451641, Int.negSucc 2301974213748, Int.ofNat 927478720234,
    Int.ofNat 303046666295, Int.negSucc 388423550965, Int.ofNat 104709778813, Int.ofNat 31765624774, Int.negSucc 34861171372, Int.ofNat 13708447894, Int.negSucc 3307812310, Int.ofNat 539157782,
    Int.negSucc 58842708, Int.ofNat 3854137, Int.negSucc 266137, Int.ofNat 38880, Int.negSucc 28406, Int.negSucc 21200, Int.ofNat 133968, Int.ofNat 33639,
    Int.negSucc 158302, Int.negSucc 3499, Int.ofNat 84923, Int.negSucc 15638, Int.negSucc 39319, Int.ofNat 23663, Int.ofNat 56403, Int.negSucc 22303,
    Int.negSucc 52234, Int.ofNat 26199, Int.ofNat 64832, Int.negSucc 51463, Int.negSucc 201505, Int.ofNat 12104, Int.ofNat 464741, Int.ofNat 301990,
    Int.negSucc 602989, Int.negSucc 1117186, Int.ofNat 559904, Int.negSucc 5021474, Int.ofNat 42498890, Int.negSucc 155009890, Int.ofNat 342789219, Int.negSucc 86991116,
    Int.negSucc 2057729188, Int.ofNat 6358952354, Int.negSucc 8164273249, Int.ofNat 686119971, Int.ofNat 13824180816, Int.negSucc 21090885039, Int.ofNat 11550796741, Int.ofNat 4145107289
],
  [
    Int.ofNat 90312366997289, Int.negSucc 101788953597187, Int.negSucc 43182377329915, Int.ofNat 105771456063677, Int.negSucc 62793823771215, Int.ofNat 1058770809974, Int.ofNat 18485205357662, Int.negSucc 7826824200220,
    Int.negSucc 2219574042237, Int.ofNat 3119936801999, Int.negSucc 898682183789, Int.negSucc 221638585012, Int.ofNat 269971484729, Int.negSucc 108370512719, Int.ofNat 26435058954, Int.negSucc 4344019877,
    Int.ofNat 477557691, Int.negSucc 31772129, Int.ofNat 1956517, Int.ofNat 419813, Int.ofNat 379498, Int.negSucc 841239, Int.negSucc 1099378, Int.ofNat 937013,
    Int.ofNat 677031, Int.negSucc 612212, Int.negSucc 11205, Int.ofNat 98476, Int.negSucc 161032, Int.ofNat 125832, Int.negSucc 5001, Int.negSucc 108243,
    Int.ofNat 82713, Int.ofNat 93363, Int.negSucc 6529, Int.negSucc 182634, Int.negSucc 176937, Int.ofNat 452192, Int.ofNat 728172, Int.negSucc 820662,
    Int.negSucc 2286309, Int.ofNat 296570, Int.ofNat 1935444, Int.ofNat 29850145, Int.negSucc 126425054, Int.ofNat 344251571, Int.negSucc 285417680, Int.negSucc 2466324256,
    Int.ofNat 10842547884, Int.negSucc 18822279696, Int.ofNat 6754121002, Int.ofNat 36287434297, Int.negSucc 81266691891, Int.ofNat 75778890204, Int.negSucc 9054067353, Int.negSucc 60926852037
],
  [
    Int.ofNat 15665059955405, Int.negSucc 17705390440147, Int.negSucc 7399516113390, Int.ofNat 18336658235024, Int.negSucc 10986526789085, Int.ofNat 273726536529, Int.ofNat 3193721018293, Int.negSucc 1389420126912,
    Int.negSucc 362333393776, Int.ofNat 538856318529, Int.negSucc 160743370062, Int.negSucc 35108337994, Int.ofNat 45699273967, Int.negSucc 18564551237, Int.ofNat 4556335447, Int.negSucc 751925629,
    Int.ofNat 82968000, Int.negSucc 5456280, Int.ofNat 296551, Int.negSucc 65799, Int.ofNat 145391, Int.ofNat 2417, Int.negSucc 246089, Int.negSucc 70872,
    Int.ofNat 285681, Int.ofNat 27620, Int.negSucc 284731, Int.ofNat 104164, Int.ofNat 129938, Int.negSucc 151202, Int.ofNat 46643, Int.ofNat 112630,
    Int.negSucc 91241, Int.negSucc 92287, Int.ofNat 98437, Int.ofNat 197252, Int.negSucc 134301, Int.negSucc 589339, Int.negSucc 21363, Int.ofNat 1350673,
    Int.ofNat 1007558, Int.negSucc 1908310, Int.negSucc 2311857, Int.negSucc 11946545, Int.ofNat 64564765, Int.negSucc 172394398, Int.ofNat 180559420, Int.ofNat 1094369863,
    Int.negSucc 5458595952, Int.ofNat 10464216964, Int.negSucc 5998801416, Int.negSucc 15143425405, Int.ofNat 40355580045, Int.negSucc 43388608694, Int.ofNat 16296083635, Int.ofNat 15202419568
],
  [
    Int.ofNat 57290378776567, Int.negSucc 64878519611964, Int.negSucc 26833672881696, Int.ofNat 67041199680184, Int.negSucc 40421384887864, Int.ofNat 1222894688526, Int.ofNat 11655700172339, Int.negSucc 5163758935124,
    Int.negSucc 1270540133466, Int.ofNat 1967815585074, Int.negSucc 601586461925, Int.negSucc 119563930938, Int.ofNat 164210364605, Int.negSucc 67299275340, Int.ofNat 16590526401, Int.negSucc 2747104092,
    Int.ofNat 304005347, Int.negSucc 20192197, Int.ofNat 1320054, Int.ofNat 181862, Int.ofNat 166148, Int.negSucc 491244, Int.negSucc 710729, Int.ofNat 321321,
    Int.ofNat 692693, Int.negSucc 323427, Int.negSucc 289445, Int.ofNat 297356, Int.ofNat 30135, Int.negSucc 59747, Int.negSucc 23319, Int.negSucc 107812,
    Int.ofNat 58289, Int.ofNat 74052, Int.negSucc 103164, Int.negSucc 87262, Int.ofNat 230650, Int.ofNat 419636, Int.negSucc 232573, Int.negSucc 1171549,
    Int.negSucc 650604, Int.ofNat 1905666, Int.ofNat 1010283, Int.ofNat 21233353, Int.negSucc 114319904, Int.ofNat 346048299, Int.negSucc 494753756, Int.negSucc 1324264903,
    Int.ofNat 8227901049, Int.negSucc 17041049256, Int.ofNat 11902748691, Int.ofNat 20168488985, Int.negSucc 60427916972, Int.ofNat 64968920817, Int.negSucc 18158636983, Int.negSucc 36770641017
],
  [
    Int.negSucc 8496314973471, Int.ofNat 9652479052587, Int.ofNat 3923970648533, Int.negSucc 9937802936417, Int.ofNat 6053579059818, Int.negSucc 235203952390, Int.negSucc 1722963558284, Int.ofNat 785983411560,
    Int.ofNat 175226955661, Int.negSucc 291258976265, Int.ofNat 92626933213, Int.ofNat 15558179417, Int.negSucc 23637041210, Int.ofNat 9835179651, Int.negSucc 2442721067, Int.ofNat 406821832,
    Int.negSucc 45249229, Int.ofNat 3099192, Int.negSucc 252754, Int.negSucc 211545, Int.ofNat 77275, Int.ofNat 291888, Int.ofNat 43363, Int.negSucc 330131,
    Int.ofNat 73430, Int.ofNat 226054, Int.negSucc 268759, Int.ofNat 12219, Int.ofNat 179974, Int.negSucc 183742, Int.ofNat 40747, Int.ofNat 194554,
    Int.negSucc 117525, Int.negSucc 158236, Int.ofNat 127074, Int.ofNat 309057, Int.negSucc 134779, Int.negSucc 909026, Int.negSucc 227916, Int.ofNat 1993505,
    Int.ofNat 1963411, Int.negSucc 2509534, Int.negSucc 3573940, Int.negSucc 23360916, Int.ofNat 115312898, Int.negSucc 305948341, Int.ofNat 282893777, Int.ofNat 2113341992,
    Int.negSucc 9896973228, Int.ofNat 18171422489, Int.negSucc 8786779453, Int.negSucc 29954365442, Int.ofNat 73742908134, Int.negSucc 75234668674, Int.ofNat 22087691266, Int.ofNat 37010717121
],
  [
    Int.ofNat 5301707126882, Int.negSucc 5943127164745, Int.negSucc 2593836144181, Int.ofNat 6215397251609, Int.negSucc 3624624122250, Int.ofNat 3835465428, Int.ofNat 1093047176715, Int.negSucc 438685025933,
    Int.negSucc 144935833142, Int.ofNat 184545112641, Int.negSucc 49541161315, Int.negSucc 15194845905, Int.ofNat 16584491223, Int.negSucc 6513301755, Int.ofNat 1570282433, Int.negSucc 255720118,
    Int.ofNat 27880942, Int.negSucc 1760809, Int.ofNat 197399, Int.negSucc 111409, Int.negSucc 62539, Int.ofNat 130397, Int.negSucc 45117, Int.negSucc 209502,
    Int.ofNat 192897, Int.ofNat 75377, Int.negSucc 134328, Int.ofNat 54534, Int.ofNat 79311, Int.negSucc 43077, Int.negSucc 121714, Int.negSucc 3470,
    Int.ofNat 118519, Int.negSucc 16956, Int.negSucc 179947, Int.ofNat 45684, Int.ofNat 527341, Int.ofNat 189975, Int.negSucc 1097035, Int.negSucc 1144240,
    Int.ofNat 1166429, Int.ofNat 3163224, Int.negSucc 402709, Int.ofNat 10987959, Int.negSucc 96541866, Int.ofNat 341576858, Int.negSucc 738476533, Int.ofNat 70089040,
    Int.ofNat 4968022285, Int.negSucc 14742863225, Int.ofNat 18251893204, Int.negSucc 118802765, Int.negSucc 33836728771, Int.ofNat 50744308695, Int.negSucc 29205573880, Int.negSucc 6326474577
],
  [
    Int.negSucc 83618222034440, Int.ofNat 94276607144007, Int.ofNat 39922707138591, Int.negSucc 97925762219808, Int.ofNat 58201394848760, Int.negSucc 1038143153349, Int.negSucc 17107893381489, Int.ofNat 7267686724916,
    Int.ofNat 2040683635948, Int.negSucc 2887603338497, Int.ofNat 835444890844, Int.ofNat 202978330561, Int.negSucc 249215295026, Int.ofNat 100185174118, Int.negSucc 24456618190, Int.ofNat 4021034360,
    Int.negSucc 442251055, Int.ofNat 29369934, Int.negSucc 1868996, Int.negSucc 307042, Int.negSucc 292405, Int.ofNat 681462, Int.ofNat 1008407, Int.negSucc 689894,
    Int.negSucc 746159, Int.ofNat 501258, Int.ofNat 119543, Int.negSucc 153171, Int.ofNat 84901, Int.negSucc 71626, Int.ofNat 72980, Int.ofNat 108676,
    Int.negSucc 140050, Int.negSucc 80008, Int.ofNat 119322, Int.ofNat 140891, Int.negSucc 177835, Int.negSucc 544251, Int.ofNat 34831, Int.ofNat 1482636,
    Int.ofNat 1339619, Int.negSucc 2262020, Int.negSucc 1555865, Int.negSucc 33324162, Int.ofNat 171790024, Int.negSucc 514740504, Int.ofNat 701102491, Int.ofNat 2171811497,
    Int.negSucc 12732247150, Int.ofNat 25796596519, Int.negSucc 17076983338, Int.negSucc 32520508325, Int.ofNat 93425701520, Int.negSucc 98770049346, Int.ofNat 25964272090, Int.ofNat 58234612128
],
  [
    Int.negSucc 36856941526510, Int.ofNat 41591795470589, Int.ofNat 17529425732880, Int.negSucc 43155561007538, Int.ofNat 25724065834383, Int.negSucc 525190695841, Int.negSucc 7530654875070, Int.ofNat 3226937917412,
    Int.ofNat 882349780734, Int.negSucc 1270778165692, Int.ofNat 371724216364, Int.ofNat 87024959711, Int.negSucc 109015292521, Int.ofNat 43986745925, Int.negSucc 10758632509, Int.ofNat 1771313285,
    Int.negSucc 195055310, Int.ofNat 12966234, Int.negSucc 705302, Int.negSucc 110277, Int.negSucc 286311, Int.ofNat 294157, Int.ofNat 514780, Int.negSucc 306292,
    Int.negSucc 348153, Int.ofNat 178988, Int.ofNat 202226, Int.negSucc 88743, Int.negSucc 38237, Int.ofNat 88643, Int.negSucc 114038, Int.negSucc 89624,
    Int.ofNat 136153, Int.ofNat 60358, Int.negSucc 202523, Int.negSucc 124975, Int.ofNat 491951, Int.ofNat 589730, Int.negSucc 812700, Int.negSucc 1817664,
    Int.ofNat 268942, Int.ofNat 3691106, Int.ofNat 1598491, Int.ofNat 10387651, Int.negSucc 87007956, Int.ofNat 278665799, Int.negSucc 531094973, Int.negSucc 405380556,
    Int.ofNat 5473662778, Int.negSucc 14021925496, Int.ofNat 14755833115, Int.ofNat 5532503549, Int.negSucc 38522267662, Int.ofNat 52792158463, Int.negSucc 30877886928, Int.negSucc 2673668431
]
]

private def cd_HH_l3b_c6_fst_p5 : List (List Int) := [
  [
    Int.negSucc 22899055621496, Int.ofNat 26114027646027, Int.ofNat 10394746149566, Int.negSucc 26763384414540, Int.ofNat 16503784302835, Int.negSucc 814763327833, Int.negSucc 4616941549791, Int.ofNat 2181390211716,
    Int.ofNat 426537040457, Int.negSucc 779780342535, Int.ofNat 259047625057, Int.ofNat 35364259657, Int.negSucc 61470188142, Int.ofNat 26044721311, Int.negSucc 6525299383, Int.ofNat 1092732557,
    Int.negSucc 122089748, Int.ofNat 7987163, Int.negSucc 620812, Int.ofNat 146378, Int.ofNat 9624, Int.negSucc 36019, Int.ofNat 301482, Int.ofNat 346956,
    Int.negSucc 630068, Int.negSucc 56521, Int.ofNat 516004, Int.negSucc 337093, Int.negSucc 231372, Int.ofNat 224294, Int.ofNat 95538, Int.ofNat 6009,
    Int.negSucc 69011, Int.ofNat 27266, Int.ofNat 197370, Int.negSucc 128255, Int.negSucc 674088, Int.negSucc 79101, Int.ofNat 1470091, Int.ofNat 1056046,
    Int.negSucc 1864718, Int.negSucc 3391008, Int.ofNat 1308069, Int.negSucc 9503357, Int.ofNat 97674988, Int.negSucc 363992371, Int.ofNat 850169365, Int.negSucc 459954195,
    Int.negSucc 4236583436, Int.ofNat 14474380166, Int.negSucc 20155668843, Int.ofNat 4940977448, Int.ofNat 28092911433, Int.negSucc 47319493841, Int.ofNat 29273087870, Int.ofNat 4274292580
],
  [
    Int.ofNat 2596122787358, Int.negSucc 3042326552640, Int.negSucc 1030239110103, Int.ofNat 3019928098033, Int.negSucc 2027102659476, Int.ofNat 237994276380, Int.ofNat 505445924909, Int.negSucc 300196240549,
    Int.negSucc 12166488879, Int.ofNat 85683841687, Int.negSucc 37860191286, Int.ofNat 1607758753, Int.ofNat 5093188528, Int.negSucc 2568501415, Int.ofNat 692303275, Int.negSucc 121651440,
    Int.ofNat 14130788, Int.negSucc 917990, Int.ofNat 142851, Int.negSucc 17103, Int.negSucc 90469, Int.negSucc 4024, Int.negSucc 6916, Int.negSucc 98454,
    Int.ofNat 128654, Int.negSucc 4665, Int.negSucc 61775, Int.ofNat 96345, Int.ofNat 22436, Int.negSucc 6646, Int.negSucc 74172, Int.negSucc 78520,
    Int.ofNat 92047, Int.ofNat 49257, Int.negSucc 156105, Int.negSucc 71201, Int.ofNat 399327, Int.ofNat 427840, Int.negSucc 660078, Int.negSucc 1384757,
    Int.ofNat 174958, Int.ofNat 2825803, Int.ofNat 922048, Int.ofNat 12764597, Int.negSucc 89920697, Int.ofNat 288426301, Int.negSucc 519580940, Int.negSucc 542397962,
    Int.ofNat 5725719007, Int.negSucc 13902242658, Int.ofNat 13422397741, Int.ofNat 8220862713, Int.negSucc 40851120328, Int.ofNat 51669922563, Int.negSucc 24367106245, Int.negSucc 13084761010
],
  [
    Int.ofNat 41851054962236, Int.negSucc 47294374759262, Int.negSucc 19783683879391, Int.ofNat 48992229374369, Int.negSucc 29337547839058, Int.ofNat 714522576279, Int.ofNat 8537486632223, Int.negSucc 3707730175253,
    Int.negSucc 972708525144, Int.ofNat 1441175581038, Int.negSucc 429244460513, Int.negSucc 94165267292, Int.ofNat 122243217904, Int.negSucc 49631878255, Int.ofNat 12178032682, Int.negSucc 2009950376,
    Int.ofNat 221819193, Int.negSucc 14924845, Int.ofNat 837496, Int.ofNat 451954, Int.ofNat 227510, Int.negSucc 732846, Int.negSucc 509212, Int.ofNat 874718,
    Int.ofNat 75119, Int.negSucc 508193, Int.ofNat 267610, Int.ofNat 1883, Int.negSucc 256775, Int.ofNat 190207, Int.ofNat 142275, Int.negSucc 148190,
    Int.negSucc 64314, Int.ofNat 147927, Int.ofNat 168819, Int.negSucc 298109, Int.negSucc 699059, Int.ofNat 419824, Int.ofNat 1880531, Int.ofNat 112819,
    Int.negSucc 3571053, Int.negSucc 2747895, Int.ofNat 3202889, Int.ofNat 11336783, Int.ofNat 9338064, Int.negSucc 132432469, Int.ofNat 691519250, Int.negSucc 2306622188,
    Int.ofNat 3526942754, Int.ofNat 1413421003, Int.negSucc 16398961638, Int.ofNat 32235105096, Int.negSucc 30718119759, Int.ofNat 6615178642, Int.ofNat 23230858561, Int.negSucc 39198788966
],
  [
    Int.ofNat 76095391627376, Int.negSucc 85770358005115, Int.negSucc 36375014815402, Int.ofNat 89119012930478, Int.negSucc 52918236614910, Int.ofNat 902389107952, Int.ofNat 15572687240749, Int.negSucc 6597668652092,
    Int.negSucc 1867391213518, Int.ofNat 2628070363722, Int.negSucc 757477180199, Int.negSucc 186470891432, Int.ofNat 227367473791, Int.negSucc 91287855654, Int.ofNat 22270239143, Int.negSucc 3659555528,
    Int.ofNat 402293357, Int.negSucc 26568429, Int.ofNat 1659160, Int.ofNat 1001, Int.ofNat 364027, Int.negSucc 288873, Int.negSucc 991174, Int.ofNat 174309,
    Int.ofNat 965565, Int.negSucc 194599, Int.negSucc 561762, Int.ofNat 242525, Int.ofNat 190923, Int.negSucc 202706, Int.negSucc 56304, Int.ofNat 123745,
    Int.ofNat 23850, Int.negSucc 117966, Int.negSucc 27661, Int.ofNat 263190, Int.ofNat 217859, Int.negSucc 513131, Int.negSucc 746730, Int.ofNat 573254,
    Int.ofNat 1570891, Int.ofNat 301126, Int.negSucc 3061905, Int.ofNat 7739792, Int.negSucc 61024093, Int.ofNat 251066598, Int.negSucc 608113476, Int.ofNat 517971536,
    Int.ofNat 2025277477, Int.negSucc 8135336041, Int.ofNat 12475495778, Int.negSucc 5225323074, Int.negSucc 12589887391, Int.ofNat 22047508557, Int.negSucc 8498337210, Int.negSucc 13918757287
],
  [
    Int.ofNat 29515475522851, Int.negSucc 33433896623842, Int.negSucc 13807877880492, Int.ofNat 34537189237848, Int.negSucc 20842036566738, Int.ofNat 646526886457, Int.ofNat 6002572083954, Int.negSucc 2666138066874,
    Int.negSucc 650410859526, Int.ofNat 1013363809695, Int.negSucc 310814815886, Int.negSucc 60989872570, Int.ofNat 84393582472, Int.negSucc 34629429194, Int.ofNat 8542063679, Int.negSucc 1415043620,
    Int.ofNat 156655403, Int.negSucc 10415641, Int.ofNat 657406, Int.ofNat 103222, Int.ofNat 113458, Int.negSucc 269386, Int.negSucc 377024, Int.ofNat 190090,
    Int.ofNat 345706, Int.negSucc 171712, Int.negSucc 156478, Int.ofNat 152193, Int.ofNat 17174, Int.negSucc 41807, Int.ofNat 18162, Int.negSucc 38491,
    Int.negSucc 6034, Int.ofNat 28205, Int.negSucc 3863, Int.negSucc 26460, Int.negSucc 3938, Int.ofNat 95522, Int.ofNat 92093, Int.negSucc 186676,
    Int.negSucc 415888, Int.ofNat 90449, Int.ofNat 278625, Int.ofNat 6872042, Int.negSucc 29779571, Int.ofNat 83638968, Int.negSucc 80012945, Int.negSucc 528559870,
    Int.ofNat 2418420039, Int.negSucc 4260796790, Int.ofNat 1614490253, Int.ofNat 8067765773, Int.negSucc 18239036136, Int.ofNat 16842216079, Int.negSucc 1269315478, Int.negSucc 15066876531
],
  [
    Int.negSucc 42516425545852, Int.ofNat 47889686538644, Int.ofNat 20383103259931, Int.negSucc 49800221014173, Int.ofNat 29505162421139, Int.negSucc 444480465406, Int.negSucc 8710157280892, Int.ofNat 3665765690996,
    Int.ofNat 1058531911416, Int.negSucc 1470280189689, Int.ofNat 420236953050, Int.ofNat 106311652973, Int.negSucc 127764321268, Int.ofNat 51156154634, Int.negSucc 12462296780, Int.ofNat 2046152313,
    Int.negSucc 224780215, Int.ofNat 15070088, Int.negSucc 927412, Int.negSucc 413782, Int.negSucc 133961, Int.ofNat 645809, Int.ofNat 468000, Int.negSucc 819745,
    Int.negSucc 66414, Int.ofNat 487145, Int.negSucc 360163, Int.ofNat 66356, Int.ofNat 287600, Int.negSucc 267813, Int.negSucc 7363, Int.ofNat 195017,
    Int.negSucc 95390, Int.negSucc 172595, Int.ofNat 22004, Int.ofNat 360557, Int.ofNat 235169, Int.negSucc 853235, Int.negSucc 1061385, Int.ofNat 1457188,
    Int.ofNat 3227939, Int.negSucc 702962, Int.negSucc 4020610, Int.negSucc 27894273, Int.ofNat 108502559, Int.negSucc 252818540, Int.ofNat 24991343, Int.ofNat 2904471244,
    Int.negSucc 10857021558, Int.ofNat 16885547015, Int.negSucc 2063740047, Int.negSucc 41256505033, Int.ofNat 82463282132, Int.negSucc 73605088810, Int.ofNat 9320883721, Int.ofNat 55021282874
],
  [
    Int.negSucc 34390790775564, Int.ofNat 38813801576823, Int.ofNat 16347456466749, Int.negSucc 40267026880268, Int.ofNat 24012313356594, Int.negSucc 498990445044, Int.negSucc 7025583194822, Int.ofNat 3014216072218,
    Int.ofNat 821076582480, Int.negSucc 1185549942083, Int.ofNat 347352979688, Int.ofNat 80864292501, Int.negSucc 101607393428, Int.ofNat 41020183767, Int.negSucc 10035801088, Int.ofNat 1652599868,
    Int.negSucc 182009321, Int.ofNat 12074498, Int.negSucc 669800, Int.negSucc 61778, Int.negSucc 259108, Int.ofNat 225134, Int.ofNat 483057, Int.negSucc 207839,
    Int.negSucc 375438, Int.ofNat 131233, Int.ofNat 248493, Int.negSucc 105206, Int.negSucc 71173, Int.ofNat 113047, Int.negSucc 89229, Int.negSucc 97689,
    Int.ofNat 117811, Int.ofNat 71866, Int.negSucc 165520, Int.negSucc 152117, Int.ofNat 366911, Int.ofNat 590679, Int.negSucc 523848, Int.negSucc 1647941,
    Int.negSucc 150568, Int.ofNat 3056889, Int.ofNat 1875533, Int.ofNat 9835688, Int.negSucc 73827124, Int.ofNat 224759878, Int.negSucc 384358582, Int.negSucc 586231645,
    Int.ofNat 5094769322, Int.negSucc 12013087277, Int.ofNat 11180053199, Int.ofNat 7941349877, Int.negSucc 36426512845, Int.ofNat 46708020933, Int.negSucc 25339722430, Int.negSucc 4821487426
],
  [
    Int.negSucc 59906316873407, Int.ofNat 67889700459105, Int.ofNat 27970442849388, Int.negSucc 70093778933591, Int.ofNat 42360162814275, Int.negSucc 1365704324742, Int.negSucc 12177095621797, Int.ofNat 5431083522177,
    Int.ofNat 1306926806319, Int.negSucc 2056012324260, Int.ofNat 634107995918, Int.ofNat 121675341880, Int.negSucc 170589608077, Int.ofNat 70142977319, Int.negSucc 17319717345, Int.ofNat 2871188901,
    Int.negSucc 318055397, Int.ofNat 21115008, Int.negSucc 1421319, Int.negSucc 177517, Int.negSucc 125307, Int.ofNat 504118, Int.ofNat 730510, Int.negSucc 280481,
    Int.negSucc 771619, Int.ofNat 333139, Int.ofNat 325719, Int.negSucc 350819, Int.negSucc 41572, Int.ofNat 63855, Int.ofNat 60966, Int.ofNat 148932,
    Int.negSucc 105639, Int.negSucc 99962, Int.ofNat 183008, Int.ofNat 124434, Int.negSucc 433954, Int.negSucc 641012, Int.ofNat 565536, Int.ofNat 1884918,
    Int.ofNat 578074, Int.negSucc 3351847, Int.negSucc 1488936, Int.negSucc 28068770, Int.ofNat 161655282, Int.negSucc 497449972, Int.ofNat 764647348, Int.ofNat 1623815734,
    Int.negSucc 11262891104, Int.ofNat 24345017887, Int.negSucc 18853869212, Int.negSucc 24710777653, Int.ofNat 82117995625, Int.negSucc 92145957471, Int.ofNat 30689437062, Int.ofNat 44121183158
]
]

private def cd_HH_l3b_c6_fst_p6 : List (List Int) := [
  [
    Int.negSucc 26182525131181, Int.ofNat 29334546113150, Int.ofNat 12836627855432, Int.negSucc 30694564901779, Int.ofNat 17870069042041, Int.ofNat 4724792211, Int.negSucc 5397078081711, Int.ofNat 2155592669107,
    Int.ofNat 720860351307, Int.negSucc 910134847205, Int.ofNat 242241791459, Int.ofNat 76321271261, Int.negSucc 82292485751, Int.ofNat 32241705411, Int.negSucc 7765336223, Int.ofNat 1263926806,
    Int.negSucc 137777499, Int.ofNat 9081142, Int.negSucc 429929, Int.ofNat 51581, Int.negSucc 307000, Int.ofNat 16677, Int.ofNat 402354, Int.negSucc 88890,
    Int.negSucc 270606, Int.negSucc 3011, Int.ofNat 258409, Int.ofNat 17354, Int.negSucc 117669, Int.ofNat 146423, Int.negSucc 92873, Int.negSucc 228569,
    Int.ofNat 158810, Int.ofNat 173554, Int.negSucc 246575, Int.negSucc 320275, Int.ofNat 498616, Int.ofNat 1127260, Int.negSucc 498031, Int.negSucc 2846008,
    Int.negSucc 1136497, Int.ofNat 4624163, Int.ofNat 3845402, Int.ofNat 22486715, Int.negSucc 137991574, Int.ofNat 396138286, Int.negSucc 551144395, Int.negSucc 1718075174,
    Int.ofNat 10496754190, Int.negSucc 22018021571, Int.ofNat 16156112203, Int.ofNat 24166346383, Int.negSucc 76796421296, Int.ofNat 88081852680, Int.negSucc 37581259299, Int.negSucc 25129261579
],
  [
    Int.ofNat 59084517563657, Int.negSucc 66581798953894, Int.negSucc 28270611226149, Int.ofNat 69199632054738, Int.negSucc 41060231556926, Int.ofNat 673868594245, Int.ofNat 12095110790277, Int.negSucc 5113279068011,
    Int.negSucc 1456621718915, Int.ofNat 2041184581643, Int.negSucc 586657070745, Int.negSucc 145792427392, Int.ofNat 176879259100, Int.negSucc 70950609421, Int.ofNat 17301333085, Int.negSucc 2842560527,
    Int.ofNat 312457102, Int.negSucc 20942313, Int.ofNat 1127301, Int.ofNat 502494, Int.ofNat 406165, Int.negSucc 838866, Int.negSucc 751335, Int.ofNat 1081843,
    Int.ofNat 151065, Int.negSucc 584678, Int.ofNat 249621, Int.negSucc 58770, Int.negSucc 266102, Int.ofNat 181990, Int.ofNat 199650, Int.negSucc 58220,
    Int.negSucc 137132, Int.ofNat 86726, Int.ofNat 312691, Int.negSucc 201071, Int.negSucc 1061886, Int.negSucc 40512, Int.ofNat 2450257, Int.ofNat 1467198,
    Int.negSucc 3666955, Int.negSucc 5369629, Int.ofNat 1966523, Int.ofNat 3023589, Int.ofNat 73852651, Int.negSucc 334998337, Int.ofNat 1057688147, Int.negSucc 1909039307,
    Int.negSucc 659688389, Int.ofNat 11651678511, Int.negSucc 26436518549, Int.ofNat 26536519062, Int.negSucc 830842740, Int.negSucc 32353691470, Int.ofNat 44091802508, Int.negSucc 34112020921
],
  [
    Int.ofNat 92148465820756, Int.negSucc 103912672366222, Int.negSucc 43961344832926, Int.ofNat 107911364068875, Int.negSucc 64173949207138, Int.ofNat 1178323324715, Int.ofNat 18847659002243, Int.negSucc 8020783369244,
    Int.negSucc 2240132649388, Int.ofNat 3181028270018, Int.negSucc 922350588979, Int.negSucc 222477344247, Int.ofNat 274223555133, Int.negSucc 110319047997, Int.ofNat 26940331026, Int.negSucc 4430276500,
    Int.ofNat 487335491, Int.negSucc 32182330, Int.ofNat 2077876, Int.ofNat 12607, Int.ofNat 352942, Int.negSucc 365139, Int.negSucc 1168545, Int.ofNat 184076,
    Int.ofNat 1195922, Int.negSucc 257048, Int.negSucc 645069, Int.ofNat 325569, Int.ofNat 208750, Int.negSucc 205683, Int.negSucc 134680, Int.ofNat 69535,
    Int.ofNat 120321, Int.negSucc 87203, Int.negSucc 166501, Int.ofNat 220316, Int.ofNat 570507, Int.negSucc 179262, Int.negSucc 1348594, Int.negSucc 604948,
    Int.ofNat 1748940, Int.ofNat 2805490, Int.negSucc 2499141, Int.ofNat 21882466, Int.negSucc 155670844, Int.ofNat 557400347, Int.negSucc 1156699841, Int.negSucc 60107951,
    Int.ofNat 8023264572, Int.negSucc 22596471287, Int.ofNat 26259033988, Int.ofNat 3726004758, Int.negSucc 55366408658, Int.ofNat 75170410763, Int.negSucc 31654160303, Int.negSucc 30959523747
],
  [
    Int.negSucc 1213609193115, Int.ofNat 1084633698482, Int.ofNat 1095134946953, Int.negSucc 1473236860190, Int.ofNat 303368863994, Int.ofNat 493660683513, Int.negSucc 314149197447, Int.negSucc 77493834934,
    Int.ofNat 156628315280, Int.negSucc 52702345560, Int.negSucc 16743566345, Int.ofNat 22286083261, Int.negSucc 10105045545, Int.ofNat 2786339871, Int.negSucc 519453261, Int.ofNat 66168715,
    Int.negSucc 5421124, Int.ofNat 336820, Int.negSucc 46777, Int.negSucc 17163, Int.ofNat 34706, Int.negSucc 40512, Int.negSucc 32236, Int.negSucc 105457,
    Int.ofNat 138870, Int.ofNat 22293, Int.negSucc 222167, Int.ofNat 175784, Int.ofNat 95489, Int.negSucc 136725, Int.ofNat 98582, Int.ofNat 19506,
    Int.negSucc 126998, Int.negSucc 13884, Int.ofNat 103435, Int.ofNat 68362, Int.negSucc 196180, Int.negSucc 289593, Int.ofNat 294516, Int.ofNat 947106,
    Int.ofNat 165439, Int.negSucc 1910953, Int.negSucc 807828, Int.negSucc 12510216, Int.ofNat 78927912, Int.negSucc 248766089, Int.ofNat 418951032, Int.ofNat 636608482,
    Int.negSucc 5347157973, Int.ofNat 12354626621, Int.negSucc 11041262058, Int.negSucc 9186788998, Int.ofNat 38142557758, Int.negSucc 46250526559, Int.ofNat 20015660300, Int.ofNat 14379640417
],
  [
    Int.negSucc 61170913863674, Int.ofNat 69143616223602, Int.ofNat 28886435443924, Int.negSucc 71605749450106, Int.ofNat 42912344040719, Int.negSucc 1073912780414, Int.negSucc 12474976809546, Int.ofNat 5430030718939,
    Int.ofNat 1414407896832, Int.negSucc 2105908911748, Int.ofNat 629112621829, Int.ofNat 136498799388, Int.negSucc 178294956764, Int.ofNat 72465745446, Int.negSucc 17789859461, Int.ofNat 2937106143,
    Int.negSucc 324222074, Int.ofNat 21698413, Int.negSucc 1300505, Int.negSucc 473665, Int.negSucc 265933, Int.ofNat 842490, Int.ofNat 743980, Int.negSucc 914867,
    Int.negSucc 341977, Int.ofNat 583873, Int.negSucc 140090, Int.negSucc 103318, Int.ofNat 223897, Int.negSucc 158850, Int.negSucc 100933, Int.ofNat 176545,
    Int.ofNat 14455, Int.negSucc 161490, Int.negSucc 90336, Int.ofNat 304919, Int.ofNat 487155, Int.negSucc 578792, Int.negSucc 1503252, Int.ofNat 516058,
    Int.ofNat 3408542, Int.ofNat 1345801, Int.negSucc 3314976, Int.negSucc 20537698, Int.ofNat 50706468, Int.negSucc 64116839, Int.negSucc 337474232, Int.ofNat 2654442843,
    Int.negSucc 7262753875, Int.ofNat 7614187697, Int.ofNat 7793246265, Int.negSucc 37841840350, Int.ofNat 57384102833, Int.negSucc 39358591638, Int.negSucc 9958702586, Int.ofNat 51692931009
],
  [
    Int.negSucc 46208540354857, Int.ofNat 52120024078109, Int.ofNat 22022127941656, Int.negSucc 54109928049266, Int.ofNat 32203750093572, Int.negSucc 613910035262, Int.negSucc 9447296193748, Int.ofNat 4029757439843,
    Int.ofNat 1117388185342, Int.negSucc 1594227989410, Int.ofNat 463557414542, Int.ofNat 110783232841, Int.negSucc 137239804704, Int.ofNat 55263410828, Int.negSucc 13502387351, Int.ofNat 2221190706,
    Int.negSucc 244407987, Int.ofNat 16133882, Int.negSucc 961594, Int.ofNat 35175, Int.negSucc 287234, Int.ofNat 146896, Int.ofNat 636952, Int.negSucc 55250,
    Int.negSucc 633565, Int.ofNat 78022, Int.ofNat 455007, Int.negSucc 180584, Int.negSucc 175456, Int.ofNat 201522, Int.negSucc 25357, Int.negSucc 144328,
    Int.ofNat 73896, Int.ofNat 123137, Int.negSucc 86721, Int.negSucc 266108, Int.ofNat 73791, Int.ofNat 713592, Int.ofNat 212473, Int.negSucc 1452110,
    Int.negSucc 1338108, Int.ofNat 1745636, Int.ofNat 3126610, Int.ofNat 7034789, Int.negSucc 34138757, Int.ofNat 61694322, Int.ofNat 43744356, Int.negSucc 1066561278,
    Int.ofNat 3903912459, Int.negSucc 6218089281, Int.ofNat 1267015001, Int.ofNat 13982189153, Int.negSucc 29579948998, Int.ofNat 29787088997, Int.negSucc 12427882510, Int.negSucc 6076192452
],
  [
    Int.negSucc 32360659886558, Int.ofNat 36843144621077, Int.ofNat 14800484766782, Int.negSucc 37833035101668, Int.ofNat 23206826480519, Int.negSucc 1042010522241, Int.negSucc 6539015018842, Int.ofNat 3043525129951,
    Int.ofNat 630119037689, Int.negSucc 1104388332127, Int.ofNat 359933781329, Int.ofNat 54114032366, Int.negSucc 88259277288, Int.ofNat 37091872314, Int.negSucc 9257152797, Int.ofNat 1546214523,
    Int.negSucc 172387281, Int.ofNat 11406298, Int.negSucc 825279, Int.negSucc 18386, Int.negSucc 13718, Int.ofNat 210350, Int.ofNat 400918, Int.ofNat 59147,
    Int.negSucc 599430, Int.ofNat 118064, Int.ofNat 370521, Int.negSucc 334246, Int.negSucc 119307, Int.ofNat 129243, Int.ofNat 64009, Int.ofNat 96698,
    Int.negSucc 76321, Int.negSucc 53969, Int.ofNat 182686, Int.ofNat 31756, Int.negSucc 519487, Int.negSucc 423238, Int.ofNat 906397, Int.ofNat 1520261,
    Int.negSucc 427594, Int.negSucc 3260744, Int.negSucc 482298, Int.negSucc 17410313, Int.ofNat 118949080, Int.negSucc 388601099, Int.ofNat 709311181, Int.ofNat 641628837,
    Int.negSucc 7319983551, Int.ofNat 17902404926, Int.negSucc 17373656186, Int.negSucc 10470497692, Int.ofNat 52338869824, Int.negSucc 65267605113, Int.ofNat 27967627574, Int.ofNat 22219213594
],
  [
    Int.ofNat 43306062631968, Int.negSucc 49255079689246, Int.negSucc 19896955079096, Int.ofNat 50639157082453, Int.negSucc 30961608846020, Int.ofNat 1304609603365, Int.ofNat 8763241208632, Int.negSucc 4041174801834,
    Int.negSucc 865822354300, Int.ofNat 1480196065085, Int.negSucc 476804308256, Int.negSucc 75751091874, Int.ofNat 119238449842, Int.negSucc 49869962269, Int.ofNat 12417389611, Int.negSucc 2070954929,
    Int.ofNat 230604757, Int.negSucc 15416068, Int.ofNat 1088264, Int.ofNat 312977, Int.negSucc 10161, Int.negSucc 615694, Int.negSucc 481830, Int.ofNat 440623,
    Int.ofNat 455016, Int.negSucc 419472, Int.negSucc 19242, Int.ofNat 288097, Int.negSucc 116767, Int.ofNat 91912, Int.negSucc 46484, Int.negSucc 295715,
    Int.ofNat 143056, Int.ofNat 226487, Int.negSucc 220542, Int.negSucc 377918, Int.ofNat 376287, Int.ofNat 1270322, Int.negSucc 75397, Int.negSucc 3002281,
    Int.negSucc 2283776, Int.ofNat 4216532, Int.ofNat 4409703, Int.ofNat 37317325, Int.negSucc 194677814, Int.ofNat 547261072, Int.negSucc 642145576, Int.negSucc 2961438174,
    Int.ofNat 15486567930, Int.negSucc 30016137421, Int.ofNat 17522670559, Int.ofNat 42975650270, Int.negSucc 114794103643, Int.ofNat 120442086334, Int.negSucc 36228603177, Int.negSucc 60075403442
]
]

def cd_HH_l3b_c6_fst_M : List (List Int) := cd_HH_l3b_c6_fst_p0 ++ cd_HH_l3b_c6_fst_p1 ++ cd_HH_l3b_c6_fst_p2 ++ cd_HH_l3b_c6_fst_p3 ++ cd_HH_l3b_c6_fst_p4 ++ cd_HH_l3b_c6_fst_p5 ++ cd_HH_l3b_c6_fst_p6
def cd_HH_l3b_c6_fst : List (List Int) × Nat := (cd_HH_l3b_c6_fst_M, 10936927751729750)

private def cd_HH_l3b_c6_snd_p0 : List (List Int) := [
  [
    Int.negSucc 333606, Int.ofNat 887167, Int.negSucc 624104, Int.ofNat 796061, Int.negSucc 488643, Int.ofNat 589672, Int.negSucc 255876, Int.ofNat 245791,
    Int.ofNat 48484, Int.negSucc 204661, Int.ofNat 341265, Int.negSucc 617342, Int.ofNat 495162, Int.negSucc 738938, Int.ofNat 425167, Int.negSucc 392590,
    Int.ofNat 182492, Int.ofNat 188643, Int.negSucc 85745, Int.ofNat 363945, Int.negSucc 251441, Int.negSucc 17841, Int.negSucc 159189, Int.negSucc 61630,
    Int.ofNat 144509, Int.ofNat 177792, Int.ofNat 44045, Int.negSucc 351355, Int.ofNat 19582, Int.ofNat 279252, Int.negSucc 91664, Int.negSucc 112987,
    Int.ofNat 67545, Int.ofNat 22998, Int.negSucc 26283, Int.negSucc 212, Int.ofNat 6416, Int.negSucc 1324, Int.negSucc 993, Int.ofNat 438,
    Int.ofNat 77, Int.negSucc 81, Int.ofNat 4, Int.ofNat 9, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 201787, Int.negSucc 534843, Int.ofNat 375970, Int.negSucc 481539, Int.ofNat 289256, Int.negSucc 359770, Int.ofNat 140158, Int.negSucc 153985,
    Int.negSucc 54994, Int.ofNat 121745, Int.negSucc 241731, Int.ofNat 384739, Int.negSucc 333601, Int.ofNat 476657, Int.negSucc 269206, Int.ofNat 265932,
    Int.negSucc 86722, Int.negSucc 128886, Int.ofNat 87560, Int.negSucc 274967, Int.ofNat 151745, Int.ofNat 11602, Int.ofNat 71476, Int.ofNat 97824,
    Int.negSucc 79593, Int.negSucc 155665, Int.negSucc 29745, Int.ofNat 233933, Int.negSucc 5832, Int.negSucc 178464, Int.ofNat 51362, Int.ofNat 72974,
    Int.negSucc 39653, Int.negSucc 15725, Int.ofNat 15830, Int.ofNat 630, Int.negSucc 3956, Int.ofNat 707, Int.ofNat 632, Int.negSucc 254,
    Int.negSucc 53, Int.ofNat 48, Int.negSucc 1, Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 658717, Int.ofNat 1752313, Int.negSucc 1232338, Int.ofNat 1572752, Int.negSucc 964916, Int.ofNat 1165800, Int.negSucc 505333, Int.ofNat 487325,
    Int.ofNat 95722, Int.negSucc 402170, Int.ofNat 674056, Int.negSucc 1218255, Int.ofNat 978182, Int.negSucc 1460517, Int.ofNat 839927, Int.negSucc 777706,
    Int.ofNat 360211, Int.ofNat 372374, Int.negSucc 170008, Int.ofNat 721866, Int.negSucc 496955, Int.negSucc 34902, Int.negSucc 313892, Int.negSucc 125539,
    Int.ofNat 285999, Int.ofNat 354473, Int.ofNat 86142, Int.negSucc 695482, Int.ofNat 39084, Int.ofNat 552051, Int.negSucc 181141, Int.negSucc 223313,
    Int.ofNat 133418, Int.ofNat 45470, Int.negSucc 51915, Int.negSucc 433, Int.ofNat 12674, Int.negSucc 2613, Int.negSucc 1962, Int.ofNat 866,
    Int.ofNat 153, Int.negSucc 160, Int.ofNat 8, Int.ofNat 19, Int.negSucc 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 161786, Int.negSucc 431544, Int.ofNat 301211, Int.negSucc 391099, Int.ofNat 230857, Int.negSucc 297404, Int.ofNat 109507, Int.negSucc 135913,
    Int.negSucc 50025, Int.ofNat 86258, Int.negSucc 203337, Int.ofNat 307188, Int.negSucc 278184, Int.ofNat 397347, Int.negSucc 221107, Int.ofNat 234036,
    Int.negSucc 63236, Int.negSucc 106282, Int.ofNat 82687, Int.negSucc 251585, Int.ofNat 124303, Int.ofNat 7708, Int.ofNat 48883, Int.ofNat 114249,
    Int.negSucc 65665, Int.negSucc 155187, Int.negSucc 19912, Int.ofNat 202086, Int.negSucc 5595, Int.negSucc 148923, Int.ofNat 41004, Int.ofNat 60775,
    Int.negSucc 31762, Int.negSucc 13367, Int.ofNat 12763, Int.ofNat 698, Int.negSucc 3216, Int.ofNat 533, Int.ofNat 521, Int.negSucc 200,
    Int.negSucc 46, Int.ofNat 39, Int.negSucc 0, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 623084, Int.ofNat 1659196, Int.negSucc 1165721, Int.ofNat 1490357, Int.negSucc 912847, Int.ofNat 1107154, Int.negSucc 478082, Int.ofNat 466980,
    Int.ofNat 90850, Int.negSucc 374618, Int.ofNat 638705, Int.negSucc 1150397, Int.ofNat 927105, Int.negSucc 1386231, Int.ofNat 795888, Int.negSucc 743511,
    Int.ofNat 340039, Int.ofNat 352096, Int.negSucc 163355, Int.ofNat 693180, Int.negSucc 471477, Int.negSucc 32051, Int.negSucc 295312, Int.negSucc 130983,
    Int.ofNat 272389, Int.ofNat 346095, Int.ofNat 79073, Int.negSucc 663262, Int.ofNat 38135, Int.ofNat 524271, Int.negSucc 171724, Int.negSucc 211935,
    Int.ofNat 126331, Int.ofNat 43212, Int.negSucc 49156, Int.negSucc 455, Int.ofNat 12005, Int.negSucc 2465, Int.negSucc 1860, Int.ofNat 818,
    Int.ofNat 145, Int.negSucc 152, Int.ofNat 8, Int.ofNat 18, Int.negSucc 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 77679, Int.negSucc 213890, Int.ofNat 144019, Int.negSucc 200175, Int.ofNat 108070, Int.negSucc 164977, Int.ofNat 45136, Int.negSucc 96135,
    Int.negSucc 39306, Int.ofNat 13333, Int.negSucc 122020, Int.ofNat 144603, Int.negSucc 160854, Int.ofNat 228989, Int.negSucc 119450, Int.ofNat 164482,
    Int.negSucc 14237, Int.negSucc 58659, Int.ofNat 71387, Int.negSucc 198995, Int.ofNat 66183, Int.negSucc 218, Int.ofNat 2076, Int.ofNat 144782,
    Int.negSucc 35906, Int.negSucc 150717, Int.ofNat 75, Int.ofNat 133439, Int.negSucc 4808, Int.negSucc 86161, Int.ofNat 19153, Int.ofNat 34895,
    Int.negSucc 15147, Int.negSucc 8336, Int.ofNat 6304, Int.ofNat 822, Int.negSucc 1657, Int.ofNat 169, Int.ofNat 286, Int.negSucc 87,
    Int.negSucc 29, Int.ofNat 18, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 531398, Int.ofNat 1417821, Int.negSucc 994195, Int.ofNat 1275615, Int.negSucc 778453, Int.ofNat 951873, Int.negSucc 407215, Int.ofNat 408706,
    Int.ofNat 79159, Int.negSucc 309573, Int.ofNat 548185, Int.negSucc 978303, Int.ofNat 795307, Int.negSucc 1191575, Int.ofNat 681661, Int.negSucc 648734,
    Int.ofNat 287785, Int.ofNat 300701, Int.negSucc 145190, Int.ofNat 611193, Int.negSucc 404454, Int.negSucc 25729, Int.negSucc 248073, Int.negSucc 135162,
    Int.ofNat 235117, Int.ofNat 315647, Int.ofNat 63502, Int.negSucc 575816, Int.ofNat 34234, Int.ofNat 451107, Int.negSucc 146927, Int.negSucc 182154,
    Int.ofNat 107912, Int.ofNat 37278, Int.negSucc 42005, Int.negSucc 487, Int.ofNat 10270, Int.negSucc 2086, Int.negSucc 1594, Int.ofNat 696,
    Int.ofNat 125, Int.negSucc 129, Int.ofNat 6, Int.ofNat 15, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 52485, Int.ofNat 124048, Int.negSucc 99259, Int.ofNat 97138, Int.negSucc 81934, Int.ofNat 43079, Int.negSucc 54279, Int.negSucc 30300,
    Int.negSucc 22014, Int.negSucc 95471, Int.ofNat 5309, Int.negSucc 105901, Int.ofNat 22731, Int.negSucc 35452, Int.ofNat 39142, Int.ofNat 50814,
    Int.ofNat 60630, Int.ofNat 15296, Int.ofNat 51317, Int.negSucc 109290, Int.negSucc 24767, Int.negSucc 11865, Int.negSucc 68647, Int.ofNat 182331,
    Int.ofNat 11276, Int.negSucc 135405, Int.ofNat 29375, Int.ofNat 23117, Int.negSucc 2911, Int.ofNat 12549, Int.negSucc 14823, Int.negSucc 5718,
    Int.ofNat 10619, Int.negSucc 377, Int.negSucc 3720, Int.ofNat 971, Int.ofNat 766, Int.negSucc 385, Int.negSucc 81, Int.ofNat 87,
    Int.negSucc 2, Int.negSucc 13, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c6_snd_p1 : List (List Int) := [
  [
    Int.negSucc 344087, Int.ofNat 922302, Int.negSucc 643620, Int.ofNat 833219, Int.negSucc 503351, Int.ofNat 628739, Int.negSucc 261482, Int.ofNat 281679,
    Int.ofNat 56313, Int.negSucc 184543, Int.ofNat 363722, Int.negSucc 630046, Int.ofNat 525435, Int.negSucc 789078, Int.ofNat 447039, Int.negSucc 445887,
    Int.ofNat 180641, Int.ofNat 196707, Int.negSucc 106569, Int.ofNat 432531, Int.negSucc 265565, Int.negSucc 14174, Int.negSucc 152394, Int.negSucc 130290,
    Int.ofNat 155970, Int.ofNat 241332, Int.ofNat 35187, Int.negSucc 390973, Int.ofNat 24321, Int.ofNat 299324, Int.negSucc 95519, Int.negSucc 120612,
    Int.ofNat 70041, Int.ofNat 24980, Int.negSucc 27325, Int.negSucc 519, Int.ofNat 6706, Int.negSucc 1316, Int.negSucc 1048, Int.ofNat 447,
    Int.ofNat 84, Int.negSucc 84, Int.ofNat 4, Int.ofNat 10, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 215761, Int.ofNat 549951, Int.negSucc 404417, Int.ofNat 473461, Int.negSucc 320176, Int.ofNat 309810, Int.negSucc 178482, Int.ofNat 60191,
    Int.ofNat 1173, Int.negSucc 224463, Int.ofNat 168025, Int.negSucc 418155, Int.ofNat 256959, Int.negSucc 374544, Int.ofNat 240491, Int.negSucc 103079,
    Int.ofNat 152585, Int.ofNat 108638, Int.ofNat 21131, Int.ofNat 18967, Int.negSucc 140689, Int.negSucc 25328, Int.negSucc 154032, Int.ofNat 211090,
    Int.ofNat 72473, Int.negSucc 100355, Int.ofNat 63147, Int.negSucc 122968, Int.ofNat 674, Int.ofNat 139362, Int.negSucc 57712, Int.negSucc 57738,
    Int.ofNat 43031, Int.ofNat 9941, Int.negSucc 16348, Int.ofNat 1078, Int.ofNat 3831, Int.negSucc 1067, Int.negSucc 548, Int.ofNat 305,
    Int.ofNat 31, Int.negSucc 52, Int.ofNat 5, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 34658, Int.ofNat 101042, Int.negSucc 64343, Int.ofNat 98240, Int.negSucc 48388, Int.ofNat 88236, Int.negSucc 19888, Int.ofNat 62761,
    Int.ofNat 19360, Int.ofNat 13103, Int.ofNat 59016, Int.negSucc 58339, Int.ofNat 78453, Int.negSucc 118313, Int.ofNat 57885, Int.negSucc 99975,
    Int.ofNat 3543, Int.ofNat 25855, Int.negSucc 40587, Int.ofNat 124014, Int.negSucc 33931, Int.ofNat 3378, Int.ofNat 4407, Int.negSucc 106239,
    Int.ofNat 21949, Int.ofNat 104180, Int.negSucc 7697, Int.negSucc 78288, Int.ofNat 5842, Int.ofNat 45823, Int.negSucc 9801, Int.negSucc 18086,
    Int.ofNat 7218, Int.ofNat 4440, Int.negSucc 2994, Int.negSucc 526, Int.ofNat 799, Int.negSucc 51, Int.negSucc 142, Int.ofNat 36,
    Int.ofNat 15, Int.negSucc 8, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 368432, Int.ofNat 951672, Int.negSucc 689714, Int.ofNat 831276, Int.negSucc 542635, Int.ofNat 569364, Int.negSucc 293403, Int.ofNat 158777,
    Int.ofNat 26062, Int.negSucc 331926, Int.ofNat 326218, Int.negSucc 706931, Int.ofNat 483626, Int.negSucc 705201, Int.ofNat 433241, Int.negSucc 267426,
    Int.ofNat 234618, Int.ofNat 197234, Int.negSucc 16629, Int.ofNat 167657, Int.negSucc 252276, Int.negSucc 35919, Int.negSucc 227529, Int.ofNat 204519,
    Int.ofNat 133048, Int.negSucc 38744, Int.ofNat 89587, Int.negSucc 273566, Int.ofNat 6008, Int.ofNat 263414, Int.negSucc 98204, Int.negSucc 108372,
    Int.ofNat 73475, Int.ofNat 20220, Int.negSucc 28250, Int.ofNat 1024, Int.ofNat 6738, Int.negSucc 1678, Int.negSucc 997, Int.ofNat 506,
    Int.ofNat 66, Int.negSucc 89, Int.ofNat 7, Int.ofNat 10, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 363807, Int.negSucc 959449, Int.ofNat 681711, Int.negSucc 852849, Int.ofNat 537768, Int.negSucc 615346, Int.ofNat 291516, Int.negSucc 229409,
    Int.negSucc 28480, Int.ofNat 257705, Int.negSucc 334873, Int.ofNat 674380, Int.negSucc 499874, Int.ofNat 753204, Int.negSucc 445461, Int.ofNat 358658,
    Int.negSucc 223615, Int.negSucc 193722, Int.ofNat 48257, Int.negSucc 290402, Int.ofNat 266739, Int.ofNat 24301, Int.ofNat 203949, Int.negSucc 54978,
    Int.negSucc 153922, Int.negSucc 90447, Int.negSucc 58777, Int.ofNat 333463, Int.negSucc 20027, Int.negSucc 284131, Int.ofNat 101299, Int.ofNat 115106,
    Int.negSucc 73927, Int.negSucc 22337, Int.ofNat 28426, Int.negSucc 463, Int.negSucc 6836, Int.ofNat 1566, Int.ofNat 1032, Int.negSucc 491,
    Int.negSucc 74, Int.ofNat 88, Int.negSucc 6, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 430576, Int.ofNat 1122003, Int.negSucc 805679, Int.ofNat 988670, Int.negSucc 632240, Int.ofNat 695239, Int.negSucc 337020, Int.ofNat 226795,
    Int.ofNat 43857, Int.negSucc 349561, Int.ofNat 404355, Int.negSucc 818722, Int.ofNat 592724, Int.negSucc 868157, Int.ofNat 521126, Int.negSucc 376199,
    Int.ofNat 259001, Int.ofNat 236619, Int.negSucc 52602, Int.ofNat 287809, Int.negSucc 303971, Int.negSucc 36304, Int.negSucc 243712, Int.ofNat 132617,
    Int.ofNat 163939, Int.ofNat 45825, Int.ofNat 90367, Int.negSucc 363689, Int.ofNat 11792, Int.ofNat 325257, Int.negSucc 115259, Int.negSucc 133166,
    Int.ofNat 86086, Int.ofNat 25741, Int.negSucc 33279, Int.ofNat 674, Int.ofNat 8009, Int.negSucc 1870, Int.negSucc 1206, Int.ofNat 582,
    Int.ofNat 85, Int.negSucc 105, Int.ofNat 7, Int.ofNat 12, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 704605, Int.negSucc 1869986, Int.ofNat 1319753, Int.negSucc 1672131, Int.ofNat 1038808, Int.negSucc 1226918, Int.ofNat 556756, Int.negSucc 492727,
    Int.negSucc 72266, Int.ofNat 454227, Int.negSucc 677119, Int.ofNat 1297760, Int.negSucc 1001242, Int.ofNat 1511226, Int.negSucc 879870, Int.ofNat 770307,
    Int.negSucc 414454, Int.negSucc 382373, Int.ofNat 132527, Int.negSucc 671735, Int.ofNat 526825, Int.ofNat 40132, Int.ofNat 369285, Int.ofNat 20324,
    Int.negSucc 307713, Int.negSucc 284346, Int.negSucc 97582, Int.ofNat 699255, Int.negSucc 44176, Int.negSucc 571741, Int.ofNat 196843, Int.ofNat 230961,
    Int.negSucc 143532, Int.negSucc 45831, Int.ofNat 55408, Int.negSucc 270, Int.negSucc 13409, Int.ofNat 2927, Int.ofNat 2047, Int.negSucc 941,
    Int.negSucc 153, Int.ofNat 172, Int.negSucc 11, Int.negSucc 20, Int.ofNat 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 316242, Int.ofNat 835223, Int.negSucc 591526, Int.ofNat 745245, Int.negSucc 463032, Int.ofNat 543387, Int.negSucc 242891, Int.ofNat 211703,
    Int.ofNat 43767, Int.negSucc 214390, Int.ofNat 318054, Int.negSucc 591555, Int.ofNat 461433, Int.negSucc 682635, Int.ofNat 397590, Int.negSucc 343335,
    Int.ofNat 176447, Int.ofNat 178619, Int.negSucc 70755, Int.ofNat 306289, Int.negSucc 233433, Int.negSucc 20232, Int.negSucc 157651, Int.negSucc 12913,
    Int.ofNat 130820, Int.ofNat 128645, Int.ofNat 50062, Int.negSucc 313255, Int.ofNat 14751, Int.ofNat 257030, Int.negSucc 85747, Int.negSucc 104453,
    Int.ofNat 63634, Int.ofNat 21015, Int.negSucc 24747, Int.negSucc 20, Int.ofNat 6022, Int.negSucc 1285, Int.negSucc 926, Int.ofNat 418,
    Int.ofNat 70, Int.negSucc 77, Int.ofNat 4, Int.ofNat 9, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c6_snd_p2 : List (List Int) := [
  [
    Int.ofNat 731663, Int.negSucc 1948625, Int.ofNat 1370085, Int.negSucc 1748152, Int.ofNat 1077011, Int.negSucc 1294395, Int.ofNat 573343, Int.negSucc 539685,
    Int.negSucc 85348, Int.ofNat 445725, Int.negSucc 720133, Int.ofNat 1342925, Int.negSucc 1059235, Int.ofNat 1599952, Int.negSucc 923620, Int.ofNat 844014,
    Int.negSucc 419282, Int.negSucc 401332, Int.ofNat 160518, Int.negSucc 761391, Int.ofNat 552885, Int.ofNat 37631, Int.ofNat 368444, Int.ofNat 95200,
    Int.negSucc 324970, Int.negSucc 359110, Int.negSucc 92042, Int.ofNat 757434, Int.negSucc 48905, Int.negSucc 606326, Int.ofNat 204756, Int.ofNat 244567,
    Int.negSucc 149254, Int.negSucc 49105, Int.ofNat 57747, Int.ofNat 87, Int.negSucc 14024, Int.ofNat 2977, Int.ofNat 2155, Int.negSucc 970,
    Int.negSucc 164, Int.ofNat 178, Int.negSucc 10, Int.negSucc 21, Int.ofNat 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16054, Int.ofNat 60429, Int.negSucc 29646, Int.ofNat 68714, Int.negSucc 21224, Int.ofNat 80543, Int.negSucc 4525, Int.ofNat 83691,
    Int.ofNat 21398, Int.ofNat 57508, Int.ofNat 50813, Int.negSucc 14459, Int.ofNat 66109, Int.negSucc 107815, Int.ofNat 44263, Int.negSucc 126160,
    Int.negSucc 13702, Int.ofNat 17051, Int.negSucc 55922, Int.ofNat 169690, Int.negSucc 28208, Int.ofNat 9387, Int.ofNat 26725, Int.negSucc 179819,
    Int.ofNat 23315, Int.ofNat 160836, Int.negSucc 23675, Int.negSucc 90932, Int.ofNat 10479, Int.ofNat 42606, Int.negSucc 6079, Int.negSucc 16148,
    Int.ofNat 3887, Int.ofNat 4508, Int.negSucc 1754, Int.negSucc 841, Int.ofNat 534, Int.ofNat 79, Int.negSucc 112, Int.ofNat 6,
    Int.ofNat 16, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 249254, Int.negSucc 671025, Int.ofNat 466054, Int.negSucc 608509, Int.ofNat 363794, Int.negSucc 463845, Int.ofNat 187179, Int.negSucc 215535,
    Int.negSucc 45386, Int.ofNat 123086, Int.negSucc 270776, Int.ofNat 454555, Int.negSucc 388726, Int.ofNat 584318, Int.negSucc 327738, Int.ofNat 341298,
    Int.negSucc 126150, Int.negSucc 144146, Int.ofNat 86411, Int.negSucc 339749, Int.ofNat 194570, Int.ofNat 8494, Int.ofNat 104525, Int.ofNat 125152,
    Int.negSucc 115151, Int.negSucc 201589, Int.negSucc 21872, Int.ofNat 296640, Int.negSucc 18824, Int.negSucc 222345, Int.ofNat 69396, Int.ofNat 89432,
    Int.negSucc 50870, Int.negSucc 18741, Int.ofNat 19898, Int.ofNat 528, Int.negSucc 4903, Int.ofNat 928, Int.ofNat 772, Int.negSucc 322,
    Int.negSucc 63, Int.ofNat 60, Int.negSucc 2, Int.negSucc 7, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 311531, Int.negSucc 798800, Int.ofNat 583611, Int.negSucc 692415, Int.ofNat 460774, Int.negSucc 463087, Int.ofNat 253392, Int.negSucc 108889,
    Int.negSucc 11005, Int.ofNat 303928, Int.negSucc 258075, Int.ofNat 601058, Int.negSucc 388930, Int.ofNat 566720, Int.negSucc 356469, Int.ofNat 184722,
    Int.negSucc 210030, Int.negSucc 161786, Int.negSucc 9153, Int.negSucc 80766, Int.ofNat 208084, Int.ofNat 33864, Int.ofNat 207789, Int.negSucc 243430,
    Int.negSucc 108242, Int.ofNat 93099, Int.negSucc 83844, Int.ofNat 201985, Int.negSucc 2833, Int.negSucc 210875, Int.ofNat 83060, Int.ofNat 87104,
    Int.negSucc 62052, Int.negSucc 15617, Int.ofNat 23711, Int.negSucc 1232, Int.negSucc 5604, Int.ofNat 1482, Int.ofNat 815, Int.negSucc 434,
    Int.negSucc 50, Int.ofNat 76, Int.negSucc 7, Int.negSucc 8, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 535984, Int.ofNat 1418395, Int.negSucc 1005093, Int.ofNat 1263235, Int.negSucc 795216, Int.ofNat 916594, Int.negSucc 435715, Int.ofNat 351266,
    Int.ofNat 32273, Int.negSucc 365622, Int.ofNat 481958, Int.negSucc 983999, Int.ofNat 727593, Int.negSucc 1109883, Int.ofNat 655257, Int.negSucc 537095,
    Int.ofNat 337177, Int.ofNat 279313, Int.negSucc 63657, Int.ofNat 432451, Int.negSucc 396877, Int.negSucc 33126, Int.negSucc 305916, Int.ofNat 73989,
    Int.ofNat 234669, Int.ofNat 141306, Int.ofNat 79038, Int.negSucc 496108, Int.ofNat 34893, Int.ofNat 419846, Int.negSucc 151776, Int.negSucc 169439,
    Int.ofNat 109677, Int.ofNat 32685, Int.negSucc 42016, Int.ofNat 766, Int.ofNat 10079, Int.negSucc 2326, Int.negSucc 1517, Int.ofNat 726,
    Int.ofNat 108, Int.negSucc 131, Int.ofNat 9, Int.ofNat 15, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 379990, Int.negSucc 998127, Int.ofNat 712070, Int.negSucc 884050, Int.ofNat 561982, Int.negSucc 631285, Int.ofNat 305705, Int.negSucc 223910,
    Int.negSucc 26422, Int.ofNat 283991, Int.negSucc 343409, Int.ofNat 708157, Int.negSucc 513987, Int.ofNat 771790, Int.negSucc 460469, Int.ofNat 351894,
    Int.negSucc 237693, Int.negSucc 201125, Int.ofNat 40264, Int.negSucc 271621, Int.ofNat 275050, Int.ofNat 27692, Int.ofNat 219692, Int.negSucc 94390,
    Int.negSucc 156872, Int.negSucc 62465, Int.negSucc 67189, Int.ofNat 332634, Int.negSucc 18593, Int.negSucc 290626, Int.ofNat 105281, Int.ofNat 118012,
    Int.negSucc 77025, Int.negSucc 22641, Int.ofNat 29577, Int.negSucc 649, Int.negSucc 7092, Int.ofNat 1664, Int.ofNat 1064, Int.negSucc 516,
    Int.negSucc 74, Int.ofNat 92, Int.negSucc 6, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 861066, Int.ofNat 2291742, Int.negSucc 1613718, Int.ofNat 2052468, Int.negSucc 1273018, Int.ofNat 1512734, Int.negSucc 687865, Int.ofNat 619819,
    Int.ofNat 76720, Int.negSucc 536548, Int.ofNat 813859, Int.negSucc 1573765, Int.ofNat 1213008, Int.negSucc 1848119, Int.ofNat 1074050, Int.negSucc 953918,
    Int.ofNat 515805, Int.ofNat 459566, Int.negSucc 152994, Int.ofNat 828890, Int.negSucc 648722, Int.negSucc 45403, Int.negSucc 458076, Int.negSucc 36331,
    Int.ofNat 386162, Int.ofNat 360225, Int.ofNat 109595, Int.negSucc 862206, Int.ofNat 60872, Int.ofNat 701020, Int.negSucc 243846, Int.negSucc 282335,
    Int.ofNat 176431, Int.ofNat 55796, Int.negSucc 67912, Int.ofNat 424, Int.ofNat 16405, Int.negSucc 3599, Int.negSucc 2500, Int.ofNat 1153,
    Int.ofNat 185, Int.negSucc 210, Int.ofNat 13, Int.ofNat 24, Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 59747, Int.negSucc 182141, Int.ofNat 112689, Int.negSucc 179868, Int.ofNat 90421, Int.negSucc 167052, Int.ofNat 49451, Int.negSucc 127826,
    Int.negSucc 9080, Int.negSucc 44527, Int.negSucc 71940, Int.ofNat 81714, Int.negSucc 110576, Int.ofNat 194966, Int.negSucc 95063, Int.ofNat 177036,
    Int.negSucc 26047, Int.negSucc 30698, Int.ofNat 47890, Int.negSucc 203925, Int.ofNat 65406, Int.negSucc 9991, Int.ofNat 7677, Int.ofNat 174946,
    Int.negSucc 52991, Int.negSucc 176190, Int.ofNat 26843, Int.ofNat 134481, Int.negSucc 20594, Int.negSucc 77086, Int.ofNat 21996, Int.ofNat 29192,
    Int.negSucc 13881, Int.negSucc 6677, Int.ofNat 5347, Int.ofNat 616, Int.negSucc 1355, Int.ofNat 143, Int.ofNat 228, Int.negSucc 69,
    Int.negSucc 23, Int.ofNat 14, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c6_snd_p3 : List (List Int) := [
  [
    Int.negSucc 100152, Int.ofNat 276766, Int.negSucc 187311, Int.ofNat 256115, Int.negSucc 146120, Int.ofNat 205666, Int.negSucc 74203, Int.ofNat 112920,
    Int.ofNat 21896, Int.negSucc 24377, Int.ofNat 116674, Int.negSucc 175192, Int.ofNat 166929, Int.negSucc 257597, Int.ofNat 138552, Int.negSucc 173480,
    Int.ofNat 45702, Int.ofNat 58472, Int.negSucc 48440, Int.ofNat 185727, Int.negSucc 84063, Int.ofNat 743, Int.negSucc 33301, Int.negSucc 108125,
    Int.ofNat 53598, Int.ofNat 131777, Int.negSucc 1192, Int.negSucc 144579, Int.ofNat 12064, Int.ofNat 99317, Int.negSucc 29235, Int.negSucc 39416,
    Int.ofNat 20933, Int.ofNat 8563, Int.negSucc 8215, Int.negSucc 449, Int.ofNat 2049, Int.negSucc 334, Int.negSucc 330, Int.ofNat 125,
    Int.ofNat 29, Int.negSucc 24, Int.ofNat 0, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 318591, Int.ofNat 817448, Int.negSucc 596563, Int.ofNat 709619, Int.negSucc 470045, Int.ofNat 476751, Int.negSucc 256277, Int.ofNat 115930,
    Int.ofNat 16585, Int.negSucc 307030, Int.ofNat 271734, Int.negSucc 615866, Int.ofNat 405825, Int.negSucc 588377, Int.ofNat 367925, Int.negSucc 199253,
    Int.ofNat 209563, Int.ofNat 168481, Int.ofNat 421, Int.ofNat 99820, Int.negSucc 213625, Int.negSucc 34296, Int.negSucc 206306, Int.ofNat 229525,
    Int.ofNat 110177, Int.negSucc 79279, Int.ofNat 84913, Int.negSucc 213855, Int.ofNat 2341, Int.ofNat 218683, Int.negSucc 84291, Int.negSucc 90389,
    Int.ofNat 63263, Int.ofNat 16453, Int.negSucc 24255, Int.ofNat 1131, Int.ofNat 5754, Int.negSucc 1492, Int.negSucc 842, Int.ofNat 441,
    Int.ofNat 53, Int.negSucc 77, Int.ofNat 7, Int.ofNat 8, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 918542, Int.negSucc 2436537, Int.ofNat 1721856, Int.negSucc 2175231, Int.ofNat 1360044, Int.negSucc 1589065, Int.ofNat 739622, Int.negSucc 627213,
    Int.negSucc 69243, Int.ofNat 603788, Int.negSucc 847336, Int.ofNat 1684360, Int.negSucc 1269964, Int.ofNat 1934060, Int.negSucc 1133458, Int.ofNat 963978,
    Int.negSucc 563857, Int.negSucc 484841, Int.ofNat 134980, Int.negSucc 806429, Int.ofNat 684883, Int.ofNat 53254, Int.ofNat 507272, Int.negSucc 51408,
    Int.negSucc 405423, Int.negSucc 306756, Int.negSucc 128200, Int.ofNat 881895, Int.negSucc 61321, Int.negSucc 732590, Int.ofNat 259773, Int.ofNat 295456,
    Int.negSucc 187993, Int.negSucc 57679, Int.ofNat 72200, Int.negSucc 903, Int.negSucc 17380, Int.ofNat 3917, Int.ofNat 2632, Int.negSucc 1237,
    Int.negSucc 191, Int.ofNat 224, Int.negSucc 15, Int.negSucc 26, Int.ofNat 6, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 231707, Int.ofNat 630587, Int.negSucc 435451, Int.ofNat 573632, Int.negSucc 347028, Int.ofNat 441185, Int.negSucc 193568, Int.ofNat 213017,
    Int.ofNat 9884, Int.negSucc 98290, Int.ofNat 210481, Int.negSucc 402175, Int.ofNat 325214, Int.negSucc 521294, Int.ofNat 295457, Int.negSucc 306453,
    Int.ofNat 144751, Int.ofNat 116161, Int.negSucc 45989, Int.ofNat 280658, Int.negSucc 186831, Int.negSucc 4511, Int.negSucc 120614, Int.negSucc 79326,
    Int.ofNat 122803, Int.ofNat 159781, Int.ofNat 7842, Int.negSucc 263593, Int.ofNat 28717, Int.ofNat 199773, Int.negSucc 70357, Int.negSucc 79052,
    Int.ofNat 48895, Int.ofNat 15715, Int.negSucc 18636, Int.negSucc 15, Int.ofNat 4495, Int.negSucc 951, Int.negSucc 688, Int.ofNat 309,
    Int.ofNat 52, Int.negSucc 56, Int.ofNat 3, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 371345, Int.negSucc 997084, Int.ofNat 696258, Int.negSucc 898905, Int.ofNat 550040, Int.negSucc 674755, Int.ofNat 297993, Int.negSucc 297662,
    Int.negSucc 33004, Int.ofNat 201944, Int.negSucc 354302, Int.ofNat 667930, Int.negSucc 530113, Int.ofNat 819080, Int.negSucc 469377, Int.ofNat 449694,
    Int.negSucc 220552, Int.negSucc 196395, Int.ofNat 76324, Int.negSucc 406614, Int.ofNat 286871, Int.ofNat 14544, Int.ofNat 191305, Int.ofNat 74049,
    Int.negSucc 176574, Int.negSucc 207375, Int.negSucc 34832, Int.ofNat 398206, Int.negSucc 32618, Int.negSucc 312460, Int.ofNat 107435, Int.ofNat 125079,
    Int.negSucc 76862, Int.negSucc 24977, Int.ofNat 29555, Int.ofNat 14, Int.negSucc 7155, Int.ofNat 1522, Int.ofNat 1096, Int.negSucc 494,
    Int.negSucc 83, Int.ofNat 91, Int.negSucc 5, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 206315, Int.negSucc 513483, Int.ofNat 385425, Int.negSucc 434641, Int.ofNat 301257, Int.negSucc 268334, Int.ofNat 160760, Int.negSucc 20194,
    Int.negSucc 15385, Int.ofNat 252584, Int.negSucc 175544, Int.ofNat 420259, Int.negSucc 254804, Int.ofNat 344985, Int.negSucc 228018, Int.ofNat 63316,
    Int.negSucc 135572, Int.negSucc 114059, Int.negSucc 15004, Int.ofNat 17321, Int.ofNat 124721, Int.ofNat 31190, Int.ofNat 142616, Int.negSucc 246310,
    Int.negSucc 51756, Int.ofNat 138419, Int.negSucc 78723, Int.ofNat 94787, Int.ofNat 11044, Int.negSucc 125338, Int.ofNat 50057, Int.ofNat 53433,
    Int.negSucc 39533, Int.negSucc 9295, Int.ofNat 15263, Int.negSucc 1021, Int.negSucc 3602, Int.ofNat 1010, Int.ofNat 517, Int.negSucc 289,
    Int.negSucc 29, Int.ofNat 50, Int.negSucc 5, Int.negSucc 5, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1021011, Int.ofNat 2704178, Int.negSucc 1913509, Int.ofNat 2411607, Int.negSucc 1510143, Int.ofNat 1756411, Int.negSucc 818932, Int.ofNat 683778,
    Int.ofNat 81360, Int.negSucc 684662, Int.ofNat 946031, Int.negSucc 1879080, Int.ofNat 1413562, Int.negSucc 2144113, Int.ofNat 1258534, Int.negSucc 1058153,
    Int.ofNat 623901, Int.ofNat 541809, Int.negSucc 150230, Int.ofNat 881922, Int.negSucc 757628, Int.negSucc 61494, Int.negSucc 563540, Int.ofNat 74859,
    Int.ofNat 444709, Int.ofNat 324693, Int.ofNat 149055, Int.negSucc 971998, Int.ofNat 64241, Int.ofNat 811503, Int.negSucc 287173, Int.negSucc 327733,
    Int.ofNat 208497, Int.ofNat 63992, Int.negSucc 80146, Int.ofNat 1019, Int.ofNat 19298, Int.negSucc 4355, Int.negSucc 2922, Int.ofNat 1375,
    Int.ofNat 212, Int.negSucc 249, Int.ofNat 17, Int.ofNat 29, Int.negSucc 7, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 231057, Int.negSucc 636680, Int.ofNat 434787, Int.negSucc 584211, Int.ofNat 348068, Int.negSucc 459581, Int.ofNat 196651, Int.negSucc 239048,
    Int.negSucc 5746, Int.ofNat 71710, Int.negSucc 207674, Int.ofNat 389753, Int.negSucc 326000, Int.ofNat 535570, Int.negSucc 298976, Int.ofNat 335955,
    Int.negSucc 146010, Int.negSucc 112501, Int.ofNat 50893, Int.negSucc 316507, Int.ofNat 193116, Int.ofNat 91, Int.ofNat 117296, Int.ofNat 123020,
    Int.negSucc 132619, Int.negSucc 198743, Int.ofNat 4134, Int.ofNat 282670, Int.negSucc 35213, Int.negSucc 206432, Int.ofNat 72618, Int.ofNat 80981,
    Int.negSucc 49517, Int.negSucc 16210, Int.ofNat 18798, Int.ofNat 124, Int.negSucc 4536, Int.ofNat 932, Int.ofNat 697, Int.negSucc 306,
    Int.negSucc 54, Int.ofNat 56, Int.negSucc 3, Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c6_snd_p4 : List (List Int) := [
  [
    Int.negSucc 26825, Int.ofNat 84023, Int.negSucc 51076, Int.ofNat 83393, Int.negSucc 42535, Int.ofNat 78319, Int.negSucc 26528, Int.ofNat 61517,
    Int.negSucc 3175, Int.ofNat 24877, Int.ofNat 22827, Int.negSucc 31406, Int.ofNat 41044, Int.negSucc 83073, Int.ofNat 40183, Int.negSucc 78485,
    Int.ofNat 18147, Int.ofNat 9044, Int.negSucc 12858, Int.ofNat 84897, Int.negSucc 30652, Int.ofNat 5753, Int.negSucc 9758, Int.negSucc 72053,
    Int.ofNat 27912, Int.ofNat 75208, Int.negSucc 15146, Int.negSucc 59485, Int.ofNat 12170, Int.ofNat 33966, Int.negSucc 11540, Int.negSucc 12462,
    Int.ofNat 6764, Int.ofNat 2656, Int.negSucc 2484, Int.negSucc 168, Int.ofNat 604, Int.negSucc 86, Int.negSucc 97, Int.ofNat 34,
    Int.ofNat 8, Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 202423, Int.ofNat 512726, Int.negSucc 378412, Int.ofNat 440992, Int.negSucc 296294, Int.ofNat 287485, Int.negSucc 158168, Int.ofNat 52930,
    Int.ofNat 16992, Int.negSucc 215952, Int.ofNat 178901, Int.negSucc 401855, Int.ofNat 260961, Int.negSucc 365027, Int.ofNat 232008, Int.negSucc 105790,
    Int.ofNat 128774, Int.ofNat 111781, Int.negSucc 576, Int.ofNat 41053, Int.negSucc 130350, Int.negSucc 25536, Int.negSucc 129947, Int.ofNat 173414,
    Int.ofNat 60827, Int.negSucc 76134, Int.ofNat 63847, Int.negSucc 122337, Int.negSucc 4581, Int.ofNat 134148, Int.negSucc 50987, Int.negSucc 56225,
    Int.ofNat 39388, Int.ofNat 10242, Int.negSucc 15216, Int.ofNat 740, Int.ofNat 3619, Int.negSucc 947, Int.negSucc 530, Int.ofNat 280,
    Int.ofNat 33, Int.negSucc 49, Int.ofNat 4, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1098611, Int.negSucc 2912320, Int.ofNat 2058793, Int.negSucc 2599272, Int.ofNat 1624226, Int.negSucc 1897298, Int.ofNat 879298, Int.negSucc 745849,
    Int.negSucc 91410, Int.ofNat 727361, Int.negSucc 1024086, Int.ofNat 2020165, Int.negSucc 1527838, Int.ofNat 2318040, Int.negSucc 1357492, Int.ofNat 1154504,
    Int.negSucc 667370, Int.negSucc 584287, Int.ofNat 169408, Int.negSucc 971805, Int.ofNat 817124, Int.ofNat 64574, Int.ofNat 601480, Int.negSucc 53888,
    Int.negSucc 480492, Int.negSucc 372652, Int.negSucc 157188, Int.ofNat 1057621, Int.negSucc 70242, Int.negSucc 878018, Int.ofNat 309229, Int.ofNat 354438,
    Int.negSucc 224480, Int.negSucc 69413, Int.ofNat 86334, Int.negSucc 966, Int.negSucc 20805, Int.ofNat 4665, Int.ofNat 3155, Int.negSucc 1478,
    Int.negSucc 230, Int.ofNat 268, Int.negSucc 18, Int.negSucc 31, Int.ofNat 7, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 149247, Int.ofNat 441874, Int.negSucc 282412, Int.ofNat 425677, Int.negSucc 230182, Int.ofNat 375608, Int.negSucc 135420, Int.ofNat 261500,
    Int.negSucc 2330, Int.ofNat 58212, Int.ofNat 139047, Int.negSucc 211473, Int.ofNat 230023, Int.negSucc 419288, Int.ofNat 214370, Int.negSucc 347795,
    Int.ofNat 91851, Int.ofNat 64751, Int.negSucc 65549, Int.ofNat 369787, Int.negSucc 151114, Int.ofNat 17277, Int.negSucc 55437, Int.negSucc 275952,
    Int.ofNat 122777, Int.ofNat 302894, Int.negSucc 48355, Int.negSucc 269871, Int.ofNat 46424, Int.ofNat 166041, Int.negSucc 55226, Int.negSucc 62744,
    Int.ofNat 34632, Int.ofNat 13318, Int.negSucc 12997, Int.negSucc 698, Int.ofNat 3180, Int.negSucc 506, Int.negSucc 508, Int.ofNat 189,
    Int.ofNat 45, Int.negSucc 36, Int.ofNat 0, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1205888, Int.ofNat 3182131, Int.negSucc 2258410, Int.ofNat 2831235, Int.negSucc 1777497, Int.ofNat 2048180, Int.negSucc 954675, Int.ofNat 772334,
    Int.ofNat 114684, Int.negSucc 845034, Int.ofNat 1137633, Int.negSucc 2240761, Int.ofNat 1683196, Int.negSucc 2524187, Int.ofNat 1485475, Int.negSucc 1220472,
    Int.ofNat 723145, Int.ofNat 651302, Int.negSucc 186535, Int.ofNat 1015796, Int.negSucc 884582, Int.negSucc 78993, Int.negSucc 658895, Int.ofNat 121554,
    Int.ofNat 507063, Int.ofNat 351392, Int.ofNat 194849, Int.negSucc 1131188, Int.ofNat 63674, Int.ofNat 953419, Int.negSucc 333918, Int.negSucc 386455,
    Int.ofNat 244720, Int.ofNat 75716, Int.negSucc 94364, Int.ofNat 1120, Int.ofNat 22761, Int.negSucc 5123, Int.negSucc 3452, Int.ofNat 1622,
    Int.ofNat 251, Int.negSucc 294, Int.ofNat 20, Int.ofNat 34, Int.negSucc 8, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 330545, Int.negSucc 911538, Int.ofNat 621515, Int.negSucc 837747, Int.ofNat 495915, Int.negSucc 661625, Int.ofNat 276523, Int.negSucc 347939,
    Int.negSucc 16894, Int.ofNat 97850, Int.negSucc 309375, Int.ofNat 559842, Int.negSucc 478595, Int.ofNat 779082, Int.negSucc 432392, Int.ofNat 495429,
    Int.negSucc 200737, Int.negSucc 165471, Int.ofNat 85833, Int.negSucc 477789, Int.ofNat 277005, Int.negSucc 386, Int.ofNat 158999, Int.ofNat 204257,
    Int.negSucc 188508, Int.negSucc 307768, Int.ofNat 6488, Int.ofNat 415489, Int.negSucc 49261, Int.negSucc 300105, Int.ofNat 102904, Int.ofNat 117917,
    Int.negSucc 70585, Int.negSucc 23931, Int.ofNat 26919, Int.ofNat 370, Int.negSucc 6529, Int.ofNat 1299, Int.ofNat 1011, Int.negSucc 435,
    Int.negSucc 80, Int.ofNat 81, Int.negSucc 4, Int.negSucc 9, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 758318, Int.negSucc 1994263, Int.ofNat 1419418, Int.negSucc 1770281, Int.ofNat 1114832, Int.negSucc 1272135, Int.ofNat 594440, Int.negSucc 464319,
    Int.negSucc 80503, Int.ofNat 553104, Int.negSucc 723896, Int.ofNat 1420661, Int.negSucc 1063276, Int.ofNat 1579607, Int.negSucc 932513, Int.ofNat 747359,
    Int.negSucc 448951, Int.negSucc 414944, Int.ofNat 119372, Int.negSucc 618176, Int.ofNat 550335, Int.ofNat 53416, Int.ofNat 412613, Int.negSucc 101986,
    Int.negSucc 308888, Int.negSucc 197131, Int.negSucc 133270, Int.ofNat 699091, Int.negSucc 33414, Int.negSucc 595515, Int.ofNat 207236, Int.ofNat 242156,
    Int.negSucc 153078, Int.negSucc 47510, Int.ofNat 59164, Int.negSucc 703, Int.negSucc 14284, Int.ofNat 3219, Int.ofNat 2167, Int.negSucc 1019,
    Int.negSucc 158, Int.ofNat 185, Int.negSucc 12, Int.negSucc 21, Int.ofNat 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 270913, Int.ofNat 734965, Int.negSucc 508452, Int.ofNat 668006, Int.negSucc 403020, Int.ofNat 512506, Int.negSucc 220263, Int.ofNat 244890,
    Int.ofNat 21620, Int.negSucc 120174, Int.ofNat 259054, Int.negSucc 476753, Int.ofNat 391756, Int.negSucc 616341, Int.ofNat 348542, Int.negSucc 361464,
    Int.ofNat 160556, Int.ofNat 141643, Int.negSucc 64926, Int.ofNat 339065, Int.negSucc 216672, Int.negSucc 6482, Int.negSucc 133253, Int.negSucc 104098,
    Int.ofNat 138536, Int.ofNat 194991, Int.ofNat 13062, Int.negSucc 311504, Int.ofNat 29981, Int.ofNat 235468, Int.negSucc 80324, Int.negSucc 93624,
    Int.ofNat 56608, Int.ofNat 18897, Int.negSucc 21728, Int.negSucc 168, Int.ofNat 5272, Int.negSucc 1083, Int.negSucc 813, Int.ofNat 358,
    Int.ofNat 63, Int.negSucc 66, Int.ofNat 3, Int.ofNat 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3b_c6_snd_p5 : List (List Int) := [
  [
    Int.negSucc 336040, Int.ofNat 881146, Int.negSucc 628728, Int.ofNat 780533, Int.negSucc 493004, Int.ofNat 557446, Int.negSucc 261419, Int.ofNat 197240,
    Int.ofNat 38381, Int.negSucc 253679, Int.ofNat 323272, Int.negSucc 633806, Int.ofNat 472186, Int.negSucc 696210, Int.ofNat 412232, Int.negSucc 322594,
    Int.ofNat 197258, Int.ofNat 185569, Int.negSucc 52720, Int.ofNat 264474, Int.negSucc 241508, Int.negSucc 25085, Int.negSucc 182900, Int.ofNat 56708,
    Int.ofNat 133158, Int.ofNat 76893, Int.ofNat 63237, Int.negSucc 304578, Int.ofNat 12357, Int.ofNat 262150, Int.negSucc 90880, Int.negSucc 106879,
    Int.ofNat 67561, Int.ofNat 20971, Int.negSucc 26155, Int.ofNat 324, Int.ofNat 6318, Int.negSucc 1427, Int.negSucc 958, Int.ofNat 451,
    Int.ofNat 69, Int.negSucc 82, Int.ofNat 5, Int.ofNat 9, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 143165, Int.negSucc 385080, Int.ofNat 268360, Int.negSucc 348045, Int.ofNat 211720, Int.negSucc 263027, Int.ofNat 113915, Int.negSucc 118887,
    Int.negSucc 14851, Int.ofNat 74121, Int.negSucc 140185, Int.ofNat 257316, Int.negSucc 208604, Int.ofNat 321266, Int.negSucc 183190, Int.ofNat 180528,
    Int.negSucc 82577, Int.negSucc 77183, Int.ofNat 34601, Int.negSucc 167881, Int.ofNat 111674, Int.ofNat 5266, Int.ofNat 70024, Int.ofNat 41134,
    Int.negSucc 68533, Int.negSucc 90208, Int.negSucc 12015, Int.ofNat 158010, Int.negSucc 12753, Int.negSucc 122159, Int.ofNat 41179, Int.ofNat 48919,
    Int.negSucc 29530, Int.negSucc 9889, Int.ofNat 11392, Int.ofNat 78, Int.negSucc 2769, Int.ofNat 572, Int.ofNat 427, Int.negSucc 189,
    Int.negSucc 33, Int.ofNat 35, Int.negSucc 1, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 113952, Int.negSucc 298112, Int.ofNat 213166, Int.negSucc 263546, Int.ofNat 167060, Int.negSucc 187127, Int.ofNat 88482, Int.negSucc 64266,
    Int.negSucc 13063, Int.ofNat 88564, Int.negSucc 109316, Int.ofNat 215822, Int.negSucc 159404, Int.ofNat 234123, Int.negSucc 139128, Int.ofNat 106082,
    Int.negSucc 67093, Int.negSucc 62968, Int.ofNat 16751, Int.negSucc 85341, Int.ofNat 81207, Int.ofNat 8882, Int.ofNat 62797, Int.negSucc 24322,
    Int.negSucc 44306, Int.negSucc 21670, Int.negSucc 22573, Int.ofNat 101186, Int.negSucc 3658, Int.negSucc 88134, Int.ofNat 30668, Int.ofNat 35991,
    Int.negSucc 22870, Int.negSucc 7035, Int.ofNat 8854, Int.negSucc 128, Int.negSucc 2137, Int.ofNat 487, Int.ofNat 323, Int.negSucc 153,
    Int.negSucc 23, Int.ofNat 27, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 55809, Int.ofNat 149295, Int.negSucc 104515, Int.ofNat 134469, Int.negSucc 82159, Int.ofNat 100658, Int.negSucc 43649, Int.ofNat 43823,
    Int.ofNat 6883, Int.negSucc 31469, Int.ofNat 55792, Int.negSucc 101727, Int.ofNat 82020, Int.negSucc 124431, Int.ofNat 71265, Int.negSucc 68086,
    Int.ofNat 31411, Int.ofNat 30784, Int.negSucc 13872, Int.ofNat 63200, Int.negSucc 42826, Int.negSucc 2501, Int.negSucc 26994, Int.negSucc 13224,
    Int.ofNat 25498, Int.ofNat 32509, Int.ofNat 5973, Int.negSucc 60217, Int.ofNat 4160, Int.ofNat 47174, Int.negSucc 15709, Int.negSucc 18984,
    Int.ofNat 11410, Int.ofNat 3849, Int.negSucc 4419, Int.negSucc 32, Int.ofNat 1076, Int.negSucc 222, Int.negSucc 166, Int.ofNat 73,
    Int.ofNat 12, Int.negSucc 13, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 31107, Int.ofNat 81282, Int.negSucc 58210, Int.ofNat 71729, Int.negSucc 45688, Int.ofNat 50666, Int.negSucc 24368, Int.ofNat 16951,
    Int.ofNat 3142, Int.negSucc 24699, Int.ofNat 29184, Int.negSucc 58896, Int.ofNat 42795, Int.negSucc 63030, Int.ofNat 37643, Int.negSucc 27841,
    Int.ofNat 18757, Int.ofNat 16941, Int.negSucc 3741, Int.ofNat 21529, Int.negSucc 22038, Int.negSucc 2480, Int.negSucc 17723, Int.ofNat 8646,
    Int.ofNat 12065, Int.ofNat 4257, Int.ofNat 6329, Int.negSucc 26865, Int.ofNat 999, Int.ofNat 23756, Int.negSucc 8414, Int.negSucc 9699,
    Int.ofNat 6257, Int.ofNat 1875, Int.negSucc 2415, Int.ofNat 47, Int.ofNat 581, Int.negSucc 135, Int.negSucc 87, Int.ofNat 42,
    Int.ofNat 6, Int.negSucc 7, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 17129, Int.negSucc 45671, Int.ofNat 32061, Int.negSucc 41044, Int.ofNat 25148, Int.negSucc 30535, Int.ofNat 13259, Int.negSucc 12964,
    Int.negSucc 2308, Int.ofNat 10154, Int.negSucc 17320, Int.ofNat 31487, Int.negSucc 25282, Int.ofNat 38016, Int.negSucc 21832, Int.ofNat 20441,
    Int.negSucc 9508, Int.negSucc 9567, Int.ofNat 4297, Int.negSucc 18928, Int.ofNat 13006, Int.ofNat 850, Int.ofNat 8254, Int.ofNat 3479,
    Int.negSucc 7599, Int.negSucc 9442, Int.negSucc 2081, Int.ofNat 18212, Int.negSucc 1125, Int.negSucc 14393, Int.ofNat 4760, Int.ofNat 5809,
    Int.negSucc 3484, Int.negSucc 1179, Int.ofNat 1352, Int.ofNat 9, Int.negSucc 329, Int.ofNat 68, Int.ofNat 51, Int.negSucc 22,
    Int.negSucc 3, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7132, Int.negSucc 18642, Int.ofNat 13359, Int.negSucc 16427, Int.ofNat 10531, Int.negSucc 11556, Int.ofNat 5719, Int.negSucc 3794,
    Int.negSucc 482, Int.ofNat 5723, Int.negSucc 6357, Int.ofNat 13412, Int.negSucc 9481, Int.ofNat 14142, Int.negSucc 8506, Int.ofNat 6064,
    Int.negSucc 4524, Int.negSucc 3746, Int.ofNat 504, Int.negSucc 4353, Int.ofNat 5043, Int.ofNat 566, Int.ofNat 4309, Int.negSucc 2629,
    Int.negSucc 2825, Int.negSucc 457, Int.negSucc 1441, Int.ofNat 5928, Int.negSucc 276, Int.negSucc 5346, Int.ofNat 1965, Int.ofNat 2177,
    Int.negSucc 1445, Int.negSucc 411, Int.ofNat 554, Int.negSucc 15, Int.negSucc 132, Int.ofNat 31, Int.ofNat 19, Int.negSucc 9,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4329, Int.ofNat 11530, Int.negSucc 8104, Int.ofNat 10348, Int.negSucc 6357, Int.ofNat 7672, Int.negSucc 3355, Int.ofNat 3212,
    Int.ofNat 570, Int.negSucc 2627, Int.ofNat 4350, Int.negSucc 7973, Int.ofNat 6353, Int.negSucc 9545, Int.ofNat 5495, Int.negSucc 5072,
    Int.ofNat 2422, Int.ofNat 2409, Int.negSucc 1037, Int.ofNat 4650, Int.negSucc 3271, Int.negSucc 222, Int.negSucc 2121, Int.negSucc 724,
    Int.ofNat 1905, Int.ofNat 2256, Int.ofNat 551, Int.negSucc 4543, Int.ofNat 275, Int.ofNat 3615, Int.negSucc 1202, Int.negSucc 1460,
    Int.ofNat 880, Int.ofNat 295, Int.negSucc 341, Int.negSucc 1, Int.ofNat 83, Int.negSucc 17, Int.negSucc 12, Int.ofNat 5,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c6_snd_p6 : List (List Int) := [
  [
    Int.negSucc 1429, Int.ofNat 3744, Int.negSucc 2682, Int.ofNat 3295, Int.negSucc 2129, Int.ofNat 2312, Int.negSucc 1188, Int.ofNat 751,
    Int.ofNat 24, Int.negSucc 1148, Int.ofNat 1176, Int.negSucc 2655, Int.ofNat 1807, Int.negSucc 2756, Int.ofNat 1673, Int.negSucc 1143,
    Int.ofNat 972, Int.ofNat 709, Int.negSucc 3, Int.ofNat 728, Int.negSucc 1013, Int.negSucc 110, Int.negSucc 931, Int.ofNat 686,
    Int.ofNat 590, Int.negSucc 33, Int.ofNat 277, Int.negSucc 1132, Int.ofNat 73, Int.ofNat 1046, Int.negSucc 405, Int.negSucc 424,
    Int.ofNat 293, Int.ofNat 77, Int.negSucc 111, Int.ofNat 4, Int.ofNat 26, Int.negSucc 6, Int.negSucc 3, Int.ofNat 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 937, Int.negSucc 2499, Int.ofNat 1756, Int.negSucc 2242, Int.ofNat 1382, Int.negSucc 1660, Int.ofNat 739, Int.negSucc 693,
    Int.negSucc 101, Int.ofNat 568, Int.negSucc 911, Int.ofNat 1716, Int.negSucc 1346, Int.ofNat 2043, Int.negSucc 1179, Int.ofNat 1076,
    Int.negSucc 545, Int.negSucc 508, Int.ofNat 193, Int.negSucc 962, Int.ofNat 709, Int.ofNat 47, Int.ofNat 481, Int.ofNat 108,
    Int.negSucc 420, Int.negSucc 450, Int.negSucc 116, Int.ofNat 968, Int.negSucc 65, Int.negSucc 775, Int.ofNat 264, Int.ofNat 312,
    Int.negSucc 191, Int.negSucc 62, Int.ofNat 74, Int.negSucc 0, Int.negSucc 17, Int.ofNat 3, Int.ofNat 2, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 258, Int.negSucc 678, Int.ofNat 486, Int.negSucc 597, Int.ofNat 388, Int.negSucc 417, Int.ofNat 222, Int.negSucc 134,
    Int.ofNat 7, Int.ofNat 208, Int.negSucc 196, Int.ofNat 475, Int.negSucc 311, Int.ofNat 485, Int.negSucc 297, Int.ofNat 194,
    Int.negSucc 187, Int.negSucc 121, Int.negSucc 15, Int.negSucc 107, Int.ofNat 184, Int.ofNat 19, Int.ofNat 179, Int.negSucc 151,
    Int.negSucc 110, Int.ofNat 27, Int.negSucc 48, Int.ofNat 195, Int.negSucc 16, Int.negSucc 185, Int.ofNat 75, Int.ofNat 74,
    Int.negSucc 53, Int.negSucc 13, Int.ofNat 20, Int.negSucc 1, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 181, Int.ofNat 483, Int.negSucc 339, Int.ofNat 433, Int.negSucc 268, Int.ofNat 321, Int.negSucc 147, Int.ofNat 134,
    Int.ofNat 12, Int.negSucc 108, Int.ofNat 165, Int.negSucc 327, Int.ofNat 250, Int.negSucc 387, Int.ofNat 224, Int.negSucc 202,
    Int.ofNat 111, Int.ofNat 93, Int.negSucc 27, Int.ofNat 173, Int.negSucc 137, Int.negSucc 8, Int.negSucc 99, Int.negSucc 8,
    Int.ofNat 84, Int.ofNat 77, Int.ofNat 20, Int.negSucc 182, Int.ofNat 14, Int.ofNat 147, Int.negSucc 52, Int.negSucc 59,
    Int.ofNat 37, Int.ofNat 11, Int.negSucc 14, Int.ofNat 0, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 42, Int.ofNat 111, Int.negSucc 80, Int.ofNat 97, Int.negSucc 64, Int.ofNat 68, Int.negSucc 36, Int.ofNat 21,
    Int.negSucc 1, Int.negSucc 35, Int.ofNat 31, Int.negSucc 78, Int.ofNat 50, Int.negSucc 78, Int.ofNat 48, Int.negSucc 30,
    Int.ofNat 31, Int.ofNat 19, Int.ofNat 3, Int.ofNat 15, Int.negSucc 30, Int.negSucc 3, Int.negSucc 30, Int.ofNat 27,
    Int.ofNat 18, Int.negSucc 7, Int.ofNat 8, Int.negSucc 30, Int.ofNat 2, Int.ofNat 29, Int.negSucc 12, Int.negSucc 12,
    Int.ofNat 8, Int.ofNat 2, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 32, Int.negSucc 86, Int.ofNat 60, Int.negSucc 77, Int.ofNat 48, Int.negSucc 57, Int.ofNat 26, Int.negSucc 24,
    Int.negSucc 0, Int.ofNat 19, Int.negSucc 28, Int.ofNat 57, Int.negSucc 43, Int.ofNat 67, Int.negSucc 39, Int.ofNat 35,
    Int.negSucc 20, Int.negSucc 16, Int.ofNat 3, Int.negSucc 28, Int.ofNat 24, Int.ofNat 1, Int.ofNat 18, Int.negSucc 0,
    Int.negSucc 15, Int.negSucc 12, Int.negSucc 3, Int.ofNat 31, Int.negSucc 2, Int.negSucc 25, Int.ofNat 9, Int.ofNat 10,
    Int.negSucc 6, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5, Int.negSucc 15, Int.ofNat 11, Int.negSucc 13, Int.ofNat 8, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 5, Int.negSucc 4, Int.ofNat 10, Int.negSucc 6, Int.ofNat 10, Int.negSucc 6, Int.ofNat 3,
    Int.negSucc 4, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.ofNat 4, Int.ofNat 0, Int.ofNat 4, Int.negSucc 4,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 4, Int.negSucc 0, Int.negSucc 4, Int.ofNat 1, Int.ofNat 1,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5, Int.ofNat 14, Int.negSucc 10, Int.ofNat 12, Int.negSucc 8, Int.ofNat 9, Int.negSucc 4, Int.ofNat 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 4, Int.negSucc 9, Int.ofNat 7, Int.negSucc 11, Int.ofNat 6, Int.negSucc 5,
    Int.ofNat 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 4, Int.negSucc 4, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 5, Int.ofNat 0, Int.ofNat 4, Int.negSucc 1, Int.negSucc 1,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

def cd_HH_l3b_c6_snd_M : List (List Int) := cd_HH_l3b_c6_snd_p0 ++ cd_HH_l3b_c6_snd_p1 ++ cd_HH_l3b_c6_snd_p2 ++ cd_HH_l3b_c6_snd_p3 ++ cd_HH_l3b_c6_snd_p4 ++ cd_HH_l3b_c6_snd_p5 ++ cd_HH_l3b_c6_snd_p6
def cd_HH_l3b_c6_snd : List (List Int) × Nat := (cd_HH_l3b_c6_snd_M, 5467205341)

def cd_HH_l3b_c6 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l3b_c6_fst, cd_HH_l3b_c6_snd)
theorem cert_cd_HH_l3b_c6 :
    bTube2DPairEq (fBuildCdChunk false false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      cd_HH_l3b_c6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

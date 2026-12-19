import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_E1a4

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_e1l2c5_fst_p0 : List (List Int) := [
  [
    Int.negSucc 492407347, Int.negSucc 2607491534, Int.ofNat 2628701443, Int.negSucc 2408310111, Int.ofNat 1676029331, Int.negSucc 303599329, Int.negSucc 1478826681, Int.ofNat 2996515409,
    Int.negSucc 3410115517, Int.ofNat 2427688804, Int.negSucc 951973631, Int.ofNat 764300427, Int.negSucc 2978509517, Int.ofNat 6380085901, Int.negSucc 7612041840, Int.ofNat 4065442471,
    Int.ofNat 3241143384, Int.negSucc 10832046141, Int.ofNat 15962377264, Int.negSucc 16390179901, Int.ofNat 9881475471, Int.ofNat 2005949957, Int.negSucc 13823619699, Int.ofNat 21883767206,
    Int.negSucc 22311032637, Int.ofNat 7699319920, Int.ofNat 18301873064, Int.negSucc 31448501123, Int.ofNat 14820016356, Int.ofNat 13118968340, Int.negSucc 21648324315, Int.ofNat 8005549569,
    Int.ofNat 6351175968, Int.negSucc 8176039009, Int.ofNat 2587269118, Int.ofNat 1543243814, Int.negSucc 1953936249, Int.ofNat 743915349, Int.ofNat 189902753, Int.negSucc 393282721,
    Int.ofNat 205402661, Int.negSucc 12067791, Int.negSucc 57023392, Int.ofNat 46938272, Int.negSucc 20599760, Int.ofNat 3863703, Int.ofNat 2023804, Int.negSucc 2461587,
    Int.ofNat 1502583, Int.negSucc 696040, Int.ofNat 269242, Int.negSucc 90232, Int.ofNat 25635, Int.negSucc 5007, Int.negSucc 103, Int.ofNat 165
],
  [
    Int.ofNat 1693725187, Int.negSucc 893272996, Int.ofNat 940332483, Int.negSucc 937549370, Int.ofNat 806118140, Int.negSucc 497845058, Int.ofNat 29650725, Int.ofNat 503576018,
    Int.negSucc 1014606551, Int.ofNat 1555895624, Int.negSucc 2330671868, Int.ofNat 3583684541, Int.negSucc 5280297572, Int.ofNat 6592601833, Int.negSucc 6062099039, Int.ofNat 2650924710,
    Int.ofNat 3583124731, Int.negSucc 11095165270, Int.ofNat 16426882959, Int.negSucc 15953878410, Int.ofNat 8739860295, Int.ofNat 3658320541, Int.negSucc 17203771460, Int.ofNat 23007369594,
    Int.negSucc 13137915838, Int.negSucc 6107067012, Int.ofNat 16838079256, Int.negSucc 11085946284, Int.negSucc 559699979, Int.ofNat 5482689181, Int.negSucc 3327144178, Int.ofNat 473028135,
    Int.ofNat 197540070, Int.ofNat 84053286, Int.negSucc 61673388, Int.negSucc 229664801, Int.ofNat 389367476, Int.negSucc 291896659, Int.ofNat 78252334, Int.ofNat 70827394,
    Int.negSucc 100301651, Int.ofNat 63981188, Int.negSucc 23348531, Int.ofNat 1245216, Int.ofNat 5272821, Int.negSucc 4713816, Int.ofNat 2678211, Int.negSucc 1195270,
    Int.ofNat 447870, Int.negSucc 145342, Int.ofNat 41821, Int.negSucc 10947, Int.ofNat 2523, Int.negSucc 49, Int.negSucc 747, Int.ofNat 653
],
  [
    Int.ofNat 2951063587, Int.ofNat 5117933767, Int.negSucc 5133271916, Int.ofNat 4610525605, Int.negSucc 2954873831, Int.negSucc 139612572, Int.ofNat 4189735541, Int.negSucc 7662650178,
    Int.ofNat 8466296622, Int.negSucc 5382767904, Int.negSucc 341827680, Int.ofNat 4917968044, Int.negSucc 4536680545, Int.negSucc 928095672, Int.ofNat 7003379775, Int.negSucc 8616756560,
    Int.ofNat 4497128241, Int.ofNat 3712260407, Int.negSucc 13928180341, Int.ofNat 21743873894, Int.negSucc 20254069029, Int.ofNat 6464276466, Int.ofNat 15499640213, Int.negSucc 35958249031,
    Int.ofNat 38028755269, Int.negSucc 7991552507, Int.negSucc 36281218536, Int.ofNat 49006489510, Int.negSucc 13580692066, Int.negSucc 28620256203, Int.ofNat 32526851275, Int.negSucc 5655865297,
    Int.negSucc 14314987715, Int.ofNat 12126110506, Int.negSucc 1238346847, Int.negSucc 4187483429, Int.ofNat 3082316449, Int.negSucc 397328463, Int.negSucc 895530181, Int.ofNat 775056904,
    Int.negSucc 224449990, Int.negSucc 113615882, Int.ofNat 164542240, Int.negSucc 94330452, Int.ofNat 27656823, Int.ofNat 3479944, Int.negSucc 10038349, Int.ofNat 7424020,
    Int.negSucc 3868072, Int.ofNat 1640505, Int.negSucc 597398, Int.ofNat 191371, Int.negSucc 53105, Int.ofNat 11030, Int.negSucc 519, Int.negSucc 139
],
  [
    Int.negSucc 6147496401, Int.ofNat 2160439192, Int.negSucc 2092500581, Int.ofNat 1746568519, Int.negSucc 902322517, Int.negSucc 490284805, Int.ofNat 2127387418, Int.negSucc 3363705077,
    Int.ofNat 3583764831, Int.negSucc 2844934837, Int.ofNat 2360716903, Int.negSucc 4043316817, Int.ofNat 8679776309, Int.negSucc 14047225794, Int.ofNat 15347681947, Int.negSucc 8344303324,
    Int.negSucc 7094719373, Int.ofNat 25532373924, Int.negSucc 37894310786, Int.ofNat 36054816067, Int.negSucc 17165988605, Int.negSucc 13463345793, Int.ofNat 40953697105, Int.negSucc 46550732062,
    Int.ofNat 23564946920, Int.ofNat 11902745918, Int.negSucc 33363786912, Int.ofNat 28351429836, Int.negSucc 6889374875, Int.negSucc 11850815117, Int.ofNat 16457033997, Int.negSucc 8969369588,
    Int.negSucc 913377232, Int.ofNat 5537631209, Int.negSucc 4325864469, Int.ofNat 1168402142, Int.ofNat 771511564, Int.negSucc 1029980438, Int.ofNat 539982220, Int.negSucc 87183659,
    Int.negSucc 97790539, Int.ofNat 98736472, Int.negSucc 46342822, Int.ofNat 7976429, Int.ofNat 6553548, Int.negSucc 7753781, Int.ofNat 5002197, Int.negSucc 2462648,
    Int.ofNat 1011687, Int.negSucc 359110, Int.ofNat 110570, Int.negSucc 29922, Int.ofNat 8537, Int.negSucc 4084, Int.ofNat 2793, Int.negSucc 1283
],
  [
    Int.negSucc 13371206042, Int.negSucc 3222337897, Int.ofNat 3375740864, Int.negSucc 3310487277, Int.ofNat 2651706104, Int.negSucc 1137598703, Int.negSucc 1065227838, Int.ofNat 3089874560,
    Int.negSucc 3495591852, Int.ofNat 1033482245, Int.ofNat 4203171584, Int.negSucc 10099294553, Int.ofNat 13338044027, Int.negSucc 11598460438, Int.ofNat 5161975352, Int.ofNat 3724476705,
    Int.negSucc 12458251366, Int.ofNat 18261749738, Int.negSucc 17971491291, Int.ofNat 10519961347, Int.ofNat 336969861, Int.negSucc 8568671009, Int.ofNat 10596022168, Int.negSucc 6357906176,
    Int.ofNat 190612990, Int.negSucc 235534438, Int.ofNat 7738349805, Int.negSucc 10081759314, Int.negSucc 1840460375, Int.ofNat 15678251227, Int.negSucc 13764941294, Int.negSucc 725099139,
    Int.ofNat 10251166319, Int.negSucc 7683159063, Int.ofNat 599834364, Int.ofNat 3010509163, Int.negSucc 2483174501, Int.ofNat 729172183, Int.ofNat 336788137, Int.negSucc 502468215,
    Int.ofNat 262823060, Int.negSucc 39755203, Int.negSucc 44400881, Int.ofNat 42492118, Int.negSucc 20313594, Int.ofNat 5056816, Int.ofNat 794679, Int.negSucc 1656887,
    Int.ofNat 1088712, Int.negSucc 516913, Int.ofNat 201180, Int.negSucc 66735, Int.ofNat 18344, Int.negSucc 3395, Int.ofNat 174, Int.negSucc 514
],
  [
    Int.negSucc 8449212515, Int.negSucc 5451936310, Int.ofNat 5568482523, Int.negSucc 5215724550, Int.ofNat 3811444937, Int.negSucc 1056865241, Int.negSucc 2587099600, Int.ofNat 5644703722,
    Int.negSucc 6142755334, Int.ofNat 3050219681, Int.ofNat 2216812922, Int.negSucc 5741419523, Int.ofNat 3652073508, Int.ofNat 3917924311, Int.negSucc 11772366293, Int.ofNat 13764624081,
    Int.negSucc 7491398733, Int.negSucc 5147633500, Int.ofNat 19208617058, Int.negSucc 27372891647, Int.ofNat 22742779195, Int.negSucc 3769881222, Int.negSucc 22677884026, Int.ofNat 41246605468,
    Int.negSucc 34284419381, Int.negSucc 613737309, Int.ofNat 37270626167, Int.negSucc 40952015398, Int.ofNat 9195760239, Int.ofNat 22804998440, Int.negSucc 25335583493, Int.ofNat 6088810911,
    Int.ofNat 8919569746, Int.negSucc 8959676606, Int.ofNat 2169763339, Int.ofNat 1969267625, Int.negSucc 1941965218, Int.ofNat 514618333, Int.ofNat 328192931, Int.negSucc 372641170,
    Int.ofNat 121814883, Int.ofNat 50634731, Int.negSucc 80633107, Int.ofNat 46661306, Int.negSucc 13188548, Int.negSucc 2412001, Int.ofNat 5498535, Int.negSucc 3965737,
    Int.ofNat 2039503, Int.negSucc 856986, Int.ofNat 310372, Int.negSucc 99286, Int.ofNat 27251, Int.negSucc 4917, Int.negSucc 691, Int.ofNat 676
],
  [
    Int.ofNat 12442120406, Int.ofNat 1644456131, Int.negSucc 1808862859, Int.ofNat 1870098640, Int.negSucc 1498763150, Int.ofNat 334413414, Int.ofNat 1735985701, Int.negSucc 4168406337,
    Int.ofNat 5475496872, Int.negSucc 3545806021, Int.negSucc 3156407574, Int.ofNat 13980094750, Int.negSucc 25167831672, Int.ofNat 30778615788, Int.negSucc 25526712727, Int.ofNat 7714282443,
    Int.ofNat 19149418127, Int.negSucc 45541537813, Int.ofNat 58007478401, Int.negSucc 47084309229, Int.ofNat 14842533148, Int.ofNat 25767364344, Int.negSucc 55244009256, Int.ofNat 54558862272,
    Int.negSucc 22333553865, Int.negSucc 15584816167, Int.ofNat 30650460276, Int.negSucc 22634820308, Int.ofNat 10024144777, Int.negSucc 707958473, Int.negSucc 8039376198, Int.ofNat 13037541634,
    Int.negSucc 8761789870, Int.negSucc 579424446, Int.ofNat 5873529289, Int.negSucc 4668473995, Int.ofNat 1122829353, Int.ofNat 1017443596, Int.negSucc 1239302135, Int.ofNat 618173297,
    Int.negSucc 62303396, Int.negSucc 149696918, Int.ofNat 131971732, Int.negSucc 57863161, Int.ofNat 8806637, Int.ofNat 8461425, Int.negSucc 9261907, Int.ofNat 5676377,
    Int.negSucc 2671090, Int.ofNat 1050880, Int.negSucc 357269, Int.ofNat 107087, Int.negSucc 29456, Int.ofNat 8797, Int.negSucc 3843, Int.ofNat 1967
],
  [
    Int.ofNat 18862068855, Int.ofNat 5468506480, Int.negSucc 5456314999, Int.ofNat 4813009801, Int.negSucc 2873265644, Int.negSucc 658342528, Int.ofNat 5063872160, Int.negSucc 8226665431,
    Int.ofNat 7163493424, Int.ofNat 185881666, Int.negSucc 12594866549, Int.ofNat 24578135271, Int.negSucc 28823560554, Int.ofNat 21168367052, Int.negSucc 3753640099, Int.negSucc 16544444792,
    Int.ofNat 31882415236, Int.negSucc 35926751840, Int.ofNat 25915015566, Int.negSucc 5711942224, Int.negSucc 13668691239, Int.ofNat 20143881296, Int.negSucc 10341768031, Int.negSucc 5226319907,
    Int.ofNat 8800440608, Int.ofNat 6617967677, Int.negSucc 24526328714, Int.ofNat 20046008247, Int.ofNat 7334220672, Int.negSucc 28840121264, Int.ofNat 22193804139, Int.ofNat 1455554732,
    Int.negSucc 15994791641, Int.ofNat 12446866526, Int.negSucc 1765133271, Int.negSucc 4324222096, Int.ofNat 4070339384, Int.negSucc 1474238788, Int.negSucc 317873431, Int.ofNat 730071930,
    Int.negSucc 447366045, Int.ofNat 120195324, Int.ofNat 30401519, Int.negSucc 50855753, Int.ofNat 29412754, Int.negSucc 10109898, Int.ofNat 1268510, Int.ofNat 1003600,
    Int.negSucc 930241, Int.ofNat 491214, Int.negSucc 202327, Int.ofNat 69634, Int.negSucc 19086, Int.ofNat 2876, Int.ofNat 466, Int.ofNat 488
]
]

private def st_LHA_e1l2c5_fst_p1 : List (List Int) := [
  [
    Int.ofNat 2981408060, Int.ofNat 1534725074, Int.negSucc 1224020159, Int.ofNat 530734997, Int.ofNat 597712019, Int.negSucc 1856762610, Int.ofNat 2432372115, Int.negSucc 1224160192,
    Int.negSucc 2391687792, Int.ofNat 7484041398, Int.negSucc 11048361475, Int.ofNat 9196845566, Int.negSucc 129045007, Int.negSucc 13149242025, Int.ofNat 23295092399, Int.negSucc 22869242951,
    Int.ofNat 9288866923, Int.ofNat 12759531269, Int.negSucc 32374921790, Int.ofNat 37346409302, Int.negSucc 21572510516, Int.negSucc 9747929700, Int.ofNat 40110062353, Int.negSucc 48205983092,
    Int.ofNat 23813147594, Int.ofNat 17039107940, Int.negSucc 41776578131, Int.ofNat 33376776704, Int.negSucc 5626176560, Int.negSucc 16311761641, Int.ofNat 20498560076, Int.negSucc 11494298127,
    Int.negSucc 79501001, Int.ofNat 6413595916, Int.negSucc 6061185379, Int.ofNat 2523964702, Int.ofNat 309434110, Int.negSucc 1189343908, Int.ofNat 881878891, Int.negSucc 356542399,
    Int.ofNat 34239121, Int.ofNat 67441481, Int.negSucc 58581528, Int.ofNat 27691861, Int.negSucc 7838957, Int.ofNat 127152, Int.ofNat 1440872, Int.negSucc 1073773,
    Int.ofNat 532394, Int.negSucc 212145, Int.ofNat 70225, Int.negSucc 19737, Int.ofNat 6174, Int.negSucc 3755, Int.ofNat 3013, Int.negSucc 1504
],
  [
    Int.negSucc 21233452177, Int.negSucc 6402358258, Int.ofNat 6941987967, Int.negSucc 7148124688, Int.ofNat 6065825650, Int.negSucc 2737620373, Int.negSucc 3081041729, Int.ofNat 10014806276,
    Int.negSucc 14718124917, Int.ofNat 12919395251, Int.negSucc 2006138800, Int.negSucc 16017694213, Int.ofNat 33832786870, Int.negSucc 42111897267, Int.ofNat 34504119111, Int.negSucc 10561402032,
    Int.negSucc 23339707119, Int.ofNat 54130763982, Int.negSucc 66107321904, Int.ofNat 50084993945, Int.negSucc 11309537372, Int.negSucc 31175913630, Int.ofNat 54344442698, Int.negSucc 46237905574,
    Int.ofNat 17167614335, Int.ofNat 8071401253, Int.negSucc 15802831740, Int.ofNat 14794770356, Int.negSucc 15651726171, Int.ofNat 12981957908, Int.negSucc 153289427, Int.negSucc 13297559327,
    Int.ofNat 14079895734, Int.negSucc 4150464802, Int.negSucc 4404258030, Int.ofNat 5566209825, Int.negSucc 2455735296, Int.negSucc 268639086, Int.ofNat 1085114484, Int.negSucc 730130812,
    Int.ofNat 198590267, Int.ofNat 72464417, Int.negSucc 106970235, Int.ofNat 57370000, Int.negSucc 14408587, Int.negSucc 3787864, Int.ofNat 6679779, Int.negSucc 4533103,
    Int.ofNat 2236109, Int.negSucc 905925, Int.ofNat 315074, Int.negSucc 95652, Int.ofNat 25477, Int.negSucc 6451, Int.ofNat 2478, Int.negSucc 1892
],
  [
    Int.negSucc 21544181095, Int.negSucc 5922907703, Int.ofNat 5874133138, Int.negSucc 5106716994, Int.ofNat 2910168975, Int.ofNat 998759315, Int.negSucc 5769041443, Int.ofNat 8998303740,
    Int.negSucc 7386194210, Int.negSucc 1251707464, Int.ofNat 15448313963, Int.negSucc 28999453468, Int.ofNat 33568263767, Int.negSucc 24309160614, Int.ofNat 3503912561, Int.ofNat 20886305093,
    Int.negSucc 38889979773, Int.ofNat 42284087846, Int.negSucc 28910121768, Int.ofNat 4856424673, Int.ofNat 17425813929, Int.negSucc 24084711717, Int.ofNat 10507201003, Int.ofNat 8301510817,
    Int.negSucc 8807762977, Int.negSucc 11341821638, Int.ofNat 26603419659, Int.negSucc 15733234527, Int.negSucc 10958637992, Int.ofNat 26088962156, Int.negSucc 17839353904, Int.negSucc 1155862985,
    Int.ofNat 12449238773, Int.negSucc 10464361804, Int.ofNat 2559129466, Int.ofNat 2740189052, Int.negSucc 3279229634, Int.ofNat 1547623287, Int.negSucc 64670214, Int.negSucc 450592417,
    Int.ofNat 367120117, Int.negSucc 153518681, Int.ofNat 20171572, Int.ofNat 21813858, Int.negSucc 20831571, Int.ofNat 11118336, Int.negSucc 4322143, Int.ofNat 1265372,
    Int.negSucc 259014, Int.ofNat 16600, Int.ofNat 16669, Int.negSucc 10039, Int.ofNat 2419, Int.ofNat 927, Int.negSucc 1130, Int.negSucc 243
],
  [
    Int.negSucc 450012130, Int.ofNat 1976185753, Int.negSucc 2510217860, Int.ofNat 3178036038, Int.negSucc 3502909153, Int.ofNat 2697256897, Int.ofNat 106402336, Int.negSucc 5224223462,
    Int.ofNat 11586603681, Int.negSucc 16346602071, Int.ofNat 15705803894, Int.negSucc 7150410675, Int.negSucc 8002839080, Int.ofNat 23872896598, Int.negSucc 32286214681, Int.ofNat 26823712111,
    Int.negSucc 6683913829, Int.negSucc 20792199049, Int.ofNat 41496467021, Int.negSucc 42171827013, Int.ofNat 19502710441, Int.ofNat 16756722841, Int.negSucc 46516981220, Int.ofNat 48391150904,
    Int.negSucc 18181869281, Int.negSucc 20449576319, Int.ofNat 37150320547, Int.negSucc 26681241805, Int.ofNat 6997388993, Int.ofNat 7585447568, Int.negSucc 14844639454, Int.ofNat 14322933694,
    Int.negSucc 6143614801, Int.negSucc 3565042519, Int.ofNat 7430675449, Int.negSucc 4925047911, Int.ofNat 808565318, Int.ofNat 1383213699, Int.negSucc 1476934796, Int.ofNat 738932789,
    Int.negSucc 114965529, Int.negSucc 134644853, Int.ofNat 136866998, Int.negSucc 69984568, Int.ofNat 20395808, Int.ofNat 389529, Int.negSucc 4698860, Int.ofNat 3487391,
    Int.negSucc 1756956, Int.ofNat 714309, Int.negSucc 246881, Int.ofNat 74579, Int.negSucc 21009, Int.ofNat 7020, Int.negSucc 3601, Int.ofNat 1851
],
  [
    Int.ofNat 18581678007, Int.ofNat 7056038819, Int.negSucc 7401012772, Int.ofNat 7135297440, Int.negSucc 5181130251, Int.ofNat 630494483, Int.ofNat 6380666576, Int.negSucc 13756569832,
    Int.ofNat 17363743306, Int.negSucc 12676929933, Int.negSucc 2017190676, Int.ofNat 22747738695, Int.negSucc 40277194294, Int.ofNat 44816618699, Int.negSucc 31569877501, Int.ofNat 3032809369,
    Int.ofNat 31476745926, Int.negSucc 57825613774, Int.ofNat 62566736240, Int.negSucc 41118100189, Int.ofNat 2693637518, Int.ofNat 32613541716, Int.negSucc 45638274163, Int.ofNat 33510453099,
    Int.negSucc 12633758040, Int.ofNat 404320721, Int.ofNat 3586726727, Int.negSucc 10287979978, Int.ofNat 19546357451, Int.negSucc 18908250731, Int.ofNat 4201373208, Int.ofNat 11762991853,
    Int.negSucc 15230943885, Int.ofNat 7053247273, Int.ofNat 2087230498, Int.negSucc 5226344293, Int.ofNat 3428787042, Int.negSucc 729981164, Int.negSucc 640798192, Int.ofNat 736711979,
    Int.negSucc 371415677, Int.ofNat 77438475, Int.ofNat 34007674, Int.negSucc 40021364, Int.ofNat 19680525, Int.negSucc 5144945, Int.negSucc 368039, Int.ofNat 1244041,
    Int.negSucc 818972, Int.ofNat 376190, Int.negSucc 140613, Int.ofNat 44469, Int.negSucc 11416, Int.ofNat 2326, Int.negSucc 1039, Int.ofNat 1592
],
  [
    Int.ofNat 11350913999, Int.ofNat 1669825313, Int.negSucc 1055240650, Int.negSucc 284594099, Int.ofNat 2498135358, Int.negSucc 5179719716, Int.ofNat 7003098746, Int.negSucc 5821993471,
    Int.negSucc 346256805, Int.ofNat 11528521681, Int.negSucc 24284870490, Int.ofNat 32231907894, Int.negSucc 29359247340, Int.ofNat 14301747485, Int.ofNat 7940359311, Int.negSucc 28386842814,
    Int.ofNat 38457679482, Int.negSucc 33797740387, Int.ofNat 16795124803, Int.ofNat 3554455649, Int.negSucc 15991413964, Int.ofNat 13820486992, Int.negSucc 583985829, Int.negSucc 9920116613,
    Int.ofNat 4442472726, Int.ofNat 13953120287, Int.negSucc 25693142577, Int.ofNat 16251344188, Int.ofNat 6447420391, Int.negSucc 21606716771, Int.ofNat 18324755080, Int.negSucc 3798464816,
    Int.negSucc 7859354795, Int.ofNat 9615406608, Int.negSucc 4602563836, Int.negSucc 537026078, Int.ofNat 2406447740, Int.negSucc 1747147407, Int.ofNat 546256315, Int.ofNat 132911595,
    Int.negSucc 263591340, Int.ofNat 162920584, Int.negSucc 54262482, Int.ofNat 1532810, Int.ofNat 10759222, Int.negSucc 8220740, Int.ofNat 4008622, Int.negSucc 1502701,
    Int.ofNat 456307, Int.negSucc 112740, Int.ofNat 20719, Int.negSucc 1901, Int.ofNat 640, Int.negSucc 1632, Int.ofNat 1414, Int.negSucc 74
],
  [
    Int.negSucc 3158213727, Int.negSucc 5642063382, Int.ofNat 6482766023, Int.negSucc 7291244307, Int.ofNat 7076035587, Int.negSucc 4529591681, Int.negSucc 1377522766, Int.ofNat 10357452567,
    Int.negSucc 19877139632, Int.ofNat 25333654546, Int.negSucc 22026268848, Int.ofNat 8345312089, Int.ofNat 11984341616, Int.negSucc 30845136452, Int.ofNat 39401329891, Int.negSucc 31718440316,
    Int.ofNat 7733882606, Int.ofNat 23615760950, Int.negSucc 45684614439, Int.ofNat 44118872615, Int.negSucc 17346174150, Int.negSucc 21775530793, Int.ofNat 49982557343, Int.negSucc 45101151789,
    Int.ofNat 9054524590, Int.ofNat 25604067690, Int.negSucc 30899431477, Int.ofNat 15975047556, Int.negSucc 5065692810, Int.ofNat 704661352, Int.ofNat 7262132245, Int.negSucc 14925202658,
    Int.ofNat 11426996132, Int.ofNat 256833399, Int.negSucc 7841471531, Int.ofNat 6720994793, Int.negSucc 1876829958, Int.negSucc 1346238418, Int.ofNat 1858746874, Int.negSucc 1030675464,
    Int.ofNat 193562903, Int.ofNat 175110713, Int.negSucc 192407036, Int.ofNat 100570726, Int.negSucc 28746937, Int.negSucc 1916906, Int.ofNat 8074587, Int.negSucc 5889246,
    Int.ofNat 2980795, Int.negSucc 1224847, Int.ofNat 430460, Int.negSucc 132578, Int.ofNat 36855, Int.negSucc 10468, Int.ofNat 4061, Int.negSucc 2045
],
  [
    Int.negSucc 15457624198, Int.negSucc 7838041858, Int.ofNat 8242063746, Int.negSucc 7937242853, Int.ofNat 5680006217, Int.negSucc 386009989, Int.negSucc 7878060734, Int.ofNat 16838023027,
    Int.negSucc 21887200391, Int.ofNat 17659166723, Int.negSucc 1473153269, Int.negSucc 22733700760, Int.ofNat 44189661629, Int.negSucc 50863559238, Int.ofNat 36132394722, Int.negSucc 2786776735,
    Int.negSucc 35779298840, Int.ofNat 61321642562, Int.negSucc 61535594403, Int.ofNat 34812705436, Int.ofNat 7201922435, Int.negSucc 37118488021, Int.ofNat 33749168733, Int.negSucc 14078221845,
    Int.ofNat 11185750683, Int.negSucc 19668661759, Int.ofNat 7947500671, Int.ofNat 20741307646, Int.negSucc 31480717341, Int.ofNat 14753060999, Int.ofNat 5316004823, Int.negSucc 11488292451,
    Int.ofNat 8147384144, Int.negSucc 3553536671, Int.ofNat 107347655, Int.ofNat 1822176171, Int.negSucc 2010297667, Int.ofNat 1212810630, Int.negSucc 401777022, Int.negSucc 80018894,
    Int.ofNat 260758645, Int.negSucc 236014098, Int.ofNat 131128406, Int.negSucc 43066749, Int.negSucc 972470, Int.ofNat 13418922, Int.negSucc 11693521, Int.ofNat 6857224,
    Int.negSucc 3227723, Int.ofNat 1293469, Int.negSucc 451108, Int.ofNat 140428, Int.negSucc 40513, Int.ofNat 10949, Int.negSucc 2187, Int.negSucc 831
]
]

private def st_LHA_e1l2c5_fst_p2 : List (List Int) := [
  [
    Int.ofNat 17915052, Int.ofNat 1577760989, Int.negSucc 2764479640, Int.ofNat 4797049352, Int.negSucc 7457397193, Int.ofNat 9806769023, Int.negSucc 9954846769, Int.ofNat 5547799739,
    Int.ofNat 4893752145, Int.negSucc 19799636341, Int.ofNat 33163117634, Int.negSucc 37026965064, Int.ofNat 26820242305, Int.negSucc 4918958727, Int.negSucc 19339646428, Int.ofNat 34544737245,
    Int.negSucc 35314057134, Int.ofNat 23638546519, Int.negSucc 5122368455, Int.negSucc 8953601265, Int.ofNat 7766871899, Int.ofNat 986758641, Int.negSucc 857924698, Int.negSucc 3583243248,
    Int.ofNat 596693887, Int.negSucc 2468219991, Int.ofNat 18999368948, Int.negSucc 25136368297, Int.ofNat 1072594689, Int.ofNat 26980053097, Int.negSucc 25497682221, Int.ofNat 1995268481,
    Int.ofNat 13892277693, Int.negSucc 11592941985, Int.ofNat 2051035436, Int.ofNat 3528955975, Int.negSucc 3392219504, Int.ofNat 1015928945, Int.ofNat 581091761, Int.negSucc 754936609,
    Int.ofNat 298039241, Int.ofNat 51557538, Int.negSucc 134255661, Int.ofNat 84873646, Int.negSucc 25559166, Int.negSucc 4179872, Int.ofNat 10424277, Int.negSucc 7605646,
    Int.ofNat 3930828, Int.negSucc 1645780, Int.ofNat 587530, Int.negSucc 184382, Int.ofNat 50902, Int.negSucc 11554, Int.ofNat 1639, Int.negSucc 351
],
  [
    Int.ofNat 13019246617, Int.ofNat 10159502363, Int.negSucc 11211305898, Int.ofNat 11897270420, Int.negSucc 10572427888, Int.ofNat 5407632585, Int.ofNat 4466730261, Int.negSucc 17440704694,
    Int.ofNat 28490741981, Int.negSucc 30744813537, Int.ofNat 19852657534, Int.ofNat 2129599718, Int.negSucc 26514230308, Int.ofNat 42177929821, Int.negSucc 42131576905, Int.ofNat 25818062246,
    Int.ofNat 3184034122, Int.negSucc 34583916990, Int.ofNat 51170593582, Int.negSucc 43675741958, Int.ofNat 17893085334, Int.ofNat 17709731964, Int.negSucc 49029560497, Int.ofNat 49212162730,
    Int.negSucc 13742689816, Int.negSucc 17813964998, Int.ofNat 18032045097, Int.negSucc 11629082962, Int.ofNat 20224747372, Int.negSucc 20790976567, Int.negSucc 4110588746, Int.ofNat 28073638839,
    Int.negSucc 23366766205, Int.ofNat 657430295, Int.ofNat 13648137264, Int.negSucc 11576892981, Int.ofNat 2835004639, Int.ofNat 2879959606, Int.negSucc 3541853454, Int.ofNat 1734077977,
    Int.negSucc 90663233, Int.negSucc 513165013, Int.ofNat 431601620, Int.negSucc 191853230, Int.ofNat 34727418, Int.ofNat 21804931, Int.negSucc 26027390, Int.ofNat 16095089,
    Int.negSucc 7545604, Int.ofNat 2941219, Int.negSucc 990211, Int.ofNat 294476, Int.negSucc 78654, Int.ofNat 20040, Int.negSucc 5766, Int.ofNat 2333
],
  [
    Int.negSucc 2691622473, Int.negSucc 906865011, Int.ofNat 1415373260, Int.negSucc 2343384714, Int.ofNat 3595203288, Int.negSucc 4790522887, Int.ofNat 5196417202, Int.negSucc 3839986260,
    Int.ofNat 180807995, Int.ofNat 5194256002, Int.negSucc 10735043173, Int.ofNat 14433795788, Int.negSucc 14633346060, Int.ofNat 11147683504, Int.negSucc 4553830354, Int.negSucc 4681552608,
    Int.ofNat 14130087810, Int.negSucc 20031776618, Int.ofNat 20920492254, Int.negSucc 15193672406, Int.ofNat 1322155120, Int.ofNat 12769850301, Int.negSucc 15200062695, Int.ofNat 8454544769,
    Int.negSucc 3149272419, Int.ofNat 499471547, Int.ofNat 122864223, Int.ofNat 4781600890, Int.negSucc 7827594005, Int.negSucc 3019891815, Int.ofNat 18295588559, Int.negSucc 16632192037,
    Int.negSucc 1369773800, Int.ofNat 14737738242, Int.negSucc 12363367493, Int.ofNat 2194950906, Int.ofNat 4600418945, Int.negSucc 5109625158, Int.ofNat 2439519434, Int.ofNat 1117211,
    Int.negSucc 943452273, Int.ofNat 800588928, Int.negSucc 368953290, Int.ofNat 72135839, Int.ofNat 41305945, Int.negSucc 53219180, Int.ofNat 34397620, Int.negSucc 16699848,
    Int.ofNat 6726594, Int.negSucc 2334325, Int.ofNat 711409, Int.negSucc 194483, Int.ofNat 49712, Int.negSucc 13312, Int.ofNat 3503, Int.ofNat 231
],
  [
    Int.ofNat 13306783518, Int.ofNat 5287723772, Int.negSucc 5536021278, Int.ofNat 5323512575, Int.negSucc 3892429574, Int.ofNat 616437724, Int.ofNat 4378065523, Int.negSucc 9667897080,
    Int.ofNat 12478030512, Int.negSucc 9308587643, Int.negSucc 1883150268, Int.ofNat 18307061437, Int.negSucc 31729605374, Int.ofNat 32762337452, Int.negSucc 16645971777, Int.negSucc 12038373171,
    Int.ofNat 38593921175, Int.negSucc 47116292057, Int.ofNat 32099351299, Int.ofNat 652901928, Int.negSucc 34276564845, Int.ofNat 39877693255, Int.negSucc 5235900720, Int.negSucc 30088964178,
    Int.ofNat 16654559937, Int.ofNat 23988189704, Int.negSucc 26077075930, Int.negSucc 12882305636, Int.ofNat 30150948016, Int.negSucc 2935066582, Int.negSucc 23485281360, Int.ofNat 15386833826,
    Int.ofNat 7597448605, Int.negSucc 15595507929, Int.ofNat 6971500079, Int.ofNat 3265405107, Int.negSucc 6367323963, Int.ofNat 3824843132, Int.negSucc 351676844, Int.negSucc 1325382533,
    Int.ofNat 1240481534, Int.negSucc 561514246, Int.ofNat 73186169, Int.ofNat 99312677, Int.negSucc 100245382, Int.ofNat 57236605, Int.negSucc 23844608, Int.ofNat 7652820,
    Int.negSucc 1822623, Int.ofNat 230216, Int.ofNat 49597, Int.negSucc 45652, Int.ofNat 17904, Int.negSucc 3846, Int.ofNat 333, Int.negSucc 597
],
  [
    Int.negSucc 24980160248, Int.negSucc 14223042128, Int.ofNat 16446089042, Int.negSucc 18823499681, Int.ofNat 19324749969, Int.negSucc 15206139631, Int.ofNat 4080777492, Int.ofNat 14077720842,
    Int.negSucc 35177929933, Int.ofNat 50190874542, Int.negSucc 47644568460, Int.ofNat 22099184935, Int.ofNat 18492397608, Int.negSucc 55650370049, Int.ofNat 68852877801, Int.negSucc 46424995667,
    Int.negSucc 1847511794, Int.ofNat 48880075968, Int.negSucc 69553880609, Int.ofNat 46391376700, Int.ofNat 17674174046, Int.negSucc 70365698477, Int.ofNat 52074308737, Int.ofNat 8793509945,
    Int.negSucc 28688502807, Int.ofNat 4630546474, Int.negSucc 4296394718, Int.ofNat 31135918534, Int.negSucc 24935383367, Int.negSucc 18578766548, Int.ofNat 40586078574, Int.negSucc 17679962124,
    Int.negSucc 13955772620, Int.ofNat 21275089800, Int.negSucc 8644393981, Int.negSucc 4204136680, Int.ofNat 7549873184, Int.negSucc 4058369637, Int.negSucc 78376112, Int.ofNat 1693543080,
    Int.negSucc 1284554320, Int.ofNat 433818336, Int.ofNat 49942781, Int.negSucc 160752869, Int.ofNat 114320654, Int.negSucc 51649780, Int.ofNat 15759662, Int.negSucc 2418536,
    Int.negSucc 700904, Int.ofNat 770501, Int.negSucc 388301, Int.ofNat 147002, Int.negSucc 44571, Int.ofNat 8869, Int.ofNat 171, Int.negSucc 193
],
  [
    Int.ofNat 15425815905, Int.ofNat 1205686738, Int.negSucc 2690151740, Int.ofNat 5458076050, Int.negSucc 9719420565, Int.ofNat 14856950104, Int.negSucc 18763520594, Int.ofNat 17959612902,
    Int.negSucc 8551642081, Int.negSucc 10579382415, Int.ofNat 33535977601, Int.negSucc 48838563178, Int.ofNat 46683346340, Int.negSucc 24822069086, Int.negSucc 7788303565, Int.ofNat 34261344046,
    Int.negSucc 43978420630, Int.ofNat 37037319252, Int.negSucc 16711669646, Int.negSucc 2559919536, Int.negSucc 546504088, Int.ofNat 13864876902, Int.negSucc 293302161, Int.negSucc 31831396971,
    Int.ofNat 37544341984, Int.negSucc 17403263190, Int.ofNat 6021080856, Int.ofNat 903933056, Int.negSucc 23857462048, Int.ofNat 40465078879, Int.negSucc 20637619622, Int.negSucc 16685045044,
    Int.ofNat 31474847885, Int.negSucc 16822824548, Int.negSucc 3963912731, Int.ofNat 12363683923, Int.negSucc 8505605794, Int.ofNat 1433211368, Int.ofNat 2443177691, Int.negSucc 2532770026,
    Int.ofNat 1150783717, Int.negSucc 98814817, Int.negSucc 256221868, Int.ofNat 227908319, Int.negSucc 115167773, Int.ofNat 37776030, Int.negSucc 5688685, Int.negSucc 2284609,
    Int.ofNat 2395607, Int.negSucc 1253069, Int.ofNat 494480, Int.negSucc 162939, Int.ofNat 44760, Int.negSucc 9284, Int.ofNat 1634, Int.negSucc 1941
],
  [
    Int.ofNat 1862338210, Int.ofNat 9833028778, Int.negSucc 10969626572, Int.ofNat 11875133899, Int.negSucc 10855833685, Int.ofNat 5868606992, Int.ofNat 4334569651, Int.negSucc 18777970209,
    Int.ofNat 32786471560, Int.negSucc 38464835936, Int.ofNat 29451131028, Int.negSucc 6502810884, Int.negSucc 21314266156, Int.ofNat 40418992262, Int.negSucc 40954906320, Int.ofNat 23706523839,
    Int.ofNat 2712004237, Int.negSucc 26420237049, Int.ofNat 32875733104, Int.negSucc 16522987638, Int.negSucc 7424650995, Int.ofNat 20313360883, Int.negSucc 21018738086, Int.ofNat 16080218349,
    Int.negSucc 7427396605, Int.negSucc 3148983897, Int.ofNat 15011721772, Int.negSucc 27598624465, Int.ofNat 28732213580, Int.negSucc 6205076689, Int.negSucc 24705361811, Int.ofNat 33294541295,
    Int.negSucc 13867068355, Int.negSucc 9746829526, Int.ofNat 17101552149, Int.negSucc 9762203044, Int.ofNat 83713792, Int.ofNat 4309336724, Int.negSucc 3665846229, Int.ofNat 1403779190,
    Int.ofNat 117193668, Int.negSucc 526312850, Int.ofNat 382582387, Int.negSucc 166137109, Int.ofNat 39781739, Int.ofNat 4707460, Int.negSucc 10724604, Int.ofNat 6754353,
    Int.negSucc 3038262, Int.ofNat 1106122, Int.negSucc 341310, Int.ofNat 92797, Int.negSucc 22929, Int.ofNat 6939, Int.negSucc 3537, Int.ofNat 1871
],
  [
    Int.negSucc 6130464971, Int.negSucc 1644314558, Int.ofNat 2337314409, Int.negSucc 3548556268, Int.ofNat 5167635152, Int.negSucc 6672381121, Int.ofNat 7092584716, Int.negSucc 5048137003,
    Int.negSucc 602921166, Int.ofNat 8929544251, Int.negSucc 16202431508, Int.ofNat 18229758862, Int.negSucc 13330127223, Int.ofNat 4000971458, Int.ofNat 3819129401, Int.negSucc 6338326441,
    Int.ofNat 6025333826, Int.negSucc 6377725147, Int.ofNat 8691957596, Int.negSucc 16033156837, Int.ofNat 25232231479, Int.negSucc 18182315615, Int.negSucc 11926362743, Int.ofNat 35557645058,
    Int.negSucc 25039881092, Int.ofNat 1103137864, Int.ofNat 1555344259, Int.ofNat 7781130850, Int.ofNat 1386389079, Int.negSucc 23151796837, Int.ofNat 25659635601, Int.negSucc 3370248728,
    Int.negSucc 17693583693, Int.ofNat 18541334686, Int.negSucc 5741694452, Int.negSucc 5014291012, Int.ofNat 7091508453, Int.negSucc 3741948149, Int.ofNat 206579765, Int.ofNat 1221031140,
    Int.negSucc 1033302608, Int.ofNat 431803899, Int.negSucc 51214418, Int.negSucc 64837752, Int.ofNat 58003213, Int.negSucc 28025989, Int.ofNat 8691107, Int.negSucc 1240334,
    Int.negSucc 467236, Int.ofNat 473300, Int.negSucc 237406, Int.ofNat 88335, Int.negSucc 25691, Int.ofNat 4309, Int.ofNat 291, Int.ofNat 859
]
]

private def st_LHA_e1l2c5_fst_p3 : List (List Int) := [
  [
    Int.ofNat 1448688343, Int.ofNat 1018631569, Int.negSucc 963204286, Int.ofNat 703651117, Int.negSucc 139464088, Int.negSucc 812268166, Int.ofNat 2011444527, Int.negSucc 3040874803,
    Int.ofNat 3591585499, Int.negSucc 3134340262, Int.ofNat 492210958, Int.ofNat 4642438091, Int.negSucc 10545623380, Int.ofNat 14287066064, Int.negSucc 11877956444, Int.ofNat 1138618786,
    Int.ofNat 12671168303, Int.negSucc 21207351333, Int.ofNat 21087533457, Int.negSucc 8947944811, Int.negSucc 14983559687, Int.ofNat 29280328924, Int.negSucc 11847008038, Int.negSucc 16711197491,
    Int.ofNat 18100085234, Int.ofNat 1303677364, Int.negSucc 7750726396, Int.ofNat 825948692, Int.negSucc 2208142569, Int.ofNat 8797935520, Int.negSucc 3787167899, Int.negSucc 8407019317,
    Int.ofNat 11320871374, Int.negSucc 3254334477, Int.negSucc 4723750138, Int.ofNat 5986899004, Int.negSucc 2729891501, Int.negSucc 523207308, Int.ofNat 1679584332, Int.negSucc 1199999170,
    Int.ofNat 356226818, Int.ofNat 114091999, Int.negSucc 193620746, Int.ofNat 118559312, Int.negSucc 42522300, Int.ofNat 4282622, Int.ofNat 6255729, Int.negSucc 5590013,
    Int.ofNat 3031410, Int.negSucc 1296217, Int.ofNat 463403, Int.negSucc 143052, Int.ofNat 39040, Int.negSucc 8991, Int.ofNat 1693, Int.negSucc 600
],
  [
    Int.negSucc 18301702521, Int.negSucc 7386234181, Int.ofNat 8777526698, Int.negSucc 10528247624, Int.ofNat 11741867081, Int.negSucc 11000359212, Int.ofNat 6810545599, Int.ofNat 1311678819,
    Int.negSucc 12134124601, Int.ofNat 22439467217, Int.negSucc 27361542619, Int.ofNat 23026603152, Int.negSucc 9600856632, Int.negSucc 8976930448, Int.ofNat 25938168076, Int.negSucc 32632993950,
    Int.ofNat 24335006254, Int.negSucc 4873326564, Int.negSucc 16658823720, Int.ofNat 28173802410, Int.negSucc 18420151267, Int.negSucc 7296507856, Int.ofNat 24044418929, Int.negSucc 15844574365,
    Int.negSucc 4462657689, Int.ofNat 15004719257, Int.negSucc 10352529244, Int.ofNat 549376790, Int.ofNat 3899303961, Int.negSucc 1747398003, Int.negSucc 733604452, Int.negSucc 479395934,
    Int.ofNat 2571958920, Int.negSucc 2053427708, Int.negSucc 83732748, Int.ofNat 1290179197, Int.negSucc 1100955031, Int.ofNat 445535790, Int.ofNat 39741692, Int.negSucc 226707153,
    Int.ofNat 192558468, Int.negSucc 84617833, Int.ofNat 10580142, Int.ofNat 13600899, Int.negSucc 13631764, Int.ofNat 8105069, Int.negSucc 3522081, Int.ofNat 1156050,
    Int.negSucc 300450, Int.ofNat 51773, Int.ofNat 5105, Int.negSucc 6451, Int.ofNat 1980, Int.negSucc 594, Int.ofNat 310, Int.negSucc 316
],
  [
    Int.ofNat 10928782497, Int.negSucc 2933667594, Int.ofNat 2876158788, Int.negSucc 2321718983, Int.ofNat 588941442, Int.ofNat 2927898916, Int.negSucc 8169416291, Int.ofNat 14012638364,
    Int.negSucc 18085999796, Int.ofNat 17037944366, Int.negSucc 8396005958, Int.negSucc 6634802040, Int.ofNat 22489247775, Int.negSucc 31440961831, Int.ofNat 27185995667, Int.negSucc 9506647224,
    Int.negSucc 13443590160, Int.ofNat 30124780883, Int.negSucc 32063811169, Int.ofNat 15690404596, Int.ofNat 11918185314, Int.negSucc 28692087741, Int.ofNat 18805685248, Int.ofNat 1328947218,
    Int.negSucc 4838155812, Int.negSucc 3177559557, Int.negSucc 781733053, Int.ofNat 13375677587, Int.negSucc 12219001361, Int.negSucc 2421947648, Int.ofNat 10175589574, Int.negSucc 4752415727,
    Int.negSucc 2196858101, Int.ofNat 2902382607, Int.negSucc 359149286, Int.negSucc 1055595060, Int.ofNat 761433583, Int.ofNat 33014446, Int.negSucc 457279971, Int.ofNat 371038122,
    Int.negSucc 89917900, Int.negSucc 82718224, Int.ofNat 100499864, Int.negSucc 55650021, Int.ofNat 16219927, Int.ofNat 2193591, Int.negSucc 6188586, Int.ofNat 4580503,
    Int.negSucc 2376724, Int.ofNat 1006933, Int.negSucc 364557, Int.ofNat 114061, Int.negSucc 31649, Int.ofNat 7441, Int.negSucc 796, Int.negSucc 449
],
  [
    Int.ofNat 6952405426, Int.ofNat 1392740258, Int.negSucc 2217231421, Int.ofNat 3727324795, Int.negSucc 5858019224, Int.ofNat 8059772296, Int.negSucc 9173375808, Int.ofNat 7576212416,
    Int.negSucc 1762730370, Int.negSucc 8262401596, Int.ofNat 19586729099, Int.negSucc 26991127598, Int.ofNat 25617997796, Int.negSucc 13892158408, Int.negSucc 4471981945, Int.ofNat 21574759215,
    Int.negSucc 30203145375, Int.ofNat 27040742236, Int.negSucc 13103774079, Int.negSucc 3806180750, Int.ofNat 11883442707, Int.negSucc 8350568443, Int.ofNat 2579891676, Int.negSucc 1764147187,
    Int.ofNat 4712527476, Int.negSucc 8702101107, Int.ofNat 9318544587, Int.negSucc 839377178, Int.negSucc 11862838037, Int.ofNat 14340280109, Int.negSucc 3350003903, Int.negSucc 7688477780,
    Int.ofNat 8111917464, Int.negSucc 1693461838, Int.negSucc 2908781867, Int.ofNat 2919457642, Int.negSucc 826621301, Int.negSucc 676518620, Int.ofNat 874599874, Int.negSucc 394438950,
    Int.negSucc 30791394, Int.ofNat 162193333, Int.negSucc 117092367, Int.ofNat 44557869, Int.negSucc 2595260, Int.negSucc 10150015, Int.ofNat 9128812, Int.negSucc 5173185,
    Int.ofNat 2301348, Int.negSucc 864243, Int.ofNat 280996, Int.negSucc 80354, Int.ofNat 21252, Int.negSucc 5327, Int.ofNat 1192, Int.negSucc 480
],
  [
    Int.ofNat 21819805493, Int.ofNat 12671326115, Int.negSucc 14499255617, Int.ofNat 16367470798, Int.negSucc 16464939103, Int.ofNat 12508437849, Int.negSucc 2707885291, Int.negSucc 12541129282,
    Int.ofNat 29219135068, Int.negSucc 39856291622, Int.ofNat 36563825035, Int.negSucc 16857111595, Int.negSucc 12392259588, Int.ofNat 38016229604, Int.negSucc 47542886139, Int.ofNat 34930771605,
    Int.negSucc 4895066220, Int.negSucc 27493074478, Int.ofNat 44250986109, Int.negSucc 32841911286, Int.negSucc 3705459907, Int.ofNat 38118521824, Int.negSucc 38402895578, Int.ofNat 8450802982,
    Int.ofNat 14667175849, Int.negSucc 13604714279, Int.ofNat 8659465128, Int.negSucc 14361659102, Int.ofNat 15363030579, Int.ofNat 1164158000, Int.negSucc 19918094562, Int.ofNat 19956040736,
    Int.negSucc 3597234155, Int.negSucc 10288923816, Int.ofNat 10991460224, Int.negSucc 3603437519, Int.negSucc 2403688896, Int.ofNat 3503230349, Int.negSucc 1796145411, Int.ofNat 108696566,
    Int.ofNat 533907343, Int.negSucc 455160891, Int.ofNat 200356274, Int.negSucc 32565003, Int.negSucc 25958924, Int.ofNat 28676999, Int.negSucc 17139688, Int.ofNat 7725957,
    Int.negSucc 2870447, Int.ofNat 917198, Int.negSucc 255409, Int.ofNat 62536, Int.negSucc 15242, Int.ofNat 5316, Int.negSucc 2758, Int.ofNat 994
],
  [
    Int.negSucc 22975439037, Int.negSucc 2707646385, Int.ofNat 3843892124, Int.negSucc 5798095973, Int.ofNat 8478697513, Int.negSucc 11355754616, Int.ofNat 13171715310, Int.negSucc 12135984354,
    Int.ofNat 6621196226, Int.ofNat 3601080068, Int.negSucc 15815482728, Int.ofNat 24719332822, Int.negSucc 25470579743, Int.ofNat 16436704221, Int.negSucc 525752433, Int.negSucc 15067597162,
    Int.ofNat 23009218806, Int.negSucc 20369560818, Int.ofNat 9151705350, Int.ofNat 3092767971, Int.negSucc 6003762712, Int.negSucc 1005976408, Int.ofNat 4556299649, Int.ofNat 4471795027,
    Int.negSucc 16930215357, Int.ofNat 18036650733, Int.negSucc 6016879355, Int.negSucc 8153236963, Int.ofNat 14644907747, Int.negSucc 12759914284, Int.ofNat 6299193924, Int.ofNat 1947115390,
    Int.negSucc 8475277310, Int.ofNat 8881860783, Int.negSucc 3380814743, Int.negSucc 2408852076, Int.ofNat 4131696406, Int.negSucc 2502150446, Int.ofNat 387193016, Int.ofNat 662580955,
    Int.negSucc 728909895, Int.ofNat 409864183, Int.negSucc 120790685, Int.negSucc 18529887, Int.ofNat 49842715, Int.negSucc 38526728, Int.ofNat 21229006, Int.negSucc 9532174,
    Int.ofNat 3697557, Int.negSucc 1273893, Int.ofNat 390886, Int.negSucc 109233, Int.ofNat 29787, Int.negSucc 8347, Int.ofNat 2173, Int.ofNat 445
],
  [
    Int.negSucc 7234082884, Int.negSucc 5354744013, Int.ofNat 6329594336, Int.negSucc 7505103576, Int.ofNat 8149228508, Int.negSucc 7133353165, Int.ofNat 3310084060, Int.ofNat 3722763482,
    Int.negSucc 12822744216, Int.ofNat 20648180189, Int.negSucc 22502617910, Int.ofNat 15638819905, Int.negSucc 2001827355, Int.negSucc 12454535947, Int.ofNat 20583978641, Int.negSucc 18362421007,
    Int.ofNat 8456824207, Int.ofNat 2657851242, Int.negSucc 9270673295, Int.ofNat 5943502169, Int.ofNat 6575530789, Int.negSucc 13000975497, Int.ofNat 2101825805, Int.ofNat 9511074902,
    Int.negSucc 3009046432, Int.negSucc 6144810400, Int.negSucc 3725558634, Int.ofNat 17538781138, Int.negSucc 10125523782, Int.negSucc 9175548345, Int.ofNat 15003744769, Int.negSucc 5494396849,
    Int.negSucc 3428847490, Int.ofNat 4397767495, Int.negSucc 1686396283, Int.negSucc 148471609, Int.ofNat 412304200, Int.negSucc 37372438, Int.negSucc 178747137, Int.ofNat 57453043,
    Int.ofNat 133065099, Int.negSucc 178119974, Int.ofNat 107480666, Int.negSucc 26670795, Int.negSucc 16189319, Int.ofNat 25148805, Int.negSucc 18763581, Int.ofNat 10375012,
    Int.negSucc 4726182, Int.ofNat 1841182, Int.negSucc 625040, Int.ofNat 189938, Int.negSucc 52168, Int.ofNat 12336, Int.negSucc 2156, Int.ofNat 41
],
  [
    Int.negSucc 6901679172, Int.negSucc 5655162526, Int.ofNat 6147735804, Int.negSucc 6421645895, Int.ofNat 5536181442, Int.negSucc 2524203195, Int.negSucc 2945596344, Int.ofNat 9828595159,
    Int.negSucc 15154913839, Int.ofNat 15214541734, Int.negSucc 8476497713, Int.negSucc 2916718730, Int.ofNat 14039474841, Int.negSucc 19607563408, Int.ofNat 17761776044, Int.negSucc 10112040230,
    Int.negSucc 2148644931, Int.ofNat 15287108173, Int.negSucc 20768967304, Int.ofNat 16860398786, Int.negSucc 9498559694, Int.negSucc 3610112427, Int.ofNat 22234983508, Int.negSucc 25393601509,
    Int.ofNat 4354192689, Int.ofNat 11486650346, Int.negSucc 4047083683, Int.negSucc 1298353214, Int.negSucc 11234047341, Int.ofNat 16933266704, Int.negSucc 53337566, Int.negSucc 17370495219,
    Int.ofNat 14365134622, Int.ofNat 418967786, Int.negSucc 8918033388, Int.ofNat 6863247491, Int.negSucc 1055494751, Int.negSucc 2394934205, Int.ofNat 2427601993, Int.negSucc 956648719,
    Int.negSucc 180375969, Int.ofNat 489345730, Int.negSucc 334593816, Int.ofNat 119939546, Int.ofNat 325314, Int.negSucc 34273072, Int.ofNat 29016499, Int.negSucc 16329099,
    Int.ofNat 7326089, Int.negSucc 2776295, Int.ofNat 916603, Int.negSucc 270060, Int.ofNat 71491, Int.negSucc 17382, Int.ofNat 4147, Int.negSucc 1188
]
]

private def st_LHA_e1l2c5_fst_p4 : List (List Int) := [
  [
    Int.ofNat 18712548909, Int.ofNat 5806084088, Int.negSucc 6857531571, Int.ofNat 8279234449, Int.negSucc 9313846437, Int.ofNat 8853171512, Int.negSucc 5831910689, Int.negSucc 188401352,
    Int.ofNat 8083108911, Int.negSucc 14734833181, Int.ofNat 16447220544, Int.negSucc 11391082878, Int.ofNat 1319235297, Int.ofNat 8735930111, Int.negSucc 13628309192, Int.ofNat 11228326983,
    Int.negSucc 2720012857, Int.negSucc 6965071858, Int.ofNat 10329718046, Int.negSucc 4263958883, Int.negSucc 6540320833, Int.ofNat 14154074390, Int.negSucc 10860084726, Int.negSucc 3552786716,
    Int.ofNat 13771560001, Int.negSucc 7386017520, Int.negSucc 1442938821, Int.negSucc 4358929777, Int.ofNat 10904186842, Int.ofNat 1454502392, Int.negSucc 19208905790, Int.ofNat 17054638181,
    Int.ofNat 1810933521, Int.negSucc 14474967848, Int.ofNat 11307352973, Int.negSucc 1313236099, Int.negSucc 4847376277, Int.ofNat 4842100118, Int.negSucc 1975576349, Int.negSucc 352980522,
    Int.ofNat 1067011752, Int.negSucc 774304941, Int.ofNat 303964723, Int.negSucc 21443511, Int.negSucc 69064566, Int.ofNat 64856005, Int.negSucc 38210067, Int.ofNat 17686575,
    Int.negSucc 6893658, Int.ofNat 2326021, Int.negSucc 694670, Int.ofNat 187395, Int.negSucc 46931, Int.ofNat 12620, Int.negSucc 3658, Int.ofNat 17
],
  [
    Int.negSucc 4857207200, Int.negSucc 1167526885, Int.ofNat 1351205056, Int.negSucc 1575463668, Int.ofNat 1737829301, Int.negSucc 1621034111, Int.ofNat 996335673, Int.ofNat 314551706,
    Int.negSucc 2436745330, Int.ofNat 4596063259, Int.negSucc 4489223352, Int.ofNat 323972902, Int.ofNat 6689970692, Int.negSucc 12572992409, Int.ofNat 11836109231, Int.negSucc 1409295389,
    Int.negSucc 13038160006, Int.ofNat 21074186205, Int.negSucc 18142768158, Int.ofNat 2852692853, Int.ofNat 22369551615, Int.negSucc 34459968921, Int.ofNat 9116703894, Int.ofNat 27960100949,
    Int.negSucc 25962054610, Int.negSucc 6193127150, Int.ofNat 13793592988, Int.ofNat 6986027274, Int.negSucc 9757794185, Int.negSucc 13189960900, Int.ofNat 22332818597, Int.negSucc 2934283314,
    Int.negSucc 17267329664, Int.ofNat 16442063200, Int.negSucc 2652743800, Int.negSucc 7232438154, Int.ofNat 7648146260, Int.negSucc 3087598360, Int.negSucc 818741949, Int.ofNat 1985638071,
    Int.negSucc 1353880076, Int.ofNat 447012263, Int.ofNat 48930524, Int.negSucc 168776632, Int.ofNat 127550341, Int.negSucc 64265227, Int.ofNat 24586881, Int.negSucc 7333637,
    Int.ofNat 1571017, Int.negSucc 132576, Int.negSucc 71076, Int.ofNat 47774, Int.negSucc 17128, Int.ofNat 2916, Int.negSucc 41, Int.ofNat 1136
],
  [
    Int.ofNat 10344705727, Int.ofNat 3713064679, Int.negSucc 4472942271, Int.ofNat 5392225512, Int.negSucc 6097359679, Int.ofNat 5912195386, Int.negSucc 3950180840, Int.negSucc 268232075,
    Int.ofNat 6582600262, Int.negSucc 13464300675, Int.ofNat 16824033241, Int.negSucc 12551579007, Int.ofNat 913666813, Int.ofNat 13582527441, Int.negSucc 23188078348, Int.ofNat 19510402865,
    Int.negSucc 3751296225, Int.negSucc 13039855183, Int.ofNat 23410523300, Int.negSucc 19906935978, Int.negSucc 5605297712, Int.ofNat 31386340766, Int.negSucc 18894382326, Int.negSucc 16746470630,
    Int.ofNat 21223853525, Int.ofNat 3146004948, Int.negSucc 7496660395, Int.negSucc 8036531340, Int.ofNat 4495872512, Int.ofNat 14604262931, Int.negSucc 14679417198, Int.negSucc 4887976338,
    Int.ofNat 16028845672, Int.negSucc 8758478156, Int.negSucc 3246407341, Int.ofNat 7770129296, Int.negSucc 4874058535, Int.ofNat 275159608, Int.ofNat 2061989296, Int.negSucc 1863287707,
    Int.ofNat 752212524, Int.ofNat 25361049, Int.negSucc 256558158, Int.ofNat 204175470, Int.negSucc 99253939, Int.ofNat 31233645, Int.negSucc 3897790, Int.negSucc 2577876,
    Int.ofNat 2402665, Int.negSucc 1232795, Int.ofNat 485171, Int.negSucc 163008, Int.ofNat 46698, Int.negSucc 10648, Int.ofNat 2122, Int.negSucc 1051
],
  [
    Int.negSucc 2724214640, Int.ofNat 3599247100, Int.negSucc 3596071041, Int.ofNat 3193894572, Int.negSucc 1697684711, Int.negSucc 1538476050, Int.ofNat 6370796338, Int.negSucc 11513923445,
    Int.ofNat 14406136580, Int.negSucc 11800785449, Int.ofNat 2548280282, Int.ofNat 10161906445, Int.negSucc 20352199936, Int.ofNat 22140862089, Int.negSucc 13241482479, Int.negSucc 1859273637,
    Int.ofNat 15527370324, Int.negSucc 22205566886, Int.ofNat 17254089358, Int.negSucc 1511051062, Int.negSucc 12180219894, Int.ofNat 13265292367, Int.negSucc 7584230970, Int.ofNat 3302886327,
    Int.negSucc 123156938, Int.negSucc 1251400060, Int.ofNat 847446264, Int.negSucc 5108097739, Int.ofNat 12200398051, Int.negSucc 8759817051, Int.negSucc 6001966381, Int.ofNat 14947972475,
    Int.negSucc 8696706167, Int.negSucc 2992140616, Int.ofNat 7948445135, Int.negSucc 5102049941, Int.ofNat 288241321, Int.ofNat 2192988932, Int.negSucc 2003243181, Int.ofNat 796420402,
    Int.ofNat 76711071, Int.negSucc 328370174, Int.ofNat 246898056, Int.negSucc 111014187, Int.ofNat 27051621, Int.ofNat 3728183, Int.negSucc 8145062, Int.ofNat 5370397,
    Int.negSucc 2537098, Int.ofNat 962165, Int.negSucc 314436, Int.ofNat 92345, Int.negSucc 23873, Int.ofNat 6473, Int.negSucc 2409, Int.ofNat 922
],
  [
    Int.negSucc 32319982204, Int.negSucc 13089900788, Int.ofNat 15141621020, Int.negSucc 17524596034, Int.ofNat 18563355638, Int.negSucc 15892952998, Int.ofNat 7473621156, Int.ofNat 6751974987,
    Int.negSucc 23617036704, Int.ofNat 36337519377, Int.negSucc 36766240451, Int.ofNat 21397349989, Int.ofNat 4461138644, Int.negSucc 29326260716, Int.ofNat 41019631039, Int.negSucc 32459313282,
    Int.ofNat 7591129183, Int.ofNat 20033064073, Int.negSucc 35323243267, Int.ofNat 26399395555, Int.ofNat 5826452141, Int.negSucc 34719682379, Int.ofNat 28995341296, Int.ofNat 2296112183,
    Int.negSucc 18760164836, Int.ofNat 9483579886, Int.negSucc 2797239379, Int.ofNat 11104866486, Int.negSucc 12677436958, Int.negSucc 4365570355, Int.ofNat 20347956483, Int.negSucc 16099491428,
    Int.negSucc 984446009, Int.ofNat 11781696231, Int.negSucc 9500076851, Int.ofNat 1531526352, Int.ofNat 3471302835, Int.negSucc 3529648953, Int.ofNat 1401742336, Int.ofNat 219196714,
    Int.negSucc 660191989, Int.ofNat 456154367, Int.negSucc 170802037, Int.ofNat 13067627, Int.ofNat 31534146, Int.negSucc 27170648, Int.ofNat 14407879, Int.negSucc 5906497,
    Int.ofNat 1955642, Int.negSucc 529951, Int.ofNat 122216, Int.negSucc 22468, Int.ofNat 3226, Int.negSucc 2264, Int.ofNat 1881, Int.negSucc 314
],
  [
    Int.ofNat 36905370912, Int.ofNat 7936732260, Int.negSucc 9691334452, Int.ofNat 12129923064, Int.negSucc 14498827598, Int.ofNat 15463775826, Int.negSucc 13293662489, Int.ofNat 6854986062,
    Int.ofNat 3495709670, Int.negSucc 15199031027, Int.ofNat 23203740065, Int.negSucc 22666297623, Int.ofNat 12992061144, Int.ofNat 2032511370, Int.negSucc 15851419268, Int.ofNat 20800087669,
    Int.negSucc 14058705015, Int.ofNat 643064493, Int.ofNat 12095219181, Int.negSucc 15598456536, Int.ofNat 2646740700, Int.ofNat 15978131806, Int.negSucc 15492929752, Int.negSucc 4858235459,
    Int.ofNat 16817399530, Int.negSucc 8792956989, Int.negSucc 362975076, Int.negSucc 304371427, Int.negSucc 305476367, Int.ofNat 7722552457, Int.negSucc 11219918127, Int.ofNat 3970937358,
    Int.ofNat 6164915454, Int.negSucc 8976315538, Int.ofNat 4085238175, Int.ofNat 1754889868, Int.negSucc 3716891941, Int.ofNat 2306634606, Int.negSucc 307459604, Int.negSucc 661586889,
    Int.ofNat 664227069, Int.negSucc 333118582, Int.ofNat 72007922, Int.ofNat 35589604, Int.negSucc 48418762, Int.ofNat 31402060, Int.negSucc 15131639, Int.ofNat 5930704,
    Int.negSucc 1951285, Int.ofNat 562942, Int.negSucc 145815, Int.ofNat 31830, Int.negSucc 6802, Int.ofNat 2483, Int.negSucc 840, Int.negSucc 453
],
  [
    Int.negSucc 18695927075, Int.negSucc 2983424699, Int.ofNat 3643351712, Int.negSucc 4521455798, Int.ofNat 5348925529, Int.negSucc 5755187400, Int.ofNat 5232909328, Int.negSucc 3514950309,
    Int.ofNat 889380017, Int.ofNat 1984594641, Int.negSucc 4041036181, Int.ofNat 4129398798, Int.negSucc 2214463354, Int.negSucc 748774688, Int.ofNat 3607929240, Int.negSucc 4257868217,
    Int.ofNat 1058096216, Int.ofNat 4102027985, Int.negSucc 8049875911, Int.ofNat 8873856276, Int.negSucc 3821004581, Int.negSucc 6225544579, Int.ofNat 10820613212, Int.negSucc 3007125566,
    Int.negSucc 6473169619, Int.ofNat 4639095278, Int.ofNat 3063761891, Int.negSucc 4023249385, Int.negSucc 676148529, Int.ofNat 1825989029, Int.ofNat 1226378317, Int.negSucc 2178208222,
    Int.negSucc 471727370, Int.ofNat 2572118295, Int.negSucc 1738260170, Int.negSucc 320206784, Int.ofNat 1356468463, Int.negSucc 1041198588, Int.ofNat 261679138, Int.ofNat 247123038,
    Int.negSucc 340416946, Int.ofNat 212365160, Int.negSucc 67950546, Int.negSucc 10129223, Int.ofNat 30410955, Int.negSucc 24705701, Int.ofNat 14157113, Int.negSucc 6548983,
    Int.ofNat 2601465, Int.negSucc 919093, Int.ofNat 285709, Int.negSucc 77581, Int.ofNat 20013, Int.negSucc 5217, Int.ofNat 1106, Int.ofNat 145
],
  [
    Int.ofNat 23684730863, Int.ofNat 7249901671, Int.negSucc 8472616005, Int.ofNat 9952325760, Int.negSucc 10739852906, Int.ofNat 9626893924, Int.negSucc 5535219888, Int.negSucc 1622436462,
    Int.ofNat 10026192066, Int.negSucc 16235633629, Int.ofNat 16746072396, Int.negSucc 10100216164, Int.negSucc 1344310871, Int.ofNat 12409565166, Int.negSucc 18325722455, Int.ofNat 15942880232,
    Int.negSucc 4804133288, Int.negSucc 9677649701, Int.ofNat 18668152532, Int.negSucc 17163912181, Int.ofNat 4995393634, Int.ofNat 12401403437, Int.negSucc 20445210737, Int.ofNat 9271225783,
    Int.ofNat 7145163649, Int.negSucc 8639635562, Int.ofNat 708267512, Int.negSucc 1411735089, Int.ofNat 7726442951, Int.negSucc 4186602029, Int.negSucc 7098108938, Int.ofNat 10836300126,
    Int.negSucc 3487019279, Int.negSucc 4657353475, Int.ofNat 5954690024, Int.negSucc 2287960479, Int.negSucc 1172144759, Int.ofNat 2066148878, Int.negSucc 1180599995, Int.ofNat 104365538,
    Int.ofNat 376172054, Int.negSucc 349093993, Int.ofNat 164086495, Int.negSucc 27865612, Int.negSucc 25294745, Int.ofNat 29733467, Int.negSucc 19178004, Int.ofNat 9446636,
    Int.negSucc 3890187, Int.ofNat 1380954, Int.negSucc 426130, Int.ofNat 118327, Int.negSucc 31067, Int.ofNat 7837, Int.negSucc 1945, Int.ofNat 347
]
]

private def st_LHA_e1l2c5_fst_p5 : List (List Int) := [
  [
    Int.negSucc 28115710909, Int.negSucc 5924623233, Int.ofNat 7227352068, Int.negSucc 9129725444, Int.ofNat 10981941249, Int.negSucc 11743183801, Int.ofNat 10150614617, Int.negSucc 5276483379,
    Int.negSucc 2530435671, Int.ofNat 11078515880, Int.negSucc 16765912672, Int.ofNat 16344839173, Int.negSucc 9394687271, Int.negSucc 1096109515, Int.ofNat 10470844661, Int.negSucc 14000490810,
    Int.ofNat 9405743355, Int.ofNat 112436636, Int.negSucc 8123112420, Int.ofNat 9485549294, Int.negSucc 1601888976, Int.negSucc 10582156609, Int.ofNat 12566180875, Int.ofNat 997619620,
    Int.negSucc 12832556770, Int.ofNat 8428961999, Int.ofNat 406955206, Int.ofNat 694588412, Int.negSucc 3263743459, Int.negSucc 3888044161, Int.ofNat 11839667784, Int.negSucc 7871777549,
    Int.negSucc 3454288177, Int.ofNat 9203828762, Int.negSucc 5872319799, Int.negSucc 280007904, Int.ofNat 3381611183, Int.negSucc 2790841831, Int.ofNat 864908459, Int.ofNat 432876431,
    Int.negSucc 702675072, Int.ofNat 442608507, Int.negSucc 145437372, Int.negSucc 11631473, Int.ofNat 52121989, Int.negSucc 42017075, Int.ofNat 23330995, Int.negSucc 10434493,
    Int.ofNat 3968564, Int.negSucc 1307780, Int.ofNat 380942, Int.negSucc 102441, Int.ofNat 26195, Int.negSucc 6981, Int.ofNat 1865, Int.ofNat 250
],
  [
    Int.ofNat 3917731611, Int.negSucc 2726777304, Int.ofNat 2929560021, Int.negSucc 2892926739, Int.ofNat 2129245324, Int.negSucc 126038050, Int.negSucc 3302154836, Int.ofNat 7510627177,
    Int.negSucc 10810594362, Int.ofNat 11103966607, Int.negSucc 7372408643, Int.ofNat 743575335, Int.ofNat 6031135941, Int.negSucc 10130820813, Int.ofNat 10380473037, Int.negSucc 7767589362,
    Int.ofNat 3555184185, Int.ofNat 1462412556, Int.negSucc 5056192138, Int.ofNat 5688064898, Int.negSucc 5566401730, Int.ofNat 4495371261, Int.ofNat 2329246163, Int.negSucc 11426710051,
    Int.ofNat 10493653001, Int.ofNat 299098137, Int.negSucc 6439522497, Int.ofNat 3984233771, Int.negSucc 3351332100, Int.ofNat 6775093091, Int.negSucc 5000490649, Int.negSucc 3573603414,
    Int.ofNat 9274023693, Int.negSucc 6422592175, Int.negSucc 289941575, Int.ofNat 4169052733, Int.negSucc 3668314785, Int.ofNat 1256836332, Int.ofNat 546801112, Int.negSucc 1008618970,
    Int.ofNat 673027597, Int.negSucc 233551986, Int.negSucc 12684481, Int.ofNat 80657001, Int.negSucc 66926386, Int.ofNat 37540446, Int.negSucc 16731310, Int.ofNat 6287238,
    Int.negSucc 2034761, Int.ofNat 572832, Int.negSucc 146714, Int.ofNat 35624, Int.negSucc 7874, Int.ofNat 2053, Int.negSucc 370, Int.negSucc 748
],
  [
    Int.ofNat 17704675449, Int.ofNat 5671116566, Int.negSucc 6725812197, Int.ofNat 8085488555, Int.negSucc 9035512675, Int.ofNat 8552173694, Int.negSucc 5627671942, Int.negSucc 44890078,
    Int.ofNat 7296496247, Int.negSucc 13449876551, Int.ofNat 15606932570, Int.negSucc 12431712737, Int.ofNat 5077773137, Int.ofNat 3355776711, Int.negSucc 9730265338, Int.ofNat 12291886222,
    Int.negSucc 10224261973, Int.ofNat 4211598313, Int.ofNat 2050579642, Int.negSucc 4961825646, Int.ofNat 4788846134, Int.negSucc 2387482487, Int.negSucc 2400114307, Int.ofNat 5697402899,
    Int.negSucc 2643755050, Int.negSucc 3240502985, Int.ofNat 4966225464, Int.negSucc 3469640759, Int.ofNat 3080774225, Int.negSucc 2070211976, Int.negSucc 2302644814, Int.ofNat 6345830949,
    Int.negSucc 5248593496, Int.ofNat 410074421, Int.ofNat 3214776971, Int.negSucc 3351070541, Int.ofNat 1416460260, Int.ofNat 346714837, Int.negSucc 957681362, Int.ofNat 713706363,
    Int.negSucc 271615195, Int.negSucc 4241220, Int.ofNat 88222116, Int.negSucc 76023138, Int.ofNat 42813481, Int.negSucc 18591444, Int.ofNat 6581135, Int.negSucc 1925280,
    Int.ofNat 453048, Int.negSucc 84756, Int.ofNat 12692, Int.ofNat 1017, Int.negSucc 1581, Int.ofNat 93, Int.negSucc 153, Int.ofNat 368
],
  [
    Int.negSucc 17705441968, Int.negSucc 3932003310, Int.ofNat 4691556329, Int.negSucc 5727486472, Int.ofNat 6595119664, Int.negSucc 6640288197, Int.ofNat 5198296461, Int.negSucc 1988472897,
    Int.negSucc 2424373350, Int.ofNat 6465959368, Int.negSucc 8172038785, Int.ofNat 6498619463, Int.negSucc 2214938466, Int.negSucc 2490090889, Int.ofNat 5220821099, Int.negSucc 4636269567,
    Int.ofNat 1324789114, Int.ofNat 2453755846, Int.negSucc 4200676471, Int.ofNat 2480960422, Int.ofNat 1903742299, Int.negSucc 4859823272, Int.ofNat 2282321808, Int.ofNat 3012995077,
    Int.negSucc 3435851694, Int.negSucc 1037723407, Int.ofNat 2010324676, Int.ofNat 2456670918, Int.negSucc 4273966339, Int.negSucc 200235130, Int.ofNat 4583228053, Int.negSucc 3711257565,
    Int.ofNat 117170678, Int.ofNat 1957562029, Int.negSucc 1769815834, Int.ofNat 688135968, Int.ofNat 188515307, Int.negSucc 491566896, Int.ofNat 360778408, Int.negSucc 131993284,
    Int.ofNat 709008, Int.ofNat 35456689, Int.negSucc 32518581, Int.ofNat 21212320, Int.negSucc 11827991, Int.ofNat 6214492, Int.negSucc 3135255, Int.ofNat 1461769,
    Int.negSucc 627915, Int.ofNat 248904, Int.negSucc 85243, Int.ofNat 23893, Int.negSucc 6868, Int.ofNat 2201, Int.negSucc 368, Int.ofNat 112
],
  [
    Int.ofNat 23450367159, Int.ofNat 7511603040, Int.negSucc 8687467468, Int.ofNat 10057036461, Int.negSucc 10664155749, Int.ofNat 9257596076, Int.negSucc 4802853657, Int.negSucc 2615558890,
    Int.ofNat 11097004327, Int.negSucc 17057651429, Int.ofNat 16627329092, Int.negSucc 8460652498, Int.negSucc 4294803343, Int.ofNat 15672011376, Int.negSucc 20039782330, Int.ofNat 14235671082,
    Int.negSucc 342979384, Int.negSucc 13940057264, Int.ofNat 20690920245, Int.negSucc 15414611403, Int.negSucc 1345955852, Int.ofNat 17674433878, Int.negSucc 16359409814, Int.ofNat 211768813,
    Int.ofNat 7624039281, Int.negSucc 535097680, Int.negSucc 2593129351, Int.negSucc 5837746051, Int.ofNat 9919741115, Int.negSucc 1384524663, Int.negSucc 7692727692, Int.ofNat 7165539668,
    Int.negSucc 1216983757, Int.negSucc 2636345241, Int.ofNat 2711772447, Int.negSucc 1081108924, Int.negSucc 280997763, Int.ofNat 656847139, Int.negSucc 383589029, Int.ofNat 68381609,
    Int.ofNat 49610965, Int.negSucc 46324492, Int.ofNat 20912583, Int.negSucc 6200617, Int.ofNat 2089431, Int.negSucc 1922250, Int.ofNat 1784145, Int.negSucc 1224068,
    Int.ofNat 668991, Int.negSucc 298595, Int.ofNat 109942, Int.negSucc 36035, Int.ofNat 11616, Int.negSucc 2811, Int.ofNat 215, Int.negSucc 2
],
  [
    Int.negSucc 45367007137, Int.negSucc 13614032906, Int.ofNat 15994481277, Int.negSucc 18979149699, Int.ofNat 20898296564, Int.negSucc 19426008196, Int.ofNat 12344858245, Int.ofNat 825575401,
    Int.negSucc 17299807240, Int.ofNat 30981777103, Int.negSucc 34593557758, Int.ofNat 24247112239, Int.negSucc 3423025888, Int.negSucc 18794105089, Int.ofNat 32750368772, Int.negSucc 31243902504,
    Int.ofNat 13660598486, Int.ofNat 10657313263, Int.negSucc 27989352301, Int.ofNat 27672782653, Int.negSucc 6595875444, Int.negSucc 20983710325, Int.ofNat 27746030679, Int.negSucc 7859920691,
    Int.negSucc 10812037776, Int.ofNat 9257705864, Int.negSucc 3031654254, Int.ofNat 7208561143, Int.negSucc 10386710185, Int.ofNat 748113973, Int.ofNat 11739590458, Int.negSucc 12717353008,
    Int.ofNat 3412609002, Int.ofNat 5094737314, Int.negSucc 6470769474, Int.ofNat 2874955978, Int.ofNat 691962798, Int.negSucc 1796536241, Int.ofNat 1144460080, Int.negSucc 253585905,
    Int.negSucc 174562936, Int.ofNat 210972476, Int.negSucc 114049506, Int.ofNat 33164250, Int.ofNat 1504188, Int.negSucc 8163047, Int.ofNat 5752560, Int.negSucc 2733833,
    Int.ofNat 1026977, Int.negSucc 325939, Int.ofNat 89478, Int.negSucc 19807, Int.ofNat 2779, Int.negSucc 1091, Int.ofNat 982, Int.negSucc 357
],
  [
    Int.ofNat 52565050533, Int.ofNat 11598264361, Int.negSucc 14015646245, Int.ofNat 17414043552, Int.negSucc 20541096271, Int.ofNat 21433625824, Int.negSucc 17817629922, Int.ofNat 8333012357,
    Int.ofNat 5912657651, Int.negSucc 20740777988, Int.ofNat 29940471332, Int.negSucc 28451710692, Int.ofNat 16230027954, Int.ofNat 1614931576, Int.negSucc 17946951585, Int.ofNat 25427061073,
    Int.negSucc 19560327891, Int.ofNat 3673948110, Int.ofNat 12515569577, Int.negSucc 19018439347, Int.ofNat 9829686503, Int.ofNat 9270070988, Int.negSucc 18708056960, Int.ofNat 7109552522,
    Int.ofNat 10241926267, Int.negSucc 13153134343, Int.ofNat 5168434266, Int.negSucc 1327452393, Int.ofNat 1754412671, Int.ofNat 2745346993, Int.negSucc 10108995493, Int.ofNat 9876908655,
    Int.negSucc 881484933, Int.negSucc 7074448263, Int.ofNat 7109435382, Int.negSucc 2060992932, Int.negSucc 1949110822, Int.ofNat 2595908841, Int.negSucc 1330472041, Int.ofNat 83129225,
    Int.ofNat 420012258, Int.negSucc 376822225, Int.ofNat 178283605, Int.negSucc 36792859, Int.negSucc 18093694, Int.ofNat 24403349, Int.negSucc 15940180, Int.ofNat 7792916,
    Int.negSucc 3161128, Int.ofNat 1106963, Int.negSucc 340490, Int.ofNat 92539, Int.negSucc 23202, Int.ofNat 6875, Int.negSucc 1925, Int.negSucc 32
],
  [
    Int.negSucc 24168801106, Int.negSucc 712082137, Int.ofNat 1330627704, Int.negSucc 2606499734, Int.ofNat 4706649001, Int.negSucc 7581322874, Int.ofNat 10676229305, Int.negSucc 12757445087,
    Int.ofNat 12240510403, Int.negSucc 7940578592, Int.ofNat 94233783, Int.ofNat 8933798124, Int.negSucc 15547292945, Int.ofNat 16863012270, Int.negSucc 11939208931, Int.ofNat 2620858423,
    Int.ofNat 6544139016, Int.negSucc 11149882777, Int.ofNat 9681543359, Int.negSucc 3424886639, Int.negSucc 3505894273, Int.ofNat 5512053879, Int.negSucc 2248635249, Int.ofNat 868955719,
    Int.negSucc 4867804825, Int.ofNat 6853645691, Int.negSucc 865115473, Int.negSucc 6678654766, Int.ofNat 7724019300, Int.negSucc 4454849061, Int.ofNat 1968332022, Int.ofNat 450007615,
    Int.negSucc 3917473092, Int.ofNat 5272537327, Int.negSucc 2629564674, Int.negSucc 1108460510, Int.ofNat 2631593526, Int.negSucc 1848187417, Int.ofNat 460165836, Int.ofNat 377621008,
    Int.negSucc 530868092, Int.ofNat 337630332, Int.negSucc 117601658, Int.negSucc 3273123, Int.ofNat 37808020, Int.negSucc 32719213, Int.ofNat 19191187, Int.negSucc 9042742,
    Int.ofNat 3630670, Int.negSucc 1273938, Int.ofNat 397956, Int.negSucc 112049, Int.ofNat 30039, Int.negSucc 8220, Int.ofNat 1400, Int.ofNat 376
]
]

private def st_LHA_e1l2c5_fst_p6 : List (List Int) := [
  [
    Int.negSucc 19384020629, Int.negSucc 9553123405, Int.ofNat 11035734573, Int.negSucc 12677685707, Int.ofNat 13167414418, Int.negSucc 10793986098, Int.ofNat 4122952808, Int.ofNat 6721578491,
    Int.negSucc 19004361704, Int.ofNat 27654333074, Int.negSucc 27393394396, Int.ofNat 16352182098, Int.ofNat 1617401933, Int.negSucc 18937421616, Int.ofNat 28363191123, Int.negSucc 25611807372,
    Int.ofNat 11644955677, Int.ofNat 6411100699, Int.negSucc 18943889167, Int.ofNat 18766692895, Int.negSucc 5238554948, Int.negSucc 11322405739, Int.ofNat 15811434516, Int.negSucc 6834933108,
    Int.negSucc 1567723834, Int.ofNat 2608330257, Int.negSucc 4153775871, Int.ofNat 9356419368, Int.negSucc 10003610877, Int.ofNat 2536488005, Int.ofNat 5928752283, Int.negSucc 8671462179,
    Int.ofNat 5779112382, Int.negSucc 819512888, Int.negSucc 2775831161, Int.ofNat 3386648785, Int.negSucc 1870200459, Int.ofNat 180125658, Int.ofNat 617419009, Int.negSucc 642011105,
    Int.ofNat 373642260, Int.negSucc 124996898, Int.negSucc 7432763, Int.ofNat 46062602, Int.negSucc 40978506, Int.ofNat 25547658, Int.negSucc 13024872, Int.ofNat 5722527,
    Int.negSucc 2217519, Int.ofNat 771514, Int.negSucc 243212, Int.ofNat 69181, Int.negSucc 19585, Int.ofNat 5158, Int.negSucc 481, Int.negSucc 353
],
  [
    Int.ofNat 44656899660, Int.ofNat 12018632772, Int.negSucc 14304083058, Int.ofNat 17350660331, Int.negSucc 19737863997, Int.ofNat 19386791103, Int.negSucc 14139168166, Int.ofNat 3114024089,
    Int.ofNat 11779657902, Int.negSucc 25534263714, Int.ofNat 31754601864, Int.negSucc 26363433791, Int.ofNat 10973969661, Int.ofNat 7911844892, Int.negSucc 22658151279, Int.ofNat 26945291442,
    Int.negSucc 18388219567, Int.ofNat 1623920400, Int.ofNat 13684687295, Int.negSucc 18385783124, Int.ofNat 8658744001, Int.ofNat 8022736272, Int.negSucc 15246569254, Int.ofNat 6661523412,
    Int.ofNat 4800118115, Int.negSucc 7119906973, Int.ofNat 5074497288, Int.negSucc 5968723921, Int.ofNat 5817732038, Int.ofNat 470825122, Int.negSucc 8135165081, Int.ofNat 9392853252,
    Int.negSucc 3784957076, Int.negSucc 2657410281, Int.ofNat 4933140440, Int.negSucc 3138668870, Int.ofNat 395036370, Int.ofNat 1030520083, Int.negSucc 1035363636, Int.ofNat 508488202,
    Int.negSucc 90372975, Int.negSucc 76695059, Int.ofNat 88935086, Int.negSucc 54924529, Int.ofNat 25490985, Int.negSucc 9827932, Int.ofNat 3340698, Int.negSucc 1050490,
    Int.ofNat 326931, Int.negSucc 109410, Int.ofNat 34117, Int.negSucc 10349, Int.ofNat 5050, Int.negSucc 776, Int.negSucc 643, Int.ofNat 57
],
  [
    Int.negSucc 40769663961, Int.negSucc 7822873390, Int.ofNat 9514472248, Int.negSucc 11997103468, Int.ofNat 14476918662, Int.negSucc 15650904030, Int.ofNat 13959122643, Int.negSucc 8320402715,
    Int.negSucc 822849997, Int.ofNat 10975642882, Int.negSucc 18207695447, Int.ofNat 19114024392, Int.negSucc 13163849044, Int.ofNat 2988970218, Int.ofNat 7352675226, Int.negSucc 13519096501,
    Int.ofNat 12392669630, Int.negSucc 4869300356, Int.negSucc 4201297852, Int.ofNat 9129787531, Int.negSucc 6197362597, Int.negSucc 2345598237, Int.ofNat 7379292938, Int.negSucc 3117913492,
    Int.negSucc 4190892474, Int.ofNat 5712884379, Int.negSucc 2635964925, Int.ofNat 982760082, Int.negSucc 654384659, Int.negSucc 1914845173, Int.ofNat 5376876557, Int.negSucc 5096638821,
    Int.ofNat 682099862, Int.ofNat 3359691262, Int.negSucc 3696845670, Int.ofNat 1410240467, Int.ofNat 658103044, Int.negSucc 1214087729, Int.ofNat 760539122, Int.negSucc 180825246,
    Int.negSucc 114443080, Int.ofNat 152645861, Int.negSucc 91505381, Int.ofNat 33694468, Int.negSucc 5059445, Int.negSucc 3246377, Int.ofNat 3406689, Int.negSucc 1919047,
    Int.ofNat 812986, Int.negSucc 286898, Int.ofNat 92182, Int.negSucc 24255, Int.ofNat 5259, Int.negSucc 2652, Int.ofNat 442, Int.ofNat 476
],
  [
    Int.ofNat 20817630467, Int.ofNat 2166607143, Int.negSucc 2787923203, Int.ofNat 3846217809, Int.negSucc 5230282125, Int.ofNat 6626938043, Int.negSucc 7500163145, Int.ofNat 7187557790,
    Int.negSucc 5213567274, Int.ofNat 1668191076, Int.ofNat 2587121060, Int.negSucc 6116445745, Int.ofNat 7648361988, Int.negSucc 6721862246, Int.ofNat 3722981779, Int.ofNat 81723601,
    Int.negSucc 2807252476, Int.ofNat 3246381277, Int.negSucc 1676061923, Int.negSucc 637287148, Int.ofNat 1897074502, Int.negSucc 989758857, Int.negSucc 548244447, Int.ofNat 52050947,
    Int.ofNat 1947770269, Int.negSucc 2189842022, Int.negSucc 37463099, Int.ofNat 1939518055, Int.negSucc 1976862514, Int.ofNat 1567402726, Int.negSucc 1513186340, Int.ofNat 657980488,
    Int.ofNat 1160756187, Int.negSucc 2166407172, Int.ofNat 1371485851, Int.ofNat 119861300, Int.negSucc 897625991, Int.ofNat 753040938, Int.negSucc 269364967, Int.negSucc 73294289,
    Int.ofNat 169259970, Int.negSucc 122342659, Int.ofNat 50740924, Int.negSucc 7024282, Int.negSucc 7978834, Int.ofNat 8580341, Int.negSucc 5336417, Int.ofNat 2550434,
    Int.negSucc 1016067, Int.ofNat 360629, Int.negSucc 114913, Int.ofNat 29885, Int.negSucc 8507, Int.ofNat 2849, Int.ofNat 388, Int.negSucc 245
],
  [
    Int.negSucc 2178154774, Int.ofNat 1378390639, Int.negSucc 1518443143, Int.ofNat 1598727846, Int.negSucc 1370868418, Int.ofNat 551785487, Int.ofNat 1034853644, Int.negSucc 3236531806,
    Int.ofNat 5409984896, Int.negSucc 6540221103, Int.ofNat 5711228257, Int.negSucc 2781671377, Int.negSucc 1292676949, Int.ofNat 4937181350, Int.negSucc 6742103693, Int.ofNat 5999614506,
    Int.negSucc 3099508495, Int.negSucc 500216728, Int.ofNat 3011260839, Int.negSucc 3155410073, Int.ofNat 977279834, Int.ofNat 1603605278, Int.negSucc 2293682852, Int.ofNat 1175078849,
    Int.negSucc 173159706, Int.negSucc 274148435, Int.ofNat 1235480862, Int.negSucc 2351318877, Int.ofNat 2125004425, Int.negSucc 606395390, Int.negSucc 838781002, Int.ofNat 1506703246,
    Int.negSucc 1431763085, Int.ofNat 717077958, Int.ofNat 227804418, Int.negSucc 746984500, Int.ofNat 633144158, Int.negSucc 236491105, Int.negSucc 63792580, Int.ofNat 160843628,
    Int.negSucc 127224799, Int.ofNat 59624383, Int.negSucc 11402427, Int.negSucc 8526530, Int.ofNat 11194978, Int.negSucc 7858468, Int.ofNat 4207941, Int.negSucc 1871856,
    Int.ofNat 734118, Int.negSucc 263188, Int.ofNat 79132, Int.negSucc 19777, Int.ofNat 6923, Int.negSucc 1579, Int.negSucc 341, Int.negSucc 298
],
  [
    Int.negSucc 7357859696, Int.negSucc 2361373872, Int.ofNat 2773276728, Int.negSucc 3327477016, Int.ofNat 3727442781, Int.negSucc 3546149133, Int.ofNat 2368118513, Int.negSucc 52008323,
    Int.negSucc 2975758121, Int.ofNat 5669760915, Int.negSucc 6743524731, Int.ofNat 5429641104, Int.negSucc 2116566491, Int.negSucc 1846878402, Int.ofNat 4911366498, Int.negSucc 5846183352,
    Int.ofNat 4226641110, Int.negSucc 941190739, Int.negSucc 2170356044, Int.ofNat 3325340924, Int.negSucc 1800248505, Int.negSucc 1020440947, Int.ofNat 2324236744, Int.negSucc 1144227382,
    Int.negSucc 500445891, Int.ofNat 1009455358, Int.negSucc 1147981753, Int.ofNat 1539650972, Int.negSucc 1278671051, Int.negSucc 56039691, Int.ofNat 1404807683, Int.negSucc 1697033189,
    Int.ofNat 939825783, Int.ofNat 121776515, Int.negSucc 742369186, Int.ofNat 692451530, Int.negSucc 287967698, Int.negSucc 51085167, Int.ofNat 167850787, Int.negSucc 135220019,
    Int.ofNat 64618815, Int.negSucc 13751945, Int.negSucc 8114632, Int.ofNat 11754885, Int.negSucc 8680133, Int.ofNat 4936620, Int.negSucc 2361143, Int.ofNat 996654,
    Int.negSucc 389661, Int.ofNat 133328, Int.negSucc 34729, Int.ofNat 11129, Int.negSucc 5243, Int.ofNat 93, Int.ofNat 243, Int.ofNat 498
],
  [
    Int.ofNat 8490136360, Int.ofNat 1873461827, Int.negSucc 2239858965, Int.ofNat 2768684015, Int.negSucc 3258409525, Int.ofNat 3387444891, Int.negSucc 2803856868, Int.ofNat 1313256794,
    Int.ofNat 890856702, Int.negSucc 3138537843, Int.ofNat 4491525985, Int.negSucc 4254242562, Int.ofNat 2481078639, Int.ofNat 55936997, Int.negSucc 2344193616, Int.ofNat 3451325587,
    Int.negSucc 2850245224, Int.ofNat 909658944, Int.ofNat 1203309741, Int.negSucc 2210405108, Int.ofNat 1417034834, Int.ofNat 467612372, Int.negSucc 1505201606, Int.ofNat 766895541,
    Int.ofNat 441001795, Int.negSucc 772132144, Int.ofNat 634456394, Int.negSucc 702258007, Int.ofNat 555675048, Int.ofNat 216653290, Int.negSucc 1033460941, Int.ofNat 1110483407,
    Int.negSucc 440371205, Int.negSucc 324567445, Int.ofNat 617784255, Int.negSucc 418343282, Int.ofNat 77794437, Int.ofNat 118838177, Int.negSucc 137979586, Int.ofNat 78580879,
    Int.negSucc 22562723, Int.negSucc 4986853, Int.ofNat 11171456, Int.negSucc 8668841, Int.ofNat 4963190, Int.negSucc 2390769, Int.ofNat 1021785, Int.negSucc 411205,
    Int.ofNat 154199, Int.negSucc 43449, Int.ofNat 11310, Int.negSucc 7897, Int.ofNat 2278, Int.ofNat 1113, Int.ofNat 315, Int.negSucc 413
],
  [
    Int.negSucc 6738077371, Int.negSucc 1250257933, Int.ofNat 1521693191, Int.negSucc 1910747363, Int.ofNat 2297000758, Int.negSucc 2478111170, Int.ofNat 2211326736, Int.negSucc 1339059190,
    Int.negSucc 54765867, Int.ofNat 1574749585, Int.negSucc 2626431911, Int.ofNat 2727094496, Int.negSucc 1840571113, Int.ofNat 389347941, Int.ofNat 1027503225, Int.negSucc 1819271643,
    Int.ofNat 1592460544, Int.negSucc 497519262, Int.negSucc 775216270, Int.ofNat 1420239437, Int.negSucc 954764857, Int.negSucc 248530694, Int.ofNat 978336413, Int.negSucc 558090188,
    Int.negSucc 237603276, Int.ofNat 468909057, Int.negSucc 320428268, Int.ofNat 304248986, Int.negSucc 249317817, Int.negSucc 160854625, Int.ofNat 639485559, Int.negSucc 664747681,
    Int.ofNat 203373970, Int.ofNat 284719656, Int.negSucc 416456407, Int.ofNat 230511792, Int.ofNat 1186829, Int.negSucc 105114876, Int.ofNat 91438206, Int.negSucc 40475407,
    Int.ofNat 3993817, Int.ofNat 9097459, Int.negSucc 8902065, Int.ofNat 5274197, Int.negSucc 2426893, Int.ofNat 937678, Int.negSucc 327687, Int.ofNat 113900,
    Int.negSucc 31243, Int.ofNat 4522, Int.negSucc 6467, Int.ofNat 4771, Int.ofNat 1474, Int.negSucc 951, Int.negSucc 1051, Int.ofNat 26
]
]

def st_LHA_e1l2c5_fst_M : List (List Int) := st_LHA_e1l2c5_fst_p0 ++ st_LHA_e1l2c5_fst_p1 ++ st_LHA_e1l2c5_fst_p2 ++ st_LHA_e1l2c5_fst_p3 ++ st_LHA_e1l2c5_fst_p4 ++ st_LHA_e1l2c5_fst_p5 ++ st_LHA_e1l2c5_fst_p6
def st_LHA_e1l2c5_fst : List (List Int) × Nat := (st_LHA_e1l2c5_fst_M, 161866474393768)

def st_LHA_e1l2c5_snd : List Int × Nat := (
[
  Int.negSucc 1778443018, Int.ofNat 1259692780, Int.ofNat 5477356127, Int.negSucc 5069375518, Int.negSucc 14939499982, Int.negSucc 11125385082, Int.ofNat 13227078152, Int.ofNat 21563999109,
  Int.ofNat 3788833200, Int.negSucc 24309813894, Int.negSucc 24475358725, Int.ofNat 440724772, Int.ofNat 22008868603, Int.ofNat 12267958724, Int.negSucc 5812222629, Int.negSucc 19258035822,
  Int.ofNat 615120038, Int.ofNat 17874084991, Int.negSucc 3068392884, Int.ofNat 15874860897, Int.negSucc 31654429769, Int.ofNat 15795393541, Int.ofNat 6546364246, Int.negSucc 6840754994,
  Int.ofNat 1953105930, Int.negSucc 21732902997, Int.ofNat 9473716378, Int.ofNat 7521614977, Int.ofNat 27794190793, Int.negSucc 24145993940, Int.negSucc 9725525985, Int.negSucc 9626168603,
  Int.ofNat 21430231084, Int.negSucc 5403672087, Int.ofNat 12050899684, Int.negSucc 940669485, Int.negSucc 38471089861, Int.ofNat 40554751500, Int.negSucc 20066022145, Int.ofNat 27083206499,
  Int.negSucc 30854238597, Int.ofNat 2608394338, Int.ofNat 20347384254, Int.negSucc 19535864113, Int.ofNat 26983052644, Int.negSucc 51733553587, Int.ofNat 57937271349, Int.negSucc 24438316395,
  Int.negSucc 23874537402, Int.ofNat 50254605421, Int.negSucc 44389453889, Int.ofNat 21801461827, Int.negSucc 1518595566, Int.negSucc 8466297844, Int.ofNat 9363676393, Int.negSucc 7315054968
],
  52887137167513
)

def st_LHA_e1l2c5 : (List (List Int) × Nat) × (List Int × Nat) := (st_LHA_e1l2c5_fst, st_LHA_e1l2c5_snd)
private theorem cert_LHA_e1l2c5_s0 :
    bsCheckConv56Slice ((bsPrepE1L2G false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs).map Prod.fst) 0 (st_LHA_e1l2c5).1.1 1469828243669 = true := by decide +kernel
private theorem cert_LHA_e1l2c5_s1 :
    bsCheckConv56Slice ((bsPrepE1L2G false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs).map Prod.fst) 14 (st_LHA_e1l2c5).1.1 2212977444227 = true := by decide +kernel
private theorem cert_LHA_e1l2c5_s2 :
    bsCheckConv56Slice ((bsPrepE1L2G false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs).map Prod.fst) 28 (st_LHA_e1l2c5).1.1 752867119135 = true := by decide +kernel
private theorem cert_LHA_e1l2c5_s3 :
    bsCheckConv56Slice ((bsPrepE1L2G false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs).map Prod.fst) 42 (st_LHA_e1l2c5).1.1 3403733743 = true := by decide +kernel
private theorem cert_LHA_e1l2c5_sj :
    bsCheckE1L2GJoin (bsPrepE1L2G false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs) st_LHA_e1l2c5 1469828243669 2212977444227 752867119135 3403733743 = true := by decide +kernel

theorem cert_LHA_e1l2c5 :
    bTube2D1DEq (fStageE1L2GChunk false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_e1l2c5 = true :=
  cert_fStageE1L2GChunk_split4 false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs st_LHA_e1l2c5
    1469828243669 2212977444227 752867119135 3403733743 cert_LHA_e1l2c5_s0 cert_LHA_e1l2c5_s1 cert_LHA_e1l2c5_s2 cert_LHA_e1l2c5_s3 cert_LHA_e1l2c5_sj

end TruthMines.UnconditionalPrimeGaps

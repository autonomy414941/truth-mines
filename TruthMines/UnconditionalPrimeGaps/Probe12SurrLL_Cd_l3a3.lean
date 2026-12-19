import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Cd_l3a2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l3a_c3_fst_p0 : List (List Int) := [
  [
    Int.ofNat 34121856598838, Int.negSucc 246897504735768, Int.ofNat 373701326835973, Int.negSucc 2458197495019, Int.negSucc 482993902824652, Int.ofNat 483690032285944, Int.negSucc 89884038097251, Int.negSucc 194998949893998,
    Int.ofNat 185491711965440, Int.negSucc 61512438787679, Int.negSucc 10468039984165, Int.ofNat 19358613069641, Int.negSucc 9437750777419, Int.ofNat 2756254707288, Int.negSucc 517287339480, Int.ofNat 68991982854,
    Int.negSucc 21449263464, Int.negSucc 16811626820, Int.ofNat 10933622662, Int.ofNat 16103505596, Int.negSucc 3987736553, Int.negSucc 8365613940, Int.ofNat 628116864, Int.ofNat 2897878710,
    Int.ofNat 17047420, Int.negSucc 772306190, Int.ofNat 1528237, Int.ofNat 221005080, Int.ofNat 6480698, Int.negSucc 81096632, Int.negSucc 30507559, Int.ofNat 19665835,
    Int.ofNat 28432032, Int.ofNat 8427023, Int.negSucc 14034625, Int.negSucc 14441796, Int.ofNat 2991423, Int.ofNat 11622202, Int.ofNat 1590741, Int.negSucc 8009093,
    Int.negSucc 2024394, Int.ofNat 5496086, Int.ofNat 999356, Int.negSucc 3742855, Int.ofNat 349178, Int.ofNat 2134455, Int.negSucc 1224520, Int.negSucc 484831,
    Int.ofNat 807685, Int.negSucc 295462, Int.negSucc 194037, Int.ofNat 248145, Int.negSucc 134703, Int.ofNat 26421, Int.ofNat 14728, Int.ofNat 4676
],
  [
    Int.ofNat 5187710030408, Int.negSucc 57088683165349, Int.ofNat 96558761919962, Int.negSucc 11455088177156, Int.negSucc 114726220677477, Int.ofNat 128371626660736, Int.negSucc 34949605863011, Int.negSucc 43521826989981,
    Int.ofNat 49478653323470, Int.negSucc 20568587216961, Int.ofNat 628319669731, Int.ofNat 3609069054949, Int.negSucc 2050650593730, Int.ofNat 638318277978, Int.negSucc 122809347561, Int.ofNat 17416539721,
    Int.negSucc 6057835121, Int.negSucc 5587336707, Int.ofNat 2441714866, Int.ofNat 5376548775, Int.negSucc 490014084, Int.negSucc 2825785343, Int.negSucc 163642289, Int.ofNat 1005263600,
    Int.ofNat 139186070, Int.negSucc 285767004, Int.negSucc 50223819, Int.ofNat 85035410, Int.ofNat 24900836, Int.negSucc 26610402, Int.negSucc 19634617, Int.ofNat 2373936,
    Int.ofNat 12010861, Int.ofNat 6404526, Int.negSucc 4413437, Int.negSucc 6955528, Int.ofNat 145883, Int.ofNat 4991672, Int.ofNat 1209935, Int.negSucc 3270927,
    Int.negSucc 1097041, Int.ofNat 2188554, Int.ofNat 534984, Int.negSucc 1458019, Int.ofNat 64935, Int.ofNat 844950, Int.negSucc 422633, Int.negSucc 228525,
    Int.ofNat 321959, Int.negSucc 107040, Int.negSucc 94679, Int.ofNat 113118, Int.negSucc 59567, Int.negSucc 19262, Int.ofNat 54541, Int.negSucc 62698
],
  [
    Int.negSucc 51462376880649, Int.ofNat 348559608369697, Int.negSucc 515256963702511, Int.negSucc 9673816418159, Int.ofNat 678070026150109, Int.negSucc 662765353982637, Int.ofNat 109778785377063, Int.ofNat 277096734583044,
    Int.negSucc 253824960136564, Int.ofNat 79134484238592, Int.ofNat 18469485916387, Int.negSucc 28375573024841, Int.ofNat 13481352007595, Int.negSucc 3889035446017, Int.ofNat 726288215739, Int.negSucc 95919105008,
    Int.ofNat 28545913603, Int.ofNat 21620034451, Int.negSucc 14852074977, Int.negSucc 20399408332, Int.ofNat 5548570617, Int.ofNat 10354605784, Int.negSucc 939205613, Int.negSucc 3415528899,
    Int.ofNat 41425729, Int.ofNat 823360015, Int.negSucc 59570716, Int.negSucc 221944804, Int.ofNat 32655627, Int.ofNat 94713444, Int.ofNat 19816379, Int.negSucc 31115959,
    Int.negSucc 31126271, Int.negSucc 4599110, Int.ofNat 18229744, Int.ofNat 14865551, Int.negSucc 5154485, Int.negSucc 13083904, Int.negSucc 1053694, Int.ofNat 9338828,
    Int.ofNat 2051013, Int.negSucc 6545392, Int.negSucc 1039397, Int.ofNat 4550955, Int.negSucc 509505, Int.negSucc 2586328, Int.ofNat 1562329, Int.ofNat 534152,
    Int.negSucc 972990, Int.ofNat 367409, Int.ofNat 193525, Int.negSucc 254970, Int.ofNat 131957, Int.negSucc 80372, Int.ofNat 75017, Int.negSucc 132335
],
  [
    Int.negSucc 22961885045250, Int.ofNat 173632957980099, Int.negSucc 266869291765061, Int.ofNat 6376831012255, Int.ofNat 340443716342135, Int.negSucc 346655696571599, Int.ofNat 69202255685843, Int.ofNat 136095574836986,
    Int.negSucc 132870846611741, Int.ofNat 45771055595068, Int.ofNat 6106269466211, Int.negSucc 13240769641314, Int.ofNat 6575137699662, Int.negSucc 1935330306402, Int.ofNat 364858199972, Int.negSucc 49763595886,
    Int.ofNat 14331894181, Int.ofNat 12056950392, Int.negSucc 6010407962, Int.negSucc 10820063020, Int.ofNat 1352489365, Int.ofNat 5123525134, Int.ofNat 277367090, Int.negSucc 1464836595,
    Int.negSucc 202053467, Int.ofNat 262692064, Int.negSucc 6123981, Int.negSucc 64635448, Int.ofNat 23811872, Int.ofNat 41087047, Int.ofNat 8541620, Int.negSucc 15239277,
    Int.negSucc 17353043, Int.negSucc 3874845, Int.ofNat 10062325, Int.ofNat 9448849, Int.negSucc 2335406, Int.negSucc 8104685, Int.negSucc 1242983, Int.ofNat 5719949,
    Int.ofNat 1696231, Int.negSucc 4040820, Int.negSucc 895749, Int.ofNat 2869403, Int.negSucc 194088, Int.negSucc 1667293, Int.ofNat 914612, Int.ofNat 387212,
    Int.negSucc 621296, Int.ofNat 212987, Int.ofNat 119866, Int.negSucc 142298, Int.ofNat 58171, Int.negSucc 38224, Int.ofNat 44710, Int.negSucc 86167
],
  [
    Int.ofNat 41462636537505, Int.negSucc 290151586380285, Int.ofNat 433899549794960, Int.ofNat 3019922620819, Int.negSucc 566417999674588, Int.ofNat 559949746643466, Int.negSucc 97994994583256, Int.negSucc 230335701886548,
    Int.ofNat 214756327017178, Int.negSucc 69019109622701, Int.negSucc 13915300699583, Int.ofNat 23222991539453, Int.negSucc 11167746223978, Int.ofNat 3241445424942, Int.negSucc 606337268734, Int.ofNat 79953626286,
    Int.negSucc 25494853562, Int.negSucc 19344166158, Int.ofNat 13879286680, Int.ofNat 19002858796, Int.negSucc 5573077651, Int.negSucc 10176750554, Int.ofNat 1146660330, Int.ofNat 3696059081,
    Int.negSucc 69564108, Int.negSucc 1043502726, Int.negSucc 8760968, Int.ofNat 296935532, Int.ofNat 21642697, Int.negSucc 99321310, Int.negSucc 39374185, Int.ofNat 22518200,
    Int.ofNat 32884811, Int.ofNat 9464040, Int.negSucc 15976101, Int.negSucc 16039842, Int.ofNat 3649005, Int.ofNat 12888132, Int.ofNat 1439028, Int.negSucc 8896492,
    Int.negSucc 1961955, Int.ofNat 6067758, Int.ofNat 925504, Int.negSucc 4070070, Int.ofNat 469842, Int.ofNat 2293823, Int.negSucc 1373802, Int.negSucc 496293,
    Int.ofNat 875238, Int.negSucc 335657, Int.negSucc 217114, Int.ofNat 288084, Int.negSucc 166835, Int.ofNat 26078, Int.ofNat 32851, Int.negSucc 21964
],
  [
    Int.ofNat 33773363731711, Int.negSucc 290784615634001, Int.ofNat 464325366711168, Int.negSucc 29024278981111, Int.negSucc 575844081520319, Int.ofNat 609007594469008, Int.negSucc 139827620570073, Int.negSucc 225678899442695,
    Int.ofNat 234042961308763, Int.negSucc 87558337164908, Int.negSucc 5038847167931, Int.ofNat 20716544255375, Int.negSucc 10796026949789, Int.ofNat 3246488695713, Int.negSucc 616716254974, Int.ofNat 85194791377,
    Int.negSucc 27118266362, Int.negSucc 23606102992, Int.ofNat 11568948851, Int.ofNat 22186233613, Int.negSucc 2782317568, Int.negSucc 11265463004, Int.negSucc 423830429, Int.ofNat 3748513203,
    Int.ofNat 449640634, Int.negSucc 947820119, Int.negSucc 107409750, Int.ofNat 269239331, Int.ofNat 39048724, Int.negSucc 100589949, Int.negSucc 53711459, Int.ofNat 19416186,
    Int.ofNat 43065211, Int.ofNat 17868602, Int.negSucc 19110703, Int.negSucc 24096872, Int.ofNat 2554509, Int.ofNat 18474416, Int.ofNat 3707497, Int.negSucc 12476584,
    Int.negSucc 3877592, Int.ofNat 8524924, Int.ofNat 1936884, Int.negSucc 5815614, Int.ofNat 349548, Int.ofNat 3364491, Int.negSucc 1774652, Int.negSucc 844931,
    Int.ofNat 1271947, Int.negSucc 434009, Int.negSucc 321013, Int.ofNat 386728, Int.negSucc 192872, Int.negSucc 9470, Int.ofNat 87807, Int.negSucc 72750
],
  [
    Int.negSucc 32040858320676, Int.ofNat 157755319339621, Int.negSucc 200093955408238, Int.negSucc 40297145512851, Int.ofNat 297575484492264, Int.negSucc 246210064979044, Int.ofNat 3029548439131, Int.ofNat 131098971578993,
    Int.negSucc 93690663501697, Int.ofNat 15157834069842, Int.ofNat 18352325558525, Int.negSucc 15707286396632, Int.ofNat 6543950920277, Int.negSucc 1761463923401, Int.ofNat 318446900573, Int.negSucc 37982939096,
    Int.ofNat 10770655683, Int.ofNat 4963877336, Int.negSucc 8730722644, Int.negSucc 5365236676, Int.ofNat 5132676519, Int.ofNat 3126994003, Int.negSucc 1920966773, Int.negSucc 1246645944,
    Int.ofNat 524403220, Int.ofNat 359829968, Int.negSucc 138064333, Int.negSucc 89664134, Int.ofNat 46986206, Int.ofNat 33070247, Int.negSucc 14099470, Int.negSucc 18329744,
    Int.negSucc 667519, Int.ofNat 8959330, Int.ofNat 4633709, Int.negSucc 3239906, Int.negSucc 3791509, Int.ofNat 764975, Int.ofNat 2198535, Int.ofNat 18463,
    Int.negSucc 1243498, Int.negSucc 133023, Int.ofNat 656774, Int.ofNat 100599, Int.negSucc 360107, Int.ofNat 23697, Int.ofNat 261852, Int.negSucc 154307,
    Int.ofNat 5114, Int.ofNat 53780, Int.negSucc 45278, Int.ofNat 18311, Int.ofNat 10514, Int.negSucc 87473, Int.ofNat 125408, Int.negSucc 159600
],
  [
    Int.negSucc 51077148335797, Int.ofNat 351484433627114, Int.negSucc 522649068245387, Int.negSucc 6465821695923, Int.ofNat 684685415459119, Int.negSucc 673328066406497, Int.ofNat 114982161737851, Int.ofNat 278952244197461,
    Int.negSucc 257950503055267, Int.ofNat 81718602832796, Int.ofNat 17702240704888, Int.negSucc 28351408724298, Int.ofNat 13554802439849, Int.negSucc 3921887261154, Int.ofNat 733282929769, Int.negSucc 97314043104,
    Int.ofNat 28994246220, Int.ofNat 22377370710, Int.negSucc 14636488952, Int.negSucc 21020059428, Int.ofNat 5144585387, Int.ofNat 10598993909, Int.negSucc 661000301, Int.negSucc 3439996079,
    Int.negSucc 70160159, Int.ofNat 799314116, Int.negSucc 33883957, Int.negSucc 208534947, Int.ofNat 30473575, Int.ofNat 91812819, Int.ofNat 19849998, Int.negSucc 30896951,
    Int.negSucc 31681435, Int.negSucc 4945343, Int.ofNat 18628654, Int.ofNat 15421601, Int.negSucc 5205609, Int.negSucc 13579771, Int.negSucc 1189055, Int.ofNat 9706120,
    Int.ofNat 2205809, Int.negSucc 6819859, Int.negSucc 1118543, Int.ofNat 4753301, Int.negSucc 517959, Int.negSucc 2707030, Int.ofNat 1621363, Int.ofNat 564179,
    Int.negSucc 1018814, Int.ofNat 381956, Int.ofNat 198199, Int.negSucc 258283, Int.ofNat 128559, Int.negSucc 78856, Int.ofNat 76910, Int.negSucc 138048
]
]

private def cd_LL_l3a_c3_fst_p1 : List (List Int) := [
  [
    Int.negSucc 630317289195, Int.ofNat 34197999125206, Int.negSucc 67451008441588, Int.ofNat 17681434129893, Int.ofNat 70827596103584, Int.negSucc 92339516146294, Int.ofNat 34910589727164, Int.ofNat 23863973800217,
    Int.negSucc 35499073317079, Int.ofNat 18279513985455, Int.negSucc 3324183830603, Int.negSucc 1295209638211, Int.ofNat 1087296941280, Int.negSucc 377495141117, Int.ofNat 76342769467, Int.negSucc 12722815662,
    Int.ofNat 2797901748, Int.ofNat 4079266144, Int.ofNat 963695302, Int.negSucc 2840143011, Int.negSucc 1815577307, Int.ofNat 779026498, Int.ofNat 1110309109, Int.ofNat 137384111,
    Int.negSucc 331438983, Int.negSucc 185762249, Int.ofNat 16150397, Int.ofNat 56587026, Int.ofNat 20973529, Int.ofNat 133619, Int.negSucc 1086069, Int.negSucc 3036922,
    Int.negSucc 6176768, Int.negSucc 3090884, Int.ofNat 3447322, Int.ofNat 4928788, Int.negSucc 69947, Int.negSucc 3958029, Int.negSucc 1362166, Int.ofNat 2697284,
    Int.ofNat 1375149, Int.negSucc 1941736, Int.negSucc 767443, Int.ofNat 1459225, Int.ofNat 69254, Int.negSucc 895284, Int.ofNat 375005, Int.ofNat 262363,
    Int.negSucc 324735, Int.ofNat 83284, Int.ofNat 60045, Int.negSucc 51429, Int.ofNat 701, Int.negSucc 7272, Int.ofNat 22850, Int.negSucc 51419
],
  [
    Int.ofNat 32368552383328, Int.negSucc 255471924057487, Int.ofNat 397627988187749, Int.negSucc 14134201054225, Int.negSucc 503290234231821, Int.ofNat 518389812737897, Int.negSucc 108123734095206, Int.negSucc 200299422630944,
    Int.ofNat 199159285558427, Int.negSucc 70512287011322, Int.negSucc 7559065517226, Int.ofNat 19108354363805, Int.negSucc 9628604363627, Int.ofNat 2854492416089, Int.negSucc 538590250145, Int.ofNat 73117373485,
    Int.negSucc 23572805685, Int.negSucc 19652441902, Int.ofNat 11020356246, Int.ofNat 18863661532, Int.negSucc 3259621670, Int.negSucc 9810470851, Int.negSucc 11649317, Int.ofNat 3370069493,
    Int.ofNat 326236499, Int.negSucc 870289035, Int.negSucc 100908423, Int.ofNat 234458488, Int.ofNat 35761881, Int.negSucc 82206588, Int.negSucc 41310000, Int.ofNat 17443455,
    Int.ofNat 33305754, Int.ofNat 12064534, Int.negSucc 15571357, Int.negSucc 17770103, Int.ofNat 2843134, Int.ofNat 13997575, Int.ofNat 2244884, Int.negSucc 9602792,
    Int.negSucc 2592240, Int.ofNat 6584468, Int.ofNat 1256758, Int.negSucc 4463354, Int.ofNat 395796, Int.ofNat 2551397, Int.negSucc 1430857, Int.negSucc 596107,
    Int.ofNat 971549, Int.negSucc 351831, Int.negSucc 233747, Int.ofNat 293192, Int.negSucc 151432, Int.ofNat 2903, Int.ofNat 53776, Int.negSucc 40484
],
  [
    Int.negSucc 2623137279254, Int.negSucc 72792697935568, Int.ofNat 158182577400138, Int.negSucc 52823178807263, Int.negSucc 155881951240200, Int.ofNat 220544000236750, Int.negSucc 94171908247397, Int.negSucc 49222908345881,
    Int.ofNat 85402979100586, Int.negSucc 48090291178541, Int.ofNat 11407123719540, Int.ofNat 1551559787741, Int.negSucc 2140589348050, Int.ofNat 810297374912, Int.negSucc 167249618527, Int.ofNat 28549641174,
    Int.negSucc 9111940713, Int.negSucc 12035708912, Int.negSucc 423276492, Int.ofNat 10171974740, Int.ofNat 3344220618, Int.negSucc 4427073452, Int.negSucc 2404081017, Int.ofNat 1030241867,
    Int.ofNat 887055433, Int.negSucc 98793103, Int.negSucc 180107377, Int.ofNat 23259527, Int.ofNat 36824089, Int.negSucc 24849201, Int.negSucc 33436658, Int.ofNat 152395,
    Int.ofNat 24850538, Int.ofNat 16180988, Int.negSucc 9152448, Int.negSucc 17259476, Int.negSucc 862113, Int.ofNat 12442412, Int.ofNat 4082339, Int.negSucc 8154151,
    Int.negSucc 3644601, Int.ofNat 5595703, Int.ofNat 1892295, Int.negSucc 3914871, Int.negSucc 70617, Int.ofNat 2348637, Int.negSucc 1013781, Int.negSucc 698319,
    Int.ofNat 877718, Int.negSucc 249015, Int.negSucc 223711, Int.ofNat 232399, Int.negSucc 81957, Int.negSucc 53410, Int.ofNat 98739, Int.negSucc 88580
],
  [
    Int.negSucc 47469217509859, Int.ofNat 288507054665470, Int.negSucc 407760037506255, Int.negSucc 28800350478107, Int.ofNat 556710547346213, Int.negSucc 518377906143604, Int.ofNat 63955271374595, Int.ofNat 233249919580121,
    Int.negSucc 198466279452205, Int.ofNat 53865189078491, Int.ofNat 20995509675268, Int.negSucc 25149339641366, Int.ofNat 11424376246874, Int.negSucc 3225032305042, Int.ofNat 595490978960, Int.negSucc 75695578600,
    Int.ofNat 23971111423, Int.ofNat 16070772572, Int.negSucc 15154432019, Int.negSucc 16430149464, Int.ofNat 7194183164, Int.ofNat 9158636392, Int.negSucc 2015293233, Int.negSucc 3487122194,
    Int.ofNat 329909819, Int.ofNat 1008769254, Int.negSucc 39211927, Int.negSucc 270594053, Int.negSucc 1982758, Int.ofNat 85727532, Int.ofNat 20685738, Int.negSucc 25004034,
    Int.negSucc 21960287, Int.negSucc 679001, Int.ofNat 13170440, Int.ofNat 8187893, Int.negSucc 4875725, Int.negSucc 7729183, Int.ofNat 675995, Int.ofNat 5710990,
    Int.ofNat 280478, Int.negSucc 3955475, Int.negSucc 44400, Int.ofNat 2614387, Int.negSucc 594226, Int.negSucc 1402592, Int.ofNat 1056200, Int.ofNat 190165,
    Int.negSucc 545213, Int.ofNat 256360, Int.ofNat 108502, Int.negSucc 177077, Int.ofNat 120049, Int.negSucc 63540, Int.ofNat 41353, Int.negSucc 61577
],
  [
    Int.negSucc 26637396029509, Int.ofNat 254492361294264, Int.negSucc 417369951145212, Int.ofNat 37235840890885, Int.ofNat 507216938775506, Int.negSucc 550897315007625, Int.ofNat 137770526842059, Int.ofNat 195761187707505,
    Int.negSucc 211945771234926, Int.ofNat 83504178221759, Int.ofNat 1100656237977, Int.negSucc 17187365716074, Int.ofNat 9304841433652, Int.negSucc 2841714787906, Int.ofNat 543052678059, Int.negSucc 76527364472,
    Int.ofNat 24510755505, Int.ofNat 22553414007, Int.negSucc 9187098926, Int.negSucc 20938346111, Int.ofNat 1165927735, Int.ofNat 10445143043, Int.ofNat 1162010308, Int.negSucc 3337058248,
    Int.negSucc 695864190, Int.ofNat 776570787, Int.ofNat 165820210, Int.negSucc 208130733, Int.negSucc 45092107, Int.ofNat 82120481, Int.ofNat 50452603, Int.negSucc 15315567,
    Int.negSucc 40287225, Int.negSucc 17911147, Int.ofNat 17745592, Int.ofNat 23423058, Int.negSucc 2041302, Int.negSucc 17924912, Int.negSucc 3881055, Int.ofNat 12117917,
    Int.ofNat 3977867, Int.negSucc 8316166, Int.negSucc 1994095, Int.ofNat 5703184, Int.negSucc 299160, Int.negSucc 3315295, Int.ofNat 1711096, Int.ofNat 847140,
    Int.negSucc 1253419, Int.ofNat 419796, Int.ofNat 306557, Int.negSucc 360813, Int.ofNat 167458, Int.ofNat 20880, Int.negSucc 89082, Int.ofNat 71041
],
  [
    Int.ofNat 22584596055369, Int.negSucc 82123426925572, Int.ofNat 81712373359943, Int.ofNat 45517703767849, Int.negSucc 148873971164499, Int.ofNat 91798361716150, Int.ofNat 30258667081644, Int.negSucc 72362130326146,
    Int.ofNat 34542164624228, Int.ofNat 6098047294203, Int.negSucc 16351022038615, Int.ofNat 10135228963753, Int.negSucc 3712559329786, Int.ofNat 919745740077, Int.negSucc 158785823407, Int.ofNat 16032523910,
    Int.negSucc 4586513938, Int.ofNat 272912551, Int.ofNat 6178046937, Int.ofNat 759802647, Int.negSucc 4486217326, Int.negSucc 987389273, Int.ofNat 1930682194, Int.ofNat 630666598,
    Int.negSucc 534465749, Int.negSucc 228201385, Int.ofNat 106829102, Int.ofNat 43664896, Int.negSucc 34122478, Int.negSucc 8131071, Int.ofNat 21197251, Int.ofNat 11451648,
    Int.negSucc 8948994, Int.negSucc 12227047, Int.ofNat 121341, Int.ofNat 8668368, Int.ofNat 3089005, Int.negSucc 5049063, Int.negSucc 3125250, Int.ofNat 2876414,
    Int.ofNat 2253834, Int.negSucc 1867044, Int.negSucc 1198872, Int.ofNat 1310813, Int.ofNat 323224, Int.negSucc 854384, Int.ofNat 155562, Int.ofNat 370949,
    Int.negSucc 311682, Int.ofNat 42634, Int.ofNat 119251, Int.negSucc 103354, Int.ofNat 29080, Int.ofNat 74792, Int.negSucc 120154, Int.ofNat 140164
],
  [
    Int.ofNat 50120943484763, Int.negSucc 340455964169158, Int.ofNat 503699439863668, Int.ofNat 9207498586788, Int.negSucc 662758377261876, Int.ofNat 648139469899052, Int.negSucc 107589409347848, Int.negSucc 270890630719715,
    Int.ofNat 248360594952605, Int.negSucc 77583702505799, Int.negSucc 17936119449387, Int.ofNat 27697657865706, Int.negSucc 13169391625027, Int.ofNat 3800695174999, Int.negSucc 709413037583, Int.ofNat 93881697634,
    Int.negSucc 28261611045, Int.negSucc 21743412425, Int.ofNat 14389592439, Int.ofNat 20600384008, Int.negSucc 5012179911, Int.negSucc 10477058168, Int.ofNat 548947933, Int.ofNat 3418965200,
    Int.ofNat 154088746, Int.negSucc 779973003, Int.negSucc 4808197, Int.ofNat 188700419, Int.negSucc 23218644, Int.negSucc 81860963, Int.negSucc 16615880, Int.ofNat 29430623,
    Int.ofNat 28585132, Int.ofNat 3189378, Int.negSucc 17617511, Int.negSucc 13523818, Int.ofNat 5389259, Int.ofNat 12323717, Int.ofNat 701152, Int.negSucc 8954948,
    Int.negSucc 1805622, Int.ofNat 6333187, Int.ofNat 893036, Int.negSucc 4409963, Int.ofNat 563915, Int.ofNat 2494231, Int.negSucc 1548373, Int.negSucc 488351,
    Int.ofNat 943736, Int.negSucc 366629, Int.negSucc 168524, Int.ofNat 226622, Int.negSucc 111060, Int.ofNat 78664, Int.negSucc 85511, Int.ofNat 146753
],
  [
    Int.negSucc 20350153956684, Int.ofNat 57521141646749, Int.negSucc 39977161125698, Int.negSucc 50783607275295, Int.ofNat 99689942716584, Int.negSucc 36344346505584, Int.negSucc 45715822222454, Int.ofNat 53899308572837,
    Int.negSucc 13275059165188, Int.negSucc 15026609441605, Int.ofNat 16685572344884, Int.negSucc 8609296863730, Int.ofNat 2836624639890, Int.negSucc 647327693096, Int.ofNat 106192558834, Int.negSucc 7556856998,
    Int.ofNat 3204516380, Int.negSucc 2598427511, Int.negSucc 7322663762, Int.ofNat 597479875, Int.ofNat 6241575603, Int.ofNat 910611756, Int.negSucc 3064592283, Int.negSucc 1038863320,
    Int.ofNat 928577525, Int.ofNat 540885593, Int.negSucc 147974570, Int.negSucc 164713425, Int.ofNat 3415868, Int.ofNat 30178837, Int.negSucc 4145101, Int.negSucc 8277064,
    Int.ofNat 6320370, Int.ofNat 8892796, Int.negSucc 1487031, Int.negSucc 7994530, Int.negSucc 2140803, Int.ofNat 5499111, Int.ofNat 3080187, Int.negSucc 3500141,
    Int.negSucc 2572870, Int.ofNat 2494249, Int.ofNat 1410961, Int.negSucc 1896271, Int.negSucc 296868, Int.ofNat 1216397, Int.negSucc 350323, Int.negSucc 438310,
    Int.ofNat 440752, Int.negSucc 81261, Int.negSucc 95035, Int.ofNat 62356, Int.ofNat 22107, Int.negSucc 44322, Int.ofNat 35731, Int.negSucc 12563
]
]

private def cd_LL_l3a_c3_fst_p2 : List (List Int) := [
  [
    Int.ofNat 18348711906863, Int.negSucc 27695567716212, Int.negSucc 12494925080823, Int.ofNat 57857344958047, Int.negSucc 37481483051870, Int.negSucc 34487537407756, Int.ofNat 65626375194565, Int.negSucc 29936324848650,
    Int.negSucc 14706297265733, Int.ofNat 27155088792581, Int.negSucc 17498614619059, Int.ofNat 6802456232787, Int.negSucc 1756277381441, Int.ofNat 302193756075, Int.negSucc 41401114033, Int.negSucc 1131060568,
    Int.ofNat 3088721959, Int.ofNat 8176847863, Int.ofNat 3692584519, Int.negSucc 7383699845, Int.negSucc 5087871035, Int.ofNat 3507195020, Int.ofNat 3252044683, Int.negSucc 910210931,
    Int.negSucc 1345665256, Int.ofNat 77986116, Int.ofNat 399929824, Int.ofNat 26709955, Int.negSucc 105015365, Int.negSucc 14796559, Int.ofNat 37014975, Int.ofNat 13700341,
    Int.negSucc 15736240, Int.negSucc 15160624, Int.ofNat 3799317, Int.ofNat 12604274, Int.ofNat 1832477, Int.negSucc 8613429, Int.negSucc 3190753, Int.ofNat 5634186,
    Int.ofNat 2596984, Int.negSucc 3854095, Int.negSucc 1248465, Int.ofNat 2604973, Int.ofNat 672, Int.negSucc 1552733, Int.ofNat 650209, Int.ofNat 472153,
    Int.negSucc 602222, Int.ofNat 179385, Int.ofNat 149781, Int.negSucc 151233, Int.ofNat 38924, Int.ofNat 104840, Int.negSucc 157217, Int.ofNat 178205
],
  [
    Int.negSucc 67115821102077, Int.ofNat 431300758287369, Int.negSucc 624934044277941, Int.negSucc 25049215066808, Int.ofNat 834510186877463, Int.negSucc 799306439833152, Int.ofNat 118713705367242, Int.ofNat 344151203490886,
    Int.negSucc 305516030160488, Int.ofNat 89967094168969, Int.ofNat 26596360624395, Int.negSucc 36150147182641, Int.ofNat 16829898999917, Int.negSucc 4806165885453, Int.ofNat 894837992665, Int.negSucc 116899748687,
    Int.ofNat 32922055600, Int.ofNat 23517946903, Int.negSucc 18035344051, Int.negSucc 21697656864, Int.ofNat 7565027195, Int.ofNat 10712332466, Int.negSucc 1917919307, Int.negSucc 3415440698,
    Int.ofNat 487434597, Int.ofNat 807717105, Int.negSucc 250007668, Int.negSucc 241692315, Int.ofNat 97382600, Int.ofNat 118599224, Int.ofNat 7386026, Int.negSucc 43579301,
    Int.negSucc 33335518, Int.negSucc 1172765, Int.ofNat 21397851, Int.ofNat 14998158, Int.negSucc 6592450, Int.negSucc 13871359, Int.negSucc 789181, Int.ofNat 9984983,
    Int.ofNat 2143430, Int.negSucc 7048641, Int.negSucc 1164777, Int.ofNat 4995277, Int.negSucc 518791, Int.negSucc 2851969, Int.ofNat 1730479, Int.ofNat 580834,
    Int.negSucc 1056155, Int.ofNat 391946, Int.ofNat 201523, Int.negSucc 266817, Int.ofNat 141457, Int.negSucc 140621, Int.ofNat 161607, Int.negSucc 251300
],
  [
    Int.ofNat 134266302822466, Int.negSucc 730728693026400, Int.ofNat 980360680246293, Int.ofNat 128616013798526, Int.negSucc 1393452588016526, Int.ofNat 1227322472581994, Int.negSucc 89410146365728, Int.negSucc 598080387834929,
    Int.ofNat 468220940899855, Int.negSucc 103590672703397, Int.negSucc 68865259536714, Int.ofNat 68131006174599, Int.negSucc 29596948808687, Int.ofNat 8158404406632, Int.negSucc 1492367853364, Int.ofNat 183113545556,
    Int.negSucc 54793057162, Int.negSucc 30216609321, Int.ofNat 40638187986, Int.ofNat 31783382047, Int.negSucc 22989217772, Int.negSucc 18308845367, Int.ofNat 8534269029, Int.ofNat 7437466630,
    Int.negSucc 2357161988, Int.negSucc 2381088366, Int.ofNat 567684569, Int.ofNat 708566007, Int.negSucc 112999103, Int.negSucc 233787997, Int.negSucc 14763739, Int.ofNat 75906302,
    Int.ofNat 39265112, Int.negSucc 12482463, Int.negSucc 28445609, Int.negSucc 8177830, Int.ofNat 13373565, Int.ofNat 10580685, Int.negSucc 4519720, Int.negSucc 8388034,
    Int.ofNat 1715119, Int.ofNat 5808866, Int.negSucc 1011011, Int.negSucc 3786065, Int.ofNat 1373577, Int.ofNat 1891050, Int.negSucc 1894627, Int.negSucc 24160,
    Int.ofNat 729400, Int.negSucc 434924, Int.negSucc 132991, Int.ofNat 299316, Int.negSucc 268931, Int.ofNat 262335, Int.negSucc 251383, Int.ofNat 318561
],
  [
    Int.negSucc 118441103843584, Int.ofNat 436545661778008, Int.negSucc 442545548468599, Int.negSucc 229549115246027, Int.ofNat 788239551169021, Int.negSucc 499707770046670, Int.negSucc 145503943393511, Int.ofNat 378226559797971,
    Int.negSucc 186164219395826, Int.negSucc 27706978600535, Int.ofNat 84053905824475, Int.negSucc 52864371069464, Int.ofNat 19510177541207, Int.negSucc 4852873560274, Int.ofNat 847490969285, Int.negSucc 86939887428,
    Int.ofNat 17092591306, Int.negSucc 8560307375, Int.negSucc 28723813414, Int.ofNat 6152111740, Int.ofNat 24142060907, Int.negSucc 1858912079, Int.negSucc 12507899983, Int.negSucc 398630088,
    Int.ofNat 4658353523, Int.ofNat 583707832, Int.negSucc 1378171400, Int.negSucc 283205111, Int.ofNat 385261763, Int.ofNat 124200798, Int.negSucc 121237941, Int.negSucc 77689394,
    Int.ofNat 33501874, Int.ofNat 55438157, Int.ofNat 2364786, Int.negSucc 35902744, Int.negSucc 12728105, Int.ofNat 21333247, Int.ofNat 12070420, Int.negSucc 12903243,
    Int.negSucc 8584920, Int.ofNat 8586455, Int.ofNat 4192167, Int.negSucc 5736427, Int.negSucc 712343, Int.ofNat 3586440, Int.negSucc 930951, Int.negSucc 1397744,
    Int.ofNat 1396201, Int.negSucc 307173, Int.negSucc 431165, Int.ofNat 374559, Int.negSucc 51957, Int.negSucc 461088, Int.ofNat 668219, Int.negSucc 801091
],
  [
    Int.ofNat 63242524778581, Int.negSucc 283209411852815, Int.ofNat 339549521424848, Int.ofNat 90333051334199, Int.negSucc 523545036568001, Int.ofNat 408625026908236, Int.ofNat 18650038526061, Int.negSucc 233977054113369,
    Int.ofNat 153078737130618, Int.negSucc 14575650644082, Int.negSucc 38503902619625, Int.ofNat 29609676811732, Int.negSucc 11901713808433, Int.ofNat 3128013007342, Int.negSucc 565835861504, Int.ofNat 66650611721,
    Int.negSucc 9489654898, Int.ofNat 1310621630, Int.ofNat 10579046333, Int.negSucc 3750348972, Int.negSucc 8782687901, Int.ofNat 3469947716, Int.ofNat 5091365321, Int.negSucc 1779961317,
    Int.negSucc 2452846230, Int.ofNat 536827283, Int.ofNat 1014479130, Int.negSucc 29723881, Int.negSucc 347210451, Int.negSucc 73663034, Int.ofNat 88148453, Int.ofNat 54064736,
    Int.negSucc 8704187, Int.negSucc 25514926, Int.negSucc 7219413, Int.ofNat 10358861, Int.ofNat 6056456, Int.negSucc 4474418, Int.negSucc 2990924, Int.ofNat 2446968,
    Int.ofNat 1270425, Int.negSucc 1355525, Int.negSucc 228374, Int.ofNat 405994, Int.negSucc 124455, Int.negSucc 187915, Int.negSucc 35274, Int.ofNat 145269,
    Int.negSucc 159332, Int.ofNat 75814, Int.ofNat 106599, Int.negSucc 118606, Int.ofNat 42313, Int.ofNat 309474, Int.negSucc 480143, Int.ofNat 638284
],
  [
    Int.negSucc 84715068108942, Int.ofNat 489665504411334, Int.negSucc 677744530234432, Int.negSucc 62099985563684, Int.ofNat 937289812558024, Int.negSucc 855573788709771, Int.ofNat 90888736377533, Int.ofNat 395053846610241,
    Int.negSucc 325940568649559, Int.ofNat 82243597356835, Int.ofNat 39689427041862, Int.negSucc 43720449586423, Int.ofNat 19505975770195, Int.negSucc 5449266586083, Int.ofNat 1005985058970, Int.negSucc 128256239875,
    Int.ofNat 32987196567, Int.ofNat 20466839905, Int.negSucc 20173774952, Int.negSucc 18166034989, Int.ofNat 9885018641, Int.ofNat 8461896016, Int.negSucc 3343683978, Int.negSucc 2430081082,
    Int.ofNat 1161689206, Int.ofNat 477296931, Int.negSucc 531999171, Int.negSucc 160743126, Int.ofNat 210273110, Int.ofNat 115919009, Int.negSucc 34606107, Int.negSucc 58402197,
    Int.negSucc 21373976, Int.ofNat 12361794, Int.ofNat 20824564, Int.ofNat 6254898, Int.negSucc 8900686, Int.negSucc 8819553, Int.ofNat 1361808, Int.ofNat 6978425,
    Int.ofNat 764627, Int.negSucc 5174397, Int.negSucc 577338, Int.ofNat 3894690, Int.negSucc 532035, Int.negSucc 2209926, Int.ofNat 1505716, Int.ofNat 344526,
    Int.negSucc 791563, Int.ofNat 311359, Int.ofNat 86181, Int.negSucc 136691, Int.ofNat 75312, Int.negSucc 250501, Int.ofNat 357925, Int.negSucc 506215
],
  [
    Int.negSucc 5254814118567, Int.ofNat 206122460861170, Int.negSucc 398800363397879, Int.ofNat 94401959537771, Int.ofNat 430461912127285, Int.negSucc 545532644064384, Int.ofNat 195375759163657, Int.ofNat 150484551370491,
    Int.negSucc 211790374424408, Int.ofNat 105710883068385, Int.negSucc 17250632810980, Int.negSucc 8811590219544, Int.ofNat 6778603385109, Int.negSucc 2317725714883, Int.ofNat 459195745409, Int.negSucc 69679951818,
    Int.ofNat 29310117531, Int.ofNat 30242393811, Int.negSucc 9942802919, Int.negSucc 30143508110, Int.ofNat 203512439, Int.ofNat 16519884347, Int.ofNat 2222166387, Int.negSucc 6204775135,
    Int.negSucc 1423617104, Int.ofNat 1853662150, Int.ofNat 588179954, Int.negSucc 526082906, Int.negSucc 263126241, Int.ofNat 132462874, Int.ofNat 145741417, Int.ofNat 6508363,
    Int.negSucc 71159659, Int.negSucc 46176280, Int.ofNat 21506861, Int.ofNat 42905916, Int.ofNat 1861504, Int.negSucc 29322800, Int.negSucc 7992440, Int.ofNat 18868924,
    Int.ofNat 6571692, Int.negSucc 12438694, Int.negSucc 3069652, Int.ofNat 8066134, Int.negSucc 347668, Int.negSucc 4660850, Int.ofNat 2253169, Int.ofNat 1319769,
    Int.negSucc 1805605, Int.ofNat 602169, Int.ofNat 580023, Int.negSucc 690947, Int.ofNat 367529, Int.ofNat 224904, Int.negSucc 501640, Int.ofNat 617199
],
  [
    Int.ofNat 165064871245662, Int.negSucc 958888821237152, Int.ofNat 1327839418259108, Int.ofNat 125096526083819, Int.negSucc 1842027782629237, Int.ofNat 1678217704637249, Int.negSucc 174311322436100, Int.negSucc 779427708280951,
    Int.ofNat 641796575602110, Int.negSucc 161873775969933, Int.negSucc 78020824955576, Int.ofNat 85930797028629, Int.negSucc 38324503365873, Int.ofNat 10717424074549, Int.negSucc 1971490921047, Int.ofNat 245552073826,
    Int.negSucc 78471960776, Int.negSucc 47982465437, Int.ofNat 55039814947, Int.ofNat 50895800340, Int.negSucc 29580843170, Int.negSucc 29639836825, Int.ofNat 10236882647, Int.ofNat 12183303880,
    Int.negSucc 2455114596, Int.negSucc 3958463170, Int.ofNat 417171266, Int.ofNat 1167249433, Int.ofNat 9295050, Int.negSucc 348943450, Int.negSucc 90294668, Int.ofNat 86410307,
    Int.ofNat 77283402, Int.ofNat 4845548, Int.negSucc 42122513, Int.negSucc 26746973, Int.ofNat 15255738, Int.ofNat 23828522, Int.negSucc 2730802, Int.negSucc 17118457,
    Int.ofNat 36271, Int.ofNat 11482232, Int.negSucc 377937, Int.negSucc 7297773, Int.ofNat 1895196, Int.ofNat 3812437, Int.negSucc 3081770, Int.negSucc 451890,
    Int.ofNat 1491794, Int.negSucc 751338, Int.negSucc 394687, Int.ofNat 658384, Int.negSucc 506439, Int.ofNat 202191, Int.negSucc 39687, Int.ofNat 40052
]
]

private def cd_LL_l3a_c3_fst_p3 : List (List Int) := [
  [
    Int.negSucc 88106864675470, Int.ofNat 231547245233724, Int.negSucc 140371637900461, Int.negSucc 221886375803201, Int.ofNat 388086529634827, Int.negSucc 110846302729796, Int.negSucc 207742535065472, Int.ofNat 213629488648442,
    Int.negSucc 36633418703468, Int.negSucc 73834370670148, Int.ofNat 72819403015610, Int.negSucc 36013683724348, Int.ofNat 11535772465489, Int.negSucc 2555624607093, Int.ofNat 421231030897, Int.negSucc 29973582437,
    Int.negSucc 1237889297, Int.negSucc 23896236382, Int.negSucc 20596657406, Int.ofNat 21009567432, Int.ofNat 22826474036, Int.negSucc 9472371657, Int.negSucc 13724857976, Int.ofNat 1906132970,
    Int.ofNat 5571380330, Int.ofNat 261367615, Int.negSucc 1642687629, Int.negSucc 306068656, Int.ofNat 401528491, Int.ofNat 124616941, Int.negSucc 114990619, Int.negSucc 63498900,
    Int.ofNat 40987112, Int.ofNat 50211694, Int.negSucc 7064172, Int.negSucc 38542253, Int.negSucc 7750131, Int.ofNat 26044097, Int.ofNat 10796522, Int.negSucc 17132161,
    Int.negSucc 8618628, Int.ofNat 11861420, Int.ofNat 4105266, Int.negSucc 8063394, Int.negSucc 77945, Int.ofNat 4845427, Int.negSucc 1920749, Int.negSucc 1510802,
    Int.ofNat 1895640, Int.negSucc 550442, Int.negSucc 426801, Int.ofNat 394488, Int.negSucc 30695, Int.negSucc 404735, Int.ofNat 545749, Int.negSucc 613977
],
  [
    Int.negSucc 95758417316318, Int.ofNat 648857499817357, Int.negSucc 956190300106798, Int.negSucc 26536552169466, Int.ofNat 1269538315606519, Int.negSucc 1231199491464431, Int.ofNat 194411043073157, Int.ofNat 523852598192063,
    Int.negSucc 474586788238708, Int.ofNat 146019014256148, Int.ofNat 35886048080027, Int.negSucc 53541362173601, Int.ofNat 25308165564299, Int.negSucc 7295697157705, Int.ofNat 1351081009754, Int.negSucc 174564283353,
    Int.ofNat 67218256075, Int.ofNat 51122129524, Int.negSucc 39560638291, Int.negSucc 55472888540, Int.ofNat 15517978092, Int.ofNat 32690904237, Int.negSucc 1773272249, Int.negSucc 13010288028,
    Int.negSucc 1396170817, Int.ofNat 3750423326, Int.ofNat 927875548, Int.negSucc 847943995, Int.negSucc 348500717, Int.ofNat 177746167, Int.ofNat 134824116, Int.negSucc 27782095,
    Int.negSucc 67392002, Int.negSucc 17970446, Int.ofNat 32550723, Int.ofNat 28317055, Int.negSucc 11314948, Int.negSucc 24122317, Int.ofNat 1591461, Int.ofNat 17762890,
    Int.ofNat 349898, Int.negSucc 12118686, Int.ofNat 613236, Int.ofNat 7465100, Int.negSucc 2253154, Int.negSucc 3853964, Int.ofNat 3116969, Int.ofNat 431458,
    Int.negSucc 1607829, Int.ofNat 842391, Int.ofNat 330955, Int.negSucc 560855, Int.ofNat 365591, Int.ofNat 70076, Int.negSucc 264245, Int.ofNat 342668
],
  [
    Int.ofNat 85604453597154, Int.negSucc 299922040849066, Int.ofNat 286884121236033, Int.ofNat 178249327917666, Int.negSucc 539645872206873, Int.ofNat 316230927784773, Int.ofNat 126267187740798, Int.negSucc 265514241734823,
    Int.ofNat 118327863261164, Int.ofNat 29564148783249, Int.negSucc 63160741081810, Int.ofNat 37977455544306, Int.negSucc 13695364525452, Int.ofNat 3357008695059, Int.negSucc 578112812688, Int.ofNat 53023400767,
    Int.negSucc 18081384665, Int.ofNat 5284099287, Int.ofNat 30646689404, Int.ofNat 1259814567, Int.negSucc 25409769758, Int.negSucc 4903904392, Int.ofNat 12719928609, Int.ofNat 4448668189,
    Int.negSucc 4150817722, Int.negSucc 2330959966, Int.ofNat 807997365, Int.ofNat 799658060, Int.negSucc 47503020, Int.negSucc 187970232, Int.negSucc 11047593, Int.ofNat 41163610,
    Int.negSucc 2272907, Int.negSucc 21663763, Int.negSucc 1245712, Int.ofNat 17611537, Int.ofNat 7045807, Int.negSucc 12520026, Int.negSucc 8651473, Int.ofNat 8300543,
    Int.ofNat 7310200, Int.negSucc 6276673, Int.negSucc 3992508, Int.ofNat 5000119, Int.ofNat 877537, Int.negSucc 3271400, Int.ofNat 844360, Int.ofNat 1190876,
    Int.negSucc 1194015, Int.ofNat 202682, Int.ofNat 160129, Int.negSucc 14323, Int.negSucc 215359, Int.ofNat 163797, Int.negSucc 59588, Int.negSucc 39678
],
  [
    Int.ofNat 31296031079728, Int.negSucc 297346882857075, Int.ofNat 484568046187168, Int.negSucc 36037972570943, Int.negSucc 598120003692920, Int.ofNat 640496951574315, Int.negSucc 152190722744689, Int.negSucc 235130886312968,
    Int.ofNat 248821873378220, Int.negSucc 96118719178488, Int.negSucc 2669939302944, Int.ofNat 20700459560755, Int.negSucc 11047965533302, Int.ofNat 3361476647670, Int.negSucc 631987480769, Int.ofNat 89613510582,
    Int.negSucc 36581670996, Int.negSucc 36036937879, Int.ofNat 12706409389, Int.ofNat 36681997255, Int.ofNat 1961144873, Int.negSucc 19909635433, Int.negSucc 5748248554, Int.ofNat 6577911787,
    Int.ofNat 3573956413, Int.negSucc 1152493124, Int.negSucc 1242036176, Int.negSucc 11355411, Int.ofNat 260418228, Int.ofNat 43233232, Int.negSucc 42988475, Int.negSucc 1124382,
    Int.ofNat 22891777, Int.ofNat 3927900, Int.negSucc 17107655, Int.negSucc 12356091, Int.ofNat 7731473, Int.ofNat 13439904, Int.negSucc 1218255, Int.negSucc 11118279,
    Int.negSucc 714007, Int.ofNat 8262806, Int.negSucc 153233, Int.negSucc 5496226, Int.ofNat 1563502, Int.ofNat 2938735, Int.negSucc 2235785, Int.negSucc 324436,
    Int.ofNat 1223120, Int.negSucc 604170, Int.negSucc 55421, Int.ofNat 123097, Int.ofNat 15306, Int.negSucc 65886, Int.ofNat 27026, Int.ofNat 16925
],
  [
    Int.negSucc 51312580420530, Int.ofNat 200402958173523, Int.negSucc 212208827981844, Int.negSucc 99825126164552, Int.ofNat 370950402505130, Int.negSucc 245935336221612, Int.negSucc 58667220565149, Int.ofNat 178134780569382,
    Int.negSucc 94475483766644, Int.negSucc 6610737171213, Int.ofNat 36339593399631, Int.negSucc 23855970215120, Int.ofNat 8974436200782, Int.negSucc 2272295284385, Int.ofNat 391693248209, Int.negSucc 38925521203,
    Int.ofNat 19631481867, Int.ofNat 6641329191, Int.negSucc 21334496161, Int.negSucc 12481920032, Int.ofNat 13592007817, Int.ofNat 10220093037, Int.negSucc 4785719036, Int.negSucc 5390855772,
    Int.ofNat 608271270, Int.ofNat 1907002069, Int.ofNat 268018372, Int.negSucc 422994204, Int.negSucc 152801884, Int.ofNat 47102325, Int.ofNat 21798650, Int.negSucc 10349830,
    Int.ofNat 6343736, Int.ofNat 16530714, Int.ofNat 966472, Int.negSucc 14091355, Int.negSucc 7134657, Int.ofNat 8408291, Int.ofNat 7781133, Int.negSucc 4496803,
    Int.negSucc 6107193, Int.ofNat 3153950, Int.ofNat 3637164, Int.negSucc 2801922, Int.negSucc 1353949, Int.ofNat 2023935, Int.negSucc 96455, Int.negSucc 980825,
    Int.ofNat 658297, Int.ofNat 24887, Int.negSucc 204161, Int.ofNat 93614, Int.ofNat 58553, Int.negSucc 30167, Int.negSucc 10232, Int.ofNat 84082
],
  [
    Int.negSucc 2389970310824, Int.ofNat 116149441628620, Int.negSucc 226914039394542, Int.ofNat 55602208528365, Int.ofNat 243168505076464, Int.negSucc 311017289629813, Int.ofNat 113253354546148, Int.ofNat 84402954073040,
    Int.negSucc 120775416718383, Int.ofNat 60966787937780, Int.negSucc 10402747406794, Int.negSucc 4766204598334, Int.ofNat 3790378875873, Int.negSucc 1303202840173, Int.ofNat 257918127190, Int.negSucc 43008398718,
    Int.ofNat 13667960155, Int.ofNat 18598725513, Int.ofNat 1798971241, Int.negSucc 15849219781, Int.negSucc 7362188136, Int.ofNat 6685579909, Int.ofNat 5705897437, Int.negSucc 1034648468,
    Int.negSucc 2419920013, Int.negSucc 418794940, Int.ofNat 570045742, Int.ofNat 286242762, Int.negSucc 40070081, Int.negSucc 61987138, Int.negSucc 6759886, Int.negSucc 489090,
    Int.negSucc 10324343, Int.negSucc 3103453, Int.ofNat 9949138, Int.ofNat 9851476, Int.negSucc 2739719, Int.negSucc 9940171, Int.negSucc 1833358, Int.ofNat 7733912,
    Int.ofNat 2705815, Int.negSucc 5884855, Int.negSucc 1354546, Int.ofNat 4348018, Int.negSucc 371228, Int.negSucc 2554058, Int.ofNat 1380388, Int.ofNat 559298,
    Int.negSucc 976612, Int.ofNat 338863, Int.ofNat 64400, Int.negSucc 42381, Int.negSucc 87493, Int.ofNat 3028, Int.ofNat 95232, Int.negSucc 194101
],
  [
    Int.ofNat 25281969067921, Int.negSucc 123692282785653, Int.ofNat 154759980459644, Int.ofNat 36492512642968, Int.negSucc 236708477385427, Int.ofNat 190735955769834, Int.ofNat 3412182067131, Int.negSucc 106840499761699,
    Int.ofNat 74073397831957, Int.negSucc 10851067430426, Int.negSucc 15318969964553, Int.ofNat 12721782429344, Int.negSucc 5244024068949, Int.ofNat 1407340702450, Int.negSucc 248260300074, Int.ofNat 29410809747,
    Int.negSucc 13817861753, Int.negSucc 9761459003, Int.ofNat 9088227421, Int.ofNat 12028236329, Int.negSucc 2957979086, Int.negSucc 7643002655, Int.negSucc 639179053, Int.ofNat 2993644945,
    Int.ofNat 1098496674, Int.negSucc 636095750, Int.negSucc 516129686, Int.negSucc 9340212, Int.ofNat 108207759, Int.ofNat 42525004, Int.ofNat 8812395, Int.ofNat 1875193,
    Int.negSucc 10505914, Int.negSucc 14502279, Int.negSucc 1669880, Int.ofNat 9951856, Int.ofNat 5798884, Int.negSucc 4378283, Int.negSucc 4953804, Int.ofNat 1480144,
    Int.ofNat 3295992, Int.negSucc 643684, Int.negSucc 2015651, Int.ofNat 619315, Int.ofNat 1018439, Int.negSucc 590599, Int.negSucc 339723, Int.ofNat 511328,
    Int.negSucc 148239, Int.negSucc 113797, Int.ofNat 188821, Int.negSucc 153419, Int.ofNat 83429, Int.ofNat 25499, Int.negSucc 94579, Int.ofNat 113240
],
  [
    Int.negSucc 8106957360027, Int.negSucc 26315636729367, Int.ofNat 84946161089566, Int.negSucc 50349840113643, Int.negSucc 62423261717003, Int.ofNat 124317095634565, Int.negSucc 74399429049310, Int.negSucc 11416136021437,
    Int.ofNat 47788355246132, Int.negSucc 34587222094134, Int.ofNat 12633679044431, Int.negSucc 1940395462747, Int.negSucc 366007690639, Int.ofNat 279712852447, Int.negSucc 69001752176, Int.ofNat 15782493397,
    Int.negSucc 1899734055, Int.negSucc 6029824201, Int.negSucc 4690091376, Int.ofNat 3033233802, Int.ofNat 4809735457, Int.ofNat 122474473, Int.negSucc 2303840487, Int.negSucc 923136295,
    Int.ofNat 493627025, Int.ofNat 497248294, Int.ofNat 55482588, Int.negSucc 103178782, Int.negSucc 53115027, Int.negSucc 10273534, Int.negSucc 5780480, Int.ofNat 3238200,
    Int.ofNat 16518627, Int.ofNat 11772480, Int.negSucc 6455536, Int.negSucc 13565905, Int.negSucc 1692938, Int.ofNat 9697114, Int.ofNat 4295113, Int.negSucc 6165559,
    Int.negSucc 3785995, Int.ofNat 4293513, Int.ofNat 2132118, Int.negSucc 3220524, Int.negSucc 402402, Int.ofNat 2026045, Int.negSucc 690384, Int.negSucc 687592,
    Int.ofNat 722530, Int.negSucc 147892, Int.negSucc 183296, Int.ofNat 158429, Int.negSucc 30308, Int.negSucc 8173, Int.ofNat 6150, Int.ofNat 38111
]
]

private def cd_LL_l3a_c3_fst_p4 : List (List Int) := [
  [
    Int.negSucc 7782736145435, Int.ofNat 72790967894760, Int.negSucc 118499521614082, Int.ofNat 9254579604804, Int.ofNat 145518451428581, Int.negSucc 156353657376042, Int.ofNat 37698937902753, Int.ofNat 56778805407714,
    Int.negSucc 60408456791792, Int.ofNat 23393838797956, Int.ofNat 625435626077, Int.negSucc 5028547758590, Int.ofNat 2687819371989, Int.negSucc 816803758955, Int.ofNat 154607675856, Int.negSucc 22439646310,
    Int.ofNat 7292794205, Int.ofNat 7651063088, Int.negSucc 1547200418, Int.negSucc 6999481264, Int.negSucc 1319122530, Int.ofNat 3301707057, Int.ofNat 1580774158, Int.negSucc 787501635,
    Int.negSucc 780361040, Int.negSucc 18926716, Int.ofNat 201835315, Int.ofNat 74903835, Int.negSucc 14799416, Int.negSucc 16884865, Int.negSucc 4200328, Int.negSucc 3193052,
    Int.negSucc 3072284, Int.ofNat 1226585, Int.ofNat 4181910, Int.ofNat 2166158, Int.negSucc 1898896, Int.negSucc 2917901, Int.ofNat 79516, Int.ofNat 2485985,
    Int.ofNat 465970, Int.negSucc 1934536, Int.negSucc 199705, Int.ofNat 1412468, Int.negSucc 253281, Int.negSucc 799368, Int.ofNat 522678, Int.ofNat 124986,
    Int.negSucc 312109, Int.ofNat 129143, Int.ofNat 3032, Int.negSucc 3551, Int.negSucc 30262, Int.negSucc 13572, Int.ofNat 54543, Int.negSucc 92384
],
  [
    Int.ofNat 7525362267787, Int.negSucc 20802804675986, Int.ofNat 13346264936961, Int.ofNat 20396570667913, Int.negSucc 37014171471973, Int.ofNat 11710871026217, Int.ofNat 18984244967932, Int.negSucc 20860142412389,
    Int.ofNat 4724338952215, Int.ofNat 6030658501559, Int.negSucc 6459591085841, Int.ofNat 3279786613915, Int.negSucc 1067791952979, Int.ofNat 242236343610, Int.negSucc 37662586436, Int.ofNat 2884399614,
    Int.negSucc 2548549123, Int.negSucc 999523644, Int.ofNat 2660199777, Int.ofNat 2095215575, Int.negSucc 1215266692, Int.negSucc 1695077170, Int.ofNat 3308795, Int.ofNat 766960521,
    Int.ofNat 299917210, Int.negSucc 161306572, Int.negSucc 168025892, Int.negSucc 24760290, Int.ofNat 33636358, Int.ofNat 24924699, Int.ofNat 10181039, Int.negSucc 501866,
    Int.negSucc 9074059, Int.negSucc 8131399, Int.ofNat 1455296, Int.ofNat 6899735, Int.ofNat 2088152, Int.negSucc 3991417, Int.negSucc 2468471, Int.ofNat 2118409,
    Int.ofNat 1815966, Int.negSucc 1310111, Int.negSucc 1050218, Int.ofNat 967502, Int.ofNat 362998, Int.negSucc 653648, Int.ofNat 81317, Int.ofNat 309717,
    Int.negSucc 218405, Int.ofNat 8736, Int.ofNat 112436, Int.negSucc 104580, Int.ofNat 51943, Int.ofNat 15703, Int.negSucc 51554, Int.ofNat 57236
],
  [
    Int.negSucc 1359881767201, Int.negSucc 23282696452567, Int.ofNat 52858092618821, Int.negSucc 19846360887255, Int.negSucc 49733844628242, Int.ofNat 73999195052349, Int.negSucc 33845723216114, Int.negSucc 14650925098931,
    Int.ofNat 28388589009058, Int.negSucc 16738949644094, Int.ofNat 4387337173866, Int.ofNat 257670977886, Int.negSucc 638256318705, Int.ofNat 253986103327, Int.negSucc 54284468306, Int.ofNat 9637256025,
    Int.negSucc 1893610764, Int.negSucc 3046668549, Int.negSucc 956342900, Int.ofNat 1922901228, Int.ofNat 1294272573, Int.negSucc 406948539, Int.negSucc 610804558, Int.negSucc 134353758,
    Int.ofNat 84759520, Int.ofNat 91679260, Int.ofNat 46509532, Int.ofNat 786827, Int.negSucc 18368588, Int.negSucc 16284848, Int.negSucc 8078026, Int.ofNat 2368290,
    Int.ofNat 9626730, Int.ofNat 6312122, Int.negSucc 3412455, Int.negSucc 6917908, Int.negSucc 747684, Int.ofNat 4805812, Int.ofNat 1963036, Int.negSucc 3007222,
    Int.negSucc 1686884, Int.ofNat 2040818, Int.ofNat 937772, Int.negSucc 1482811, Int.negSucc 163358, Int.ofNat 921615, Int.negSucc 326687, Int.negSucc 312013,
    Int.ofNat 330561, Int.negSucc 71972, Int.negSucc 97842, Int.ofNat 94688, Int.negSucc 35011, Int.negSucc 6825, Int.ofNat 21206, Int.negSucc 10527
],
  [
    Int.negSucc 1863653339126, Int.ofNat 24965439528566, Int.negSucc 43815058337734, Int.ofNat 6827502069418, Int.ofNat 50475470475305, Int.negSucc 58681561218323, Int.ofNat 17627624639860, Int.ofNat 18627371604378,
    Int.negSucc 22586653930109, Int.ofNat 9978352518922, Int.negSucc 766196370984, Int.negSucc 1432165425520, Int.ofNat 872527738720, Int.negSucc 277935823097, Int.ofNat 54106120495, Int.negSucc 8144415047,
    Int.ofNat 2321047112, Int.ofNat 2552954116, Int.negSucc 323689189, Int.negSucc 2140622601, Int.negSucc 443062945, Int.ofNat 907928892, Int.ofNat 406855370, Int.negSucc 186209740,
    Int.negSucc 155198371, Int.negSucc 2363528, Int.ofNat 23094648, Int.ofNat 5454826, Int.ofNat 1480105, Int.ofNat 3699863, Int.ofNat 2438399, Int.negSucc 1637269,
    Int.negSucc 3841820, Int.negSucc 1707900, Int.ofNat 1975262, Int.ofNat 2579879, Int.negSucc 202879, Int.negSucc 2069200, Int.negSucc 541754, Int.ofNat 1425525,
    Int.ofNat 571524, Int.negSucc 1009636, Int.negSucc 303320, Int.ofNat 726194, Int.negSucc 10832, Int.negSucc 432478, Int.ofNat 206805, Int.ofNat 115306,
    Int.negSucc 160739, Int.ofNat 48787, Int.ofNat 31552, Int.negSucc 32484, Int.ofNat 8087, Int.negSucc 782, Int.ofNat 2350, Int.negSucc 11657
],
  [
    Int.ofNat 1723426403009, Int.negSucc 8720857403978, Int.ofNat 11152184944629, Int.ofNat 2282229596547, Int.negSucc 16712061986319, Int.ofNat 13826707226895, Int.negSucc 130949693614, Int.negSucc 7449938757062,
    Int.ofNat 5354948575091, Int.negSucc 912451411778, Int.negSucc 1003886923264, Int.ofNat 873503234277, Int.negSucc 365560682787, Int.ofNat 98889667333, Int.negSucc 17568882905, Int.ofNat 2153164689,
    Int.negSucc 893037546, Int.negSucc 668764277, Int.ofNat 516983689, Int.ofNat 769543633, Int.negSucc 117359121, Int.negSucc 458952694, Int.negSucc 82115837, Int.ofNat 161281183,
    Int.ofNat 82519881, Int.negSucc 23745920, Int.negSucc 32855595, Int.negSucc 6561117, Int.ofNat 4919938, Int.ofNat 3783503, Int.ofNat 1558868, Int.ofNat 296337,
    Int.negSucc 890113, Int.negSucc 1144670, Int.negSucc 135063, Int.ofNat 729706, Int.ofNat 413386, Int.negSucc 305241, Int.negSucc 329097, Int.ofNat 97426,
    Int.ofNat 205607, Int.negSucc 33894, Int.negSucc 123228, Int.ofNat 26854, Int.ofNat 64886, Int.negSucc 29191, Int.negSucc 26324, Int.ofNat 31565,
    Int.negSucc 6744, Int.negSucc 7866, Int.ofNat 13917, Int.negSucc 12570, Int.ofNat 8038, Int.ofNat 3439, Int.negSucc 10627, Int.ofNat 13916
],
  [
    Int.negSucc 668264884728, Int.negSucc 2601045380320, Int.ofNat 7908589071262, Int.negSucc 4475132640848, Int.negSucc 5989587702886, Int.ofNat 11482094712535, Int.negSucc 6695176966195, Int.negSucc 1172387044751,
    Int.ofNat 4389049173914, Int.negSucc 3110359073263, Int.ofNat 1104146395173, Int.negSucc 151775756640, Int.negSucc 41768577245, Int.ofNat 27453589976, Int.negSucc 6717546559, Int.ofNat 1390563806,
    Int.negSucc 175175834, Int.negSucc 424718067, Int.negSucc 264492675, Int.ofNat 191628961, Int.ofNat 229816578, Int.ofNat 20612367, Int.negSucc 65836789, Int.negSucc 52129891,
    Int.negSucc 17467729, Int.ofNat 14419722, Int.ofNat 20142574, Int.ofNat 5961430, Int.negSucc 4407515, Int.negSucc 5248763, Int.negSucc 2586290, Int.ofNat 404472,
    Int.ofNat 2358449, Int.ofNat 1701416, Int.negSucc 667535, Int.negSucc 1665027, Int.negSucc 278619, Int.ofNat 1082701, Int.ofNat 493962, Int.negSucc 644978,
    Int.negSucc 396278, Int.ofNat 423637, Int.ofNat 221652, Int.negSucc 304377, Int.negSucc 50685, Int.ofNat 192086, Int.negSucc 57748, Int.negSucc 71693,
    Int.ofNat 67980, Int.negSucc 12309, Int.negSucc 24927, Int.ofNat 24541, Int.negSucc 11128, Int.negSucc 2916, Int.ofNat 9328, Int.negSucc 9096
],
  [
    Int.ofNat 27678993481, Int.ofNat 5187829124570, Int.negSucc 10717380708987, Int.ofNat 3240374428850, Int.ofNat 10831266041521, Int.negSucc 14780015429451, Int.ofNat 6013015404721, Int.ofNat 3491022825245,
    Int.negSucc 5670286849954, Int.ofNat 3071339154112, Int.negSucc 653874946024, Int.negSucc 151919127712, Int.ofNat 157401331239, Int.negSucc 56973927339, Int.ofNat 11771582893, Int.negSucc 1942060521,
    Int.ofNat 446743775, Int.ofNat 587183867, Int.ofNat 56500828, Int.negSucc 414231594, Int.negSucc 152032872, Int.ofNat 129308184, Int.ofNat 75006225, Int.negSucc 7738346,
    Int.negSucc 6614411, Int.negSucc 3107308, Int.negSucc 8472728, Int.negSucc 4251417, Int.ofNat 2343908, Int.ofNat 3764345, Int.ofNat 1937804, Int.negSucc 469673,
    Int.negSucc 1875377, Int.negSucc 1189248, Int.ofNat 645918, Int.ofNat 1278846, Int.ofNat 122851, Int.negSucc 881135, Int.negSucc 341223, Int.ofNat 549831,
    Int.ofNat 290637, Int.negSucc 369388, Int.negSucc 159853, Int.ofNat 263791, Int.ofNat 25211, Int.negSucc 162553, Int.ofNat 59739, Int.ofNat 54397,
    Int.negSucc 58647, Int.ofNat 13452, Int.ofNat 18304, Int.negSucc 18524, Int.ofNat 7904, Int.ofNat 1610, Int.negSucc 5444, Int.ofNat 4419
],
  [
    Int.ofNat 134548770434, Int.negSucc 3669270469979, Int.ofNat 6983969018379, Int.negSucc 1622823280149, Int.negSucc 7527141964084, Int.ofNat 9495359170818, Int.negSucc 3388766440363, Int.negSucc 2603086713260,
    Int.ofNat 3645781570509, Int.negSucc 1802766626214, Int.ofNat 280035520525, Int.ofNat 160945889688, Int.negSucc 120018989342, Int.ofNat 40545204396, Int.negSucc 8135063915, Int.ofNat 1274184246,
    Int.negSucc 325683935, Int.negSucc 380809872, Int.ofNat 17383578, Int.ofNat 292952936, Int.ofNat 67779897, Int.negSucc 109794898, Int.negSucc 43434301, Int.ofNat 18550213,
    Int.ofNat 8090491, Int.negSucc 1228339, Int.ofNat 2689649, Int.ofNat 2385184, Int.negSucc 932493, Int.negSucc 1964163, Int.negSucc 1025399, Int.ofNat 297559,
    Int.ofNat 1010790, Int.ofNat 594445, Int.negSucc 377925, Int.negSucc 673433, Int.negSucc 38898, Int.ofNat 477126, Int.ofNat 168208, Int.negSucc 303976,
    Int.negSucc 148274, Int.ofNat 206020, Int.ofNat 80734, Int.negSucc 146535, Int.negSucc 9352, Int.ofNat 89290, Int.negSucc 35594, Int.negSucc 28309,
    Int.ofNat 32498, Int.negSucc 8166, Int.negSucc 9430, Int.ofNat 9729, Int.negSucc 4073, Int.negSucc 669, Int.ofNat 2449, Int.negSucc 1719
]
]

private def cd_LL_l3a_c3_fst_p5 : List (List Int) := [
  [
    Int.negSucc 101359746966, Int.ofNat 1787678186781, Int.negSucc 3264309468429, Int.ofNat 635847124170, Int.ofNat 3635655262413, Int.negSucc 4403717399357, Int.ofNat 1450993476612, Int.ofNat 1298751650489,
    Int.negSucc 1691344422406, Int.ofNat 792554153486, Int.negSucc 94159686944, Int.negSucc 90788953081, Int.ofNat 60476918611, Int.negSucc 19807692393, Int.ofNat 3919407331, Int.negSucc 597461557,
    Int.ofNat 160347711, Int.ofNat 176513768, Int.negSucc 22039497, Int.negSucc 141634859, Int.negSucc 23033497, Int.ofNat 57178661, Int.ofNat 18248715, Int.negSucc 11967698,
    Int.negSucc 4377085, Int.ofNat 1457891, Int.negSucc 656620, Int.negSucc 1076377, Int.ofNat 299073, Int.ofNat 816064, Int.ofNat 426216, Int.negSucc 138478,
    Int.negSucc 423220, Int.negSucc 235299, Int.ofNat 166270, Int.ofNat 276710, Int.ofNat 8537, Int.negSucc 199634, Int.negSucc 65671, Int.ofNat 128840,
    Int.ofNat 59367, Int.negSucc 87750, Int.negSucc 32084, Int.ofNat 62216, Int.ofNat 2712, Int.negSucc 37632, Int.ofNat 15766, Int.ofNat 11505,
    Int.negSucc 13772, Int.ofNat 3654, Int.ofNat 3822, Int.negSucc 4005, Int.ofNat 1669, Int.ofNat 220, Int.negSucc 897, Int.ofNat 552
],
  [
    Int.ofNat 47159478113, Int.negSucc 680523111550, Int.ofNat 1209572643789, Int.negSucc 205125198095, Int.negSucc 1376316359214, Int.ofNat 1623158193943, Int.negSucc 504623356501, Int.negSucc 501577090190,
    Int.ofNat 623489065347, Int.negSucc 281190631030, Int.ofNat 25745904021, Int.ofNat 37512747068, Int.negSucc 23498194148, Int.ofNat 7552357434, Int.negSucc 1481541420, Int.ofNat 221811839,
    Int.negSucc 61302676, Int.negSucc 64815277, Int.ofNat 11672851, Int.ofNat 53409303, Int.ofNat 6230202, Int.negSucc 22513409, Int.negSucc 6111349, Int.ofNat 5225995,
    Int.ofNat 1695696, Int.negSucc 770562, Int.ofNat 117985, Int.ofNat 400572, Int.negSucc 79954, Int.negSucc 281261, Int.negSucc 145934, Int.ofNat 51519,
    Int.ofNat 145348, Int.ofNat 77162, Int.negSucc 59119, Int.negSucc 93497, Int.negSucc 908, Int.ofNat 68363, Int.ofNat 21250, Int.negSucc 44529,
    Int.negSucc 19611, Int.ofNat 30424, Int.ofNat 10534, Int.negSucc 21514, Int.negSucc 618, Int.ofNat 12940, Int.negSucc 5618, Int.negSucc 3848,
    Int.ofNat 4755, Int.negSucc 1311, Int.negSucc 1279, Int.ofNat 1358, Int.negSucc 567, Int.negSucc 59, Int.ofNat 276, Int.negSucc 149
],
  [
    Int.negSucc 16684689947, Int.ofNat 213118759974, Int.negSucc 371422559263, Int.ofNat 56016061696, Int.ofNat 429279563988, Int.negSucc 496439393395, Int.ofNat 147399356810, Int.ofNat 158655997043,
    Int.negSucc 190701223971, Int.ofNat 83480786719, Int.negSucc 5811341585, Int.negSucc 12405063155, Int.ofNat 7464617435, Int.negSucc 2367699553, Int.ofNat 461644398, Int.negSucc 68199969,
    Int.ofNat 19229573, Int.ofNat 19724289, Int.negSucc 4394603, Int.negSucc 16565022, Int.negSucc 1356737, Int.ofNat 7190772, Int.ofNat 1701095, Int.negSucc 1779956,
    Int.negSucc 523360, Int.ofNat 291180, Int.negSucc 12186, Int.negSucc 125513, Int.ofNat 18115, Int.ofNat 82337, Int.ofNat 42286, Int.negSucc 15936,
    Int.negSucc 42151, Int.negSucc 21504, Int.ofNat 17600, Int.ofNat 26723, Int.negSucc 209, Int.negSucc 19747, Int.negSucc 5845, Int.ofNat 12954,
    Int.ofNat 5491, Int.negSucc 8870, Int.negSucc 2934, Int.ofNat 6257, Int.ofNat 106, Int.negSucc 3747, Int.ofNat 1672, Int.ofNat 1089,
    Int.negSucc 1381, Int.ofNat 392, Int.ofNat 363, Int.negSucc 390, Int.ofNat 164, Int.ofNat 12, Int.negSucc 72, Int.ofNat 34
],
  [
    Int.ofNat 4811130580, Int.negSucc 56469757129, Int.ofNat 96914335350, Int.negSucc 13172804034, Int.negSucc 113386801633, Int.ofNat 129121932682, Int.negSucc 36896399225, Int.negSucc 42355366554,
    Int.ofNat 49600554733, Int.negSucc 21187816265, Int.ofNat 1082135689, Int.ofNat 3420391054, Int.negSucc 1999291978, Int.ofNat 627851445, Int.negSucc 121849142, Int.ofNat 17812065,
    Int.negSucc 5096389, Int.negSucc 5101609, Int.ofNat 1315544, Int.ofNat 4347395, Int.ofNat 233780, Int.negSucc 1928762, Int.negSucc 402783, Int.ofNat 499480,
    Int.ofNat 134543, Int.negSucc 87538, Int.negSucc 946, Int.ofNat 33630, Int.negSucc 3517, Int.negSucc 20791, Int.negSucc 10546, Int.ofNat 4195,
    Int.ofNat 10509, Int.ofNat 5175, Int.negSucc 4480, Int.negSucc 6575, Int.ofNat 151, Int.ofNat 4901, Int.ofNat 1389, Int.negSucc 3233,
    Int.negSucc 1326, Int.ofNat 2217, Int.ofNat 705, Int.negSucc 1561, Int.negSucc 11, Int.ofNat 931, Int.negSucc 425, Int.negSucc 265,
    Int.ofNat 344, Int.negSucc 100, Int.negSucc 88, Int.ofNat 96, Int.negSucc 40, Int.negSucc 2, Int.ofNat 16, Int.negSucc 6
],
  [
    Int.negSucc 1170131460, Int.ofNat 12887324298, Int.negSucc 21840254750, Int.ofNat 2698481146, Int.ofNat 25809578472, Int.negSucc 29020779242, Int.ofNat 8022128744, Int.ofNat 9723816452,
    Int.negSucc 11147603563, Int.ofNat 4663229716, Int.negSucc 162501495, Int.negSucc 805182906, Int.ofNat 460204876, Int.negSucc 143369946, Int.ofNat 27721039, Int.negSucc 4017050,
    Int.ofNat 1162206, Int.ofNat 1139789, Int.negSucc 328027, Int.negSucc 982681, Int.negSucc 29490, Int.ofNat 443451, Int.ofNat 82342, Int.negSucc 118800,
    Int.negSucc 29515, Int.ofNat 21889, Int.ofNat 833, Int.negSucc 7791, Int.ofNat 593, Int.ofNat 4577, Int.ofNat 2289, Int.negSucc 955,
    Int.negSucc 2280, Int.negSucc 1087, Int.ofNat 989, Int.ofNat 1409, Int.negSucc 51, Int.negSucc 1058, Int.negSucc 288, Int.ofNat 701,
    Int.ofNat 279, Int.negSucc 481, Int.negSucc 147, Int.ofNat 338, Int.negSucc 0, Int.negSucc 201, Int.ofNat 93, Int.ofNat 56,
    Int.negSucc 74, Int.ofNat 22, Int.ofNat 18, Int.negSucc 20, Int.ofNat 8, Int.ofNat 0, Int.negSucc 3, Int.ofNat 1
],
  [
    Int.ofNat 244875163, Int.negSucc 2564362011, Int.ofNat 4299654197, Int.negSucc 485759662, Int.negSucc 5124338510, Int.ofNat 5700124182, Int.negSucc 1530008303, Int.negSucc 1944345106,
    Int.ofNat 2189442166, Int.negSucc 899201633, Int.ofNat 18270912, Int.ofNat 164308172, Int.negSucc 92225494, Int.ofNat 28541253, Int.negSucc 5501564, Int.ofNat 791335,
    Int.negSucc 230911, Int.negSucc 222493, Int.ofNat 69825, Int.ofNat 193663, Int.ofNat 1847, Int.negSucc 88590, Int.negSucc 14707, Int.ofNat 24365,
    Int.ofNat 5618, Int.negSucc 4660, Int.negSucc 245, Int.ofNat 1572, Int.negSucc 88, Int.negSucc 885, Int.negSucc 435, Int.ofNat 190,
    Int.ofNat 434, Int.ofNat 200, Int.negSucc 191, Int.negSucc 265, Int.ofNat 12, Int.ofNat 200, Int.ofNat 52, Int.negSucc 133,
    Int.negSucc 51, Int.ofNat 91, Int.ofNat 27, Int.negSucc 64, Int.ofNat 0, Int.ofNat 38, Int.negSucc 18, Int.negSucc 10,
    Int.ofNat 14, Int.negSucc 4, Int.negSucc 3, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 44645865, Int.ofNat 448816656, Int.negSucc 745675369, Int.ofNat 77431576, Int.ofNat 895169816, Int.negSucc 986578833, Int.ofNat 257961906, Int.ofNat 341692677,
    Int.negSucc 378926160, Int.ofNat 153119289, Int.negSucc 1112118, Int.negSucc 29363420, Int.ofNat 16237882, Int.negSucc 4997147, Int.ofNat 960741, Int.negSucc 137323,
    Int.ofNat 40335, Int.ofNat 38283, Int.negSucc 12870, Int.negSucc 33585, Int.ofNat 258, Int.ofNat 15531, Int.ofNat 2328, Int.negSucc 4358,
    Int.negSucc 944, Int.ofNat 856, Int.ofNat 53, Int.negSucc 277, Int.ofNat 11, Int.ofNat 151, Int.ofNat 73, Int.negSucc 33,
    Int.negSucc 73, Int.negSucc 32, Int.ofNat 32, Int.ofNat 44, Int.negSucc 2, Int.negSucc 33, Int.negSucc 8, Int.ofNat 22,
    Int.ofNat 8, Int.negSucc 15, Int.negSucc 4, Int.ofNat 10, Int.negSucc 0, Int.negSucc 6, Int.ofNat 3, Int.ofNat 1,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7151315, Int.negSucc 69535063, Int.ofNat 114628144, Int.negSucc 10999846, Int.negSucc 138467971, Int.ofNat 151399870, Int.negSucc 38676123, Int.negSucc 53122835,
    Int.ofNat 58147560, Int.negSucc 23164075, Int.negSucc 101449, Int.ofNat 4628881, Int.negSucc 2528436, Int.ofNat 774456, Int.negSucc 148562, Int.ofNat 21126,
    Int.negSucc 6236, Int.negSucc 5850, Int.ofNat 2067, Int.ofNat 5164, Int.negSucc 103, Int.negSucc 2407, Int.negSucc 337, Int.ofNat 684,
    Int.ofNat 144, Int.negSucc 135, Int.negSucc 10, Int.ofNat 42, Int.negSucc 1, Int.negSucc 22, Int.negSucc 10, Int.ofNat 5,
    Int.ofNat 10, Int.ofNat 4, Int.negSucc 4, Int.negSucc 6, Int.ofNat 0, Int.ofNat 5, Int.ofNat 1, Int.negSucc 3,
    Int.negSucc 1, Int.ofNat 2, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def cd_LL_l3a_c3_fst_p6 : List (List Int) := [
  [
    Int.negSucc 1012505, Int.ofNat 9571473, Int.negSucc 15669870, Int.ofNat 1392496, Int.ofNat 19035312, Int.negSucc 20665458, Int.ofNat 5166636, Int.ofNat 7336369,
    Int.negSucc 7937370, Int.ofNat 3121193, Int.ofNat 47158, Int.negSucc 646880, Int.ofNat 349613, Int.negSucc 106643, Int.ofNat 20413, Int.negSucc 2893,
    Int.ofNat 856, Int.ofNat 799, Int.negSucc 287, Int.negSucc 708, Int.ofNat 14, Int.ofNat 331, Int.ofNat 48, Int.negSucc 93,
    Int.negSucc 21, Int.ofNat 17, Int.ofNat 2, Int.negSucc 5, Int.ofNat 0, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 126892, Int.negSucc 1165577, Int.ofNat 1894010, Int.negSucc 153120, Int.negSucc 2315670, Int.ofNat 2493991, Int.negSucc 608054, Int.negSucc 897328,
    Int.ofNat 958312, Int.negSucc 371360, Int.negSucc 10136, Int.ofNat 80089, Int.negSucc 42798, Int.ofNat 12996, Int.negSucc 2480, Int.ofNat 351,
    Int.negSucc 104, Int.negSucc 98, Int.ofNat 32, Int.ofNat 87, Int.ofNat 1, Int.negSucc 40, Int.negSucc 8, Int.ofNat 10,
    Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 13870, Int.ofNat 121507, Int.negSucc 194801, Int.ofNat 12731, Int.ofNat 241224, Int.negSucc 255874, Int.ofNat 59280, Int.ofNat 94519,
    Int.negSucc 98497, Int.ofNat 37112, Int.ofNat 1891, Int.negSucc 8607, Int.ofNat 4509, Int.negSucc 1358, Int.ofNat 257, Int.negSucc 36,
    Int.ofNat 10, Int.ofNat 11, Int.negSucc 2, Int.negSucc 9, Int.negSucc 1, Int.ofNat 4, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1245, Int.negSucc 9329, Int.ofNat 14199, Int.negSucc 27, Int.negSucc 18508, Int.ofNat 18478, Int.negSucc 3349, Int.negSucc 7571,
    Int.ofNat 7179, Int.negSucc 2394, Int.negSucc 386, Int.ofNat 736, Int.negSucc 360, Int.ofNat 105, Int.negSucc 19, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 74, Int.ofNat 36, Int.ofNat 237, Int.negSucc 365, Int.ofNat 64, Int.ofNat 380, Int.negSucc 450, Int.ofNat 149,
    Int.ofNat 121, Int.negSucc 167, Int.ofNat 94, Int.negSucc 32, Int.ofNat 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 187, Int.negSucc 387, Int.ofNat 128, Int.ofNat 375, Int.negSucc 530, Int.ofNat 229, Int.ofNat 111,
    Int.negSucc 197, Int.ofNat 110, Int.negSucc 25, Int.negSucc 4, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 51, Int.ofNat 105, Int.negSucc 32, Int.negSucc 104, Int.ofNat 143, Int.negSucc 59, Int.negSucc 32,
    Int.ofNat 53, Int.negSucc 29, Int.ofNat 6, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 10, Int.negSucc 20, Int.ofNat 6, Int.ofNat 20, Int.negSucc 28, Int.ofNat 12, Int.ofNat 6,
    Int.negSucc 10, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def cd_LL_l3a_c3_fst_M : List (List Int) := cd_LL_l3a_c3_fst_p0 ++ cd_LL_l3a_c3_fst_p1 ++ cd_LL_l3a_c3_fst_p2 ++ cd_LL_l3a_c3_fst_p3 ++ cd_LL_l3a_c3_fst_p4 ++ cd_LL_l3a_c3_fst_p5 ++ cd_LL_l3a_c3_fst_p6
def cd_LL_l3a_c3_fst : List (List Int) × Nat := (cd_LL_l3a_c3_fst_M, 875327190017)

private def cd_LL_l3a_c3_snd_p0 : List (List Int) := [
  [
    Int.ofNat 10034964, Int.ofNat 1496464, Int.ofNat 14870115, Int.ofNat 6291813, Int.negSucc 4553603, Int.ofNat 14209760, Int.negSucc 36207222, Int.ofNat 13069721,
    Int.negSucc 32741117, Int.negSucc 10108585, Int.ofNat 49415887, Int.negSucc 4167013, Int.negSucc 21782481, Int.ofNat 4504449, Int.ofNat 4907622, Int.negSucc 1450287,
    Int.negSucc 653085, Int.ofNat 256194, Int.ofNat 54654, Int.negSucc 29742, Int.negSucc 2720, Int.ofNat 2476, Int.ofNat 36, Int.negSucc 155,
    Int.ofNat 6, Int.ofNat 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6058820, Int.ofNat 3855237, Int.negSucc 9386771, Int.ofNat 3473928, Int.ofNat 1138509, Int.ofNat 787501, Int.ofNat 19020397, Int.negSucc 4944021,
    Int.ofNat 18480405, Int.negSucc 5070812, Int.negSucc 26092278, Int.ofNat 8442844, Int.ofNat 11086790, Int.negSucc 4252134, Int.negSucc 2384843, Int.ofNat 1114934,
    Int.ofNat 293417, Int.negSucc 179498, Int.negSucc 20833, Int.ofNat 19741, Int.ofNat 558, Int.negSucc 1582, Int.ofNat 52, Int.ofNat 96,
    Int.negSucc 7, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 18762540, Int.ofNat 1995215, Int.ofNat 27621783, Int.ofNat 11098134, Int.negSucc 9278851, Int.ofNat 26582989, Int.negSucc 69136677, Int.ofNat 25620273,
    Int.negSucc 61890456, Int.negSucc 18267107, Int.ofNat 93981148, Int.negSucc 9142736, Int.negSucc 41355359, Int.ofNat 9093173, Int.ofNat 9257516, Int.negSucc 2877980,
    Int.negSucc 1215996, Int.ofNat 503670, Int.ofNat 99185, Int.negSucc 58031, Int.negSucc 4615, Int.ofNat 4797, Int.ofNat 23, Int.negSucc 298,
    Int.ofNat 15, Int.ofNat 14, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 7668849, Int.ofNat 25475165, Int.negSucc 14476596, Int.ofNat 32268684, Int.negSucc 8784930, Int.ofNat 32652256, Int.ofNat 6502350, Int.ofNat 74173,
    Int.ofNat 16967242, Int.negSucc 44555846, Int.negSucc 10531003, Int.ofNat 30818161, Int.ofNat 1237207, Int.negSucc 10039711, Int.ofNat 577431, Int.ofNat 1959449,
    Int.negSucc 245665, Int.negSucc 252357, Int.ofNat 45953, Int.ofNat 22647, Int.negSucc 5422, Int.negSucc 1460, Int.ofNat 454, Int.ofNat 67,
    Int.negSucc 28, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7166349, Int.negSucc 2848807, Int.ofNat 10277420, Int.ofNat 289471, Int.negSucc 4746105, Int.ofNat 7440714, Int.negSucc 28773968, Int.ofNat 12040221,
    Int.negSucc 24839034, Int.negSucc 2103628, Int.ofNat 38277066, Int.negSucc 8600696, Int.negSucc 16474867, Int.ofNat 5568403, Int.ofNat 3490808, Int.negSucc 1571058,
    Int.negSucc 408953, Int.ofNat 258227, Int.ofNat 25346, Int.negSucc 28315, Int.negSucc 154, Int.ofNat 2232, Int.negSucc 132, Int.negSucc 132,
    Int.ofNat 15, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6900253, Int.ofNat 47842428, Int.negSucc 16444764, Int.ofNat 63015361, Int.negSucc 21421018, Int.ofNat 68502934, Int.negSucc 17477294, Int.ofNat 8791315,
    Int.ofNat 6642607, Int.negSucc 86660832, Int.ofNat 20144572, Int.ofNat 51402618, Int.negSucc 15500104, Int.negSucc 14168326, Int.ofNat 5104195, Int.ofNat 2281298,
    Int.negSucc 990493, Int.negSucc 233718, Int.ofNat 129340, Int.ofNat 14978, Int.negSucc 12136, Int.negSucc 460, Int.ofNat 854, Int.negSucc 15,
    Int.negSucc 46, Int.ofNat 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22734922, Int.negSucc 10397306, Int.negSucc 33358169, Int.negSucc 23792837, Int.ofNat 11548826, Int.negSucc 42799062, Int.ofNat 84026642, Int.negSucc 30895121,
    Int.ofNat 74893065, Int.ofNat 36518439, Int.negSucc 114958749, Int.ofNat 782469, Int.ofNat 51398407, Int.negSucc 7565200, Int.negSucc 11827775, Int.ofNat 2804373,
    Int.ofNat 1629803, Int.negSucc 523233, Int.negSucc 145117, Int.ofNat 62775, Int.ofNat 8317, Int.negSucc 5361, Int.negSucc 246, Int.ofNat 344,
    Int.negSucc 5, Int.negSucc 17, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11431102, Int.negSucc 33791823, Int.ofNat 21869084, Int.negSucc 42730719, Int.ofNat 14357989, Int.negSucc 43453163, Int.negSucc 7289973, Int.negSucc 930123,
    Int.negSucc 24275562, Int.ofNat 58701497, Int.ofNat 13306797, Int.negSucc 39468196, Int.negSucc 1071588, Int.ofNat 12498196, Int.negSucc 858064, Int.negSucc 2377608,
    Int.ofNat 319777, Int.ofNat 300020, Int.negSucc 57161, Int.negSucc 26439, Int.ofNat 6572, Int.ofNat 1672, Int.negSucc 540, Int.negSucc 75,
    Int.ofNat 33, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3a_c3_snd_p1 : List (List Int) := [
  [
    Int.ofNat 7694545, Int.ofNat 7104418, Int.ofNat 11011802, Int.ofNat 12950603, Int.negSucc 4982648, Int.ofNat 20017721, Int.negSucc 30249926, Int.ofNat 11346943,
    Int.negSucc 26013843, Int.negSucc 19275146, Int.ofNat 41365449, Int.ofNat 3831839, Int.negSucc 18894562, Int.ofNat 1414239, Int.ofNat 4464659, Int.negSucc 760521,
    Int.negSucc 639492, Int.ofNat 157324, Int.ofNat 60545, Int.negSucc 19937, Int.negSucc 3891, Int.ofNat 1770, Int.ofNat 159, Int.negSucc 117,
    Int.negSucc 2, Int.ofNat 6, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4082493, Int.ofNat 8286032, Int.negSucc 7407800, Int.ofNat 10136066, Int.negSucc 3551707, Int.ofNat 9730886, Int.ofNat 5295452, Int.negSucc 710851,
    Int.ofNat 9651516, Int.negSucc 13878055, Int.negSucc 8258590, Int.ofNat 10156491, Int.ofNat 2423146, Int.negSucc 3466584, Int.negSucc 284994, Int.ofNat 708858,
    Int.negSucc 8874, Int.negSucc 95997, Int.ofNat 7571, Int.ofNat 9147, Int.negSucc 1211, Int.negSucc 638, Int.ofNat 117, Int.ofNat 33,
    Int.negSucc 8, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1012957, Int.negSucc 1794332, Int.negSucc 1352688, Int.negSucc 2920070, Int.ofNat 1038180, Int.negSucc 4085770, Int.ofNat 4643880, Int.negSucc 1853068,
    Int.ofNat 3682282, Int.ofNat 4276791, Int.negSucc 6298670, Int.negSucc 1422226, Int.ofNat 2968060, Int.ofNat 35429, Int.negSucc 722512, Int.ofNat 70556,
    Int.ofNat 107374, Int.negSucc 18530, Int.negSucc 10704, Int.ofNat 2583, Int.ofNat 746, Int.negSucc 242, Int.negSucc 36, Int.ofNat 16,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 666406, Int.negSucc 1073498, Int.ofNat 1182053, Int.negSucc 1277217, Int.ofNat 473839, Int.negSucc 1164798, Int.negSucc 1044510, Int.ofNat 186733,
    Int.negSucc 1640749, Int.ofNat 1742281, Int.ofNat 1585212, Int.negSucc 1359758, Int.negSucc 535613, Int.ofNat 487568, Int.ofNat 87889, Int.negSucc 104017,
    Int.negSucc 6074, Int.ofNat 14626, Int.negSucc 299, Int.negSucc 1447, Int.ofNat 113, Int.ofNat 105, Int.negSucc 13, Int.negSucc 5,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 60582, Int.ofNat 241855, Int.ofNat 64294, Int.ofNat 366893, Int.negSucc 127799, Int.ofNat 477351, Int.negSucc 392003, Int.ofNat 173902,
    Int.negSucc 265162, Int.negSucc 532008, Int.ofNat 522669, Int.ofNat 225804, Int.negSucc 258479, Int.negSucc 34344, Int.ofNat 65448, Int.negSucc 321,
    Int.negSucc 10153, Int.ofNat 886, Int.ofNat 1068, Int.negSucc 160, Int.negSucc 80, Int.ofNat 17, Int.ofNat 4, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 63131, Int.ofNat 86348, Int.negSucc 110657, Int.ofNat 100307, Int.negSucc 39758, Int.ofNat 87310, Int.ofNat 107613, Int.negSucc 21130,
    Int.ofNat 158541, Int.negSucc 136301, Int.negSucc 161766, Int.ofNat 111926, Int.ofNat 57743, Int.negSucc 41566, Int.negSucc 10450, Int.ofNat 9121,
    Int.ofNat 972, Int.negSucc 1313, Int.negSucc 22, Int.ofNat 132, Int.negSucc 6, Int.negSucc 9, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 700, Int.negSucc 20344, Int.ofNat 1487, Int.negSucc 29405, Int.ofNat 10314, Int.negSucc 36173, Int.ofNat 19921, Int.negSucc 10547,
    Int.ofNat 9135, Int.ofNat 42353, Int.negSucc 25645, Int.negSucc 20831, Int.ofNat 13808, Int.ofNat 4486, Int.negSucc 3708, Int.negSucc 471,
    Int.ofNat 608, Int.ofNat 13, Int.negSucc 68, Int.ofNat 3, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3896, Int.negSucc 4710, Int.ofNat 6785, Int.negSucc 5360, Int.ofNat 2287, Int.negSucc 4476, Int.negSucc 6917, Int.ofNat 1415,
    Int.negSucc 9880, Int.ofNat 7254, Int.ofNat 10365, Int.negSucc 6197, Int.negSucc 3804, Int.ofNat 2360, Int.ofNat 721, Int.negSucc 528,
    Int.negSucc 75, Int.ofNat 77, Int.ofNat 3, Int.negSucc 7, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3a_c3_snd_p2 : List (List Int) := [
  [
    Int.negSucc 148, Int.ofNat 1165, Int.negSucc 383, Int.ofNat 1625, Int.negSucc 583, Int.ofNat 1912, Int.negSucc 600, Int.ofNat 441,
    Int.ofNat 33, Int.negSucc 2330, Int.ofNat 705, Int.ofNat 1266, Int.negSucc 460, Int.negSucc 321, Int.ofNat 137, Int.ofNat 47,
    Int.negSucc 24, Int.negSucc 4, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 167, Int.ofNat 184, Int.negSucc 290, Int.ofNat 206, Int.negSucc 95, Int.ofNat 167, Int.ofNat 300, Int.negSucc 62,
    Int.ofNat 425, Int.negSucc 278, Int.negSucc 451, Int.ofNat 244, Int.ofNat 167, Int.negSucc 94, Int.negSucc 32, Int.ofNat 21,
    Int.ofNat 3, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12, Int.negSucc 48, Int.ofNat 25, Int.negSucc 65, Int.ofNat 24, Int.negSucc 73, Int.ofNat 7, Int.negSucc 13,
    Int.negSucc 19, Int.ofNat 93, Int.negSucc 4, Int.negSucc 54, Int.ofNat 8, Int.ofNat 15, Int.negSucc 3, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 5, Int.negSucc 5, Int.ofNat 9, Int.negSucc 6, Int.ofNat 3, Int.negSucc 4, Int.negSucc 9, Int.ofNat 1,
    Int.negSucc 13, Int.ofNat 8, Int.ofNat 13, Int.negSucc 7, Int.negSucc 5, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3a_c3_snd_p3 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l3a_c3_snd_p4 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c3_snd_p5 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l3a_c3_snd_p6 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l3a_c3_snd_M : List (List Int) := cd_LL_l3a_c3_snd_p0 ++ cd_LL_l3a_c3_snd_p1 ++ cd_LL_l3a_c3_snd_p2 ++ cd_LL_l3a_c3_snd_p3 ++ cd_LL_l3a_c3_snd_p4 ++ cd_LL_l3a_c3_snd_p5 ++ cd_LL_l3a_c3_snd_p6
def cd_LL_l3a_c3_snd : List (List Int) × Nat := (cd_LL_l3a_c3_snd_M, 591640378)

def cd_LL_l3a_c3 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l3a_c3_fst, cd_LL_l3a_c3_snd)
theorem cert_cd_LL_l3a_c3 :
    bTube2DPairEq (fBuildCdChunk true false 12 4 raw_sep_bL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      cd_LL_l3a_c3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

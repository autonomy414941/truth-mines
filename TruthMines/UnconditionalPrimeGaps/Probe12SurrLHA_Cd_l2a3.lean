import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_Cd_l2a2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LHA_l2a_c3_fst_p0 : List (List Int) := [
  [
    Int.negSucc 9895559341319, Int.ofNat 221634166605, Int.ofNat 18894869186738, Int.negSucc 2130974610296, Int.negSucc 14750879370634, Int.ofNat 4753738839100, Int.ofNat 7777495561732, Int.negSucc 5030236524657,
    Int.negSucc 1780937785277, Int.ofNat 2821635036917, Int.negSucc 633694524490, Int.negSucc 557867750055, Int.ofNat 343822705188, Int.negSucc 47501657984, Int.ofNat 58250782076, Int.negSucc 38456339450,
    Int.negSucc 19160460311, Int.ofNat 9157424278, Int.ofNat 7190489139, Int.negSucc 1117705783, Int.negSucc 1645272652, Int.negSucc 100997059, Int.ofNat 236770029, Int.ofNat 68873727,
    Int.negSucc 33398114, Int.negSucc 25188223, Int.ofNat 4683268, Int.ofNat 9746731, Int.ofNat 4658530, Int.ofNat 954604, Int.negSucc 2977384, Int.negSucc 4597501,
    Int.negSucc 1014088, Int.ofNat 3273567, Int.ofNat 2643799, Int.negSucc 1155296, Int.negSucc 2441210, Int.ofNat 28090, Int.ofNat 1697332, Int.ofNat 280576,
    Int.negSucc 1078329, Int.negSucc 225324, Int.ofNat 702316, Int.ofNat 22715, Int.negSucc 397182, Int.ofNat 89211, Int.ofNat 189059, Int.negSucc 128919,
    Int.negSucc 27779, Int.ofNat 80912, Int.negSucc 64301, Int.ofNat 59466, Int.negSucc 63517, Int.ofNat 53319, Int.negSucc 17681, Int.negSucc 29815
],
  [
    Int.ofNat 2751047685437, Int.negSucc 61373434734, Int.negSucc 5208504913651, Int.ofNat 558691402478, Int.ofNat 3984785085212, Int.negSucc 1201145277338, Int.negSucc 2087651470453, Int.ofNat 1280232957461,
    Int.ofNat 506574260312, Int.negSucc 774423575269, Int.ofNat 169645209418, Int.ofNat 189517229468, Int.negSucc 103269908429, Int.negSucc 9579290507, Int.negSucc 18230765146, Int.ofNat 24796366691,
    Int.ofNat 8668194130, Int.negSucc 8450625762, Int.negSucc 4093270384, Int.ofNat 2029236104, Int.ofNat 1281673229, Int.negSucc 311924821, Int.negSucc 285187194, Int.ofNat 26728631,
    Int.ofNat 50268905, Int.ofNat 1363684, Int.negSucc 7826950, Int.negSucc 2464740, Int.negSucc 392646, Int.ofNat 587884, Int.ofNat 1447242, Int.ofNat 877778,
    Int.negSucc 604302, Int.negSucc 1071034, Int.negSucc 144143, Int.ofNat 671071, Int.ofNat 418753, Int.negSucc 335289, Int.negSucc 368323, Int.ofNat 147610,
    Int.ofNat 253721, Int.negSucc 70965, Int.negSucc 171097, Int.ofNat 76058, Int.ofNat 70938, Int.negSucc 49900, Int.negSucc 30039, Int.ofNat 47731,
    Int.negSucc 16768, Int.negSucc 8254, Int.ofNat 20181, Int.negSucc 26637, Int.ofNat 20984, Int.negSucc 10472, Int.ofNat 13344, Int.negSucc 23528
],
  [
    Int.ofNat 25325380742024, Int.negSucc 567364109445, Int.negSucc 48339623618983, Int.ofNat 5446688893336, Int.ofNat 37696112980722, Int.negSucc 12123726927979, Int.negSucc 19859801512390, Int.ofNat 12824677693513,
    Int.ofNat 4557569424631, Int.negSucc 7219069188850, Int.ofNat 1616865071551, Int.ofNat 1447194344718, Int.negSucc 879019044993, Int.ofNat 107897034493, Int.negSucc 154578369560, Int.ofNat 107214579922,
    Int.ofNat 53667127691, Int.negSucc 27494011224, Int.negSucc 20861258728, Int.ofNat 4250902210, Int.ofNat 5123326362, Int.negSucc 104063319, Int.negSucc 846095710, Int.negSucc 99572908,
    Int.ofNat 128461653, Int.ofNat 49450586, Int.negSucc 16050758, Int.negSucc 22251029, Int.negSucc 12710442, Int.negSucc 2653658, Int.ofNat 8617556, Int.ofNat 11783238,
    Int.ofNat 1849058, Int.negSucc 8544776, Int.negSucc 6330501, Int.ofNat 3159326, Int.ofNat 6054591, Int.negSucc 247548, Int.negSucc 4254972, Int.negSucc 600520,
    Int.ofNat 2713585, Int.ofNat 512375, Int.negSucc 1782696, Int.negSucc 14016, Int.ofNat 991747, Int.negSucc 238148, Int.negSucc 469943, Int.ofNat 331726,
    Int.ofNat 62712, Int.negSucc 190530, Int.ofNat 131971, Int.negSucc 103166, Int.ofNat 116863, Int.negSucc 113697, Int.ofNat 52341, Int.ofNat 45868
],
  [
    Int.ofNat 16893168666232, Int.negSucc 378408718959, Int.negSucc 32350615884848, Int.ofNat 3723097729971, Int.ofNat 25402191552195, Int.negSucc 8380148646361, Int.negSucc 13395128614023, Int.ofNat 8828673177142,
    Int.ofNat 3005055631446, Int.negSucc 4842404043606, Int.ofNat 1088761667578, Int.ofNat 894919002794, Int.negSucc 560368397129, Int.ofNat 117800297647, Int.negSucc 107535651225, Int.ofNat 43433272536,
    Int.ofNat 34384736843, Int.negSucc 7052628588, Int.negSucc 12153700676, Int.negSucc 182268965, Int.ofNat 2614804469, Int.ofNat 416446317, Int.negSucc 346544191, Int.negSucc 96462259,
    Int.ofNat 43073847, Int.ofNat 29231574, Int.ofNat 302648, Int.negSucc 11850229, Int.negSucc 12108393, Int.negSucc 4528141, Int.ofNat 5496404, Int.ofNat 9062698,
    Int.ofNat 2630893, Int.negSucc 5514455, Int.negSucc 5250373, Int.ofNat 1422205, Int.ofNat 4490289, Int.ofNat 503549, Int.negSucc 3002270, Int.negSucc 865373,
    Int.ofNat 1871709, Int.ofNat 627053, Int.negSucc 1237299, Int.negSucc 178234, Int.ofNat 738053, Int.negSucc 102733, Int.negSucc 356564, Int.ofNat 190186,
    Int.ofNat 98870, Int.negSucc 142471, Int.ofNat 31838, Int.ofNat 36718, Int.negSucc 7234, Int.negSucc 46773, Int.ofNat 22640, Int.ofNat 63841
],
  [
    Int.negSucc 12516138412240, Int.ofNat 280743637402, Int.ofNat 23865186448884, Int.negSucc 2666406897135, Int.negSucc 18578519346691, Int.ofNat 5920193018958, Int.ofNat 9794097953007, Int.negSucc 6277409585567,
    Int.negSucc 2264159449215, Int.ofNat 3560002222651, Int.negSucc 799157619288, Int.negSucc 726390877190, Int.ofNat 444070759669, Int.negSucc 46449021824, Int.ofNat 71057914079, Int.negSucc 57057391018,
    Int.negSucc 23821769988, Int.ofNat 14974923386, Int.ofNat 9228204559, Int.negSucc 2323765280, Int.negSucc 2182584845, Int.ofNat 20305827, Int.ofNat 328058777, Int.ofNat 77445056,
    Int.negSucc 47923043, Int.negSucc 32967950, Int.ofNat 8354117, Int.ofNat 13295167, Int.ofNat 4774181, Int.ofNat 341789, Int.negSucc 3761321, Int.negSucc 5429472,
    Int.negSucc 913668, Int.ofNat 4174880, Int.ofNat 3062570, Int.negSucc 1652729, Int.negSucc 2963436, Int.ofNat 226924, Int.ofNat 2102172, Int.ofNat 221961,
    Int.negSucc 1348630, Int.negSucc 201935, Int.ofNat 874034, Int.negSucc 19881, Int.negSucc 480275, Int.ofNat 129023, Int.ofNat 227051, Int.negSucc 172406,
    Int.negSucc 18356, Int.ofNat 99024, Int.negSucc 101300, Int.ofNat 112597, Int.negSucc 112942, Int.ofNat 81201, Int.negSucc 25118, Int.negSucc 34859
],
  [
    Int.negSucc 14609354985977, Int.ofNat 327957513565, Int.ofNat 28038200718243, Int.negSucc 3265412726710, Int.negSucc 22130713253748, Int.ofNat 7412877420374, Int.ofNat 11691106977956, Int.negSucc 7799516231763,
    Int.negSucc 2583764427569, Int.ofNat 4201112932669, Int.negSucc 951520750608, Int.negSucc 724842793295, Int.ofNat 475184112050, Int.negSucc 134289401786, Int.ofNat 88782811411, Int.negSucc 17543954605,
    Int.negSucc 24142820383, Int.negSucc 2283232471, Int.ofNat 7138502827, Int.ofNat 2600957129, Int.negSucc 950836637, Int.negSucc 844983687, Int.negSucc 48716061, Int.ofNat 149372292,
    Int.ofNat 28003780, Int.negSucc 33616471, Int.negSucc 10325653, Int.ofNat 10738124, Int.ofNat 11683314, Int.ofNat 5068262, Int.negSucc 3781538, Int.negSucc 8374375,
    Int.negSucc 3584937, Int.ofNat 4518947, Int.ofNat 5405762, Int.negSucc 721016, Int.negSucc 4263314, Int.negSucc 907694, Int.ofNat 2748248, Int.ofNat 1073769,
    Int.negSucc 1687534, Int.negSucc 733571, Int.ofNat 1104442, Int.ofNat 272673, Int.negSucc 695088, Int.ofNat 52817, Int.ofNat 341092, Int.negSucc 147796,
    Int.negSucc 120345, Int.ofNat 144848, Int.negSucc 28191, Int.negSucc 39091, Int.ofNat 2981, Int.ofNat 51906, Int.negSucc 6707, Int.negSucc 107266
],
  [
    Int.ofNat 19267008578841, Int.negSucc 430763564440, Int.negSucc 36739050993055, Int.ofNat 4113440246489, Int.ofNat 28583803900105, Int.negSucc 9121272023238, Int.negSucc 15050025550106, Int.ofNat 9658073861412,
    Int.ofNat 3478458487623, Int.negSucc 5483486597305, Int.ofNat 1224633748825, Int.ofNat 1128526972532, Int.negSucc 675672692799, Int.ofNat 64425632565, Int.negSucc 118642871543, Int.ofNat 92239810360,
    Int.ofNat 43134702506, Int.negSucc 25174077103, Int.negSucc 17375856404, Int.ofNat 4358912776, Int.ofNat 4497331383, Int.negSucc 253899897, Int.negSucc 804333675, Int.negSucc 67254930,
    Int.ofNat 129047434, Int.ofNat 39430516, Int.negSucc 18312470, Int.negSucc 17986645, Int.negSucc 8315843, Int.negSucc 1034266, Int.ofNat 6809891, Int.ofNat 8554607,
    Int.ofNat 771445, Int.negSucc 6615735, Int.negSucc 4368846, Int.ofNat 2695054, Int.ofNat 4411050, Int.negSucc 463209, Int.negSucc 3165561, Int.negSucc 265427,
    Int.ofNat 2034476, Int.ofNat 275429, Int.negSucc 1337567, Int.ofNat 58162, Int.ofNat 723568, Int.negSucc 204080, Int.negSucc 339291, Int.ofNat 264293,
    Int.ofNat 25127, Int.negSucc 136483, Int.ofNat 115881, Int.negSucc 107574, Int.ofNat 107121, Int.negSucc 87010, Int.ofNat 46467, Int.ofNat 6890
],
  [
    Int.ofNat 36297751170928, Int.negSucc 812349295191, Int.negSucc 69537213222703, Int.ofNat 8017602942639, Int.ofNat 54650492221701, Int.negSucc 18075334934096, Int.negSucc 28827459872153, Int.ofNat 19038842959374,
    Int.ofNat 6451518094138, Int.negSucc 10410481879789, Int.ofNat 2342853090133, Int.ofNat 1901985513144, Int.negSucc 1199618362994, Int.ofNat 267576232927, Int.negSucc 229712657563, Int.ofNat 84073295716,
    Int.ofNat 71788145224, Int.negSucc 11056584870, Int.negSucc 24813624549, Int.negSucc 1704725953, Int.ofNat 5107567745, Int.ofNat 1205245899, Int.negSucc 609683817, Int.negSucc 265086696,
    Int.ofNat 68802413, Int.ofNat 72880872, Int.ofNat 3365310, Int.negSucc 26898384, Int.negSucc 25917364, Int.negSucc 9949324, Int.ofNat 11210125, Int.ofNat 19633194,
    Int.ofNat 6251358, Int.negSucc 11744470, Int.negSucc 11658051, Int.ofNat 2859913, Int.ofNat 9815793, Int.ofNat 1264773, Int.negSucc 6524146, Int.negSucc 1983114,
    Int.ofNat 4055744, Int.ofNat 1420071, Int.negSucc 2673903, Int.negSucc 429386, Int.ofNat 1610280, Int.negSucc 208629, Int.negSucc 779325, Int.ofNat 403902,
    Int.ofNat 224131, Int.negSucc 317365, Int.ofNat 80052, Int.ofNat 65331, Int.negSucc 4078, Int.negSucc 105339, Int.ofNat 43767, Int.ofNat 151103
]
]

private def cd_LHA_l2a_c3_fst_p1 : List (List Int) := [
  [
    Int.ofNat 5830692261836, Int.negSucc 129920641451, Int.negSucc 11328242256930, Int.ofNat 1421575693357, Int.ofNat 9161585712027, Int.negSucc 3339975667831, Int.negSucc 4849925847579, Int.ofNat 3465990850556,
    Int.ofNat 984300044613, Int.negSucc 1712631825858, Int.ofNat 391049799547, Int.ofNat 201002382105, Int.negSucc 153501467506, Int.ofNat 111273248846, Int.negSucc 44055220258, Int.negSucc 28480244357,
    Int.ofNat 9806702211, Int.ofNat 15186216751, Int.negSucc 1545261667, Int.negSucc 4857339401, Int.negSucc 310006049, Int.ofNat 953655884, Int.ofNat 208965770, Int.negSucc 98132296,
    Int.negSucc 48508557, Int.ofNat 8481459, Int.ofNat 16050052, Int.negSucc 294120, Int.negSucc 9344565, Int.negSucc 5611049, Int.ofNat 1385548, Int.ofNat 4924335,
    Int.ofNat 3078922, Int.negSucc 1618934, Int.negSucc 3393830, Int.negSucc 546633, Int.ofNat 2246210, Int.ofNat 1187123, Int.negSucc 1293317, Int.negSucc 1001700,
    Int.ofNat 743720, Int.ofNat 648023, Int.negSucc 501276, Int.negSucc 317778, Int.ofNat 372162, Int.ofNat 48499, Int.negSucc 188665, Int.ofNat 19529,
    Int.ofNat 119512, Int.negSucc 74138, Int.negSucc 67553, Int.ofNat 163150, Int.negSucc 125889, Int.ofNat 27918, Int.negSucc 10688, Int.ofNat 68393
],
  [
    Int.negSucc 25331241380322, Int.ofNat 568600285228, Int.ofNat 48500851335646, Int.negSucc 5569805928685, Int.negSucc 38084122744217, Int.ofNat 12539408122323, Int.ofNat 20095939839047, Int.negSucc 13223292920441,
    Int.negSucc 4513739346496, Int.ofNat 7256719113444, Int.negSucc 1636204031665, Int.negSucc 1338990086890, Int.ofNat 848199859128, Int.negSucc 178754222334, Int.ofNat 153812420146, Int.negSucc 63810345364,
    Int.negSucc 46687688544, Int.ofNat 9800364624, Int.ofNat 15911030143, Int.ofNat 631751244, Int.negSucc 3102973706, Int.negSucc 750362371, Int.ofNat 304784078, Int.ofNat 179383432,
    Int.negSucc 24929823, Int.negSucc 52122979, Int.negSucc 3998901, Int.ofNat 19758087, Int.ofNat 17220602, Int.ofNat 6232837, Int.negSucc 7497666, Int.negSucc 13360789,
    Int.negSucc 4328093, Int.ofNat 8137192, Int.ofNat 8063875, Int.negSucc 2063550, Int.negSucc 6816049, Int.negSucc 796739, Int.ofNat 4543375, Int.ofNat 1324570,
    Int.negSucc 2833603, Int.negSucc 948062, Int.ofNat 1857898, Int.ofNat 276808, Int.negSucc 1113331, Int.ofNat 153518, Int.ofNat 539519, Int.negSucc 287994,
    Int.negSucc 146928, Int.ofNat 224552, Int.negSucc 81244, Int.ofNat 1065, Int.negSucc 45233, Int.ofNat 101248, Int.negSucc 28791, Int.negSucc 129953
],
  [
    Int.negSucc 5628254671125, Int.ofNat 128079736423, Int.ofNat 10914757963547, Int.negSucc 1353102276865, Int.negSucc 8809737711300, Int.ofNat 3170536332754, Int.ofNat 4674626334338, Int.negSucc 3304143932951,
    Int.negSucc 959263426364, Int.ofNat 1646078913755, Int.negSucc 380896872324, Int.negSucc 198762035390, Int.ofNat 158860455264, Int.negSucc 103486066137, Int.ofNat 34514046760, Int.ofNat 24611703626,
    Int.negSucc 4683168128, Int.negSucc 13364177105, Int.negSucc 661341761, Int.ofNat 4279013367, Int.ofNat 1040483928, Int.negSucc 824784546, Int.negSucc 397265017, Int.ofNat 77705079,
    Int.ofNat 85066570, Int.negSucc 6168166, Int.negSucc 20013021, Int.ofNat 540470, Int.ofNat 8722452, Int.ofNat 5028424, Int.negSucc 965321, Int.negSucc 4520341,
    Int.negSucc 3114099, Int.ofNat 1457616, Int.ofNat 3330218, Int.ofNat 550719, Int.negSucc 2187763, Int.negSucc 1141637, Int.ofNat 1255986, Int.ofNat 965396,
    Int.negSucc 728914, Int.negSucc 615926, Int.ofNat 480053, Int.ofNat 303903, Int.negSucc 356841, Int.negSucc 46339, Int.ofNat 183177, Int.negSucc 21098,
    Int.negSucc 112945, Int.ofNat 76864, Int.ofNat 45910, Int.negSucc 120334, Int.ofNat 76363, Int.ofNat 4848, Int.ofNat 14695, Int.negSucc 106718
],
  [
    Int.ofNat 35217408299933, Int.negSucc 786834205409, Int.negSucc 67432359226627, Int.ofNat 7747036685214, Int.ofNat 52936144634491, Int.negSucc 17436549623591, Int.negSucc 27918082223293, Int.ofNat 18377481877704,
    Int.ofNat 6272330333564, Int.negSucc 10091772807276, Int.ofNat 2268367385641, Int.ofNat 1869918818539, Int.negSucc 1171774607870, Int.ofNat 244447583370, Int.negSucc 222464516968, Int.ofNat 90468516895,
    Int.ofNat 70863693390, Int.negSucc 14031065325, Int.negSucc 25024937253, Int.negSucc 921648723, Int.ofNat 5352723791, Int.ofNat 1120465305, Int.negSucc 699544672, Int.negSucc 280898257,
    Int.ofNat 89443587, Int.ofNat 79429353, Int.negSucc 2740763, Int.negSucc 28495262, Int.negSucc 23204067, Int.negSucc 8409069, Int.ofNat 10790132, Int.ofNat 18566884,
    Int.ofNat 5604236, Int.negSucc 11471554, Int.negSucc 10952202, Int.ofNat 3042177, Int.ofNat 9368679, Int.ofNat 970618, Int.negSucc 6280840, Int.negSucc 1743297,
    Int.ofNat 3917575, Int.ofNat 1267989, Int.negSucc 2578371, Int.negSucc 352585, Int.ofNat 1535760, Int.negSucc 225818, Int.negSucc 739963, Int.ofNat 405310,
    Int.ofNat 193992, Int.negSucc 304290, Int.ofNat 108557, Int.ofNat 10604, Int.ofNat 33641, Int.negSucc 109838, Int.ofNat 47833, Int.ofNat 122381
],
  [
    Int.ofNat 33481733621183, Int.negSucc 749004534488, Int.negSucc 64366413433898, Int.ofNat 7579120248904, Int.ofNat 50965254926450, Int.negSucc 17287712939674, Int.negSucc 26920453127041, Int.ofNat 18144366984934,
    Int.ofNat 5882052483313, Int.negSucc 9658028274513, Int.ofNat 2185347780725, Int.ofNat 1599006745129, Int.negSucc 1055878700608, Int.ofNat 348859623465, Int.negSucc 216139593943, Int.ofNat 14640842044,
    Int.ofNat 59619599676, Int.ofNat 15543009103, Int.negSucc 17382396405, Int.negSucc 8721637365, Int.ofNat 2372964858, Int.ofNat 2383828386, Int.ofNat 65912886, Int.negSucc 370543765,
    Int.negSucc 55997658, Int.ofNat 72909273, Int.ofNat 28083018, Int.negSucc 21250397, Int.negSucc 30370676, Int.negSucc 14430676, Int.ofNat 8996892, Int.ofNat 20468068,
    Int.ofNat 9152829, Int.negSucc 10328901, Int.negSucc 13147981, Int.ofNat 1117038, Int.ofNat 10108088, Int.ofNat 2632896, Int.negSucc 6416974, Int.negSucc 2844464,
    Int.ofNat 3901698, Int.ofNat 1926532, Int.negSucc 2573987, Int.negSucc 766252, Int.ofNat 1657220, Int.negSucc 73623, Int.negSucc 815542, Int.ofNat 309833,
    Int.ofNat 326185, Int.negSucc 337073, Int.negSucc 9150, Int.ofNat 226705, Int.negSucc 133399, Int.negSucc 58501, Int.ofNat 10286, Int.ofNat 229479
],
  [
    Int.negSucc 21522250358115, Int.ofNat 481879153622, Int.ofNat 41153381868293, Int.negSucc 4691338123868, Int.negSucc 32210165802574, Int.ofNat 10505089030327, Int.ofNat 16975933410339, Int.negSucc 11086272602202,
    Int.negSucc 3848415530101, Int.ofNat 6153865581018, Int.negSucc 1380399522382, Int.negSucc 1182666701841, Int.ofNat 728259652237, Int.negSucc 122431710438, Int.ofNat 135476624162, Int.negSucc 72256469593,
    Int.negSucc 45384243795, Int.ofNat 15803781112, Int.ofNat 16884668817, Int.negSucc 1602777154, Int.negSucc 3933941342, Int.negSucc 229814123, Int.ofNat 604060333, Int.ofNat 102162902,
    Int.negSucc 86440147, Int.negSucc 38778802, Int.ofNat 6832161, Int.ofNat 16690410, Int.ofNat 13345817, Int.ofNat 4180868, Int.negSucc 7247259, Int.negSucc 10855291,
    Int.negSucc 2463837, Int.ofNat 7155651, Int.ofNat 6047676, Int.negSucc 2233126, Int.negSucc 5439169, Int.negSucc 234391, Int.ofNat 3721542, Int.ofNat 819627,
    Int.negSucc 2344195, Int.negSucc 626565, Int.ofNat 1547239, Int.ofNat 124429, Int.negSucc 893618, Int.ofNat 164754, Int.ofNat 427750, Int.negSucc 260655,
    Int.negSucc 91823, Int.ofNat 170884, Int.negSucc 70138, Int.ofNat 9400, Int.negSucc 34298, Int.ofNat 72425, Int.negSucc 36978, Int.negSucc 55842
],
  [
    Int.negSucc 24915772799163, Int.ofNat 558445436440, Int.ofNat 47595221817376, Int.negSucc 5388818111151, Int.negSucc 37181291271403, Int.ofNat 12030494242080, Int.ofNat 19596752705272, Int.negSucc 12716005629202,
    Int.negSucc 4472794123168, Int.ofNat 7111242916898, Int.negSucc 1595496333987, Int.negSucc 1396561007405, Int.ofNat 857158281121, Int.negSucc 123949113865, Int.ofNat 151764093861, Int.negSucc 94555791815,
    Int.negSucc 50974017168, Int.ofNat 22583699478, Int.ofNat 19247779903, Int.negSucc 2942580700, Int.negSucc 4521763853, Int.negSucc 117781494, Int.ofNat 693572372, Int.ofNat 119698450,
    Int.negSucc 99913342, Int.negSucc 49714668, Int.ofNat 10768619, Int.ofNat 21348067, Int.ofNat 13593126, Int.ofNat 3486463, Int.negSucc 8177018, Int.negSucc 11980301,
    Int.negSucc 2448040, Int.ofNat 8301800, Int.ofNat 6665417, Int.negSucc 2833280, Int.negSucc 6148646, Int.negSucc 17959, Int.ofNat 4259177, Int.ofNat 771957,
    Int.negSucc 2700246, Int.negSucc 612943, Int.ofNat 1772661, Int.ofNat 79596, Int.negSucc 1006217, Int.ofNat 213209, Int.ofNat 479791, Int.negSucc 315533,
    Int.negSucc 82635, Int.ofNat 196226, Int.negSucc 118156, Int.ofNat 77560, Int.negSucc 98407, Int.ofNat 109280, Int.negSucc 45528, Int.negSucc 66460
],
  [
    Int.negSucc 35324605882674, Int.ofNat 794046452499, Int.ofNat 68017224051283, Int.negSucc 8094554898386, Int.negSucc 54038078739387, Int.ofNat 18548398020356, Int.ofNat 28557448842555, Int.negSucc 19432520027687,
    Int.negSucc 6166127222103, Int.ofNat 10217027376431, Int.negSucc 2319624198609, Int.negSucc 1612677079346, Int.ofNat 1089219611884, Int.negSucc 414048469593, Int.ofNat 230108384309, Int.ofNat 11569839876,
    Int.negSucc 59752027743, Int.negSucc 26432497549, Int.ofNat 15705366764, Int.ofNat 11426392427, Int.negSucc 1385726569, Int.negSucc 2663897321, Int.negSucc 374232065, Int.ofNat 319015569,
    Int.ofNat 123496914, Int.negSucc 50374866, Int.negSucc 47332878, Int.ofNat 15078012, Int.ofNat 37967381, Int.ofNat 19032145, Int.negSucc 9807905, Int.negSucc 23075459,
    Int.negSucc 11024573, Int.ofNat 10678157, Int.ofNat 14944510, Int.negSucc 375016, Int.negSucc 11127956, Int.negSucc 3551379, Int.ofNat 6916394, Int.ofNat 3546249,
    Int.negSucc 4167363, Int.negSucc 2364663, Int.ofNat 2763987, Int.ofNat 1001648, Int.negSucc 1828664, Int.ofNat 6972, Int.ofNat 909006, Int.negSucc 286048,
    Int.negSucc 415257, Int.ofNat 365795, Int.ofNat 105616, Int.negSucc 403393, Int.ofNat 259600, Int.ofNat 35293, Int.ofNat 4868, Int.negSucc 311230
]
]

private def cd_LHA_l2a_c3_fst_p2 : List (List Int) := [
  [
    Int.ofNat 73392674968431, Int.negSucc 1647017125927, Int.negSucc 140819878773414, Int.ofNat 16391697193984, Int.ofNat 111060060405653, Int.negSucc 37154631613886, Int.negSucc 58633120753460, Int.ofNat 39079834406224,
    Int.ofNat 12977891504790, Int.negSucc 21101368930412, Int.ofNat 4768171039748, Int.ofNat 3684111479305, Int.negSucc 2382949218892, Int.ofNat 644943290560, Int.negSucc 460019870411, Int.ofNat 107058048869,
    Int.ofNat 132673883037, Int.ofNat 2798501646, Int.negSucc 41829350905, Int.negSucc 10119771490, Int.ofNat 6979706813, Int.ofNat 3485702547, Int.negSucc 335375401, Int.negSucc 591809490,
    Int.negSucc 35666439, Int.ofNat 137823533, Int.ofNat 41365723, Int.negSucc 48275317, Int.negSucc 60306919, Int.negSucc 25914893, Int.ofNat 21241281, Int.ofNat 42129358,
    Int.ofNat 16323334, Int.negSucc 23096506, Int.negSucc 26172535, Int.ofNat 4087868, Int.ofNat 20982815, Int.ofNat 4160735, Int.negSucc 13608368, Int.negSucc 5125963,
    Int.ofNat 8373687, Int.ofNat 3539942, Int.negSucc 5516325, Int.negSucc 1270073, Int.ofNat 3436957, Int.negSucc 288389, Int.negSucc 1681893, Int.ofNat 746864,
    Int.ofNat 585170, Int.negSucc 690261, Int.ofNat 68758, Int.ofNat 307667, Int.negSucc 122576, Int.negSucc 203678, Int.ofNat 50630, Int.ofNat 460095
],
  [
    Int.negSucc 26171573295927, Int.ofNat 588814360072, Int.ofNat 49919814320844, Int.negSucc 5602706042219, Int.negSucc 38875033554254, Int.ofNat 12438255313971, Int.ofNat 20478906953979, Int.negSucc 13169395863992,
    Int.negSucc 4719296148461, Int.ofNat 7451177455099, Int.negSucc 1670006251422, Int.negSucc 1516658744826, Int.ofNat 918415121483, Int.negSucc 96295837104, Int.ofNat 156299031193, Int.negSucc 120836779259,
    Int.negSucc 54536814787, Int.ofNat 32943092836, Int.ofNat 21457489193, Int.negSucc 5878508532, Int.negSucc 5315234385, Int.ofNat 472108295, Int.ofNat 879642682, Int.ofNat 31790091,
    Int.negSucc 130957699, Int.negSucc 38770507, Int.ofNat 15907269, Int.ofNat 21434932, Int.ofNat 13274240, Int.ofNat 2427068, Int.negSucc 9293436, Int.negSucc 11929025,
    Int.negSucc 1446910, Int.ofNat 8862924, Int.ofNat 6236390, Int.negSucc 3417822, Int.negSucc 6117569, Int.ofNat 413316, Int.ofNat 4333574, Int.ofNat 515638,
    Int.negSucc 2778621, Int.negSucc 462924, Int.ofNat 1826302, Int.negSucc 26696, Int.negSucc 1001843, Int.ofNat 255934, Int.ofNat 474848, Int.negSucc 347424,
    Int.negSucc 54235, Int.ofNat 189204, Int.negSucc 132855, Int.ofNat 109482, Int.negSucc 132295, Int.ofNat 130993, Int.negSucc 55745, Int.negSucc 60730
],
  [
    Int.negSucc 17737637471283, Int.ofNat 390527810939, Int.ofNat 34170228049581, Int.negSucc 4081782873454, Int.negSucc 27132864718483, Int.ofNat 9350227246859, Int.ofNat 14305577938734, Int.negSucc 9769386733139,
    Int.negSucc 3085493652375, Int.ofNat 5139677884855, Int.negSucc 1151152727462, Int.negSucc 822323281422, Int.ofNat 527272965711, Int.negSucc 202689712067, Int.ofNat 135809378760, Int.ofNat 4220358654,
    Int.negSucc 43572895088, Int.negSucc 13249905970, Int.ofNat 14402076486, Int.ofNat 6040090705, Int.negSucc 3010004757, Int.negSucc 1529417564, Int.ofNat 425813419, Int.ofNat 226316550,
    Int.negSucc 59505103, Int.negSucc 38923336, Int.negSucc 6112529, Int.ofNat 9255415, Int.ofNat 17909715, Int.ofNat 9318647, Int.negSucc 5810734, Int.negSucc 11706487,
    Int.negSucc 4700355, Int.ofNat 5710807, Int.ofNat 7000961, Int.negSucc 516768, Int.negSucc 5380309, Int.negSucc 1536286, Int.ofNat 3403228, Int.ofNat 1602897,
    Int.negSucc 2046176, Int.negSucc 1101776, Int.ofNat 1381608, Int.ofNat 445878, Int.negSucc 897558, Int.ofNat 25711, Int.ofNat 437410, Int.negSucc 151249,
    Int.negSucc 191244, Int.ofNat 166188, Int.ofNat 72397, Int.negSucc 246272, Int.ofNat 209692, Int.negSucc 56746, Int.negSucc 14258, Int.negSucc 27114
],
  [
    Int.negSucc 32195780373612, Int.ofNat 716646539015, Int.ofNat 61664932847524, Int.negSucc 7080961188821, Int.negSucc 48456617716321, Int.ofNat 15974937760927, Int.ofNat 25579121504637, Int.negSucc 16848144170041,
    Int.negSucc 5740625791098, Int.ofNat 9227017152645, Int.negSucc 2078591099262, Int.negSucc 1685991449985, Int.ofNat 1074194785132, Int.negSucc 241928552426, Int.ofNat 195455416911, Int.negSucc 69976531258,
    Int.negSucc 58395858984, Int.ofNat 6329656484, Int.ofNat 19540562819, Int.ofNat 3371735040, Int.negSucc 3662106991, Int.negSucc 1791908464, Int.ofNat 318571738, Int.ofNat 444798345,
    Int.negSucc 28584505, Int.negSucc 112031188, Int.ofNat 1005004, Int.ofNat 33484797, Int.ofNat 18155843, Int.ofNat 6442185, Int.negSucc 7887362, Int.negSucc 16667320,
    Int.negSucc 6248975, Int.ofNat 10250504, Int.ofNat 10612062, Int.negSucc 2581608, Int.negSucc 8836085, Int.negSucc 1052501, Int.ofNat 5885370, Int.ofNat 1696296,
    Int.negSucc 3658796, Int.negSucc 1210856, Int.ofNat 2377123, Int.ofNat 365007, Int.negSucc 1435775, Int.ofNat 204306, Int.ofNat 692182, Int.negSucc 376422,
    Int.negSucc 177342, Int.ofNat 307351, Int.negSucc 182761, Int.ofNat 116993, Int.negSucc 134408, Int.ofNat 138614, Int.negSucc 35309, Int.negSucc 136337
],
  [
    Int.negSucc 25094269033377, Int.ofNat 572964172546, Int.ofNat 48279661684354, Int.negSucc 5728307707958, Int.negSucc 38312194648120, Int.ofNat 13089060332566, Int.ofNat 20253533610239, Int.negSucc 13728591430519,
    Int.negSucc 4387334856472, Int.ofNat 7246805316048, Int.negSucc 1653924100815, Int.negSucc 1161778841550, Int.ofNat 789995420066, Int.negSucc 278624306164, Int.ofNat 152996813988, Int.negSucc 3764325496,
    Int.negSucc 36766619599, Int.negSucc 12325014794, Int.ofNat 8759855913, Int.ofNat 5490372185, Int.negSucc 188736784, Int.negSucc 1057006261, Int.negSucc 480965497, Int.ofNat 15359752,
    Int.ofNat 138881252, Int.ofNat 7302746, Int.negSucc 45681250, Int.ofNat 3537319, Int.ofNat 30057043, Int.ofNat 14458535, Int.negSucc 7893074, Int.negSucc 16425456,
    Int.negSucc 7448339, Int.ofNat 7514122, Int.ofNat 10431086, Int.negSucc 231404, Int.negSucc 7806186, Int.negSucc 2521313, Int.ofNat 4835947, Int.ofNat 2533170,
    Int.negSucc 2928592, Int.negSucc 1678484, Int.ofNat 1947382, Int.ofNat 706062, Int.negSucc 1282127, Int.negSucc 5749, Int.ofNat 644034, Int.negSucc 195297,
    Int.negSucc 303333, Int.ofNat 248628, Int.ofNat 122122, Int.negSucc 344261, Int.ofNat 196205, Int.ofNat 57378, Int.ofNat 8931, Int.negSucc 303006
],
  [
    Int.ofNat 67289295354136, Int.negSucc 1517762258163, Int.negSucc 128730994591829, Int.ofNat 14730980963898, Int.ofNat 100897328602493, Int.negSucc 33045967103511, Int.negSucc 53208873953115, Int.ofNat 34864586856880,
    Int.ofNat 12007652099614, Int.negSucc 19253235872591, Int.ofNat 4337198620817, Int.ofNat 3635690388898, Int.negSucc 2273423755016, Int.ofNat 417473507700, Int.negSucc 410196669998, Int.ofNat 207488506906,
    Int.ofNat 129711491927, Int.negSucc 43688192423, Int.negSucc 46142547202, Int.ofNat 4394410131, Int.ofNat 9809634589, Int.ofNat 399169663, Int.negSucc 1219767484, Int.negSucc 138152918,
    Int.ofNat 130939974, Int.ofNat 74323347, Int.ofNat 7703177, Int.negSucc 42254185, Int.negSucc 48526215, Int.negSucc 16746127, Int.ofNat 22825343, Int.ofNat 35119598,
    Int.ofNat 9130278, Int.negSucc 21974302, Int.negSucc 19993095, Int.ofNat 6124193, Int.ofNat 17461279, Int.ofNat 1507177, Int.negSucc 11762635, Int.negSucc 3116460,
    Int.ofNat 7383235, Int.ofNat 2280195, Int.negSucc 4874393, Int.negSucc 577901, Int.ofNat 2864728, Int.negSucc 440101, Int.negSucc 1387208, Int.ofNat 773696,
    Int.ofNat 358830, Int.negSucc 547486, Int.ofNat 130654, Int.ofNat 107293, Int.ofNat 45999, Int.negSucc 257419, Int.ofNat 91391, Int.ofNat 334443
],
  [
    Int.ofNat 38702240135130, Int.negSucc 859072218545, Int.negSucc 74437207004953, Int.ofNat 8785951892804, Int.ofNat 58974393783095, Int.negSucc 20066578270940, Int.negSucc 31138921736901, Int.ofNat 21041838981532,
    Int.ofNat 6788955395638, Int.negSucc 11174945367442, Int.ofNat 2520133622654, Int.ofNat 1837090159896, Int.negSucc 1204111309585, Int.ofNat 413841674249, Int.negSucc 261435062978, Int.ofNat 8768026989,
    Int.ofNat 75589291898, Int.ofNat 22210213538, Int.negSucc 23026819857, Int.negSucc 11739093419, Int.ofNat 3740059161, Int.ofNat 3262187992, Int.negSucc 189677038, Int.negSucc 552107924,
    Int.negSucc 7959092, Int.ofNat 108535762, Int.ofNat 22514732, Int.negSucc 28178089, Int.negSucc 33665665, Int.negSucc 16449723, Int.ofNat 10201422, Int.ofNat 23805661,
    Int.ofNat 10654957, Int.negSucc 12059975, Int.negSucc 15240925, Int.ofNat 1335981, Int.ofNat 11715523, Int.ofNat 3039046, Int.negSucc 7450338, Int.negSucc 3275926,
    Int.ofNat 4517586, Int.ofNat 2231378, Int.negSucc 2986128, Int.negSucc 888660, Int.ofNat 1925397, Int.negSucc 91077, Int.negSucc 942244, Int.ofNat 360972,
    Int.ofNat 373790, Int.negSucc 391275, Int.ofNat 104, Int.ofNat 258863, Int.negSucc 181550, Int.negSucc 26614, Int.ofNat 18282, Int.ofNat 190545
],
  [
    Int.negSucc 49212741452548, Int.ofNat 1097811239549, Int.ofNat 94128929556157, Int.negSucc 10740660086788, Int.negSucc 73718928741847, Int.ofNat 24084487405550, Int.ofNat 38859731899362, Int.negSucc 25412860973906,
    Int.negSucc 8797248305725, Int.ofNat 14077629658189, Int.negSucc 3156808988836, Int.negSucc 2685142906787, Int.ofNat 1658870050348, Int.negSucc 295295434113, Int.ofNat 310821604876, Int.negSucc 154443288826,
    Int.negSucc 103307600178, Int.ofNat 30734751469, Int.ofNat 38094275218, Int.negSucc 1619513102, Int.negSucc 8764125101, Int.negSucc 1129060135, Int.ofNat 1323038178, Int.ofNat 377448603,
    Int.negSucc 192909960, Int.negSucc 117702374, Int.ofNat 18465921, Int.ofNat 43148725, Int.ofNat 28589578, Int.ofNat 8975633, Int.negSucc 15511690, Int.negSucc 24783402,
    Int.negSucc 6276228, Int.ofNat 16287271, Int.ofNat 14184292, Int.negSucc 4997061, Int.negSucc 12602406, Int.negSucc 644075, Int.ofNat 8600407, Int.ofNat 1939646,
    Int.negSucc 5403854, Int.negSucc 1472199, Int.ofNat 3554191, Int.ofNat 313943, Int.negSucc 2066220, Int.ofNat 375681, Int.ofNat 987468, Int.negSucc 598700,
    Int.negSucc 211108, Int.ofNat 406365, Int.negSucc 203192, Int.ofNat 80252, Int.negSucc 114333, Int.ofNat 166330, Int.negSucc 82506, Int.negSucc 110640
]
]

private def cd_LHA_l2a_c3_fst_p3 : List (List Int) := [
  [
    Int.negSucc 29704748984802, Int.ofNat 669300266568, Int.ofNat 57240017448558, Int.negSucc 6841728331488, Int.negSucc 45558333680533, Int.ofNat 15719323783774, Int.ofNat 24090856237175, Int.negSucc 16461265513756,
    Int.negSucc 5172946795474, Int.ofNat 8601253048068, Int.negSucc 1958514093290, Int.negSucc 1320699537124, Int.ofNat 909360162787, Int.negSucc 370841881013, Int.ofNat 190160303559, Int.ofNat 23383646389,
    Int.negSucc 46017415430, Int.negSucc 27699663280, Int.ofNat 10683181614, Int.ofNat 11072800312, Int.negSucc 188218117, Int.negSucc 2475750347, Int.negSucc 575463338, Int.ofNat 283144573,
    Int.ofNat 154335972, Int.negSucc 41179105, Int.negSucc 48670724, Int.ofNat 11666005, Int.ofNat 33486986, Int.ofNat 17141694, Int.negSucc 7763601, Int.negSucc 19871227,
    Int.negSucc 10163790, Int.ofNat 8799638, Int.ofNat 13178464, Int.ofNat 72991, Int.negSucc 9623926, Int.negSucc 3346207, Int.ofNat 5915516, Int.ofNat 3232470,
    Int.negSucc 3548365, Int.negSucc 2135862, Int.ofNat 2348308, Int.ofNat 932069, Int.negSucc 1578353, Int.negSucc 23626, Int.ofNat 788728, Int.negSucc 225886,
    Int.negSucc 377779, Int.ofNat 320784, Int.ofNat 101377, Int.negSucc 363844, Int.ofNat 228160, Int.ofNat 37211, Int.ofNat 13911, Int.negSucc 307305
],
  [
    Int.ofNat 40472577080792, Int.negSucc 905656772293, Int.negSucc 77479300005481, Int.ofNat 8893705926008, Int.ofNat 60797625293755, Int.negSucc 20000591803051, Int.negSucc 32060639606305, Int.ofNat 21082886772155,
    Int.ofNat 7210910379023, Int.negSucc 11594113469913, Int.ofNat 2606069423388, Int.ofNat 2159646780381, Int.negSucc 1350104874171, Int.ofNat 272934257806, Int.negSucc 255234517281, Int.ofNat 109352983236,
    Int.ofNat 81801469179, Int.negSucc 18674512467, Int.negSucc 29094705812, Int.negSucc 160612039, Int.ofNat 6297414457, Int.ofNat 1044060910, Int.negSucc 841753803, Int.negSucc 269314456,
    Int.ofNat 107775588, Int.ofNat 80987761, Int.negSucc 2829102, Int.negSucc 31093849, Int.negSucc 27175180, Int.negSucc 9734549, Int.ofNat 12808182, Int.ofNat 21291138,
    Int.ofNat 6127088, Int.negSucc 13223236, Int.negSucc 12399657, Int.ofNat 3573900, Int.ofNat 10681441, Int.ofNat 1039650, Int.negSucc 7175936, Int.negSucc 1954218,
    Int.ofNat 4482666, Int.ofNat 1427457, Int.negSucc 2954659, Int.negSucc 385326, Int.ofNat 1752484, Int.negSucc 262957, Int.negSucc 844589, Int.ofNat 466463,
    Int.ofNat 219458, Int.negSucc 343049, Int.ofNat 111809, Int.ofNat 28658, Int.ofNat 29185, Int.negSucc 126787, Int.ofNat 56493, Int.ofNat 144030
],
  [
    Int.ofNat 21744979317581, Int.negSucc 483297062186, Int.negSucc 42086634920034, Int.ofNat 5163249135523, Int.ofNat 33773905364514, Int.negSucc 12007710605278, Int.negSucc 17860088064874, Int.ofNat 12506115868877,
    Int.ofNat 3725073484716, Int.negSucc 6346285415786, Int.ofNat 1441430817239, Int.ofNat 857924896457, Int.negSucc 611048241440, Int.ofNat 345254192354, Int.negSucc 158768392782, Int.negSucc 63855059023,
    Int.ofNat 39556745897, Int.ofNat 39859809091, Int.negSucc 8849959275, Int.negSucc 13767152316, Int.ofNat 210421127, Int.ofNat 2919445144, Int.ofNat 408441552, Int.negSucc 350916165,
    Int.negSucc 106955759, Int.ofNat 44124349, Int.ofNat 40803576, Int.negSucc 6911430, Int.negSucc 28661962, Int.negSucc 16437344, Int.ofNat 5411636, Int.ofNat 16463908,
    Int.ofNat 9348641, Int.negSucc 6337401, Int.negSucc 11071709, Int.negSucc 956859, Int.ofNat 7682975, Int.ofNat 3376472, Int.negSucc 4577636, Int.negSucc 3003051,
    Int.ofNat 2681950, Int.ofNat 1968363, Int.negSucc 1796165, Int.negSucc 920474, Int.ofNat 1270246, Int.ofNat 91009, Int.negSucc 636173, Int.ofNat 122968,
    Int.ofNat 354721, Int.negSucc 254178, Int.negSucc 155902, Int.ofNat 432814, Int.negSucc 332717, Int.ofNat 62657, Int.negSucc 19831, Int.ofNat 191160
],
  [
    Int.negSucc 11156404592076, Int.ofNat 253259234196, Int.ofNat 21333948233736, Int.negSucc 2463338049315, Int.negSucc 16661739379345, Int.ofNat 5476288261044, Int.ofNat 8738230607743, Int.negSucc 5745168258399,
    Int.negSucc 1971530776653, Int.ofNat 3197346054986, Int.negSucc 707907099641, Int.negSucc 635819901400, Int.ofNat 361635011896, Int.negSucc 43496530101, Int.ofNat 88635215256, Int.negSucc 51958763372,
    Int.negSucc 36482020384, Int.ofNat 16369888585, Int.ofNat 15133077864, Int.negSucc 4370640753, Int.negSucc 4334882275, Int.ofNat 1066250520, Int.ofNat 910564925, Int.negSucc 260585828,
    Int.negSucc 144924025, Int.ofNat 48627079, Int.ofNat 5659837, Int.negSucc 5117891, Int.ofNat 13215051, Int.ofNat 5143788, Int.negSucc 7314502, Int.negSucc 6540848,
    Int.ofNat 430523, Int.ofNat 4126939, Int.ofNat 2299633, Int.negSucc 1359360, Int.negSucc 2440794, Int.ofNat 11860, Int.ofNat 1713012, Int.ofNat 352864,
    Int.negSucc 1089378, Int.negSucc 304171, Int.ofNat 779904, Int.ofNat 29930, Int.negSucc 426336, Int.ofNat 76085, Int.ofNat 203705, Int.negSucc 116731,
    Int.negSucc 61729, Int.ofNat 38839, Int.ofNat 130818, Int.negSucc 256874, Int.ofNat 202698, Int.negSucc 49943, Int.negSucc 33005, Int.ofNat 24286
],
  [
    Int.negSucc 25102703003523, Int.ofNat 537506975275, Int.ofNat 48306532045290, Int.negSucc 5695448157523, Int.negSucc 38271730399008, Int.ofNat 13040445088796, Int.ofNat 20186190105213, Int.negSucc 13658700306997,
    Int.negSucc 4408232861845, Int.ofNat 7257628573240, Int.negSucc 1615204094962, Int.negSucc 1196266410750, Int.ofNat 760049383862, Int.negSucc 276484121476, Int.ofNat 190177162818, Int.ofNat 4761669377,
    Int.negSucc 62398017699, Int.negSucc 22246156784, Int.ofNat 21245879760, Int.ofNat 11717132220, Int.negSucc 4645505772, Int.negSucc 3694490345, Int.ofNat 723700540, Int.ofNat 810946048,
    Int.negSucc 132540788, Int.negSucc 168479156, Int.ofNat 18499523, Int.ofNat 35982284, Int.ofNat 12867331, Int.ofNat 6983070, Int.negSucc 4693072, Int.negSucc 14669781,
    Int.negSucc 6962431, Int.ofNat 8086220, Int.ofNat 9707200, Int.negSucc 1338825, Int.negSucc 7559500, Int.negSucc 1589259, Int.ofNat 4910383, Int.ofNat 1825905,
    Int.negSucc 2965828, Int.negSucc 1285745, Int.ofNat 1944928, Int.ofNat 491277, Int.negSucc 1242425, Int.ofNat 115254, Int.ofNat 590164, Int.negSucc 269701,
    Int.negSucc 190962, Int.ofNat 270037, Int.negSucc 137707, Int.ofNat 22133, Int.ofNat 41520, Int.negSucc 37302, Int.negSucc 31031, Int.ofNat 77170
],
  [
    Int.negSucc 51014609407342, Int.ofNat 1156037635684, Int.ofNat 97805176490182, Int.negSucc 11329428160447, Int.negSucc 77055217980763, Int.ofNat 25628415166760, Int.ofNat 40709133059082, Int.negSucc 27002693102522,
    Int.negSucc 9048988312673, Int.ofNat 14642304298483, Int.negSucc 3324966723375, Int.negSucc 2586367712184, Int.ofNat 1692595080226, Int.negSucc 426907764081, Int.ofNat 294702032213, Int.negSucc 90009979370,
    Int.negSucc 77892318309, Int.ofNat 5549146914, Int.ofNat 22801394090, Int.ofNat 4383301408, Int.negSucc 2723085944, Int.negSucc 1698280314, Int.negSucc 330805557, Int.ofNat 252341948,
    Int.ofNat 140076139, Int.negSucc 67568594, Int.negSucc 45228564, Int.ofNat 30440404, Int.ofNat 42633765, Int.ofNat 17399346, Int.negSucc 14414747, Int.negSucc 28657562,
    Int.negSucc 11362138, Int.ofNat 15780673, Int.ofNat 18138455, Int.negSucc 2820864, Int.negSucc 14541500, Int.negSucc 2829184, Int.ofNat 9421553, Int.ofNat 3530979,
    Int.negSucc 5824164, Int.negSucc 2414985, Int.ofNat 3812688, Int.ofNat 859945, Int.negSucc 2368042, Int.ofNat 200043, Int.ofNat 1167286, Int.negSucc 522507,
    Int.negSucc 401197, Int.ofNat 484940, Int.negSucc 71818, Int.negSucc 149635, Int.negSucc 21662, Int.ofNat 236807, Int.negSucc 22779, Int.negSucc 458586
],
  [
    Int.ofNat 16757300974435, Int.negSucc 371265260659, Int.negSucc 31935462803017, Int.ofNat 3560410287924, Int.ofNat 24805339747583, Int.negSucc 7877129062190, Int.negSucc 13049881124552, Int.ofNat 8342465366147,
    Int.ofNat 3031728140607, Int.negSucc 4765822479431, Int.ofNat 1058534370340, Int.ofNat 999777377631, Int.negSucc 587884802188, Int.ofNat 45782919459, Int.negSucc 107806224586, Int.ofNat 85675123050,
    Int.ofNat 41534117222, Int.negSucc 23614075340, Int.negSucc 17270709168, Int.ofNat 3996340002, Int.ofNat 4715056225, Int.negSucc 137140331, Int.negSucc 914963567, Int.negSucc 108645227,
    Int.ofNat 156648692, Int.ofNat 47306961, Int.negSucc 24754823, Int.negSucc 18369674, Int.negSucc 5331072, Int.ofNat 121003, Int.ofNat 5941006, Int.ofNat 7117857,
    Int.ofNat 220875, Int.negSucc 5882299, Int.negSucc 3466606, Int.ofNat 2600234, Int.ofNat 3696355, Int.negSucc 632189, Int.negSucc 2712533, Int.negSucc 67044,
    Int.ofNat 1751289, Int.ofNat 145307, Int.negSucc 1152387, Int.ofNat 106445, Int.ofNat 608128, Int.negSucc 199413, Int.negSucc 280135, Int.ofNat 241634,
    Int.ofNat 1066, Int.negSucc 113872, Int.ofNat 123601, Int.negSucc 128285, Int.ofNat 105794, Int.negSucc 63657, Int.ofNat 47963, Int.negSucc 43980
],
  [
    Int.ofNat 93315030688189, Int.negSucc 2089809318269, Int.negSucc 178721886711810, Int.ofNat 20585983195136, Int.ofNat 140368182536477, Int.negSucc 46352988437389, Int.negSucc 74018138950592, Int.ofNat 48824105544998,
    Int.ofNat 16590948338401, Int.negSucc 26754911068675, Int.ofNat 6015063448976, Int.ofNat 4930694389630, Int.negSucc 3088356115765, Int.ofNat 659011518016, Int.negSucc 596803383645, Int.ofNat 234789271267,
    Int.ofNat 190942776886, Int.negSucc 36924096438, Int.negSucc 67405010908, Int.negSucc 1531317051, Int.ofNat 14504815459, Int.ofNat 2376281586, Int.negSucc 1929112407, Int.negSucc 534094838,
    Int.ofNat 240443385, Int.ofNat 159601998, Int.ofNat 2644756, Int.negSucc 64562476, Int.negSucc 67724806, Int.negSucc 25640601, Int.ofNat 30474721, Int.ofNat 50338310,
    Int.ofNat 14708023, Int.negSucc 30459288, Int.negSucc 29151025, Int.ofNat 7745842, Int.ofNat 24869592, Int.ofNat 2895858, Int.negSucc 16606065, Int.negSucc 4859851,
    Int.ofNat 10344617, Int.ofNat 3514912, Int.negSucc 6843273, Int.negSucc 1013741, Int.ofNat 4089836, Int.negSucc 557384, Int.negSucc 1976483, Int.ofNat 1044256,
    Int.ofNat 556903, Int.negSucc 787448, Int.ofNat 158310, Int.ofNat 234753, Int.negSucc 68962, Int.negSucc 244931, Int.ofNat 124117, Int.ofNat 349117
]
]

private def cd_LHA_l2a_c3_fst_p4 : List (List Int) := [
  [
    Int.ofNat 24300749037041, Int.negSucc 536068328174, Int.negSucc 46954106051989, Int.ofNat 5674988474988, Int.ofNat 37582918982783, Int.negSucc 13174054173864, Int.negSucc 19902319837150, Int.ofNat 13773027113269,
    Int.ofNat 4209900602185, Int.negSucc 7066013534769, Int.ofNat 1608914576588, Int.ofNat 991640909371, Int.negSucc 715170824039, Int.ofNat 369544084815, Int.negSucc 158990922247, Int.negSucc 63656729061,
    Int.ofNat 34556411596, Int.ofNat 43702566106, Int.negSucc 5920630427, Int.negSucc 16454186982, Int.negSucc 1069367771, Int.ofNat 4023475205, Int.ofNat 788070233, Int.negSucc 668884114,
    Int.negSucc 168615857, Int.ofNat 117639046, Int.ofNat 37520868, Int.negSucc 22987932, Int.negSucc 23314003, Int.negSucc 13498172, Int.ofNat 3007144, Int.ofNat 16655911,
    Int.ofNat 10907214, Int.negSucc 6867031, Int.negSucc 12330086, Int.negSucc 710039, Int.ofNat 8579356, Int.ofNat 3370880, Int.negSucc 5187143, Int.negSucc 3056340,
    Int.ofNat 3063564, Int.ofNat 1996179, Int.negSucc 1991146, Int.negSucc 928384, Int.ofNat 1394442, Int.ofNat 48641, Int.negSucc 693495, Int.ofNat 178677,
    Int.ofNat 338671, Int.negSucc 317146, Int.ofNat 21957, Int.ofNat 164708, Int.negSucc 110241, Int.negSucc 25854, Int.negSucc 24166, Int.ofNat 225227
],
  [
    Int.negSucc 100875674267918, Int.ofNat 2242877407964, Int.ofNat 192912064754064, Int.negSucc 21991843153601, Int.negSucc 150991592078037, Int.ofNat 49270528802903, Int.ofNat 79556633013992, Int.negSucc 51979085746176,
    Int.negSucc 18038202534265, Int.ofNat 28852697117630, Int.negSucc 6453760050002, Int.negSucc 5547070397750, Int.ofNat 3393913359680, Int.negSucc 579885737075, Int.ofNat 653743334389, Int.negSucc 330701185779,
    Int.negSucc 224853030517, Int.ofNat 68136102739, Int.ofNat 84858410215, Int.negSucc 4423610720, Int.negSucc 20449556405, Int.negSucc 2261587014, Int.ofNat 3373087519, Int.ofNat 817776362,
    Int.negSucc 525943137, Int.negSucc 254761911, Int.ofNat 58861549, Int.ofNat 91198945, Int.ofNat 55982256, Int.ofNat 16973926, Int.negSucc 32745028, Int.negSucc 50379648,
    Int.negSucc 11465137, Int.ofNat 33789494, Int.ofNat 28150237, Int.negSucc 10849946, Int.negSucc 25438347, Int.negSucc 795333, Int.ofNat 17490379, Int.ofNat 3605625,
    Int.negSucc 11005902, Int.negSucc 2812070, Int.ofNat 7257903, Int.ofNat 515762, Int.negSucc 4181973, Int.ofNat 815295, Int.ofNat 1987360, Int.negSucc 1247884,
    Int.negSucc 391629, Int.ofNat 809743, Int.negSucc 422569, Int.ofNat 169651, Int.negSucc 198340, Int.ofNat 285403, Int.negSucc 189928, Int.negSucc 93899
],
  [
    Int.negSucc 68679522009755, Int.ofNat 1545453570310, Int.ofNat 132036723656144, Int.negSucc 15569909221280, Int.negSucc 104560633397006, Int.ofNat 35501710678683, Int.ofNat 55228148613357, Int.negSucc 37252661008077,
    Int.negSucc 12051844731223, Int.ofNat 19813174053516, Int.negSucc 4489854050782, Int.negSucc 3274688888287, Int.ofNat 2166146511084, Int.negSucc 712987030614, Int.ofNat 440911570714, Int.negSucc 34544496383,
    Int.negSucc 120396035561, Int.negSucc 27897394165, Int.ofNat 34681636591, Int.ofNat 15610689771, Int.negSucc 4513928981, Int.negSucc 3968489784, Int.negSucc 237909087, Int.ofNat 487999517,
    Int.ofNat 148088210, Int.negSucc 88934228, Int.negSucc 72083247, Int.ofNat 31922530, Int.ofNat 68310279, Int.ofNat 32364465, Int.negSucc 20240404, Int.negSucc 42736465,
    Int.negSucc 18455020, Int.ofNat 21174487, Int.ofNat 26945352, Int.negSucc 2059858, Int.negSucc 20704162, Int.negSucc 5612805, Int.ofNat 13091326, Int.ofNat 6001817,
    Int.negSucc 7960938, Int.negSucc 4052266, Int.ofNat 5276977, Int.ofNat 1620444, Int.negSucc 3402110, Int.ofNat 117392, Int.ofNat 1682325, Int.negSucc 611253,
    Int.negSucc 702327, Int.ofNat 672490, Int.ofNat 131621, Int.negSucc 633794, Int.ofNat 380989, Int.ofNat 112752, Int.negSucc 15546, Int.negSucc 542032
],
  [
    Int.ofNat 92585523535178, Int.negSucc 2083842061469, Int.negSucc 176789073556960, Int.ofNat 19992924358705, Int.ofNat 137974703509054, Int.negSucc 44539197283103, Int.negSucc 72689466500790, Int.ofNat 47079600872393,
    Int.ofNat 16623936450404, Int.negSucc 26410744182354, Int.ofNat 5923142963921, Int.ofNat 5247404949977, Int.negSucc 3196334737965, Int.ofNat 415762189243, Int.negSucc 567875443818, Int.ofNat 382179251913,
    Int.ofNat 195311100943, Int.negSucc 99122423054, Int.negSucc 75165169923, Int.ofNat 16594105753, Int.ofNat 18232138794, Int.negSucc 1200555089, Int.negSucc 2947550811, Int.negSucc 60680048,
    Int.ofNat 425421091, Int.ofNat 107242615, Int.negSucc 37862900, Int.negSucc 65785407, Int.negSucc 55593452, Int.negSucc 14545791, Int.ofNat 33678966, Int.ofNat 44674870,
    Int.ofNat 7008085, Int.negSucc 31177094, Int.negSucc 23599874, Int.ofNat 10943246, Int.ofNat 22313995, Int.negSucc 317748, Int.negSucc 15547918, Int.negSucc 2626544,
    Int.ofNat 9895393, Int.ofNat 2139043, Int.negSucc 6539299, Int.negSucc 194472, Int.ofNat 3667924, Int.negSucc 802346, Int.negSucc 1750242, Int.ofNat 1167264,
    Int.ofNat 298385, Int.negSucc 679202, Int.ofNat 311109, Int.negSucc 106624, Int.ofNat 236801, Int.negSucc 378700, Int.ofNat 180529, Int.ofNat 251774
],
  [
    Int.ofNat 78919313240658, Int.negSucc 1761524483440, Int.negSucc 151647379933376, Int.ofNat 17845972903596, Int.ofNat 119870706157026, Int.negSucc 40579224400752, Int.negSucc 63220509215033, Int.ofNat 42549353559918,
    Int.ofNat 13854085259090, Int.negSucc 22760909896751, Int.ofNat 5119365726449, Int.ofNat 3868399311772, Int.negSucc 2471035222120, Int.ofNat 754224360190, Int.negSucc 548917297655, Int.ofNat 77394820135,
    Int.ofNat 171372851398, Int.ofNat 17125721911, Int.negSucc 56881336001, Int.negSucc 13983759972, Int.ofNat 11427572532, Int.ofNat 3945945304, Int.negSucc 1382017762, Int.negSucc 528473223,
    Int.ofNat 149565432, Int.ofNat 103984600, Int.ofNat 36597314, Int.negSucc 37302451, Int.negSucc 75161348, Int.negSucc 35146630, Int.ofNat 26697032, Int.ofNat 48490343,
    Int.ofNat 17461089, Int.negSucc 25367597, Int.negSucc 28597128, Int.ofNat 3784041, Int.ofNat 22773180, Int.ofNat 5235228, Int.negSucc 14651893, Int.negSucc 6049237,
    Int.ofNat 8943400, Int.ofNat 4191535, Int.negSucc 5993358, Int.negSucc 1565197, Int.ofNat 3776124, Int.negSucc 231215, Int.negSucc 1844973, Int.ofNat 741222,
    Int.ofNat 721327, Int.negSucc 702718, Int.negSucc 200426, Int.ofNat 813292, Int.negSucc 595369, Int.ofNat 20897, Int.ofNat 68385, Int.ofNat 317248
],
  [
    Int.negSucc 74103594963041, Int.ofNat 1692339851898, Int.ofNat 141331693711945, Int.negSucc 15923339485646, Int.negSucc 110023131199691, Int.ofNat 35267172595615, Int.ofNat 57916125236078, Int.negSucc 37300743405669,
    Int.negSucc 13318788507837, Int.ofNat 21101897568064, Int.negSucc 4737408681266, Int.negSucc 4317706932395, Int.ofNat 2595016774567, Int.negSucc 238393915385, Int.ofNat 450195357942, Int.negSucc 372145516824,
    Int.negSucc 160520248129, Int.ofNat 112580829785, Int.ofNat 63938164687, Int.negSucc 25889289548, Int.negSucc 16230274722, Int.ofNat 4687539855, Int.ofNat 2773835651, Int.negSucc 841030401,
    Int.negSucc 380325765, Int.ofNat 94075703, Int.ofNat 13858274, Int.ofNat 21604004, Int.ofNat 56549728, Int.ofNat 15375489, Int.negSucc 33644681, Int.negSucc 36056142,
    Int.negSucc 1575912, Int.ofNat 25447161, Int.ofNat 16662083, Int.negSucc 9444569, Int.negSucc 16826911, Int.ofNat 926022, Int.ofNat 11877996, Int.ofNat 1695013,
    Int.negSucc 7645886, Int.negSucc 1468774, Int.ofNat 5133721, Int.negSucc 26679, Int.negSucc 2794108, Int.ofNat 648620, Int.ofNat 1342246, Int.negSucc 916982,
    Int.negSucc 232282, Int.ofNat 445067, Int.ofNat 22253, Int.negSucc 289769, Int.ofNat 45715, Int.ofNat 290098, Int.negSucc 158422, Int.negSucc 296498
],
  [
    Int.negSucc 61028843094787, Int.ofNat 1321827854894, Int.ofNat 117358419890696, Int.negSucc 13835044611216, Int.negSucc 92805925258913, Int.ofNat 31538274546703, Int.ofNat 48886297730833, Int.negSucc 33011818928856,
    Int.negSucc 10702916189466, Int.ofNat 17632764208626, Int.negSucc 3917692313841, Int.negSucc 2988927376922, Int.ofNat 1851567736981, Int.negSucc 606348107543, Int.ofNat 477357520857, Int.negSucc 34952733595,
    Int.negSucc 165910620220, Int.negSucc 29991748507, Int.ofNat 59512940448, Int.ofNat 18982867567, Int.negSucc 14262423082, Int.negSucc 6056740323, Int.ofNat 2526718364, Int.ofNat 1247616645,
    Int.negSucc 436709059, Int.negSucc 258555749, Int.ofNat 39408789, Int.ofNat 59705379, Int.ofNat 42869994, Int.ofNat 21470247, Int.negSucc 17977964, Int.negSucc 36623165,
    Int.negSucc 13332715, Int.ofNat 20294815, Int.ofNat 21707303, Int.negSucc 3798658, Int.negSucc 17509698, Int.negSucc 3391479, Int.ofNat 11456630, Int.ofNat 4158981,
    Int.negSucc 6958181, Int.negSucc 2979242, Int.ofNat 4657692, Int.ofNat 1068148, Int.negSucc 2915001, Int.ofNat 276535, Int.ofNat 1388123, Int.negSucc 631220,
    Int.negSucc 472355, Int.ofNat 561830, Int.negSucc 49284, Int.negSucc 368665, Int.ofNat 417994, Int.negSucc 177900, Int.negSucc 95552, Int.ofNat 192812
],
  [
    Int.ofNat 49193981527101, Int.negSucc 1110466425157, Int.negSucc 93722270841707, Int.ofNat 10508597593817, Int.ofNat 72693483180990, Int.negSucc 23130436436420, Int.negSucc 38163191950758, Int.ofNat 24439295202643,
    Int.ofNat 8852008238591, Int.negSucc 13996482044282, Int.ofNat 3102441659535, Int.ofNat 2991319297153, Int.negSucc 1709551737174, Int.ofNat 79301871840, Int.negSucc 341672428002, Int.ofNat 293812418655,
    Int.ofNat 141088892521, Int.negSucc 93788849972, Int.negSucc 60477309615, Int.ofNat 22514465250, Int.ofNat 17418130922, Int.negSucc 4070948397, Int.negSucc 3602789816, Int.ofNat 660108348,
    Int.ofNat 589785455, Int.negSucc 73400865, Int.negSucc 56865012, Int.negSucc 13025159, Int.negSucc 34596820, Int.negSucc 8077408, Int.ofNat 26400142, Int.ofNat 23191522,
    Int.negSucc 3263187, Int.negSucc 18018049, Int.negSucc 8347363, Int.ofNat 7855380, Int.ofNat 9996439, Int.negSucc 1988463, Int.negSucc 7422499, Int.negSucc 171364,
    Int.ofNat 4838105, Int.ofNat 447038, Int.negSucc 3322914, Int.ofNat 355412, Int.ofNat 1698858, Int.negSucc 536439, Int.negSucc 791174, Int.ofNat 650869,
    Int.ofNat 59186, Int.negSucc 214335, Int.negSucc 79373, Int.ofNat 296240, Int.negSucc 201008, Int.negSucc 39544, Int.ofNat 159622, Int.negSucc 114998
]
]

private def cd_LHA_l2a_c3_fst_p5 : List (List Int) := [
  [
    Int.ofNat 40868692761030, Int.negSucc 860528633919, Int.negSucc 78728511343461, Int.ofNat 9330432659230, Int.ofNat 62466987988107, Int.negSucc 21429671664790, Int.negSucc 32927649023379, Int.ofNat 22406026725176,
    Int.ofNat 7154408024427, Int.negSucc 11840833912169, Int.ofNat 2618673297764, Int.ofNat 1915450592390, Int.negSucc 1201953212517, Int.ofNat 478485593376, Int.negSucc 332768948320, Int.negSucc 28877857872,
    Int.ofNat 114337343969, Int.ofNat 46981647542, Int.negSucc 40029119336, Int.negSucc 23192562684, Int.ofNat 9381509357, Int.ofNat 7245043871, Int.negSucc 1664165027, Int.negSucc 1615413624,
    Int.ofNat 322549266, Int.ofNat 331998336, Int.negSucc 50013041, Int.negSucc 67309028, Int.negSucc 17604574, Int.negSucc 10831540, Int.ofNat 6853566, Int.ofNat 24209063,
    Int.ofNat 11781714, Int.negSucc 13363451, Int.negSucc 16065443, Int.ofNat 2195122, Int.ofNat 12449889, Int.ofNat 2649431, Int.negSucc 8099173, Int.negSucc 2994708,
    Int.ofNat 4862072, Int.ofNat 2129601, Int.negSucc 3195679, Int.negSucc 824130, Int.ofNat 2053708, Int.negSucc 196298, Int.negSucc 965361, Int.ofNat 444153,
    Int.ofNat 307612, Int.negSucc 449290, Int.ofNat 258132, Int.negSucc 58981, Int.negSucc 111544, Int.ofNat 141605, Int.ofNat 61640, Int.negSucc 275764
],
  [
    Int.negSucc 29817006518715, Int.ofNat 639063343238, Int.ofNat 56803351307965, Int.negSucc 6343598869880, Int.negSucc 43945625100867, Int.ofNat 13946636134150, Int.ofNat 22991523796294, Int.negSucc 14697771495589,
    Int.negSucc 5373534599660, Int.ofNat 8493483788343, Int.negSucc 1833456394590, Int.negSucc 1873714892945, Int.ofNat 997683433691, Int.negSucc 25374550991, Int.ofNat 257425865510, Int.negSucc 183466687864,
    Int.negSucc 121042655292, Int.ofNat 54029619920, Int.ofNat 54162638917, Int.negSucc 10193087856, Int.negSucc 16843985085, Int.ofNat 673535775, Int.ofNat 3867012262, Int.ofNat 188258378,
    Int.negSucc 711543612, Int.negSucc 87331393, Int.ofNat 103126692, Int.ofNat 31777126, Int.ofNat 7319168, Int.negSucc 1035966, Int.negSucc 15269405, Int.negSucc 12733780,
    Int.ofNat 3874227, Int.ofNat 11823435, Int.ofNat 3584806, Int.negSucc 6130483, Int.negSucc 5474664, Int.ofNat 2345577, Int.ofNat 4398304, Int.negSucc 735203,
    Int.negSucc 2872318, Int.ofNat 185169, Int.ofNat 1988620, Int.negSucc 482995, Int.negSucc 952085, Int.ofNat 450063, Int.ofNat 405572, Int.negSucc 461851,
    Int.ofNat 77055, Int.ofNat 114526, Int.negSucc 107536, Int.ofNat 25282, Int.ofNat 107256, Int.negSucc 130533, Int.negSucc 149068, Int.ofNat 500690
],
  [
    Int.negSucc 28024163134783, Int.ofNat 602500257487, Int.ofNat 54089884499772, Int.negSucc 6472829001767, Int.negSucc 43168691577410, Int.ofNat 14992101087172, Int.ofNat 22837870690597, Int.negSucc 15688121057713,
    Int.negSucc 4886526258419, Int.ofNat 8135514098630, Int.negSucc 1833137218779, Int.negSucc 1197996966932, Int.ofNat 828752546535, Int.negSucc 399882013915, Int.ofNat 194922635528, Int.ofNat 61800114688,
    Int.negSucc 50470585176, Int.negSucc 48766936826, Int.ofNat 12634546777, Int.ofNat 20215816669, Int.negSucc 941634767, Int.negSucc 5606477430, Int.negSucc 318073381, Int.ofNat 1128004657,
    Int.ofNat 61781708, Int.negSucc 220597977, Int.negSucc 9206711, Int.ofNat 43663117, Int.ofNat 16674745, Int.ofNat 10399305, Int.negSucc 1882918, Int.negSucc 17640686,
    Int.negSucc 11704288, Int.ofNat 8234117, Int.ofNat 13375899, Int.negSucc 47398, Int.negSucc 9554774, Int.negSucc 3099524, Int.ofNat 5937071, Int.ofNat 2949198,
    Int.negSucc 3524369, Int.negSucc 1964355, Int.ofNat 2268397, Int.ofNat 880629, Int.negSucc 1548853, Int.ofNat 30498, Int.ofNat 752521, Int.negSucc 258488,
    Int.negSucc 306630, Int.ofNat 370712, Int.negSucc 187543, Int.ofNat 57072, Int.negSucc 12255, Int.ofNat 14910, Int.ofNat 4673, Int.negSucc 81030
],
  [
    Int.ofNat 22374868093486, Int.negSucc 464113274936, Int.negSucc 42771372965363, Int.ofNat 4847477905437, Int.ofNat 33328190175304, Int.negSucc 10820711856916, Int.negSucc 17466915544853, Int.ofNat 11372798862387,
    Int.ofNat 4007996599888, Int.negSucc 6407981242210, Int.ofNat 1380485703017, Int.ofNat 1308066962701, Int.negSucc 713353988186, Int.ofNat 93586933367, Int.negSucc 200221710335, Int.ofNat 86839261891,
    Int.ofNat 89496248068, Int.negSucc 16148778788, Int.negSucc 38500497425, Int.negSucc 1097127017, Int.ofNat 11628258077, Int.ofNat 1917480120, Int.negSucc 2642941187, Int.negSucc 685139810,
    Int.ofNat 507737445, Int.ofNat 171312043, Int.negSucc 84554257, Int.negSucc 41002916, Int.ofNat 166468, Int.ofNat 1809034, Int.ofNat 7535168, Int.ofNat 9914594,
    Int.negSucc 42299, Int.negSucc 8547216, Int.negSucc 4377057, Int.ofNat 3943781, Int.ofNat 4883165, Int.negSucc 1108540, Int.negSucc 3694939, Int.ofNat 134607,
    Int.ofNat 2337088, Int.ofNat 116147, Int.negSucc 1571113, Int.ofNat 189745, Int.ofNat 828015, Int.negSucc 312557, Int.negSucc 354935, Int.ofNat 344267,
    Int.negSucc 31561, Int.negSucc 148215, Int.ofNat 213236, Int.negSucc 188063, Int.ofNat 10690, Int.ofNat 112422, Int.ofNat 100522, Int.negSucc 433707
],
  [
    Int.ofNat 16860203909107, Int.negSucc 385196026756, Int.negSucc 32605226490739, Int.ofNat 3959235886460, Int.ofNat 26204590090469, Int.negSucc 9234928363597, Int.negSucc 13930575888055, Int.ofNat 9676435741845,
    Int.ofNat 2917483322180, Int.negSucc 4902198382571, Int.ofNat 1142119586634, Int.ofNat 634934650105, Int.negSucc 512301920824, Int.ofNat 285733422454, Int.negSucc 82583441916, Int.negSucc 59363984688,
    Int.ofNat 3255551674, Int.ofNat 35204789383, Int.ofNat 6374324448, Int.negSucc 12089088074, Int.negSucc 4551447556, Int.ofNat 2607827584, Int.ofNat 1560811880, Int.negSucc 341212550,
    Int.negSucc 319464701, Int.ofNat 50805195, Int.ofNat 59236220, Int.negSucc 10288533, Int.negSucc 20519159, Int.negSucc 11461829, Int.ofNat 945276, Int.ofNat 12076729,
    Int.ofNat 9410337, Int.negSucc 4165105, Int.negSucc 9779888, Int.negSucc 1336721, Int.ofNat 6467966, Int.ofNat 3053332, Int.negSucc 3768810, Int.negSucc 2629109,
    Int.ofNat 2216423, Int.ofNat 1662569, Int.negSucc 1413449, Int.negSucc 816153, Int.ofNat 1034950, Int.ofNat 98272, Int.negSucc 531100, Int.ofNat 94192,
    Int.ofNat 292690, Int.negSucc 250063, Int.negSucc 789, Int.ofNat 127147, Int.negSucc 18393, Int.negSucc 111187, Int.negSucc 47845, Int.ofNat 371105
],
  [
    Int.negSucc 20913556147850, Int.ofNat 450555009792, Int.ofNat 40141989573440, Int.negSucc 4662730853584, Int.negSucc 31636991488978, Int.ofNat 10586536043909, Int.ofNat 16674906728433, Int.negSucc 11119059486396,
    Int.negSucc 3703410034892, Int.ofNat 6020365269714, Int.negSucc 1337851892960, Int.negSucc 1064194958223, Int.ofNat 659217185521, Int.negSucc 184624197065, Int.ofNat 153015604770, Int.negSucc 24898970930,
    Int.negSucc 52584811238, Int.negSucc 6310352884, Int.ofNat 19036210040, Int.ofNat 6146693405, Int.negSucc 4516677178, Int.negSucc 2337477779, Int.ofNat 776738251, Int.ofNat 568364362,
    Int.negSucc 140707873, Int.negSucc 126766609, Int.ofNat 21840565, Int.ofNat 29611346, Int.ofNat 8859984, Int.ofNat 3885327, Int.negSucc 4642526, Int.negSucc 11247233,
    Int.negSucc 4351722, Int.ofNat 6908889, Int.ofNat 7078941, Int.negSucc 1718238, Int.negSucc 5849166, Int.negSucc 730474, Int.ofNat 3910814, Int.ofNat 1114253,
    Int.negSucc 2399221, Int.negSucc 820376, Int.ofNat 1572275, Int.ofNat 257902, Int.negSucc 960976, Int.ofNat 141363, Int.ofNat 452298, Int.negSucc 248310,
    Int.negSucc 112645, Int.ofNat 204857, Int.negSucc 138670, Int.ofNat 75679, Int.negSucc 20559, Int.negSucc 3104, Int.negSucc 36050, Int.ofNat 74512
],
  [
    Int.negSucc 3742449635875, Int.ofNat 100896795043, Int.ofNat 7319769787561, Int.negSucc 955653189239, Int.negSucc 6072457152463, Int.ofNat 2304859028710, Int.ofNat 3279225821915, Int.negSucc 2412351828781,
    Int.negSucc 619992502456, Int.ofNat 1103130966889, Int.negSucc 284379113075, Int.negSucc 55417213063, Int.ofNat 113922117795, Int.negSucc 111928463387, Int.negSucc 4305023317, Int.ofNat 39222385509,
    Int.ofNat 18732853803, Int.negSucc 16271029399, Int.negSucc 11819251290, Int.ofNat 3864964654, Int.ofNat 4877658157, Int.negSucc 273470404, Int.negSucc 1381884131, Int.negSucc 133894438,
    Int.ofNat 282782613, Int.ofNat 43947431, Int.negSucc 53999731, Int.negSucc 9318303, Int.ofNat 12872997, Int.ofNat 7032920, Int.ofNat 123067, Int.negSucc 4099076,
    Int.negSucc 4280001, Int.ofNat 303601, Int.ofNat 3762659, Int.ofNat 1490530, Int.negSucc 2106988, Int.negSucc 1742551, Int.ofNat 1038787, Int.ofNat 1342633,
    Int.negSucc 584442, Int.negSucc 804194, Int.ofNat 365613, Int.ofNat 440656, Int.negSucc 329767, Int.negSucc 122066, Int.ofNat 188008, Int.ofNat 31973,
    Int.negSucc 159665, Int.ofNat 81245, Int.ofNat 93473, Int.negSucc 169605, Int.ofNat 46450, Int.ofNat 86467, Int.ofNat 46387, Int.negSucc 316675
],
  [
    Int.ofNat 16422517737915, Int.negSucc 370683873280, Int.negSucc 31597310887101, Int.ofNat 3733738455382, Int.ofNat 25086520277970, Int.negSucc 8552172098625, Int.negSucc 13276691828420, Int.ofNat 8982555861283,
    Int.ofNat 2882257817566, Int.negSucc 4740390464458, Int.ofNat 1082665908361, Int.ofNat 752457847079, Int.negSucc 521057509237, Int.ofNat 191211196197, Int.negSucc 95272483113, Int.negSucc 4715568547,
    Int.ofNat 20550180535, Int.ofNat 12461126584, Int.negSucc 3980249184, Int.negSucc 5625177300, Int.negSucc 511759658, Int.ofNat 1409400016, Int.ofNat 476655529, Int.negSucc 206409525,
    Int.negSucc 112615189, Int.ofNat 38247316, Int.ofNat 25875333, Int.negSucc 10689768, Int.negSucc 15681673, Int.negSucc 7640471, Int.ofNat 3397050, Int.ofNat 10236529,
    Int.ofNat 5579204, Int.negSucc 4782431, Int.negSucc 7136860, Int.ofNat 144519, Int.ofNat 5255519, Int.ofNat 1641380, Int.negSucc 3264434, Int.negSucc 1638277,
    Int.ofNat 1973661, Int.ofNat 1079704, Int.negSucc 1284181, Int.negSucc 461884, Int.ofNat 852518, Int.negSucc 9049, Int.negSucc 425406, Int.ofNat 141105,
    Int.ofNat 184334, Int.negSucc 185732, Int.ofNat 10966, Int.ofNat 86383, Int.negSucc 23469, Int.negSucc 66956, Int.negSucc 8732, Int.ofNat 191403
]
]

private def cd_LHA_l2a_c3_fst_p6 : List (List Int) := [
  [
    Int.negSucc 7841262226256, Int.ofNat 168928138011, Int.ofNat 15027408808141, Int.negSucc 1730037814769, Int.negSucc 11802421394468, Int.ofNat 3905935301865, Int.ofNat 6215051709187, Int.negSucc 4107682490108,
    Int.negSucc 1394990587705, Int.ofNat 2251794407001, Int.negSucc 498621627416, Int.negSucc 416222829415, Int.ofNat 251748137088, Int.negSucc 57827597169, Int.ofNat 57761437809, Int.negSucc 16395292525,
    Int.negSucc 20990233413, Int.ofNat 575002872, Int.ofNat 8000046435, Int.ofNat 1457545090, Int.negSucc 2041022292, Int.negSucc 712462795, Int.ofNat 383943814, Int.ofNat 192167217,
    Int.negSucc 70088338, Int.negSucc 45239641, Int.ofNat 11164937, Int.ofNat 11122142, Int.ofNat 2797023, Int.ofNat 981937, Int.negSucc 1995427, Int.negSucc 3995778,
    Int.negSucc 1213750, Int.ofNat 2660795, Int.ofNat 2370456, Int.negSucc 815450, Int.negSucc 2068124, Int.negSucc 111647, Int.ofNat 1417124, Int.ofNat 305902,
    Int.negSucc 878385, Int.negSucc 240641, Int.ofNat 577453, Int.ofNat 55798, Int.negSucc 340831, Int.ofNat 65625, Int.ofNat 158585, Int.negSucc 99324,
    Int.negSucc 29759, Int.ofNat 70471, Int.negSucc 55782, Int.ofNat 37939, Int.negSucc 13967, Int.negSucc 719, Int.negSucc 17341, Int.ofNat 40994
],
  [
    Int.negSucc 4509232799044, Int.ofNat 108010011751, Int.ofNat 8708490879135, Int.negSucc 1056322643363, Int.negSucc 6988761310848, Int.ofNat 2449870009711, Int.ofNat 3718324285765, Int.negSucc 2571155038758,
    Int.negSucc 779950757548, Int.ofNat 1307672160742, Int.negSucc 309396688444, Int.negSucc 173184589077, Int.ofNat 142871414502, Int.negSucc 71279162442, Int.ofNat 17523635725, Int.ofNat 11280414873,
    Int.ofNat 1829053269, Int.negSucc 6577841148, Int.negSucc 2912154695, Int.ofNat 1926346009, Int.ofNat 1630495169, Int.negSucc 236434469, Int.negSucc 530180525, Int.negSucc 34313309,
    Int.ofNat 113138284, Int.ofNat 13114852, Int.negSucc 23340503, Int.negSucc 2004280, Int.ofNat 7761052, Int.ofNat 3950293, Int.negSucc 881741, Int.negSucc 3394411,
    Int.negSucc 2363889, Int.ofNat 1075215, Int.ofNat 2573220, Int.ofNat 430461, Int.negSucc 1701148, Int.negSucc 870904, Int.ofNat 971675, Int.ofNat 749951,
    Int.negSucc 575794, Int.negSucc 468928, Int.ofNat 372670, Int.ofNat 229165, Int.negSucc 272963, Int.negSucc 37600, Int.ofNat 144271, Int.negSucc 17297,
    Int.negSucc 88586, Int.ofNat 60096, Int.ofNat 37897, Int.negSucc 85839, Int.ofNat 28133, Int.ofNat 41160, Int.ofNat 16331, Int.negSucc 144830
],
  [
    Int.ofNat 8171359050331, Int.negSucc 186085716248, Int.negSucc 15714366269194, Int.ofNat 1854108910137, Int.ofNat 12466490533283, Int.negSucc 4238782969343, Int.negSucc 6597812643235, Int.ofNat 4454295269719,
    Int.ofNat 1435020386242, Int.negSucc 2356699797653, Int.ofNat 539525609103, Int.ofNat 378229111185, Int.negSucc 261903433579, Int.ofNat 91647457210, Int.negSucc 45973261422, Int.ofNat 284114740,
    Int.ofNat 9543295558, Int.ofNat 4799564127, Int.negSucc 1721845978, Int.negSucc 2233694729, Int.negSucc 334866396, Int.ofNat 523113853, Int.ofNat 259406761, Int.negSucc 57910403,
    Int.negSucc 62377041, Int.ofNat 9844221, Int.ofNat 14874400, Int.negSucc 3749155, Int.negSucc 8471875, Int.negSucc 4019882, Int.ofNat 1939210, Int.ofNat 5113251,
    Int.ofNat 2659148, Int.negSucc 2378124, Int.negSucc 3492108, Int.ofNat 74906, Int.ofNat 2585708, Int.ofNat 809007, Int.negSucc 1604497, Int.negSucc 812944,
    Int.ofNat 973051, Int.ofNat 534687, Int.negSucc 635302, Int.negSucc 226957, Int.ofNat 419846, Int.negSucc 2756, Int.negSucc 210665, Int.ofNat 68579,
    Int.ofNat 93158, Int.negSucc 89160, Int.negSucc 6441, Int.ofNat 58678, Int.negSucc 18450, Int.negSucc 37101, Int.negSucc 4900, Int.ofNat 108162
],
  [
    Int.negSucc 4763849890725, Int.ofNat 106506299145, Int.ofNat 9145914957291, Int.negSucc 1067184175575, Int.negSucc 7222706421629, Int.ofNat 2425119424337, Int.ofNat 3814910966697, Int.negSucc 2550071816619,
    Int.negSucc 841560472913, Int.ofNat 1370851670684, Int.negSucc 309979952886, Int.negSucc 235017786066, Int.ofNat 153668887011, Int.negSucc 44874304605, Int.ofNat 29733115130, Int.negSucc 4947786550,
    Int.negSucc 8288162723, Int.negSucc 1118056128, Int.ofNat 2500435134, Int.ofNat 982050060, Int.negSucc 366941580, Int.negSucc 312710480, Int.negSucc 745825, Int.ofNat 57027498,
    Int.ofNat 5858930, Int.negSucc 12510213, Int.negSucc 2820862, Int.ofNat 3711924, Int.ofNat 3746804, Int.ofNat 1660998, Int.negSucc 1217321, Int.negSucc 2750389,
    Int.negSucc 1186315, Int.ofNat 1479632, Int.ofNat 1774582, Int.negSucc 232017, Int.negSucc 1396213, Int.negSucc 301524, Int.ofNat 899742, Int.ofNat 353403,
    Int.negSucc 551322, Int.negSucc 241969, Int.ofNat 361258, Int.ofNat 90574, Int.negSucc 227958, Int.ofNat 17124, Int.ofNat 111572, Int.negSucc 48111,
    Int.negSucc 39523, Int.ofNat 47483, Int.negSucc 9432, Int.negSucc 13397, Int.ofNat 3426, Int.ofNat 14046, Int.negSucc 2490, Int.negSucc 30455
],
  [
    Int.ofNat 482064802052, Int.negSucc 9426237199, Int.negSucc 915646992484, Int.ofNat 99092955246, Int.ofNat 701951637775, Int.negSucc 215829553766, Int.negSucc 365780726169, Int.ofNat 228021950614,
    Int.ofNat 88394836622, Int.negSucc 136757625616, Int.ofNat 28373838053, Int.ofNat 33101043689, Int.negSucc 16125309889, Int.negSucc 903705030, Int.negSucc 4944507434, Int.ofNat 3517338152,
    Int.ofNat 2622386016, Int.negSucc 926967671, Int.negSucc 1230030127, Int.ofNat 86442851, Int.ofNat 403702885, Int.ofNat 44105622, Int.negSucc 98099855, Int.negSucc 22843792,
    Int.ofNat 19397172, Int.ofNat 6078708, Int.negSucc 3596853, Int.negSucc 1441727, Int.ofNat 429509, Int.ofNat 288649, Int.ofNat 166941, Int.ofNat 125897,
    Int.negSucc 111457, Int.negSucc 210064, Int.negSucc 12030, Int.ofNat 146074, Int.ofNat 70126, Int.negSucc 80123, Int.negSucc 68696, Int.ofNat 42763,
    Int.ofNat 45832, Int.negSucc 20940, Int.negSucc 30752, Int.ofNat 17945, Int.ofNat 12284, Int.negSucc 11932, Int.negSucc 4006, Int.ofNat 10253,
    Int.negSucc 5720, Int.negSucc 2042, Int.ofNat 10176, Int.negSucc 13094, Int.ofNat 4954, Int.ofNat 3536, Int.ofNat 3742, Int.negSucc 18554
],
  [
    Int.ofNat 1578181978980, Int.negSucc 36573580814, Int.negSucc 3038260949569, Int.ofNat 361265724883, Int.ofNat 2417699345756, Int.negSucc 828866106175, Int.negSucc 1281433099448, Int.ofNat 870740409497,
    Int.ofNat 275963655555, Int.negSucc 455781753659, Int.ofNat 105402283926, Int.ofNat 69754922638, Int.negSucc 50537350316, Int.ofNat 19534713615, Int.negSucc 8047396938, Int.negSucc 911496196,
    Int.ofNat 1118907238, Int.ofNat 1224282394, Int.ofNat 56555830, Int.negSucc 461609866, Int.negSucc 209552773, Int.ofNat 83290596, Int.ofNat 88963037, Int.negSucc 1373091,
    Int.negSucc 20097200, Int.negSucc 615832, Int.ofNat 4498353, Int.negSucc 199521, Int.negSucc 1995815, Int.negSucc 968107, Int.ofNat 376856, Int.ofNat 1047821,
    Int.ofNat 593321, Int.negSucc 436288, Int.negSucc 734147, Int.negSucc 32210, Int.ofNat 524441, Int.ofNat 198050, Int.negSucc 316968, Int.negSucc 186915,
    Int.ofNat 191059, Int.ofNat 120491, Int.negSucc 124658, Int.negSucc 54008, Int.ofNat 84900, Int.ofNat 3503, Int.negSucc 43399, Int.ofNat 11058,
    Int.ofNat 21825, Int.negSucc 18027, Int.negSucc 5690, Int.ofNat 18094, Int.negSucc 6178, Int.negSucc 9283, Int.negSucc 2315, Int.ofNat 30051
],
  [
    Int.negSucc 1695155916272, Int.ofNat 38693628579, Int.ofNat 3258768151022, Int.negSucc 383859165169, Int.negSucc 2583270248373, Int.ofNat 876338915388, Int.ofNat 1366939102485, Int.negSucc 921148130411,
    Int.negSucc 297934523848, Int.ofNat 488618134054, Int.negSucc 111855158887, Int.negSucc 79285209228, Int.ofNat 54606755974, Int.negSucc 18412561208, Int.ofNat 9499935450, Int.negSucc 457538935,
    Int.negSucc 2004891932, Int.negSucc 811001506, Int.ofNat 381682600, Int.ofNat 400245207, Int.ofNat 58712950, Int.negSucc 92077134, Int.negSucc 51007720, Int.ofNat 8557657,
    Int.ofNat 12544227, Int.negSucc 1396672, Int.negSucc 3084551, Int.ofNat 678994, Int.ofNat 1782374, Int.ofNat 832780, Int.negSucc 428607, Int.negSucc 1055346,
    Int.negSucc 528970, Int.ofNat 496230, Int.ofNat 710527, Int.negSucc 21850, Int.negSucc 530094, Int.negSucc 161672, Int.ofNat 329852, Int.ofNat 164586,
    Int.negSucc 200501, Int.negSucc 108458, Int.ofNat 131159, Int.ofNat 45481, Int.negSucc 86153, Int.ofNat 903, Int.ofNat 43248, Int.negSucc 14332,
    Int.negSucc 18989, Int.ofNat 18044, Int.ofNat 2040, Int.negSucc 12998, Int.ofNat 4249, Int.ofNat 7795, Int.ofNat 895, Int.negSucc 22592
],
  [
    Int.ofNat 1093406526388, Int.negSucc 24825529594, Int.negSucc 2100743268634, Int.ofNat 246525371733, Int.ofNat 1662763751704, Int.negSucc 561659901497, Int.negSucc 879303468271, Int.ofNat 590539185489,
    Int.ofNat 192560049535, Int.negSucc 314915699008, Int.ofNat 71821489393, Int.ofNat 52245040953, Int.negSucc 35327976638, Int.ofNat 11216099857, Int.negSucc 6323092438, Int.ofNat 669330059,
    Int.ofNat 1483052725, Int.ofNat 388375184, Int.negSucc 351944262, Int.negSucc 230465439, Int.ofNat 2062130, Int.ofNat 58758753, Int.ofNat 22211001, Int.negSucc 6950632,
    Int.negSucc 5932728, Int.ofNat 1344740, Int.ofNat 1575623, Int.negSucc 542120, Int.negSucc 1064858, Int.negSucc 487280, Int.ofNat 283741, Int.ofNat 663383,
    Int.ofNat 313796, Int.negSucc 326796, Int.negSucc 438701, Int.ofNat 28016, Int.ofNat 333545, Int.ofNat 91635, Int.negSucc 210016, Int.negSucc 97222,
    Int.ofNat 128110, Int.ofNat 64763, Int.negSucc 83897, Int.negSucc 26224, Int.ofNat 54296, Int.negSucc 1721, Int.negSucc 27059, Int.ofNat 9840,
    Int.ofNat 11158, Int.negSucc 11295, Int.negSucc 378, Int.ofNat 6875, Int.negSucc 2164, Int.negSucc 4541, Int.negSucc 192, Int.ofNat 12301
]
]

def cd_LHA_l2a_c3_fst_M : List (List Int) := cd_LHA_l2a_c3_fst_p0 ++ cd_LHA_l2a_c3_fst_p1 ++ cd_LHA_l2a_c3_fst_p2 ++ cd_LHA_l2a_c3_fst_p3 ++ cd_LHA_l2a_c3_fst_p4 ++ cd_LHA_l2a_c3_fst_p5 ++ cd_LHA_l2a_c3_fst_p6
def cd_LHA_l2a_c3_fst : List (List Int) × Nat := (cd_LHA_l2a_c3_fst_M, 32734784604002)

private def cd_LHA_l2a_c3_snd_p0 : List (List Int) := [
  [
    Int.negSucc 10545525, Int.ofNat 18211721, Int.negSucc 21095046, Int.ofNat 20260745, Int.negSucc 20834209, Int.ofNat 23857360, Int.negSucc 19527657, Int.ofNat 27739269,
    Int.negSucc 16073061, Int.ofNat 29536219, Int.negSucc 9545110, Int.ofNat 25794634, Int.negSucc 66631, Int.ofNat 13198414, Int.ofNat 10331978, Int.negSucc 8255221,
    Int.ofNat 17836036, Int.negSucc 30946005, Int.ofNat 18775413, Int.negSucc 38841912, Int.ofNat 12255678, Int.negSucc 17882916, Int.ofNat 318154, Int.ofNat 22581506,
    Int.negSucc 14091364, Int.ofNat 42004878, Int.negSucc 23349495, Int.ofNat 10087388, Int.negSucc 9340238, Int.negSucc 33076568, Int.ofNat 27781367, Int.negSucc 19185994,
    Int.ofNat 26002062, Int.ofNat 20378691, Int.negSucc 36710981, Int.ofNat 12038149, Int.negSucc 16621603, Int.negSucc 7809211, Int.ofNat 52191505, Int.negSucc 17354261,
    Int.negSucc 42604860, Int.ofNat 26678583, Int.ofNat 18704319, Int.negSucc 19053216, Int.negSucc 4038247, Int.ofNat 8819105, Int.negSucc 445824, Int.negSucc 2887952,
    Int.ofNat 733456, Int.ofNat 674373, Int.negSucc 326087, Int.negSucc 100257, Int.ofNat 92982, Int.ofNat 1903, Int.negSucc 16942, Int.ofNat 3362
],
  [
    Int.ofNat 15049326, Int.negSucc 26478657, Int.ofNat 30090544, Int.negSucc 29361997, Int.ofNat 29677017, Int.negSucc 34397491, Int.ofNat 27745593, Int.negSucc 39759358,
    Int.ofNat 22731012, Int.negSucc 42050314, Int.ofNat 13331573, Int.negSucc 36371030, Int.negSucc 245916, Int.negSucc 18102423, Int.negSucc 15066193, Int.ofNat 12559921,
    Int.negSucc 25658271, Int.ofNat 44565303, Int.negSucc 26790924, Int.ofNat 55125311, Int.negSucc 17252606, Int.ofNat 24703252, Int.negSucc 101431, Int.negSucc 32736901,
    Int.ofNat 20283647, Int.negSucc 59532957, Int.ofNat 33082563, Int.negSucc 13712399, Int.ofNat 12990341, Int.ofNat 46980338, Int.negSucc 39456948, Int.ofNat 26792277,
    Int.negSucc 36830925, Int.negSucc 28639791, Int.ofNat 51990573, Int.negSucc 16901954, Int.ofNat 23940001, Int.ofNat 10331192, Int.negSucc 74428168, Int.ofNat 25620127,
    Int.ofNat 60564194, Int.negSucc 38643240, Int.negSucc 26439388, Int.ofNat 27456522, Int.ofNat 5593555, Int.negSucc 12672055, Int.ofNat 717551, Int.ofNat 4138675,
    Int.negSucc 1076291, Int.negSucc 962760, Int.ofNat 473708, Int.ofNat 141798, Int.negSucc 134509, Int.negSucc 2107, Int.ofNat 24437, Int.negSucc 4970
],
  [
    Int.negSucc 821580, Int.negSucc 10575029, Int.negSucc 1129654, Int.negSucc 13270830, Int.ofNat 447069, Int.negSucc 18275280, Int.ofNat 3153813, Int.negSucc 24483752,
    Int.ofNat 6948136, Int.negSucc 29595914, Int.ofNat 11398898, Int.negSucc 29984741, Int.ofNat 15243042, Int.negSucc 21784211, Int.ofNat 15937706, Int.negSucc 3925604,
    Int.ofNat 9955840, Int.ofNat 17825765, Int.negSucc 4634673, Int.ofNat 30222511, Int.negSucc 22539469, Int.ofNat 21201876, Int.negSucc 27499818, Int.negSucc 4456964,
    Int.negSucc 3890227, Int.negSucc 22188465, Int.ofNat 32506952, Int.negSucc 14596427, Int.ofNat 28942817, Int.ofNat 3655618, Int.negSucc 24772633, Int.ofNat 13435079,
    Int.negSucc 34409861, Int.ofNat 12501314, Int.ofNat 28509680, Int.negSucc 15583281, Int.ofNat 16195822, Int.negSucc 19144044, Int.negSucc 28701360, Int.ofNat 42373779,
    Int.ofNat 12083254, Int.negSucc 35983055, Int.ofNat 2456684, Int.ofNat 18681347, Int.negSucc 5629849, Int.negSucc 6511515, Int.ofNat 3525988, Int.ofNat 1476706,
    Int.negSucc 1396058, Int.negSucc 146471, Int.ofNat 397787, Int.negSucc 40355, Int.negSucc 83284, Int.ofNat 25173, Int.ofNat 10837, Int.negSucc 7016
],
  [
    Int.ofNat 12212399, Int.negSucc 7364436, Int.ofNat 23899917, Int.negSucc 6669606, Int.ofNat 21991883, Int.negSucc 5184260, Int.ofNat 17782038, Int.negSucc 2790780,
    Int.ofNat 10107802, Int.ofNat 522929, Int.negSucc 1608557, Int.ofNat 4535050, Int.negSucc 15936569, Int.ofNat 8716915, Int.negSucc 27989220, Int.ofNat 12150263,
    Int.negSucc 29815431, Int.ofNat 13191026, Int.negSucc 15255023, Int.ofNat 9038440, Int.ofNat 11019107, Int.negSucc 2837505, Int.ofNat 29139911, Int.negSucc 18456246,
    Int.ofNat 18954480, Int.negSucc 21089550, Int.negSucc 10308600, Int.ofNat 4162943, Int.negSucc 20748475, Int.ofNat 31138317, Int.negSucc 2280379, Int.ofNat 6232611,
    Int.ofNat 8799028, Int.negSucc 34996322, Int.ofNat 7760846, Int.ofNat 4389549, Int.ofNat 952963, Int.ofNat 27908013, Int.negSucc 24440827, Int.negSucc 26421200,
    Int.ofNat 31607024, Int.ofNat 10206164, Int.negSucc 21962939, Int.ofNat 14056, Int.ofNat 10089837, Int.negSucc 2221501, Int.negSucc 3247728, Int.ofNat 1405754,
    Int.ofNat 714582, Int.negSucc 533357, Int.negSucc 84459, Int.ofNat 143555, Int.negSucc 7205, Int.negSucc 27964, Int.ofNat 5676, Int.ofNat 3861
],
  [
    Int.negSucc 32681530, Int.ofNat 43576477, Int.negSucc 64978425, Int.ofNat 47436635, Int.negSucc 62962915, Int.ofNat 54052638, Int.negSucc 56873647, Int.ofNat 60710753,
    Int.negSucc 43353180, Int.ofNat 62413529, Int.negSucc 19868794, Int.ofNat 51955335, Int.ofNat 12234547, Int.ofNat 22471465, Int.ofNat 44639975, Int.negSucc 25771051,
    Int.ofNat 62564239, Int.negSucc 75690979, Int.ofNat 52890152, Int.negSucc 90751330, Int.ofNat 17433036, Int.negSucc 37708130, Int.negSucc 22943337, Int.ofNat 61890406,
    Int.negSucc 45244346, Int.ofNat 107645204, Int.negSucc 41224342, Int.ofNat 19711752, Int.negSucc 3571515, Int.negSucc 96326127, Int.ofNat 60541637, Int.negSucc 46990288,
    Int.ofNat 48968743, Int.ofNat 72752947, Int.negSucc 84335253, Int.ofNat 21832033, Int.negSucc 36653236, Int.negSucc 39630424, Int.ofNat 131145260, Int.negSucc 14772044,
    Int.negSucc 116345199, Int.ofNat 47756015, Int.ofNat 57671749, Int.negSucc 40059982, Int.negSucc 16870400, Int.ofNat 20332162, Int.ofNat 1762684, Int.negSucc 7203899,
    Int.ofNat 940571, Int.ofNat 1847513, Int.negSucc 610074, Int.negSucc 326703, Int.ofNat 199325, Int.ofNat 26706, Int.negSucc 39689, Int.ofNat 3868
],
  [
    Int.ofNat 46028992, Int.negSucc 84015318, Int.ofNat 92354953, Int.negSucc 94284962, Int.ofNat 92059428, Int.negSucc 112470911, Int.ofNat 87751025, Int.negSucc 132568266,
    Int.ofNat 74514369, Int.negSucc 143154960, Int.ofNat 47989769, Int.negSucc 127393386, Int.ofNat 8021328, Int.negSucc 68823272, Int.negSucc 37688435, Int.ofNat 33339304,
    Int.negSucc 73874802, Int.ofNat 143322768, Int.negSucc 85013643, Int.ofNat 184695088, Int.negSucc 64580002, Int.ofNat 89543107, Int.negSucc 14352567, Int.negSucc 99958097,
    Int.ofNat 59581072, Int.negSucc 194680210, Int.ofNat 117134941, Int.negSucc 52102831, Int.ofNat 55313942, Int.ofNat 146101986, Int.negSucc 131948301, Int.ofNat 90360873,
    Int.negSucc 131197219, Int.negSucc 82485845, Int.ofNat 172603119, Int.negSucc 58920535, Int.ofNat 82276994, Int.ofNat 21982395, Int.negSucc 241788385, Int.ofNat 98740888,
    Int.ofNat 190550749, Int.negSucc 134953387, Int.negSucc 79210621, Int.ofNat 92337482, Int.ofNat 14236994, Int.negSucc 41500708, Int.ofNat 3883695, Int.ofNat 13206216,
    Int.negSucc 3928355, Int.negSucc 2967003, Int.ofNat 1620442, Int.ofNat 404342, Int.negSucc 444561, Int.ofNat 6845, Int.ofNat 78199, Int.negSucc 18511
],
  [
    Int.negSucc 12940063, Int.ofNat 37523286, Int.negSucc 26426170, Int.ofNat 43118086, Int.negSucc 27746256, Int.ofNat 53158811, Int.negSucc 28892067, Int.ofNat 64657271,
    Int.negSucc 28383016, Int.ofNat 71853445, Int.negSucc 24560479, Int.ofNat 66217956, Int.negSucc 16243879, Int.ofNat 39420706, Int.negSucc 3351148, Int.negSucc 9065970,
    Int.ofNat 12961662, Int.negSucc 62133292, Int.ofNat 30004909, Int.negSucc 84101602, Int.ofNat 40812165, Int.negSucc 44705270, Int.ofNat 30291815, Int.ofNat 36293340,
    Int.negSucc 14614911, Int.ofNat 78688744, Int.negSucc 66441742, Int.ofNat 27458784, Int.negSucc 44014369, Int.negSucc 46466363, Int.ofNat 63381150, Int.negSucc 38121940,
    Int.ofNat 72374484, Int.ofNat 10538934, Int.negSucc 78450618, Int.ofNat 32066559, Int.negSucc 41524220, Int.ofNat 15547484, Int.ofNat 100632897, Int.negSucc 74908565,
    Int.negSucc 68102300, Int.ofNat 78312182, Int.ofNat 20286561, Int.negSucc 47207170, Int.ofNat 1982729, Int.ofNat 19218535, Int.negSucc 4976756, Int.negSucc 5485423,
    Int.ofNat 2675835, Int.ofNat 1034915, Int.negSucc 912122, Int.negSucc 76055, Int.ofNat 222743, Int.negSucc 29377, Int.negSucc 35170, Int.ofNat 13165
],
  [
    Int.negSucc 2921070, Int.negSucc 12115892, Int.negSucc 5286332, Int.negSucc 14800253, Int.negSucc 3524872, Int.negSucc 19707278, Int.negSucc 326391, Int.negSucc 25595771,
    Int.ofNat 4493370, Int.negSucc 30025535, Int.ofNat 10665548, Int.negSucc 29376724, Int.ofNat 16783397, Int.negSucc 20161970, Int.ofNat 19578920, Int.negSucc 2144985,
    Int.ofNat 14232963, Int.ofNat 18132579, Int.negSucc 2260386, Int.ofNat 28002924, Int.negSucc 23948500, Int.ofNat 18199658, Int.negSucc 31521788, Int.negSucc 3898760,
    Int.negSucc 6453634, Int.negSucc 16997100, Int.ofNat 33892691, Int.negSucc 12305814, Int.ofNat 31830762, Int.negSucc 3043860, Int.negSucc 23719971, Int.ofNat 9524039,
    Int.negSucc 35818254, Int.ofNat 21706955, Int.ofNat 25398265, Int.negSucc 14992165, Int.ofNat 18267258, Int.negSucc 30013484, Int.negSucc 24945177, Int.ofNat 53821886,
    Int.ofNat 5142107, Int.negSucc 42376764, Int.ofNat 8208573, Int.ofNat 20761095, Int.negSucc 8730420, Int.negSucc 6751759, Int.ofNat 4729773, Int.ofNat 1334452,
    Int.negSucc 1744741, Int.negSucc 44315, Int.ofNat 472586, Int.negSucc 78194, Int.negSucc 94137, Int.ofNat 35149, Int.ofNat 11310, Int.negSucc 8995
]
]

private def cd_LHA_l2a_c3_snd_p1 : List (List Int) := [
  [
    Int.negSucc 3952139, Int.ofNat 18386145, Int.negSucc 8334944, Int.ofNat 21516851, Int.negSucc 9536603, Int.ofNat 27183221, Int.negSucc 11218901, Int.ofNat 33812227,
    Int.negSucc 12854721, Int.ofNat 38333622, Int.negSucc 13664672, Int.ofNat 36166331, Int.negSucc 12633658, Int.ofNat 22799381, Int.negSucc 8528061, Int.negSucc 2185479,
    Int.negSucc 112846, Int.negSucc 30022671, Int.ofNat 12527727, Int.negSucc 42480183, Int.ofNat 24493856, Int.negSucc 24312231, Int.ofNat 23155775, Int.ofNat 14739164,
    Int.negSucc 3031703, Int.ofNat 36325012, Int.negSucc 37565225, Int.ofNat 15488818, Int.negSucc 28850410, Int.negSucc 16323732, Int.ofNat 32198219, Int.negSucc 18023511,
    Int.ofNat 41263070, Int.negSucc 4404237, Int.negSucc 38450955, Int.ofNat 17190408, Int.negSucc 23398333, Int.ofNat 18478189, Int.ofNat 47324228, Int.negSucc 49632253,
    Int.negSucc 26980635, Int.ofNat 45948642, Int.ofNat 3960114, Int.negSucc 25647980, Int.ofNat 4347182, Int.ofNat 9707103, Int.negSucc 3763140, Int.negSucc 2512981,
    Int.ofNat 1688156, Int.ofNat 383707, Int.negSucc 523341, Int.ofNat 7322, Int.ofNat 118497, Int.negSucc 25693, Int.negSucc 17019, Int.ofNat 8547
],
  [
    Int.ofNat 39434249, Int.negSucc 80984218, Int.ofNat 79526641, Int.negSucc 91938502, Int.ofNat 80494873, Int.negSucc 111510194, Int.ofNat 78841440, Int.negSucc 133648401,
    Int.ofNat 70240529, Int.negSucc 146694110, Int.ofNat 50541960, Int.negSucc 133284356, Int.ofNat 18620725, Int.negSucc 76206526, Int.negSucc 20748209, Int.ofNat 26023919,
    Int.negSucc 56882455, Int.ofNat 137989411, Int.negSucc 77612243, Int.ofNat 183317795, Int.negSucc 73224319, Int.ofNat 93917500, Int.negSucc 33197905, Int.negSucc 90014781,
    Int.ofNat 48719247, Int.negSucc 185735866, Int.ofNat 126090129, Int.negSucc 56385208, Int.ofNat 70233815, Int.ofNat 129200334, Int.negSucc 132614974, Int.ofNat 88263607,
    Int.negSucc 140474656, Int.negSucc 61307142, Int.ofNat 170498736, Int.negSucc 62278379, Int.ofNat 84828439, Int.ofNat 2329707, Int.negSucc 231568715, Int.ofNat 120000017,
    Int.ofNat 173591643, Int.negSucc 145564027, Int.negSucc 65938081, Int.ofNat 94633765, Int.ofNat 7550868, Int.negSucc 40957672, Int.ofNat 6251404, Int.ofNat 12534370,
    Int.negSucc 4524565, Int.negSucc 2660155, Int.ofNat 1718365, Int.ofNat 311562, Int.negSucc 449777, Int.ofNat 27206, Int.ofNat 75788, Int.negSucc 21777
],
  [
    Int.negSucc 10890716, Int.ofNat 48016350, Int.negSucc 22916355, Int.ofNat 56473645, Int.negSucc 26072933, Int.ofNat 71838844, Int.negSucc 30460079, Int.ofNat 89973731,
    Int.negSucc 34660910, Int.ofNat 102715284, Int.negSucc 36613947, Int.ofNat 97743604, Int.negSucc 33672420, Int.ofNat 62694043, Int.negSucc 22629023, Int.negSucc 4084064,
    Int.negSucc 217627, Int.negSucc 79569635, Int.ofNat 33435439, Int.negSucc 114604172, Int.ofNat 65376228, Int.negSucc 66823180, Int.ofNat 61731269, Int.ofNat 39199086,
    Int.negSucc 8672031, Int.ofNat 99462229, Int.negSucc 101164116, Int.ofNat 42867763, Int.negSucc 76306162, Int.negSucc 46809103, Int.ofNat 88535828, Int.negSucc 51067818,
    Int.ofNat 109289070, Int.negSucc 6662068, Int.negSucc 106733632, Int.ofNat 48296372, Int.negSucc 58981154, Int.ofNat 39832492, Int.ofNat 128002468, Int.negSucc 123237469,
    Int.negSucc 76878887, Int.ofNat 117683231, Int.ofNat 14890810, Int.negSucc 66953052, Int.ofNat 9226784, Int.ofNat 25813930, Int.negSucc 9123297, Int.negSucc 6863618,
    Int.ofNat 4245035, Int.ofNat 1119839, Int.negSucc 1344068, Int.negSucc 14291, Int.ofNat 309953, Int.negSucc 59840, Int.negSucc 45838, Int.ofNat 21144
],
  [
    Int.negSucc 38076820, Int.ofNat 40020893, Int.negSucc 75348201, Int.ofNat 42480865, Int.negSucc 71917024, Int.ofNat 46490700, Int.negSucc 63007666, Int.ofNat 49885892,
    Int.negSucc 44793786, Int.ofNat 48784537, Int.negSucc 14672380, Int.ofNat 37657578, Int.ofNat 24905386, Int.ofNat 11263527, Int.ofNat 62541817, Int.negSucc 29941818,
    Int.ofNat 78678843, Int.negSucc 71472000, Int.ofNat 56848036, Int.negSucc 81451858, Int.ofNat 3089560, Int.negSucc 29367572, Int.negSucc 46602417, Int.ofNat 65895841,
    Int.negSucc 54425148, Int.ofNat 107629900, Int.negSucc 22831963, Int.ofNat 13450210, Int.ofNat 17648108, Int.negSucc 108769566, Int.ofNat 51266128, Int.negSucc 45697164,
    Int.ofNat 29781047, Int.ofNat 95462944, Int.negSucc 76552619, Int.ofNat 14324812, Int.negSucc 27736421, Int.negSucc 65035789, Int.ofNat 128267670, Int.ofNat 20887266,
    Int.negSucc 125642127, Int.ofNat 23756052, Int.ofNat 69739536, Int.negSucc 30174070, Int.negSucc 24780401, Int.ofNat 17938505, Int.ofNat 5228412, Int.negSucc 7089671,
    Int.negSucc 160325, Int.ofNat 2025113, Int.negSucc 351778, Int.negSucc 417920, Int.ofNat 156690, Int.ofNat 54183, Int.negSucc 36410, Int.negSucc 1954
],
  [
    Int.ofNat 50660518, Int.negSucc 77672125, Int.ofNat 101120654, Int.negSucc 85983743, Int.ofNat 99197577, Int.negSucc 100537033, Int.ofNat 91778363, Int.negSucc 116124436,
    Int.ofNat 73579405, Int.negSucc 122948321, Int.ofNat 40314585, Int.negSucc 106646364, Int.negSucc 6889421, Int.negSucc 53233683, Int.negSucc 57052810, Int.ofNat 37661371,
    Int.negSucc 89956761, Int.ofNat 134224161, Int.negSucc 86767905, Int.ofNat 167879570, Int.negSucc 46016175, Int.ofNat 76478600, Int.ofNat 13261827, Int.negSucc 101667088,
    Int.ofNat 68194398, Int.negSucc 187955915, Int.ofNat 92226320, Int.negSucc 42728013, Int.ofNat 29192141, Int.ofNat 155210782, Int.negSucc 116878547, Int.ofNat 85398586,
    Int.negSucc 104990141, Int.negSucc 105066546, Int.ofNat 157690655, Int.negSucc 48162095, Int.ofNat 69817650, Int.ofNat 49090529, Int.negSucc 230592308, Int.ofNat 56097472,
    Int.ofNat 194557438, Int.negSucc 103977220, Int.negSucc 89974755, Int.ofNat 78388118, Int.ofNat 22528550, Int.negSucc 37508268, Int.negSucc 76563, Int.ofNat 12655147,
    Int.negSucc 2584593, Int.negSucc 3068702, Int.ofNat 1283233, Int.ofNat 492384, Int.negSucc 383388, Int.negSucc 23734, Int.ofNat 72116, Int.negSucc 11502
],
  [
    Int.negSucc 14205341, Int.ofNat 42807077, Int.negSucc 29040973, Int.ofNat 49208620, Int.negSucc 30585047, Int.ofNat 60694898, Int.negSucc 32008044, Int.ofNat 73843978,
    Int.negSucc 31689907, Int.ofNat 82067414, Int.negSucc 27797377, Int.ofNat 75625107, Int.negSucc 18962173, Int.ofNat 45035161, Int.negSucc 4896512, Int.negSucc 10238370,
    Int.ofNat 13468859, Int.negSucc 70616707, Int.ofNat 33432452, Int.negSucc 95488350, Int.ofNat 46901487, Int.negSucc 50664824, Int.ofNat 35703185, Int.ofNat 41073572,
    Int.negSucc 16042001, Int.ofNat 88857335, Int.negSucc 76373077, Int.ofNat 31106114, Int.negSucc 50768363, Int.negSucc 51952447, Int.ofNat 72712763, Int.negSucc 43228073,
    Int.ofNat 82549289, Int.ofNat 10921919, Int.negSucc 89756737, Int.ofNat 37148344, Int.negSucc 46725808, Int.ofNat 17787802, Int.ofNat 113984100, Int.negSucc 85623117,
    Int.negSucc 77055712, Int.ofNat 89406879, Int.ofNat 22803451, Int.negSucc 53856531, Int.ofNat 2396366, Int.ofNat 21915318, Int.negSucc 5719374, Int.negSucc 6252818,
    Int.ofNat 3063452, Int.ofNat 1179107, Int.negSucc 1043032, Int.negSucc 86469, Int.ofNat 254666, Int.negSucc 33521, Int.negSucc 40307, Int.ofNat 15022
],
  [
    Int.negSucc 16330623, Int.ofNat 7592571, Int.negSucc 32032534, Int.ofNat 6940995, Int.negSucc 29700927, Int.ofNat 5581168, Int.negSucc 24432127, Int.ofNat 3455003,
    Int.negSucc 14639528, Int.ofNat 565634, Int.ofNat 535352, Int.negSucc 3033411, Int.ofNat 19342464, Int.negSucc 7322766, Int.ofNat 35481967, Int.negSucc 12138648,
    Int.ofNat 38565307, Int.negSucc 16039773, Int.ofNat 20434796, Int.negSucc 14444193, Int.negSucc 13071710, Int.negSucc 892145, Int.negSucc 36583202, Int.ofNat 22357664,
    Int.negSucc 24518767, Int.ofNat 31112260, Int.ofNat 11640821, Int.negSucc 1736585, Int.ofNat 25602887, Int.negSucc 43398327, Int.ofNat 5162603, Int.negSucc 12030200,
    Int.negSucc 9882317, Int.ofNat 49621024, Int.negSucc 13885317, Int.negSucc 3592079, Int.ofNat 245017, Int.negSucc 42846649, Int.ofNat 33913427, Int.ofNat 40427789,
    Int.negSucc 44716426, Int.negSucc 16591739, Int.ofNat 31459216, Int.ofNat 1121548, Int.negSucc 14685405, Int.ofNat 2701882, Int.ofNat 4847095, Int.negSucc 1870918,
    Int.negSucc 1119328, Int.ofNat 737303, Int.ofNat 154249, Int.negSucc 204839, Int.ofNat 1796, Int.ofNat 41666, Int.negSucc 6765, Int.negSucc 6183
],
  [
    Int.negSucc 22629312, Int.ofNat 51015123, Int.negSucc 45790219, Int.ofNat 58191386, Int.negSucc 46812576, Int.ofNat 71043587, Int.negSucc 46646983, Int.ofNat 85673717,
    Int.negSucc 42776566, Int.ofNat 94555377, Int.negSucc 32673366, Int.ofNat 86478317, Int.negSucc 15312965, Int.ofNat 50346281, Int.ofNat 7305922, Int.negSucc 14800789,
    Int.ofNat 30078787, Int.negSucc 86332685, Int.ofNat 46559852, Int.negSucc 115767349, Int.ofNat 49480894, Int.negSucc 60347948, Int.ofNat 27693360, Int.ofNat 54294252,
    Int.negSucc 27228456, Int.ofNat 114433916, Int.negSucc 83346123, Int.ofNat 36598418, Int.negSucc 49703735, Int.negSucc 75849511, Int.ofNat 84656581, Int.negSucc 54800885,
    Int.ofNat 92328444, Int.ofNat 30927947, Int.negSucc 107567803, Int.ofNat 40766605, Int.negSucc 54825934, Int.ofNat 6026464, Int.ofNat 143574580, Int.negSucc 84556531,
    Int.negSucc 104260823, Int.ofNat 96889390, Int.ofNat 37075852, Int.negSucc 61302167, Int.negSucc 2308828, Int.ofNat 25976011, Int.negSucc 4884153, Int.negSucc 7767491,
    Int.ofNat 3117624, Int.ofNat 1589124, Int.negSucc 1136757, Int.negSucc 165424, Int.ofNat 290191, Int.negSucc 24855, Int.negSucc 47771, Int.ofNat 15148
]
]

private def cd_LHA_l2a_c3_snd_p2 : List (List Int) := [
  [
    Int.ofNat 22550108, Int.negSucc 57846411, Int.ofNat 45905948, Int.negSucc 66569451, Int.ofNat 47761351, Int.negSucc 82272551, Int.ofNat 48999184, Int.negSucc 100383703,
    Int.ofNat 47047712, Int.negSucc 112004069, Int.ofNat 39124384, Int.negSucc 103801187, Int.ofNat 23534986, Int.negSucc 62479309, Int.ofNat 965087, Int.ofNat 13394555,
    Int.negSucc 25296277, Int.ofNat 97602381, Int.negSucc 49771259, Int.ofNat 133771190, Int.negSucc 62270832, Int.ofNat 72250371, Int.negSucc 42750586, Int.negSucc 57947009,
    Int.ofNat 25717568, Int.negSucc 128072485, Int.ofNat 102135875, Int.negSucc 44633967, Int.ofNat 65831335, Int.ofNat 79061116, Int.negSucc 99450641, Int.ofNat 62681662,
    Int.negSucc 112104271, Int.negSucc 24661521, Int.ofNat 124688676, Int.negSucc 49820258, Int.ofNat 64332902, Int.negSucc 16388231, Int.negSucc 161420027, Int.ofNat 108773902,
    Int.ofNat 112606583, Int.negSucc 117947876, Int.negSucc 36454017, Int.ofNat 72466373, Int.negSucc 654296, Int.negSucc 29968013, Int.ofNat 6862663, Int.ofNat 8714292,
    Int.negSucc 3925434, Int.negSucc 1701061, Int.ofNat 1372439, Int.ofNat 147808, Int.negSucc 340779, Int.ofNat 38668, Int.ofNat 54630, Int.negSucc 19188
],
  [
    Int.ofNat 33708417, Int.negSucc 43884665, Int.ofNat 67012369, Int.negSucc 47820411, Int.ofNat 64910133, Int.negSucc 54588533, Int.ofNat 58590805, Int.negSucc 61464601,
    Int.ofNat 44594701, Int.negSucc 63400507, Int.ofNat 20320335, Int.negSucc 53060307, Int.negSucc 12819806, Int.negSucc 23354103, Int.negSucc 46201999, Int.ofNat 25672377,
    Int.negSucc 64523860, Int.ofNat 76848753, Int.negSucc 54248551, Int.ofNat 92851126, Int.negSucc 17388608, Int.ofNat 39126388, Int.ofNat 24222409, Int.negSucc 63088026,
    Int.ofNat 46642829, Int.negSucc 110830092, Int.ofNat 41724604, Int.negSucc 20643340, Int.ofNat 2861244, Int.ofNat 99789283, Int.negSucc 62151604, Int.ofNat 48958445,
    Int.negSucc 49296490, Int.negSucc 76613927, Int.ofNat 86974588, Int.negSucc 22664823, Int.ofNat 36292394, Int.ofNat 43953116, Int.negSucc 134347134, Int.ofNat 11273724,
    Int.ofNat 120454180, Int.negSucc 46501291, Int.negSucc 60477540, Int.ofNat 40087130, Int.ofNat 18151138, Int.negSucc 20616202, Int.negSucc 2178222, Int.ofNat 7380558,
    Int.negSucc 846096, Int.negSucc 1914860, Int.ofNat 597393, Int.ofNat 345257, Int.negSucc 199631, Int.negSucc 30543, Int.ofNat 40357, Int.negSucc 3276
],
  [
    Int.negSucc 69071327, Int.ofNat 122180045, Int.negSucc 138504231, Int.ofNat 137057939, Int.negSucc 137805230, Int.ofNat 163416355, Int.negSucc 130908562, Int.ofNat 192573329,
    Int.negSucc 110452041, Int.ofNat 207978745, Int.negSucc 69968186, Int.ofNat 185158681, Int.negSucc 9435462, Int.ofNat 100043857, Int.ofNat 59145239, Int.negSucc 48807087,
    Int.ofNat 112229409, Int.negSucc 209567700, Int.ofNat 126171328, Int.negSucc 270527301, Int.ofNat 92231223, Int.negSucc 131362128, Int.ofNat 16264929, Int.ofNat 147411089,
    Int.negSucc 89651757, Int.ofNat 287587932, Int.negSucc 168785183, Int.ofNat 76449450, Int.negSucc 77126106, Int.negSucc 218611142, Int.ofNat 192703390, Int.negSucc 133879681,
    Int.ofNat 189296298, Int.ofNat 127651167, Int.negSucc 253337905, Int.ofNat 85633483, Int.negSucc 118687384, Int.negSucc 39895493, Int.ofNat 355758107, Int.negSucc 135582364,
    Int.negSucc 283480659, Int.ofNat 192242945, Int.ofNat 120064218, Int.negSucc 133311576, Int.negSucc 23158897, Int.ofNat 60463574, Int.negSucc 4761193, Int.negSucc 19413129,
    Int.ofNat 5478589, Int.ofNat 4416269, Int.negSucc 2313216, Int.negSucc 620201, Int.ofNat 642196, Int.negSucc 2452, Int.negSucc 114093, Int.ofNat 25600
],
  [
    Int.ofNat 31944522, Int.negSucc 86268795, Int.ofNat 65084658, Int.negSucc 99147176, Int.ofNat 67880742, Int.negSucc 122287595, Int.ofNat 69930078, Int.negSucc 148860844,
    Int.ofNat 67606789, Int.negSucc 165645949, Int.ofNat 56956674, Int.negSucc 152956917, Int.ofNat 35448696, Int.negSucc 91372349, Int.ofNat 3658817, Int.ofNat 20747327,
    Int.negSucc 34456182, Int.ofNat 144226282, Int.negSucc 71668695, Int.ofNat 196127326, Int.negSucc 92618143, Int.ofNat 104748293, Int.negSucc 65567101, Int.negSucc 85492273,
    Int.ofNat 36608688, Int.negSucc 186264193, Int.ofNat 151962082, Int.negSucc 64419726, Int.ofNat 98398897, Int.ofNat 113542788, Int.negSucc 147352530, Int.ofNat 90863994,
    Int.negSucc 165535887, Int.negSucc 32436796, Int.ofNat 183813616, Int.negSucc 74287319, Int.ofNat 94413958, Int.negSucc 26913571, Int.negSucc 236342084, Int.ofNat 163787368,
    Int.ofNat 163855489, Int.negSucc 176053854, Int.negSucc 52049716, Int.ofNat 107709952, Int.negSucc 1892291, Int.negSucc 44400762, Int.ofNat 10498247, Int.ofNat 12865136,
    Int.negSucc 5908472, Int.negSucc 2495346, Int.ofNat 2053734, Int.ofNat 210551, Int.negSucc 508352, Int.ofNat 59385, Int.ofNat 81441, Int.negSucc 28859
],
  [
    Int.ofNat 63001701, Int.negSucc 74135925, Int.ofNat 125032196, Int.negSucc 80165146, Int.ofNat 120449104, Int.negSucc 90435322, Int.ofNat 107535400, Int.negSucc 100558886,
    Int.ofNat 79862451, Int.negSucc 102431321, Int.ofNat 32759349, Int.negSucc 84244604, Int.negSucc 30601637, Int.negSucc 34474040, Int.negSucc 93008641, Int.ofNat 46943146,
    Int.negSucc 124291594, Int.ofNat 131804636, Int.negSucc 98274362, Int.ofNat 157497369, Int.negSucc 21247843, Int.ofNat 64366395, Int.ofNat 58196616, Int.negSucc 112908356,
    Int.ofNat 87992435, Int.negSucc 195465250, Int.ofNat 61146087, Int.negSucc 33063682, Int.negSucc 8711095, Int.ofNat 184042542, Int.negSucc 102920834, Int.ofNat 85853759,
    Int.negSucc 74382930, Int.negSucc 150294701, Int.ofNat 147751652, Int.negSucc 34792676, Int.ofNat 58124298, Int.ofNat 94394677, Int.negSucc 234404343, Int.negSucc 4287378,
    Int.ofNat 217961399, Int.negSucc 65395115, Int.negSucc 114369621, Int.ofNat 63632181, Int.ofNat 37217746, Int.negSucc 34523426, Int.negSucc 6175040, Int.ofNat 12854543,
    Int.negSucc 733438, Int.negSucc 3473435, Int.ofNat 870121, Int.ofNat 665944, Int.negSucc 320210, Int.negSucc 71960, Int.ofNat 68243, Int.negSucc 1801
],
  [
    Int.negSucc 72582679, Int.ofNat 137270261, Int.negSucc 145821967, Int.ofNat 154597272, Int.negSucc 145927879, Int.ofNat 185370823, Int.negSucc 140097744, Int.ofNat 219643924,
    Int.negSucc 120547224, Int.ofNat 238418038, Int.negSucc 80236648, Int.ofNat 213593146, Int.negSucc 18467367, Int.ofNat 117571642, Int.ofNat 53537441, Int.negSucc 51306837,
    Int.ofNat 113031210, Int.negSucc 234089808, Int.ofNat 136298944, Int.negSucc 304449849, Int.ofNat 110996593, Int.negSucc 150037366, Int.ofNat 33432653, Int.ofNat 160385256,
    Int.negSucc 93057406, Int.ofNat 317368594, Int.negSucc 198500247, Int.ofNat 88145623, Int.negSucc 98551602, Int.negSucc 233538206, Int.ofNat 219515865, Int.negSucc 148848017,
    Int.ofNat 220768726, Int.ofNat 126879399, Int.negSucc 285680409, Int.ofNat 100141467, Int.negSucc 135534371, Int.negSucc 29849511, Int.ofNat 394579811, Int.negSucc 170616247,
    Int.negSucc 307875807, Int.ofNat 226665884, Int.ofNat 125686397, Int.negSucc 153289888, Int.negSucc 20981601, Int.ofNat 68324443, Int.negSucc 7297291, Int.negSucc 21563132,
    Int.ofNat 6707803, Int.ofNat 4789480, Int.negSucc 2712155, Int.negSucc 635011, Int.ofNat 736286, Int.negSucc 18248, Int.negSucc 128507, Int.ofNat 31646
],
  [
    Int.negSucc 21362572, Int.ofNat 4457, Int.negSucc 41543065, Int.negSucc 2952349, Int.negSucc 37401951, Int.negSucc 8590537, Int.negSucc 28676330, Int.negSucc 16031655,
    Int.negSucc 13365851, Int.negSucc 23357895, Int.ofNat 9319539, Int.negSucc 27583136, Int.ofNat 36213312, Int.negSucc 25727775, Int.ofNat 57335674, Int.negSucc 17088966,
    Int.ofNat 56662279, Int.negSucc 4913043, Int.ofNat 22198688, Int.ofNat 5892772, Int.negSucc 34486327, Int.ofNat 14612949, Int.negSucc 68140993, Int.ofNat 23528324,
    Int.negSucc 33796995, Int.ofNat 21859192, Int.ofNat 41028665, Int.negSucc 12791185, Int.ofNat 55252748, Int.negSucc 52021338, Int.negSucc 13834460, Int.negSucc 5102628,
    Int.negSucc 39863460, Int.ofNat 73299987, Int.ofNat 5616841, Int.negSucc 17178747, Int.ofNat 13343349, Int.negSucc 70064718, Int.ofNat 19372315, Int.ofNat 86173741,
    Int.negSucc 46462638, Int.negSucc 50882789, Int.ofNat 41677274, Int.ofNat 17054840, Int.negSucc 23174248, Int.negSucc 2092803, Int.ofNat 9047883, Int.negSucc 1090897,
    Int.negSucc 2582187, Int.ofNat 795075, Int.ofNat 531004, Int.negSucc 289101, Int.negSucc 69056, Int.ofNat 73158, Int.ofNat 1017, Int.negSucc 13664
],
  [
    Int.ofNat 55719524, Int.negSucc 90666765, Int.ofNat 111441259, Int.negSucc 101034305, Int.ofNat 110000227, Int.negSucc 119306724, Int.ofNat 102967433, Int.negSucc 139234145,
    Int.ofNat 84474091, Int.negSucc 148966724, Int.ofNat 49585121, Int.negSucc 131032024, Int.negSucc 1004899, Int.negSucc 68286661, Int.negSucc 56247392, Int.ofNat 40110700,
    Int.negSucc 95285777, Int.ofNat 156404268, Int.negSucc 98095902, Int.ofNat 198940226, Int.negSucc 60742456, Int.ofNat 93769841, Int.ofNat 2740614, Int.negSucc 114518339,
    Int.ofNat 73784583, Int.negSucc 217597266, Int.ofNat 116176621, Int.negSucc 53554942, Int.ofNat 44941619, Int.ofNat 173238926, Int.negSucc 139999351, Int.ofNat 100200686,
    Int.negSucc 131260000, Int.negSucc 110572784, Int.ofNat 186713007, Int.negSucc 59931197, Int.ofNat 84582496, Int.ofNat 45401589, Int.negSucc 267689062, Int.ofNat 81143033,
    Int.ofNat 220353592, Int.negSucc 131094913, Int.negSucc 98270384, Int.ofNat 95012725, Int.ofNat 22340424, Int.negSucc 44366513, Int.ofNat 1508608, Int.ofNat 14643507,
    Int.negSucc 3485739, Int.negSucc 3455029, Int.ofNat 1597200, Int.ofNat 525385, Int.negSucc 461107, Int.negSucc 14755, Int.ofNat 84530, Int.negSucc 15896
]
]

private def cd_LHA_l2a_c3_snd_p3 : List (List Int) := [
  [
    Int.negSucc 3655728, Int.ofNat 25007239, Int.negSucc 7956006, Int.ofNat 29475143, Int.negSucc 9816574, Int.ofNat 37580814, Int.negSucc 12640781, Int.ofNat 47120759,
    Int.negSucc 15909251, Int.ofNat 53782053, Int.negSucc 18700175, Int.ofNat 51123315, Int.negSucc 19479551, Int.ofNat 32804893, Int.negSucc 15836045, Int.negSucc 1770906,
    Int.negSucc 4745671, Int.negSucc 40415498, Int.ofNat 14849572, Int.negSucc 57967967, Int.ofNat 35550763, Int.negSucc 33722989, Int.ofNat 36473948, Int.ofNat 18732353,
    Int.negSucc 1862593, Int.ofNat 47938074, Int.negSucc 54420079, Int.ofNat 21667829, Int.negSucc 42525126, Int.negSucc 19279880, Int.ofNat 46160188, Int.negSucc 24779747,
    Int.ofNat 57867233, Int.negSucc 9592237, Int.negSucc 54533050, Int.ofNat 25929763, Int.negSucc 30505717, Int.ofNat 25677342, Int.ofNat 63124891, Int.negSucc 69341332,
    Int.negSucc 35343619, Int.ofNat 63868621, Int.ofNat 4338309, Int.negSucc 35484078, Int.ofNat 6484827, Int.ofNat 13369832, Int.negSucc 5350919, Int.negSucc 3442023,
    Int.ofNat 2369280, Int.ofNat 519156, Int.negSucc 729993, Int.ofNat 12701, Int.ofNat 164833, Int.negSucc 35793, Int.negSucc 23885, Int.ofNat 11828
],
  [
    Int.negSucc 24726624, Int.ofNat 35254710, Int.negSucc 49288017, Int.ofNat 38874685, Int.negSucc 48144186, Int.ofNat 45196381, Int.negSucc 44175423, Int.ofNat 51913535,
    Int.negSucc 34811471, Int.ofNat 54686481, Int.negSucc 18015875, Int.ofNat 47134467, Int.ofNat 5495649, Int.ofNat 22996564, Int.ofNat 30008529, Int.negSucc 17972608,
    Int.ofNat 45127958, Int.negSucc 61551364, Int.ofNat 41350066, Int.negSucc 76640999, Int.ofNat 18777345, Int.negSucc 34508054, Int.negSucc 10708754, Int.ofNat 47869769,
    Int.negSucc 33502514, Int.ofNat 87845703, Int.negSucc 39417900, Int.ofNat 19098128, Int.negSucc 9695845, Int.negSucc 74828440, Int.ofNat 52528885, Int.negSucc 39770966,
    Int.ofNat 45485939, Int.ofNat 53455958, Int.negSucc 71890234, Int.ofNat 20892689, Int.negSucc 31056910, Int.negSucc 27605902, Int.ofNat 106961565, Int.negSucc 19365245,
    Int.negSucc 92360774, Int.ofNat 43806185, Int.ofNat 44157235, Int.negSucc 34556226, Int.negSucc 11980472, Int.ofNat 16966945, Int.ofNat 696127, Int.negSucc 5852107,
    Int.ofNat 990032, Int.ofNat 1456836, Int.negSucc 546070, Int.negSucc 245338, Int.ofNat 169574, Int.ofNat 16098, Int.negSucc 32728, Int.ofNat 4248
],
  [
    Int.ofNat 6776908, Int.negSucc 17191651, Int.ofNat 13762171, Int.negSucc 19677925, Int.ofNat 14218274, Int.negSucc 24134725, Int.ofNat 14424108, Int.negSucc 29221834,
    Int.ofNat 13622859, Int.negSucc 32354403, Int.ofNat 11021689, Int.negSucc 29694397, Int.ofNat 6195184, Int.negSucc 17469440, Int.negSucc 526850, Int.ofNat 4598832,
    Int.negSucc 8029697, Int.ofNat 28776932, Int.negSucc 14647950, Int.ofNat 38726242, Int.negSucc 17594860, Int.ofNat 20322136, Int.negSucc 11520959, Int.negSucc 17563455,
    Int.ofNat 8015617, Int.negSucc 37362118, Int.ofNat 29272774, Int.negSucc 12384833, Int.ofNat 18257428, Int.ofNat 23648099, Int.negSucc 29007729, Int.ofNat 18088694,
    Int.negSucc 31883321, Int.negSucc 8029364, Int.ofNat 36414474, Int.negSucc 14422805, Int.ofNat 18330029, Int.negSucc 3680150, Int.negSucc 47303666, Int.ofNat 30512105,
    Int.ofNat 33590286, Int.negSucc 33788490, Int.negSucc 11300733, Int.ofNat 21008711, Int.ofNat 162247, Int.negSucc 8779688, Int.ofNat 1875972, Int.ofNat 2585208,
    Int.negSucc 1114665, Int.negSucc 515640, Int.ofNat 396189, Int.ofNat 48909, Int.negSucc 99593, Int.ofNat 10031, Int.ofNat 16222, Int.negSucc 5410
],
  [
    Int.ofNat 7034887, Int.negSucc 8483333, Int.ofNat 13971683, Int.negSucc 9210037, Int.ofNat 13491228, Int.negSucc 10456401, Int.ofNat 12101354, Int.negSucc 11711156,
    Int.ofNat 9081031, Int.negSucc 12024246, Int.ofNat 3897711, Int.negSucc 10005059, Int.negSucc 3119824, Int.negSucc 4288165, Int.negSucc 10095253, Int.ofNat 5158590,
    Int.negSucc 13718156, Int.ofNat 15075211, Int.negSucc 11091666, Int.ofNat 18203814, Int.negSucc 2815505, Int.ofNat 7628680, Int.ofNat 5979764, Int.negSucc 12696691,
    Int.ofNat 9761792, Int.negSucc 22294221, Int.ofNat 7457324, Int.negSucc 3997106, Int.negSucc 403611, Int.ofNat 20646759, Int.negSucc 11964179, Int.ofNat 9861063,
    Int.negSucc 9001578, Int.negSucc 16553880, Int.ofNat 17046538, Int.negSucc 4171450, Int.ofNat 6845628, Int.ofNat 10132628, Int.negSucc 26765178, Int.ofNat 385749,
    Int.ofNat 24580946, Int.negSucc 8028126, Int.negSucc 12717497, Int.ofNat 7478782, Int.ofNat 4040266, Int.negSucc 3983538, Int.negSucc 617975, Int.ofNat 1463813,
    Int.negSucc 109966, Int.negSucc 390350, Int.ofNat 105075, Int.ofNat 73431, Int.negSucc 37387, Int.negSucc 7505, Int.ofNat 7822, Int.negSucc 345
],
  [
    Int.negSucc 3334598, Int.ofNat 6613512, Int.negSucc 6709768, Int.ofNat 7471809, Int.negSucc 6746222, Int.ofNat 8999351, Int.negSucc 6531545, Int.ofNat 10710085,
    Int.negSucc 5706125, Int.ofNat 11673555, Int.negSucc 3937164, Int.ofNat 10511971, Int.negSucc 1167186, Int.ofNat 5871088, Int.ofNat 2139399, Int.negSucc 2336161,
    Int.ofNat 5010270, Int.negSucc 11244108, Int.ofNat 6396410, Int.negSucc 14723848, Int.ofNat 5614646, Int.negSucc 7349160, Int.ofNat 2136074, Int.ofNat 7551562,
    Int.negSucc 4228389, Int.ofNat 15138867, Int.negSucc 9888982, Int.ofNat 4350778, Int.negSucc 5170093, Int.negSucc 10871706, Int.ofNat 10703161, Int.negSucc 7148517,
    Int.ofNat 10940414, Int.ofNat 5576783, Int.negSucc 13836474, Int.ofNat 4973694, Int.negSucc 6613509, Int.negSucc 952595, Int.ofNat 18877477, Int.negSucc 8836079,
    Int.negSucc 14508872, Int.ofNat 11290416, Int.ofNat 5761483, Int.negSucc 7512461, Int.negSucc 846162, Int.ofNat 3309387, Int.negSucc 416338, Int.negSucc 1032045,
    Int.ofNat 341813, Int.ofNat 225332, Int.negSucc 134553, Int.negSucc 28583, Int.ofNat 35996, Int.negSucc 1392, Int.negSucc 6206, Int.ofNat 1621
],
  [
    Int.negSucc 1249483, Int.ofNat 1055326, Int.negSucc 2466639, Int.ofNat 1095783, Int.negSucc 2336064, Int.ofNat 1155742, Int.negSucc 2013106, Int.ofNat 1186693,
    Int.negSucc 1372661, Int.ofNat 1103022, Int.negSucc 333777, Int.ofNat 781856, Int.ofNat 1008645, Int.ofNat 102284, Int.ofNat 2248180, Int.negSucc 930195,
    Int.ofNat 2693616, Int.negSucc 1966082, Int.ofNat 1773853, Int.negSucc 2180927, Int.negSucc 237991, Int.negSucc 714862, Int.negSucc 1919024, Int.ofNat 1985539,
    Int.negSucc 1800800, Int.ofNat 3170476, Int.negSucc 226324, Int.ofNat 289838, Int.ofNat 994901, Int.negSucc 3477889, Int.ofNat 1252584, Int.negSucc 1325220,
    Int.ofNat 448817, Int.ofNat 3330471, Int.negSucc 2030005, Int.ofNat 221450, Int.negSucc 636951, Int.negSucc 2459460, Int.ofNat 3682226, Int.ofNat 1422581,
    Int.negSucc 3867578, Int.ofNat 133362, Int.ofNat 2301334, Int.negSucc 641951, Int.negSucc 900712, Int.ofNat 461109, Int.ofNat 231873, Int.negSucc 201124,
    Int.negSucc 30471, Int.ofNat 62220, Int.negSucc 4003, Int.negSucc 14081, Int.ofNat 3471, Int.ofNat 2182, Int.negSucc 954, Int.negSucc 189
],
  [
    Int.ofNat 995149, Int.negSucc 1710731, Int.ofNat 1993677, Int.negSucc 1915181, Int.ofNat 1978066, Int.negSucc 2276878, Int.ofNat 1869457, Int.negSucc 2675421,
    Int.ofNat 1562293, Int.negSucc 2881597, Int.ofNat 965284, Int.negSucc 2556614, Int.ofNat 82667, Int.negSucc 1367277, Int.negSucc 904234, Int.ofNat 705766,
    Int.negSucc 1645118, Int.ofNat 2941022, Int.negSucc 1794153, Int.ofNat 3780321, Int.negSucc 1244779, Int.ofNat 1819336, Int.negSucc 137363, Int.negSucc 2097259,
    Int.ofNat 1301441, Int.negSucc 4058025, Int.ofNat 2311023, Int.negSucc 1052886, Int.ofNat 1003540, Int.ofNat 3135331, Int.negSucc 2686832, Int.ofNat 1885370,
    Int.negSucc 2593138, Int.negSucc 1893892, Int.ofNat 3549345, Int.negSucc 1182588, Int.ofNat 1633962, Int.ofNat 673592, Int.negSucc 5009322, Int.ofNat 1763116,
    Int.ofNat 4041729, Int.negSucc 2613550, Int.negSucc 1746395, Int.ofNat 1841218, Int.ofNat 360467, Int.negSucc 844025, Int.ofNat 52611, Int.ofNat 273799,
    Int.negSucc 72739, Int.negSucc 63161, Int.ofNat 31589, Int.ofNat 9155, Int.negSucc 8894, Int.negSucc 84, Int.ofNat 1599, Int.negSucc 336
],
  [
    Int.ofNat 95604, Int.ofNat 58095, Int.ofNat 184128, Int.ofNat 82358, Int.ofNat 160155, Int.ofNat 127619, Int.ofNat 111925, Int.ofNat 184566,
    Int.ofNat 30786, Int.ofNat 234124, Int.negSucc 85236, Int.ofNat 247398, Int.negSucc 217602, Int.ofNat 196053, Int.negSucc 312618, Int.ofNat 76063,
    Int.negSucc 285541, Int.negSucc 68666, Int.negSucc 75229, Int.negSucc 157864, Int.ofNat 245994, Int.negSucc 143306, Int.ofNat 411367, Int.negSucc 69183,
    Int.ofNat 158577, Int.ofNat 1109, Int.negSucc 321524, Int.ofNat 107885, Int.negSucc 361086, Int.ofNat 207594, Int.ofNat 173329, Int.negSucc 30477,
    Int.ofNat 320503, Int.negSucc 374871, Int.negSucc 152629, Int.ofNat 143448, Int.negSucc 129636, Int.ofNat 391063, Int.ofNat 48755, Int.negSucc 568059,
    Int.ofNat 142093, Int.ofNat 387974, Int.negSucc 189028, Int.negSucc 162350, Int.ofNat 125265, Int.ofNat 40643, Int.negSucc 55340, Int.negSucc 2750,
    Int.ofNat 17730, Int.negSucc 2568, Int.negSucc 4208, Int.ofNat 1397, Int.ofNat 710, Int.negSucc 428, Int.negSucc 61, Int.ofNat 91
]
]

private def cd_LHA_l2a_c3_snd_p4 : List (List Int) := [
  [
    Int.negSucc 203696, Int.ofNat 311851, Int.negSucc 406825, Int.ofNat 346205, Int.negSucc 399808, Int.ofNat 406594, Int.negSucc 371149, Int.ofNat 471959,
    Int.negSucc 299489, Int.ofNat 502422, Int.negSucc 167292, Int.ofNat 439141, Int.ofNat 21489, Int.ofNat 224187, Int.ofNat 223555, Int.negSucc 145490,
    Int.ofNat 358466, Int.negSucc 541678, Int.ofNat 350639, Int.negSucc 684757, Int.ofNat 192354, Int.negSucc 318368, Int.negSucc 44364, Int.ofNat 406357,
    Int.negSucc 272023, Int.ofNat 763886, Int.negSucc 380106, Int.ofNat 180083, Int.negSucc 127325, Int.negSucc 625776, Int.ofNat 476124, Int.negSucc 349934,
    Int.ofNat 433490, Int.ofNat 420766, Int.negSucc 642100, Int.ofNat 198124, Int.negSucc 285420, Int.negSucc 193844, Int.ofNat 934630, Int.negSucc 234529,
    Int.negSucc 785128, Int.ofNat 425446, Int.ofNat 361095, Int.negSucc 318719, Int.negSucc 89306, Int.ofNat 151882, Int.negSucc 419, Int.negSucc 51055,
    Int.ofNat 10651, Int.ofNat 12325, Int.negSucc 5223, Int.negSucc 1962, Int.ofNat 1551, Int.ofNat 89, Int.negSucc 290, Int.ofNat 47
],
  [
    Int.ofNat 16157, Int.negSucc 58225, Int.ofNat 33382, Int.negSucc 67556, Int.ofNat 36201, Int.negSucc 84384, Int.ofNat 39607, Int.negSucc 103897,
    Int.ofNat 41682, Int.negSucc 116746, Int.ofNat 40018, Int.negSucc 109017, Int.ofNat 32204, Int.negSucc 67037, Int.ofNat 16220, Int.ofNat 10317,
    Int.negSucc 9245, Int.ofNat 95834, Int.negSucc 42411, Int.ofNat 132721, Int.negSucc 70250, Int.ofNat 73091, Int.negSucc 60352, Int.negSucc 52185,
    Int.ofNat 16555, Int.negSucc 119449, Int.ofNat 111960, Int.negSucc 45714, Int.ofNat 78891, Int.ofNat 63795, Int.negSucc 102774, Int.ofNat 59636,
    Int.negSucc 120038, Int.negSucc 4458, Int.ofNat 125322, Int.negSucc 54467, Int.ofNat 65650, Int.negSucc 33475, Int.negSucc 153926, Int.ofNat 129330,
    Int.ofNat 99462, Int.negSucc 129793, Int.negSucc 25567, Int.ofNat 76303, Int.negSucc 6489, Int.negSucc 30370, Int.ofNat 9097, Int.ofNat 8429,
    Int.negSucc 4558, Int.negSucc 1507, Int.ofNat 1503, Int.ofNat 78, Int.negSucc 358, Int.ofNat 55, Int.ofNat 55, Int.negSucc 22
],
  [
    Int.ofNat 29191, Int.negSucc 39380, Int.ofNat 58127, Int.negSucc 43266, Int.ofNat 56595, Int.negSucc 50033, Int.ofNat 51602, Int.negSucc 57159,
    Int.ofNat 40121, Int.negSucc 59905, Int.ofNat 19795, Int.negSucc 51290, Int.negSucc 8381, Int.negSucc 24433, Int.negSucc 37352, Int.ofNat 20979,
    Int.negSucc 54377, Int.ofNat 69271, Int.negSucc 47958, Int.ofNat 85813, Int.negSucc 18934, Int.ofNat 38164, Int.ofNat 16378, Int.negSucc 55043,
    Int.ofNat 39752, Int.negSucc 100229, Int.ofNat 41608, Int.negSucc 20918, Int.ofNat 7461, Int.ofNat 87444, Int.negSucc 57988, Int.ofNat 45162,
    Int.negSucc 48682, Int.negSucc 64846, Int.ofNat 80304, Int.negSucc 22291, Int.ofNat 34155, Int.ofNat 35444, Int.negSucc 121374, Int.ofNat 16198,
    Int.ofNat 106636, Int.negSucc 45850, Int.negSucc 52211, Int.ofNat 37634, Int.ofNat 14925, Int.negSucc 18874, Int.negSucc 1364, Int.ofNat 6623,
    Int.negSucc 941, Int.negSucc 1681, Int.ofNat 576, Int.ofNat 293, Int.negSucc 185, Int.negSucc 22, Int.ofNat 36, Int.negSucc 3
],
  [
    Int.negSucc 6815, Int.ofNat 14149, Int.negSucc 13735, Int.ofNat 16033, Int.negSucc 13876, Int.ofNat 19393, Int.negSucc 13549, Int.ofNat 23176,
    Int.negSucc 12015, Int.ofNat 25359, Int.negSucc 8574, Int.ofNat 22946, Int.negSucc 3054, Int.ofNat 12987, Int.ofNat 3700, Int.negSucc 4719,
    Int.ofNat 9856, Int.negSucc 23994, Int.ofNat 13353, Int.negSucc 31631, Int.ofNat 12552, Int.negSucc 15982, Int.ofNat 5621, Int.ofNat 15807,
    Int.negSucc 8541, Int.ofNat 32108, Int.negSucc 21816, Int.ofNat 9529, Int.negSucc 11910, Int.negSucc 22517, Int.ofNat 23163, Int.negSucc 15263,
    Int.ofNat 24027, Int.ofNat 10875, Int.negSucc 29763, Int.ofNat 10944, Int.negSucc 14322, Int.negSucc 1079, Int.ofNat 40142, Int.negSucc 20131,
    Int.negSucc 30411, Int.ofNat 24896, Int.ofNat 11748, Int.negSucc 16329, Int.negSucc 1484, Int.ofNat 7117, Int.negSucc 1019, Int.negSucc 2195,
    Int.ofNat 768, Int.ofNat 471, Int.negSucc 295, Int.negSucc 57, Int.ofNat 78, Int.negSucc 3, Int.negSucc 13, Int.ofNat 3
],
  [
    Int.negSucc 2758, Int.ofNat 2992, Int.negSucc 5469, Int.ofNat 3217, Int.negSucc 5252, Int.ofNat 3597, Int.negSucc 4658, Int.ofNat 3962,
    Int.negSucc 3407, Int.ofNat 3998, Int.negSucc 1296, Int.ofNat 3246, Int.ofNat 1520, Int.ofNat 1250, Int.ofNat 4260, Int.negSucc 2001,
    Int.ofNat 5552, Int.negSucc 5398, Int.ofNat 4217, Int.negSucc 6416, Int.ofNat 603, Int.negSucc 2580, Int.negSucc 2925, Int.ofNat 4763,
    Int.negSucc 3862, Int.ofNat 8200, Int.negSucc 2163, Int.ofNat 1304, Int.ofNat 776, Int.negSucc 7954, Int.ofNat 4069, Int.negSucc 3580,
    Int.ofNat 2754, Int.ofNat 6749, Int.negSucc 5975, Int.ofNat 1265, Int.negSucc 2303, Int.negSucc 4395, Int.ofNat 9742, Int.ofNat 854,
    Int.negSucc 9265, Int.ofNat 2259, Int.ofNat 4994, Int.negSucc 2452, Int.negSucc 1700, Int.ofNat 1386, Int.ofNat 324, Int.negSucc 530,
    Int.ofNat 8, Int.ofNat 147, Int.negSucc 30, Int.negSucc 29, Int.ofNat 12, Int.ofNat 3, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 1232, Int.negSucc 2122, Int.ofNat 2469, Int.negSucc 2377, Int.ofNat 2451, Int.negSucc 2829, Int.ofNat 2319, Int.negSucc 3328,
    Int.ofNat 1941, Int.negSucc 3588, Int.ofNat 1204, Int.negSucc 3188, Int.ofNat 113, Int.negSucc 1711, Int.negSucc 1108, Int.ofNat 866,
    Int.negSucc 2031, Int.ofNat 3651, Int.negSucc 2225, Int.ofNat 4703, Int.negSucc 1557, Int.ofNat 2272, Int.negSucc 188, Int.negSucc 2597,
    Int.ofNat 1608, Int.negSucc 5043, Int.ofNat 2884, Int.negSucc 1317, Int.ofNat 1263, Int.ofNat 3888, Int.negSucc 3344, Int.ofNat 2347,
    Int.negSucc 3235, Int.negSucc 2341, Int.ofNat 4416, Int.negSucc 1476, Int.ofNat 2033, Int.ofNat 827, Int.negSucc 6223, Int.ofNat 2205,
    Int.ofNat 5015, Int.negSucc 3256, Int.negSucc 2163, Int.ofNat 2290, Int.ofNat 444, Int.negSucc 1049, Int.ofNat 66, Int.ofNat 339,
    Int.negSucc 90, Int.negSucc 78, Int.ofNat 39, Int.ofNat 11, Int.negSucc 11, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.ofNat 118, Int.negSucc 16, Int.ofNat 231, Int.negSucc 4, Int.ofNat 210, Int.ofNat 18, Int.ofNat 166, Int.ofNat 50,
    Int.ofNat 87, Int.ofNat 83, Int.negSucc 32, Int.ofNat 106, Int.negSucc 177, Int.ofNat 109, Int.negSucc 295, Int.ofNat 89,
    Int.negSucc 302, Int.ofNat 56, Int.negSucc 132, Int.ofNat 15, Int.ofNat 156, Int.negSucc 47, Int.ofNat 337, Int.negSucc 137,
    Int.ofNat 182, Int.negSucc 156, Int.negSucc 178, Int.ofNat 47, Int.negSucc 260, Int.ofNat 294, Int.ofNat 41, Int.ofNat 48,
    Int.ofNat 165, Int.negSucc 385, Int.ofNat 8, Int.ofNat 74, Int.negSucc 42, Int.ofNat 348, Int.negSucc 153, Int.negSucc 402,
    Int.ofNat 273, Int.ofNat 220, Int.negSucc 223, Int.negSucc 63, Int.ofNat 117, Int.ofNat 1, Int.negSucc 43, Int.ofNat 8,
    Int.ofNat 11, Int.negSucc 4, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 142, Int.ofNat 216, Int.negSucc 285, Int.ofNat 240, Int.negSucc 280, Int.ofNat 282, Int.negSucc 259, Int.ofNat 327,
    Int.negSucc 209, Int.ofNat 349, Int.negSucc 116, Int.ofNat 305, Int.ofNat 15, Int.ofNat 155, Int.ofNat 157, Int.negSucc 101,
    Int.ofNat 251, Int.negSucc 377, Int.ofNat 245, Int.negSucc 477, Int.ofNat 132, Int.negSucc 222, Int.negSucc 33, Int.ofNat 283,
    Int.negSucc 190, Int.ofNat 533, Int.negSucc 263, Int.ofNat 125, Int.negSucc 87, Int.negSucc 438, Int.ofNat 331, Int.negSucc 244,
    Int.ofNat 300, Int.ofNat 296, Int.negSucc 447, Int.ofNat 137, Int.negSucc 198, Int.negSucc 137, Int.ofNat 651, Int.negSucc 159,
    Int.negSucc 548, Int.ofNat 294, Int.ofNat 253, Int.negSucc 221, Int.negSucc 63, Int.ofNat 105, Int.ofNat 0, Int.negSucc 35,
    Int.ofNat 7, Int.ofNat 8, Int.negSucc 3, Int.negSucc 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def cd_LHA_l2a_c3_snd_p5 : List (List Int) := [
  [
    Int.ofNat 10, Int.negSucc 29, Int.ofNat 20, Int.negSucc 34, Int.ofNat 21, Int.negSucc 42, Int.ofNat 22, Int.negSucc 51,
    Int.ofNat 22, Int.negSucc 57, Int.ofNat 19, Int.negSucc 53, Int.ofNat 13, Int.negSucc 32, Int.ofNat 3, Int.ofNat 6,
    Int.negSucc 9, Int.ofNat 49, Int.negSucc 23, Int.ofNat 67, Int.negSucc 33, Int.ofNat 36, Int.negSucc 25, Int.negSucc 28,
    Int.ofNat 11, Int.negSucc 63, Int.ofNat 53, Int.negSucc 22, Int.ofNat 35, Int.ofNat 37, Int.negSucc 51, Int.ofNat 31,
    Int.negSucc 58, Int.negSucc 8, Int.ofNat 63, Int.negSucc 26, Int.ofNat 32, Int.negSucc 11, Int.negSucc 80, Int.ofNat 58,
    Int.ofNat 54, Int.negSucc 62, Int.negSucc 16, Int.ofNat 37, Int.negSucc 1, Int.negSucc 15, Int.ofNat 3, Int.ofNat 4,
    Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10, Int.negSucc 14, Int.ofNat 21, Int.negSucc 15, Int.ofNat 21, Int.negSucc 18, Int.ofNat 19, Int.negSucc 20,
    Int.ofNat 14, Int.negSucc 21, Int.ofNat 7, Int.negSucc 18, Int.negSucc 3, Int.negSucc 8, Int.negSucc 14, Int.ofNat 7,
    Int.negSucc 20, Int.ofNat 25, Int.negSucc 17, Int.ofNat 31, Int.negSucc 6, Int.ofNat 13, Int.ofNat 6, Int.negSucc 20,
    Int.ofNat 14, Int.negSucc 37, Int.ofNat 14, Int.negSucc 7, Int.ofNat 2, Int.ofNat 32, Int.negSucc 21, Int.ofNat 16,
    Int.negSucc 17, Int.negSucc 24, Int.ofNat 29, Int.negSucc 8, Int.ofNat 12, Int.ofNat 13, Int.negSucc 44, Int.ofNat 5,
    Int.ofNat 39, Int.negSucc 16, Int.negSucc 19, Int.ofNat 13, Int.ofNat 5, Int.negSucc 6, Int.negSucc 0, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 5, Int.negSucc 4, Int.ofNat 6, Int.negSucc 4, Int.ofNat 7,
    Int.negSucc 3, Int.ofNat 7, Int.negSucc 2, Int.ofNat 6, Int.negSucc 0, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 3, Int.negSucc 7, Int.ofNat 4, Int.negSucc 9, Int.ofNat 3, Int.negSucc 4, Int.ofNat 0, Int.ofNat 5,
    Int.negSucc 3, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 3, Int.negSucc 7, Int.ofNat 7, Int.negSucc 4,
    Int.ofNat 7, Int.ofNat 4, Int.negSucc 9, Int.ofNat 3, Int.negSucc 4, Int.negSucc 1, Int.ofNat 12, Int.negSucc 5,
    Int.negSucc 10, Int.ofNat 7, Int.ofNat 4, Int.negSucc 4, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def cd_LHA_l2a_c3_snd_p6 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

def cd_LHA_l2a_c3_snd_M : List (List Int) := cd_LHA_l2a_c3_snd_p0 ++ cd_LHA_l2a_c3_snd_p1 ++ cd_LHA_l2a_c3_snd_p2 ++ cd_LHA_l2a_c3_snd_p3 ++ cd_LHA_l2a_c3_snd_p4 ++ cd_LHA_l2a_c3_snd_p5 ++ cd_LHA_l2a_c3_snd_p6
def cd_LHA_l2a_c3_snd : List (List Int) × Nat := (cd_LHA_l2a_c3_snd_M, 1670339981)

def cd_LHA_l2a_c3 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LHA_l2a_c3_fst, cd_LHA_l2a_c3_snd)
theorem cert_cd_LHA_l2a_c3 :
    bTube2DPairEq (fBuildCdChunk false true 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      cd_LHA_l2a_c3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

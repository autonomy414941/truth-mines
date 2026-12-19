import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Cd_l2a6

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LL_l2a_c7_fst_p0 : List (List Int) := [
  [
    Int.ofNat 208430554825, Int.ofNat 12027878573, Int.negSucc 538066483784, Int.ofNat 224304030464, Int.ofNat 446927842609, Int.negSucc 489053816091, Int.negSucc 11221525213, Int.ofNat 297470179920,
    Int.negSucc 169766961666, Int.negSucc 20923902296, Int.ofNat 63945818311, Int.negSucc 27459877262, Int.ofNat 1376582849, Int.ofNat 3237076927, Int.negSucc 1565569310, Int.ofNat 392981303,
    Int.negSucc 60000299, Int.ofNat 5471100, Int.negSucc 285536, Int.negSucc 158135, Int.negSucc 209543, Int.negSucc 98284, Int.ofNat 60594, Int.ofNat 140001,
    Int.ofNat 192191, Int.negSucc 27090, Int.negSucc 252110, Int.negSucc 23934, Int.ofNat 137467, Int.negSucc 35186, Int.negSucc 13474, Int.ofNat 127749,
    Int.negSucc 4463, Int.negSucc 99317, Int.ofNat 37575, Int.negSucc 41724, Int.negSucc 391081, Int.negSucc 152287, Int.ofNat 1074855, Int.ofNat 1488986,
    Int.negSucc 838888, Int.negSucc 3618335, Int.negSucc 2590887, Int.ofNat 6874329, Int.negSucc 35788184, Int.ofNat 268671122, Int.negSucc 1095200213, Int.ofNat 3004812339,
    Int.negSucc 4859911762, Int.ofNat 1437157292, Int.ofNat 12872172767, Int.negSucc 34374148112, Int.ofNat 49999373719, Int.negSucc 51815647853, Int.ofNat 45227109246, Int.negSucc 39420774499
],
  [
    Int.ofNat 250029328452, Int.ofNat 91879429208, Int.negSucc 714761226232, Int.ofNat 129176965886, Int.ofNat 715656606993, Int.negSucc 539875810990, Int.negSucc 185470862642, Int.ofNat 418026224619,
    Int.negSucc 144322192767, Int.negSucc 84016937029, Int.ofNat 88378005338, Int.negSucc 22873492941, Int.negSucc 6793078461, Int.ofNat 7089953227, Int.negSucc 2633345138, Int.ofNat 586612760,
    Int.negSucc 82951014, Int.ofNat 7062912, Int.negSucc 299213, Int.negSucc 85880, Int.negSucc 132457, Int.negSucc 77407, Int.ofNat 20791, Int.ofNat 75571,
    Int.ofNat 133452, Int.ofNat 9237, Int.negSucc 156666, Int.negSucc 31296, Int.ofNat 75853, Int.negSucc 19443, Int.ofNat 9961, Int.ofNat 86795,
    Int.negSucc 24687, Int.negSucc 64411, Int.ofNat 41565, Int.negSucc 71823, Int.negSucc 313964, Int.ofNat 28074, Int.ofNat 974486, Int.ofNat 928503,
    Int.negSucc 1120974, Int.negSucc 2891954, Int.negSucc 1694602, Int.ofNat 8249026, Int.negSucc 51099913, Int.ofNat 371509563, Int.negSucc 1597930793, Int.ofNat 4717269359,
    Int.negSucc 8953627723, Int.ofNat 7936492176, Int.ofNat 7115803835, Int.negSucc 34478307593, Int.ofNat 58330394079, Int.negSucc 66068791731, Int.ofNat 61905827354, Int.negSucc 56756815954
],
  [
    Int.ofNat 245850720092, Int.ofNat 281966628899, Int.negSucc 874289072995, Int.negSucc 219095478554, Int.ofNat 1147875275738, Int.negSucc 415104534238, Int.negSucc 607943082201, Int.ofNat 562422806944,
    Int.ofNat 4871681137, Int.negSucc 228380304851, Int.ofNat 115773464701, Int.ofNat 2415334651, Int.negSucc 27571970225, Int.ofNat 14905498023, Int.negSucc 4458079106, Int.ofNat 861826745,
    Int.negSucc 108720083, Int.ofNat 8181646, Int.negSucc 187057, Int.ofNat 172406, Int.ofNat 163944, Int.ofNat 24070, Int.negSucc 107953, Int.negSucc 154228,
    Int.negSucc 109007, Int.ofNat 112342, Int.ofNat 206581, Int.negSucc 37169, Int.negSucc 145736, Int.ofNat 37205, Int.ofNat 74432, Int.negSucc 79061,
    Int.negSucc 72104, Int.ofNat 72067, Int.ofNat 32190, Int.negSucc 124487, Int.ofNat 75189, Int.ofNat 549040, Int.ofNat 179125, Int.negSucc 1208954,
    Int.negSucc 1385921, Int.ofNat 740211, Int.ofNat 1830577, Int.ofNat 8117874, Int.negSucc 70457173, Int.ofNat 487068743, Int.negSucc 2274243895, Int.ofNat 7391512803,
    Int.negSucc 16532557325, Int.ofNat 23174308292, Int.negSucc 13601141515, Int.negSucc 17186308114, Int.ofNat 53278445970, Int.negSucc 74642680266, Int.ofNat 79803769620, Int.negSucc 79234193301
],
  [
    Int.ofNat 272734965510, Int.ofNat 336475484636, Int.negSucc 991080023601, Int.negSucc 285816822311, Int.ofNat 1328276595513, Int.negSucc 446196097561, Int.negSucc 727002844086, Int.ofNat 642628383157,
    Int.ofNat 23539524776, Int.negSucc 271363913109, Int.ofNat 132000750134, Int.ofNat 5756697132, Int.negSucc 33168306722, Int.ofNat 17515704276, Int.negSucc 5176464558, Int.ofNat 991283499,
    Int.negSucc 123963918, Int.ofNat 9229130, Int.negSucc 194273, Int.ofNat 222994, Int.ofNat 218219, Int.ofNat 39080, Int.negSucc 135621, Int.negSucc 199330,
    Int.negSucc 150608, Int.ofNat 137384, Int.ofNat 273727, Int.negSucc 42023, Int.negSucc 188893, Int.ofNat 48232, Int.ofNat 90557, Int.negSucc 108019,
    Int.negSucc 85898, Int.ofNat 96677, Int.ofNat 34638, Int.negSucc 144755, Int.ofNat 130843, Int.ofNat 673503, Int.ofNat 102457, Int.negSucc 1603325,
    Int.negSucc 1572524, Int.ofNat 1263942, Int.ofNat 2462796, Int.ofNat 9006407, Int.negSucc 80658931, Int.ofNat 555375255, Int.negSucc 2609795759, Int.ofNat 8539935949,
    Int.negSucc 19295299676, Int.ofNat 27607505101, Int.negSucc 17633367903, Int.negSucc 17000404607, Int.ofNat 58600813719, Int.negSucc 84000738339, Int.ofNat 90869607141, Int.negSucc 90792910481
],
  [
    Int.ofNat 307959788823, Int.ofNat 197484259313, Int.negSucc 955818381202, Int.ofNat 6811448456, Int.ofNat 1076915825524, Int.negSucc 614031037856, Int.negSucc 415701445749, Int.ofNat 581491371184,
    Int.negSucc 113174654465, Int.negSucc 167623083761, Int.ofNat 121559036149, Int.negSucc 17213903880, Int.negSucc 17559974922, Int.ofNat 12223751331, Int.negSucc 4065752204, Int.ofNat 847939854,
    Int.negSucc 114119095, Int.ofNat 9243550, Int.negSucc 321390, Int.ofNat 7239, Int.negSucc 33700, Int.negSucc 51259, Int.negSucc 30887, Int.negSucc 7478,
    Int.ofNat 58668, Int.ofNat 56813, Int.negSucc 34282, Int.negSucc 41361, Int.negSucc 3516, Int.ofNat 834, Int.ofNat 40711, Int.ofNat 34564,
    Int.negSucc 51452, Int.negSucc 19755, Int.ofNat 47376, Int.negSucc 112165, Int.negSucc 217783, Int.ofNat 264018, Int.ofNat 857465, Int.ofNat 209947,
    Int.negSucc 1505522, Int.negSucc 1985064, Int.negSucc 548562, Int.ofNat 10163234, Int.negSucc 71832749, Int.ofNat 511166090, Int.negSucc 2277501430, Int.ofNat 7021631997,
    Int.negSucc 14428820018, Int.ofNat 16538564017, Int.negSucc 298939256, Int.negSucc 35111554385, Int.ofNat 70051248879, Int.negSucc 85635069210, Int.ofNat 84579677422, Int.negSucc 80214822758
],
  [
    Int.ofNat 303418150802, Int.ofNat 42567682364, Int.negSucc 805701768284, Int.ofNat 281264589617, Int.ofNat 708690252888, Int.negSucc 696792868127, Int.negSucc 71987213369, Int.ofNat 452831830506,
    Int.negSucc 227939922419, Int.negSucc 49521415779, Int.ofNat 96863337196, Int.negSucc 36717094349, Int.negSucc 728156774, Int.ofNat 5749830883, Int.negSucc 2523417001, Int.ofNat 609345365,
    Int.negSucc 90895193, Int.ofNat 8126164, Int.negSucc 401651, Int.negSucc 196614, Int.negSucc 266567, Int.negSucc 129974, Int.ofNat 71418, Int.ofNat 173918,
    Int.ofNat 248364, Int.negSucc 25933, Int.negSucc 319845, Int.negSucc 35678, Int.ofNat 171304, Int.negSucc 43856, Int.negSucc 11162, Int.ofNat 164469,
    Int.negSucc 12752, Int.negSucc 126872, Int.ofNat 53564, Int.negSucc 67783, Int.negSucc 519104, Int.negSucc 153501, Int.ofNat 1462818, Int.ofNat 1890074,
    Int.negSucc 1258290, Int.negSucc 4798655, Int.negSucc 3314345, Int.ofNat 10008030, Int.negSucc 54740867, Int.ofNat 407035534, Int.negSucc 1686246600, Int.ofNat 4734207182,
    Int.negSucc 8085367671, Int.ofNat 4102092963, Int.ofNat 16044791166, Int.negSucc 47853492028, Int.ofNat 72252317981, Int.negSucc 76695071552, Int.ofNat 68314154468, Int.negSucc 60449307966
],
  [
    Int.ofNat 253225501441, Int.ofNat 71621935296, Int.negSucc 704719762214, Int.ofNat 169539264092, Int.ofNat 675125864460, Int.negSucc 559723028319, Int.negSucc 140243768336, Int.ofNat 406438551282,
    Int.negSucc 162583882729, Int.negSucc 68787604834, Int.ofNat 86278522228, Int.negSucc 25951557881, Int.negSucc 4543207033, Int.ofNat 6293204847, Int.negSucc 2457998431, Int.ofNat 562233792,
    Int.negSucc 80974204, Int.ofNat 7014872, Int.negSucc 315023, Int.negSucc 115706, Int.negSucc 167054, Int.negSucc 89601, Int.ofNat 35417, Int.ofNat 102098,
    Int.ofNat 162026, Int.negSucc 2193, Int.negSucc 199003, Int.negSucc 30981, Int.ofNat 101464, Int.negSucc 25991, Int.ofNat 2859, Int.ofNat 106293,
    Int.negSucc 19653, Int.negSucc 80378, Int.ofNat 43068, Int.negSucc 66716, Int.negSucc 360915, Int.negSucc 29885, Int.ofNat 1074079, Int.ofNat 1177701,
    Int.negSucc 1103575, Int.negSucc 3329756, Int.negSucc 2107369, Int.ofNat 8353725, Int.negSucc 49492608, Int.ofNat 362639521, Int.negSucc 1539728489, Int.ofNat 4469653360,
    Int.negSucc 8203683646, Int.ofNat 6318840456, Int.ofNat 9510548269, Int.negSucc 36788623705, Int.ofNat 59532045496, Int.negSucc 65830920948, Int.ofNat 60579675091, Int.negSucc 54862281431
],
  [
    Int.ofNat 202562111165, Int.ofNat 259404835005, Int.negSucc 744584898496, Int.negSucc 229441210106, Int.ofNat 1008546044580, Int.negSucc 325653117898, Int.negSucc 561053251912, Int.ofNat 484791251855,
    Int.ofNat 24761600259, Int.negSucc 208772154675, Int.ofNat 99469584783, Int.ofNat 5510606819, Int.negSucc 25670342143, Int.ofNat 13402466274, Int.negSucc 3937262834, Int.ofNat 750366475,
    Int.negSucc 93415428, Int.ofNat 6915867, Int.negSucc 138974, Int.ofNat 178356, Int.ofNat 176661, Int.ofNat 33993, Int.negSucc 107094, Int.negSucc 159376,
    Int.negSucc 123770, Int.ofNat 107156, Int.ofNat 221182, Int.negSucc 31528, Int.negSucc 151217, Int.ofNat 38615, Int.ofNat 70462, Int.negSucc 88379,
    Int.negSucc 66169, Int.ofNat 78517, Int.ofNat 25295, Int.negSucc 110181, Int.ofNat 116215, Int.ofNat 526072, Int.ofNat 37463, Int.negSucc 1296023,
    Int.negSucc 1181991, Int.ofNat 1116454, Int.ofNat 2002537, Int.ofNat 6689452, Int.negSucc 60908174, Int.ofNat 418519219, Int.negSucc 1973174386, Int.ofNat 6479188471,
    Int.negSucc 14713995067, Int.ofNat 21266473186, Int.negSucc 14117838926, Int.negSucc 11797412089, Int.ofNat 43321046542, Int.negSucc 62867835543, Int.ofNat 68428303155, Int.negSucc 68594158324
]
]

private def cd_LL_l2a_c7_fst_p1 : List (List Int) := [
  [
    Int.ofNat 183957028134, Int.ofNat 378567735841, Int.negSucc 804149072618, Int.negSucc 466637331524, Int.ofNat 1247358817952, Int.negSucc 209370636201, Int.negSucc 827083023591, Int.ofNat 553225665614,
    Int.ofNat 132015953749, Int.negSucc 298368421585, Int.ofNat 111878070462, Int.ofNat 23589740297, Int.negSucc 38902480911, Int.ofNat 18091844824, Int.negSucc 4970086924, Int.ofNat 894126516,
    Int.negSucc 105098688, Int.ofNat 7203533, Int.negSucc 46250, Int.ofNat 353637, Int.ofNat 379958, Int.ofNat 105627, Int.negSucc 193067, Int.negSucc 315273,
    Int.negSucc 291661, Int.ofNat 174366, Int.ofNat 469968, Int.negSucc 33404, Int.negSucc 301732, Int.ofNat 77097, Int.ofNat 112222, Int.negSucc 202942,
    Int.negSucc 95782, Int.ofNat 172343, Int.ofNat 16494, Int.negSucc 140255, Int.ofNat 392012, Int.ofNat 866848, Int.negSucc 547323, Int.negSucc 2760378,
    Int.negSucc 1285110, Int.ofNat 3688166, Int.ofNat 4427963, Int.ofNat 6080040, Int.negSucc 70395483, Int.ofNat 470942060, Int.negSucc 2316533243, Int.ofNat 7938432227,
    Int.negSucc 19129590600, Int.ofNat 30782609600, Int.negSucc 28191381020, Int.ofNat 1759485280, Int.ofNat 36299726204, Int.negSucc 64315272724, Int.ofNat 76270713105, Int.negSucc 79774297446
],
  [
    Int.ofNat 171387233241, Int.ofNat 273967295408, Int.negSucc 678747530958, Int.negSucc 292542749485, Int.ofNat 979624888529, Int.negSucc 242622476879, Int.negSucc 595711772924, Int.ofNat 453224384037,
    Int.ofNat 62686366455, Int.negSucc 218088748882, Int.ofNat 92370473182, Int.ofNat 11744384918, Int.negSucc 27660110148, Int.ofNat 13595735544, Int.negSucc 3862661559, Int.ofNat 715924293,
    Int.negSucc 86759834, Int.ofNat 6203157, Int.negSucc 87117, Int.ofNat 223939, Int.ofNat 233121, Int.ofNat 57247, Int.negSucc 127120, Int.negSucc 199830,
    Int.negSucc 173028, Int.ofNat 120025, Int.ofNat 289682, Int.negSucc 28494, Int.negSucc 190590, Int.ofNat 48687, Int.ofNat 77996, Int.negSucc 121524,
    Int.negSucc 69585, Int.ofNat 104933, Int.ofNat 18934, Int.negSucc 108540, Int.ofNat 207489, Int.ofNat 593372, Int.negSucc 189822, Int.negSucc 1699910,
    Int.negSucc 1080741, Int.ofNat 1963648, Int.ofNat 2688630, Int.ofNat 5661834, Int.negSucc 57281062, Int.ofNat 388731192, Int.negSucc 1869392058, Int.ofNat 6264828170,
    Int.negSucc 14646993879, Int.ofNat 22363905018, Int.negSucc 17801861073, Int.negSucc 5228828014, Int.ofNat 35494541143, Int.negSucc 55944138104, Int.ofNat 63280233043, Int.negSucc 64698201259
],
  [
    Int.ofNat 114916192420, Int.ofNat 54285716521, Int.negSucc 339301142107, Int.ofNat 37593611878, Int.ofNat 356871361801, Int.negSucc 240849858868, Int.negSucc 112021474835, Int.ofNat 201654421699,
    Int.negSucc 57096504933, Int.negSucc 47786810950, Int.ofNat 42436151085, Int.negSucc 8945781014, Int.negSucc 4436727137, Int.ofNat 3757830253, Int.negSucc 1327895659, Int.ofNat 287546952,
    Int.negSucc 39833807, Int.ofNat 3324009, Int.negSucc 130779, Int.negSucc 23310, Int.negSucc 42368, Int.negSucc 29273, Int.ofNat 1477, Int.ofNat 20354,
    Int.ofNat 46220, Int.ofNat 10742, Int.negSucc 49314, Int.negSucc 14786, Int.ofNat 21000, Int.negSucc 5392, Int.ofNat 8645, Int.ofNat 29547,
    Int.negSucc 14355, Int.negSucc 21084, Int.ofNat 18557, Int.negSucc 36399, Int.negSucc 120145, Int.ofNat 45712, Int.ofNat 398865, Int.ofNat 293237,
    Int.negSucc 533061, Int.negSucc 1103678, Int.negSucc 558834, Int.ofNat 3791764, Int.negSucc 24757771, Int.ofNat 178411490, Int.negSucc 778660370, Int.ofNat 2341332474,
    Int.negSucc 4601467157, Int.ofNat 4614809454, Int.ofNat 1974469676, Int.negSucc 14794844555, Int.ofNat 26552750069, Int.negSucc 30974878809, Int.ofNat 29643828635, Int.negSucc 27560011482
],
  [
    Int.ofNat 6874883502, Int.negSucc 40591229268, Int.ofNat 18930392690, Int.ofNat 81431887382, Int.negSucc 80268075296, Int.negSucc 40889516293, Int.ofNat 90659375238, Int.negSucc 22568902883,
    Int.negSucc 36996137548, Int.ofNat 30489402635, Int.negSucc 4066608455, Int.negSucc 6233231178, Int.ofNat 4514278296, Int.negSucc 1590312276, Int.ofNat 348084044, Int.negSucc 48002963,
    Int.ofNat 3829463, Int.negSucc 84085, Int.negSucc 32338, Int.negSucc 60156, Int.negSucc 69838, Int.negSucc 24671, Int.ofNat 29462, Int.ofNat 53501,
    Int.ofNat 57724, Int.negSucc 22980, Int.negSucc 85453, Int.ofNat 578, Int.ofNat 51660, Int.negSucc 13208, Int.negSucc 14270, Int.ofNat 39380,
    Int.ofNat 10083, Int.negSucc 32238, Int.ofNat 3096, Int.ofNat 10145, Int.negSucc 95016, Int.negSucc 116557, Int.ofNat 202096, Int.ofNat 502994,
    Int.ofNat 33009, Int.negSucc 885926, Int.negSucc 833433, Int.ofNat 225308, Int.ofNat 3142735, Int.negSucc 17184226, Int.ofNat 114250983, Int.negSucc 489770998,
    Int.ofNat 1492835038, Int.negSucc 3240325325, Int.ofNat 4830477831, Int.negSucc 4709291619, Int.ofNat 2521271003, Int.ofNat 361040179, Int.negSucc 2557883188, Int.ofNat 3710530702
],
  [
    Int.negSucc 106031079069, Int.ofNat 62981187315, Int.ofNat 211886822932, Int.negSucc 238916020607, Int.negSucc 67184743345, Int.ofNat 290526845015, Int.negSucc 147754377483, Int.negSucc 96737340046,
    Int.ofNat 139292581646, Int.negSucc 41920097662, Int.negSucc 22118463400, Int.ofNat 22950564786, Int.negSucc 8234173062, Int.ofNat 1214305212, Int.ofNat 122547234, Int.negSucc 97135703,
    Int.ofNat 20730520, Int.negSucc 2337227, Int.ofNat 183896, Int.ofNat 173067, Int.ofNat 212682, Int.ofNat 86124, Int.negSucc 77125, Int.negSucc 153632,
    Int.negSucc 184397, Int.ofNat 51016, Int.ofNat 258296, Int.ofNat 9869, Int.negSucc 149380, Int.ofNat 38210, Int.ofNat 30162, Int.negSucc 124273,
    Int.negSucc 14976, Int.ofNat 99350, Int.negSucc 22245, Int.ofNat 1802, Int.ofNat 337385, Int.ofNat 265501, Int.negSucc 827729, Int.negSucc 1522645,
    Int.ofNat 324455, Int.ofNat 3133034, Int.ofNat 2578995, Int.negSucc 3494633, Int.ofNat 10917609, Int.negSucc 92766137, Int.ofNat 303630024, Int.negSucc 535811720,
    Int.negSucc 314657231, Int.ofNat 4811547505, Int.negSucc 13975953940, Int.ofNat 23514310781, Int.negSucc 26905489898, Int.ofNat 22869283567, Int.negSucc 16180414354, Int.ofNat 11606332100
],
  [
    Int.negSucc 183555024336, Int.ofNat 174719485854, Int.ofNat 308023928419, Int.negSucc 532248806860, Int.ofNat 35962161840, Int.ofNat 542623362591, Int.negSucc 401673941894, Int.negSucc 115570822269,
    Int.ofNat 291453622753, Int.negSucc 122540126277, Int.negSucc 28392491004, Int.ofNat 48268915814, Int.negSucc 21416646937, Int.ofNat 4821995835, Int.negSucc 428475378, Int.negSucc 70449192,
    Int.ofNat 26578396, Int.negSucc 3622100, Int.ofNat 355085, Int.ofNat 387656, Int.ofNat 469034, Int.ofNat 183438, Int.negSucc 177530, Int.negSucc 344304,
    Int.negSucc 401572, Int.ofNat 123715, Int.ofNat 570774, Int.ofNat 14893, Int.negSucc 334127, Int.ofNat 85455, Int.ofNat 74373, Int.negSucc 271495,
    Int.negSucc 42323, Int.ofNat 218407, Int.negSucc 41485, Int.negSucc 15345, Int.ofNat 715669, Int.ofNat 638374, Int.negSucc 1699992, Int.negSucc 3363338,
    Int.ofNat 464431, Int.ofNat 6652303, Int.ofNat 5663366, Int.negSucc 6047412, Int.ofNat 11971344, Int.negSucc 118848325, Int.ofNat 284626081, Int.ofNat 16213932,
    Int.negSucc 3194139498, Int.ofNat 13598610562, Int.negSucc 31255571801, Int.ofNat 46436969908, Int.negSucc 47974934535, Int.ofNat 36272286954, Int.negSucc 21520374223, Int.ofNat 12061608857
],
  [
    Int.negSucc 230104512351, Int.ofNat 77981928959, Int.ofNat 512353775817, Int.negSucc 412465599863, Int.negSucc 281861508323, Int.ofNat 595034206282, Int.negSucc 190290687705, Int.negSucc 256306806692,
    Int.ofNat 257325472234, Int.negSucc 46322231995, Int.negSucc 56844769430, Int.ofNat 42177108084, Int.negSucc 11469768060, Int.ofNat 204904277, Int.ofNat 838376033, Int.negSucc 298106021,
    Int.ofNat 53306736, Int.negSucc 5451006, Int.ofNat 366261, Int.ofNat 296906, Int.ofNat 371440, Int.ofNat 156217, Int.negSucc 128044, Int.negSucc 263401,
    Int.negSucc 326586, Int.ofNat 79085, Int.ofNat 450076, Int.ofNat 23377, Int.negSucc 256691, Int.ofNat 65669, Int.ofNat 45658, Int.negSucc 219333,
    Int.negSucc 17851, Int.ofNat 174130, Int.negSucc 45616, Int.ofNat 20410, Int.ofNat 614584, Int.ofNat 416457, Int.negSucc 1557661, Int.negSucc 2654398,
    Int.ofNat 791018, Int.ofNat 5701398, Int.ofNat 4525687, Int.negSucc 7585972, Int.ofNat 29884033, Int.negSucc 238617124, Int.ofNat 874272867, Int.negSucc 2006114360,
    Int.ofNat 1684538068, Int.ofNat 5733594246, Int.negSucc 24020536295, Int.ofNat 45909504464, Int.negSucc 57140357002, Int.ofNat 52594586375, Int.negSucc 40913472129, Int.ofNat 32363378667
],
  [
    Int.negSucc 292371506195, Int.negSucc 205867558084, Int.ofNat 923883747240, Int.ofNat 26730899788, Int.negSucc 1065008132271, Int.ofNat 571848010166, Int.ofNat 435478335621, Int.negSucc 566577410872,
    Int.ofNat 93367368822, Int.ofNat 173119677263, Int.negSucc 118175281417, Int.ofNat 13953653746, Int.ofNat 18675027158, Int.negSucc 12366005431, Int.ofNat 4039193300, Int.negSucc 832356450,
    Int.ofNat 110947240, Int.negSucc 8894286, Int.ofNat 294844, Int.negSucc 31509, Int.ofNat 3777, Int.ofNat 39055, Int.ofNat 41639, Int.ofNat 29020,
    Int.negSucc 32656, Int.negSucc 63841, Int.negSucc 2042, Int.ofNat 39881, Int.ofNat 24470, Int.negSucc 6194, Int.negSucc 44850, Int.negSucc 17045,
    Int.ofNat 53436, Int.ofNat 5768, Int.negSucc 44146, Int.ofNat 111654, Int.ofNat 169937, Int.negSucc 300668, Int.negSucc 739337, Int.ofNat 4206,
    Int.ofNat 1456525, Int.ofNat 1540840, Int.ofNat 185393, Int.negSucc 9649436, Int.ofNat 70135293, Int.negSucc 496971337, Int.ofNat 2229649240, Int.negSucc 6930274015,
    Int.ofNat 14439750569, Int.negSucc 17175677214, Int.ofNat 2259471864, Int.ofNat 31730982471, Int.negSucc 66114344357, Int.ofNat 82228674081, Int.negSucc 82114349725, Int.ofNat 78401418756
]
]

private def cd_LL_l2a_c7_fst_p2 : List (List Int) := [
  [
    Int.negSucc 335089761172, Int.negSucc 399816468542, Int.ofNat 1205510465562, Int.ofNat 326621930953, Int.negSucc 1600463833305, Int.ofNat 556415878876, Int.ofNat 863041493391, Int.negSucc 778817569164,
    Int.negSucc 18514007405, Int.ofNat 323069864726, Int.negSucc 160132640413, Int.negSucc 5306883483, Int.ofNat 39270164105, Int.negSucc 20957732673, Int.ofNat 6227448349, Int.negSucc 1197709795,
    Int.ofNat 150380113, Int.negSucc 11251475, Int.ofNat 246287, Int.negSucc 255765, Int.negSucc 247251, Int.negSucc 40911, Int.ofNat 157524, Int.ofNat 228698,
    Int.ofNat 168008, Int.negSucc 161473, Int.negSucc 310739, Int.ofNat 51178, Int.ofNat 216458, Int.negSucc 55266, Int.negSucc 106678, Int.ofNat 121059,
    Int.ofNat 102146, Int.negSucc 109180, Int.negSucc 43173, Int.ofNat 174031, Int.negSucc 133538, Int.negSucc 790513, Int.negSucc 181121, Int.ofNat 1819437,
    Int.ofNat 1911932, Int.negSucc 1298809, Int.negSucc 2777921, Int.negSucc 11065047, Int.ofNat 97666762, Int.negSucc 673715736, Int.ofNat 3156621361, Int.negSucc 10297200480,
    Int.ofNat 23158761440, Int.negSucc 32829533766, Int.ofNat 20204380150, Int.ofNat 22072372298, Int.negSucc 72287668631, Int.ofNat 102519436895, Int.negSucc 110302547726, Int.ofNat 109889720850
],
  [
    Int.negSucc 365123403978, Int.negSucc 356791734425, Int.ofNat 1242991233335, Int.ofNat 213458250722, Int.negSucc 1561115359393, Int.ofNat 653921460892, Int.ofNat 765256377682, Int.negSucc 786322377773,
    Int.ofNat 40232710468, Int.ofNat 292037537460, Int.negSucc 162603036322, Int.ofNat 4467423625, Int.ofNat 34191902569, Int.negSucc 19571000948, Int.ofNat 6016549945, Int.negSucc 1187763711,
    Int.ofNat 152683048, Int.negSucc 11750952, Int.ofNat 312460, Int.negSucc 172985, Int.negSucc 148342, Int.negSucc 3349, Int.ofNat 118803, Int.ofNat 155145,
    Int.ofNat 84203, Int.negSucc 133451, Int.negSucc 190178, Int.ofNat 53133, Int.ofNat 145189, Int.negSucc 37040, Int.negSucc 89639, Int.ofNat 64250,
    Int.ofNat 91617, Int.negSucc 63243, Int.negSucc 50614, Int.ofNat 167462, Int.ofNat 12484, Int.negSucc 646776, Int.negSucc 517972, Int.ofNat 1109255,
    Int.ofNat 1966551, Int.ofNat 59658, Int.negSucc 1587817, Int.negSucc 12054031, Int.ofNat 98102828, Int.negSucc 683987984, Int.ofNat 3150227323, Int.negSucc 10087131527,
    Int.ofNat 22053862768, Int.negSucc 29446497825, Int.ofNat 13538433754, Int.ofNat 30929843150, Int.negSucc 80444591359, Int.ofNat 107725240276, Int.negSucc 112397384591, Int.ofNat 110098365845
],
  [
    Int.negSucc 187552964783, Int.negSucc 88754726920, Int.ofNat 553907669026, Int.negSucc 61074483932, Int.negSucc 582805534339, Int.ofNat 392993248406, Int.ofNat 183174636361, Int.negSucc 329240217699,
    Int.ofNat 93066964531, Int.ofNat 78110670537, Int.negSucc 69282875406, Int.ofNat 14580017504, Int.ofNat 7258105429, Int.negSucc 6139549784, Int.ofNat 2168758005, Int.negSucc 469532785,
    Int.ofNat 65034234, Int.negSucc 5426070, Int.ofNat 213356, Int.ofNat 37835, Int.ofNat 68910, Int.ofNat 47695, Int.negSucc 2306, Int.negSucc 33033,
    Int.negSucc 75241, Int.negSucc 17617, Int.ofNat 80192, Int.ofNat 24138, Int.negSucc 34095, Int.ofNat 8755, Int.negSucc 14162, Int.negSucc 48090,
    Int.ofNat 23468, Int.ofNat 34301, Int.negSucc 30281, Int.ofNat 59451, Int.ofNat 195776, Int.negSucc 75030, Int.negSucc 650348, Int.negSucc 476862,
    Int.ofNat 870231, Int.ofNat 1798381, Int.ofNat 909221, Int.negSucc 6188486, Int.ofNat 40423217, Int.negSucc 291281700, Int.ofNat 1271411442, Int.negSucc 3823491959,
    Int.ofNat 7516269610, Int.negSucc 7544260127, Int.negSucc 3205750516, Int.ofNat 24132846030, Int.negSucc 43333022667, Int.ofNat 50561497907, Int.negSucc 48396637419, Int.ofNat 44999325470
],
  [
    Int.negSucc 128197223723, Int.negSucc 37686063011, Int.ofNat 358046326441, Int.negSucc 83253083838, Int.negSucc 345094945285, Int.ofNat 282501853699, Int.ofNat 74168492427, Int.negSucc 206889720842,
    Int.ofNat 81216223301, Int.ofNat 35909695546, Int.negSucc 43894122704, Int.ofNat 12952691921, Int.ofNat 2455609415, Int.negSucc 3245061924, Int.ofNat 1258295169, Int.negSucc 286757308,
    Int.ofNat 41195987, Int.negSucc 3560539, Int.ofNat 158685, Int.ofNat 56664, Int.ofNat 82381, Int.ofNat 44615, Int.negSucc 16974, Int.negSucc 49986,
    Int.negSucc 80238, Int.ofNat 341, Int.ofNat 98061, Int.ofNat 15732, Int.negSucc 49726, Int.ofNat 12739, Int.negSucc 1929, Int.negSucc 52587,
    Int.ofNat 10305, Int.ofNat 39684, Int.negSucc 21738, Int.ofNat 34177, Int.ofNat 179857, Int.ofNat 11247, Int.negSucc 537958, Int.negSucc 580418,
    Int.ofNat 560805, Int.ofNat 1659025, Int.ofNat 1040831, Int.negSucc 4229183, Int.ofNat 25206493, Int.negSucc 184495617, Int.ofNat 784733700, Int.negSucc 2283295223,
    Int.ofNat 4210725448, Int.negSucc 3313416462, Int.negSucc 4661397137, Int.ofNat 18500027842, Int.negSucc 30108163691, Int.ofNat 33399444245, Int.negSucc 30809878193, Int.ofNat 27948867301
],
  [
    Int.ofNat 311595284697, Int.ofNat 59828291870, Int.negSucc 841834526020, Int.ofNat 259740258977, Int.ofNat 765140165709, Int.negSucc 705838257438, Int.negSucc 109713286228, Int.ofNat 477765336608,
    Int.negSucc 221740137711, Int.negSucc 63113497361, Int.ofNat 101901673035, Int.negSucc 35612248743, Int.negSucc 2504608265, Int.ofNat 6571956052, Int.negSucc 2748564433, Int.ofNat 649734175,
    Int.negSucc 95628299, Int.ofNat 8449164, Int.negSucc 403465, Int.negSucc 180314, Int.negSucc 249013, Int.negSucc 125052, Int.ofNat 62546, Int.ofNat 159388,
    Int.ofNat 234856, Int.negSucc 17949, Int.negSucc 298140, Int.negSucc 37178, Int.ofNat 157394, Int.negSucc 40301, Int.negSucc 6027, Int.ofNat 155077,
    Int.negSucc 17118, Int.negSucc 118905, Int.ofNat 54277, Int.negSucc 74139, Int.negSucc 500811, Int.negSucc 113791, Int.ofNat 1436729, Int.ofNat 1762580,
    Int.negSucc 1316055, Int.negSucc 4626618, Int.negSucc 3109618, Int.ofNat 10278311, Int.negSucc 57915686, Int.ofNat 428244541, Int.negSucc 1790807311, Int.ofNat 5093298735,
    Int.negSucc 8953157975, Int.ofNat 5505134286, Int.ofNat 14745127157, Int.negSucc 47737528715, Int.ofNat 73856680999, Int.negSucc 79575828207, Int.ofNat 71747247143, Int.negSucc 64048287719
],
  [
    Int.ofNat 831972076, Int.negSucc 263557146829, Int.ofNat 233738876573, Int.ofNat 477025294614, Int.negSucc 609249449456, Int.negSucc 161181298536, Int.ofNat 585391734513, Int.negSucc 207061896228,
    Int.negSucc 202597652634, Int.ofNat 200441041926, Int.negSucc 39463074479, Int.negSucc 34372226247, Int.ofNat 28746082268, Int.negSucc 10901507651, Int.ofNat 2564481728, Int.negSucc 390515048,
    Int.ofNat 37116715, Int.negSucc 1679523, Int.negSucc 148548, Int.negSucc 353969, Int.negSucc 405535, Int.negSucc 138209, Int.ofNat 176870, Int.ofNat 314946,
    Int.ofNat 331238, Int.negSucc 142155, Int.negSucc 497105, Int.ofNat 8702, Int.ofNat 303633, Int.negSucc 77621, Int.negSucc 88970, Int.ofNat 226675,
    Int.ofNat 65779, Int.negSucc 186662, Int.ofNat 12091, Int.ofNat 73932, Int.negSucc 529680, Int.negSucc 717917, Int.ofNat 1076021, Int.ofNat 2924984,
    Int.ofNat 386896, Int.negSucc 4944532, Int.negSucc 4820782, Int.ofNat 18210, Int.ofNat 27660706, Int.negSucc 166437336, Int.ofNat 962733362, Int.negSucc 3775272020,
    Int.ofNat 10612377782, Int.negSucc 21138576735, Int.ofNat 28386980180, Int.negSucc 23132215992, Int.ofNat 5808230462, Int.ofNat 13106764650, Int.negSucc 25863957716, Int.ofNat 32068440417
],
  [
    Int.ofNat 815370267432, Int.ofNat 348607688909, Int.negSucc 2374736269686, Int.ofNat 332790282368, Int.ofNat 2447361287734, Int.negSucc 1731002215509, Int.negSucc 713617260171, Int.ofNat 1401918975096,
    Int.negSucc 433130629850, Int.negSucc 311246478515, Int.ofNat 295589343108, Int.negSucc 68226461548, Int.negSucc 27493115227, Int.ofNat 25149018753, Int.negSucc 9065258998, Int.ofNat 1985854085,
    Int.negSucc 277452494, Int.ofNat 23348979, Int.negSucc 948376, Int.negSucc 214413, Int.negSucc 356762, Int.negSucc 226824, Int.ofNat 34984, Int.ofNat 188032,
    Int.ofNat 373797, Int.ofNat 56519, Int.negSucc 418725, Int.negSucc 103695, Int.ofNat 191049, Int.negSucc 49010, Int.ofNat 49008, Int.ofNat 241025,
    Int.negSucc 92732, Int.negSucc 175442, Int.ofNat 133331, Int.negSucc 247990, Int.negSucc 925739, Int.ofNat 224836, Int.ofNat 2978760, Int.ofNat 2485562,
    Int.negSucc 3728118, Int.negSucc 8514901, Int.negSucc 4632447, Int.ofNat 26902604, Int.negSucc 171807962, Int.ofNat 1242653853, Int.negSucc 5390705086, Int.ofNat 16087182530,
    Int.negSucc 31174125956, Int.ofNat 29810455115, Int.ofNat 17940369737, Int.negSucc 108164511704, Int.ofNat 189179030648, Int.negSucc 217930602998, Int.ofNat 206720261998, Int.negSucc 191077361811
],
  [
    Int.negSucc 354634730215, Int.negSucc 57702069831, Int.ofNat 948816319251, Int.negSucc 314383967764, Int.negSucc 846741949031, Int.ofNat 809609015690, Int.ofNat 101792410598, Int.negSucc 535549001569,
    Int.ofNat 260326975056, Int.ofNat 63927387408, Int.negSucc 114411446254, Int.ofNat 41881700940, Int.ofNat 1717741726, Int.negSucc 7049519516, Int.ofNat 3026886874, Int.negSucc 724025343,
    Int.ofNat 107364658, Int.negSucc 9549154, Int.ofNat 465004, Int.ofNat 219147, Int.ofNat 299360, Int.ofNat 147757, Int.negSucc 78147, Int.negSucc 193795,
    Int.negSucc 280322, Int.ofNat 26028, Int.ofNat 358874, Int.ofNat 41966, Int.negSucc 191081, Int.ofNat 48922, Int.ofNat 10364, Int.negSucc 185411,
    Int.ofNat 16889, Int.ofNat 142671, Int.negSucc 62245, Int.ofNat 81459, Int.ofNat 590803, Int.ofNat 157781, Int.negSucc 1677422, Int.negSucc 2121093,
    Int.ofNat 1482455, Int.ofNat 5459995, Int.ofNat 3728743, Int.negSucc 11697650, Int.ofNat 64819469, Int.negSucc 480793851, Int.ofNat 2000045850, Int.negSucc 5647540136,
    Int.ofNat 9770768419, Int.negSucc 5432128029, Int.negSucc 17898669888, Int.ofNat 55237682714, Int.negSucc 84279283896, Int.ofNat 90042569069, Int.negSucc 80630864753, Int.ofNat 71624840069
]
]

private def cd_LL_l2a_c7_fst_p3 : List (List Int) := [
  [
    Int.ofNat 1323026489629, Int.ofNat 1141637089011, Int.negSucc 4368684319393, Int.negSucc 500366780910, Int.ofNat 5306230704944, Int.negSucc 2460818927617, Int.negSucc 2437113631851, Int.ofNat 2729794749521,
    Int.negSucc 261601403604, Int.negSucc 943181916063, Int.ofNat 566411148188, Int.negSucc 35840202015, Int.negSucc 107409405659, Int.ofNat 64655284659, Int.negSucc 20326470306, Int.ofNat 4078975076,
    Int.negSucc 531820887, Int.ofNat 41603762, Int.negSucc 1216752, Int.ofNat 424143, Int.ofNat 305392, Int.negSucc 66913, Int.negSucc 329173, Int.negSucc 381841,
    Int.negSucc 115560, Int.ofNat 402085, Int.ofNat 404560, Int.negSucc 187481, Int.negSucc 352248, Int.ofNat 89773, Int.ofNat 273807, Int.negSucc 103086,
    Int.negSucc 294237, Int.ofNat 122322, Int.ofNat 190252, Int.negSucc 564299, Int.negSucc 348158, Int.ofNat 1932161, Int.ofNat 2491603, Int.negSucc 2345078,
    Int.negSucc 6901971, Int.negSucc 3043989, Int.ofNat 2994277, Int.ofNat 43672551, Int.negSucc 339528432, Int.ofNat 2382353072, Int.negSucc 10860149143, Int.ofNat 34378458695,
    Int.negSucc 73814071543, Int.ofNat 94571504834, Int.negSucc 32803751959, Int.negSucc 125263998038, Int.ofNat 294708411543, Int.negSucc 382706493580, Int.ofNat 392333801826, Int.negSucc 380457800990
],
  [
    Int.negSucc 1504217297931, Int.negSucc 679461764272, Int.ofNat 4413497709458, Int.negSucc 548300967384, Int.negSucc 4599196327297, Int.ofNat 3171448627345, Int.ofNat 1397209275561, Int.negSucc 2615007739266,
    Int.ofNat 771214356490, Int.ofNat 601840448660, Int.negSucc 550786874698, Int.ofNat 121142567253, Int.ofNat 54682246493, Int.negSucc 47900266386, Int.ofNat 17078239736, Int.negSucc 3717610692,
    Int.ofNat 517001880, Int.negSucc 43309385, Int.ofNat 1729269, Int.ofNat 346843, Int.ofNat 602372, Int.ofNat 399452, Int.negSucc 40189, Int.negSucc 303545,
    Int.negSucc 644032, Int.negSucc 123850, Int.ofNat 704082, Int.ofNat 192513, Int.negSucc 310669, Int.ofNat 79734, Int.negSucc 102669, Int.negSucc 413471,
    Int.ofNat 180146, Int.ofNat 297982, Int.negSucc 244327, Int.ofNat 467715, Int.ofNat 1635022, Int.negSucc 513673, Int.negSucc 5347549, Int.negSucc 4183012,
    Int.ofNat 6931534, Int.ofNat 15028856, Int.ofNat 7882895, Int.negSucc 49631929, Int.ofNat 320789031, Int.negSucc 2315574723, Int.ofNat 10078245489, Int.negSucc 30200188112,
    Int.ofNat 58976581782, Int.negSucc 57910110483, Int.negSucc 29190517100, Int.ofNat 196374731666, Int.negSucc 348229420229, Int.ofNat 403879738984, Int.negSucc 384953686503, Int.ofNat 356947397075
],
  [
    Int.ofNat 1570096490746, Int.ofNat 875753572166, Int.negSucc 4755815255084, Int.ofNat 271517048140, Int.ofNat 5186647649488, Int.negSucc 3209752590827, Int.negSucc 1828254367265, Int.ofNat 2861097998553,
    Int.negSucc 677426735063, Int.negSucc 754881245925, Int.ofNat 600001564899, Int.negSucc 104802586690, Int.negSucc 75234138122, Int.ofNat 56893367158, Int.negSucc 19450276005, Int.ofNat 4128129210,
    Int.negSucc 563244638, Int.ofNat 46281021, Int.negSucc 1711878, Int.negSucc 138811, Int.negSucc 373083, Int.negSucc 329880, Int.negSucc 69636, Int.ofNat 118223,
    Int.ofNat 463462, Int.ofNat 219014, Int.negSucc 421506, Int.negSucc 206503, Int.ofNat 132800, Int.negSucc 34277, Int.ofNat 163340, Int.ofNat 288698,
    Int.negSucc 229604, Int.negSucc 193357, Int.ofNat 247484, Int.negSucc 535012, Int.negSucc 1372987, Int.ofNat 989335, Int.ofNat 4904680, Int.ofNat 2522094,
    Int.negSucc 7481649, Int.negSucc 12572456, Int.negSucc 5189117, Int.ofNat 51811456, Int.negSucc 352403450, Int.ofNat 2522813524, Int.negSucc 11130609032, Int.ofNat 33915469715,
    Int.negSucc 68276217571, Int.ofNat 73804386434, Int.ofNat 12567797607, Int.negSucc 190448012172, Int.ofNat 359937295331, Int.negSucc 429979116660, Int.ofNat 418266978778, Int.negSucc 392939187831
],
  [
    Int.negSucc 2999493730253, Int.negSucc 2053987196776, Int.ofNat 9426352677419, Int.ofNat 169392441642, Int.negSucc 10791565899765, Int.ofNat 5901757839879, Int.ofNat 4338738967088, Int.negSucc 5766766234278,
    Int.ofNat 1002336443233, Int.ofNat 1731911071049, Int.negSucc 1203636160473, Int.ofNat 150697834078, Int.ofNat 185261842540, Int.negSucc 124461772043, Int.ofNat 40872755848, Int.negSucc 8452962170,
    Int.ofNat 1130002482, Int.negSucc 90873497, Int.ofNat 3057320, Int.negSucc 245455, Int.ofNat 127868, Int.ofNat 431028, Int.ofNat 388294, Int.ofNat 228495,
    Int.negSucc 407801, Int.negSucc 623686, Int.ofNat 88286, Int.ofNat 407216, Int.ofNat 184312, Int.negSucc 46492, Int.negSucc 440545, Int.negSucc 224675,
    Int.ofNat 533722, Int.ofNat 100199, Int.negSucc 455533, Int.ofNat 1129167, Int.ofNat 1859709, Int.negSucc 2926658, Int.negSucc 7820994, Int.negSucc 599627,
    Int.ofNat 14856831, Int.ofNat 16893386, Int.ofNat 2961255, Int.negSucc 98993329, Int.ofNat 713408634, Int.negSucc 5061635490, Int.ofNat 22661428202, Int.negSucc 70265007649,
    Int.ofNat 145798950217, Int.negSucc 171552448088, Int.ofNat 16940782920, Int.ofNat 330597608435, Int.negSucc 679514408568, Int.ofNat 840667599299, Int.negSucc 836691354265, Int.ofNat 797238567145
],
  [
    Int.ofNat 2417918707252, Int.ofNat 1322963285468, Int.negSucc 7300884769135, Int.ofNat 464515901783, Int.ofNat 7927811470040, Int.negSucc 4958470075118, Int.negSucc 2758443406959, Int.ofNat 4385748705930,
    Int.negSucc 1062895423664, Int.negSucc 1142967546793, Int.ofNat 920121609812, Int.negSucc 164731869588, Int.negSucc 113059218302, Int.ofNat 86551413349, Int.negSucc 29702612919, Int.ofNat 6319043415,
    Int.negSucc 863746760, Int.ofNat 71106144, Int.negSucc 2650621, Int.negSucc 248188, Int.negSucc 613966, Int.negSucc 521436, Int.negSucc 90032, Int.ofNat 212689,
    Int.ofNat 745917, Int.ofNat 323439, Int.negSucc 697441, Int.negSucc 317154, Int.ofNat 234037, Int.negSucc 60334, Int.ofNat 242878, Int.ofNat 466623,
    Int.negSucc 347175, Int.negSucc 315913, Int.ofNat 382284, Int.negSucc 816689, Int.negSucc 2165824, Int.ofNat 1453676, Int.ofNat 7657523, Int.ofNat 4168351,
    Int.negSucc 11483580, Int.negSucc 19841635, Int.negSucc 8459777, Int.ofNat 79787757, Int.negSucc 539985969, Int.ofNat 3868765918, Int.negSucc 17046710182, Int.ofNat 51860220414,
    Int.negSucc 104108322413, Int.ofNat 111597460708, Int.ofNat 22114637193, Int.negSucc 295526498410, Int.ofNat 554842980741, Int.negSucc 660862637806, Int.ofNat 641585918411, Int.negSucc 601979416598
],
  [
    Int.negSucc 2877845260451, Int.negSucc 1747688362849, Int.ofNat 8844506204246, Int.negSucc 240259383435, Int.negSucc 9836996160552, Int.ofNat 5797104025819, Int.ofNat 3667525901213, Int.negSucc 5356718969111,
    Int.ofNat 1132499477125, Int.ofNat 1492037460371, Int.negSucc 1121221397819, Int.ofNat 173570525308, Int.ofNat 153435216621, Int.negSucc 110181003603, Int.ofNat 37040398300, Int.negSucc 7778458036,
    Int.ofNat 1052572255, Int.negSucc 85748734, Int.ofNat 3058027, Int.ofNat 63405, Int.ofNat 465037, Int.ofNat 530134, Int.ofNat 223127, Int.negSucc 46727,
    Int.negSucc 670824, Int.negSucc 478227, Int.ofNat 504380, Int.ofNat 383258, Int.negSucc 79556, Int.ofNat 20938, Int.negSucc 347458, Int.negSucc 406888,
    Int.ofNat 456415, Int.ofNat 253707, Int.negSucc 447160, Int.ofNat 1020688, Int.ofNat 2231049, Int.negSucc 2201156, Int.negSucc 8410434, Int.negSucc 3044669,
    Int.ofNat 13924164, Int.ofNat 20378858, Int.ofNat 6910548, Int.negSucc 94970715, Int.ofNat 660954989, Int.negSucc 4714649313, Int.ofNat 20924241815, Int.negSucc 64211480828,
    Int.ofNat 130891933491, Int.negSucc 146707889077, Int.negSucc 7716758554, Int.ofNat 336642396223, Int.negSucc 656700432060, Int.ofNat 795310577068, Int.negSucc 780725900735, Int.ofNat 737644101400
],
  [
    Int.ofNat 3450436321954, Int.ofNat 2298195341152, Int.negSucc 10785710539355, Int.negSucc 78199509768, Int.ofNat 12264252474084, Int.negSucc 6828039216327, Int.negSucc 4847581965823, Int.ofNat 6582715034856,
    Int.negSucc 1202500844834, Int.negSucc 1943154166403, Int.ofNat 1374858688515, Int.negSucc 181748560699, Int.negSucc 206072132607, Int.ofNat 140499094624, Int.negSucc 46387678871, Int.ofNat 9627710193,
    Int.negSucc 1290733708, Int.ofNat 104118519, Int.negSucc 3553074, Int.ofNat 195784, Int.negSucc 246249, Int.negSucc 529596, Int.negSucc 403393, Int.negSucc 185817,
    Int.ofNat 550080, Int.ofNat 682647, Int.negSucc 223111, Int.negSucc 466281, Int.negSucc 137761, Int.ofNat 34497, Int.ofNat 484990, Int.ofNat 313867,
    Int.negSucc 597840, Int.negSucc 160901, Int.ofNat 526944, Int.negSucc 1280770, Int.negSucc 2268694, Int.ofNat 3190899, Int.ofNat 9259390, Int.ofNat 1404986,
    Int.negSucc 16994784, Int.negSucc 20641079, Int.negSucc 4585083, Int.ofNat 113873682, Int.negSucc 813849871, Int.ofNat 5781557060, Int.negSucc 25831381623, Int.ofNat 79900678887,
    Int.negSucc 165113349165, Int.ofNat 192162880194, Int.negSucc 12544985995, Int.negSucc 385933648186, Int.ofNat 783046519240, Int.negSucc 963791163859, Int.ofNat 956097862836, Int.negSucc 909199243666
],
  [
    Int.negSucc 1940270740379, Int.negSucc 1311766455351, Int.ofNat 6082475408731, Int.ofNat 79070381657, Int.negSucc 6941551296416, Int.ofNat 3827848148368, Int.ofNat 2769076352207, Int.negSucc 3716983705114,
    Int.ofNat 661313692147, Int.ofNat 1107467670329, Int.negSucc 776046798192, Int.ofNat 99676392705, Int.ofNat 117998300652, Int.negSucc 79810852046, Int.ofNat 26274502221, Int.negSucc 5442815157,
    Int.ofNat 728567001, Int.negSucc 58673982, Int.ofNat 1987121, Int.negSucc 136139, Int.ofNat 108641, Int.ofNat 287647, Int.ofNat 239858, Int.ofNat 127664,
    Int.negSucc 284965, Int.negSucc 394341, Int.ofNat 88892, Int.ofNat 262850, Int.ofNat 99808, Int.negSucc 25110, Int.negSucc 279277, Int.negSucc 159824,
    Int.ofNat 341031, Int.ofNat 76748, Int.negSucc 295434, Int.ofNat 725672, Int.ofNat 1236817, Int.negSucc 1847201, Int.negSucc 5127798, Int.negSucc 574890,
    Int.ofNat 9585378, Int.ofNat 11243610, Int.ofNat 2223722, Int.negSucc 64034835, Int.ofNat 459698575, Int.negSucc 3263468573, Int.ofNat 14596950395, Int.negSucc 45209414020,
    Int.ofNat 93631257224, Int.negSucc 109616822956, Int.ofNat 9143063287, Int.ofNat 215325580853, Int.negSucc 439914144437, Int.ofNat 542946400088, Int.negSucc 539558681913, Int.ofNat 513641999447
]
]

private def cd_LL_l2a_c7_fst_p4 : List (List Int) := [
  [
    Int.ofNat 1659814421898, Int.ofNat 1187619304995, Int.negSucc 5261862970320, Int.negSucc 185880290620, Int.ofNat 6089925387594, Int.negSucc 3235010086325, Int.negSucc 2514204016139, Int.ofNat 3231427838725,
    Int.negSucc 515580593292, Int.negSucc 997185835682, Int.ofNat 673736559039, Int.negSucc 76760110681, Int.negSucc 108079500806, Int.ofNat 70985018077, Int.negSucc 23115055064, Int.ofNat 4753451368,
    Int.negSucc 632533135, Int.ofNat 50615461, Int.negSucc 1663286, Int.ofNat 204207, Int.ofNat 7562, Int.negSucc 211844, Int.negSucc 249051, Int.negSucc 187283,
    Int.ofNat 161707, Int.ofNat 372616, Int.ofNat 47154, Int.negSucc 227041, Int.negSucc 160647, Int.ofNat 40722, Int.ofNat 260990, Int.ofNat 80558,
    Int.negSucc 308076, Int.negSucc 19398, Int.ofNat 249765, Int.negSucc 639181, Int.negSucc 926891, Int.ofNat 1758329, Int.ofNat 4120453, Int.negSucc 233103,
    Int.negSucc 8296771, Int.negSucc 8394096, Int.negSucc 707700, Int.ofNat 54781215, Int.negSucc 400156033, Int.ofNat 2833349029, Int.negSucc 12727199861, Int.ofNat 39615127893,
    Int.negSucc 82737561547, Int.ofNat 99023112147, Int.negSucc 14858165071, Int.negSucc 178490921339, Int.ofNat 374933962952, Int.negSucc 467772459149, Int.ofNat 468035929031, Int.negSucc 447400398732
],
  [
    Int.negSucc 806198048535, Int.negSucc 792794378022, Int.ofNat 2749011397216, Int.ofNat 480337159935, Int.negSucc 3458539747094, Int.ofNat 1440852703800, Int.ofNat 1700786154215, Int.negSucc 1740156132463,
    Int.ofNat 85009996130, Int.ofNat 648621352110, Int.negSucc 359782266129, Int.ofNat 9215192403, Int.ofNat 76040600490, Int.negSucc 43419792265, Int.ofNat 13333324734, Int.negSucc 2630026619,
    Int.ofNat 337834041, Int.negSucc 25978507, Int.ofNat 687125, Int.negSucc 388646, Int.negSucc 335208, Int.negSucc 10005, Int.ofNat 265665, Int.ofNat 348517,
    Int.ofNat 192182, Int.negSucc 297352, Int.negSucc 429314, Int.ofNat 117485, Int.ofNat 326320, Int.negSucc 83253, Int.negSucc 199609, Int.ofNat 146149,
    Int.ofNat 203539, Int.negSucc 143169, Int.negSucc 111532, Int.ofNat 371163, Int.ofNat 17563, Int.negSucc 1441678, Int.negSucc 1123392, Int.ofNat 2504540,
    Int.ofNat 4349567, Int.ofNat 38348, Int.negSucc 3597037, Int.negSucc 26615661, Int.ofNat 217139153, Int.negSucc 1513428608, Int.ofNat 6974067349, Int.negSucc 22344272639,
    Int.ofNat 48896635518, Int.negSucc 65418798036, Int.ofNat 30429755504, Int.ofNat 67858031439, Int.negSucc 177516655435, Int.ofNat 238111139197, Int.negSucc 248668433182, Int.ofNat 243709241018
],
  [
    Int.negSucc 1417182688296, Int.negSucc 509939830718, Int.ofNat 4041614569110, Int.negSucc 751760881960, Int.negSucc 4031264497599, Int.ofNat 3066598754080, Int.ofNat 1027189289920, Int.negSucc 2360837433884,
    Int.ofNat 826330159880, Int.ofNat 467968432525, Int.negSucc 499299227059, Int.ofNat 131057261115, Int.ofNat 37321870783, Int.negSucc 39737545986, Int.ofNat 14820271172, Int.negSucc 3308838176,
    Int.ofNat 468635811, Int.negSucc 39963097, Int.ofNat 1702025, Int.ofNat 501306, Int.ofNat 767420, Int.ofNat 444415, Int.negSucc 125110, Int.negSucc 441273,
    Int.negSucc 770005, Int.negSucc 46520, Int.ofNat 908392, Int.ofNat 177029, Int.negSucc 442403, Int.ofNat 113393, Int.negSucc 52808, Int.negSucc 501262,
    Int.ofNat 137222, Int.ofNat 372747, Int.negSucc 236089, Int.ofNat 404052, Int.ofNat 1801284, Int.negSucc 129636, Int.negSucc 5567520, Int.negSucc 5382844,
    Int.ofNat 6337711, Int.ofNat 16594502, Int.ofNat 9802909, Int.negSucc 46755647, Int.ofNat 288494458, Int.negSucc 2098853050, Int.ofNat 9017411832, Int.negSucc 26582069755,
    Int.ofNat 50312597667, Int.negSucc 44115155805, Int.negSucc 41497937282, Int.ofNat 196370816834, Int.negSucc 330851126952, Int.ofNat 373934836144, Int.negSucc 349815415826, Int.ofNat 320376319660
],
  [
    Int.ofNat 2178478483969, Int.ofNat 1161270900476, Int.negSucc 6550440656641, Int.ofNat 473936032373, Int.ofNat 7071618599109, Int.negSucc 4485979379584, Int.negSucc 2417139049833, Int.ofNat 3927199857527,
    Int.negSucc 981142458914, Int.negSucc 1006442043845, Int.ofNat 824381271569, Int.negSucc 152406953624, Int.negSucc 98517948575, Int.ofNat 76710048155, Int.negSucc 26462015658, Int.ofNat 5647647693,
    Int.negSucc 773864018, Int.ofNat 63866654, Int.negSucc 2405295, Int.negSucc 264738, Int.negSucc 600272, Int.negSucc 485841, Int.negSucc 60557, Int.ofNat 228221,
    Int.ofNat 710517, Int.ofNat 274875, Int.negSucc 686120, Int.negSucc 284723, Int.ofNat 246138, Int.negSucc 63378, Int.ofNat 208477, Int.ofNat 446740,
    Int.negSucc 305137, Int.negSucc 306310, Int.ofNat 345817, Int.negSucc 727190, Int.negSucc 2012820, Int.ofNat 1226230, Int.ofNat 7023964, Int.ofNat 4095336,
    Int.negSucc 10300967, Int.negSucc 18450615, Int.negSucc 8181946, Int.ofNat 71885508, Int.negSucc 483276316, Int.ofNat 3466154479, Int.negSucc 15246050864, Int.ofNat 46283812076,
    Int.negSucc 92561241781, Int.ofNat 98085125980, Int.ofNat 23222851086, Int.negSucc 268937817255, Int.ofNat 500551146737, Int.negSucc 593869465843, Int.ofNat 575019836466, Int.negSucc 538615980506
],
  [
    Int.negSucc 2851994526852, Int.negSucc 1705948406076, Int.ofNat 8741756137297, Int.negSucc 285137181103, Int.negSucc 9688270850781, Int.ofNat 5760760501920, Int.ofNat 3576747572373, Int.negSucc 5288028783584,
    Int.ofNat 1142273899972, Int.ofNat 1458825542620, Int.negSucc 1107226139319, Int.ofNat 175396137038, Int.ofNat 149217731066, Int.negSucc 108113068487, Int.ofNat 36453719048, Int.negSucc 7669853520,
    Int.ofNat 1039426998, Int.negSucc 84810407, Int.ofNat 3045120, Int.ofNat 97741, Int.ofNat 500840, Int.ofNat 538986, Int.ofNat 203674, Int.negSucc 77365,
    Int.negSucc 697445, Int.negSucc 459898, Int.ofNat 548858, Int.ofNat 378946, Int.negSucc 108783, Int.ofNat 28404, Int.negSucc 335553, Int.negSucc 425576,
    Int.ofNat 445815, Int.ofNat 269829, Int.negSucc 444323, Int.ofNat 1004200, Int.ofNat 2263180, Int.negSucc 2110522, Int.negSucc 8440760, Int.negSucc 3305687,
    Int.ofNat 13760536, Int.ofNat 20682836, Int.ofNat 7323687, Int.negSucc 94116713, Int.ofNat 652271188, Int.negSucc 4655751206, Int.ofNat 20640747810, Int.negSucc 63260553532,
    Int.ofNat 128665881599, Int.negSucc 143301254285, Int.negSucc 10446661152, Int.ofNat 335890081617, Int.negSucc 651355577031, Int.ofNat 786851340489, Int.negSucc 771140012792, Int.ofNat 727834563624
],
  [
    Int.ofNat 3634086524074, Int.ofNat 2207689575568, Int.negSucc 11169333759360, Int.ofNat 302052801130, Int.ofNat 12423688000577, Int.negSucc 7320020401490, Int.negSucc 4632929870053, Int.ofNat 6764946578881,
    Int.negSucc 1429528979509, Int.negSucc 1884680831654, Int.ofNat 1415968331094, Int.negSucc 219084879844, Int.negSucc 193835989806, Int.ofNat 139165173037, Int.negSucc 46781134080, Int.ofNat 9823589312,
    Int.negSucc 1329272883, Int.ofNat 108286615, Int.negSucc 3861201, Int.negSucc 79071, Int.negSucc 586099, Int.negSucc 669054, Int.negSucc 282259, Int.ofNat 58120,
    Int.ofNat 846172, Int.ofNat 604296, Int.negSucc 635523, Int.negSucc 483995, Int.ofNat 99608, Int.negSucc 26222, Int.ofNat 439014, Int.ofNat 513173,
    Int.negSucc 576537, Int.negSucc 319851, Int.ofNat 564632, Int.negSucc 1289114, Int.negSucc 2815836, Int.ofNat 2781598, Int.ofNat 10617510, Int.ofNat 3836521,
    Int.negSucc 17584261, Int.negSucc 25720126, Int.negSucc 8712945, Int.ofNat 119927182, Int.negSucc 834719358, Int.ofNat 5954038787, Int.negSucc 26425447886, Int.ofNat 81095672892,
    Int.negSucc 165317732207, Int.ofNat 185319441512, Int.ofNat 9664703734, Int.negSucc 425040597751, Int.ofNat 829252610720, Int.negSucc 1004340116734, Int.ofNat 985958757318, Int.negSucc 931573329305
],
  [
    Int.negSucc 2581734058916, Int.negSucc 1873886112011, Int.ofNat 8208309565944, Int.ofNat 337208338690, Int.negSucc 9534192577699, Int.ofNat 5015768822769, Int.ofNat 3969804098618, Int.negSucc 5047307897638,
    Int.ofNat 781560730157, Int.ofNat 1571308755547, Int.negSucc 1051964759862, Int.ofNat 115935267319, Int.ofNat 171013141646, Int.negSucc 111514837550, Int.ofNat 36213587983, Int.negSucc 7433282254,
    Int.ofNat 987636951, Int.negSucc 78900896, Int.ofNat 2572247, Int.negSucc 353314, Int.negSucc 52633, Int.ofNat 315592, Int.ofNat 405220, Int.ofNat 323057,
    Int.negSucc 218152, Int.negSucc 593925, Int.negSucc 123445, Int.ofNat 354037, Int.ofNat 280484, Int.negSucc 71165, Int.negSucc 414932, Int.negSucc 102463,
    Int.ofNat 485838, Int.ofNat 11363, Int.negSucc 387287, Int.ofNat 1001688, Int.ofNat 1388386, Int.negSucc 2807408, Int.negSucc 6300867, Int.ofNat 657366,
    Int.ofNat 12944502, Int.ofNat 12558592, Int.ofNat 614983, Int.negSucc 85209572, Int.ofNat 625224682, Int.negSucc 4424007822, Int.ofNat 19894003117, Int.negSucc 62001240695,
    Int.ofNat 129766614783, Int.negSucc 156159379513, Int.ofNat 25972479791, Int.ofNat 275308865220, Int.negSucc 582619138900, Int.ofNat 728934345090, Int.negSucc 730629826955, Int.ofNat 699156832914
],
  [
    Int.ofNat 1029586517639, Int.ofNat 1174050058966, Int.negSucc 3655322409938, Int.negSucc 905285094736, Int.ofNat 4791405672619, Int.negSucc 1742494672350, Int.negSucc 2530908164405, Int.ofNat 2349983850273,
    Int.ofNat 15204953760, Int.negSucc 951261985851, Int.ofNat 483819924536, Int.ofNat 9233228883, Int.negSucc 114727628018, Int.ofNat 62141114308, Int.negSucc 18603612764, Int.ofNat 3599111891,
    Int.negSucc 454342198, Int.ofNat 34219740, Int.negSucc 787163, Int.ofNat 712920, Int.ofNat 676158, Int.ofNat 97255, Int.negSucc 447545, Int.negSucc 637796,
    Int.negSucc 448001, Int.ofNat 466816, Int.ofNat 852364, Int.negSucc 155431, Int.negSucc 602520, Int.ofNat 153815, Int.ofNat 309421, Int.negSucc 325277,
    Int.negSucc 300270, Int.ofNat 297015, Int.ofNat 135117, Int.negSucc 519428, Int.ofNat 301290, Int.ofNat 2280838, Int.ofNat 777735, Int.negSucc 4987795,
    Int.negSucc 5793991, Int.ofNat 2973006, Int.ofNat 7542377, Int.ofNat 33996220, Int.negSucc 294348645, Int.ofNat 2035460692, Int.negSucc 9499306741, Int.ofNat 30857089344,
    Int.negSucc 68962273219, Int.ofNat 96506378658, Int.negSucc 56230283474, Int.negSucc 72565556255, Int.ofNat 223266618555, Int.negSucc 312249865171, Int.ofNat 333536083283, Int.negSucc 330991690044
]
]

private def cd_LL_l2a_c7_fst_p5 : List (List Int) := [
  [
    Int.ofNat 190099360809, Int.negSucc 310910680168, Int.negSucc 202709827573, Int.ofNat 785965471597, Int.negSucc 338494303625, Int.negSucc 640472386275, Int.ofNat 704625201123, Int.ofNat 17020825559,
    Int.negSucc 401394932728, Int.ofNat 225771138028, Int.ofNat 9822961218, Int.negSucc 66881919678, Int.ofNat 36349824045, Int.negSucc 10374916740, Int.ofNat 1711166428, Int.negSucc 120343054,
    Int.negSucc 9108748, Int.ofNat 2912439, Int.negSucc 440420, Int.negSucc 575679, Int.negSucc 685281, Int.negSucc 257925, Int.ofNat 270941, Int.ofNat 511578,
    Int.ofNat 578817, Int.negSucc 198158, Int.negSucc 835709, Int.negSucc 11086, Int.ofNat 495465, Int.negSucc 126702, Int.negSucc 120863, Int.ofNat 392678,
    Int.ofNat 76272, Int.negSucc 318027, Int.ofNat 48851, Int.ofNat 52424, Int.negSucc 1001558, Int.negSucc 1014780, Int.ofNat 2288984, Int.ofNat 4922389,
    Int.negSucc 288591, Int.negSucc 9320098, Int.negSucc 8236914, Int.ofNat 6258472, Int.ofNat 1309470, Int.ofNat 40500463, Int.ofNat 182025441, Int.negSucc 1883979268,
    Int.ofNat 8549669633, Int.negSucc 24507955373, Int.ofNat 46339872728, Int.negSucc 59429533860, Int.ofNat 52450559970, Int.negSucc 31001682741, Int.ofNat 9447266424, Int.ofNat 3396225003
],
  [
    Int.negSucc 2062202695725, Int.negSucc 884692911214, Int.ofNat 6008782046038, Int.negSucc 836247207139, Int.negSucc 6196743118578, Int.ofNat 4376166400513, Int.ofNat 1811533228922, Int.negSucc 3548055103835,
    Int.ofNat 1093153045050, Int.ofNat 789480597089, Int.negSucc 748046259981, Int.ofNat 172164744628, Int.ofNat 69862467096, Int.negSucc 63730459745, Int.ofNat 22956833657, Int.negSucc 5027018712,
    Int.ofNat 702148296, Int.negSucc 59072743, Int.ofNat 2396915, Int.ofNat 538253, Int.ofNat 897690, Int.ofNat 572103, Int.negSucc 86464, Int.negSucc 471976,
    Int.negSucc 941623, Int.negSucc 144566, Int.ofNat 1053362, Int.ofNat 262363, Int.negSucc 479736, Int.ofNat 123071, Int.negSucc 124964, Int.negSucc 607012,
    Int.ofNat 235286, Int.ofNat 441596, Int.negSucc 337081, Int.ofNat 628054, Int.ofNat 2335317, Int.negSucc 576833, Int.negSucc 7521536, Int.negSucc 6253079,
    Int.ofNat 9433465, Int.ofNat 21479300, Int.ofNat 11661316, Int.negSucc 68041122, Int.ofNat 434847261, Int.negSucc 3144783099, Int.ofNat 13644996563, Int.negSucc 40730290512,
    Int.ofNat 78965700740, Int.negSucc 75636713584, Int.negSucc 45050753211, Int.ofNat 273303076148, Int.negSucc 478400230801, Int.ofNat 551333503894, Int.negSucc 523126015550, Int.ofNat 483633135554
],
  [
    Int.ofNat 3408674695714, Int.ofNat 1778398089783, Int.negSucc 10214919141739, Int.ofNat 811375809112, Int.ofNat 10975407747409, Int.negSucc 7042576121212, Int.negSucc 3696276280673, Int.ofNat 6114374878207,
    Int.negSucc 1564801607624, Int.negSucc 1545385039522, Int.ofNat 1284089781030, Int.negSucc 243495107024, Int.negSucc 149937763729, Int.ofNat 118428364738, Int.negSucc 41028331930, Int.ofNat 8779414832,
    Int.negSucc 1205391528, Int.ofNat 99682991, Int.negSucc 3785187, Int.negSucc 466041, Int.negSucc 998583, Int.negSucc 780403, Int.negSucc 68858, Int.ofNat 403191,
    Int.ofNat 1160200, Int.ofNat 409273, Int.negSucc 1146308, Int.negSucc 444217, Int.ofNat 429570, Int.negSucc 110528, Int.ofNat 313169, Int.ofNat 732174,
    Int.negSucc 467802, Int.negSucc 506593, Int.ofNat 542853, Int.negSucc 1126974, Int.negSucc 3226896, Int.ofNat 1813521, Int.ofNat 11147556, Int.ofNat 6835955,
    Int.negSucc 16060754, Int.negSucc 29592564, Int.negSucc 13507592, Int.ofNat 112478212, Int.negSucc 752108223, Int.ofNat 5398948057, Int.negSucc 23713773101, Int.ofNat 71865224571,
    Int.negSucc 143272235899, Int.ofNat 150374224283, Int.ofNat 40491215646, Int.negSucc 424179493509, Int.ofNat 784036833971, Int.negSucc 927278195360, Int.ofNat 895917605374, Int.negSucc 838050085104
],
  [
    Int.negSucc 2853933613958, Int.negSucc 1915215617727, Int.ofNat 8933924192945, Int.ofNat 90557402624, Int.negSucc 10177248104213, Int.ofNat 5638971232618, Int.ofNat 4041361697180, Int.negSucc 5456029884179,
    Int.ofNat 983641541337, Int.ofNat 1618124744187, Int.negSucc 1139335215254, Int.ofNat 148466216001, Int.ofNat 172008903715, Int.negSucc 116803146370, Int.ofNat 38508008928, Int.negSucc 7984605054,
    Int.ofNat 1069625172, Int.negSucc 86211238, Int.ofNat 2930816, Int.negSucc 181140, Int.ofNat 181684, Int.ofNat 430551, Int.ofNat 343255, Int.ofNat 170779,
    Int.negSucc 437023, Int.negSucc 572353, Int.ofNat 157578, Int.ofNat 386149, Int.ofNat 130417, Int.negSucc 32744, Int.negSucc 405978, Int.negSucc 247315,
    Int.ofNat 498063, Int.ofNat 122961, Int.negSucc 435198, Int.ofNat 1063381, Int.ofNat 1847786, Int.negSucc 2678249, Int.negSucc 7600404, Int.negSucc 1003450,
    Int.ofNat 14077978, Int.ofNat 16804760, Int.ofNat 3530986, Int.negSucc 94187989, Int.ofNat 674664637, Int.negSucc 4791159953, Int.ofNat 21418278129, Int.negSucc 66293482776,
    Int.ofNat 137146789167, Int.negSucc 160091403546, Int.ofNat 11916230556, Int.ofNat 317964676538, Int.negSucc 647370596261, Int.ofNat 797896954423, Int.negSucc 792225553551, Int.ofNat 753770592216
],
  [
    Int.ofNat 1491904452772, Int.ofNat 1533492458226, Int.negSucc 5146575650718, Int.negSucc 1008803712798, Int.ofNat 6554073791534, Int.negSucc 2626256660488, Int.negSucc 3294827658365, Int.ofNat 3272684437754,
    Int.negSucc 106458740017, Int.negSucc 1250806426512, Int.ofNat 675796216072, Int.negSucc 8423667476, Int.negSucc 147955086156, Int.ofNat 83099136734, Int.negSucc 25321364669, Int.ofNat 4965729234,
    Int.negSucc 634585150, Int.ofNat 48502862, Int.negSucc 1234428, Int.ofNat 808199, Int.ofNat 722246, Int.ofNat 53226, Int.negSucc 536110, Int.negSucc 724128,
    Int.negSucc 438874, Int.ofNat 586040, Int.ofNat 919413, Int.negSucc 219627, Int.negSucc 680204, Int.ofNat 173578, Int.ofNat 391780, Int.negSucc 327418,
    Int.negSucc 393231, Int.ofNat 311855, Int.ofNat 203388, Int.negSucc 705516, Int.ofNat 100512, Int.ofNat 2848551, Int.ofNat 1808957, Int.negSucc 5369955,
    Int.negSucc 8147350, Int.ofNat 1170735, Int.ofNat 7868041, Int.ofNat 49255759, Int.negSucc 408828076, Int.ofNat 2842854592, Int.negSucc 13149390922, Int.ofNat 42302913345,
    Int.negSucc 93163083407, Int.ofNat 126385768489, Int.negSucc 63448238415, Int.negSucc 119782665155, Int.ofNat 327089663999, Int.negSucc 443988175484, Int.ofNat 466731332265, Int.negSucc 459110967200
],
  [
    Int.negSucc 287998785904, Int.negSucc 796973039725, Int.ofNat 1441771039151, Int.ofNat 1099561317352, Int.negSucc 2426391827430, Int.ofNat 204381707197, Int.ofNat 1748580144322, Int.negSucc 1027512083406,
    Int.negSucc 363170850681, Int.ofNat 622526867234, Int.negSucc 205935717661, Int.negSucc 63485371360, Int.ofNat 83179015283, Int.negSucc 36782944107, Int.ofNat 9773389960, Int.negSucc 1703691693,
    Int.ofNat 193491422, Int.negSucc 12596252, Int.negSucc 41834, Int.negSucc 827487, Int.negSucc 908499, Int.negSucc 272178, Int.ofNat 439151, Int.ofNat 737237,
    Int.ofNat 712736, Int.negSucc 383071, Int.negSucc 1120253, Int.ofNat 59116, Int.ofNat 707279, Int.negSucc 180750, Int.negSucc 244604, Int.ofNat 493002,
    Int.ofNat 200949, Int.negSucc 414175, Int.negSucc 16569, Int.ofNat 277008, Int.negSucc 1023023, Int.negSucc 1913038, Int.ofNat 1687477, Int.ofNat 6583865,
    Int.ofNat 2314381, Int.negSucc 9594969, Int.negSucc 10660449, Int.negSucc 9525921, Int.ofNat 131757511, Int.negSucc 867117329, Int.ofNat 4376224693, Int.negSucc 15363386855,
    Int.ofNat 38188556516, Int.negSucc 64579556809, Int.ofNat 66096100634, Int.negSucc 20575942399, Int.negSucc 52483240156, Int.ofNat 111008625718, Int.negSucc 139592336438, Int.ofNat 149868032152
],
  [
    Int.negSucc 1152635578922, Int.negSucc 196160405744, Int.ofNat 3091558332465, Int.negSucc 1006248389518, Int.negSucc 2772058676314, Int.ofNat 2626190325234, Int.ofNat 349983227112, Int.negSucc 1747451401168,
    Int.ofNat 839515584125, Int.ofNat 214331956080, Int.negSucc 373158987571, Int.ofNat 135004121970, Int.ofNat 6522498573, Int.negSucc 23269159655, Int.ofNat 9922036158, Int.negSucc 2366047416,
    Int.ofNat 350178269, Int.negSucc 31092325, Int.ofNat 1506541, Int.ofNat 700724, Int.ofNat 959752, Int.ofNat 475737, Int.negSucc 248221, Int.negSucc 619599,
    Int.negSucc 900302, Int.ofNat 79953, Int.ofNat 1150200, Int.ofNat 136687, Int.negSucc 611145, Int.ofNat 156475, Int.ofNat 30781, Int.negSucc 595233,
    Int.ofNat 57045, Int.ofNat 457623, Int.negSucc 201920, Int.ofNat 267182, Int.ofNat 1902967, Int.ofNat 489375, Int.negSucc 5416933, Int.negSucc 6798568,
    Int.ofNat 4831041, Int.ofNat 17584948, Int.ofNat 11961934, Int.negSucc 38020065, Int.ofNat 211585421, Int.negSucc 1568154225, Int.ofNat 6532172235, Int.negSucc 18479463205,
    Int.ofNat 32104537024, Int.negSucc 18346704993, Int.negSucc 57248099284, Int.ofNat 178782121817, Int.negSucc 273741612977, Int.ofNat 293092010565, Int.negSucc 262918195430, Int.ofNat 233848826263
],
  [
    Int.ofNat 2507411075674, Int.ofNat 1083789486814, Int.negSucc 7313265055851, Int.ofNat 1002153138442, Int.ofNat 7553333078582, Int.negSucc 5316042737722, Int.negSucc 2220614836531, Int.ofNat 4320443159653,
    Int.negSucc 1322948651557, Int.negSucc 966083374839, Int.ofNat 910762289333, Int.negSucc 208280470378, Int.negSucc 85828240963, Int.ofNat 77824606687, Int.negSucc 27991975598, Int.ofNat 6124348964,
    Int.negSucc 854882840, Int.ofNat 71878223, Int.negSucc 2909854, Int.negSucc 643598, Int.negSucc 1079056, Int.negSucc 691380, Int.ofNat 99704, Int.ofNat 564209,
    Int.ofNat 1134754, Int.ofNat 180142, Int.negSucc 1265527, Int.negSucc 319275, Int.ofNat 573992, Int.negSucc 147260, Int.ofNat 154675, Int.ofNat 731109,
    Int.negSucc 288104, Int.negSucc 531208, Int.ofNat 409486, Int.negSucc 765922, Int.negSucc 2823259, Int.ofNat 723408, Int.ofNat 9112425, Int.ofNat 7513353,
    Int.negSucc 11482045, Int.negSucc 25964961, Int.negSucc 14031051, Int.ofNat 82730785, Int.negSucc 529580708, Int.ofNat 3828856965, Int.negSucc 16620529849, Int.ofNat 49639922784,
    Int.negSucc 96340293953, Int.ofNat 92615658002, Int.ofNat 53906008359, Int.negSucc 331599777190, Int.ofNat 581509575431, Int.negSucc 670769864787, Int.ofNat 636863883874, Int.negSucc 589034845387
]
]

private def cd_LL_l2a_c7_fst_p6 : List (List Int) := [
  [
    Int.negSucc 2546837076992, Int.negSucc 1514262449360, Int.ofNat 7798215925990, Int.negSucc 271160548599, Int.negSucc 8630429489195, Int.ofNat 5149900020524, Int.ofNat 3173715209428, Int.negSucc 4714989815465,
    Int.ofNat 1027064160553, Int.ofNat 1295771535023, Int.negSucc 987376136364, Int.ofNat 157818802858, Int.ofNat 132253799232, Int.negSucc 96166219390, Int.ofNat 32463985000, Int.negSucc 6835581086,
    Int.ofNat 926913379, Int.negSucc 75676795, Int.ofNat 2724417, Int.ofNat 99552, Int.ofNat 461303, Int.ofNat 486101, Int.ofNat 175748, Int.negSucc 80004,
    Int.negSucc 634294, Int.negSucc 405758, Int.ofNat 507357, Int.ofNat 338094, Int.negSucc 107667, Int.ofNat 28056, Int.negSucc 296562, Int.negSucc 387893,
    Int.ofNat 395829, Int.ofNat 247425, Int.negSucc 397196, Int.ofNat 894179, Int.ofNat 2039362, Int.negSucc 1859794, Int.negSucc 7574830, Int.negSucc 3053342,
    Int.ofNat 12274637, Int.ofNat 18641001, Int.ofNat 6707098, Int.negSucc 84046101, Int.ofNat 581514124, Int.negSucc 4151779196, Int.ofNat 18398650604, Int.negSucc 56360303045,
    Int.ofNat 114529738887, Int.negSucc 127234135154, Int.negSucc 10312774716, Int.ofNat 300748990815, Int.negSucc 581856639264, Int.ofNat 702197610679, Int.negSucc 687725312993, Int.ofNat 648838825567
],
  [
    Int.ofNat 1086596335823, Int.ofNat 1383224798132, Int.negSucc 3986729810883, Int.negSucc 1215807783309, Int.ofNat 5390887684320, Int.negSucc 1751896834787, Int.negSucc 2991223945197, Int.ofNat 2593997737168,
    Int.ofNat 126476996792, Int.negSucc 1113601801736, Int.ofNat 532331754486, Int.ofNat 28482724058, Int.negSucc 136798513367, Int.ofNat 71551069880, Int.negSucc 21039657507, Int.ofNat 4012831046,
    Int.negSucc 499929962, Int.ofNat 37045016, Int.negSucc 750132, Int.ofNat 945636, Int.ofNat 934928, Int.ofNat 178013, Int.negSucc 568925, Int.negSucc 845050,
    Int.negSucc 653543, Int.ofNat 570350, Int.ofNat 1170877, Int.negSucc 168850, Int.negSucc 801640, Int.ofNat 204707, Int.ofNat 375183, Int.negSucc 466979,
    Int.negSucc 352881, Int.ofNat 415330, Int.ofNat 136068, Int.negSucc 588714, Int.ofNat 606802, Int.ofNat 2799429, Int.ofNat 234670, Int.negSucc 6860402,
    Int.negSucc 6328238, Int.ofNat 5833893, Int.ofNat 10590842, Int.ofNat 35883691, Int.negSucc 325852966, Int.ofNat 2239778485, Int.negSucc 10554208264, Int.ofNat 34636951774,
    Int.negSucc 78595344485, Int.ofNat 113413919998, Int.negSucc 74840591199, Int.negSucc 64007647211, Int.ofNat 232561866854, Int.negSucc 336820837289, Int.ofNat 366248236941, Int.negSucc 366943515038
],
  [
    Int.ofNat 627100881685, Int.negSucc 765393605647, Int.negSucc 901576006145, Int.ofNat 2122695100360, Int.negSucc 513393130736, Int.negSucc 1955597344145, Int.ofNat 1746458023308, Int.ofNat 261739474152,
    Int.negSucc 1124781351728, Int.ofNat 546810188267, Int.ofNat 71615377030, Int.negSucc 186805196077, Int.ofNat 91537284397, Int.negSucc 23449724690, Int.ofNat 3106889113, Int.negSucc 9909458,
    Int.negSucc 66927371, Int.ofNat 11287216, Int.negSucc 1307335, Int.negSucc 1550225, Int.negSucc 1861076, Int.negSucc 714786, Int.ofNat 719409, Int.ofNat 1377223,
    Int.ofNat 1583153, Int.negSucc 513451, Int.negSucc 2267078, Int.negSucc 45258, Int.ofNat 1335229, Int.negSucc 341473, Int.negSucc 310922, Int.ofNat 1072092,
    Int.ofNat 186649, Int.negSucc 865221, Int.ofNat 149363, Int.ofNat 99786, Int.negSucc 2782566, Int.negSucc 2639410, Int.ofNat 6492863, Int.ofNat 13356227,
    Int.negSucc 1337272, Int.negSucc 25878035, Int.negSucc 22422942, Int.ofNat 20654596, Int.negSucc 23128971, Int.ofNat 298974747, Int.negSucc 354293740, Int.negSucc 2475958438,
    Int.ofNat 17707633108, Int.negSucc 59972570203, Int.ofNat 124892333778, Int.negSucc 173345005779, Int.ofNat 167487152566, Int.negSucc 115412182524, Int.ofNat 56876738472, Int.negSucc 20610958600
],
  [
    Int.negSucc 1415076004591, Int.negSucc 87588361141, Int.ofNat 3658344430934, Int.negSucc 1512135537399, Int.negSucc 3048023688404, Int.ofNat 3316701267853, Int.ofNat 89352161657, Int.negSucc 2024267243766,
    Int.ofNat 1148039899085, Int.ofNat 146566472475, Int.negSucc 435034031942, Int.ofNat 185659905407, Int.negSucc 8699488533, Int.negSucc 22222627351, Int.ofNat 10686775934, Int.negSucc 2676845642,
    Int.ofNat 408194004, Int.negSucc 37182639, Int.ofNat 1935251, Int.ofNat 1065668, Int.ofNat 1413529, Int.ofNat 664171, Int.negSucc 407413, Int.negSucc 943429,
    Int.negSucc 1297395, Int.ofNat 180730, Int.ofNat 1700471, Int.ofNat 162694, Int.negSucc 926480, Int.ofNat 237143, Int.ofNat 89478, Int.negSucc 862232,
    Int.ofNat 31785, Int.ofNat 670095, Int.negSucc 254836, Int.ofNat 284943, Int.ofNat 2643248, Int.ofNat 1017776, Int.negSucc 7273304, Int.negSucc 10043372,
    Int.ofNat 5704156, Int.ofNat 24454707, Int.ofNat 17481852, Int.negSucc 46671384, Int.ofNat 243598347, Int.negSucc 1827828512, Int.ofNat 7457280619, Int.negSucc 20485440778,
    Int.ofNat 33234014903, Int.negSucc 10232698945, Int.negSucc 86754416552, Int.ofNat 232855668427, Int.negSucc 339329431858, Int.ofNat 352086053134, Int.negSucc 307641499387, Int.ofNat 268360174952
],
  [
    Int.ofNat 1174242469198, Int.ofNat 771916842929, Int.negSucc 3661435738837, Int.negSucc 8192176598, Int.ofNat 4150095206926, Int.negSucc 2329858715822, Int.negSucc 1627065725982, Int.ofNat 2232153744016,
    Int.negSucc 417043450370, Int.negSucc 653530715160, Int.ofNat 466351299173, Int.negSucc 63177690030, Int.negSucc 69017957669, Int.ofNat 47391987892, Int.negSucc 15687064068, Int.ofNat 3261305492,
    Int.negSucc 437813515, Int.ofNat 35367489, Int.negSucc 1214874, Int.ofNat 52958, Int.negSucc 99460, Int.negSucc 185562, Int.negSucc 130448, Int.negSucc 51073,
    Int.ofNat 199987, Int.ofNat 226821, Int.negSucc 95121, Int.negSucc 158343, Int.negSucc 35156, Int.ofNat 8742, Int.ofNat 161610, Int.ofNat 115564,
    Int.negSucc 200909, Int.negSucc 61963, Int.ofNat 179790, Int.negSucc 433001, Int.negSucc 792507, Int.ofNat 1058166, Int.ofNat 3192592, Int.ofNat 591072,
    Int.negSucc 5768517, Int.negSucc 7215247, Int.negSucc 1746487, Int.ofNat 38752803, Int.negSucc 275891364, Int.ofNat 1961082113, Int.negSucc 8753445551, Int.ofNat 27045045760,
    Int.negSucc 55779574728, Int.ofNat 64578284938, Int.negSucc 3173029246, Int.negSucc 132229446272, Int.ofNat 266701104324, Int.negSucc 327479535578, Int.ofNat 324368842550, Int.negSucc 308169299105
],
  [
    Int.negSucc 516110304710, Int.negSucc 981949877683, Int.ofNat 2184390992512, Int.ofNat 1164410660577, Int.negSucc 3313781527082, Int.ofNat 635831414356, Int.ofNat 2142438548217, Int.negSucc 1488803993713,
    Int.negSucc 308981649875, Int.ofNat 776124902929, Int.negSucc 301807298900, Int.negSucc 55764382052, Int.ofNat 100405061577, Int.negSucc 47439514438, Int.ofNat 13162344891, Int.negSucc 2389333367,
    Int.ofNat 283505350, Int.negSucc 19692877, Int.ofNat 174586, Int.negSucc 884719, Int.negSucc 942945, Int.negSucc 254440, Int.ofNat 487959, Int.ofNat 788928,
    Int.ofNat 717792, Int.negSucc 446007, Int.negSucc 1167685, Int.ofNat 91045, Int.ofNat 754376, Int.negSucc 192743, Int.negSucc 287813, Int.ofNat 500600,
    Int.ofNat 248720, Int.negSucc 426884, Int.negSucc 49909, Int.ofNat 370968, Int.negSucc 939234, Int.negSucc 2213901, Int.ofNat 1209665, Int.ofNat 6856861,
    Int.ofNat 3486836, Int.negSucc 8848320, Int.negSucc 10960279, Int.negSucc 17055371, Int.ofNat 189046853, Int.negSucc 1270337541, Int.ofNat 6205180814, Int.negSucc 21120401066,
    Int.ofNat 50436969417, Int.negSucc 79933910732, Int.ofNat 70477126915, Int.ofNat 2056225465, Int.negSucc 103548161048, Int.ofNat 176394510027, Int.negSucc 206065336516, Int.ofNat 214015304105
],
  [
    Int.negSucc 6791659289, Int.ofNat 735860905124, Int.negSucc 641301820647, Int.negSucc 1337146425979, Int.ofNat 1692061678362, Int.ofNat 460665017802, Int.negSucc 1634766620817, Int.ofNat 571950107414,
    Int.ofNat 569497181784, Int.negSucc 559386059351, Int.ofNat 108850157356, Int.ofNat 96590734942, Int.negSucc 80317711852, Int.ofNat 30378670346, Int.negSucc 7129072957, Int.ofNat 1082289894,
    Int.negSucc 102381320, Int.ofNat 4573654, Int.ofNat 421017, Int.ofNat 992031, Int.ofNat 1137158, Int.ofNat 388128, Int.negSucc 495301, Int.negSucc 882650,
    Int.negSucc 929272, Int.ofNat 397623, Int.ofNat 1393825, Int.negSucc 23793, Int.negSucc 850999, Int.ofNat 217553, Int.ofNat 248785, Int.negSucc 635846,
    Int.negSucc 183627, Int.ofNat 523480, Int.negSucc 34576, Int.negSucc 205598, Int.ofNat 1487789, Int.ofNat 2008419, Int.negSucc 3028384, Int.negSucc 8201439,
    Int.negSucc 1062625, Int.ofNat 13887709, Int.ofNat 13520051, Int.negSucc 198222, Int.negSucc 76489573, Int.ofNat 459102494, Int.negSucc 2665450643, Int.ofNat 10479975059,
    Int.negSucc 29536339304, Int.ofNat 59009528478, Int.negSucc 79561156038, Int.ofNat 65345447069, Int.negSucc 17294261941, Int.negSucc 35496645668, Int.ofNat 71268894331, Int.negSucc 88722565360
],
  [
    Int.ofNat 224358260304, Int.negSucc 302760227244, Int.negSucc 296673997439, Int.ofNat 811682746038, Int.negSucc 250724510877, Int.negSucc 717127158255, Int.ofNat 689070183030, Int.ofNat 70791889524,
    Int.negSucc 424570003095, Int.ofNat 217635791763, Int.ofNat 21263660308, Int.negSucc 70592979810, Int.ofNat 35902999747, Int.negSucc 9587241776, Int.ofNat 1393635029, Int.negSucc 46567913,
    Int.negSucc 19845619, Int.ofNat 3851546, Int.negSucc 483900, Int.negSucc 593396, Int.negSucc 710245, Int.negSucc 270852, Int.ofNat 276764, Int.ofNat 527227,
    Int.ofNat 602667, Int.negSucc 199284, Int.negSucc 865529, Int.negSucc 15226, Int.ofNat 510962, Int.negSucc 130670, Int.negSucc 120995, Int.ofNat 408379,
    Int.ofNat 73997, Int.negSucc 329989, Int.ofNat 54748, Int.ofNat 43831, Int.negSucc 1053470, Int.negSucc 1023012, Int.ofNat 2440554, Int.ofNat 5098766,
    Int.negSucc 435616, Int.negSucc 9799369, Int.negSucc 8550110, Int.ofNat 7388594, Int.negSucc 5224034, Int.ofNat 88583845, Int.negSucc 20637284, Int.negSucc 1301394687,
    Int.ofNat 7501875323, Int.negSucc 23776548118, Int.ofNat 47792017303, Int.negSucc 64540945943, Int.ofNat 60537406367, Int.negSucc 39830210776, Int.ofNat 17491012721, Int.negSucc 3837919765
]
]

private def cd_LL_l2a_c7_fst_M : List (List Int) := cd_LL_l2a_c7_fst_p0 ++ cd_LL_l2a_c7_fst_p1 ++ cd_LL_l2a_c7_fst_p2 ++ cd_LL_l2a_c7_fst_p3 ++ cd_LL_l2a_c7_fst_p4 ++ cd_LL_l2a_c7_fst_p5 ++ cd_LL_l2a_c7_fst_p6
private def cd_LL_l2a_c7_fst : List (List Int) × Nat := (cd_LL_l2a_c7_fst_M, 2114275453630789)

private def cd_LL_l2a_c7_snd_p0 : List (List Int) := [
  [
    Int.negSucc 30406, Int.ofNat 38458, Int.negSucc 53677, Int.ofNat 39773, Int.negSucc 24404, Int.ofNat 33827, Int.ofNat 31976, Int.ofNat 2104,
    Int.ofNat 56615, Int.negSucc 47430, Int.negSucc 48748, Int.ofNat 25269, Int.ofNat 20557, Int.negSucc 7060, Int.negSucc 5901, Int.ofNat 1672,
    Int.ofNat 1087, Int.negSucc 320, Int.negSucc 125, Int.ofNat 41, Int.ofNat 10, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12779, Int.ofNat 14565, Int.negSucc 22619, Int.ofNat 15194, Int.negSucc 10677, Int.ofNat 13934, Int.ofNat 12130, Int.ofNat 3530,
    Int.ofNat 22471, Int.negSucc 17873, Int.negSucc 19742, Int.ofNat 7548, Int.ofNat 9116, Int.negSucc 1656, Int.negSucc 2917, Int.ofNat 442,
    Int.ofNat 589, Int.negSucc 111, Int.negSucc 73, Int.ofNat 16, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 59837, Int.ofNat 79557, Int.negSucc 105488, Int.ofNat 81960, Int.negSucc 47006, Int.ofNat 67255, Int.ofNat 66099, Int.negSucc 2274,
    Int.ofNat 114622, Int.negSucc 98339, Int.negSucc 97742, Int.ofNat 57175, Int.ofNat 39298, Int.negSucc 17075, Int.negSucc 10556, Int.ofNat 3924,
    Int.ofNat 1819, Int.negSucc 687, Int.negSucc 198, Int.ofNat 83, Int.ofNat 14, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 56114, Int.negSucc 107653, Int.ofNat 97689, Int.negSucc 108323, Int.ofNat 35387, Int.negSucc 68921, Int.negSucc 89043, Int.ofNat 56841,
    Int.negSucc 134854, Int.ofNat 134847, Int.ofNat 107084, Int.negSucc 117127, Int.negSucc 26992, Int.ofNat 43130, Int.ofNat 874, Int.negSucc 9074,
    Int.ofNat 1033, Int.ofNat 1125, Int.negSucc 233, Int.negSucc 92, Int.ofNat 28, Int.ofNat 5, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33258, Int.ofNat 52170, Int.negSucc 58334, Int.ofNat 53124, Int.negSucc 24034, Int.ofNat 38789, Int.ofNat 43249, Int.negSucc 14428,
    Int.ofNat 70292, Int.negSucc 64914, Int.negSucc 58037, Int.ofNat 47060, Int.ofNat 19469, Int.negSucc 16015, Int.negSucc 3695, Int.ofNat 3479,
    Int.ofNat 352, Int.negSucc 497, Int.negSucc 9, Int.ofNat 49, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 149429, Int.negSucc 272858, Int.ofNat 260659, Int.negSucc 275303, Int.ofNat 97870, Int.negSucc 181089, Int.negSucc 225804, Int.ofNat 128489,
    Int.negSucc 347668, Int.ofNat 341268, Int.ofNat 278712, Int.negSucc 285347, Int.negSucc 76003, Int.ofNat 103514, Int.ofNat 6101, Int.negSucc 21909,
    Int.ofNat 1605, Int.ofNat 2795, Int.negSucc 445, Int.negSucc 240, Int.ofNat 57, Int.ofNat 14, Int.negSucc 4, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 66949, Int.negSucc 84915, Int.ofNat 118179, Int.negSucc 87800, Int.ofNat 53671, Int.negSucc 74523, Int.negSucc 70600, Int.negSucc 4240,
    Int.negSucc 124853, Int.ofNat 104741, Int.ofNat 107446, Int.negSucc 56095, Int.negSucc 45192, Int.ofNat 15741, Int.ofNat 12930, Int.negSucc 3721,
    Int.negSucc 2375, Int.ofNat 709, Int.ofNat 274, Int.negSucc 92, Int.negSucc 21, Int.ofNat 8, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 104404, Int.negSucc 186005, Int.ofNat 182291, Int.negSucc 187935, Int.ofNat 69600, Int.negSucc 125702, Int.negSucc 153969, Int.ofNat 82097,
    Int.negSucc 239070, Int.ofNat 232457, Int.ofNat 192567, Int.negSucc 190456, Int.negSucc 54485, Int.ofNat 68519, Int.ofNat 5529, Int.negSucc 14550,
    Int.ofNat 737, Int.ofNat 1885, Int.negSucc 252, Int.negSucc 166, Int.ofNat 34, Int.ofNat 10, Int.negSucc 3, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p1 : List (List Int) := [
  [
    Int.ofNat 135988, Int.negSucc 197024, Int.ofNat 239128, Int.negSucc 201707, Int.ofNat 102560, Int.negSucc 155718, Int.negSucc 163498, Int.ofNat 32019,
    Int.negSucc 273924, Int.ofNat 244409, Int.ofNat 229701, Int.negSucc 161108, Int.negSucc 84471, Int.ofNat 52115, Int.ofNat 19560, Int.negSucc 11565,
    Int.negSucc 2790, Int.ofNat 1797, Int.ofNat 245, Int.negSucc 197, Int.negSucc 13, Int.ofNat 16, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 135851, Int.ofNat 260466, Int.negSucc 236511, Int.ofNat 262094, Int.negSucc 85715, Int.ofNat 166830, Int.ofNat 215440, Int.negSucc 137343,
    Int.ofNat 326346, Int.negSucc 326255, Int.negSucc 259175, Int.ofNat 283251, Int.ofNat 65397, Int.negSucc 104284, Int.negSucc 2160, Int.ofNat 21943,
    Int.negSucc 2487, Int.negSucc 2721, Int.ofNat 562, Int.ofNat 223, Int.negSucc 67, Int.negSucc 12, Int.ofNat 5, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 175890, Int.ofNat 257226, Int.negSucc 309203, Int.ofNat 263169, Int.negSucc 132024, Int.ofNat 201832, Int.ofNat 213430, Int.negSucc 45375,
    Int.ofNat 356279, Int.negSucc 319209, Int.negSucc 298216, Int.ofNat 212978, Int.ofNat 108542, Int.negSucc 69369, Int.negSucc 24646, Int.ofNat 15349,
    Int.ofNat 3411, Int.negSucc 2359, Int.negSucc 287, Int.ofNat 256, Int.ofNat 14, Int.negSucc 20, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 59281, Int.negSucc 118466, Int.ofNat 103026, Int.negSucc 118946, Int.ofNat 36138, Int.negSucc 73650, Int.negSucc 97947, Int.ofNat 67891,
    Int.negSucc 146388, Int.ofNat 148569, Int.ofNat 115340, Int.negSucc 132841, Int.negSucc 27103, Int.ofNat 49451, Int.negSucc 370, Int.negSucc 10360,
    Int.ofNat 1483, Int.ofNat 1257, Int.negSucc 306, Int.negSucc 99, Int.ofNat 35, Int.ofNat 5, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 81178, Int.negSucc 120098, Int.ofNat 142654, Int.negSucc 122774, Int.ofNat 60569, Int.negSucc 93395, Int.negSucc 99634, Int.ofNat 23228,
    Int.negSucc 165576, Int.ofNat 149105, Int.ofNat 138279, Int.negSucc 100949, Int.negSucc 49683, Int.ofNat 33149, Int.ofNat 10997, Int.negSucc 7309,
    Int.negSucc 1459, Int.ofNat 1109, Int.ofNat 115, Int.negSucc 118, Int.negSucc 4, Int.ofNat 9, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 15583, Int.ofNat 31964, Int.negSucc 27052, Int.ofNat 32050, Int.negSucc 9283, Int.ofNat 19506, Int.ofNat 26421, Int.negSucc 19208,
    Int.ofNat 39162, Int.negSucc 40115, Int.negSucc 30703, Int.ofNat 36501, Int.ofNat 6879, Int.negSucc 13674, Int.ofNat 321, Int.ofNat 2857,
    Int.negSucc 458, Int.negSucc 342, Int.ofNat 90, Int.ofNat 26, Int.negSucc 10, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 21027, Int.ofNat 31360, Int.negSucc 36942, Int.ofNat 32041, Int.negSucc 15623, Int.ofNat 24236, Int.ofNat 26014, Int.negSucc 6432,
    Int.ofNat 43097, Int.negSucc 38946, Int.negSucc 35935, Int.ofNat 26631, Int.ofNat 12794, Int.negSucc 8792, Int.negSucc 2780, Int.ofNat 1934,
    Int.ofNat 357, Int.negSucc 290, Int.negSucc 26, Int.ofNat 30, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2867, Int.negSucc 5957, Int.ofNat 4975, Int.negSucc 5969, Int.ofNat 1688, Int.negSucc 3602, Int.negSucc 4923, Int.ofNat 3658,
    Int.negSucc 7268, Int.ofNat 7478, Int.ofNat 5685, Int.negSucc 6861, Int.negSucc 1243, Int.ofNat 2577, Int.negSucc 79, Int.negSucc 538,
    Int.ofNat 90, Int.ofNat 64, Int.negSucc 17, Int.negSucc 4, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p2 : List (List Int) := [
  [
    Int.ofNat 3573, Int.negSucc 5359, Int.ofNat 6277, Int.negSucc 5473, Int.ofNat 2647, Int.negSucc 4124, Int.negSucc 4445, Int.ofNat 1141,
    Int.negSucc 7348, Int.ofNat 6657, Int.ofNat 6121, Int.negSucc 4582, Int.negSucc 2165, Int.ofNat 1518, Int.ofNat 464, Int.negSucc 333,
    Int.negSucc 58, Int.ofNat 49, Int.ofNat 4, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 393, Int.ofNat 820, Int.negSucc 683, Int.ofNat 821, Int.negSucc 231, Int.ofNat 495, Int.ofNat 677, Int.negSucc 506,
    Int.ofNat 1000, Int.negSucc 1029, Int.negSucc 781, Int.ofNat 946, Int.ofNat 170, Int.negSucc 355, Int.ofNat 11, Int.ofNat 74,
    Int.negSucc 12, Int.negSucc 8, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 432, Int.ofNat 651, Int.negSucc 759, Int.ofNat 664, Int.negSucc 319, Int.ofNat 499, Int.ofNat 539, Int.negSucc 142,
    Int.ofNat 891, Int.negSucc 808, Int.negSucc 741, Int.ofNat 559, Int.ofNat 261, Int.negSucc 185, Int.negSucc 55, Int.ofNat 40,
    Int.ofNat 6, Int.negSucc 6, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41, Int.negSucc 86, Int.ofNat 72, Int.negSucc 86, Int.ofNat 24, Int.negSucc 52, Int.negSucc 71, Int.ofNat 53,
    Int.negSucc 105, Int.ofNat 108, Int.ofNat 82, Int.negSucc 99, Int.negSucc 18, Int.ofNat 37, Int.negSucc 1, Int.negSucc 7,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 39, Int.negSucc 59, Int.ofNat 68, Int.negSucc 60, Int.ofNat 28, Int.negSucc 45, Int.negSucc 49, Int.ofNat 13,
    Int.negSucc 80, Int.ofNat 73, Int.ofNat 67, Int.negSucc 50, Int.negSucc 23, Int.ofNat 16, Int.ofNat 5, Int.negSucc 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3, Int.ofNat 7, Int.negSucc 6, Int.ofNat 7, Int.negSucc 2, Int.ofNat 4, Int.ofNat 5, Int.negSucc 4,
    Int.ofNat 8, Int.negSucc 9, Int.negSucc 6, Int.ofNat 8, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 4, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 5, Int.negSucc 5, Int.negSucc 4, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p3 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p4 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p5 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_p6 : List (List Int) := [
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_c7_snd_M : List (List Int) := cd_LL_l2a_c7_snd_p0 ++ cd_LL_l2a_c7_snd_p1 ++ cd_LL_l2a_c7_snd_p2 ++ cd_LL_l2a_c7_snd_p3 ++ cd_LL_l2a_c7_snd_p4 ++ cd_LL_l2a_c7_snd_p5 ++ cd_LL_l2a_c7_snd_p6
private def cd_LL_l2a_c7_snd : List (List Int) × Nat := (cd_LL_l2a_c7_snd_M, 2712483760)

private def cd_LL_l2a_c7 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l2a_c7_fst, cd_LL_l2a_c7_snd)
private theorem cert_cd_LL_l2a_c7 :
    bTube2DPairEq (fBuildCdChunk true true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      cd_LL_l2a_c7 = true := by decide +kernel
private def cd_LL_l2a_all_fst_p0 : List (List Int) := [
  [
    Int.negSucc 80058803979613684341062, Int.negSucc 55914617454735727227310, Int.ofNat 281210692016922561668063, Int.negSucc 52034508596392470037633, Int.negSucc 289921404660995071511135, Int.ofNat 246738784769676682886536, Int.ofNat 41017629185042624639730, Int.negSucc 167619009537043793963452,
    Int.ofNat 80624224246717060349249, Int.ofNat 19182976439384214566643, Int.negSucc 35303382351352656037331, Int.ofNat 12544235915371794955599, Int.ofNat 1359042681863773185005, Int.negSucc 2670454719618774285727, Int.ofNat 1041258805825603824891, Int.negSucc 225660403063749800512,
    Int.ofNat 30839689253257775212, Int.negSucc 1720471168184140480, Int.negSucc 90889080742227460, Int.negSucc 26079971866227023, Int.negSucc 5589741342703442, Int.negSucc 117312511271524, Int.ofNat 1674456967002778, Int.ofNat 2005179199014396,
    Int.ofNat 1141475004867529, Int.negSucc 371619877538793, Int.negSucc 1548877452715539, Int.negSucc 1552747184580941, Int.negSucc 408765424506262, Int.ofNat 911435401391894, Int.ofNat 1258427568690724, Int.ofNat 395120449955069,
    Int.negSucc 697193205096261, Int.negSucc 852913414525763, Int.negSucc 24191946559386, Int.ofNat 650260962175617, Int.ofNat 353412249299058, Int.negSucc 340724483129451, Int.negSucc 378751012586141, Int.ofNat 155363098919570,
    Int.ofNat 289352386129749, Int.negSucc 83589379924162, Int.negSucc 193252977887470, Int.ofNat 77970651568698, Int.ofNat 100328612702618, Int.negSucc 68080620810546, Int.negSucc 36981619252699, Int.ofNat 53950503442418,
    Int.negSucc 8864712056775, Int.negSucc 19891951686612, Int.ofNat 12486920774811, Int.ofNat 2659386209205, Int.negSucc 10358441007633, Int.ofNat 7335042261397, Int.negSucc 2221649650182, Int.ofNat 8036514421826
],
  [
    Int.ofNat 158362946124327264317458, Int.ofNat 76090723358160456480876, Int.negSucc 513677041772369447042925, Int.ofNat 145724429345031950855291, Int.ofNat 483584684340461691953155, Int.negSucc 469666985659602593609017, Int.negSucc 23240269512710884597128, Int.ofNat 285771427522071286490929,
    Int.negSucc 162679782445872690403204, Int.negSucc 17412352499028226288159, Int.ofNat 59947741833719552114720, Int.negSucc 25097053767037714958684, Int.negSucc 472474243547943900105, Int.ofNat 4187798317356405515619, Int.negSucc 1769411065834618022943, Int.ofNat 398659814910512502744,
    Int.negSucc 56580689482860451099, Int.ofNat 3302340673803444742, Int.ofNat 177239502061646307, Int.ofNat 50603009332385921, Int.ofNat 11237264389043095, Int.ofNat 804872552835314, Int.negSucc 2869939914990922, Int.negSucc 3925583587633639,
    Int.negSucc 2628239595302642, Int.ofNat 195133559065749, Int.ofNat 2704883236757833, Int.ofNat 3115496704461022, Int.ofNat 1175186773018243, Int.negSucc 1442766136351154, Int.negSucc 2435642606982863, Int.negSucc 1033131268045923,
    Int.ofNat 1116852164936867, Int.ofNat 1684656294316831, Int.ofNat 256214001559230, Int.negSucc 1152369977591503, Int.negSucc 787944874695908, Int.ofNat 530622383761998, Int.ofNat 760658390369768, Int.negSucc 197841935204969,
    Int.negSucc 558370580637497, Int.ofNat 90682803773391, Int.ofNat 370267265777173, Int.negSucc 104133718131232, Int.negSucc 197996058042381, Int.ofNat 103997826403111, Int.ofNat 82062962260162, Int.negSucc 93205620305312,
    Int.ofNat 7182544677135, Int.ofNat 37547107694794, Int.negSucc 18675082710505, Int.negSucc 8114068441111, Int.ofNat 20040774413649, Int.negSucc 13292764097580, Int.ofNat 4649431070772, Int.negSucc 13884927217984
],
  [
    Int.negSucc 145892624869515050747387, Int.ofNat 27794383041331146829683, Int.ofNat 353200999014495898494090, Int.negSucc 257311454551773037424901, Int.negSucc 190162972852311864404538, Int.ofNat 382780334784884922705732, Int.negSucc 145252353745549957947243, Int.negSucc 133318373957428682010769,
    Int.ofNat 160384148204276889795579, Int.negSucc 43112577628758685401204, Int.negSucc 27179691322631843738550, Int.ofNat 24141741065454609987303, Int.negSucc 5942830495558756754507, Int.negSucc 739467021624881980575, Int.ofNat 805881611622542646952, Int.negSucc 231810117955473356866,
    Int.ofNat 39620776989412102905, Int.negSucc 2726466008156387625, Int.negSucc 164312993705107603, Int.negSucc 46165395925049070, Int.negSucc 11415328509586812, Int.negSucc 2396433992036759, Int.ofNat 1559155152992846, Int.ofNat 3722411152079560,
    Int.ofNat 3612374691638183, Int.ofNat 1331221515528487, Int.negSucc 1630236581549427, Int.negSucc 3166883180110754, Int.negSucc 2181934200594861, Int.ofNat 392105238754047, Int.ofNat 2226506984044877, Int.ofNat 1719843296458547,
    Int.negSucc 348765839964315, Int.negSucc 1637925597512739, Int.negSucc 840370702187022, Int.ofNat 745828153217605, Int.ofNat 1021666587306171, Int.negSucc 111256604472260, Int.negSucc 775506063208373, Int.negSucc 118377030837879,
    Int.ofNat 505934694943815, Int.ofNat 124273565800175, Int.negSucc 327961283727130, Int.negSucc 41422502846069, Int.ofNat 192931348464999, Int.negSucc 14522610049273, Int.negSucc 105645981971074, Int.ofNat 52530816576844,
    Int.ofNat 22759205728971, Int.negSucc 31760474576901, Int.ofNat 1062135555311, Int.ofNat 16326620342500, Int.negSucc 18593619359575, Int.ofNat 9744050735885, Int.negSucc 5329365060975, Int.ofNat 7809578202661
],
  [
    Int.ofNat 111097488272336488218493, Int.negSucc 169298782230917154821307, Int.negSucc 87774728895617212524491, Int.ofNat 383594583220949503836130, Int.negSucc 242844307366534082216235, Int.negSucc 217048201336616161703543, Int.ofNat 365605075291190321280915, Int.negSucc 96565783818742198195800,
    Int.negSucc 138836387677525833902596, Int.ofNat 123512081430255252614945, Int.negSucc 22099483711198239341462, Int.negSucc 20011695575831207557548, Int.ofNat 14232571250836195468837, Int.negSucc 4155434129066757622284, Int.ofNat 630984313114014988043, Int.negSucc 28370696056439669493,
    Int.negSucc 11369211202331739382, Int.ofNat 1558734420603426699, Int.ofNat 144553309115249746, Int.ofNat 39356091024045338, Int.ofNat 11335959361807364, Int.ofNat 4189963241030938, Int.negSucc 123282237616383, Int.negSucc 3596041341145742,
    Int.negSucc 4829535334815438, Int.negSucc 3104056771513761, Int.ofNat 445416359309678, Int.ofNat 3303075022136100, Int.ofNat 3385851578497052, Int.ofNat 802350563510972, Int.negSucc 2038781843447137, Int.negSucc 2550498042117322,
    Int.negSucc 527789614248711, Int.ofNat 1622838509780467, Int.ofNat 1536259828104844, Int.negSucc 292528869070152, Int.negSucc 1318236089492523, Int.negSucc 374289170274856, Int.ofNat 811688216121098, Int.ofNat 492342617879207,
    Int.negSucc 457945907355531, Int.negSucc 380498154368371, Int.ofNat 287302286595623, Int.ofNat 215292322957515, Int.negSucc 194010034714282, Int.negSucc 89928190283979, Int.ofNat 136402420273372, Int.negSucc 5729496885176,
    Int.negSucc 59434668081714, Int.ofNat 26351912861794, Int.ofNat 19216370247991, Int.negSucc 26036379898742, Int.ofNat 16799911005528, Int.negSucc 5503104522472, Int.ofNat 6068571697634, Int.negSucc 721809401938
],
  [
    Int.negSucc 55819401031622976322431, Int.ofNat 273912052798696523947184, Int.negSucc 189177808859302356965212, Int.negSucc 428513149614226553153109, Int.ofNat 619066115820783468985959, Int.ofNat 6214129170031514522096, Int.negSucc 506302466354771509598750, Int.ofNat 305957876920307504055197,
    Int.ofNat 86488199426476975527674, Int.negSucc 177188112281464444486781, Int.ofNat 66902024899110442097750, Int.ofNat 11312675004757400148740, Int.negSucc 19248045379011123522101, Int.ofNat 8030123362798821321044, Int.negSucc 1890456129403108574321, Int.ofNat 274571998055021581700,
    Int.negSucc 18032653723842838029, Int.negSucc 132991175198324384, Int.negSucc 119406531101280261, Int.negSucc 30734756851538574, Int.negSucc 9971877239165270, Int.negSucc 4463863953027735, Int.negSucc 81353175756175, Int.ofNat 3808376083245020,
    Int.ofNat 5350987925759885, Int.ofNat 3621944584755490, Int.negSucc 238979141344213, Int.negSucc 3510890102438562, Int.negSucc 3813777879346469, Int.negSucc 1095813320387866, Int.ofNat 2103706844830074, Int.ofNat 2866696033518950,
    Int.ofNat 752549426099781, Int.negSucc 1703035257871247, Int.negSucc 1780400885834141, Int.ofNat 198002218900709, Int.ofNat 1461070351350119, Int.ofNat 516787283189287, Int.negSucc 862725552877205, Int.negSucc 620505291952061,
    Int.ofNat 470983524968803, Int.ofNat 472672163537372, Int.negSucc 292317158400641, Int.negSucc 279777318000743, Int.ofNat 209215149771753, Int.ofNat 123745641438177, Int.negSucc 153120686496498, Int.negSucc 8283264347317,
    Int.ofNat 75155292404695, Int.negSucc 27137202786219, Int.negSucc 25865117000821, Int.ofNat 30154415896510, Int.negSucc 16302190300157, Int.ofNat 3928016418683, Int.negSucc 5857897193230, Int.negSucc 2073502908524
],
  [
    Int.negSucc 498689089440958804708, Int.negSucc 267547133347675430029781, Int.ofNat 338056147204059753610105, Int.ofNat 322620795913363807726193, Int.negSucc 709932303741288100716608, Int.ofNat 167996498335239251623386, Int.ofNat 446216859308722502804850, Int.negSucc 374850030423882654118036,
    Int.negSucc 10843180820470632471838, Int.ofNat 159985123774399478531684, Int.negSucc 81597534688774114675472, Int.ofNat 410833553960702350363, Int.ofNat 16360789379291953173962, Int.negSucc 8247581491450052516827, Int.ofNat 2204386710762325064262, Int.negSucc 367679794763821422225,
    Int.ofNat 33433936237554422641, Int.negSucc 844687691807279359, Int.ofNat 90158922280017172, Int.ofNat 21125595658278336, Int.ofNat 6573915210806253, Int.ofNat 1972990542007081, Int.negSucc 1801463985684355, Int.negSucc 4355677201591965,
    Int.negSucc 4354099152592349, Int.negSucc 1775114029950928, Int.ofNat 1694399422496571, Int.ofNat 3633811685102132, Int.ofNat 2682332005267511, Int.negSucc 228879107750358, Int.negSucc 2482889663099915, Int.negSucc 2123275512820948,
    Int.ofNat 198212418089356, Int.ofNat 1848558894614593, Int.ofNat 1131168930179612, Int.negSucc 718465588318451, Int.negSucc 1246382577522516, Int.negSucc 25831429400024, Int.ofNat 887614696884035, Int.ofNat 275152123841164,
    Int.negSucc 561455125582016, Int.negSucc 243708544334792, Int.ofNat 358723077830897, Int.ofNat 130115582820115, Int.negSucc 232890046313994, Int.negSucc 25248220272095, Int.ofNat 134797080497574, Int.negSucc 36765896922225,
    Int.negSucc 47790238758315, Int.ofNat 36682273572531, Int.ofNat 6755114282055, Int.negSucc 22544127814232, Int.ofNat 17988598995144, Int.negSucc 7994268762892, Int.ofNat 5019822623026, Int.negSucc 4400031727545
],
  [
    Int.ofNat 35478645215909182833867, Int.ofNat 147387652780966963901006, Int.negSucc 293958563268438499119779, Int.negSucc 99471509202045876194317, Int.ofNat 465037145346551075963813, Int.negSucc 236110429725428516719548, Int.negSucc 197495141621799707214340, Int.ofNat 268711396150742322602452,
    Int.negSucc 60169709694972603152644, Int.negSucc 74526793742738886804008, Int.ofNat 58806899492874285486209, Int.negSucc 10790499549498468227106, Int.negSucc 6268984184307256626223, Int.ofNat 4536071405403174447857, Int.negSucc 1402169226336793662874, Int.ofNat 263173645609554475680,
    Int.negSucc 28072573688654318438, Int.ofNat 938125470619374106, Int.negSucc 59378598829802530, Int.negSucc 11980102309378943, Int.negSucc 1890585889639670, Int.ofNat 2410922054759286, Int.ofNat 4907076949161856, Int.ofNat 4784451332583402,
    Int.ofNat 2023530276639108, Int.negSucc 1763970499027520, Int.negSucc 4118046495109472, Int.negSucc 3428246894947057, Int.negSucc 319171409060223, Int.ofNat 2608975760720462, Int.ofNat 2886608147056308, Int.ofNat 516880804695282,
    Int.negSucc 1917787367559126, Int.negSucc 1900325738079422, Int.ofNat 200433898088989, Int.ofNat 1597957589445576, Int.ofNat 697864925048372, Int.negSucc 894037141612078, Int.negSucc 828492377324965, Int.ofNat 412718110409312,
    Int.ofNat 661452552471391, Int.negSucc 222710600689753, Int.negSucc 439148031006195, Int.ofNat 176836897211031, Int.ofNat 242757181625828, Int.negSucc 164967566076044, Int.negSucc 82080350132590, Int.ofNat 119565448831698,
    Int.negSucc 13349612536926, Int.negSucc 48932338212827, Int.ofNat 30096936842370, Int.ofNat 5566341404823, Int.negSucc 20382813149712, Int.ofNat 15665647098555, Int.negSucc 3610052504267, Int.ofNat 17018285779653
],
  [
    Int.negSucc 41266351198210412629558, Int.ofNat 8682770686401534993543, Int.ofNat 125175803155396173075323, Int.negSucc 119513344393605626003262, Int.negSucc 70087541661127756205847, Int.ofNat 195542249493119885526861, Int.negSucc 89211775201748933194778, Int.negSucc 74199982498540768596828,
    Int.ofNat 97240686227373656256394, Int.negSucc 26646672365890688728907, Int.negSucc 17016599927579883619490, Int.ofNat 15647183881191782035230, Int.negSucc 4951782082446356083159, Int.ofNat 544304888802318721138, Int.ofNat 107763579252677546849, Int.negSucc 56127261262258704083,
    Int.ofNat 9783323310559862727, Int.negSucc 369121731356698072, Int.ofNat 31904482186000826, Int.ofNat 5050567264607661, Int.negSucc 2094060672159898, Int.negSucc 6124103901659962, Int.negSucc 7160901131115082, Int.negSucc 4541462659838715,
    Int.ofNat 444731393202992, Int.ofNat 4862540789392586, Int.ofNat 5854737943288062, Int.ofNat 2781415699852615, Int.negSucc 1950292952233121, Int.negSucc 4510680784896195, Int.negSucc 2888805956598049, Int.ofNat 1069125672224999,
    Int.ofNat 3292273382025023, Int.ofNat 1699828786900543, Int.negSucc 1436607608500015, Int.negSucc 2222734896415706, Int.negSucc 84311421279443, Int.ofNat 1651895855205383, Int.ofNat 663230770820866, Int.negSucc 1016208633026467,
    Int.negSucc 668900455874223, Int.ofNat 640373790413588, Int.ofNat 457490193866586, Int.negSucc 449341016694711, Int.negSucc 218036856422170, Int.ofNat 325174835794520, Int.ofNat 20329851234936, Int.negSucc 183435826130437,
    Int.ofNat 70944441920738, Int.ofNat 53958745419460, Int.negSucc 61382570942361, Int.ofNat 11095483653489, Int.ofNat 21050777638519, Int.negSucc 22115613023416, Int.ofNat 2956333349401, Int.negSucc 27984480421302
]
]

private def cd_LL_l2a_all_fst_p1 : List (List Int) := [
  [
    Int.ofNat 27620210100728818802520, Int.negSucc 110848542468054397782002, Int.ofNat 36841610840831233757872, Int.ofNat 227347150093442859787150, Int.negSucc 223957992615752384684435, Int.negSucc 103926881318444923946914, Int.ofNat 256414658448291943393593, Int.negSucc 81551230951954969153371,
    Int.negSucc 92333698020911144616962, Int.ofNat 87204510148201520397141, Int.negSucc 16594022266433131946913, Int.negSucc 14199138033360828872168, Int.ofNat 11162260839824588521571, Int.negSucc 3915645207925845334442, Int.ofNat 839913650131678293193, Int.negSucc 109971860734866895414,
    Int.ofNat 7052738571500938915, Int.negSucc 267500230059715896, Int.negSucc 12854506109423957, Int.negSucc 1288442983524153, Int.ofNat 3846365678178025, Int.ofNat 7183592680411836, Int.ofNat 7158834996532996, Int.ofNat 3523417904461860,
    Int.negSucc 1860590588327390, Int.negSucc 5816540751368095, Int.negSucc 5792990559879226, Int.negSucc 1858891946086683, Int.ofNat 2957047958320887, Int.ofNat 4807797687510572, Int.ofNat 2341241408825122, Int.negSucc 1830154287443399,
    Int.negSucc 3502857280424459, Int.negSucc 1255049711099763, Int.ofNat 1916784283036504, Int.ofNat 2181613590200674, Int.negSucc 306123991827171, Int.negSucc 1801121274622305, Int.negSucc 436486501232958, Int.ofNat 1193041639309622,
    Int.ofNat 546221019983269, Int.negSucc 775058187338400, Int.negSucc 381661170038671, Int.ofNat 531862411808074, Int.ofNat 160667242497379, Int.negSucc 361582159633786, Int.ofNat 21539342342481, Int.ofNat 187901267925739,
    Int.negSucc 93069742316250, Int.negSucc 46725160185338, Int.ofNat 68861509100770, Int.negSucc 18942257929585, Int.negSucc 18090555808993, Int.ofNat 22529472165337, Int.negSucc 2562861712092, Int.ofNat 29855495423878
],
  [
    Int.negSucc 10586763733894384024011, Int.ofNat 127595129304805665484897, Int.negSucc 109560276517383675248781, Int.negSucc 210593524803165672678449, Int.ofNat 303847311096905546777172, Int.ofNat 25626106878590365679912, Int.negSucc 261932575270767761839134, Int.ofNat 134481466795620552480029,
    Int.ofNat 61988974736100503310772, Int.negSucc 90939051073116373868180, Int.ofNat 28247028375612975676841, Int.ofNat 9225918330686875629199, Int.negSucc 10919484154152578207714, Int.ofNat 4441030780925898338230, Int.negSucc 1070372224845513127470, Int.ofNat 162379866727155664476,
    Int.negSucc 13831798194831220581, Int.ofNat 557239723070947387, Int.ofNat 3799907363607457, Int.ofNat 118093839499056, Int.negSucc 3461348675031066, Int.negSucc 5724167393532548, Int.negSucc 5267196864316583, Int.negSucc 2171579892415810,
    Int.ofNat 1953626410718892, Int.ofNat 4673739820554431, Int.ofNat 4237988799814832, Int.ofNat 988134172286403, Int.negSucc 2591427144606458, Int.negSucc 3661858320186309, Int.negSucc 1498218245255704, Int.ofNat 1661369862855281,
    Int.ofNat 2666352833716363, Int.ofNat 740806110388577, Int.negSucc 1610082992810095, Int.negSucc 1590038719449908, Int.ofNat 387003531305880, Int.ofNat 1388768006779178, Int.ofNat 227787115278277, Int.negSucc 952693389050985,
    Int.negSucc 351546542089943, Int.ofNat 627280727321019, Int.ofNat 249720742483303, Int.negSucc 426612119524166, Int.negSucc 94231530170293, Int.ofNat 281582820963884, Int.negSucc 33359598873326, Int.negSucc 140264413784655,
    Int.ofNat 77577107987582, Int.ofNat 31864837878293, Int.negSucc 54050128335649, Int.ofNat 16572366524076, Int.ofNat 13783410660567, Int.negSucc 18963623160138, Int.ofNat 3915989747549, Int.negSucc 24807549467129
],
  [
    Int.ofNat 173239235218626816334, Int.negSucc 89757886943695852409297, Int.ofNat 99244291573464504900037, Int.ofNat 132133703155012233913127, Int.negSucc 228984315958631551443626, Int.ofNat 11354822108309353449107, Int.ofNat 174455473468270529285359, Int.negSucc 107362705271678656913443,
    Int.negSucc 30107287170691334928732, Int.ofNat 61218962318387205432769, Int.negSucc 22710488658758352320363, Int.negSucc 4334657422623040142150, Int.ofNat 7125274250365838685301, Int.negSucc 3125000365970769308855, Int.ofNat 792076286550566537457, Int.negSucc 126751725777657694890,
    Int.ofNat 11730563805060164021, Int.negSucc 493156406344558658, Int.negSucc 1548978375301382, Int.negSucc 57108552307976, Int.ofNat 2158031541020208, Int.ofNat 3340529534187962, Int.ofNat 2912643141124261, Int.ofNat 1040560173894470,
    Int.negSucc 1302413666878111, Int.negSucc 2734254203438769, Int.negSucc 2334785868455239, Int.negSucc 402794686768644, Int.ofNat 1590950548752230, Int.ofNat 2072968040551844, Int.ofNat 743967833820388, Int.negSucc 1038560531395991,
    Int.negSucc 1509189124948423, Int.negSucc 340703066409049, Int.ofNat 966911583330979, Int.ofNat 874298029855370, Int.negSucc 275724745253299, Int.negSucc 792946938407785, Int.negSucc 90573384235653, Int.ofNat 556090339374222,
    Int.ofNat 175373368979038, Int.negSucc 369146167022035, Int.negSucc 126346238295993, Int.ofNat 249843945480626, Int.ofNat 42834215999657, Int.negSucc 161808166462140, Int.ofNat 25189129267387, Int.ofNat 78388193406792,
    Int.negSucc 46274994395928, Int.negSucc 17027418670520, Int.ofNat 31495035934986, Int.negSucc 9963698315617, Int.negSucc 8753550044540, Int.ofNat 12804132595132, Int.negSucc 4394040596901, Int.ofNat 16146822291955
],
  [
    Int.ofNat 2791117911432959537059, Int.ofNat 44123287942975219095124, Int.negSucc 57197065369422361312266, Int.negSucc 59255612370259001918187, Int.ofNat 118364702061849761354871, Int.negSucc 16013561900640165122489, Int.negSucc 82549334400795588110814, Int.ofNat 57343896341682498844309,
    Int.ofNat 10165091821515984207781, Int.negSucc 29208725656612198393400, Int.ofNat 12164569003709892287411, Int.ofNat 1396793679316909223426, Int.negSucc 3326155344806921525814, Int.ofNat 1546272183634950694804, Int.negSucc 406352921564264161820, Int.ofNat 67362454489006415035,
    Int.negSucc 6570761832181825691, Int.ofNat 290309103027587074, Int.ofNat 1330956123724220, Int.ofNat 30137032970648, Int.negSucc 1008944172876002, Int.negSucc 1444006609096365, Int.negSucc 1205748226061854, Int.negSucc 378695448441406,
    Int.ofNat 612243639938414, Int.ofNat 1182052641188179, Int.ofNat 964914959182821, Int.ofNat 120235826897240, Int.negSucc 710925496866676, Int.negSucc 875085017726133, Int.negSucc 280994842968095, Int.ofNat 469679195855037,
    Int.ofNat 637166735808354, Int.ofNat 118829663518040, Int.negSucc 426012301316703, Int.negSucc 361010423680785, Int.ofNat 134552091745075, Int.ofNat 337117197767833, Int.ofNat 25983762488368, Int.negSucc 240350798044931,
    Int.negSucc 66483683036464, Int.ofNat 160510211531372, Int.ofNat 48529298378878, Int.negSucc 108310388629390, Int.negSucc 14629501300491, Int.ofNat 69112801188738, Int.negSucc 12709925011853, Int.negSucc 32627290039670,
    Int.ofNat 19866247584167, Int.ofNat 7573560679893, Int.negSucc 14009817350071, Int.ofNat 3718689816636, Int.ofNat 6079498097046, Int.negSucc 9009557752223, Int.ofNat 5609555885932, Int.negSucc 10360070160803
],
  [
    Int.negSucc 2057548697436816034601, Int.negSucc 15403697974827474649394, Int.ofNat 22984794693435926340375, Int.ofNat 18810571740925422137042, Int.negSucc 43421004128697157630018, Int.ofNat 9021693009972821102913, Int.ofNat 27903243621516651477516, Int.negSucc 21549377051006385937883,
    Int.negSucc 2099117645663467907636, Int.ofNat 9954513354670028962129, Int.negSucc 4574623337067615431470, Int.negSucc 260560564388521197089, Int.ofNat 1112767142280097155339, Int.negSucc 547553047571018456799, Int.ofNat 148889210110086957338, Int.negSucc 25467427172009192009,
    Int.ofNat 2598800022593986013, Int.negSucc 123039570082433095, Int.negSucc 691208869896436, Int.ofNat 98472351991180, Int.ofNat 350616825568863, Int.ofNat 450714301525902, Int.ofNat 366759338640448, Int.ofNat 102141140346054,
    Int.negSucc 205531099792244, Int.negSucc 373291480435941, Int.negSucc 293734027494586, Int.negSucc 24654594534070, Int.ofNat 230262585084648, Int.ofNat 271222552248476, Int.ofNat 78739978867510, Int.negSucc 153516159801624,
    Int.negSucc 197555219071990, Int.negSucc 30503532617970, Int.ofNat 136630061570837, Int.ofNat 109892984129846, Int.negSucc 46353817495356, Int.negSucc 105167522731120, Int.negSucc 4925076795294, Int.ofNat 76001528550384,
    Int.ofNat 18677167389034, Int.negSucc 51008790554838, Int.negSucc 13801264505112, Int.ofNat 34351175111314, Int.ofNat 3609236338782, Int.negSucc 21623682158086, Int.ofNat 4485351036009, Int.ofNat 9888678885626,
    Int.negSucc 5853282891115, Int.negSucc 3204994772702, Int.ofNat 5261685861920, Int.negSucc 950198012279, Int.negSucc 3901960869170, Int.ofNat 6172494780710, Int.negSucc 5505776043463, Int.ofNat 6849841987095
],
  [
    Int.ofNat 839435156711145515068, Int.ofNat 3726129792564090638427, Int.negSucc 6459585704276647289065, Int.negSucc 4055150487069568971382, Int.ofNat 11142798645917566303925, Int.negSucc 3093580124818909616789, Int.negSucc 6571682687127992874981, Int.ofNat 5638328986038728666403,
    Int.ofNat 153330102108811450683, Int.negSucc 2367135463408584617751, Int.ofNat 1195014380708857105934, Int.ofNat 8404274834629786544, Int.negSucc 260149312097579522761, Int.ofNat 136168250106868781251, Int.negSucc 38436112436541740326, Int.ofNat 6797612498621763951,
    Int.negSucc 724188860015142879, Int.ofNat 37442748710412764, Int.negSucc 69211167103037, Int.negSucc 94929540766702, Int.negSucc 66986480267171, Int.negSucc 96254974244780, Int.negSucc 81064675563661, Int.negSucc 19964130328581,
    Int.ofNat 48608628916389, Int.ofNat 84008357253105, Int.ofNat 64038507327513, Int.ofNat 3059812520653, Int.negSucc 52899652577645, Int.negSucc 60096273610803, Int.negSucc 15862444525247, Int.ofNat 35537071025738,
    Int.ofNat 43803301685551, Int.ofNat 5553331289846, Int.negSucc 31168644982350, Int.negSucc 23981052138864, Int.ofNat 11171193971847, Int.ofNat 23453191194556, Int.ofNat 486546715822, Int.negSucc 17148353977741,
    Int.negSucc 3766812793460, Int.ofNat 11564155593866, Int.ofNat 2811289932275, Int.negSucc 7773850893282, Int.negSucc 607573681564, Int.ofNat 4827008127548, Int.negSucc 1129176983709, Int.negSucc 1954973500895,
    Int.ofNat 627188902047, Int.ofNat 1968333863317, Int.negSucc 2305787959385, Int.negSucc 131647181351, Int.ofNat 3490663540270, Int.negSucc 5738976325150, Int.ofNat 6162393721254, Int.negSucc 6352214361609
],
  [
    Int.negSucc 213156382297103893175, Int.negSucc 598962561700162079645, Int.ofNat 1233268432563962124307, Int.ofNat 560129496825319157164, Int.negSucc 1935544065142220772335, Int.ofNat 670488554134038163629, Int.ofNat 1042703641520319536828, Int.negSucc 995590013882398282409,
    Int.ofNat 34842339023459507492, Int.ofNat 380581576675648589794, Int.negSucc 210131923862038560917, Int.ofNat 7575048546908989070, Int.ofNat 41120523022491865751, Int.negSucc 22968879990862771373, Int.ofNat 6758725084703636637, Int.negSucc 1245825853910532278,
    Int.ofNat 138496446363593159, Int.negSucc 7402338290872844, Int.ofNat 200536167586097, Int.negSucc 22379881002737, Int.negSucc 8857821963128, Int.ofNat 17654948037445, Int.ofNat 13719973870988, Int.ofNat 2288751059277,
    Int.negSucc 7954302301415, Int.negSucc 12849057309230, Int.negSucc 9447609017929, Int.negSucc 43545226494, Int.ofNat 8287218405807, Int.ofNat 9045323257496, Int.ofNat 2113548453684, Int.negSucc 5614997254055,
    Int.negSucc 6601223342376, Int.negSucc 626227487267, Int.ofNat 4849806751049, Int.ofNat 3548707259461, Int.negSucc 1840842284392, Int.negSucc 3559521274112, Int.ofNat 32515636614, Int.ofNat 2638504130182,
    Int.ofNat 502324982801, Int.negSucc 1790481616497, Int.negSucc 378056131416, Int.ofNat 1200482878454, Int.ofNat 53357420255, Int.negSucc 722481195002, Int.ofNat 186499845098, Int.ofNat 150973455040,
    Int.ofNat 505520242736, Int.negSucc 1591667584607, Int.ofNat 1850955608935, Int.negSucc 410507556902, Int.negSucc 2224867537675, Int.ofNat 4518079569810, Int.negSucc 5482353561449, Int.ofNat 5592560404898
],
  [
    Int.ofNat 33649604989691975361, Int.ofNat 56278863847365345971, Int.negSucc 150464002289254956787, Int.negSucc 35769736489040306595, Int.ofNat 208052122946969750221, Int.negSucc 95541866321546845063, Int.negSucc 95200258315413558605, Int.ofNat 110954504057819765334,
    Int.negSucc 14997576770934139498, Int.negSucc 35930308712262601913, Int.ofNat 23422638546761802047, Int.negSucc 2462558679319345836, Int.negSucc 3721824836924592863, Int.ofNat 2326753834537360339, Int.negSucc 722862282372640594, Int.ofNat 143632031231340379,
    Int.negSucc 17896502511317944, Int.ofNat 664591537295567, Int.ofNat 60582761400841, Int.ofNat 59809317386827, Int.negSucc 5093573286240, Int.negSucc 7984004969547, Int.negSucc 691975809561, Int.ofNat 502742766936,
    Int.ofNat 654108262624, Int.ofNat 937814403367, Int.ofNat 663455717443, Int.negSucc 63600028264, Int.negSucc 661206188436, Int.negSucc 664426274003, Int.negSucc 111009736318, Int.ofNat 456801585982,
    Int.ofNat 487144114412, Int.ofNat 11985457302, Int.negSucc 384006059151, Int.negSucc 251815646396, Int.ofNat 162946711027, Int.ofNat 267645809813, Int.negSucc 19812332734, Int.negSucc 205875830982,
    Int.negSucc 25361451025, Int.ofNat 141109404278, Int.ofNat 20124821967, Int.negSucc 95792262720, Int.ofNat 7212587114, Int.ofNat 41944474701, Int.negSucc 12522542078, Int.ofNat 138665309631,
    Int.negSucc 705648182344, Int.ofNat 1585105254411, Int.negSucc 1893655207551, Int.ofNat 651426971525, Int.ofNat 1914844656365, Int.negSucc 4344103251200, Int.ofNat 5538343281382, Int.negSucc 5719536471763
]
]

private def cd_LL_l2a_all_fst_p2 : List (List Int) := [
  [
    Int.negSucc 3490720326758287020, Int.ofNat 3507414182882448659, Int.ofNat 5109219263694557813, Int.negSucc 9960502332250284629, Int.ofNat 2698738983761140500, Int.ofNat 8250358304376162762, Int.negSucc 8517881394604133261, Int.ofNat 227877551284823316,
    Int.ofNat 4505066143018676671, Int.negSucc 2763064202830380273, Int.ofNat 25554090321195459, Int.ofNat 669997568264812296, Int.negSucc 322356934350895093, Int.ofNat 68201653472976449, Int.negSucc 8739291516869975, Int.negSucc 89811658925904,
    Int.ofNat 1238282832348844, Int.negSucc 199641624246418, Int.negSucc 136049280561617, Int.ofNat 6421939726369, Int.ofNat 19199418002377, Int.ofNat 400264793666, Int.negSucc 2159180210979, Int.negSucc 97938007775,
    Int.ofNat 248494622122, Int.ofNat 77005760416, Int.ofNat 18826221835, Int.negSucc 21762554413, Int.negSucc 52008730359, Int.negSucc 38212441005, Int.ofNat 5319781327, Int.ofNat 37041568511,
    Int.ofNat 27778602694, Int.negSucc 8175103363, Int.negSucc 27374080375, Int.negSucc 11791384591, Int.ofNat 15277375546, Int.ofNat 15602823401, Int.negSucc 4904852758, Int.negSucc 12851490305,
    Int.ofNat 307711032, Int.ofNat 9304953707, Int.negSucc 130336157, Int.negSucc 4201059934, Int.negSucc 5920269238, Int.ofNat 23142268084, Int.negSucc 29685859533, Int.negSucc 98964579476,
    Int.ofNat 631021104579, Int.negSucc 1584537248116, Int.ofNat 2193225276290, Int.negSucc 1344940120850, Int.negSucc 1035958373737, Int.ofNat 3617557215445, Int.negSucc 5118633197155, Int.ofNat 5505060666061
],
  [
    Int.negSucc 169262453888227182, Int.negSucc 1255915775205309500, Int.ofNat 2537255276988407937, Int.ofNat 353889374314811462, Int.negSucc 3942329853352028469, Int.ofNat 2935721167692282457, Int.ofNat 1028352158876528949, Int.negSucc 2648444315882896460,
    Int.ofNat 1121980328283192803, Int.ofNat 463372869840219531, Int.negSucc 604850111162227806, Int.ofNat 177707328324107475, Int.ofNat 21037143634974755, Int.negSucc 23742606085906840, Int.ofNat 7397141858119132, Int.negSucc 2791749837591604,
    Int.ofNat 433222654241712, Int.ofNat 242366667068203, Int.negSucc 10596426327088, Int.negSucc 43865970656664, Int.negSucc 2756265278423, Int.ofNat 5896778752540, Int.ofNat 658080652859, Int.negSucc 663078794149,
    Int.negSucc 62766710344, Int.ofNat 101267962532, Int.ofNat 37509893679, Int.negSucc 3771173652, Int.negSucc 26511147423, Int.negSucc 28494301540, Int.negSucc 7045113861, Int.ofNat 17045383508,
    Int.ofNat 21019194599, Int.ofNat 2378333009, Int.negSucc 14766503996, Int.negSucc 11243615657, Int.ofNat 5016061013, Int.ofNat 11214311673, Int.negSucc 25501561, Int.negSucc 7579093286,
    Int.negSucc 1961349474, Int.ofNat 5455057836, Int.ofNat 1142230912, Int.negSucc 4734287154, Int.ofNat 6417433029, Int.negSucc 22101198688, Int.ofNat 53127653811, Int.ofNat 11072484602,
    Int.negSucc 455375626164, Int.ofNat 1412664540546, Int.negSucc 2278683803607, Int.ofNat 1916994011171, Int.ofNat 38003764203, Int.negSucc 2507849910185, Int.ofNat 4143955547761, Int.negSucc 4678418078408
],
  [
    Int.ofNat 228045074410728097, Int.negSucc 1146246920243274229, Int.ofNat 701784456273258724, Int.ofNat 2027222762087903852, Int.negSucc 2664980786323148891, Int.negSucc 336642672397429030, Int.ofNat 2487246120394257050, Int.negSucc 1305110163106536423,
    Int.negSucc 577248280627569192, Int.ofNat 876071913353637290, Int.negSucc 271632346308684610, Int.negSucc 80723160446233403, Int.ofNat 87750615566591899, Int.negSucc 33040149114420501, Int.ofNat 9237326633741799, Int.negSucc 1555647372606495,
    Int.negSucc 271966370364449, Int.ofNat 19061714247035, Int.ofNat 81833082290345, Int.ofNat 7071425334011, Int.negSucc 13596440192068, Int.negSucc 2396501031677, Int.ofNat 1788043066421, Int.ofNat 394758220216,
    Int.negSucc 206110992047, Int.negSucc 44706403328, Int.ofNat 27264726828, Int.ofNat 12447490243, Int.ofNat 1580642639, Int.negSucc 4439387822, Int.negSucc 6649871981, Int.negSucc 3170629904,
    Int.ofNat 2832898280, Int.ofNat 4961492842, Int.ofNat 1000478256, Int.negSucc 2787000110, Int.negSucc 2722295982, Int.ofNat 1090488935, Int.ofNat 2259744110, Int.negSucc 98172899,
    Int.negSucc 1559596528, Int.negSucc 332857692, Int.ofNat 1427670221, Int.ofNat 1046343266, Int.negSucc 7270646230, Int.ofNat 24533844929, Int.negSucc 57530912962, Int.ofNat 9209524201,
    Int.ofNat 412108128744, Int.negSucc 1390020125694, Int.ofNat 2373746003097, Int.negSucc 2197668251604, Int.ofNat 376026233189, Int.ofNat 2104279939670, Int.negSucc 3857740991320, Int.ofNat 4499744472967
],
  [
    Int.ofNat 85056441039987791, Int.negSucc 245133994349320419, Int.negSucc 130943312923831304, Int.ofNat 817996506688987362, Int.negSucc 390540379447028157, Int.negSucc 786583650786682655, Int.ofNat 901244565842365832, Int.ofNat 16233697054833902,
    Int.negSucc 522231601423011421, Int.ofNat 287761301046449977, Int.ofNat 15001651905689334, Int.negSucc 77122930045200439, Int.ofNat 39615881995691999, Int.negSucc 13210769079993203, Int.ofNat 2836428874820596, Int.ofNat 164233958086929,
    Int.negSucc 32824295269810, Int.negSucc 126751231554403, Int.negSucc 11518770636035, Int.ofNat 25942540896558, Int.ofNat 5778974488187, Int.negSucc 4055751008216, Int.negSucc 1289010463326, Int.ofNat 516656269015,
    Int.ofNat 182641348710, Int.negSucc 73061638009, Int.negSucc 28171684141, Int.ofNat 11249069089, Int.ofNat 13955333358, Int.ofNat 8080756524, Int.negSucc 1760013363, Int.negSucc 8664037924,
    Int.negSucc 6454262856, Int.ofNat 2219991136, Int.ofNat 6561063027, Int.ofNat 2487508350, Int.negSucc 3576500012, Int.negSucc 3806967408, Int.ofNat 1421488846, Int.ofNat 3008723880,
    Int.negSucc 78405415, Int.negSucc 2333784973, Int.negSucc 112497447, Int.ofNat 455986137, Int.ofNat 7130883057, Int.negSucc 31044505190, Int.ofNat 87106313765, Int.negSucc 109703014820,
    Int.negSucc 194942042630, Int.ofNat 1149930768558, Int.negSucc 2426068542693, Int.ofNat 2865676622113, Int.negSucc 1641952502160, Int.negSucc 597733081384, Int.ofNat 2435397367988, Int.negSucc 3223995286386
],
  [
    Int.negSucc 15054154723366123, Int.ofNat 198928327657939816, Int.negSucc 254286321204847121, Int.negSucc 200244414124030134, Int.ofNat 561206439311687042, Int.negSucc 234599976872575374, Int.negSucc 306180959575371566, Int.ofNat 361296209092661899,
    Int.negSucc 56638882789160237, Int.negSucc 118007674327517233, Int.ofNat 78509633576066250, Int.negSucc 11493872376219126, Int.negSucc 5978071854134141, Int.ofNat 3804237390050670, Int.negSucc 1682475840364696, Int.ofNat 313078344835399,
    Int.ofNat 139622893594484, Int.ofNat 11791715168974, Int.negSucc 41689402992733, Int.negSucc 10324672930711, Int.ofNat 7832991721838, Int.ofNat 3117104460002, Int.negSucc 1125785410156, Int.negSucc 608566834180,
    Int.ofNat 131080100920, Int.ofNat 78102509028, Int.negSucc 22994018032, Int.negSucc 10164076481, Int.ofNat 7994041452, Int.ofNat 8353025478, Int.ofNat 1916182704, Int.negSucc 4316338342,
    Int.negSucc 5443531843, Int.negSucc 894635315, Int.ofNat 3884641634, Int.ofNat 2896090386, Int.negSucc 1194547347, Int.negSucc 2837826257, Int.negSucc 131467825, Int.ofNat 1970632725,
    Int.ofNat 389512366, Int.negSucc 1109550730, Int.negSucc 250750463, Int.ofNat 1650619196, Int.negSucc 6683142289, Int.ofNat 27325421728, Int.negSucc 81981354188, Int.ofNat 115830425543,
    Int.ofNat 144527574250, Int.negSucc 1029977138951, Int.ofNat 2283484025837, Int.negSucc 2832768776108, Int.ofNat 1835649068501, Int.ofNat 192359874832, Int.negSucc 1939052922959, Int.ofNat 2732897029884
],
  [
    Int.negSucc 28783799573430942, Int.ofNat 192755733847402165, Int.negSucc 112618102852706770, Int.negSucc 381137816211855870, Int.ofNat 446019721124854525, Int.ofNat 133266785527418097, Int.negSucc 467941478571716080, Int.ofNat 187375420578703306,
    Int.ofNat 145043360890485429, Int.negSucc 159200895204751591, Int.ofNat 37828919987440406, Int.ofNat 19619618663788631, Int.negSucc 17810891342664619, Int.ofNat 7211221621953032, Int.negSucc 1727433057617048, Int.ofNat 63739540003423,
    Int.negSucc 19591393644056, Int.ofNat 57243262150644, Int.ofNat 13840291947782, Int.negSucc 12972117116672, Int.negSucc 5796777669376, Int.ofNat 2141488479221, Int.ofNat 1467314873450, Int.negSucc 263349461273,
    Int.negSucc 267028035021, Int.ofNat 27532549251, Int.ofNat 35912079243, Int.negSucc 5750674398, Int.negSucc 5643042480, Int.ofNat 1521940899, Int.ofNat 2776801154, Int.ofNat 1082484115,
    Int.negSucc 874716814, Int.negSucc 1694892898, Int.negSucc 437822872, Int.ofNat 1022583719, Int.ofNat 816287546, Int.negSucc 285407151, Int.negSucc 806507545, Int.ofNat 117045054,
    Int.ofNat 513761988, Int.negSucc 81836988, Int.negSucc 465229951, Int.negSucc 577084999, Int.ofNat 7164359211, Int.negSucc 31995285891, Int.ofNat 105300522199, Int.negSucc 206366369299,
    Int.ofNat 78097083356, Int.ofNat 721292711102, Int.negSucc 2167671689750, Int.ofNat 3273170782902, Int.negSucc 2928252060418, Int.ofNat 1288411470026, Int.ofNat 395896535948, Int.negSucc 1258414125426
],
  [
    Int.negSucc 10937513661346897, Int.ofNat 43593843099946133, Int.ofNat 16730950499774347, Int.negSucc 143024586826249320, Int.ofNat 64875471819456253, Int.ofNat 144828013038559969, Int.negSucc 153363936789631945, Int.negSucc 14601848842451811,
    Int.ofNat 95797004093043707, Int.negSucc 48402420279619585, Int.negSucc 4419866329743809, Int.ofNat 14962511694471554, Int.negSucc 8291062508660660, Int.ofNat 2613283372272696, Int.negSucc 338774018242600, Int.ofNat 37901493370333,
    Int.negSucc 67708185123330, Int.negSucc 12953263986523, Int.ofNat 18625437629825, Int.ofNat 8526472133510, Int.negSucc 3608712887611, Int.negSucc 2811986798529, Int.ofNat 453595140473, Int.ofNat 646596565677,
    Int.negSucc 27985097979, Int.negSucc 109381906500, Int.ofNat 2373943595, Int.ofNat 14577159062, Int.negSucc 3739500947, Int.negSucc 4707902531, Int.ofNat 632334048, Int.ofNat 3003239738,
    Int.ofNat 1901852799, Int.negSucc 700254301, Int.negSucc 2100542602, Int.negSucc 703253195, Int.ofNat 1147803923, Int.ofNat 1141324056, Int.negSucc 438651290, Int.negSucc 1043600935,
    Int.ofNat 141141194, Int.ofNat 831912338, Int.ofNat 61622840, Int.negSucc 168100613, Int.negSucc 5715130133, Int.ofNat 28241181148, Int.negSucc 95565743123, Int.ofNat 202292141810,
    Int.negSucc 134763575756, Int.negSucc 527246704634, Int.ofNat 1847848312482, Int.negSucc 3008870354035, Int.ofNat 2959980221575, Int.negSucc 1699016874016, Int.ofNat 269118732977, Int.ofNat 510636133324
],
  [
    Int.ofNat 3191966608738248, Int.negSucc 47687259218048377, Int.ofNat 53208625134681895, Int.ofNat 63813454027226038, Int.negSucc 131219090126899459, Int.ofNat 28086270620317149, Int.ofNat 91141259423997436, Int.negSucc 76382614159428709,
    Int.negSucc 2641684098064167, Int.ofNat 32737255458686100, Int.negSucc 16456966100197615, Int.ofNat 834147372944252, Int.ofNat 2380859227436873, Int.negSucc 1383444232599267, Int.ofNat 389563239881903, Int.ofNat 566507232759,
    Int.ofNat 11898535591918, Int.negSucc 23119255462505, Int.negSucc 9746517638324, Int.ofNat 5478782179404, Int.ofNat 4359512750409, Int.negSucc 749490025031, Int.negSucc 1261836393456, Int.ofNat 12980046119,
    Int.ofNat 272564991523, Int.ofNat 21163826091, Int.negSucc 43751521369, Int.negSucc 3812320141, Int.ofNat 4744349028, Int.negSucc 2058632616, Int.negSucc 1747181343, Int.ofNat 1349575941,
    Int.ofNat 1889441870, Int.ofNat 360486551, Int.negSucc 1172017101, Int.negSucc 1015672266, Int.ofNat 348257647, Int.ofNat 858145330, Int.ofNat 163293058, Int.negSucc 563404679,
    Int.negSucc 265950329, Int.ofNat 198009779, Int.ofNat 168117438, Int.negSucc 351451881, Int.ofNat 5009128484, Int.negSucc 26099560186, Int.ofNat 93390634058, Int.negSucc 216889992529,
    Int.ofNat 216616616633, Int.ofNat 330313784559, Int.negSucc 1591565706290, Int.ofNat 2886427954250, Int.negSucc 3162557119933, Int.ofNat 2245073953983, Int.negSucc 1018600820243, Int.ofNat 295927761459
]
]

private def cd_LL_l2a_all_fst_p3 : List (List Int) := [
  [
    Int.ofNat 5896561462609431, Int.negSucc 48075601524968823, Int.ofNat 28442710578044044, Int.ofNat 97376695237098843, Int.negSucc 109090893970177030, Int.negSucc 40195273620631793, Int.ofNat 118002582337399197, Int.negSucc 41239804178593107,
    Int.negSucc 40231245124286685, Int.ofNat 39857108077650328, Int.negSucc 8436437603549847, Int.negSucc 5771172865756597, Int.ofNat 5012435337030563, Int.negSucc 1898499337956892, Int.ofNat 381944797674651, Int.negSucc 57495559932458,
    Int.ofNat 28569104515021, Int.ofNat 7933934655226, Int.negSucc 7407962646771, Int.negSucc 5473457497040, Int.ofNat 1224763070920, Int.ofNat 2031216573700, Int.ofNat 13283558163, Int.negSucc 534631154928,
    Int.negSucc 68583909344, Int.ofNat 108309867449, Int.ofNat 21294912669, Int.negSucc 16729531538, Int.negSucc 2849511616, Int.ofNat 2155699757, Int.negSucc 688047519, Int.negSucc 892371579,
    Int.ofNat 359101985, Int.ofNat 708659898, Int.ofNat 235505945, Int.negSucc 395523501, Int.negSucc 351025400, Int.ofNat 105534894, Int.ofNat 243228971, Int.ofNat 14952622,
    Int.negSucc 103666139, Int.ofNat 94505206, Int.negSucc 42394926, Int.ofNat 81172447, Int.negSucc 4594122922, Int.ofNat 26856203660, Int.negSucc 103384585602, Int.ofNat 273234722391,
    Int.negSucc 404579902575, Int.ofNat 44240207321, Int.ofNat 1174512045635, Int.negSucc 2779455255890, Int.ofNat 3648360228439, Int.negSucc 3292428989167, Int.ofNat 2381021266760, Int.negSucc 1754111232517
],
  [
    Int.ofNat 2436744564797239, Int.negSucc 10292451916806712, Int.negSucc 3626864511586362, Int.ofNat 32863983917543576, Int.negSucc 13797027926166935, Int.negSucc 34266976627367606, Int.ofNat 34040370364687269, Int.ofNat 5285784033213045,
    Int.negSucc 22661746892570328, Int.ofNat 10833196133337437, Int.ofNat 1476604786000589, Int.negSucc 3821014702860853, Int.ofNat 2028971172937808, Int.negSucc 576679330896599, Int.ofNat 102517344777939, Int.negSucc 32594334253744,
    Int.negSucc 2968697117766, Int.ofNat 8559490701770, Int.ofNat 5403859674522, Int.negSucc 1929661070534, Int.negSucc 2714439420517, Int.ofNat 18134198592, Int.ofNat 884457154828, Int.ofNat 147576137778,
    Int.negSucc 214892847101, Int.negSucc 61119163129, Int.ofNat 40048073874, Int.ofNat 14698028885, Int.negSucc 4948548706, Int.negSucc 1186804475, Int.ofNat 618541096, Int.negSucc 922679254,
    Int.negSucc 821320318, Int.ofNat 310882682, Int.ofNat 806499803, Int.ofNat 273662675, Int.negSucc 495939037, Int.negSucc 406521707, Int.ofNat 227636458, Int.ofNat 363934586,
    Int.negSucc 160919313, Int.negSucc 345689893, Int.ofNat 215251053, Int.ofNat 235870574, Int.ofNat 2536547990, Int.negSucc 16663621528, Int.ofNat 64723659987, Int.negSucc 176264352035,
    Int.ofNat 274653191403, Int.negSucc 60760281944, Int.negSucc 735069022034, Int.ofNat 1838254253701, Int.negSucc 2509565268258, Int.ofNat 2378327119936, Int.negSucc 1835523120564, Int.ofNat 1432136479817
],
  [
    Int.negSucc 907947422504775, Int.ofNat 15065469893698129, Int.negSucc 15222035853508780, Int.negSucc 23082953382590171, Int.ofNat 39986186531220461, Int.negSucc 2934066056693568, Int.negSucc 31455394599980943, Int.ofNat 21189608200520357,
    Int.ofNat 4152563726504695, Int.negSucc 11039595656993650, Int.ofNat 4593935497527719, Int.ofNat 300254639602031, Int.negSucc 1029621687007850, Int.ofNat 484707953235965, Int.negSucc 110171545668905, Int.ofNat 18361336931766,
    Int.negSucc 9883106045058, Int.negSucc 3817704391222, Int.ofNat 2689056782104, Int.ofNat 2969437416900, Int.negSucc 198966418105, Int.negSucc 1238209664846, Int.negSucc 221880131071, Int.ofNat 359360254637,
    Int.ofNat 123705992062, Int.negSucc 80381160629, Int.negSucc 39338801591, Int.ofNat 13812525650, Int.ofNat 9032562083, Int.negSucc 1060984479, Int.negSucc 915185121, Int.negSucc 241363424,
    Int.negSucc 599246039, Int.negSucc 185943980, Int.ofNat 419451943, Int.ofNat 425568074, Int.negSucc 78131073, Int.negSucc 390127480, Int.negSucc 114798527, Int.ofNat 269702364,
    Int.ofNat 234541322, Int.negSucc 139406042, Int.negSucc 341335757, Int.ofNat 93755223, Int.negSucc 2297792133, Int.ofNat 17359369599, Int.negSucc 72142369278, Int.ofNat 210946683375,
    Int.negSucc 383916635688, Int.ofNat 278151268397, Int.ofNat 484946759955, Int.negSucc 1749733028119, Int.ofNat 2743511992296, Int.negSucc 2927035379869, Int.ofNat 2573331817541, Int.negSucc 2239344461244
],
  [
    Int.negSucc 1669409960387056, Int.ofNat 14889584758860765, Int.negSucc 8808616282545070, Int.negSucc 30334642986293091, Int.ofNat 33091094453892562, Int.ofNat 13512409569892202, Int.negSucc 36295895314604337, Int.ofNat 11591195731426620,
    Int.ofNat 13098856742505486, Int.negSucc 12260939933618994, Int.ofNat 2340212354588619, Int.ofNat 1989368681525160, Int.negSucc 1624015571599379, Int.ofNat 590316857544171, Int.negSucc 130634176661097, Int.ofNat 25078128257300,
    Int.negSucc 94659196597, Int.negSucc 3014402587309, Int.negSucc 2551542960599, Int.ofNat 554549973791, Int.ofNat 1462910761253, Int.ofNat 224093597076, Int.negSucc 521971369542, Int.negSucc 198228692447,
    Int.ofNat 133725381886, Int.ofNat 79244611405, Int.negSucc 26491401043, Int.negSucc 22427033591, Int.ofNat 3817125214, Int.ofNat 4789380622, Int.negSucc 78133001, Int.negSucc 467848017,
    Int.negSucc 102571326, Int.negSucc 234899440, Int.negSucc 109108349, Int.ofNat 136847944, Int.ofNat 180689247, Int.ofNat 16055726, Int.negSucc 122069621, Int.negSucc 112228160,
    Int.negSucc 7383289, Int.ofNat 137608581, Int.ofNat 203279534, Int.negSucc 106142406, Int.ofNat 1219839014, Int.negSucc 11937290192, Int.ofNat 54324319766, Int.negSucc 174455163007,
    Int.ofNat 371547334734, Int.negSucc 427738026871, Int.negSucc 28186157542, Int.ofNat 1034861000722, Int.negSucc 2055438621697, Int.ofNat 2544114599894, Int.negSucc 2536834080642, Int.ofNat 2400304106353
],
  [
    Int.negSucc 688366334792371, Int.ofNat 2718051028478508, Int.ofNat 1212235605736936, Int.negSucc 8795717654003029, Int.ofNat 3054619607032680, Int.ofNat 9698319827577691, Int.negSucc 8754853875922217, Int.negSucc 2121593427188442,
    Int.ofNat 6349580065422277, Int.negSucc 2780039371104712, Int.negSucc 581950588640684, Int.ofNat 1117142184964911, Int.negSucc 559909110564394, Int.ofNat 159191196252145, Int.negSucc 32937370996242, Int.ofNat 4013574452829,
    Int.ofNat 2471836102077, Int.ofNat 1559926449624, Int.negSucc 937039115556, Int.negSucc 1418329398229, Int.negSucc 98303313998, Int.ofNat 657137718319, Int.ofNat 244740162141, Int.negSucc 198357339821,
    Int.negSucc 129850055990, Int.ofNat 43008230730, Int.ofNat 45004665071, Int.negSucc 6964088182, Int.negSucc 12288588933, Int.ofNat 390704332, Int.ofNat 2575788170, Int.ofNat 408549489,
    Int.negSucc 96876299, Int.negSucc 160691938, Int.negSucc 299657962, Int.negSucc 84733277, Int.ofNat 193540919, Int.ofNat 142106713, Int.negSucc 72359260, Int.negSucc 67041563,
    Int.ofNat 50075012, Int.negSucc 31374194, Int.negSucc 158382862, Int.ofNat 30802872, Int.ofNat 107206151, Int.ofNat 2965696641, Int.negSucc 17026975697, Int.ofNat 65425422948,
    Int.negSucc 173143247839, Int.ofNat 279187113743, Int.negSucc 200110084989, Int.negSucc 182381221397, Int.ofNat 718015934029, Int.negSucc 1127511231758, Int.ofNat 1304731802663, Int.negSucc 1336119581760
],
  [
    Int.ofNat 337945681216253, Int.negSucc 5606271856674602, Int.ofNat 5237677117426373, Int.ofNat 9238682328187370, Int.negSucc 14371464043470209, Int.negSucc 359826674974802, Int.ofNat 12180142701692527, Int.negSucc 7037981550101673,
    Int.negSucc 2357620850491975, Int.ofNat 4234389996096921, Int.negSucc 1516846909643152, Int.negSucc 271025829755084, Int.ofNat 443391149197560, Int.negSucc 189822908971514, Int.ofNat 45975854818888, Int.negSucc 8971845181097,
    Int.ofNat 235947991715, Int.ofNat 1067277245630, Int.ofNat 1062441507810, Int.negSucc 131106525753, Int.negSucc 704924491636, Int.negSucc 220953078753, Int.ofNat 264910173183, Int.ofNat 174121018001,
    Int.negSucc 62599622742, Int.negSucc 74487319857, Int.ofNat 9187020879, Int.ofNat 23476364177, Int.negSucc 628763322, Int.negSucc 6300583941, Int.negSucc 308207130, Int.ofNat 1437107012,
    Int.ofNat 357286440, Int.negSucc 111615797, Int.negSucc 207637299, Int.negSucc 184073463, Int.ofNat 60158959, Int.ofNat 195968620, Int.ofNat 925848, Int.negSucc 190879646,
    Int.negSucc 21440324, Int.ofNat 232802373, Int.ofNat 126421375, Int.negSucc 282690051, Int.ofNat 284037458, Int.negSucc 5133390750, Int.ofNat 27251697207, Int.negSucc 96080769155,
    Int.ofNat 236911433686, Int.negSucc 364929413012, Int.ofNat 249786829057, Int.ofNat 240369762723, Int.negSucc 895471579333, Int.ofNat 1369885529017, Int.negSucc 1562006835112, Int.ofNat 1596037994762
],
  [
    Int.ofNat 570115707803679, Int.negSucc 5274799466708241, Int.ofNat 3101284716634083, Int.ofNat 10760290363501476, Int.negSucc 11518866715471785, Int.negSucc 5014148049911618, Int.ofNat 12742387741274513, Int.negSucc 3804873566892325,
    Int.negSucc 4780081041400631, Int.ofNat 4303702467476266, Int.negSucc 751873052293595, Int.negSucc 749845397101314, Int.ofNat 588398755172967, Int.negSucc 212974277197089, Int.ofNat 48586955782027, Int.negSucc 7182939865040,
    Int.negSucc 296378144868, Int.negSucc 546669438365, Int.ofNat 341051047304, Int.ofNat 614015882565, Int.ofNat 112497670435, Int.negSucc 313588686599, Int.negSucc 185126583639, Int.ofNat 89062461000,
    Int.ofNat 105030585593, Int.negSucc 11195857224, Int.negSucc 39306811205, Int.negSucc 1650477107, Int.ofNat 11589943962, Int.ofNat 1201735315, Int.negSucc 3012269208, Int.negSucc 459109178,
    Int.ofNat 650739107, Int.ofNat 210443715, Int.negSucc 15577702, Int.negSucc 81451619, Int.negSucc 125247192, Int.negSucc 7293218, Int.ofNat 145256128, Int.ofNat 74478156,
    Int.negSucc 146600980, Int.negSucc 172559446, Int.ofNat 83553976, Int.ofNat 251237309, Int.ofNat 467666561, Int.negSucc 1160270228, Int.negSucc 1531439595, Int.ofNat 22258098185,
    Int.negSucc 105412851764, Int.ofNat 278612515240, Int.negSucc 443511183128, Int.ofNat 405607662497, Int.negSucc 96377386391, Int.negSucc 324867611772, Int.ofNat 651730746865, Int.negSucc 808487358588
],
  [
    Int.ofNat 219171763869823, Int.negSucc 735056246068193, Int.negSucc 520523988233765, Int.ofNat 2548326808158780, Int.negSucc 551912311808944, Int.negSucc 3089977871769211, Int.ofNat 2402687105775172, Int.ofNat 929736499556509,
    Int.negSucc 1974365749490134, Int.ofNat 753327107266753, Int.ofNat 246958771478650, Int.negSucc 358425655097580, Int.ofNat 169193477233643, Int.negSucc 47119755548594, Int.ofNat 8855852579128, Int.negSucc 515531196418,
    Int.ofNat 112835932827, Int.negSucc 398744167567, Int.negSucc 395791647411, Int.ofNat 35148014732, Int.ofNat 313890724814, Int.ofNat 145053169999, Int.negSucc 119371426462, Int.negSucc 122688357218,
    Int.ofNat 17466409089, Int.ofNat 57141792705, Int.ofNat 5327076332, Int.negSucc 19102363073, Int.negSucc 3902183751, Int.ofNat 5387503912, Int.ofNat 1321085921, Int.negSucc 1461034697,
    Int.negSucc 440953613, Int.ofNat 330965353, Int.ofNat 197325293, Int.ofNat 18777742, Int.negSucc 65280351, Int.negSucc 101035045, Int.negSucc 39311112, Int.ofNat 84139273,
    Int.ofNat 124194672, Int.ofNat 3938853, Int.negSucc 174369804, Int.negSucc 103985544, Int.negSucc 714428300, Int.ofNat 4913722803, Int.negSucc 17092830182, Int.ofNat 41085151063,
    Int.negSucc 42071124095, Int.negSucc 75742454864, Int.ofNat 362272509534, Int.negSucc 678332513415, Int.ofNat 786820338872, Int.negSucc 626135095809, Int.ofNat 369500373365, Int.negSucc 200626919060
]
]

private def cd_LL_l2a_all_fst_p4 : List (List Int) := [
  [
    Int.negSucc 147008544880110, Int.ofNat 2314267341603903, Int.negSucc 2029558034730785, Int.negSucc 3983815019292896, Int.ofNat 5756917027632756, Int.ofNat 558031297495757, Int.negSucc 5125640278330797, Int.ofNat 2639476843856295,
    Int.ofNat 1202083345307931, Int.negSucc 1771751724069306, Int.ofNat 562752297006832, Int.ofNat 158550919261373, Int.negSucc 199397902739131, Int.ofNat 82020165870167, Int.negSucc 20012886519453, Int.ofNat 3203363198758,
    Int.ofNat 425600346, Int.ofNat 152921996730, Int.negSucc 139410785931, Int.negSucc 246058713671, Int.negSucc 62776710214, Int.ofNat 140641077454, Int.ofNat 113895949056, Int.negSucc 32066858184,
    Int.negSucc 71782593521, Int.negSucc 7244569075, Int.ofNat 28574424899, Int.ofNat 8651393083, Int.negSucc 8439781048, Int.negSucc 3605778048, Int.ofNat 2209404364, Int.ofNat 1009339044,
    Int.negSucc 643480956, Int.negSucc 277118619, Int.ofNat 202142430, Int.ofNat 107597829, Int.negSucc 55048162, Int.negSucc 32768851, Int.ofNat 35701470, Int.negSucc 12339378,
    Int.negSucc 85973131, Int.negSucc 1164107, Int.ofNat 157331972, Int.ofNat 94243132, Int.ofNat 61211763, Int.negSucc 1458470901, Int.ofNat 4128634542, Int.negSucc 7638303948,
    Int.negSucc 3805251077, Int.ofNat 70080580683, Int.negSucc 205163904531, Int.ofNat 339932336993, Int.negSucc 374834287944, Int.ofNat 293613879290, Int.negSucc 172870903639, Int.ofNat 90219889697
],
  [
    Int.negSucc 217516217960791, Int.ofNat 2042336495439606, Int.negSucc 1189762730586551, Int.negSucc 4169692554099218, Int.ofNat 4395072783231899, Int.ofNat 2008483360260179, Int.negSucc 4896245814431114, Int.ofNat 1382196137807371,
    Int.ofNat 1891913800950334, Int.negSucc 1652798076014191, Int.ofNat 267334832194269, Int.ofNat 303203166406552, Int.negSucc 231783148970438, Int.ofNat 83572856641289, Int.negSucc 18856937288263, Int.ofNat 2594451052348,
    Int.negSucc 199067908495, Int.ofNat 154560312880, Int.ofNat 130339969128, Int.negSucc 20916645019, Int.negSucc 133302970167, Int.negSucc 75610828083, Int.ofNat 50956712364, Int.ofNat 74476839077,
    Int.ofNat 2394997976, Int.negSucc 38051379617, Int.negSucc 12721766377, Int.ofNat 12918422600, Int.ofNat 7473523779, Int.negSucc 3279177854, Int.negSucc 2690530770, Int.ofNat 782204357,
    Int.ofNat 744371679, Int.negSucc 249082079, Int.negSucc 207217924, Int.ofNat 108148377, Int.ofNat 79524874, Int.negSucc 75277592, Int.negSucc 55222349, Int.ofNat 90490994,
    Int.ofNat 91347204, Int.negSucc 95283557, Int.negSucc 185733117, Int.ofNat 79539203, Int.negSucc 524402052, Int.ofNat 5125157910, Int.negSucc 20930072660, Int.ofNat 59192665873,
    Int.negSucc 103162378376, Int.ofNat 56530620943, Int.ofNat 192884677117, Int.negSucc 588526192407, Int.ofNat 890063568042, Int.negSucc 938950491946, Int.ofNat 824879616590, Int.negSucc 718508887651
],
  [
    Int.negSucc 74082438927576, Int.ofNat 155870691569977, Int.ofNat 277260429175308, Int.negSucc 708465578471522, Int.negSucc 80457154379041, Int.ofNat 1058014233339450, Int.negSucc 591632480688770, Int.negSucc 460888415364969,
    Int.ofNat 638515310177938, Int.negSucc 177692714182289, Int.negSucc 116883815398569, Int.ofNat 120176931269528, Int.negSucc 50623016692932, Int.ofNat 12844186896637, Int.negSucc 2064342446534, Int.ofNat 122383669331,
    Int.negSucc 84122940863, Int.negSucc 22727651608, Int.ofNat 62595176460, Int.ofNat 91773450993, Int.ofNat 23199488448, Int.negSucc 62295193481, Int.negSucc 60248656355, Int.ofNat 9560374199,
    Int.ofNat 43428351763, Int.ofNat 12735040633, Int.negSucc 18205410279, Int.negSucc 11442562930, Int.ofNat 4920887408, Int.ofNat 5338525346, Int.negSucc 893772745, Int.negSucc 1745555729,
    Int.ofNat 184866403, Int.ofNat 478389113, Int.negSucc 112916916, Int.negSucc 164466172, Int.ofNat 90674011, Int.ofNat 117873467, Int.negSucc 69960664, Int.negSucc 146108355,
    Int.ofNat 24143293, Int.ofNat 188761244, Int.ofNat 90537489, Int.negSucc 230155422, Int.ofNat 533850131, Int.negSucc 5343197521, Int.ofNat 24506914328, Int.negSucc 76231686814,
    Int.ofNat 158404567903, Int.negSucc 176029119780, Int.negSucc 31076270890, Int.ofNat 475699484556, Int.negSucc 920889627200, Int.ofNat 1132596387029, Int.negSucc 1132343034697, Int.ofNat 1078330141354
],
  [
    Int.ofNat 73167326010640, Int.negSucc 1057731656444696, Int.ofNat 873773105913619, Int.ofNat 1879685074554511, Int.negSucc 2557552622151279, Int.negSucc 404345374211663, Int.ofNat 2368296100154251, Int.negSucc 1102608587344336,
    Int.negSucc 632160547262159, Int.ofNat 814972699250269, Int.negSucc 231949349257519, Int.negSucc 89779434606910, Int.ofNat 97039330528669, Int.negSucc 38767724216416, Int.ofNat 9294368728822, Int.negSucc 1392621425846,
    Int.ofNat 96550417127, Int.negSucc 56155097065, Int.negSucc 35399750934, Int.ofNat 16941269673, Int.ofNat 54916250384, Int.ofNat 32490782685, Int.negSucc 22645645136, Int.negSucc 40271810331,
    Int.negSucc 6589739847, Int.ofNat 22782852069, Int.ofNat 13111962193, Int.negSucc 7533632506, Int.negSucc 8385439124, Int.ofNat 1248933003, Int.ofNat 3463194225, Int.ofNat 85295788,
    Int.negSucc 1066394442, Int.negSucc 82884677, Int.ofNat 287842451, Int.negSucc 10968964, Int.negSucc 118535903, Int.ofNat 24774370, Int.ofNat 114755338, Int.ofNat 21935451,
    Int.negSucc 121974853, Int.negSucc 109311480, Int.ofNat 63219096, Int.ofNat 200366387, Int.negSucc 182574739, Int.ofNat 1988459450, Int.negSucc 11171410885, Int.ofNat 39348005087,
    Int.negSucc 97669884153, Int.ofNat 154342742927, Int.negSucc 114355370657, Int.negSucc 83408688235, Int.ofNat 359194321022, Int.negSucc 569735690271, Int.ofNat 665924354808, Int.negSucc 691505490556
],
  [
    Int.ofNat 91219151033271, Int.negSucc 849165334366872, Int.ofNat 482429714984031, Int.ofNat 1742807209408722, Int.negSucc 1797152806497337, Int.negSucc 875337049265214, Int.ofNat 2027793684774034, Int.negSucc 533519302600533,
    Int.negSucc 810006123282076, Int.ofNat 683652552459239, Int.negSucc 100539394683535, Int.negSucc 132164973095288, Int.ofNat 98308533873505, Int.negSucc 35160701991616, Int.ofNat 7854170701857, Int.negSucc 1095458320391,
    Int.ofNat 110477367842, Int.negSucc 8696316348, Int.negSucc 28047688305, Int.negSucc 31173538167, Int.negSucc 4157051050, Int.ofNat 28000950339, Int.ofNat 27984741406, Int.negSucc 3125586829,
    Int.negSucc 23832325255, Int.negSucc 10717282517, Int.ofNat 10462867795, Int.ofNat 10238209611, Int.negSucc 2234399105, Int.negSucc 5425814919, Int.negSucc 234332874, Int.ofNat 2037831739,
    Int.ofNat 375429647, Int.negSucc 603314015, Int.negSucc 158883192, Int.ofNat 172860716, Int.ofNat 58742496, Int.negSucc 80917521, Int.negSucc 64543078, Int.ofNat 49314679,
    Int.ofNat 109670425, Int.ofNat 22600901, Int.negSucc 108566649, Int.negSucc 166703852, Int.ofNat 516524295, Int.negSucc 3444533870, Int.ofNat 17099700320, Int.negSucc 56404980731,
    Int.ofNat 128979957682, Int.negSucc 186182400234, Int.ofNat 113899070712, Int.ofNat 140602828742, Int.negSucc 457057445777, Int.ofNat 666398803044, Int.negSucc 739767225640, Int.ofNat 751052214370
],
  [
    Int.ofNat 22968199655078, Int.ofNat 38806452305357, Int.negSucc 189054477453609, Int.ofNat 93474886788714, Int.ofNat 272292743914254, Int.negSucc 364533654835151, Int.ofNat 436227685712, Int.ofNat 280626123314422,
    Int.negSucc 183633896090128, Int.negSucc 9694688699286, Int.ofNat 66911580338299, Int.negSucc 37526439362002, Int.ofNat 10179672399188, Int.negSucc 1227714112926, Int.negSucc 103064595006, Int.ofNat 68308548564,
    Int.ofNat 5523031894, Int.ofNat 16149775194, Int.ofNat 5840417472, Int.negSucc 11610345626, Int.negSucc 21761832185, Int.negSucc 11289924189, Int.ofNat 11051351135, Int.ofNat 19713209112,
    Int.ofNat 4758691439, Int.negSucc 12483791908, Int.negSucc 9737477197, Int.ofNat 3843182655, Int.ofNat 6949533413, Int.ofNat 68729399, Int.negSucc 3209794366, Int.negSucc 710328723,
    Int.ofNat 1083680230, Int.ofNat 423375597, Int.negSucc 276610991, Int.negSucc 175907871, Int.ofNat 48274609, Int.ofNat 88653167, Int.ofNat 17585074, Int.negSucc 74951459,
    Int.negSucc 73960140, Int.ofNat 42077539, Int.ofNat 117563746, Int.ofNat 75062133, Int.negSucc 370687821, Int.ofNat 2136558271, Int.negSucc 11497973424, Int.ofNat 40721809811,
    Int.negSucc 101270856480, Int.ofNat 168505393998, Int.negSucc 158921283478, Int.ofNat 8712783448, Int.ofNat 222768182633, Int.negSucc 409881947074, Int.ofNat 503989608365, Int.negSucc 537361236426
],
  [
    Int.negSucc 42495649212355, Int.ofNat 558645594195439, Int.negSucc 432253967549789, Int.negSucc 1022766083631799, Int.ofNat 1310619189078522, Int.ofNat 291116631487511, Int.negSucc 1262308369415641, Int.ofNat 527142397217038,
    Int.ofNat 376851850830145, Int.negSucc 432464905989142, Int.ofNat 108912386709600, Int.ofNat 56489279491861, Int.negSucc 54298091475723, Int.ofNat 21094058936763, Int.negSucc 4966640523035, Int.ofNat 734256942626,
    Int.negSucc 65225500744, Int.ofNat 9402684035, Int.ofNat 11509238100, Int.ofNat 9022400098, Int.negSucc 1821530005, Int.negSucc 12594457168, Int.negSucc 11468894325, Int.ofNat 1788523495,
    Int.ofNat 12014070443, Int.ofNat 6638544082, Int.negSucc 5505030982, Int.negSucc 7160228848, Int.ofNat 661231485, Int.ofNat 4215413488, Int.ofNat 827673760, Int.negSucc 1723969315,
    Int.negSucc 714827642, Int.ofNat 508631816, Int.ofNat 360994015, Int.negSucc 78010100, Int.negSucc 153912668, Int.negSucc 50481867, Int.ofNat 63518951, Int.ofNat 98162929,
    Int.ofNat 982025, Int.negSucc 111594514, Int.negSucc 82050647, Int.ofNat 65284088, Int.negSucc 8604603, Int.ofNat 705306024, Int.negSucc 1654637625, Int.negSucc 30202950,
    Int.ofNat 17397306605, Int.negSucc 73852665303, Int.ofNat 166999509418, Int.negSucc 240304988384, Int.ofNat 233336688232, Int.negSucc 153229433128, Int.ofNat 60500652098, Int.negSucc 2665096835
],
  [
    Int.negSucc 42813189729123, Int.ofNat 363026834571321, Int.negSucc 184990524040368, Int.negSucc 764167231564043, Int.ofNat 740101508603911, Int.ofNat 424328613436600, Int.negSucc 872500136093073, Int.ofNat 191570460319623,
    Int.ofNat 373602703747236, Int.negSucc 292927360880352, Int.ofNat 33926639619457, Int.ofNat 62319409414767, Int.negSucc 43903419562034, Int.ofNat 15377983093735, Int.negSucc 3379956384463, Int.ofNat 470640105052,
    Int.negSucc 45364810105, Int.negSucc 1925912750, Int.ofNat 1211060339, Int.ofNat 6491306282, Int.ofNat 8053051540, Int.ofNat 2818206443, Int.negSucc 5676840922, Int.negSucc 8813662507,
    Int.negSucc 2289148360, Int.ofNat 6320884566, Int.ofNat 5836129582, Int.negSucc 1719172345, Int.negSucc 4619830761, Int.negSucc 618323706, Int.ofNat 2300084597, Int.ofNat 918136615,
    Int.negSucc 798082795, Int.negSucc 560419391, Int.ofNat 160240830, Int.ofNat 243221209, Int.ofNat 44099613, Int.negSucc 71227380, Int.negSucc 91279228, Int.negSucc 21784090,
    Int.ofNat 78510790, Int.ofNat 81941895, Int.negSucc 21399599, Int.negSucc 91956231, Int.negSucc 72318015, Int.ofNat 154078163, Int.negSucc 745470790, Int.ofNat 3902790490,
    Int.negSucc 13888219010, Int.ofNat 38107365457, Int.negSucc 76704163985, Int.ofNat 111801422689, Int.negSucc 122838011483, Int.ofNat 109451468859, Int.negSucc 86934110532, Int.ofNat 69262844211
]
]

private def cd_LL_l2a_all_fst_p5 : List (List Int) := [
  [
    Int.ofNat 518828229043, Int.negSucc 132801296724791, Int.ofNat 164463540791500, Int.ofNat 177969578790847, Int.negSucc 382237782363877, Int.ofNat 83084524420335, Int.ofNat 264295287619497, Int.negSucc 221629999228466,
    Int.negSucc 6081262570522, Int.ofNat 94428334454625, Int.negSucc 49384690663353, Int.ofNat 3059719452848, Int.ofNat 7332901577506, Int.negSucc 3929576829264, Int.ofNat 1078832269976, Int.negSucc 178418217603,
    Int.ofNat 14840015824, Int.negSucc 4628984556, Int.negSucc 4067395277, Int.negSucc 1804829053, Int.ofNat 2371127115, Int.ofNat 5469806877, Int.ofNat 4119443667, Int.negSucc 1344053856,
    Int.negSucc 5613589826, Int.negSucc 3356048883, Int.ofNat 2677745368, Int.ofNat 4169634332, Int.ofNat 29634051, Int.negSucc 2649066415, Int.negSucc 909923387, Int.ofNat 1113774461,
    Int.ofNat 738467059, Int.negSucc 293269182, Int.negSucc 376345570, Int.negSucc 10257023, Int.ofNat 126235661, Int.ofNat 80340245, Int.ofNat 6689424, Int.negSucc 59421571,
    Int.negSucc 63579022, Int.ofNat 4056123, Int.ofNat 59613049, Int.ofNat 60740082, Int.negSucc 164880486, Int.ofNat 1005206679, Int.negSucc 4588583486, Int.ofNat 13471335948,
    Int.negSucc 25345429014, Int.ofNat 20398793834, Int.ofNat 30897936714, Int.negSucc 125616504648, Int.ofNat 213541014740, Int.negSucc 251316610714, Int.ofNat 247871258475, Int.negSucc 235720718400
],
  [
    Int.ofNat 28291938224908, Int.negSucc 340008919890873, Int.ofNat 242026674681357, Int.ofNat 645368239008594, Int.negSucc 769172652581371, Int.negSucc 235133277060967, Int.ofNat 778574908603038, Int.negSucc 280638048670450,
    Int.negSucc 261840620716578, Int.ofNat 265310763230590, Int.negSucc 56334812755517, Int.negSucc 41142739790222, Int.ofNat 35341889796122, Int.negSucc 13305121904615, Int.ofNat 3072178996468, Int.negSucc 449345732317,
    Int.ofNat 40930049311, Int.negSucc 1545081256, Int.negSucc 1763183955, Int.negSucc 3053716489, Int.negSucc 2667308704, Int.negSucc 171848763, Int.ofNat 2851035463, Int.ofNat 3626358413,
    Int.ofNat 796775811, Int.negSucc 2982918494, Int.negSucc 2983640088, Int.ofNat 673126443, Int.ofNat 2580884706, Int.ofNat 652709977, Int.negSucc 1327307317, Int.negSucc 793601877,
    Int.ofNat 436083236, Int.ofNat 488559203, Int.negSucc 48777015, Int.negSucc 198890921, Int.negSucc 53844173, Int.ofNat 29983391, Int.ofNat 39020735, Int.ofNat 34193299,
    Int.ofNat 5797614, Int.negSucc 24676810, Int.negSucc 17753249, Int.negSucc 60281699, Int.ofNat 522431137, Int.negSucc 3627221549, Int.ofNat 16337347133, Int.negSucc 50453866579,
    Int.ofNat 103837801099, Int.negSucc 119208260441, Int.ofNat 761034110, Int.ofNat 260014103387, Int.negSucc 521456712671, Int.ofNat 644089425446, Int.negSucc 643991381644, Int.ofNat 616014388794
],
  [
    Int.ofNat 18398544319057, Int.negSucc 107965695141782, Int.ofNat 23133960026977, Int.ofNat 258649619616845, Int.negSucc 183455854702824, Int.negSucc 200590901388868, Int.ofNat 274936925041040, Int.negSucc 8802377165743,
    Int.negSucc 151462497739945, Int.ofNat 90498747266977, Int.ofNat 1673236920218, Int.negSucc 26581482265560, Int.ofNat 15719725864300, Int.negSucc 5070813729333, Int.ofNat 1044004956415, Int.negSucc 137242625614,
    Int.ofNat 12302436999, Int.ofNat 1290512236, Int.ofNat 1137682467, Int.negSucc 88250725, Int.negSucc 1556822442, Int.negSucc 2230850939, Int.negSucc 1264736583, Int.ofNat 913435868,
    Int.ofNat 2457748320, Int.ofNat 1458691167, Int.negSucc 1217966672, Int.negSucc 2107687834, Int.negSucc 210919306, Int.ofNat 1396866695, Int.ofNat 704710541, Int.negSucc 564419568,
    Int.negSucc 561204413, Int.ofNat 110500368, Int.ofNat 282592566, Int.ofNat 34209701, Int.negSucc 85757608, Int.negSucc 34338000, Int.ofNat 25983, Int.negSucc 2502115,
    Int.ofNat 4984253, Int.ofNat 13492118, Int.ofNat 7639868, Int.ofNat 40566873, Int.negSucc 298440410, Int.ofNat 2272620655, Int.negSucc 11254397406, Int.ofNat 37913881305,
    Int.negSucc 88314266393, Int.ofNat 130548320261, Int.negSucc 87532241764, Int.negSucc 79143536780, Int.ofNat 291759955611, Int.negSucc 435675330218, Int.ofNat 487800738111, Int.negSucc 496280500052
],
  [
    Int.negSucc 13090355059194, Int.ofNat 191757380655199, Int.negSucc 160296200774279, Int.negSucc 336642812344349, Int.ofNat 461907587849670, Int.ofNat 68661384491763, Int.negSucc 422945166059488, Int.ofNat 198508643672543,
    Int.ofNat 111984798565449, Int.negSucc 145696857789503, Int.ofNat 41637628007695, Int.ofNat 16149737424690, Int.negSucc 17497191185343, Int.ofNat 7009033975438, Int.negSucc 1678244772414, Int.ofNat 252685067718,
    Int.negSucc 22677266210, Int.ofNat 1420159830, Int.ofNat 1086081213, Int.ofNat 1241988935, Int.ofNat 738647201, Int.negSucc 350147685, Int.negSucc 1346269154, Int.negSucc 1386867237,
    Int.negSucc 174644266, Int.ofNat 1326448005, Int.ofNat 1353637167, Int.negSucc 229728778, Int.negSucc 1253554319, Int.negSucc 472313770, Int.ofNat 633623486, Int.ofNat 536460741,
    Int.negSucc 174254174, Int.negSucc 333486576, Int.negSucc 7945384, Int.ofNat 140828120, Int.ofNat 30059094, Int.negSucc 39530023, Int.negSucc 4460545, Int.ofNat 17427621,
    Int.negSucc 1909707, Int.negSucc 21298492, Int.negSucc 22564240, Int.negSucc 6953582, Int.ofNat 80229246, Int.negSucc 446635102, Int.ofNat 3207434344, Int.negSucc 13941406860,
    Int.ofNat 42325913749, Int.negSucc 89548218084, Int.ofNat 125993550509, Int.negSucc 106595674747, Int.ofNat 26531059928, Int.ofNat 68593227777, Int.negSucc 137350955733, Int.ofNat 171473167664
],
  [
    Int.negSucc 17787663940342, Int.ofNat 178312674474748, Int.negSucc 105695363413588, Int.negSucc 361092463888755, Int.ofNat 377145206120985, Int.ofNat 178214941239016, Int.negSucc 419733962669797, Int.ofNat 110868112308551,
    Int.ofNat 167758259721828, Int.negSucc 141671709073013, Int.ofNat 20604623657687, Int.ofNat 27741668258731, Int.negSucc 20618338937895, Int.ofNat 7389759556471, Int.negSucc 1652088979820, Int.ofNat 236238365902,
    Int.negSucc 20994140922, Int.ofNat 238342251, Int.negSucc 182303978, Int.ofNat 355141071, Int.ofNat 808310751, Int.ofNat 846785345, Int.ofNat 305333351, Int.negSucc 534424997,
    Int.negSucc 1024173736, Int.negSucc 566417448, Int.ofNat 526606260, Int.ofNat 957093557, Int.ofNat 182986515, Int.negSucc 637317825, Int.negSucc 438468768, Int.ofNat 225990323,
    Int.ofNat 346982885, Int.negSucc 12414920, Int.negSucc 181338931, Int.negSucc 34958630, Int.ofNat 70979066, Int.ofNat 18164075, Int.negSucc 28226215, Int.negSucc 5890034,
    Int.ofNat 15232846, Int.ofNat 13669709, Int.ofNat 6690821, Int.ofNat 5617643, Int.negSucc 237462618, Int.ofNat 1336338410, Int.negSucc 6222609931, Int.ofNat 20945569532,
    Int.negSucc 49489876479, Int.ofNat 78959634749, Int.negSucc 74566685402, Int.ofNat 14805712821, Int.ofNat 70094398007, Int.negSucc 129760062004, Int.ofNat 153373419201, Int.negSucc 160669715321
],
  [
    Int.ofNat 927022884271, Int.negSucc 73767072755233, Int.ofNat 83856960809788, Int.ofNat 107703500912942, Int.negSucc 202159248113214, Int.ofNat 24156766869389, Int.ofNat 151352604685842, Int.negSucc 108235372057677,
    Int.negSucc 15803490974871, Int.ofNat 53469668452666, Int.negSucc 23764762749402, Int.negSucc 857259231201, Int.ofNat 4959944179615, Int.negSucc 2369850931020, Int.ofNat 621349012116, Int.negSucc 100154526243,
    Int.ofNat 9301749695, Int.negSucc 796100492, Int.negSucc 521807585, Int.negSucc 445967220, Int.negSucc 139139222, Int.ofNat 298433098, Int.ofNat 597981168, Int.ofNat 501695205,
    Int.negSucc 8609699, Int.negSucc 565546650, Int.negSucc 565654476, Int.ofNat 68737986, Int.ofNat 547857145, Int.ofNat 276637875, Int.negSucc 257510482, Int.negSucc 305037281,
    Int.ofNat 42881441, Int.ofNat 195974392, Int.ofNat 30121149, Int.negSucc 96387303, Int.negSucc 27070913, Int.ofNat 45773244, Int.ofNat 12109388, Int.negSucc 26387375,
    Int.negSucc 10189351, Int.ofNat 9104072, Int.ofNat 10825050, Int.negSucc 3965183, Int.ofNat 184303703, Int.negSucc 1224865594, Int.ofNat 5351219497, Int.negSucc 16934466823,
    Int.ofNat 36671961716, Int.negSucc 49479931452, Int.ofNat 27840717924, Int.ofNat 34128284151, Int.negSucc 99914350064, Int.ofNat 130357933696, Int.negSucc 129083307459, Int.ofNat 122107094579
],
  [
    Int.ofNat 14567780364533, Int.negSucc 165291664385294, Int.ofNat 111623466512538, Int.ofNat 319683456159183, Int.negSucc 365204110039026, Int.negSucc 130322379678091, Int.ofNat 380319014931737, Int.negSucc 124531531317048,
    Int.negSucc 136233108910886, Int.ofNat 129205907243891, Int.negSucc 24416235658081, Int.negSucc 21930448423957, Int.ofNat 17818571344369, Int.negSucc 6593223130080, Int.ofNat 1505467349617, Int.negSucc 219277308970,
    Int.ofNat 19348172566, Int.negSucc 614332730, Int.negSucc 51944334, Int.negSucc 258238028, Int.negSucc 373332598, Int.negSucc 302735465, Int.negSucc 37158647, Int.ofNat 279118657,
    Int.ofNat 415754797, Int.ofNat 205341103, Int.negSucc 220705902, Int.negSucc 405478689, Int.negSucc 113653234, Int.ofNat 261041480, Int.ofNat 236174140, Int.negSucc 68309685,
    Int.negSucc 187923883, Int.negSucc 25611312, Int.ofNat 105910083, Int.ofNat 38736571, Int.negSucc 53156079, Int.negSucc 25507283, Int.ofNat 28370584, Int.ofNat 15470962,
    Int.negSucc 11247047, Int.negSucc 6495997, Int.negSucc 2421383, Int.negSucc 22897487, Int.ofNat 161174261, Int.negSucc 963092638, Int.ofNat 4172868795, Int.negSucc 12397033763,
    Int.ofNat 23670181326, Int.negSucc 21870052733, Int.negSucc 15826214302, Int.ofNat 86175787669, Int.negSucc 149345585339, Int.ofNat 172482877789, Int.negSucc 165259664225, Int.ofNat 154520431769
],
  [
    Int.ofNat 3703909352304, Int.ofNat 12817882600232, Int.negSucc 36115612048732, Int.ofNat 2603278502577, Int.ofNat 59391781532446, Int.negSucc 54147740960729, Int.negSucc 15390006331947, Int.ofNat 50669479374751,
    Int.negSucc 24314883769783, Int.negSucc 6841430941835, Int.ofNat 11898156974271, Int.negSucc 5203133269246, Int.ofNat 911312369842, Int.ofNat 81884773515, Int.negSucc 82171347305, Int.ofNat 19836012792,
    Int.negSucc 2213437040, Int.ofNat 338208095, Int.ofNat 224030374, Int.ofNat 143861954, Int.negSucc 8970188, Int.negSucc 175582936, Int.negSucc 255854063, Int.negSucc 176661308,
    Int.ofNat 35953254, Int.ofNat 236491167, Int.ofNat 226538748, Int.negSucc 17993186, Int.negSucc 224272175, Int.negSucc 142856287, Int.ofNat 91014669, Int.ofNat 155671441,
    Int.ofNat 7215036, Int.negSucc 103602880, Int.negSucc 38108065, Int.ofNat 56689783, Int.ofNat 33457418, Int.negSucc 30894430, Int.negSucc 21337728, Int.ofNat 17216485,
    Int.ofNat 9527152, Int.negSucc 10622035, Int.negSucc 2129132, Int.ofNat 35850007, Int.negSucc 279258550, Int.ofNat 1887431656, Int.negSucc 8504724857, Int.ofNat 26746023778,
    Int.negSucc 56535752491, Int.ofNat 69299823045, Int.negSucc 14774690871, Int.negSucc 115009308208, Int.ofNat 249924325134, Int.negSucc 316890127815, Int.ofNat 320977772282, Int.negSucc 309195894034
]
]

private def cd_LL_l2a_all_fst_p6 : List (List Int) := [
  [
    Int.negSucc 12051611464761, Int.ofNat 133851734699132, Int.negSucc 92782608173253, Int.negSucc 254662382897403, Int.ofNat 299053300265514, Int.ofNat 95716665939996, Int.negSucc 304740244150048, Int.ofNat 106820178005545,
    Int.ofNat 104478175514931, Int.negSucc 103748901307732, Int.ofNat 21262816003178, Int.ofNat 16606536207394, Int.negSucc 14000737054248, Int.ofNat 5239435695827, Int.negSucc 1203838793584, Int.ofNat 176047734408,
    Int.negSucc 15373404322, Int.ofNat 578746610, Int.ofNat 74006021, Int.ofNat 147054829, Int.ofNat 165844892, Int.ofNat 106203465, Int.negSucc 17094751, Int.negSucc 137398326,
    Int.negSucc 170904926, Int.negSucc 74234376, Int.ofNat 92526196, Int.ofNat 168771756, Int.ofNat 62172895, Int.negSucc 100287179, Int.negSucc 118470610, Int.ofNat 8608592,
    Int.ofNat 93155833, Int.ofNat 34841158, Int.negSucc 52434333, Int.negSucc 38659699, Int.ofNat 26332293, Int.ofNat 27701860, Int.negSucc 14615448, Int.negSucc 14985313,
    Int.ofNat 11519867, Int.ofNat 6604174, Int.negSucc 10834745, Int.negSucc 19504123, Int.ofNat 137011304, Int.negSucc 1030156961, Int.ofNat 5236893299, Int.negSucc 18364951156,
    Int.ofNat 45295535142, Int.negSucc 73899550908, Int.ofNat 67076758582, Int.ofNat 793674995, Int.negSucc 100601423027, Int.ofNat 177069010774, Int.negSucc 211862733588, Int.ofNat 222269125955
],
  [
    Int.negSucc 2253133606870, Int.ofNat 4691974726795, Int.ofNat 12814567309337, Int.negSucc 27286389303919, Int.negSucc 9417523016535, Int.ofNat 47356658150124, Int.negSucc 20917116043511, Int.negSucc 24792670958692,
    Int.ofNat 28346398631999, Int.negSucc 6048704240727, Int.negSucc 6297319897788, Int.ofNat 5541506922703, Int.negSucc 2194926952379, Int.ofNat 530192527642, Int.negSucc 80659131722, Int.ofNat 7276560917,
    Int.negSucc 473612191, Int.negSucc 88564290, Int.negSucc 96592770, Int.negSucc 44009991, Int.ofNat 27635675, Int.ofNat 91301271, Int.ofNat 110275283, Int.ofNat 64549233,
    Int.negSucc 25328084, Int.negSucc 99815903, Int.negSucc 92415792, Int.ofNat 2117868, Int.ofNat 89906376, Int.ofNat 71167548, Int.negSucc 25825262, Int.negSucc 74691005,
    Int.negSucc 21223190, Int.ofNat 47282965, Int.ofNat 34977238, Int.negSucc 23496380, Int.negSucc 30297359, Int.ofNat 12642937, Int.ofNat 21612930, Int.negSucc 11244142,
    Int.negSucc 16925261, Int.ofNat 11125499, Int.ofNat 16440756, Int.ofNat 7126319, Int.negSucc 103249153, Int.ofNat 756768430, Int.negSucc 4114328272, Int.ofNat 15241134912,
    Int.negSucc 40433675168, Int.ofNat 74394810708, Int.negSucc 87682651256, Int.ofNat 50228303267, Int.ofNat 25971545094, Int.negSucc 96852443334, Int.ofNat 138330117227, Int.negSucc 156017346960
],
  [
    Int.ofNat 7597212072977, Int.negSucc 108221786627795, Int.ofNat 80589479899408, Int.ofNat 202958241739554, Int.negSucc 245848669490543, Int.negSucc 71879247218228, Int.ofNat 245548612325067, Int.negSucc 89102818508124,
    Int.negSucc 82410058637843, Int.ofNat 83780902140070, Int.negSucc 17762026738909, Int.negSucc 13126686541055, Int.ofNat 11284823008002, Int.negSucc 4261779122095, Int.ofNat 987737524134, Int.negSucc 146202198052,
    Int.ofNat 12982494706, Int.negSucc 545544022, Int.negSucc 50086870, Int.negSucc 79304811, Int.negSucc 76908931, Int.negSucc 40088899, Int.ofNat 18343617, Int.ofNat 67802447,
    Int.ofNat 75327904, Int.ofNat 29731831, Int.negSucc 39861605, Int.negSucc 73197490, Int.negSucc 34280426, Int.ofNat 36388165, Int.ofNat 58353084, Int.ofNat 10340860,
    Int.negSucc 41066477, Int.negSucc 30550504, Int.ofNat 17727726, Int.ofNat 29959851, Int.negSucc 4545505, Int.negSucc 23296461, Int.ofNat 177687, Int.ofNat 18145327,
    Int.ofNat 2013135, Int.negSucc 14124660, Int.negSucc 3659134, Int.negSucc 12835286, Int.ofNat 208813140, Int.negSucc 1402851140, Int.ofNat 6530422368, Int.negSucc 21359004149,
    Int.ofNat 48577032040, Int.negSucc 71832235179, Int.ofNat 54160117654, Int.ofNat 20855755599, Int.negSucc 113698326169, Int.ofNat 170764093481, Int.negSucc 186460722730, Int.ofNat 187220402005
],
  [
    Int.ofNat 2192737377899, Int.ofNat 6094609521073, Int.negSucc 19787366628688, Int.ofNat 3860138857652, Int.ofNat 31366222586883, Int.negSucc 32079154726073, Int.negSucc 6049568866509, Int.ofNat 28276161693882,
    Int.negSucc 15042706457569, Int.negSucc 2979425418608, Int.ofNat 6691353238820, Int.negSucc 3177153737951, Int.ofNat 665873430437, Int.negSucc 4800409382, Int.negSucc 35297726671, Int.ofNat 9641725074,
    Int.negSucc 1139419753, Int.ofNat 118144859, Int.ofNat 45406567, Int.ofNat 17195613, Int.negSucc 18176348, Int.negSucc 46425339, Int.negSucc 52230306, Int.negSucc 29176966,
    Int.ofNat 11806762, Int.ofNat 44604174, Int.ofNat 42803652, Int.ofNat 4260976, Int.negSucc 36367394, Int.negSucc 36995921, Int.ofNat 1907860, Int.ofNat 33196378,
    Int.ofNat 20164110, Int.negSucc 15589268, Int.negSucc 23803533, Int.ofNat 2606200, Int.ofNat 18981416, Int.ofNat 2235189, Int.negSucc 13441135, Int.negSucc 2074743,
    Int.ofNat 9967998, Int.ofNat 1276615, Int.negSucc 10005897, Int.ofNat 14160550, Int.negSucc 190158018, Int.ofNat 1266263067, Int.negSucc 5424589953, Int.ofNat 16325889400,
    Int.negSucc 32377290150, Int.ofNat 35152609143, Int.ofNat 2091431043, Int.negSucc 76619650911, Int.ofNat 143144172769, Int.negSucc 163843983575, Int.ofNat 150906635789, Int.negSucc 136571980255
],
  [
    Int.negSucc 6158964017533, Int.ofNat 84233451565762, Int.negSucc 60622922685523, Int.negSucc 160211998734085, Int.ofNat 188431189202728, Int.ofNat 61734869197151, Int.negSucc 192051917091793, Int.ofNat 65249349425551,
    Int.ofNat 67398067270805, Int.negSucc 65385325337448, Int.ofNat 12802299491795, Int.ofNat 10901930599651, Int.negSucc 9013948825774, Int.ofNat 3363275277746, Int.negSucc 773812888249, Int.ofNat 113950420521,
    Int.negSucc 10071528671, Int.ofNat 424873330, Int.ofNat 28227947, Int.ofNat 43035397, Int.ofNat 40155343, Int.ofNat 20125041, Int.negSucc 9505220, Int.negSucc 33871449,
    Int.negSucc 37726258, Int.negSucc 16672346, Int.ofNat 15848425, Int.ofNat 34374157, Int.ofNat 21710597, Int.negSucc 10463990, Int.negSucc 28617728, Int.negSucc 13809546,
    Int.ofNat 14458821, Int.ofNat 20756618, Int.negSucc 564526, Int.negSucc 17092217, Int.negSucc 5467692, Int.ofNat 12558890, Int.ofNat 6449642, Int.negSucc 10790762,
    Int.negSucc 7839701, Int.ofNat 8375961, Int.ofNat 10653390, Int.ofNat 2579769, Int.negSucc 21485333, Int.ofNat 156006633, Int.negSucc 1090254640, Int.ofNat 4588843783,
    Int.negSucc 13808480179, Int.ofNat 29123458632, Int.negSucc 40768186954, Int.ofNat 34051483978, Int.negSucc 7598518519, Int.negSucc 23586389067, Int.ofNat 46065223191, Int.negSucc 57216040144
],
  [
    Int.negSucc 1036773160009, Int.negSucc 28286281751104, Int.ofNat 34650299924138, Int.ofNat 41039613034655, Int.negSucc 78699534297233, Int.ofNat 8992395660214, Int.ofNat 58628330565273, Int.negSucc 40905395564863,
    Int.negSucc 6933246064612, Int.ofNat 20733296161283, Int.negSucc 8905012294979, Int.negSucc 570369078295, Int.ofNat 2039189952363, Int.negSucc 961702666927, Int.ofNat 252688911578, Int.negSucc 41388492206,
    Int.ofNat 4014081588, Int.negSucc 224625710, Int.negSucc 26105849, Int.negSucc 13131179, Int.ofNat 6368316, Int.ofNat 23129274, Int.ofNat 28741017, Int.ofNat 19214482,
    Int.negSucc 1287736, Int.negSucc 20219323, Int.negSucc 23629347, Int.negSucc 8241257, Int.ofNat 12893947, Int.ofNat 20044873, Int.ofNat 6615631, Int.negSucc 11834362,
    Int.negSucc 14285605, Int.ofNat 439382, Int.ofNat 12041301, Int.ofNat 5633241, Int.negSucc 7683554, Int.negSucc 7726793, Int.ofNat 4027993, Int.ofNat 8569133,
    Int.ofNat 642787, Int.negSucc 6511810, Int.negSucc 3262476, Int.negSucc 22811162, Int.ofNat 233021657, Int.negSucc 1593723256, Int.ofNat 7406057245, Int.negSucc 24030438091,
    Int.ofNat 53775750580, Int.negSucc 76108508352, Int.ofNat 47602907264, Int.ofNat 47938166894, Int.negSucc 160554153599, Int.ofNat 227024418973, Int.negSucc 242922704538, Int.ofNat 241360084259
],
  [
    Int.ofNat 6325277551330, Int.negSucc 54579889404536, Int.ofNat 31089278062559, Int.ofNat 109661906313658, Int.negSucc 113843345107777, Int.negSucc 53552296578244, Int.ofNat 126256339394606, Int.negSucc 33471455775727,
    Int.negSucc 50351693733081, Int.ofNat 42607599331877, Int.negSucc 6193361324263, Int.negSucc 8371216363362, Int.ofNat 6216166594510, Int.negSucc 2223842500863, Int.ofNat 495456625581, Int.negSucc 70524382910,
    Int.ofNat 5946016630, Int.negSucc 220475709, Int.negSucc 13487631, Int.negSucc 22204379, Int.negSucc 23459757, Int.negSucc 15003848, Int.ofNat 244128, Int.ofNat 14907252,
    Int.ofNat 20665563, Int.ofNat 13293879, Int.negSucc 2951595, Int.negSucc 15980557, Int.negSucc 14855347, Int.negSucc 656823, Int.ofNat 12609454, Int.ofNat 11326096,
    Int.negSucc 2100871, Int.negSucc 10940891, Int.negSucc 4853737, Int.ofNat 6293512, Int.ofNat 6682289, Int.negSucc 2072502, Int.negSucc 5343074, Int.negSucc 499644,
    Int.ofNat 1999457, Int.ofNat 185282, Int.negSucc 2046768, Int.ofNat 28216690, Int.negSucc 277885831, Int.ofNat 1908280480, Int.negSucc 8642927705, Int.ofNat 27391164601,
    Int.negSucc 59021043785, Int.ofNat 77068320835, Int.negSucc 32510779451, Int.negSucc 85620360388, Int.ofNat 212593626801, Int.negSucc 277469414540, Int.ofNat 283214630427, Int.negSucc 273790317976
],
  [
    Int.negSucc 3092220722351, Int.ofNat 48290542344595, Int.negSucc 39372317575160, Int.negSucc 86250281168189, Int.ofNat 113634517527466, Int.ofNat 22235782901666, Int.negSucc 106664247269281, Int.ofNat 45694336128343,
    Int.ofNat 31198018049144, Int.negSucc 36631217236095, Int.ofNat 9386812834247, Int.ofNat 4774271515323, Int.negSucc 4653688734660, Int.ofNat 1821526323399, Int.negSucc 431117802676, Int.ofNat 64790436933,
    Int.negSucc 5761393351, Int.ofNat 253938448, Int.ofNat 19416385, Int.ofNat 13978287, Int.ofNat 3439261, Int.negSucc 8359901, Int.negSucc 16078162, Int.negSucc 15446521,
    Int.negSucc 6327938, Int.ofNat 6053817, Int.ofNat 13453677, Int.ofNat 10375187, Int.negSucc 602378, Int.negSucc 9783064, Int.negSucc 8772588, Int.ofNat 787715,
    Int.ofNat 8093089, Int.ofNat 5007663, Int.negSucc 3636090, Int.negSucc 5939343, Int.ofNat 365870, Int.ofNat 4630773, Int.ofNat 657807, Int.negSucc 3268219,
    Int.negSucc 336637, Int.ofNat 2856140, Int.ofNat 2505351, Int.negSucc 17887490, Int.ofNat 173341421, Int.negSucc 1198329168, Int.ofNat 5357077361, Int.negSucc 16775773438,
    Int.ofNat 35390191679, Int.negSucc 43847712053, Int.ofNat 12109245019, Int.ofNat 63996923133, Int.negSucc 141912226155, Int.ofNat 178284815263, Int.negSucc 177610371486, Int.ofNat 169106639351
]
]

def cd_LL_l2a_all_fst_M : List (List Int) := cd_LL_l2a_all_fst_p0 ++ cd_LL_l2a_all_fst_p1 ++ cd_LL_l2a_all_fst_p2 ++ cd_LL_l2a_all_fst_p3 ++ cd_LL_l2a_all_fst_p4 ++ cd_LL_l2a_all_fst_p5 ++ cd_LL_l2a_all_fst_p6
def cd_LL_l2a_all_fst : List (List Int) × Nat := (cd_LL_l2a_all_fst_M, 133267158973462989)

private def cd_LL_l2a_all_snd_p0 : List (List Int) := [
  [
    Int.ofNat 145498032, Int.negSucc 111759535, Int.ofNat 256222581, Int.negSucc 104854686, Int.ofNat 97229283, Int.negSucc 51610727, Int.negSucc 237679052, Int.ofNat 73298746,
    Int.negSucc 363447887, Int.ofNat 116403143, Int.ofNat 370711391, Int.negSucc 126099664, Int.negSucc 138165478, Int.ofNat 52394408, Int.ofNat 27935692, Int.negSucc 12321864,
    Int.negSucc 3414272, Int.ofNat 1863453, Int.ofNat 259292, Int.negSucc 196893, Int.negSucc 10626, Int.ofNat 15362, Int.negSucc 90, Int.negSucc 922,
    Int.ofNat 47, Int.ofNat 38, Int.negSucc 9, Int.negSucc 5, Int.negSucc 0, Int.negSucc 1, Int.negSucc 6, Int.negSucc 4,
    Int.negSucc 1, Int.negSucc 4, Int.negSucc 6, Int.negSucc 4, Int.negSucc 1, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 111759537, Int.ofNat 381553608, Int.negSucc 223901828, Int.ofNat 504920638, Int.negSucc 177519430, Int.ofNat 545369734, Int.ofNat 20331033, Int.ofNat 42652220,
    Int.ofNat 244698328, Int.negSucc 737877659, Int.negSucc 73091845, Int.ofNat 479413974, Int.negSucc 32786926, Int.negSucc 145495030, Int.ofNat 22889022, Int.ofNat 25882071,
    Int.negSucc 5850789, Int.negSucc 2961538, Int.ofNat 872824, Int.ofNat 230735, Int.negSucc 88797, Int.negSucc 12249, Int.ofNat 6642, Int.ofNat 387,
    Int.negSucc 385, Int.negSucc 5, Int.ofNat 13, Int.negSucc 3, Int.negSucc 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 5,
    Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 256222581, Int.negSucc 223901827, Int.ofNat 455225296, Int.negSucc 224858438, Int.ofNat 186785005, Int.negSucc 141305560, Int.negSucc 392667618, Int.ofNat 114144777,
    Int.negSucc 631568907, Int.ofNat 264137830, Int.ofNat 621833264, Int.negSucc 251809060, Int.negSucc 225886380, Int.ofNat 98967621, Int.ofNat 44359822, Int.negSucc 22464355,
    Int.negSucc 5197726, Int.ofNat 3313593, Int.ofNat 363946, Int.negSucc 343349, Int.negSucc 11129, Int.ofNat 26341, Int.negSucc 621, Int.negSucc 1550,
    Int.ofNat 104, Int.ofNat 66, Int.negSucc 12, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1, Int.negSucc 6, Int.negSucc 4,
    Int.negSucc 1, Int.negSucc 3, Int.negSucc 5, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 104854686, Int.ofNat 504920639, Int.negSucc 224858439, Int.ofNat 698173167, Int.negSucc 220502083, Int.ofNat 794303773, Int.negSucc 60214036, Int.ofNat 109794110,
    Int.ofNat 217941784, Int.negSucc 1044841678, Int.ofNat 22122154, Int.ofNat 656617961, Int.negSucc 91246561, Int.negSucc 195226796, Int.ofNat 41454736, Int.ofNat 34019529,
    Int.negSucc 9471333, Int.negSucc 3777879, Int.ofNat 1339921, Int.ofNat 280994, Int.negSucc 131801, Int.negSucc 13652, Int.ofNat 9614, Int.ofNat 320,
    Int.negSucc 543, Int.ofNat 5, Int.ofNat 19, Int.negSucc 4, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0, Int.negSucc 5,
    Int.negSucc 4, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.ofNat 97229283, Int.negSucc 177519429, Int.ofNat 186785007, Int.negSucc 220502084, Int.ofNat 126219715, Int.negSucc 221864801, Int.negSucc 54178407, Int.negSucc 7782979,
    Int.negSucc 205303645, Int.ofNat 296093423, Int.ofNat 119245364, Int.negSucc 189851578, Int.negSucc 21468968, Int.ofNat 56895930, Int.negSucc 466431, Int.negSucc 10263586,
    Int.ofNat 833988, Int.ofNat 1242947, Int.negSucc 169652, Int.negSucc 106992, Int.ofNat 20041, Int.ofNat 6744, Int.negSucc 1654, Int.negSucc 315,
    Int.ofNat 97, Int.ofNat 5, Int.negSucc 8, Int.negSucc 2, Int.negSucc 2, Int.negSucc 5, Int.negSucc 4, Int.negSucc 2,
    Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.negSucc 51610726, Int.ofNat 545369733, Int.negSucc 141305560, Int.ofNat 794303774, Int.negSucc 221864803, Int.ofNat 957377165, Int.negSucc 201428380, Int.ofNat 196879453,
    Int.ofNat 74395707, Int.negSucc 1217610541, Int.ofNat 212398114, Int.ofNat 729099105, Int.negSucc 174829809, Int.negSucc 208860856, Int.ofNat 61987328, Int.ofNat 34976753,
    Int.negSucc 12728190, Int.negSucc 3676606, Int.ofNat 1695534, Int.ofNat 249695, Int.negSucc 159955, Int.negSucc 9807, Int.ofNat 11284, Int.ofNat 11,
    Int.negSucc 617, Int.ofNat 24, Int.ofNat 22, Int.negSucc 4, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0, Int.negSucc 5,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 237679054, Int.ofNat 20331033, Int.negSucc 392667619, Int.negSucc 60214037, Int.negSucc 54178408, Int.negSucc 201428380, Int.ofNat 575682547, Int.negSucc 212667138,
    Int.ofNat 672131597, Int.ofNat 134897613, Int.negSucc 843745371, Int.ofNat 63990664, Int.ofNat 352026187, Int.negSucc 62819057, Int.negSucc 77971512, Int.ofNat 19752297,
    Int.ofNat 10490268, Int.negSucc 3436781, Int.negSucc 927368, Int.ofNat 396288, Int.ofNat 54210, Int.negSucc 33032, Int.negSucc 1808, Int.ofNat 2083,
    Int.negSucc 11, Int.negSucc 104, Int.ofNat 2, Int.ofNat 0, Int.negSucc 5, Int.negSucc 5, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 5, Int.negSucc 4, Int.negSucc 2, Int.negSucc 5,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.ofNat 73298748, Int.ofNat 42652219, Int.ofNat 114144777, Int.ofNat 109794110, Int.negSucc 7782977, Int.ofNat 196879452, Int.negSucc 212667139, Int.ofNat 122754919,
    Int.negSucc 216327185, Int.negSucc 191515198, Int.ofNat 288517328, Int.ofNat 57986088, Int.negSucc 122817421, Int.negSucc 2353618, Int.ofNat 28166766, Int.negSucc 2169159,
    Int.negSucc 4061729, Int.ofNat 580227, Int.ofNat 401114, Int.negSucc 80446, Int.negSucc 28323, Int.ofNat 7503, Int.ofNat 1435, Int.negSucc 518,
    Int.negSucc 53, Int.ofNat 23, Int.negSucc 3, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def cd_LL_l2a_all_snd_p1 : List (List Int) := [
  [
    Int.negSucc 363447888, Int.ofNat 244698328, Int.negSucc 631568906, Int.ofNat 217941783, Int.negSucc 205303646, Int.ofNat 74395706, Int.ofNat 672131598, Int.negSucc 216327185,
    Int.ofNat 956960651, Int.negSucc 247791253, Int.negSucc 1031570078, Int.ofNat 323482901, Int.ofNat 392448310, Int.negSucc 144325849, Int.negSucc 79095637, Int.ofNat 34943817,
    Int.ofNat 9406693, Int.negSucc 5300494, Int.negSucc 679935, Int.ofNat 557319, Int.ofNat 23945, Int.negSucc 43171, Int.ofNat 728, Int.ofNat 2549,
    Int.negSucc 169, Int.negSucc 119, Int.ofNat 10, Int.ofNat 0, Int.negSucc 5, Int.negSucc 5, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 4, Int.negSucc 2, Int.negSucc 1, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.ofNat 116403140, Int.negSucc 737877658, Int.ofNat 264137829, Int.negSucc 1044841679, Int.ofNat 296093422, Int.negSucc 1217610541, Int.ofNat 134897613, Int.negSucc 191515197,
    Int.negSucc 247791252, Int.ofNat 1598466581, Int.negSucc 104244151, Int.negSucc 1001165366, Int.ofNat 165283187, Int.ofNat 297544152, Int.negSucc 69594875, Int.negSucc 51623700,
    Int.ofNat 15517367, Int.ofNat 5659163, Int.negSucc 2164120, Int.negSucc 411140, Int.ofNat 210614, Int.ofNat 18976, Int.negSucc 15241, Int.negSucc 361,
    Int.ofNat 846, Int.negSucc 27, Int.negSucc 39, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, Int.negSucc 6, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 6, Int.negSucc 5, Int.negSucc 4, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.ofNat 370711391, Int.negSucc 73091847, Int.ofNat 621833265, Int.ofNat 22122155, Int.ofNat 119245365, Int.ofNat 212398115, Int.negSucc 843745372, Int.ofNat 288517326,
    Int.negSucc 1031570077, Int.negSucc 104244152, Int.ofNat 1263770899, Int.negSucc 147430765, Int.negSucc 522835591, Int.ofNat 108408222, Int.ofNat 114824161, Int.negSucc 32107460,
    Int.negSucc 15238282, Int.ofNat 5439976, Int.ofNat 1319067, Int.negSucc 617116, Int.negSucc 74139, Int.ofNat 50817, Int.ofNat 2172, Int.negSucc 3182,
    Int.ofNat 38, Int.ofNat 151, Int.negSucc 12, Int.negSucc 8, Int.negSucc 2, Int.negSucc 1, Int.negSucc 5, Int.negSucc 4,
    Int.negSucc 1, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 2, Int.negSucc 4, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.negSucc 126099662, Int.ofNat 479413974, Int.negSucc 251809061, Int.ofNat 656617963, Int.negSucc 189851577, Int.ofNat 729099105, Int.ofNat 63990664, Int.ofNat 57986088,
    Int.ofNat 323482899, Int.negSucc 1001165366, Int.negSucc 147430764, Int.ofNat 675972839, Int.negSucc 19023628, Int.negSucc 214696315, Int.ofNat 26858219, Int.ofNat 39776430,
    Int.negSucc 7891306, Int.negSucc 4683933, Int.ofNat 1246162, Int.ofNat 375721, Int.negSucc 130860, Int.negSucc 20836, Int.ofNat 10016, Int.ofNat 731,
    Int.negSucc 590, Int.negSucc 12, Int.ofNat 22, Int.negSucc 2, Int.negSucc 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 138165480, Int.negSucc 32786926, Int.negSucc 225886380, Int.negSucc 91246560, Int.negSucc 21468968, Int.negSucc 174829808, Int.ofNat 352026189, Int.negSucc 122817421,
    Int.ofNat 392448311, Int.ofNat 165283186, Int.negSucc 522835590, Int.negSucc 19023627, Int.ofNat 228851116, Int.negSucc 21194826, Int.negSucc 53377260, Int.ofNat 9328140,
    Int.ofNat 7618544, Int.negSucc 1842356, Int.negSucc 726057, Int.ofNat 228559, Int.ofNat 47850, Int.negSucc 20081, Int.negSucc 2118, Int.ofNat 1324,
    Int.ofNat 44, Int.negSucc 71, Int.negSucc 2, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.ofNat 52394408, Int.negSucc 145495028, Int.ofNat 98967621, Int.negSucc 195226797, Int.ofNat 56895931, Int.negSucc 208860856, Int.negSucc 62819056, Int.negSucc 2353618,
    Int.negSucc 144325851, Int.ofNat 297544153, Int.ofNat 108408222, Int.negSucc 214696316, Int.negSucc 21194827, Int.ofNat 72260504, Int.negSucc 2422340, Int.negSucc 14137430,
    Int.ofNat 1705765, Int.ofNat 1757087, Int.negSucc 328246, Int.negSucc 150430, Int.ofNat 37940, Int.ofNat 9184, Int.negSucc 3098, Int.negSucc 397,
    Int.ofNat 186, Int.ofNat 7, Int.negSucc 12, Int.negSucc 5, Int.negSucc 1, Int.negSucc 3, Int.negSucc 7, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 5, Int.negSucc 5, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 5, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5,
    Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5
],
  [
    Int.ofNat 27935691, Int.ofNat 22889022, Int.ofNat 44359823, Int.ofNat 41454734, Int.negSucc 466432, Int.ofNat 61987327, Int.negSucc 77971511, Int.ofNat 28166767,
    Int.negSucc 79095636, Int.negSucc 69594874, Int.ofNat 114824161, Int.ofNat 26858219, Int.negSucc 53377258, Int.negSucc 2422340, Int.ofNat 13314899, Int.negSucc 797339,
    Int.negSucc 2055082, Int.ofNat 269111, Int.ofNat 214074, Int.negSucc 40750, Int.negSucc 15872, Int.ofNat 4017, Int.ofNat 849, Int.negSucc 292,
    Int.negSucc 35, Int.ofNat 11, Int.negSucc 2, Int.negSucc 5, Int.negSucc 4, Int.negSucc 1, Int.negSucc 3, Int.negSucc 6,
    Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 12321864, Int.ofNat 25882072, Int.negSucc 22464356, Int.ofNat 34019529, Int.negSucc 10263586, Int.ofNat 34976753, Int.ofNat 19752295, Int.negSucc 2169161,
    Int.ofNat 34943819, Int.negSucc 51623701, Int.negSucc 32107458, Int.ofNat 39776430, Int.ofNat 9328140, Int.negSucc 14137431, Int.negSucc 797339, Int.ofNat 2905974,
    Int.negSucc 146281, Int.negSucc 378597, Int.ofNat 45802, Int.ofNat 34150, Int.negSucc 6164, Int.negSucc 2236, Int.ofNat 542, Int.ofNat 102,
    Int.negSucc 38, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, Int.negSucc 4, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LL_l2a_all_snd_p2 : List (List Int) := [
  [
    Int.negSucc 3414270, Int.negSucc 5850790, Int.negSucc 5197727, Int.negSucc 9471334, Int.ofNat 833986, Int.negSucc 12728190, Int.ofNat 10490266, Int.negSucc 4061728,
    Int.ofNat 9406694, Int.ofNat 15517368, Int.negSucc 15238281, Int.negSucc 7891307, Int.ofNat 7618543, Int.ofNat 1705766, Int.negSucc 2055081, Int.negSucc 146282,
    Int.ofNat 344697, Int.negSucc 7608, Int.negSucc 38966, Int.ofNat 3362, Int.ofNat 3156, Int.negSucc 444, Int.negSucc 194, Int.ofNat 31,
    Int.ofNat 6, Int.negSucc 5, Int.negSucc 4, Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 4, Int.negSucc 5, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.ofNat 1863453, Int.negSucc 2961538, Int.ofNat 3313592, Int.negSucc 3777880, Int.ofNat 1242946, Int.negSucc 3676606, Int.negSucc 3436782, Int.ofNat 580228,
    Int.negSucc 5300494, Int.ofNat 5659162, Int.ofNat 5439975, Int.negSucc 4683931, Int.negSucc 1842355, Int.ofNat 1757089, Int.ofNat 269112, Int.negSucc 378597,
    Int.negSucc 7608, Int.ofNat 51562, Int.negSucc 3090, Int.negSucc 4877, Int.ofNat 576, Int.ofNat 332, Int.negSucc 61, Int.negSucc 21,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 7, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 6, Int.negSucc 7, Int.negSucc 5, Int.negSucc 4, Int.negSucc 5, Int.negSucc 6, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 5, Int.negSucc 4, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5,
    Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5
],
  [
    Int.ofNat 259293, Int.ofNat 872825, Int.ofNat 363946, Int.ofNat 1339921, Int.negSucc 169651, Int.ofNat 1695534, Int.negSucc 927368, Int.ofNat 401117,
    Int.negSucc 679935, Int.negSucc 2164118, Int.ofNat 1319068, Int.ofNat 1246162, Int.negSucc 726057, Int.negSucc 328243, Int.ofNat 214076, Int.ofNat 45803,
    Int.negSucc 38966, Int.negSucc 3091, Int.ofNat 4719, Int.negSucc 16, Int.negSucc 413, Int.ofNat 20, Int.ofNat 23, Int.negSucc 4,
    Int.negSucc 6, Int.negSucc 2, Int.negSucc 0, Int.negSucc 5, Int.negSucc 6, Int.negSucc 1, Int.negSucc 3, Int.negSucc 6,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 196894, Int.ofNat 230737, Int.negSucc 343348, Int.ofNat 280996, Int.negSucc 106992, Int.ofNat 249695, Int.ofNat 396289, Int.negSucc 80446,
    Int.ofNat 557320, Int.negSucc 411140, Int.negSucc 617116, Int.ofNat 375723, Int.ofNat 228556, Int.negSucc 150431, Int.negSucc 40750, Int.ofNat 34149,
    Int.ofNat 3364, Int.negSucc 4879, Int.negSucc 15, Int.ofNat 478, Int.negSucc 31, Int.negSucc 38, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 4, Int.negSucc 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 5, Int.negSucc 6, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 3,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 10627, Int.negSucc 88797, Int.negSucc 11129, Int.negSucc 131801, Int.ofNat 20041, Int.negSucc 159955, Int.ofNat 54209, Int.negSucc 28324,
    Int.ofNat 23945, Int.ofNat 210613, Int.negSucc 74138, Int.negSucc 130858, Int.ofNat 47850, Int.ofNat 37939, Int.negSucc 15870, Int.negSucc 6163,
    Int.ofNat 3155, Int.ofNat 577, Int.negSucc 412, Int.negSucc 34, Int.ofNat 33, Int.negSucc 3, Int.negSucc 6, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 4, Int.negSucc 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 5, Int.negSucc 5, Int.negSucc 0,
    Int.negSucc 3, Int.negSucc 5, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.ofNat 15362, Int.negSucc 12250, Int.ofNat 26340, Int.negSucc 13653, Int.ofNat 6742, Int.negSucc 9807, Int.negSucc 33033, Int.ofNat 7503,
    Int.negSucc 43171, Int.ofNat 18974, Int.ofNat 50818, Int.negSucc 20837, Int.negSucc 20083, Int.ofNat 9184, Int.ofNat 4016, Int.negSucc 2237,
    Int.negSucc 445, Int.ofNat 332, Int.ofNat 22, Int.negSucc 37, Int.negSucc 5, Int.negSucc 0, Int.negSucc 1, Int.negSucc 6,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 4, Int.negSucc 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 7, Int.negSucc 5,
    Int.negSucc 2, Int.negSucc 5, Int.negSucc 6, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 5, Int.negSucc 3,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.negSucc 90, Int.ofNat 6642, Int.negSucc 620, Int.ofNat 9615, Int.negSucc 1656, Int.ofNat 11284, Int.negSucc 1807, Int.ofNat 1436,
    Int.ofNat 729, Int.negSucc 15241, Int.ofNat 2172, Int.ofNat 10015, Int.negSucc 2117, Int.negSucc 3098, Int.ofNat 848, Int.ofNat 541,
    Int.negSucc 193, Int.negSucc 63, Int.ofNat 22, Int.ofNat 2, Int.negSucc 5, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 6, Int.negSucc 2, Int.negSucc 0, Int.negSucc 4, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 6,
    Int.negSucc 5, Int.negSucc 1, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.negSucc 921, Int.ofNat 386, Int.negSucc 1549, Int.ofNat 321, Int.negSucc 316, Int.ofNat 10, Int.ofNat 2082, Int.negSucc 518,
    Int.ofNat 2549, Int.negSucc 360, Int.negSucc 3184, Int.ofNat 732, Int.ofNat 1322, Int.negSucc 397, Int.negSucc 293, Int.ofNat 102,
    Int.ofNat 34, Int.negSucc 19, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1, Int.negSucc 6, Int.negSucc 5, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.negSucc 4, Int.negSucc 7, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 4, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
]
]

private def cd_LL_l2a_all_snd_p3 : List (List Int) := [
  [
    Int.ofNat 46, Int.negSucc 386, Int.ofNat 103, Int.negSucc 545, Int.ofNat 99, Int.negSucc 619, Int.negSucc 12, Int.negSucc 53,
    Int.negSucc 170, Int.ofNat 846, Int.ofNat 38, Int.negSucc 590, Int.ofNat 43, Int.ofNat 186, Int.negSucc 34, Int.negSucc 39,
    Int.ofNat 4, Int.ofNat 2, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.negSucc 6, Int.negSucc 5,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 6, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.negSucc 6, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 5, Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.ofNat 39, Int.negSucc 4, Int.ofNat 68, Int.ofNat 5, Int.ofNat 6, Int.ofNat 25, Int.negSucc 105, Int.ofNat 23,
    Int.negSucc 120, Int.negSucc 27, Int.ofNat 150, Int.negSucc 11, Int.negSucc 70, Int.ofNat 6, Int.ofNat 12, Int.negSucc 6,
    Int.negSucc 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 6, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1, Int.negSucc 6,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.negSucc 6, Int.negSucc 7,
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.negSucc 8, Int.ofNat 14, Int.negSucc 11, Int.ofNat 21, Int.negSucc 9, Int.ofNat 23, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 9, Int.negSucc 42, Int.negSucc 14, Int.ofNat 24, Int.negSucc 0, Int.negSucc 13, Int.negSucc 5, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.negSucc 4, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 6, Int.negSucc 5, Int.negSucc 0, Int.negSucc 2, Int.negSucc 7, Int.negSucc 3, Int.negSucc 0, Int.negSucc 5,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.negSucc 6, Int.negSucc 4, Int.negSucc 6, Int.negSucc 6, Int.negSucc 3, Int.negSucc 6, Int.ofNat 1, Int.negSucc 6,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 9, Int.negSucc 5, Int.negSucc 0, Int.negSucc 2, Int.negSucc 7, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 4, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0, Int.negSucc 6, Int.negSucc 6, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 7, Int.negSucc 4, Int.ofNat 0, Int.negSucc 2, Int.negSucc 7, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.ofNat 0, Int.negSucc 7, Int.ofNat 0, Int.negSucc 7, Int.ofNat 0, Int.negSucc 6, Int.negSucc 5, Int.negSucc 2,
    Int.negSucc 7, Int.negSucc 0, Int.negSucc 1, Int.negSucc 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 1, Int.negSucc 7,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.negSucc 6, Int.negSucc 6,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 6, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.negSucc 6, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 5, Int.negSucc 5, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 5, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5,
    Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5, Int.negSucc 5
],
  [
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 6, Int.negSucc 0,
    Int.negSucc 5, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.negSucc 6, Int.negSucc 5, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 5,
    Int.negSucc 7, Int.ofNat 0, Int.negSucc 2, Int.negSucc 7, Int.negSucc 4, Int.ofNat 0, Int.negSucc 4, Int.negSucc 7,
    Int.negSucc 3, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.negSucc 7, Int.ofNat 0, Int.negSucc 7, Int.negSucc 0, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.negSucc 5,
    Int.ofNat 0, Int.negSucc 6, Int.negSucc 7, Int.ofNat 0, Int.negSucc 0, Int.negSucc 7, Int.negSucc 6, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 7, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 6, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0, Int.negSucc 7, Int.negSucc 4, Int.negSucc 0, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 5, Int.negSucc 7, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.negSucc 7, Int.negSucc 1, Int.negSucc 5,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 7, Int.negSucc 5,
    Int.ofNat 0, Int.negSucc 1, Int.negSucc 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 6, Int.negSucc 6, Int.ofNat 0, Int.negSucc 1, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 4, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
]
]

private def cd_LL_l2a_all_snd_p4 : List (List Int) := [
  [
    Int.ofNat 0, Int.negSucc 6, Int.ofNat 0, Int.negSucc 5, Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1,
    Int.negSucc 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 6, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.negSucc 7,
    Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 7, Int.negSucc 4, Int.ofNat 0, Int.negSucc 4, Int.negSucc 7,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.ofNat 0, Int.negSucc 1, Int.negSucc 6, Int.negSucc 4,
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 4, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 5, Int.ofNat 0, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 4, Int.negSucc 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 5, Int.negSucc 6, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 3, Int.negSucc 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 5,
    Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.negSucc 7, Int.negSucc 6, Int.ofNat 0, Int.negSucc 2, Int.negSucc 7,
    Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.negSucc 7, Int.negSucc 0, Int.negSucc 7, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 6,
    Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0, Int.negSucc 6, Int.negSucc 7, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 6, Int.negSucc 7, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 1, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.negSucc 4, Int.negSucc 6, Int.negSucc 4, Int.negSucc 7, Int.negSucc 1, Int.negSucc 7, Int.negSucc 2, Int.negSucc 4,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 4, Int.negSucc 6, Int.negSucc 2, Int.negSucc 0, Int.negSucc 7, Int.negSucc 6,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 3, Int.negSucc 7, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 6, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 7, Int.negSucc 4, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.ofNat 0, Int.negSucc 6, Int.ofNat 0, Int.negSucc 5, Int.negSucc 1, Int.negSucc 4, Int.negSucc 7, Int.negSucc 0,
    Int.negSucc 7, Int.negSucc 1, Int.ofNat 0, Int.negSucc 6, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0, Int.negSucc 6,
    Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.negSucc 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 7,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0, Int.negSucc 5, Int.negSucc 6,
    Int.negSucc 1, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 2, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 4, Int.negSucc 0, Int.negSucc 4, Int.negSucc 0, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 6, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 6, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 6, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1, Int.negSucc 6, Int.negSucc 4, Int.negSucc 0, Int.negSucc 3,
    Int.negSucc 6, Int.negSucc 3, Int.negSucc 0, Int.negSucc 4, Int.negSucc 6, Int.negSucc 1, Int.negSucc 2, Int.negSucc 7,
    Int.negSucc 6, Int.negSucc 1, Int.negSucc 2, Int.negSucc 3, Int.negSucc 5, Int.negSucc 5, Int.negSucc 3, Int.negSucc 5,
    Int.negSucc 5, Int.negSucc 4, Int.negSucc 5, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.negSucc 7, Int.negSucc 2, Int.negSucc 7, Int.negSucc 3, Int.negSucc 5, Int.negSucc 5, Int.ofNat 0, Int.negSucc 6,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.negSucc 6, Int.negSucc 7, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 6, Int.negSucc 7, Int.ofNat 0, Int.ofNat 0, Int.negSucc 7, Int.negSucc 6, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 7, Int.negSucc 3, Int.ofNat 0, Int.negSucc 5, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 5, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
],
  [
    Int.negSucc 0, Int.negSucc 6, Int.negSucc 0, Int.negSucc 6, Int.negSucc 2, Int.negSucc 6, Int.negSucc 4, Int.negSucc 2,
    Int.negSucc 6, Int.negSucc 0, Int.negSucc 2, Int.negSucc 6, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3, Int.negSucc 7,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 5, Int.negSucc 6, Int.negSucc 0, Int.negSucc 1, Int.negSucc 6, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 3, Int.negSucc 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4, Int.negSucc 4
]
]

private def cd_LL_l2a_all_snd_p5 : List (List Int) := [
  [
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 7, Int.negSucc 0,
    Int.negSucc 6, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.negSucc 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 4,
    Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 6, Int.negSucc 5, Int.negSucc 0, Int.negSucc 1, Int.negSucc 7,
    Int.negSucc 5, Int.ofNat 0, Int.negSucc 3, Int.negSucc 7, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 5,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 4, Int.negSucc 6, Int.negSucc 2, Int.negSucc 1, Int.negSucc 4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 3,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 1, Int.negSucc 3, Int.negSucc 6, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4,
    Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 3,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 4, Int.negSucc 5, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 5, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 5, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 4, Int.negSucc 6, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 4, Int.negSucc 4, Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 4, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 4,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 3, Int.negSucc 5, Int.negSucc 4, Int.negSucc 3, Int.negSucc 2,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 4, Int.negSucc 4, Int.negSucc 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 4, Int.negSucc 2, Int.negSucc 2, Int.negSucc 5, Int.negSucc 4, Int.negSucc 1, Int.negSucc 3, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 4, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 5, Int.negSucc 4, Int.negSucc 1, Int.negSucc 3, Int.negSucc 4,
    Int.negSucc 3, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 5, Int.negSucc 4,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LL_l2a_all_snd_p6 : List (List Int) := [
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.negSucc 4, Int.negSucc 2, Int.negSucc 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 4, Int.negSucc 1,
    Int.negSucc 5, Int.negSucc 2, Int.negSucc 2, Int.negSucc 4, Int.negSucc 4, Int.negSucc 2, Int.negSucc 3, Int.negSucc 3,
    Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 4, Int.negSucc 5,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_LL_l2a_all_snd_M : List (List Int) := cd_LL_l2a_all_snd_p0 ++ cd_LL_l2a_all_snd_p1 ++ cd_LL_l2a_all_snd_p2 ++ cd_LL_l2a_all_snd_p3 ++ cd_LL_l2a_all_snd_p4 ++ cd_LL_l2a_all_snd_p5 ++ cd_LL_l2a_all_snd_p6
def cd_LL_l2a_all_snd : List (List Int) × Nat := (cd_LL_l2a_all_snd_M, 61053176147)

def cd_LL_l2a_all : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LL_l2a_all_fst, cd_LL_l2a_all_snd)
private theorem cert_cd_LL_l2a_join :
    bTube2DPairEq (bsSum8IntTube2DPair cd_LL_l2a_c0 cd_LL_l2a_c1 cd_LL_l2a_c2 cd_LL_l2a_c3 cd_LL_l2a_c4 cd_LL_l2a_c5 cd_LL_l2a_c6 cd_LL_l2a_c7) cd_LL_l2a_all = true := by decide +kernel

theorem eq_cd_LL_l2a_all :
    fBuildCdAll true true raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs = cd_LL_l2a_all := by
  unfold fBuildCdAll
  with_reducible rw [eq_of_bTube2DPairEq cert_cd_LL_l2a_c0, eq_of_bTube2DPairEq cert_cd_LL_l2a_c1, eq_of_bTube2DPairEq cert_cd_LL_l2a_c2, eq_of_bTube2DPairEq cert_cd_LL_l2a_c3, eq_of_bTube2DPairEq cert_cd_LL_l2a_c4, eq_of_bTube2DPairEq cert_cd_LL_l2a_c5, eq_of_bTube2DPairEq cert_cd_LL_l2a_c6, eq_of_bTube2DPairEq cert_cd_LL_l2a_c7]
  exact eq_of_bTube2DPairEq cert_cd_LL_l2a_join

end TruthMines.UnconditionalPrimeGaps

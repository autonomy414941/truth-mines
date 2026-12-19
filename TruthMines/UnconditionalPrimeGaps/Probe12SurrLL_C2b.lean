import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C2b2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc7_p0 : List (List Int) := [
  [
    Int.negSucc 68027526481, Int.ofNat 138937794563, Int.negSucc 139371981289, Int.ofNat 122652561388, Int.negSucc 85516720556, Int.ofNat 41384439104, Int.negSucc 8309627790, Int.negSucc 5699800361,
    Int.ofNat 5542532928, Int.negSucc 908993371, Int.negSucc 2023861742, Int.ofNat 2336391549, Int.negSucc 1500966105, Int.ofNat 707925104, Int.negSucc 263099770, Int.ofNat 67804968,
    Int.negSucc 1712645, Int.negSucc 6772449, Int.ofNat 351779, Int.ofNat 2147862, Int.negSucc 527460, Int.negSucc 728950, Int.ofNat 390745, Int.ofNat 227175,
    Int.negSucc 224347, Int.negSucc 32440, Int.ofNat 126345, Int.negSucc 2652, Int.negSucc 61155, Int.ofNat 5082, Int.ofNat 33131, Int.negSucc 18682,
    Int.negSucc 27569, Int.ofNat 18019, Int.ofNat 4910, Int.negSucc 18139, Int.ofNat 8007, Int.ofNat 12594, Int.negSucc 4653, Int.ofNat 2217,
    Int.ofNat 7521, Int.negSucc 2265, Int.negSucc 4241, Int.negSucc 952, Int.negSucc 3707, Int.negSucc 6042, Int.negSucc 1381, Int.ofNat 5490,
    Int.ofNat 7407, Int.ofNat 3622, Int.negSucc 1892, Int.negSucc 4603, Int.negSucc 3142, Int.negSucc 434, Int.ofNat 1082, Int.ofNat 1328,
    Int.ofNat 787, Int.ofNat 161, Int.negSucc 146, Int.negSucc 217, Int.negSucc 157, Int.negSucc 71, Int.negSucc 17, Int.ofNat 7,
    Int.ofNat 12, Int.ofNat 9, Int.ofNat 5, Int.ofNat 2, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49824049205, Int.ofNat 119529807134, Int.negSucc 160689764881, Int.ofNat 184812625443, Int.negSucc 167557799369, Int.ofNat 116163302769, Int.negSucc 57993553658, Int.ofNat 16507589577,
    Int.ofNat 2120765911, Int.negSucc 5190140055, Int.ofNat 2603350497, Int.negSucc 137238191, Int.negSucc 804204697, Int.ofNat 752483547, Int.negSucc 407372384, Int.ofNat 130445896,
    Int.negSucc 6818789, Int.negSucc 12716501, Int.ofNat 879869, Int.ofNat 4225021, Int.negSucc 1141499, Int.negSucc 1431394, Int.ofNat 808730, Int.ofNat 443181,
    Int.negSucc 453858, Int.negSucc 59146, Int.ofNat 252021, Int.negSucc 8498, Int.negSucc 121807, Int.ofNat 12081, Int.ofNat 65953, Int.negSucc 38660,
    Int.negSucc 54520, Int.ofNat 36504, Int.ofNat 9114, Int.negSucc 35965, Int.ofNat 16609, Int.ofNat 24725, Int.negSucc 9514, Int.ofNat 4755,
    Int.ofNat 14997, Int.negSucc 4696, Int.negSucc 8504, Int.negSucc 1902, Int.negSucc 7443, Int.negSucc 12061, Int.negSucc 2623, Int.ofNat 11029,
    Int.ofNat 14810, Int.ofNat 7197, Int.negSucc 3926, Int.negSucc 9202, Int.negSucc 6218, Int.negSucc 863, Int.ofNat 2196, Int.ofNat 2657,
    Int.ofNat 1554, Int.ofNat 322, Int.negSucc 299, Int.negSucc 435, Int.negSucc 311, Int.negSucc 142, Int.negSucc 33, Int.ofNat 15,
    Int.ofNat 24, Int.ofNat 18, Int.ofNat 10, Int.ofNat 5, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 105510139430, Int.negSucc 169173424309, Int.ofNat 65167985987, Int.ofNat 49817108502, Int.negSucc 125790582078, Int.ofNat 140920138597, Int.negSucc 107529401922, Int.ofNat 56605322397,
    Int.negSucc 15475950258, Int.negSucc 5065360374, Int.ofNat 9043128929, Int.negSucc 5771471777, Int.ofNat 2059695544, Int.negSucc 199675447, Int.negSucc 218064968, Int.ofNat 121875667,
    Int.negSucc 13769779, Int.negSucc 11279108, Int.ofNat 1437039, Int.ofNat 4070686, Int.negSucc 1358207, Int.negSucc 1346497, Int.ofNat 874064, Int.ofNat 401135,
    Int.negSucc 467708, Int.negSucc 38584, Int.ofNat 251469, Int.negSucc 18579, Int.negSucc 120570, Int.ofNat 17131, Int.ofNat 64626, Int.negSucc 41825,
    Int.negSucc 52612, Int.ofNat 37853, Int.ofNat 7303, Int.negSucc 35494, Int.ofNat 18068, Int.ofNat 23864, Int.negSucc 9981, Int.ofNat 5408,
    Int.ofNat 14809, Int.negSucc 5125, Int.negSucc 8501, Int.negSucc 1895, Int.negSucc 7573, Int.negSucc 11985, Int.negSucc 2221, Int.ofNat 11243,
    Int.ofNat 14765, Int.ofNat 6970, Int.negSucc 4250, Int.negSucc 9207, Int.negSucc 6063, Int.negSucc 790, Int.ofNat 2267, Int.ofNat 2650,
    Int.ofNat 1509, Int.ofNat 308, Int.negSucc 313, Int.negSucc 436, Int.negSucc 306, Int.negSucc 140, Int.negSucc 30, Int.ofNat 16,
    Int.ofNat 24, Int.ofNat 18, Int.ofNat 10, Int.ofNat 5, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 240130350349, Int.negSucc 447613695900, Int.ofNat 352429206585, Int.negSucc 210470178874, Int.ofNat 59059929847, Int.ofNat 54528932464, Int.negSucc 101182887923, Int.ofNat 87712707240,
    Int.negSucc 46834063128, Int.ofNat 10845550903, Int.ofNat 6436167188, Int.negSucc 8585293118, Int.ofNat 4933681535, Int.negSucc 1654919563, Int.ofNat 243622819, Int.ofNat 36858501,
    Int.negSucc 9199657, Int.negSucc 10924543, Int.ofNat 2405320, Int.ofNat 3801003, Int.negSucc 1671536, Int.negSucc 1183950, Int.ofNat 963455, Int.ofNat 321178,
    Int.negSucc 486240, Int.negSucc 1930, Int.ofNat 250241, Int.negSucc 35503, Int.negSucc 117830, Int.ofNat 24890, Int.ofNat 61556, Int.negSucc 46385,
    Int.negSucc 49209, Int.ofNat 39928, Int.ofNat 4566, Int.negSucc 34916, Int.ofNat 20039, Int.ofNat 22812, Int.negSucc 10495, Int.ofNat 6225,
    Int.ofNat 14423, Int.negSucc 5830, Int.negSucc 8378, Int.negSucc 1884, Int.negSucc 7859, Int.negSucc 11814, Int.negSucc 1590, Int.ofNat 11679,
    Int.ofNat 14646, Int.ofNat 6486, Int.negSucc 4657, Int.negSucc 9243, Int.negSucc 5853, Int.negSucc 600, Int.ofNat 2346, Int.ofNat 2632,
    Int.ofNat 1455, Int.ofNat 270, Int.negSucc 330, Int.negSucc 435, Int.negSucc 299, Int.negSucc 134, Int.negSucc 27, Int.ofNat 17,
    Int.ofNat 24, Int.ofNat 18, Int.ofNat 10, Int.ofNat 4, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 207581620973, Int.negSucc 409491577671, Int.ofNat 380543851152, Int.negSucc 308496808111, Int.ofNat 195040289824, Int.negSucc 72474624029, Int.negSucc 17828393705, Int.ofNat 55104499926,
    Int.negSucc 49118296832, Int.ofNat 25772467612, Int.negSucc 6292699555, Int.negSucc 2270536773, Int.ofNat 3120792862, Int.negSucc 1545738625, Int.ofNat 379700482, Int.negSucc 12711207,
    Int.negSucc 6149424, Int.negSucc 10723286, Int.ofNat 3890064, Int.ofNat 3323786, Int.negSucc 2050837, Int.negSucc 931496, Int.ofNat 1053809, Int.ofNat 199912,
    Int.negSucc 499147, Int.ofNat 52325, Int.ofNat 244591, Int.negSucc 59391, Int.negSucc 112545, Int.ofNat 34933, Int.ofNat 56501, Int.negSucc 51877,
    Int.negSucc 44143, Int.ofNat 42466, Int.ofNat 775, Int.negSucc 34187, Int.ofNat 22661, Int.ofNat 21555, Int.negSucc 11127, Int.ofNat 7174,
    Int.ofNat 13825, Int.negSucc 6734, Int.negSucc 8159, Int.negSucc 1889, Int.negSucc 8276, Int.negSucc 11533, Int.negSucc 698, Int.ofNat 12291,
    Int.ofNat 14423, Int.ofNat 5755, Int.negSucc 5148, Int.negSucc 9282, Int.negSucc 5580, Int.negSucc 303, Int.ofNat 2432, Int.ofNat 2599,
    Int.ofNat 1390, Int.ofNat 209, Int.negSucc 347, Int.negSucc 434, Int.negSucc 292, Int.negSucc 125, Int.negSucc 23, Int.ofNat 18,
    Int.ofNat 24, Int.ofNat 18, Int.ofNat 10, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 110704617578, Int.negSucc 229198894580, Int.ofNat 242725959206, Int.negSucc 239875182512, Int.ofNat 203514940285, Int.negSucc 136088962713, Int.ofNat 59686255383, Int.negSucc 976353156,
    Int.negSucc 26298956635, Int.ofNat 26951597307, Int.negSucc 15863692429, Int.ofNat 5602472189, Int.negSucc 641064495, Int.negSucc 427315689, Int.ofNat 200873937, Int.negSucc 1232948,
    Int.negSucc 12292534, Int.negSucc 8487494, Int.ofNat 5511097, Int.ofNat 2428243, Int.negSucc 2434497, Int.negSucc 556110, Int.ofNat 1126916, Int.ofNat 38596,
    Int.negSucc 496531, Int.ofNat 120109, Int.ofNat 229095, Int.negSucc 88297, Int.negSucc 102476, Int.ofNat 46859, Int.ofNat 48735, Int.negSucc 58152,
    Int.negSucc 37047, Int.ofNat 45016, Int.negSucc 4243, Int.negSucc 32666, Int.ofNat 25889, Int.ofNat 19623, Int.negSucc 11796, Int.ofNat 8441,
    Int.ofNat 12953, Int.negSucc 7875, Int.negSucc 7816, Int.negSucc 1935, Int.negSucc 8795, Int.negSucc 11088, Int.ofNat 456, Int.ofNat 13016,
    Int.ofNat 14062, Int.ofNat 4808, Int.negSucc 5744, Int.negSucc 9302, Int.negSucc 5205, Int.ofNat 65, Int.ofNat 2525, Int.ofNat 2551,
    Int.ofNat 1303, Int.ofNat 133, Int.negSucc 367, Int.negSucc 431, Int.negSucc 281, Int.negSucc 114, Int.negSucc 19, Int.ofNat 20,
    Int.ofNat 24, Int.ofNat 17, Int.ofNat 9, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3391098666, Int.negSucc 14688745121, Int.ofNat 70507390344, Int.negSucc 135881242644, Int.ofNat 177625532199, Int.negSucc 172242722923, Int.ofNat 122623497188, Int.negSucc 56222993298,
    Int.ofNat 4289977734, Int.ofNat 18799219122, Int.negSucc 18943343863, Int.ofNat 10440854989, Int.negSucc 3456616662, Int.ofNat 499939777, Int.ofNat 60508285, Int.negSucc 6207155,
    Int.negSucc 14998355, Int.negSucc 4656855, Int.ofNat 6702602, Int.ofNat 1063068, Int.negSucc 2680055, Int.negSucc 51230, Int.ofNat 1139857, Int.negSucc 158182,
    Int.negSucc 463760, Int.ofNat 197082, Int.ofNat 198081, Int.negSucc 119447, Int.negSucc 85935, Int.ofNat 59455, Int.ofNat 37928, Int.negSucc 64588,
    Int.negSucc 27653, Int.ofNat 46943, Int.negSucc 10646, Int.negSucc 29821, Int.ofNat 29823, Int.ofNat 16604, Int.negSucc 12511, Int.ofNat 10179,
    Int.ofNat 11726, Int.negSucc 9159, Int.negSucc 7407, Int.negSucc 2069, Int.negSucc 9323, Int.negSucc 10452, Int.ofNat 1918, Int.ofNat 13720,
    Int.ofNat 13538, Int.ofNat 3727, Int.negSucc 6524, Int.negSucc 9236, Int.negSucc 4679, Int.ofNat 437, Int.ofNat 2646, Int.ofNat 2488,
    Int.ofNat 1178, Int.ofNat 58, Int.negSucc 392, Int.negSucc 427, Int.negSucc 266, Int.negSucc 103, Int.negSucc 13, Int.ofNat 22,
    Int.ofNat 24, Int.ofNat 16, Int.ofNat 9, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 146565347749, Int.ofNat 272666263761, Int.negSucc 210286978467, Int.ofNat 111912629855, Int.negSucc 2849940181, Int.negSucc 78779915585, Int.ofNat 106909722273, Int.negSucc 85890449879,
    Int.ofNat 43790864572, Int.negSucc 9044676060, Int.negSucc 6703071166, Int.ofNat 7943245377, Int.negSucc 4166145650, Int.ofNat 1223840482, Int.negSucc 159634141, Int.ofNat 11124904,
    Int.negSucc 16629183, Int.ofNat 546933, Int.ofNat 6867827, Int.negSucc 739893, Int.negSucc 2620550, Int.ofNat 556295, Int.ofNat 1049007, Int.negSucc 371670,
    Int.negSucc 387516, Int.ofNat 272038, Int.ofNat 147150, Int.negSucc 147760, Int.negSucc 61093, Int.ofNat 70856, Int.ofNat 23161, Int.negSucc 70115,
    Int.negSucc 15760, Int.ofNat 47417, Int.negSucc 18051, Int.negSucc 25057, Int.ofNat 33804, Int.ofNat 12274, Int.negSucc 12836, Int.ofNat 12342,
    Int.ofNat 9999, Int.negSucc 10587, Int.negSucc 6853, Int.negSucc 2282, Int.negSucc 9862, Int.negSucc 9543, Int.ofNat 3632, Int.ofNat 14373,
    Int.ofNat 12821, Int.ofNat 2450, Int.negSucc 7403, Int.negSucc 9045, Int.negSucc 4029, Int.ofNat 824, Int.ofNat 2776, Int.ofNat 2397,
    Int.ofNat 1023, Int.negSucc 16, Int.negSucc 421, Int.negSucc 419, Int.negSucc 246, Int.negSucc 92, Int.negSucc 6, Int.ofNat 24,
    Int.ofNat 24, Int.ofNat 16, Int.ofNat 8, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc7_p1 : List (List Int) := [
  [
    Int.negSucc 128130546792, Int.ofNat 254172974924, Int.negSucc 241065255960, Int.ofNat 204092331219, Int.negSucc 140020976073, Int.ofNat 63460538359, Int.ofNat 814773077, Int.negSucc 34773870469,
    Int.ofNat 38087011449, Int.negSucc 24595489334, Int.ofNat 9813936363, Int.negSucc 1483487538, Int.negSucc 820006543, Int.ofNat 570872310, Int.negSucc 125468299, Int.ofNat 9487153,
    Int.negSucc 14477813, Int.ofNat 5554964, Int.ofNat 5256251, Int.negSucc 2490924, Int.negSucc 2006180, Int.ofNat 1162530, Int.ofNat 787080, Int.negSucc 576758,
    Int.negSucc 256606, Int.ofNat 334700, Int.ofNat 77047, Int.negSucc 167407, Int.negSucc 28599, Int.ofNat 77361, Int.ofNat 4385, Int.negSucc 72405,
    Int.negSucc 1643, Int.ofNat 45565, Int.negSucc 25689, Int.negSucc 18605, Int.ofNat 37106, Int.ofNat 7187, Int.negSucc 12420, Int.ofNat 14482,
    Int.ofNat 7620, Int.negSucc 11932, Int.negSucc 6091, Int.negSucc 2642, Int.negSucc 10375, Int.negSucc 8307, Int.ofNat 5571, Int.ofNat 14938,
    Int.ofNat 11830, Int.ofNat 948, Int.negSucc 8267, Int.negSucc 8709, Int.negSucc 3287, Int.ofNat 1246, Int.ofNat 2885, Int.ofNat 2269,
    Int.ofNat 852, Int.negSucc 98, Int.negSucc 448, Int.negSucc 406, Int.negSucc 224, Int.negSucc 79, Int.ofNat 1, Int.ofNat 25,
    Int.ofNat 23, Int.ofNat 15, Int.ofNat 7, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42860006994, Int.ofNat 94323461685, Int.negSucc 114959741473, Int.ofNat 133612218212, Int.negSucc 133738071276, Int.ofNat 107227090375, Int.negSucc 61935682532, Int.ofNat 17076406464,
    Int.ofNat 10776337397, Int.negSucc 18171134276, Int.ofNat 13163763596, Int.negSucc 5900875129, Int.ofNat 1562359358, Int.negSucc 168756933, Int.ofNat 3644826, Int.negSucc 11318714,
    Int.negSucc 7599076, Int.ofNat 8589254, Int.ofNat 2417722, Int.negSucc 3520797, Int.negSucc 919679, Int.ofNat 1537197, Int.ofNat 350388, Int.negSucc 701681,
    Int.negSucc 65959, Int.ofNat 363390, Int.negSucc 11950, Int.negSucc 171644, Int.ofNat 10116, Int.ofNat 76329, Int.negSucc 17185, Int.negSucc 69836,
    Int.ofNat 13693, Int.ofNat 40590, Int.negSucc 32787, Int.negSucc 10265, Int.ofNat 39128, Int.ofNat 1488, Int.negSucc 11024, Int.ofNat 16322,
    Int.ofNat 4610, Int.negSucc 13106, Int.negSucc 5103, Int.negSucc 3150, Int.negSucc 10836, Int.negSucc 6647, Int.ofNat 7639, Int.ofNat 15364,
    Int.ofNat 10513, Int.negSucc 821, Int.negSucc 8968, Int.negSucc 8218, Int.negSucc 2496, Int.ofNat 1730, Int.ofNat 2936, Int.ofNat 2096,
    Int.ofNat 682, Int.negSucc 193, Int.negSucc 465, Int.negSucc 387, Int.negSucc 202, Int.negSucc 63, Int.ofNat 7, Int.ofNat 26,
    Int.ofNat 23, Int.ofNat 14, Int.ofNat 7, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 33013258340, Int.negSucc 55068267516, Int.ofNat 23349766509, Int.ofNat 22228931350, Int.negSucc 65494640119, Int.ofNat 87353313639, Int.negSucc 79287400040, Int.ofNat 50167427852,
    Int.negSucc 18631769807, Int.negSucc 1187095188, Int.ofNat 7110446542, Int.negSucc 5258132532, Int.ofNat 2147328774, Int.negSucc 498337970, Int.ofNat 72419221, Int.negSucc 25712737,
    Int.ofNat 3306984, Int.ofNat 8413076, Int.negSucc 1187274, Int.negSucc 3499130, Int.ofNat 427327, Int.ofNat 1547572, Int.negSucc 178724, Int.negSucc 690629,
    Int.ofNat 152674, Int.ofNat 335916, Int.negSucc 107504, Int.negSucc 151848, Int.ofNat 50222, Int.ofNat 64217, Int.negSucc 39169, Int.negSucc 60796,
    Int.ofNat 28822, Int.ofNat 31925, Int.negSucc 38321, Int.negSucc 262, Int.ofNat 39333, Int.negSucc 4451, Int.negSucc 8560, Int.ofNat 17583,
    Int.ofNat 933, Int.negSucc 13837, Int.negSucc 3934, Int.negSucc 3917, Int.negSucc 11075, Int.negSucc 4539, Int.ofNat 9801, Int.ofNat 15495,
    Int.ofNat 8789, Int.negSucc 2702, Int.negSucc 9496, Int.negSucc 7560, Int.negSucc 1615, Int.ofNat 2210, Int.ofNat 2920, Int.ofNat 1891,
    Int.ofNat 502, Int.negSucc 290, Int.negSucc 472, Int.negSucc 365, Int.negSucc 178, Int.negSucc 46, Int.ofNat 13, Int.ofNat 27,
    Int.ofNat 22, Int.ofNat 12, Int.ofNat 6, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 75856400305, Int.negSucc 146965735839, Int.ofNat 130163772640, Int.negSucc 97479902720, Int.ofNat 51430768315, Int.negSucc 3963495511, Int.negSucc 29486206363, Int.ofNat 40434136313,
    Int.negSucc 32669706573, Int.ofNat 17787106596, Int.negSucc 5954107210, Int.ofNat 512405669, Int.ofNat 561255290, Int.negSucc 264421439, Int.ofNat 43037965, Int.negSucc 15217221,
    Int.ofNat 10033272, Int.ofNat 3736034, Int.negSucc 3723358, Int.negSucc 2001335, Int.ofNat 1542047, Int.ofNat 1037255, Int.negSucc 662376, Int.negSucc 491703,
    Int.ofNat 357658, Int.ofNat 238171, Int.negSucc 194364, Int.negSucc 105101, Int.ofNat 84056, Int.ofNat 41119, Int.negSucc 57036, Int.negSucc 45497,
    Int.ofNat 41381, Int.ofNat 19443, Int.negSucc 41400, Int.ofNat 11673, Int.ofNat 37492, Int.negSucc 10893, Int.negSucc 5104, Int.ofNat 18264,
    Int.negSucc 3181, Int.negSucc 14050, Int.negSucc 2794, Int.negSucc 4890, Int.negSucc 10920, Int.negSucc 1942, Int.ofNat 11916, Int.ofNat 15130,
    Int.ofNat 6718, Int.negSucc 4589, Int.negSucc 9859, Int.negSucc 6668, Int.negSucc 651, Int.ofNat 2612, Int.ofNat 2853, Int.ofNat 1653,
    Int.ofNat 305, Int.negSucc 372, Int.negSucc 473, Int.negSucc 338, Int.negSucc 151, Int.negSucc 30, Int.ofNat 18, Int.ofNat 28,
    Int.ofNat 20, Int.ofNat 11, Int.ofNat 5, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 44384483470, Int.negSucc 92673602410, Int.ofNat 101479271924, Int.negSucc 106966450353, Int.ofNat 99133394745, Int.negSucc 73656703509, Int.ofNat 37332473477, Int.negSucc 4456645363,
    Int.negSucc 13730225754, Int.ofNat 16357987828, Int.negSucc 10701031900, Int.ofNat 4535637398, Int.negSucc 1196651294, Int.ofNat 173447574, Int.negSucc 22117721, Int.ofNat 2179963,
    Int.ofNat 7518729, Int.negSucc 700491, Int.negSucc 3574826, Int.negSucc 148417, Int.ofNat 1774897, Int.ofNat 240847, Int.negSucc 849030, Int.negSucc 140576,
    Int.ofNat 458066, Int.ofNat 71284, Int.negSucc 241744, Int.negSucc 30778, Int.ofNat 102290, Int.ofNat 7705, Int.negSucc 67683, Int.negSucc 24669,
    Int.ofNat 49359, Int.ofNat 3785, Int.negSucc 40117, Int.ofNat 24619, Int.ofNat 32272, Int.negSucc 17056, Int.negSucc 205, Int.ofNat 17957,
    Int.negSucc 7809, Int.negSucc 13536, Int.negSucc 1710, Int.negSucc 6066, Int.negSucc 10185, Int.ofNat 1076, Int.ofNat 13818, Int.ofNat 14171,
    Int.ofNat 4303, Int.negSucc 6353, Int.negSucc 10002, Int.negSucc 5534, Int.ofNat 371, Int.ofNat 2884, Int.ofNat 2738, Int.ofNat 1385,
    Int.ofNat 93, Int.negSucc 429, Int.negSucc 468, Int.negSucc 305, Int.negSucc 120, Int.negSucc 17, Int.ofNat 24, Int.ofNat 28,
    Int.ofNat 19, Int.ofNat 10, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9714758652, Int.ofNat 13291194354, Int.ofNat 4478323023, Int.negSucc 29806075461, Int.ofNat 52989675903, Int.negSucc 62642125715, Int.ofNat 54056207924, Int.negSucc 33300057590,
    Int.ofNat 12218209405, Int.ofNat 608326720, Int.negSucc 4328552867, Int.ofNat 3165931253, Int.negSucc 1289082680, Int.ofNat 316894802, Int.negSucc 54536766, Int.ofNat 9925675,
    Int.ofNat 3741676, Int.negSucc 2675904, Int.negSucc 2471519, Int.ofNat 1174111, Int.ofNat 1401128, Int.negSucc 463681, Int.negSucc 729135, Int.ofNat 210995,
    Int.ofNat 414328, Int.negSucc 107982, Int.negSucc 223852, Int.ofNat 51681, Int.ofNat 92859, Int.negSucc 30032, Int.negSucc 65740, Int.negSucc 306,
    Int.ofNat 49933, Int.negSucc 13255, Int.negSucc 33325, Int.ofNat 36696, Int.ofNat 23492, Int.negSucc 21656, Int.ofNat 5822, Int.ofNat 15948,
    Int.negSucc 12439, Int.negSucc 12126, Int.negSucc 926, Int.negSucc 7272, Int.negSucc 8762, Int.ofNat 4452, Int.ofNat 15254, Int.ofNat 12553,
    Int.ofNat 1674, Int.negSucc 7990, Int.negSucc 9787, Int.negSucc 4144, Int.ofNat 1326, Int.ofNat 3051, Int.ofNat 2564, Int.ofNat 1075,
    Int.negSucc 104, Int.negSucc 468, Int.negSucc 456, Int.negSucc 266, Int.negSucc 90, Int.negSucc 5, Int.ofNat 28, Int.ofNat 26,
    Int.ofNat 17, Int.ofNat 9, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 35104931961, Int.ofNat 67905199223, Int.negSucc 59897506076, Int.ofNat 44248295637, Int.negSucc 21396383067, Int.negSucc 3462037900, Int.ofNat 22066752362, Int.negSucc 28571284550,
    Int.ofNat 23837580520, Int.negSucc 14147240077, Int.ofNat 5864094277, Int.negSucc 1514803371, Int.ofNat 151249752, Int.ofNat 30126085, Int.negSucc 15846552, Int.ofNat 9224780,
    Int.ofNat 117386, Int.negSucc 3914775, Int.negSucc 504025, Int.ofNat 2016117, Int.ofNat 470750, Int.negSucc 937308, Int.negSucc 329164, Int.ofNat 469319,
    Int.ofNat 233960, Int.negSucc 250652, Int.negSucc 140982, Int.ofNat 118670, Int.ofNat 55835, Int.negSucc 61676, Int.negSucc 50783, Int.ofNat 22767,
    Int.ofNat 41930, Int.negSucc 28584, Int.negSucc 19971, Int.ofNat 45363, Int.ofNat 10702, Int.negSucc 23058, Int.ofNat 12702, Int.ofNat 11688,
    Int.negSucc 16743, Int.negSucc 9789, Int.negSucc 433, Int.negSucc 8377, Int.negSucc 6554, Int.ofNat 7974, Int.ofNat 15980, Int.ofNat 10362,
    Int.negSucc 1165, Int.negSucc 9392, Int.negSucc 9031, Int.negSucc 2626, Int.ofNat 2140, Int.ofNat 3147, Int.ofNat 2292, Int.ofNat 742,
    Int.negSucc 266, Int.negSucc 499, Int.negSucc 428, Int.negSucc 223, Int.negSucc 63, Int.ofNat 6, Int.ofNat 31, Int.ofNat 25,
    Int.ofNat 15, Int.ofNat 7, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 23128815470, Int.ofNat 48883763139, Int.negSucc 55810811728, Int.ofNat 62842276752, Int.negSucc 62358541469, Int.ofNat 48696216292, Int.negSucc 24695142365, Int.ofNat 916900659,
    Int.ofNat 12823151175, Int.negSucc 14667084745, Int.ofNat 9841385475, Int.negSucc 4503748835, Int.ofNat 1433396010, Int.negSucc 322041992, Int.ofNat 53148355, Int.negSucc 208493,
    Int.negSucc 3912194, Int.negSucc 2277161, Int.ofNat 1756508, Int.ofNat 1383554, Int.negSucc 624880, Int.negSucc 771997, Int.ofNat 195072, Int.ofNat 464496,
    Int.negSucc 33507, Int.negSucc 284110, Int.negSucc 8094, Int.ofNat 141806, Int.negSucc 4537, Int.negSucc 77312, Int.negSucc 23173, Int.ofNat 39917,
    Int.ofNat 25470, Int.negSucc 38313, Int.negSucc 1795, Int.ofNat 47549, Int.negSucc 3673, Int.negSucc 19846, Int.ofNat 18594, Int.ofNat 4793,
    Int.negSucc 19658, Int.negSucc 6465, Int.negSucc 616, Int.negSucc 9146, Int.negSucc 3483, Int.ofNat 11397, Int.ofNat 15819, Int.ofNat 7526,
    Int.negSucc 4030, Int.negSucc 10354, Int.negSucc 7758, Int.negSucc 1057, Int.ofNat 2775, Int.ofNat 3145, Int.ofNat 1927, Int.ofNat 405,
    Int.negSucc 388, Int.negSucc 518, Int.negSucc 386, Int.negSucc 177, Int.negSucc 40, Int.ofNat 18, Int.ofNat 31, Int.ofNat 23,
    Int.ofNat 13, Int.ofNat 6, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc7_p2 : List (List Int) := [
  [
    Int.ofNat 9829117981, Int.negSucc 15559332641, Int.ofNat 2612256609, Int.ofNat 17914095274, Int.negSucc 38556030463, Int.ofNat 48520729159, Int.negSucc 42429261412, Int.ofNat 25216260166,
    Int.negSucc 7600667297, Int.negSucc 2675111746, Int.ofNat 5034586037, Int.negSucc 3397043371, Int.ofNat 1418533164, Int.negSucc 398049692, Int.ofNat 82523426, Int.negSucc 11731099,
    Int.negSucc 3084012, Int.ofNat 937910, Int.ofNat 1769745, Int.negSucc 1623, Int.negSucc 845005, Int.negSucc 209585, Int.ofNat 422575, Int.ofNat 235239,
    Int.negSucc 214082, Int.negSucc 193163, Int.ofNat 104874, Int.ofNat 102940, Int.negSucc 63119, Int.negSucc 64520, Int.ofNat 9251, Int.ofNat 43530,
    Int.ofNat 3938, Int.negSucc 39080, Int.ofNat 18341, Int.ofNat 42659, Int.negSucc 17398, Int.negSucc 12768, Int.ofNat 22014, Int.negSucc 3595,
    Int.negSucc 20502, Int.negSucc 2827, Int.negSucc 1524, Int.negSucc 9217, Int.ofNat 476, Int.ofNat 14306, Int.ofNat 14569, Int.ofNat 4170,
    Int.negSucc 6748, Int.negSucc 10654, Int.negSucc 6044, Int.ofNat 432, Int.ofNat 3243, Int.ofNat 2996, Int.ofNat 1491, Int.ofNat 99,
    Int.negSucc 481, Int.negSucc 518, Int.negSucc 332, Int.negSucc 134, Int.negSucc 18, Int.ofNat 27, Int.ofNat 30, Int.ofNat 21,
    Int.ofNat 11, Int.ofNat 5, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26250442843, Int.negSucc 50913354498, Int.ofNat 44719678111, Int.negSucc 31668961003, Int.ofNat 12666589609, Int.ofNat 6708501620, Int.negSucc 19333606774, Int.ofNat 21698303116,
    Int.negSucc 16160461597, Int.ofNat 8351504835, Int.negSucc 2696882714, Int.ofNat 244270155, Int.ofNat 232834151, Int.negSucc 127476668, Int.ofNat 36603794, Int.negSucc 10016289,
    Int.ofNat 403804, Int.ofNat 1664083, Int.ofNat 525915, Int.negSucc 532014, Int.negSucc 529506, Int.ofNat 158312, Int.ofNat 394317, Int.negSucc 1201,
    Int.negSucc 267380, Int.negSucc 55529, Int.ofNat 155876, Int.ofNat 28520, Int.negSucc 93975, Int.negSucc 30376, Int.ofNat 33200, Int.ofNat 33500,
    Int.negSucc 15754, Int.negSucc 29200, Int.ofNat 35848, Int.ofNat 29675, Int.negSucc 27392, Int.negSucc 2177, Int.ofNat 21568, Int.negSucc 12732,
    Int.negSucc 18788, Int.ofNat 787, Int.negSucc 3220, Int.negSucc 8213, Int.ofNat 5111, Int.ofNat 16259, Int.ofNat 12215, Int.ofNat 350,
    Int.negSucc 8975, Int.negSucc 10124, Int.negSucc 4121, Int.ofNat 1808, Int.ofNat 3524, Int.ofNat 2645, Int.ofNat 1049, Int.negSucc 164,
    Int.negSucc 553, Int.negSucc 483, Int.negSucc 276, Int.negSucc 93, Int.ofNat 1, Int.ofNat 32, Int.ofNat 29, Int.ofNat 18,
    Int.ofNat 9, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 20509635746, Int.negSucc 42363167633, Int.ofNat 45121601262, Int.negSucc 45814190740, Int.ofNat 40498623325, Int.negSucc 28003900927, Int.ofNat 11908085347, Int.ofNat 1520172435,
    Int.negSucc 7990269016, Int.ofNat 7900151055, Int.negSucc 4804147930, Int.ofNat 1965263149, Int.negSucc 524913840, Int.ofNat 84411379, Int.negSucc 6667346, Int.negSucc 2798597,
    Int.ofNat 1748905, Int.ofNat 825502, Int.negSucc 104863, Int.negSucc 615758, Int.negSucc 208612, Int.ofNat 407580, Int.ofNat 225862, Int.negSucc 215936,
    Int.negSucc 200792, Int.ofNat 90322, Int.ofNat 133157, Int.negSucc 56978, Int.negSucc 87076, Int.ofNat 14430, Int.ofNat 41447, Int.ofNat 13217,
    Int.negSucc 27596, Int.negSucc 10968, Int.ofNat 45858, Int.ofNat 11509, Int.negSucc 31038, Int.ofNat 9273, Int.ofNat 16322, Int.negSucc 20595,
    Int.negSucc 14287, Int.ofNat 3247, Int.negSucc 5302, Int.negSucc 5683, Int.ofNat 9963, Int.ofNat 16802, Int.ofNat 8663, Int.negSucc 3469,
    Int.negSucc 10430, Int.negSucc 8885, Int.negSucc 2020, Int.ofNat 2958, Int.ofNat 3529, Int.ofNat 2167, Int.ofNat 620, Int.negSucc 387,
    Int.negSucc 586, Int.negSucc 426, Int.negSucc 221, Int.negSucc 54, Int.ofNat 18, Int.ofNat 33, Int.ofNat 28, Int.ofNat 15,
    Int.ofNat 7, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3947430205, Int.ofNat 5750666991, Int.ofNat 992134831, Int.negSucc 11729183770, Int.ofNat 22803050424, Int.negSucc 28683368641, Int.ofNat 26196081615, Int.negSucc 17315950224,
    Int.ofNat 7400498260, Int.negSucc 842208194, Int.negSucc 1492169260, Int.ofNat 1331763633, Int.negSucc 611274308, Int.ofNat 178992800, Int.negSucc 37310724, Int.ofNat 5234607,
    Int.ofNat 828259, Int.ofNat 178306, Int.negSucc 501101, Int.negSucc 485122, Int.ofNat 275282, Int.ofNat 398270, Int.negSucc 110582, Int.negSucc 263290,
    Int.negSucc 14077, Int.ofNat 154161, Int.ofNat 34340, Int.negSucc 106876, Int.negSucc 35981, Int.ofNat 48030, Int.ofNat 26543, Int.negSucc 7665,
    Int.negSucc 26309, Int.ofNat 11149, Int.ofNat 45560, Int.negSucc 9577, Int.negSucc 27440, Int.ofNat 19988, Int.ofNat 6880, Int.negSucc 26056,
    Int.negSucc 7897, Int.ofNat 4264, Int.negSucc 7006, Int.negSucc 1558, Int.ofNat 14232, Int.ofNat 15538, Int.ofNat 4297, Int.negSucc 6910,
    Int.negSucc 10971, Int.negSucc 6979, Int.ofNat 110, Int.ofNat 3752, Int.ofNat 3248, Int.ofNat 1633, Int.ofNat 215, Int.negSucc 557,
    Int.negSucc 570, Int.negSucc 360, Int.negSucc 165, Int.negSucc 19, Int.ofNat 29, Int.ofNat 33, Int.ofNat 25, Int.ofNat 12,
    Int.ofNat 6, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12460832081, Int.ofNat 24634378691, Int.negSucc 23316675853, Int.ofNat 19737674737, Int.negSucc 12798147008, Int.ofNat 3200576159, Int.ofNat 5957727561, Int.negSucc 11108378404,
    Int.ofNat 11043803324, Int.negSucc 7628959807, Int.ofNat 3818908199, Int.negSucc 1368884721, Int.ofNat 339595427, Int.negSucc 56423704, Int.ofNat 4581102, Int.ofNat 1392929,
    Int.ofNat 284114, Int.negSucc 360624, Int.negSucc 577508, Int.ofNat 78807, Int.ofNat 460812, Int.ofNat 19775, Int.negSucc 266710, Int.negSucc 86650,
    Int.ofNat 106105, Int.ofNat 92654, Int.negSucc 54128, Int.negSucc 87410, Int.ofNat 22304, Int.ofNat 48105, Int.ofNat 1665, Int.negSucc 16558,
    Int.negSucc 13587, Int.ofNat 29119, Int.ofNat 32516, Int.negSucc 27501, Int.negSucc 15011, Int.ofNat 26240, Int.negSucc 6736, Int.negSucc 27209,
    Int.negSucc 8, Int.ofNat 3222, Int.negSucc 7636, Int.ofNat 3914, Int.ofNat 17096, Int.ofNat 12456, Int.negSucc 579, Int.negSucc 9486,
    Int.negSucc 10467, Int.negSucc 4637, Int.ofNat 2153, Int.ofNat 4063, Int.ofNat 2700, Int.ofNat 1139, Int.negSucc 171, Int.negSucc 661,
    Int.negSucc 501, Int.negSucc 302, Int.negSucc 107, Int.ofNat 8, Int.ofNat 32, Int.ofNat 33, Int.ofNat 20, Int.ofNat 10,
    Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 15461199812, Int.ofNat 31673682632, Int.negSucc 32924836632, Int.ofNat 32302536995, Int.negSucc 27732904510, Int.ofNat 19216525291, Int.negSucc 9255681112, Int.ofNat 1283225939,
    Int.ofNat 2685889109, Int.negSucc 3099621791, Int.ofNat 1883440214, Int.negSucc 706810661, Int.ofNat 141854319, Int.negSucc 994444, Int.negSucc 7174302, Int.ofNat 3174597,
    Int.negSucc 659341, Int.negSucc 614532, Int.negSucc 75802, Int.ofNat 425705, Int.ofNat 145889, Int.negSucc 219899, Int.negSucc 137335, Int.ofNat 47389,
    Int.ofNat 93521, Int.ofNat 16768, Int.negSucc 83359, Int.negSucc 37954, Int.ofNat 55074, Int.ofNat 25961, Int.negSucc 16517, Int.negSucc 12897,
    Int.ofNat 3173, Int.ofNat 36711, Int.ofNat 11308, Int.negSucc 35902, Int.ofNat 2509, Int.ofNat 23970, Int.negSucc 21070, Int.negSucc 22213,
    Int.ofNat 6994, Int.ofNat 279, Int.negSucc 6226, Int.ofNat 9999, Int.ofNat 17769, Int.ofNat 7603, Int.negSucc 5136, Int.negSucc 10956,
    Int.negSucc 9036, Int.negSucc 1859, Int.ofNat 3726, Int.ofNat 3842, Int.ofNat 2087, Int.ofNat 639, Int.negSucc 503, Int.negSucc 669,
    Int.negSucc 419, Int.negSucc 243, Int.negSucc 48, Int.ofNat 26, Int.ofNat 34, Int.ofNat 32, Int.ofNat 15, Int.ofNat 8,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 634610490, Int.negSucc 404811098, Int.negSucc 2295024304, Int.ofNat 6786744741, Int.negSucc 12135918888, Int.ofNat 16317011747, Int.negSucc 17247439292, Int.ofNat 14408371742,
    Int.negSucc 9382862146, Int.ofNat 4604788837, Int.negSucc 1586009487, Int.ofNat 317848552, Int.negSucc 5219448, Int.negSucc 16787492, Int.ofNat 6272909, Int.negSucc 1072064,
    Int.negSucc 559820, Int.negSucc 145619, Int.ofNat 360889, Int.ofNat 197898, Int.negSucc 145731, Int.negSucc 163799, Int.negSucc 4497, Int.ofNat 78386,
    Int.ofNat 55614, Int.negSucc 42906, Int.negSucc 78335, Int.ofNat 20972, Int.ofNat 60086, Int.negSucc 7090, Int.negSucc 21386, Int.ofNat 235,
    Int.ofNat 17737, Int.ofNat 31731, Int.negSucc 12403, Int.negSucc 31276, Int.ofNat 19733, Int.ofNat 11905, Int.negSucc 31885, Int.negSucc 11578,
    Int.ofNat 11323, Int.negSucc 3652, Int.negSucc 2324, Int.ofNat 15477, Int.ofNat 15644, Int.ofNat 1805, Int.negSucc 8895, Int.negSucc 11184,
    Int.negSucc 6570, Int.ofNat 914, Int.ofNat 4558, Int.ofNat 3265, Int.ofNat 1458, Int.ofNat 138, Int.negSucc 718, Int.negSucc 602,
    Int.negSucc 342, Int.negSucc 175, Int.negSucc 1, Int.ofNat 34, Int.ofNat 35, Int.ofNat 28, Int.ofNat 11, Int.ofNat 6,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 944698080, Int.ofNat 718196366, Int.ofNat 3523719063, Int.negSucc 10602919612, Int.ofNat 16411520050, Int.negSucc 15545696553, Int.ofNat 7150837857, Int.ofNat 3558955753,
    Int.negSucc 10197730614, Int.ofNat 10609304838, Int.negSucc 7227021235, Int.ofNat 3538408614, Int.negSucc 1272091246, Int.ofNat 335579275, Int.negSucc 63236091, Int.ofNat 7362990,
    Int.negSucc 624084, Int.ofNat 289993, Int.ofNat 201383, Int.negSucc 104946, Int.negSucc 147175, Int.negSucc 50825, Int.ofNat 62606, Int.ofNat 72989,
    Int.negSucc 11952, Int.negSucc 79243, Int.negSucc 21942, Int.ofNat 64798, Int.ofNat 24300, Int.negSucc 32134, Int.negSucc 5044, Int.ofNat 14877,
    Int.ofNat 22042, Int.ofNat 14841, Int.negSucc 28546, Int.negSucc 13715, Int.ofNat 28351, Int.negSucc 8244, Int.negSucc 34011, Int.ofNat 2869,
    Int.ofNat 10716, Int.negSucc 6913, Int.ofNat 4049, Int.ofNat 18863, Int.ofNat 10804, Int.negSucc 4289, Int.negSucc 11146, Int.negSucc 10020,
    Int.negSucc 3488, Int.ofNat 3364, Int.ofNat 4523, Int.ofNat 2478, Int.ofNat 911, Int.negSucc 370, Int.negSucc 777, Int.negSucc 484,
    Int.negSucc 289, Int.negSucc 92, Int.ofNat 27, Int.ofNat 35, Int.ofNat 36, Int.ofNat 21, Int.ofNat 9, Int.ofNat 4,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc7_p3 : List (List Int) := [
  [
    Int.ofNat 2229713178, Int.negSucc 5605420860, Int.ofNat 9374318505, Int.negSucc 15373599345, Int.ofNat 20731855686, Int.negSucc 21484148292, Int.ofNat 16237356736, Int.negSucc 7766371856,
    Int.ofNat 570599218, Int.ofNat 2791489990, Int.negSucc 2869726182, Int.ofNat 1671373667, Int.negSucc 657304100, Int.ofNat 181096108, Int.negSucc 35230583, Int.ofNat 4031028,
    Int.ofNat 52521, Int.ofNat 267940, Int.negSucc 82323, Int.negSucc 145259, Int.negSucc 72443, Int.ofNat 25049, Int.ofNat 92737, Int.ofNat 7055,
    Int.negSucc 67865, Int.negSucc 40712, Int.ofNat 39675, Int.ofNat 47909, Int.negSucc 19152, Int.negSucc 21658, Int.ofNat 16896, Int.ofNat 16825,
    Int.ofNat 15492, Int.negSucc 3616, Int.negSucc 29519, Int.ofNat 7591, Int.ofNat 21263, Int.negSucc 27945, Int.negSucc 23583, Int.ofNat 15078,
    Int.ofNat 4852, Int.negSucc 7057, Int.ofNat 11921, Int.ofNat 18704, Int.ofNat 3529, Int.negSucc 9226, Int.negSucc 11669, Int.negSucc 7617,
    Int.negSucc 21, Int.ofNat 4796, Int.ofNat 3859, Int.ofNat 1727, Int.ofNat 301, Int.negSucc 726, Int.negSucc 695, Int.negSucc 387,
    Int.negSucc 220, Int.negSucc 18, Int.ofNat 36, Int.ofNat 37, Int.ofNat 33, Int.ofNat 14, Int.ofNat 7, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3369412242, Int.ofNat 6149867739, Int.negSucc 3898831113, Int.negSucc 702776258, Int.ofNat 7066600735, Int.negSucc 12840728840, Int.ofNat 15306558350, Int.negSucc 13513653945,
    Int.ofNat 9002586088, Int.negSucc 4400404424, Int.ofNat 1429233209, Int.negSucc 196999975, Int.negSucc 67128540, Int.ofNat 46755203, Int.negSucc 14109859, Int.ofNat 2630595,
    Int.ofNat 124842, Int.negSucc 35334, Int.negSucc 186168, Int.negSucc 64092, Int.ofNat 1743, Int.ofNat 87400, Int.ofNat 36592, Int.negSucc 68671,
    Int.negSucc 41517, Int.ofNat 18538, Int.ofNat 44209, Int.ofNat 7953, Int.negSucc 27629, Int.ofNat 2820, Int.ofNat 22862, Int.ofNat 10923,
    Int.ofNat 6324, Int.negSucc 16269, Int.negSucc 18183, Int.ofNat 20099, Int.ofNat 2465, Int.negSucc 36225, Int.negSucc 5306, Int.ofNat 19386,
    Int.negSucc 3140, Int.negSucc 2025, Int.ofNat 18642, Int.ofNat 13775, Int.negSucc 4320, Int.negSucc 12218, Int.negSucc 10294, Int.negSucc 4155,
    Int.ofNat 2859, Int.ofNat 5211, Int.ofNat 2885, Int.ofNat 938, Int.negSucc 225, Int.negSucc 883, Int.negSucc 562, Int.negSucc 294,
    Int.negSucc 143, Int.ofNat 31, Int.ofNat 40, Int.ofNat 36, Int.ofNat 28, Int.ofNat 9, Int.ofNat 6, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 52954702, Int.ofNat 1470389708, Int.negSucc 5897665052, Int.ofNat 12474277117, Int.negSucc 17005104888, Int.ofNat 14777462878, Int.negSucc 5724393830, Int.negSucc 4764614577,
    Int.ofNat 10749696460, Int.negSucc 10614106861, Int.ofNat 7011160146, Int.negSucc 3339990399, Int.ofNat 1163060500, Int.negSucc 294304344, Int.ofNat 52769322, Int.negSucc 5668643,
    Int.ofNat 207654, Int.negSucc 206995, Int.negSucc 66546, Int.ofNat 42910, Int.ofNat 58197, Int.ofNat 54348, Int.negSucc 61282, Int.negSucc 53885,
    Int.ofNat 19145, Int.ofNat 29208, Int.ofNat 21922, Int.negSucc 13997, Int.negSucc 16518, Int.ofNat 20363, Int.ofNat 18818, Int.ofNat 3249,
    Int.negSucc 4636, Int.negSucc 19708, Int.negSucc 1313, Int.ofNat 19542, Int.negSucc 19028, Int.negSucc 30374, Int.ofNat 13617, Int.ofNat 14589,
    Int.negSucc 8335, Int.ofNat 6958, Int.ofNat 20954, Int.ofNat 5104, Int.negSucc 11101, Int.negSucc 12356, Int.negSucc 7406, Int.negSucc 521,
    Int.ofNat 4947, Int.ofNat 4525, Int.ofNat 1830, Int.ofNat 289, Int.negSucc 709, Int.negSucc 800, Int.negSucc 418, Int.negSucc 236,
    Int.negSucc 42, Int.ofNat 47, Int.ofNat 39, Int.ofNat 37, Int.ofNat 18, Int.ofNat 7, Int.ofNat 3, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 10624380629, Int.negSucc 19484439326, Int.ofNat 12492559055, Int.ofNat 1140392101, Int.negSucc 17074830202, Int.ofNat 26650568633, Int.negSucc 24580187311, Int.ofNat 13836281616,
    Int.negSucc 2351790161, Int.negSucc 4032747416, Int.ofNat 4898986652, Int.negSucc 3133522370, Int.ofNat 1344579554, Int.negSucc 404495396, Int.ofNat 85659717, Int.negSucc 12073371,
    Int.ofNat 607520, Int.negSucc 70332, Int.ofNat 82120, Int.ofNat 62676, Int.ofNat 30130, Int.negSucc 29145, Int.negSucc 71049, Int.ofNat 17304,
    Int.ofNat 28339, Int.ofNat 14640, Int.ofNat 5012, Int.negSucc 22520, Int.ofNat 5354, Int.ofNat 27610, Int.ofNat 5377, Int.negSucc 6176,
    Int.negSucc 10531, Int.negSucc 11263, Int.ofNat 11164, Int.ofNat 3397, Int.negSucc 32076, Int.negSucc 9921, Int.ofNat 24069, Int.ofNat 2941,
    Int.negSucc 6997, Int.ofNat 17059, Int.ofNat 16842, Int.negSucc 5714, Int.negSucc 14364, Int.negSucc 10018, Int.negSucc 3684, Int.ofNat 2834,
    Int.ofNat 5500, Int.ofNat 3358, Int.ofNat 887, Int.negSucc 386, Int.negSucc 865, Int.negSucc 625, Int.negSucc 334, Int.negSucc 133,
    Int.ofNat 20, Int.ofNat 45, Int.ofNat 43, Int.ofNat 28, Int.ofNat 11, Int.ofNat 6, Int.ofNat 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2101832487, Int.negSucc 3993784281, Int.ofNat 3089868668, Int.negSucc 944569139, Int.negSucc 2543437589, Int.ofNat 6415103729, Int.negSucc 8964880548, Int.ofNat 8998862016,
    Int.negSucc 6829409143, Int.ofNat 3927732533, Int.negSucc 1666925787, Int.ofNat 489528462, Int.negSucc 84537054, Int.ofNat 2412444, Int.ofNat 3176879, Int.negSucc 1089806,
    Int.negSucc 43388, Int.ofNat 24274, Int.ofNat 97505, Int.ofNat 23018, Int.negSucc 10527, Int.negSucc 56130, Int.negSucc 13392, Int.ofNat 40547,
    Int.ofNat 6420, Int.ofNat 10431, Int.negSucc 11448, Int.negSucc 11718, Int.ofNat 25960, Int.ofNat 14222, Int.negSucc 9054, Int.negSucc 7918,
    Int.negSucc 7674, Int.negSucc 1178, Int.ofNat 7330, Int.negSucc 14416, Int.negSucc 24875, Int.ofNat 11169, Int.ofNat 19810, Int.negSucc 6912,
    Int.ofNat 2913, Int.ofNat 22258, Int.ofNat 5489, Int.negSucc 14206, Int.negSucc 13421, Int.negSucc 5969, Int.ofNat 81, Int.ofNat 4785,
    Int.ofNat 5155, Int.ofNat 1937, Int.negSucc 97, Int.negSucc 677, Int.negSucc 844, Int.negSucc 484, Int.negSucc 202, Int.negSucc 60,
    Int.ofNat 52, Int.ofNat 49, Int.ofNat 35, Int.ofNat 21, Int.ofNat 7, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9044556787, Int.negSucc 18540960547, Int.ofNat 18997842444, Int.negSucc 17372416094, Int.ofNat 12075914669, Int.negSucc 3812687819, Int.negSucc 4305577113, Int.ofNat 8930325645,
    Int.negSucc 9011773729, Int.ofNat 6209039134, Int.negSucc 3058217484, Int.ofNat 1042406638, Int.negSucc 216310287, Int.ofNat 13658770, Int.ofNat 6244444, Int.negSucc 2677263,
    Int.ofNat 426532, Int.ofNat 151765, Int.ofNat 62013, Int.negSucc 50685, Int.negSucc 46503, Int.negSucc 27906, Int.ofNat 36173, Int.ofNat 27044,
    Int.negSucc 4144, Int.ofNat 465, Int.negSucc 17346, Int.ofNat 13683, Int.ofNat 24067, Int.negSucc 6805, Int.negSucc 11296, Int.negSucc 4727,
    Int.negSucc 4088, Int.ofNat 309, Int.negSucc 1535, Int.negSucc 19390, Int.negSucc 9648, Int.ofNat 21489, Int.ofNat 9068, Int.negSucc 7279,
    Int.ofNat 14142, Int.ofNat 17565, Int.negSucc 7698, Int.negSucc 17477, Int.negSucc 8904, Int.negSucc 1797, Int.ofNat 2828, Int.ofNat 5902,
    Int.ofNat 3707, Int.ofNat 419, Int.negSucc 550, Int.negSucc 851, Int.negSucc 701, Int.negSucc 302, Int.negSucc 130, Int.ofNat 15,
    Int.ofNat 63, Int.ofNat 39, Int.ofNat 31, Int.ofNat 13, Int.ofNat 4, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16579964321, Int.ofNat 31020752893, Int.negSucc 22309739157, Int.ofNat 4933738430, Int.ofNat 15835772436, Int.negSucc 29033813061, Int.ofNat 27760074217, Int.negSucc 15473621850,
    Int.ofNat 1951865261, Int.ofNat 5520408382, Int.negSucc 6343777394, Int.ofNat 4018088139, Int.negSucc 1724780589, Int.ofNat 520852572, Int.negSucc 110742605, Int.ofNat 15851192,
    Int.negSucc 903874, Int.negSucc 20695, Int.negSucc 85246, Int.negSucc 66858, Int.ofNat 11094, Int.ofNat 23943, Int.ofNat 39243, Int.negSucc 6141,
    Int.negSucc 11493, Int.negSucc 1463, Int.negSucc 821, Int.ofNat 26115, Int.ofNat 488, Int.negSucc 17018, Int.negSucc 4256, Int.negSucc 2958,
    Int.negSucc 3364, Int.negSucc 353, Int.negSucc 9479, Int.negSucc 17489, Int.ofNat 8574, Int.ofNat 22609, Int.negSucc 2086, Int.negSucc 953,
    Int.ofNat 20474, Int.ofNat 5668, Int.negSucc 18421, Int.negSucc 14425, Int.negSucc 3144, Int.ofNat 1391, Int.ofNat 5052, Int.ofNat 5197,
    Int.ofNat 1791, Int.negSucc 422, Int.negSucc 950, Int.negSucc 744, Int.negSucc 458, Int.negSucc 252, Int.negSucc 3, Int.ofNat 54,
    Int.ofNat 39, Int.ofNat 50, Int.ofNat 16, Int.ofNat 7, Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 546898561, Int.ofNat 1467599756, Int.negSucc 2537610820, Int.ofNat 3700591500, Int.negSucc 3551435198, Int.ofNat 1072486201, Int.ofNat 2910495589, Int.negSucc 6116001524,
    Int.ofNat 6842594006, Int.negSucc 5315619303, Int.ofNat 3041406465, Int.negSucc 1295457938, Int.ofNat 407248557, Int.negSucc 92889934, Int.ofNat 14663870, Int.negSucc 1189137,
    Int.ofNat 22066, Int.negSucc 34841, Int.negSucc 52245, Int.ofNat 3179, Int.ofNat 28394, Int.ofNat 14937, Int.ofNat 16188, Int.negSucc 20972,
    Int.ofNat 4802, Int.ofNat 2503, Int.ofNat 10070, Int.ofNat 12596, Int.negSucc 18691, Int.negSucc 6531, Int.negSucc 376, Int.negSucc 6384,
    Int.negSucc 1340, Int.negSucc 6613, Int.negSucc 13781, Int.negSucc 928, Int.ofNat 20077, Int.ofNat 10714, Int.negSucc 6695, Int.ofNat 11296,
    Int.ofNat 17292, Int.negSucc 11657, Int.negSucc 20894, Int.negSucc 6485, Int.ofNat 1483, Int.ofNat 3615, Int.ofNat 5266, Int.ofNat 3900,
    Int.ofNat 180, Int.negSucc 1355, Int.negSucc 629, Int.negSucc 566, Int.negSucc 472, Int.ofNat 3, Int.ofNat 25, Int.ofNat 26,
    Int.ofNat 77, Int.ofNat 17, Int.ofNat 11, Int.ofNat 10, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc7_p4 : List (List Int) := [
  [
    Int.negSucc 9021439751, Int.ofNat 17846150903, Int.negSucc 16354507310, Int.ofNat 12149241857, Int.negSucc 5547018492, Int.negSucc 970961555, Int.ofNat 4706499558, Int.negSucc 4900233010,
    Int.ofNat 2949327036, Int.negSucc 859919643, Int.negSucc 261727730, Int.ofNat 465143942, Int.negSucc 284852298, Int.ofNat 106639021, Int.negSucc 26453608, Int.ofNat 4589302,
    Int.negSucc 439879, Int.negSucc 74222, Int.negSucc 49366, Int.ofNat 39295, Int.ofNat 23097, Int.ofNat 17013, Int.negSucc 4041, Int.negSucc 15551,
    Int.ofNat 14010, Int.ofNat 1570, Int.ofNat 12703, Int.negSucc 6377, Int.negSucc 15780, Int.ofNat 1563, Int.negSucc 8012, Int.negSucc 3029,
    Int.negSucc 4196, Int.negSucc 11492, Int.negSucc 1275, Int.ofNat 10118, Int.ofNat 15616, Int.ofNat 2134, Int.ofNat 584, Int.ofNat 16710,
    Int.ofNat 992, Int.negSucc 22145, Int.negSucc 13696, Int.ofNat 1333, Int.ofNat 3607, Int.ofNat 4015, Int.ofNat 5495, Int.ofNat 1684,
    Int.negSucc 1721, Int.negSucc 741, Int.negSucc 501, Int.negSucc 702, Int.negSucc 62, Int.ofNat 15, Int.ofNat 2, Int.ofNat 98,
    Int.ofNat 24, Int.ofNat 15, Int.ofNat 15, Int.negSucc 2, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 8359335667, Int.negSucc 15174353584, Int.ofNat 9427709822, Int.ofNat 1104156514, Int.negSucc 12600248960, Int.ofNat 18456628295, Int.negSucc 15361554503, Int.ofNat 6496223562,
    Int.ofNat 1765934204, Int.negSucc 5433578258, Int.ofNat 4915467897, Int.negSucc 2825116200, Int.ofNat 1138078573, Int.negSucc 326537696, Int.ofNat 66312640, Int.negSucc 8944187,
    Int.ofNat 387378, Int.negSucc 2814, Int.ofNat 50716, Int.ofNat 64384, Int.negSucc 5810, Int.negSucc 4352, Int.negSucc 17181, Int.ofNat 4479,
    Int.ofNat 19988, Int.negSucc 286, Int.ofNat 3575, Int.negSucc 17266, Int.negSucc 6053, Int.negSucc 936, Int.negSucc 6507, Int.negSucc 1734,
    Int.negSucc 10480, Int.negSucc 2350, Int.ofNat 6308, Int.ofNat 11748, Int.ofNat 12572, Int.negSucc 128, Int.ofNat 5767, Int.ofNat 9684,
    Int.negSucc 13778, Int.negSucc 21905, Int.negSucc 2845, Int.ofNat 5796, Int.ofNat 3289, Int.ofNat 5342, Int.ofNat 3468, Int.negSucc 1166,
    Int.negSucc 1221, Int.negSucc 619, Int.negSucc 624, Int.negSucc 240, Int.negSucc 78, Int.ofNat 63, Int.ofNat 76, Int.ofNat 24,
    Int.ofNat 42, Int.ofNat 8, Int.ofNat 0, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10062297035, Int.negSucc 20047137643, Int.ofNat 18515801469, Int.negSucc 13249925336, Int.ofNat 4091414307, Int.ofNat 5804136246, Int.negSucc 12119009996, Int.ofNat 12761132433,
    Int.negSucc 9167172525, Int.ofNat 4575189897, Int.negSucc 1381989525, Int.ofNat 41783758, Int.ofNat 192976537, Int.negSucc 104832611, Int.ofNat 30503869, Int.negSucc 5891837,
    Int.ofNat 584682, Int.ofNat 109687, Int.ofNat 54289, Int.negSucc 2403, Int.negSucc 40120, Int.ofNat 4406, Int.negSucc 3742, Int.ofNat 25125,
    Int.ofNat 4986, Int.negSucc 10422, Int.negSucc 2969, Int.negSucc 14830, Int.ofNat 3055, Int.negSucc 2354, Int.negSucc 7264, Int.negSucc 5968,
    Int.negSucc 5279, Int.ofNat 5782, Int.ofNat 10399, Int.ofNat 13210, Int.ofNat 6408, Int.negSucc 2081, Int.ofNat 7429, Int.negSucc 1196,
    Int.negSucc 24136, Int.negSucc 12126, Int.ofNat 7451, Int.ofNat 5445, Int.ofNat 3670, Int.ofNat 4124, Int.ofNat 754, Int.negSucc 1611,
    Int.negSucc 1358, Int.negSucc 213, Int.negSucc 340, Int.negSucc 371, Int.ofNat 206, Int.ofNat 56, Int.negSucc 14, Int.ofNat 98,
    Int.negSucc 6, Int.ofNat 0, Int.ofNat 15, Int.negSucc 8, Int.ofNat 3, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5784732653, Int.ofNat 10827916994, Int.negSucc 7595474764, Int.ofNat 806024866, Int.ofNat 7641743657, Int.negSucc 13335395180, Int.ofNat 13207643168, Int.negSucc 8302582449,
    Int.ofNat 2462665988, Int.ofNat 1164532376, Int.negSucc 2042892067, Int.ofNat 1434791233, Int.negSucc 648914616, Int.ofNat 202904415, Int.negSucc 44313457, Int.ofNat 6513331,
    Int.negSucc 391596, Int.negSucc 29396, Int.negSucc 11498, Int.negSucc 24216, Int.ofNat 6405, Int.ofNat 16722, Int.negSucc 1604, Int.ofNat 15828,
    Int.negSucc 17913, Int.negSucc 1302, Int.negSucc 2810, Int.negSucc 8985, Int.ofNat 6849, Int.negSucc 12022, Int.negSucc 5948, Int.negSucc 150,
    Int.ofNat 1032, Int.ofNat 13286, Int.ofNat 9902, Int.ofNat 8261, Int.ofNat 1193, Int.negSucc 322, Int.ofNat 4108, Int.negSucc 17576,
    Int.negSucc 21073, Int.ofNat 4262, Int.ofNat 10187, Int.ofNat 2913, Int.ofNat 2591, Int.ofNat 3191, Int.negSucc 957, Int.negSucc 2811,
    Int.ofNat 62, Int.ofNat 29, Int.negSucc 899, Int.ofNat 274, Int.ofNat 180, Int.negSucc 141, Int.ofNat 163, Int.ofNat 9,
    Int.negSucc 25, Int.ofNat 37, Int.negSucc 15, Int.ofNat 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7695421119, Int.negSucc 14986302523, Int.ofNat 12762640221, Int.negSucc 7417976297, Int.ofNat 114264199, Int.ofNat 5648779929, Int.negSucc 7122566615, Int.ofNat 4705746107,
    Int.negSucc 1128954100, Int.negSucc 1186916410, Int.ofNat 1682012034, Int.negSucc 1160636577, Int.ofNat 532353390, Int.negSucc 170833621, Int.ofNat 38318917, Int.negSucc 5890903,
    Int.ofNat 501384, Int.ofNat 40570, Int.ofNat 21724, Int.negSucc 23450, Int.ofNat 6702, Int.negSucc 7162, Int.ofNat 6863, Int.ofNat 4027,
    Int.negSucc 15950, Int.ofNat 6870, Int.negSucc 13498, Int.ofNat 532, Int.negSucc 302, Int.negSucc 12843, Int.ofNat 6779, Int.negSucc 325,
    Int.ofNat 10029, Int.ofNat 12755, Int.ofNat 4805, Int.ofNat 7167, Int.negSucc 3163, Int.negSucc 1570, Int.negSucc 8427, Int.negSucc 21974,
    Int.negSucc 4516, Int.ofNat 13182, Int.ofNat 6074, Int.negSucc 188, Int.ofNat 4148, Int.ofNat 981, Int.negSucc 4109, Int.negSucc 276,
    Int.ofNat 648, Int.negSucc 1274, Int.ofNat 140, Int.ofNat 347, Int.negSucc 222, Int.ofNat 176, Int.ofNat 41, Int.negSucc 44,
    Int.ofNat 50, Int.negSucc 17, Int.ofNat 0, Int.ofNat 6, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 17845475011, Int.ofNat 34339474263, Int.negSucc 28073279813, Int.ofNat 14288988784, Int.ofNat 3679887703, Int.negSucc 17164192853, Int.ofNat 19710758406, Int.negSucc 12720025998,
    Int.ofNat 3197334911, Int.ofNat 2844730210, Int.negSucc 4148203267, Int.ofNat 2853077103, Int.negSucc 1294150537, Int.ofNat 408883045, Int.negSucc 90337190, Int.ofNat 13662140,
    Int.negSucc 983868, Int.negSucc 91583, Int.negSucc 60992, Int.negSucc 10169, Int.ofNat 34261, Int.ofNat 2156, Int.ofNat 7977, Int.negSucc 19310,
    Int.negSucc 9576, Int.ofNat 2362, Int.negSucc 10633, Int.ofNat 8111, Int.negSucc 9783, Int.negSucc 472, Int.ofNat 7891, Int.ofNat 4240,
    Int.ofNat 15328, Int.ofNat 6564, Int.ofNat 5118, Int.negSucc 165, Int.negSucc 8520, Int.negSucc 5913, Int.negSucc 14459, Int.negSucc 13081,
    Int.ofNat 9987, Int.ofNat 12852, Int.negSucc 1060, Int.ofNat 1899, Int.ofNat 3159, Int.negSucc 3819, Int.negSucc 1346, Int.ofNat 800,
    Int.negSucc 1035, Int.negSucc 95, Int.ofNat 270, Int.negSucc 101, Int.ofNat 151, Int.ofNat 13, Int.negSucc 0, Int.ofNat 40,
    Int.negSucc 25, Int.ofNat 11, Int.ofNat 1, Int.negSucc 5, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8581495345, Int.negSucc 15763416955, Int.ofNat 10399478651, Int.negSucc 353036153, Int.negSucc 10733035417, Int.ofNat 16426712452, Int.negSucc 13509736958, Int.ofNat 5108168121,
    Int.ofNat 2594693121, Int.negSucc 5810409926, Int.ofNat 5037372788, Int.negSucc 2850681012, Int.ofNat 1141930263, Int.negSucc 327646660, Int.ofNat 66664408, Int.negSucc 9025022,
    Int.ofNat 454969, Int.ofNat 13166, Int.ofNat 31407, Int.ofNat 32387, Int.ofNat 1204, Int.negSucc 22264, Int.negSucc 4015, Int.negSucc 18652,
    Int.ofNat 8501, Int.negSucc 5107, Int.negSucc 5438, Int.ofNat 2738, Int.negSucc 8617, Int.ofNat 10893, Int.ofNat 9733, Int.ofNat 8407,
    Int.ofNat 13087, Int.ofNat 1287, Int.negSucc 893, Int.negSucc 6469, Int.negSucc 11238, Int.negSucc 7709, Int.negSucc 13594, Int.ofNat 1677,
    Int.ofNat 18330, Int.ofNat 2476, Int.negSucc 2514, Int.ofNat 3441, Int.negSucc 1258, Int.negSucc 2301, Int.negSucc 452, Int.negSucc 84,
    Int.ofNat 56, Int.negSucc 445, Int.ofNat 258, Int.ofNat 255, Int.negSucc 230, Int.ofNat 161, Int.ofNat 26, Int.negSucc 79,
    Int.ofNat 64, Int.negSucc 21, Int.negSucc 5, Int.ofNat 12, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1638436154, Int.ofNat 2667542579, Int.negSucc 764468065, Int.negSucc 1937132327, Int.ofNat 3688949304, Int.negSucc 2719487994, Int.negSucc 749987856, Int.ofNat 4412875986,
    Int.negSucc 6007917535, Int.ofNat 5175196719, Int.negSucc 3195439567, Int.ofNat 1457227344, Int.negSucc 490181729, Int.ofNat 119845166, Int.negSucc 20643956, Int.ofNat 2137152,
    Int.negSucc 39149, Int.ofNat 43130, Int.negSucc 7754, Int.negSucc 2656, Int.negSucc 24436, Int.negSucc 2186, Int.negSucc 2720, Int.negSucc 7694,
    Int.ofNat 5096, Int.negSucc 14641, Int.ofNat 2128, Int.ofNat 1175, Int.ofNat 323, Int.ofNat 19471, Int.ofNat 3910, Int.ofNat 11018,
    Int.ofNat 6687, Int.negSucc 8050, Int.negSucc 2008, Int.negSucc 14105, Int.negSucc 9300, Int.negSucc 6038, Int.negSucc 4691, Int.ofNat 16933,
    Int.ofNat 9484, Int.negSucc 5220, Int.ofNat 205, Int.ofNat 2310, Int.negSucc 1706, Int.negSucc 3164, Int.ofNat 859, Int.ofNat 1007,
    Int.negSucc 1626, Int.ofNat 523, Int.ofNat 619, Int.negSucc 606, Int.ofNat 313, Int.ofNat 69, Int.negSucc 172, Int.ofNat 129,
    Int.negSucc 41, Int.negSucc 13, Int.ofNat 26, Int.negSucc 17, Int.ofNat 6, Int.negSucc 0, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc7_p5 : List (List Int) := [
  [
    Int.ofNat 2693425529, Int.negSucc 4923905950, Int.ofNat 3460509161, Int.negSucc 1290092800, Int.negSucc 405300207, Int.ofNat 356897812, Int.ofNat 1404523846, Int.negSucc 3428512773,
    Int.ofNat 4233581638, Int.negSucc 3549545808, Int.ofNat 2175837315, Int.negSucc 993917936, Int.ofNat 336724245, Int.negSucc 83155194, Int.ofNat 14537829, Int.negSucc 1583523,
    Int.ofNat 38161, Int.negSucc 17475, Int.ofNat 2644, Int.ofNat 9865, Int.negSucc 11518, Int.ofNat 2664, Int.negSucc 15838, Int.negSucc 1752,
    Int.negSucc 1316, Int.negSucc 8841, Int.ofNat 12274, Int.negSucc 3545, Int.ofNat 14636, Int.ofNat 12601, Int.ofNat 1351, Int.ofNat 11875,
    Int.negSucc 10579, Int.negSucc 6479, Int.negSucc 9577, Int.negSucc 14065, Int.ofNat 236, Int.negSucc 2705, Int.ofNat 9115, Int.ofNat 14691,
    Int.negSucc 2453, Int.negSucc 5563, Int.ofNat 3992, Int.ofNat 1343, Int.negSucc 6140, Int.ofNat 624, Int.ofNat 2830, Int.negSucc 2706,
    Int.ofNat 258, Int.ofNat 1292, Int.negSucc 947, Int.ofNat 296, Int.ofNat 223, Int.negSucc 282, Int.ofNat 166, Int.negSucc 31,
    Int.negSucc 36, Int.ofNat 44, Int.negSucc 25, Int.ofNat 7, Int.ofNat 2, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8221629046, Int.negSucc 16292296852, Int.ofNat 14697425378, Int.negSucc 9841215727, Int.ofNat 2080007790, Int.ofNat 5461974743, Int.negSucc 9347025772, Int.ofNat 8638228259,
    Int.negSucc 5239460984, Int.ofNat 1864020570, Int.ofNat 6009228, Int.negSucc 478992729, Int.ofNat 331351984, Int.negSucc 129360396, Int.ofNat 32818757, Int.negSucc 5694694,
    Int.ofNat 557048, Int.ofNat 62349, Int.ofNat 24636, Int.negSucc 24507, Int.negSucc 25288, Int.negSucc 1860, Int.negSucc 9801, Int.ofNat 14252,
    Int.negSucc 8998, Int.ofNat 5761, Int.ofNat 7466, Int.ofNat 3710, Int.ofNat 20130, Int.negSucc 377, Int.ofNat 3399, Int.negSucc 5933,
    Int.negSucc 14367, Int.negSucc 6729, Int.negSucc 10700, Int.negSucc 1074, Int.ofNat 3458, Int.ofNat 3509, Int.ofNat 12983, Int.ofNat 5053,
    Int.negSucc 10088, Int.ofNat 1195, Int.ofNat 6231, Int.negSucc 7395, Int.negSucc 1434, Int.ofNat 4611, Int.negSucc 2797, Int.negSucc 497,
    Int.ofNat 1752, Int.negSucc 932, Int.ofNat 149, Int.ofNat 306, Int.negSucc 287, Int.ofNat 158, Int.negSucc 31, Int.negSucc 34,
    Int.ofNat 46, Int.negSucc 30, Int.ofNat 10, Int.ofNat 1, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 16569651965, Int.ofNat 31895871197, Int.negSucc 25949755343, Int.ofNat 12588156888, Int.ofNat 5130176392, Int.negSucc 18740744498, Int.ofNat 21644176568, Int.negSucc 14838408480,
    Int.ofNat 5067696568, Int.ofNat 1550974794, Int.negSucc 3454678064, Int.ofNat 2568492984, Int.negSucc 1206365099, Int.ofNat 389031459, Int.negSucc 87204819, Int.ofNat 13352348,
    Int.negSucc 968394, Int.negSucc 113733, Int.negSucc 57048, Int.negSucc 25103, Int.ofNat 30026, Int.ofNat 6772, Int.ofNat 2973, Int.ofNat 1278,
    Int.negSucc 6916, Int.ofNat 19890, Int.ofNat 6389, Int.ofNat 12670, Int.ofNat 5256, Int.negSucc 10371, Int.negSucc 5741, Int.negSucc 11867,
    Int.negSucc 11288, Int.negSucc 2053, Int.negSucc 2890, Int.ofNat 3421, Int.ofNat 6500, Int.ofNat 6981, Int.ofNat 10005, Int.negSucc 9139,
    Int.negSucc 5417, Int.ofNat 10331, Int.negSucc 5325, Int.negSucc 4956, Int.ofNat 5140, Int.negSucc 1423, Int.negSucc 1187, Int.ofNat 1329,
    Int.negSucc 462, Int.ofNat 199, Int.ofNat 26, Int.negSucc 135, Int.ofNat 202, Int.negSucc 139, Int.ofNat 30, Int.ofNat 42,
    Int.negSucc 55, Int.ofNat 32, Int.negSucc 8, Int.negSucc 4, Int.ofNat 6, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8600095930, Int.negSucc 15873416041, Int.ofNat 10620752692, Int.negSucc 481044574, Int.negSucc 11071013342, Int.ofNat 17490391168, Int.negSucc 15185073805, Int.ofNat 6935127241,
    Int.ofNat 1110977737, Int.negSucc 4899442361, Int.ofNat 4621409798, Int.negSucc 2716838472, Int.ofNat 1115678456, Int.negSucc 326368415, Int.ofNat 67515125, Int.negSucc 9352140,
    Int.ofNat 494993, Int.ofNat 12624, Int.ofNat 33811, Int.ofNat 20686, Int.ofNat 9430, Int.negSucc 16847, Int.ofNat 11182, Int.ofNat 2774,
    Int.ofNat 17537, Int.ofNat 16340, Int.negSucc 2189, Int.ofNat 4285, Int.negSucc 11421, Int.negSucc 13465, Int.negSucc 2097, Int.negSucc 15023,
    Int.negSucc 434, Int.ofNat 2317, Int.negSucc 2212, Int.ofNat 12323, Int.ofNat 4133, Int.ofNat 6446, Int.negSucc 3322, Int.negSucc 10269,
    Int.ofNat 9901, Int.negSucc 501, Int.negSucc 7876, Int.ofNat 3455, Int.ofNat 1066, Int.negSucc 1049, Int.negSucc 379, Int.ofNat 291,
    Int.ofNat 874, Int.negSucc 890, Int.ofNat 163, Int.ofNat 458, Int.negSucc 496, Int.ofNat 209, Int.ofNat 51, Int.negSucc 140,
    Int.ofNat 103, Int.negSucc 36, Int.negSucc 6, Int.ofNat 18, Int.negSucc 13, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1746904369, Int.ofNat 2799423514, Int.negSucc 567814859, Int.negSucc 2749597917, Int.ofNat 5166347987, Int.negSucc 4486472689, Int.ofNat 710794581, Int.ofNat 3649530830,
    Int.negSucc 5905161459, Int.ofNat 5412928416, Int.negSucc 3465504173, Int.ofNat 1624143175, Int.negSucc 559822965, Int.ofNat 140214705, Int.negSucc 24858706, Int.ofNat 2704149,
    Int.negSucc 74456, Int.ofNat 45046, Int.negSucc 7069, Int.negSucc 459, Int.negSucc 6188, Int.ofNat 8847, Int.ofNat 21004, Int.ofNat 4968,
    Int.ofNat 15565, Int.negSucc 5559, Int.negSucc 6992, Int.negSucc 1309, Int.negSucc 20155, Int.ofNat 1789, Int.negSucc 9203, Int.negSucc 6452,
    Int.ofNat 10543, Int.negSucc 4538, Int.ofNat 11235, Int.ofNat 6639, Int.negSucc 650, Int.ofNat 549, Int.negSucc 8793, Int.ofNat 4997,
    Int.ofNat 3413, Int.negSucc 7141, Int.negSucc 474, Int.ofNat 3159, Int.ofNat 694, Int.negSucc 2993, Int.ofNat 733, Int.ofNat 2278,
    Int.negSucc 2137, Int.ofNat 313, Int.ofNat 980, Int.negSucc 984, Int.ofNat 379, Int.ofNat 116, Int.negSucc 269, Int.ofNat 193,
    Int.negSucc 65, Int.negSucc 14, Int.ofNat 36, Int.negSucc 26, Int.ofNat 11, Int.negSucc 1, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2169165795, Int.negSucc 3987522259, Int.ofNat 2953768323, Int.negSucc 1611528858, Int.ofNat 904384392, Int.negSucc 1597778279, Int.ofNat 3310357822, Int.negSucc 4705693760,
    Int.ofNat 4748413185, Int.negSucc 3553818513, Int.ofNat 2008117678, Int.negSucc 855821113, Int.ofNat 271236352, Int.negSucc 62492255, Int.ofNat 10026092, Int.negSucc 916507,
    Int.ofNat 8327, Int.negSucc 6021, Int.negSucc 366, Int.ofNat 20797, Int.ofNat 4511, Int.ofNat 15725, Int.ofNat 1944, Int.negSucc 1851,
    Int.ofNat 4499, Int.negSucc 18124, Int.ofNat 4014, Int.negSucc 15926, Int.negSucc 4233, Int.ofNat 3010, Int.negSucc 10343, Int.ofNat 13033,
    Int.negSucc 207, Int.ofNat 4708, Int.ofNat 8426, Int.negSucc 3384, Int.negSucc 636, Int.negSucc 3855, Int.ofNat 939, Int.ofNat 2506,
    Int.negSucc 2560, Int.negSucc 3913, Int.ofNat 2365, Int.ofNat 4326, Int.negSucc 5389, Int.negSucc 34, Int.ofNat 4482, Int.negSucc 3321,
    Int.negSucc 37, Int.ofNat 1857, Int.negSucc 1488, Int.ofNat 384, Int.ofNat 323, Int.negSucc 445, Int.ofNat 263, Int.negSucc 59,
    Int.negSucc 47, Int.ofNat 64, Int.negSucc 39, Int.ofNat 13, Int.ofNat 0, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2657983586, Int.negSucc 5366093496, Int.ofNat 4999954229, Int.negSucc 3311518994, Int.ofNat 222700085, Int.ofNat 3083754265, Int.negSucc 5030842761, Int.ofNat 4926231037,
    Int.negSucc 3383172732, Int.ofNat 1611101265, Int.negSucc 441313066, Int.negSucc 21921776, Int.ofNat 86216510, Int.negSucc 43419036, Int.ofNat 12350037, Int.negSucc 2315772,
    Int.ofNat 265752, Int.ofNat 38271, Int.ofNat 12265, Int.negSucc 1582, Int.negSucc 11526, Int.ofNat 9852, Int.negSucc 12379, Int.ofNat 7201,
    Int.negSucc 15903, Int.negSucc 5509, Int.negSucc 2172, Int.negSucc 10631, Int.ofNat 10837, Int.negSucc 5658, Int.ofNat 7151, Int.ofNat 5966,
    Int.ofNat 154, Int.ofNat 5511, Int.negSucc 383, Int.negSucc 3373, Int.negSucc 2244, Int.ofNat 1737, Int.negSucc 1550, Int.ofNat 1530,
    Int.negSucc 3544, Int.negSucc 1984, Int.ofNat 8195, Int.negSucc 5517, Int.negSucc 2680, Int.ofNat 6842, Int.negSucc 3725, Int.negSucc 982,
    Int.ofNat 2817, Int.negSucc 1826, Int.ofNat 254, Int.ofNat 563, Int.negSucc 598, Int.ofNat 311, Int.negSucc 46, Int.negSucc 79,
    Int.ofNat 90, Int.negSucc 52, Int.ofNat 15, Int.ofNat 3, Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 11022044039, Int.ofNat 21465248280, Int.negSucc 18255885814, Int.ofNat 10408113893, Int.ofNat 647014771, Int.negSucc 9912073690, Int.ofNat 13019553638, Int.negSucc 9943147039,
    Int.ofNat 4375726763, Int.negSucc 119745492, Int.negSucc 1492615474, Int.ofNat 1314441342, Int.negSucc 664544429, Int.ofNat 224583601, Int.negSucc 52094757, Int.ofNat 8294127,
    Int.negSucc 660109, Int.negSucc 85789, Int.negSucc 23805, Int.negSucc 5517, Int.ofNat 22434, Int.negSucc 3007, Int.negSucc 9301, Int.negSucc 7948,
    Int.negSucc 14757, Int.ofNat 7828, Int.negSucc 5303, Int.ofNat 6366, Int.ofNat 3097, Int.negSucc 379, Int.ofNat 6976, Int.ofNat 3026,
    Int.negSucc 953, Int.ofNat 3135, Int.negSucc 3193, Int.negSucc 5811, Int.ofNat 6002, Int.negSucc 3859, Int.ofNat 1046, Int.ofNat 301,
    Int.negSucc 6647, Int.ofNat 9507, Int.negSucc 2546, Int.negSucc 6337, Int.ofNat 7890, Int.negSucc 2489, Int.negSucc 2374, Int.ofNat 3273,
    Int.negSucc 1661, Int.ofNat 43, Int.ofNat 643, Int.negSucc 629, Int.ofNat 351, Int.negSucc 81, Int.negSucc 72, Int.ofNat 107,
    Int.negSucc 74, Int.ofNat 28, Int.ofNat 0, Int.negSucc 10, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc7_p6 : List (List Int) := [
  [
    Int.ofNat 10246145518, Int.negSucc 19450490069, Int.ofNat 14863702588, Int.negSucc 5144601626, Int.negSucc 7095567362, Int.ofNat 15657773410, Int.negSucc 16187101198, Int.ofNat 10055119736,
    Int.negSucc 2526121411, Int.negSucc 2086702597, Int.ofNat 3050054646, Int.negSucc 2077242193, Int.ofNat 930617202, Int.negSucc 290110184, Int.ofNat 63279740, Int.negSucc 9372905,
    Int.ofNat 605542, Int.ofNat 52911, Int.ofNat 42626, Int.ofNat 6781, Int.negSucc 13671, Int.negSucc 23816, Int.negSucc 1817, Int.negSucc 3307,
    Int.ofNat 6225, Int.ofNat 3382, Int.negSucc 2725, Int.ofNat 4656, Int.ofNat 1764, Int.ofNat 717, Int.ofNat 9696, Int.negSucc 6260,
    Int.ofNat 1061, Int.ofNat 2148, Int.negSucc 11204, Int.ofNat 10139, Int.negSucc 2613, Int.negSucc 4075, Int.ofNat 5027, Int.negSucc 8099,
    Int.ofNat 7506, Int.ofNat 1346, Int.negSucc 8681, Int.ofNat 6794, Int.negSucc 43, Int.negSucc 3250, Int.ofNat 2407, Int.negSucc 781,
    Int.ofNat 88, Int.ofNat 136, Int.negSucc 361, Int.ofNat 463, Int.negSucc 315, Int.ofNat 59, Int.ofNat 110, Int.negSucc 139,
    Int.ofNat 84, Int.negSucc 22, Int.negSucc 10, Int.ofNat 17, Int.negSucc 12, Int.ofNat 5, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 973012886, Int.ofNat 1105614323, Int.ofNat 1654669968, Int.negSucc 5957813736, Int.ofNat 9540135412, Int.negSucc 9576094497, Int.ofNat 5537000217, Int.ofNat 25363633,
    Int.negSucc 3830489698, Int.ofNat 4580683430, Int.negSucc 3293668335, Int.ofNat 1658270079, Int.negSucc 602034786, Int.ofNat 157067166, Int.negSucc 28944554, Int.ofNat 3338625,
    Int.negSucc 52688, Int.ofNat 30260, Int.negSucc 21435, Int.negSucc 28755, Int.negSucc 12562, Int.ofNat 3769, Int.ofNat 9024, Int.ofNat 2430,
    Int.ofNat 247, Int.negSucc 186, Int.negSucc 3113, Int.ofNat 10875, Int.negSucc 6137, Int.ofNat 8988, Int.negSucc 3207, Int.negSucc 7868,
    Int.ofNat 11031, Int.negSucc 13695, Int.ofNat 8937, Int.ofNat 2274, Int.negSucc 10613, Int.ofNat 8507, Int.negSucc 6051, Int.ofNat 3460,
    Int.ofNat 3945, Int.negSucc 8565, Int.ofNat 4546, Int.ofNat 1849, Int.negSucc 2738, Int.ofNat 429, Int.ofNat 216, Int.ofNat 834,
    Int.negSucc 1122, Int.ofNat 166, Int.ofNat 760, Int.negSucc 846, Int.ofNat 365, Int.ofNat 94, Int.negSucc 261, Int.ofNat 201,
    Int.negSucc 77, Int.negSucc 6, Int.ofNat 34, Int.negSucc 28, Int.ofNat 14, Int.negSucc 3, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 5584398885, Int.ofNat 11352443531, Int.negSucc 11002688607, Int.ofNat 8342433737, Int.negSucc 2707305616, Int.negSucc 4240018027, Int.ofNat 9422136811, Int.negSucc 10708242457,
    Int.ofNat 8461459145, Int.negSucc 4861862198, Int.ofNat 1963802977, Int.negSucc 476710897, Int.ofNat 13624084, Int.ofNat 37624413, Int.negSucc 15327486, Int.ofNat 3496413,
    Int.negSucc 415810, Int.negSucc 82241, Int.negSucc 25420, Int.ofNat 13817, Int.ofNat 24325, Int.ofNat 3012, Int.ofNat 2505, Int.negSucc 12682,
    Int.ofNat 8294, Int.negSucc 5969, Int.ofNat 11747, Int.negSucc 3389, Int.negSucc 2831, Int.ofNat 6168, Int.negSucc 15443, Int.ofNat 15178,
    Int.negSucc 9072, Int.ofNat 979, Int.ofNat 8840, Int.negSucc 15002, Int.ofNat 8900, Int.negSucc 963, Int.negSucc 1481, Int.ofNat 4579,
    Int.negSucc 6552, Int.ofNat 2645, Int.ofNat 2250, Int.negSucc 1319, Int.negSucc 1409, Int.ofNat 353, Int.ofNat 2518, Int.negSucc 2725,
    Int.ofNat 317, Int.ofNat 1668, Int.negSucc 1709, Int.ofNat 630, Int.ofNat 277, Int.negSucc 537, Int.ofNat 366, Int.negSucc 113,
    Int.negSucc 38, Int.ofNat 75, Int.negSucc 53, Int.ofNat 22, Int.negSucc 2, Int.negSucc 3, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4875749744, Int.negSucc 9365720049, Int.ofNat 7173687515, Int.negSucc 1716875210, Int.negSucc 6080353315, Int.ofNat 12630384840, Int.negSucc 14549087813, Int.ofNat 11538015761,
    Int.negSucc 6291760313, Int.ofNat 1924328610, Int.ofNat 219777371, Int.negSucc 635992377, Int.ofNat 391285142, Int.negSucc 142857058, Int.ofNat 34555322, Int.negSucc 5656534,
    Int.ofNat 414634, Int.ofNat 63199, Int.ofNat 27349, Int.ofNat 17636, Int.negSucc 21776, Int.ofNat 979, Int.negSucc 8504, Int.ofNat 9765,
    Int.ofNat 2210, Int.negSucc 1872, Int.ofNat 4645, Int.negSucc 13266, Int.ofNat 11915, Int.negSucc 12144, Int.ofNat 8865, Int.ofNat 38,
    Int.negSucc 8196, Int.ofNat 11714, Int.negSucc 12530, Int.ofNat 5671, Int.ofNat 3870, Int.negSucc 5326, Int.ofNat 3392, Int.negSucc 2983,
    Int.ofNat 1457, Int.ofNat 899, Int.ofNat 407, Int.negSucc 2193, Int.negSucc 478, Int.ofNat 4554, Int.negSucc 4207, Int.negSucc 21,
    Int.ofNat 3193, Int.negSucc 2914, Int.ofNat 796, Int.ofNat 795, Int.negSucc 1086, Int.ofNat 616, Int.negSucc 96, Int.negSucc 157,
    Int.ofNat 177, Int.negSucc 100, Int.ofNat 27, Int.ofNat 8, Int.negSucc 15, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1397578003, Int.ofNat 2231088779, Int.negSucc 83058600, Int.negSucc 3893119426, Int.ofNat 8147649444, Int.negSucc 9994818445, Int.ofNat 8109346544, Int.negSucc 3860189912,
    Int.negSucc 48511660, Int.ofNat 1912422976, Int.negSucc 1896548963, Int.ofNat 1122609837, Int.negSucc 458056385, Int.ofNat 132247962, Int.negSucc 26919892, Int.ofNat 3609661,
    Int.negSucc 146838, Int.negSucc 5549, Int.negSucc 9552, Int.negSucc 19703, Int.negSucc 373, Int.ofNat 7929, Int.negSucc 642, Int.ofNat 8853,
    Int.negSucc 12407, Int.ofNat 7966, Int.negSucc 10887, Int.ofNat 8094, Int.negSucc 3003, Int.negSucc 785, Int.ofNat 5457, Int.negSucc 10074,
    Int.ofNat 8841, Int.negSucc 5696, Int.ofNat 1307, Int.ofNat 4582, Int.negSucc 4651, Int.ofNat 797, Int.negSucc 31, Int.ofNat 1850,
    Int.negSucc 2248, Int.ofNat 2506, Int.negSucc 1773, Int.negSucc 2399, Int.ofNat 6631, Int.negSucc 5231, Int.negSucc 688, Int.ofNat 4865,
    Int.negSucc 4181, Int.ofNat 931, Int.ofNat 1432, Int.negSucc 1762, Int.ofNat 927, Int.negSucc 69, Int.negSucc 322, Int.ofNat 319,
    Int.negSucc 166, Int.ofNat 34, Int.ofNat 26, Int.negSucc 34, Int.ofNat 21, Int.negSucc 8, Int.ofNat 1, Int.ofNat 0,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 521390594, Int.ofNat 1452186478, Int.negSucc 2574476637, Int.ofNat 3806258177, Int.negSucc 3952584206, Int.ofNat 2167214332, Int.ofNat 952301382, Int.negSucc 3651279178,
    Int.ofNat 4549341925, Int.negSucc 3699488042, Int.ofNat 2171683445, Int.negSucc 938024791, Int.ofNat 294978840, Int.negSucc 65869105, Int.ofNat 9947570, Int.negSucc 712224,
    Int.negSucc 58747, Int.negSucc 38296, Int.ofNat 2677, Int.ofNat 4987, Int.ofNat 17685, Int.negSucc 7826, Int.ofNat 3938, Int.negSucc 10108,
    Int.ofNat 4498, Int.negSucc 1786, Int.ofNat 2364, Int.ofNat 1216, Int.negSucc 3761, Int.ofNat 3763, Int.negSucc 5749, Int.ofNat 5095,
    Int.negSucc 2450, Int.ofNat 1239, Int.ofNat 706, Int.negSucc 1604, Int.ofNat 21, Int.negSucc 757, Int.ofNat 4872, Int.negSucc 6262,
    Int.ofNat 3593, Int.ofNat 822, Int.negSucc 5869, Int.ofNat 8695, Int.negSucc 5369, Int.negSucc 2150, Int.ofNat 6901, Int.negSucc 5429,
    Int.ofNat 818, Int.ofNat 2337, Int.negSucc 2564, Int.ofNat 1212, Int.ofNat 42, Int.negSucc 548, Int.ofNat 480, Int.negSucc 226,
    Int.ofNat 27, Int.ofNat 54, Int.negSucc 57, Int.ofNat 33, Int.negSucc 11, Int.ofNat 0, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 771462408, Int.negSucc 1650470702, Int.ofNat 1613378384, Int.negSucc 685381974, Int.negSucc 1479703121, Int.ofNat 4232005770, Int.negSucc 6208965618, Int.ofNat 6393746464,
    Int.negSucc 4927238925, Int.ofNat 2861446136, Int.negSucc 1216925656, Int.ofNat 348170632, Int.negSucc 49324932, Int.negSucc 5873242, Int.ofNat 4771317, Int.negSucc 1271220,
    Int.ofNat 137428, Int.ofNat 38569, Int.ofNat 7764, Int.ofNat 2314, Int.negSucc 12464, Int.negSucc 611, Int.negSucc 1902, Int.ofNat 4866,
    Int.negSucc 83, Int.ofNat 1306, Int.negSucc 1461, Int.negSucc 1526, Int.ofNat 2621, Int.negSucc 4150, Int.ofNat 6404, Int.negSucc 5917,
    Int.ofNat 4339, Int.negSucc 2425, Int.negSucc 1536, Int.ofNat 4523, Int.negSucc 6255, Int.ofNat 8454, Int.negSucc 7515, Int.ofNat 1253,
    Int.ofNat 6186, Int.negSucc 10381, Int.ofNat 9599, Int.negSucc 3396, Int.negSucc 5049, Int.ofNat 9277, Int.negSucc 6334, Int.ofNat 81,
    Int.ofNat 3841, Int.negSucc 3675, Int.ofNat 1446, Int.ofNat 398, Int.negSucc 988, Int.ofNat 727, Int.negSucc 268, Int.negSucc 30,
    Int.ofNat 123, Int.negSucc 98, Int.ofNat 46, Int.negSucc 9, Int.negSucc 5, Int.ofNat 6, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 29092873, Int.negSucc 83619159, Int.ofNat 763091376, Int.negSucc 2280958696, Int.ofNat 4234150399, Int.negSucc 5542077929, Int.ofNat 5347809744, Int.negSucc 3795892127,
    Int.ofNat 1849457638, Int.negSucc 432949910, Int.negSucc 172844203, Int.ofNat 236175756, Int.negSucc 128329942, Int.ofNat 43682197, Int.negSucc 10039218, Int.ofNat 1539324,
    Int.negSucc 86390, Int.negSucc 10786, Int.negSucc 6999, Int.negSucc 10204, Int.ofNat 6660, Int.negSucc 2368, Int.ofNat 7450, Int.negSucc 4550,
    Int.ofNat 1629, Int.negSucc 256, Int.negSucc 3697, Int.ofNat 8088, Int.negSucc 9621, Int.ofNat 10778, Int.negSucc 9055, Int.ofNat 3757,
    Int.ofNat 1696, Int.negSucc 7680, Int.ofNat 11868, Int.negSucc 11780, Int.ofNat 8597, Int.negSucc 2974, Int.negSucc 5378, Int.ofNat 12391,
    Int.negSucc 13174, Int.ofNat 7585, Int.ofNat 1280, Int.negSucc 9049, Int.ofNat 10967, Int.negSucc 5852, Int.negSucc 1679, Int.ofNat 5718,
    Int.negSucc 4700, Int.ofNat 1392, Int.ofNat 1050, Int.negSucc 1616, Int.ofNat 1021, Int.negSucc 265, Int.negSucc 159, Int.ofNat 243,
    Int.negSucc 161, Int.ofNat 59, Int.ofNat 0, Int.negSucc 18, Int.ofNat 15, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc7_p7 : List (List Int) := [
  [
    Int.negSucc 505413506, Int.ofNat 1170349662, Int.negSucc 1629208283, Int.ofNat 2182336677, Int.negSucc 2341652017, Int.ofNat 1694789663, Int.negSucc 398955091, Int.negSucc 857359626,
    Int.ofNat 1451780151, Int.negSucc 1312084878, Int.ofNat 818235170, Int.negSucc 369954109, Int.ofNat 121386195, Int.negSucc 28412080, Int.ofNat 4573434, Int.negSucc 384614,
    Int.negSucc 26887, Int.negSucc 3386, Int.negSucc 10539, Int.ofNat 14109, Int.negSucc 2879, Int.ofNat 3556, Int.negSucc 815, Int.negSucc 6593,
    Int.ofNat 10011, Int.negSucc 12706, Int.ofNat 15866, Int.negSucc 13882, Int.ofNat 9672, Int.negSucc 3507, Int.negSucc 4992, Int.ofNat 12110,
    Int.negSucc 15946, Int.ofNat 15911, Int.negSucc 10800, Int.ofNat 2134, Int.ofNat 6287, Int.negSucc 13093, Int.ofNat 15805, Int.negSucc 11519,
    Int.ofNat 1988, Int.ofNat 7446, Int.negSucc 12373, Int.ofNat 10656, Int.negSucc 3431, Int.negSucc 4297, Int.ofNat 7330, Int.negSucc 4972,
    Int.ofNat 720, Int.ofNat 1936, Int.negSucc 2177, Int.ofNat 1147, Int.negSucc 133, Int.negSucc 339, Int.ofNat 361, Int.negSucc 203,
    Int.ofNat 55, Int.ofNat 18, Int.negSucc 34, Int.ofNat 24, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 108466851, Int.ofNat 172303519, Int.negSucc 106370082, Int.ofNat 190008295, Int.negSucc 567273021, Int.ofNat 1171819151, Int.negSucc 1695534785, Int.ofNat 1818555320,
    Int.negSucc 1485748821, Int.ofNat 929404374, Int.negSucc 439371649, Int.ofNat 151775455, Int.negSucc 35821004, Int.ofNat 4889962, Int.negSucc 41171, Int.negSucc 165687,
    Int.ofNat 31290, Int.ofNat 2922, Int.ofNat 3957, Int.ofNat 4960, Int.negSucc 12333, Int.ofNat 13515, Int.negSucc 17973, Int.ofNat 19769,
    Int.negSucc 17017, Int.ofNat 13419, Int.negSucc 6681, Int.negSucc 2221, Int.ofNat 10420, Int.negSucc 16957, Int.ofNat 20130, Int.negSucc 17796,
    Int.ofNat 11088, Int.negSucc 1508, Int.negSucc 8780, Int.ofNat 15648, Int.negSucc 17207, Int.ofNat 13481, Int.negSucc 4896, Int.negSucc 5580,
    Int.ofNat 12687, Int.negSucc 13252, Int.ofNat 7819, Int.ofNat 448, Int.negSucc 6914, Int.ofNat 8031, Int.negSucc 4303, Int.negSucc 431,
    Int.ofNat 2852, Int.negSucc 2544, Int.ofNat 1060, Int.ofNat 128, Int.negSucc 553, Int.ofNat 454, Int.negSucc 206, Int.ofNat 23,
    Int.ofNat 49, Int.negSucc 50, Int.ofNat 28, Int.negSucc 9, Int.ofNat 0, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 435850563, Int.negSucc 870803877, Int.ofNat 870742683, Int.negSucc 873691389, Int.ofNat 867751626, Int.negSucc 821303315, Int.ofNat 703449084, Int.negSucc 518623724,
    Int.ofNat 315062110, Int.negSucc 151140726, Int.ofNat 54326167, Int.negSucc 13449708, Int.ofNat 1873770, Int.ofNat 11083, Int.negSucc 68722, Int.ofNat 3860,
    Int.ofNat 19074, Int.negSucc 17561, Int.ofNat 21158, Int.negSucc 23566, Int.ofNat 21644, Int.negSucc 18358, Int.ofNat 13636, Int.negSucc 5828,
    Int.negSucc 2861, Int.ofNat 10679, Int.negSucc 18312, Int.ofNat 21880, Int.negSucc 21839, Int.ofNat 17214, Int.negSucc 8688, Int.negSucc 1839,
    Int.ofNat 11602, Int.negSucc 18024, Int.ofNat 19221, Int.negSucc 14344, Int.ofNat 5661, Int.ofNat 4293, Int.negSucc 12221, Int.ofNat 14724,
    Int.negSucc 10845, Int.ofNat 3075, Int.ofNat 4602, Int.negSucc 8640, Int.ofNat 7494, Int.negSucc 2809, Int.negSucc 1734, Int.ofNat 3504,
    Int.negSucc 2612, Int.ofNat 822, Int.ofNat 409, Int.negSucc 735, Int.ofNat 517, Int.negSucc 193, Int.negSucc 12, Int.ofNat 79,
    Int.negSucc 66, Int.ofNat 33, Int.negSucc 8, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 153688268, Int.ofNat 302241981, Int.negSucc 286855539, Int.ofNat 261067574, Int.negSucc 224535505, Int.ofNat 177952167, Int.negSucc 125504098, Int.ofNat 75552856,
    Int.negSucc 37008305, Int.ofNat 13889157, Int.negSucc 3640676, Int.ofNat 544140, Int.negSucc 10865, Int.ofNat 511, Int.negSucc 19805, Int.ofNat 27738,
    Int.negSucc 22915, Int.ofNat 20898, Int.negSucc 14850, Int.ofNat 9253, Int.negSucc 465, Int.negSucc 6745, Int.ofNat 14462, Int.negSucc 20909,
    Int.ofNat 23320, Int.negSucc 24350, Int.ofNat 19478, Int.negSucc 13053, Int.ofNat 2769, Int.ofNat 6915, Int.negSucc 15544, Int.ofNat 20211,
    Int.negSucc 19538, Int.ofNat 14387, Int.negSucc 5062, Int.negSucc 4565, Int.ofNat 12157, Int.negSucc 15088, Int.ofNat 12600, Int.negSucc 5705,
    Int.negSucc 2258, Int.ofNat 7783, Int.negSucc 8888, Int.ofNat 5798, Int.negSucc 836, Int.negSucc 2919, Int.ofNat 3784, Int.negSucc 2373,
    Int.ofNat 459, Int.ofNat 682, Int.negSucc 865, Int.ofNat 538, Int.negSucc 163, Int.negSucc 51, Int.ofNat 106, Int.negSucc 79,
    Int.ofNat 35, Int.negSucc 6, Int.negSucc 4, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 28515925, Int.negSucc 55365576, Int.ofNat 50534684, Int.negSucc 43018796, Int.ofNat 33649025, Int.negSucc 23611869, Int.ofNat 14376468, Int.negSucc 7263241,
    Int.ofNat 2869950, Int.negSucc 810915, Int.ofNat 142071, Int.negSucc 16473, Int.ofNat 11067, Int.negSucc 12785, Int.ofNat 8756, Int.negSucc 3802,
    Int.negSucc 4085, Int.ofNat 8930, Int.negSucc 16576, Int.ofNat 20400, Int.negSucc 24896, Int.ofNat 25292, Int.negSucc 24197, Int.ofNat 19794,
    Int.negSucc 12430, Int.ofNat 4401, Int.ofNat 5798, Int.negSucc 13287, Int.ofNat 19672, Int.negSucc 21095, Int.ofNat 18702, Int.negSucc 12159,
    Int.ofNat 3057, Int.ofNat 5849, Int.negSucc 12831, Int.ofNat 15202, Int.negSucc 13088, Int.ofNat 7050, Int.ofNat 465, Int.negSucc 6604,
    Int.ofNat 9092, Int.negSucc 7539, Int.ofNat 3322, Int.ofNat 1165, Int.negSucc 3731, Int.ofNat 3643, Int.negSucc 1871, Int.ofNat 23,
    Int.ofNat 914, Int.negSucc 928, Int.ofNat 514, Int.negSucc 114, Int.negSucc 92, Int.ofNat 130, Int.negSucc 88, Int.ofNat 36,
    Int.negSucc 4, Int.negSucc 7, Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3636494, Int.ofNat 6984076, Int.negSucc 6159611, Int.ofNat 4950236, Int.negSucc 3560266, Int.ofNat 2235603, Int.negSucc 1175928, Int.ofNat 490015,
    Int.negSucc 145105, Int.ofNat 21853, Int.ofNat 5472, Int.negSucc 11001, Int.ofNat 12597, Int.negSucc 18594, Int.ofNat 19937, Int.negSucc 25982,
    Int.ofNat 24786, Int.negSucc 28222, Int.ofNat 23991, Int.negSucc 22909, Int.ofNat 15852, Int.negSucc 9805, Int.ofNat 1735, Int.ofNat 7151,
    Int.negSucc 13012, Int.ofNat 20005, Int.negSucc 20421, Int.ofNat 20853, Int.negSucc 14936, Int.ofNat 8383, Int.ofNat 355, Int.negSucc 8357,
    Int.ofNat 13293, Int.negSucc 15393, Int.ofNat 12516, Int.negSucc 7253, Int.ofNat 210, Int.ofNat 5612, Int.negSucc 8767, Int.ofNat 8280,
    Int.negSucc 4979, Int.ofNat 642, Int.ofNat 2763, Int.negSucc 4003, Int.ofNat 3108, Int.negSucc 1197, Int.negSucc 414, Int.ofNat 1072,
    Int.negSucc 918, Int.ofNat 447, Int.negSucc 52, Int.negSucc 130, Int.ofNat 146, Int.negSucc 91, Int.ofNat 34, Int.negSucc 0,
    Int.negSucc 10, Int.ofNat 9, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 340205, Int.negSucc 648603, Int.ofNat 546690, Int.negSucc 412326, Int.ofNat 261925, Int.negSucc 138272, Int.ofNat 46773, Int.negSucc 997,
    Int.negSucc 20195, Int.ofNat 23639, Int.negSucc 25104, Int.ofNat 24964, Int.negSucc 23628, Int.ofNat 23820, Int.negSucc 19133, Int.ofNat 18730,
    Int.negSucc 10681, Int.ofNat 9115, Int.ofNat 807, Int.negSucc 3592, Int.ofNat 12456, Int.negSucc 15481, Int.ofNat 19762, Int.negSucc 21126,
    Int.ofNat 18572, Int.negSucc 16576, Int.ofNat 8314, Int.negSucc 3308, Int.negSucc 5753, Int.ofNat 10443, Int.negSucc 14380, Int.ofNat 14604,
    Int.negSucc 11204, Int.ofNat 6469, Int.ofNat 254, Int.negSucc 5124, Int.ofNat 8394, Int.negSucc 8305, Int.ofNat 5825, Int.negSucc 1928,
    Int.negSucc 1639, Int.ofNat 3658, Int.negSucc 3701, Int.ofNat 2284, Int.negSucc 471, Int.negSucc 781, Int.ofNat 1134, Int.negSucc 836,
    Int.ofNat 345, Int.ofNat 15, Int.negSucc 162, Int.ofNat 155, Int.negSucc 90, Int.ofNat 29, Int.ofNat 2, Int.negSucc 12,
    Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14136, Int.ofNat 25081, Int.negSucc 16409, Int.ofNat 5093, Int.ofNat 6133, Int.negSucc 13869, Int.ofNat 18390, Int.negSucc 18324,
    Int.ofNat 17584, Int.negSucc 13957, Int.ofNat 12036, Int.negSucc 7008, Int.ofNat 4505, Int.ofNat 1578, Int.negSucc 4473, Int.ofNat 10701,
    Int.negSucc 13362, Int.ofNat 18186, Int.negSucc 19622, Int.ofNat 21276, Int.negSucc 20442, Int.ofNat 17808, Int.negSucc 14287, Int.ofNat 7950,
    Int.negSucc 2710, Int.negSucc 4560, Int.ofNat 9029, Int.negSucc 13307, Int.ofNat 14193, Int.negSucc 12993, Int.ofNat 9512, Int.negSucc 4206,
    Int.negSucc 898, Int.ofNat 5587, Int.negSucc 7881, Int.ofNat 8060, Int.negSucc 5913, Int.ofNat 2591, Int.ofNat 794, Int.negSucc 3089,
    Int.ofNat 3752, Int.negSucc 2932, Int.ofNat 1331, Int.ofNat 184, Int.negSucc 1023, Int.ofNat 1091, Int.negSucc 695, Int.ofNat 224,
    Int.ofNat 81, Int.negSucc 184, Int.ofNat 154, Int.negSucc 82, Int.ofNat 23, Int.ofNat 6, Int.negSucc 14, Int.ofNat 11,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc7_p8 : List (List Int) := [
  [
    Int.ofNat 1082, Int.ofNat 1778, Int.ofNat 1848, Int.ofNat 1825, Int.ofNat 1987, Int.ofNat 240, Int.ofNat 3975, Int.negSucc 3594,
    Int.ofNat 7434, Int.negSucc 8760, Int.ofNat 11305, Int.negSucc 14245, Int.ofNat 14706, Int.negSucc 18810, Int.ofNat 16521, Int.negSucc 20765,
    Int.ofNat 15558, Int.negSucc 18464, Int.ofNat 11095, Int.negSucc 11265, Int.ofNat 3585, Int.negSucc 608, Int.negSucc 4856, Int.ofNat 9647,
    Int.negSucc 10805, Int.ofNat 14590, Int.negSucc 11142, Int.ofNat 11391, Int.negSucc 5442, Int.ofNat 2237, Int.ofNat 2661, Int.negSucc 6186,
    Int.ofNat 7288, Int.negSucc 7807, Int.ofNat 5225, Int.negSucc 2826, Int.negSucc 482, Int.ofNat 2550, Int.negSucc 3562, Int.ofNat 3157,
    Int.negSucc 1905, Int.ofNat 423, Int.ofNat 676, Int.negSucc 1110, Int.ofNat 955, Int.negSucc 517, Int.ofNat 100, Int.ofNat 137,
    Int.negSucc 193, Int.ofNat 145, Int.negSucc 70, Int.ofNat 15, Int.ofNat 10, Int.negSucc 15, Int.ofNat 11, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 8806, Int.ofNat 15004, Int.negSucc 17664, Int.ofNat 15165, Int.negSucc 17805, Int.ofNat 15448, Int.negSucc 17847, Int.ofNat 15582,
    Int.negSucc 17327, Int.ofNat 15091, Int.negSucc 15669, Int.ofNat 13444, Int.negSucc 12353, Int.ofNat 10174, Int.negSucc 7141, Int.ofNat 5127,
    Int.negSucc 416, Int.negSucc 1211, Int.ofNat 6553, Int.negSucc 7469, Int.ofNat 11703, Int.negSucc 11545, Int.ofNat 12888, Int.negSucc 11440,
    Int.ofNat 9167, Int.negSucc 6667, Int.ofNat 1992, Int.ofNat 628, Int.negSucc 4878, Int.ofNat 6221, Int.negSucc 7469, Int.ofNat 6634,
    Int.negSucc 4661, Int.ofNat 2347, Int.ofNat 489, Int.negSucc 2221, Int.ofNat 3321, Int.negSucc 3093, Int.ofNat 2171, Int.negSucc 849,
    Int.negSucc 292, Int.ofNat 951, Int.negSucc 1049, Int.ofNat 752, Int.negSucc 326, Int.negSucc 11, Int.ofNat 175, Int.negSucc 189,
    Int.ofNat 127, Int.negSucc 55, Int.ofNat 7, Int.ofNat 14, Int.negSucc 16, Int.ofNat 11, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6005, Int.negSucc 13149, Int.ofNat 11700, Int.negSucc 12342, Int.ofNat 10733, Int.negSucc 10641, Int.ofNat 8999, Int.negSucc 7915,
    Int.ofNat 6378, Int.negSucc 4092, Int.ofNat 2841, Int.ofNat 675, Int.negSucc 1411, Int.ofNat 5847, Int.negSucc 5827, Int.ofNat 10410,
    Int.negSucc 9459, Int.ofNat 13009, Int.negSucc 11141, Int.ofNat 12418, Int.negSucc 9938, Int.ofNat 8293, Int.negSucc 5799, Int.ofNat 1831,
    Int.negSucc 61, Int.negSucc 4303, Int.ofNat 4756, Int.negSucc 7204, Int.ofNat 6210, Int.negSucc 5656, Int.ofNat 3754, Int.negSucc 1291,
    Int.negSucc 401, Int.ofNat 2424, Int.negSucc 2845, Int.ofNat 3014, Int.negSucc 2113, Int.ofNat 1075, Int.ofNat 19, Int.negSucc 739,
    Int.ofNat 1009, Int.negSucc 873, Int.ofNat 519, Int.negSucc 150, Int.negSucc 98, Int.ofNat 192, Int.negSucc 172, Int.ofNat 104,
    Int.negSucc 39, Int.negSucc 1, Int.ofNat 16, Int.negSucc 16, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1617, Int.negSucc 709, Int.ofNat 3481, Int.negSucc 1344, Int.ofNat 4194, Int.negSucc 2588, Int.ofNat 5279, Int.negSucc 4353,
    Int.ofNat 6552, Int.negSucc 6434, Int.ofNat 7710, Int.negSucc 8441, Int.ofNat 8334, Int.negSucc 9783, Int.ofNat 7969, Int.negSucc 9751,
    Int.ofNat 6288, Int.negSucc 7785, Int.ofNat 3328, Int.negSucc 3882, Int.negSucc 317, Int.ofNat 1034, Int.negSucc 3531, Int.ofNat 5165,
    Int.negSucc 5081, Int.ofNat 6611, Int.negSucc 4300, Int.ofNat 4685, Int.negSucc 1674, Int.ofNat 774, Int.ofNat 1205, Int.negSucc 2386,
    Int.ofNat 2566, Int.negSucc 2870, Int.ofNat 1801, Int.negSucc 1183, Int.ofNat 53, Int.ofNat 539, Int.negSucc 922, Int.ofNat 887,
    Int.negSucc 634, Int.ofNat 292, Int.negSucc 7, Int.negSucc 152, Int.ofNat 188, Int.negSucc 146, Int.ofNat 79, Int.negSucc 23,
    Int.negSucc 7, Int.ofNat 17, Int.negSucc 15, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4752, Int.ofNat 8629, Int.negSucc 9478, Int.ofNat 8541, Int.negSucc 9360, Int.ofNat 8296, Int.negSucc 9027, Int.ofNat 7765,
    Int.negSucc 8300, Int.ofNat 6789, Int.negSucc 6975, Int.ofNat 5224, Int.negSucc 4910, Int.ofNat 3029, Int.negSucc 2133, Int.ofNat 353,
    Int.ofNat 1037, Int.negSucc 2385, Int.ofNat 3953, Int.negSucc 4535, Int.ofNat 5757, Int.negSucc 5389, Int.ofNat 5737, Int.negSucc 4540,
    Int.ofNat 3806, Int.negSucc 2244, Int.ofNat 797, Int.ofNat 475, Int.negSucc 1794, Int.ofNat 2259, Int.negSucc 2688, Int.ofNat 2281,
    Int.negSucc 1754, Int.ofNat 934, Int.negSucc 126, Int.negSucc 451, Int.ofNat 817, Int.negSucc 839, Int.ofNat 672, Int.negSucc 380,
    Int.ofNat 103, Int.ofNat 91, Int.negSucc 174, Int.ofNat 168, Int.negSucc 114, Int.ofNat 54, Int.negSucc 9, Int.negSucc 12,
    Int.ofNat 18, Int.negSucc 14, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2452, Int.negSucc 5864, Int.ofNat 4752, Int.negSucc 5446, Int.ofNat 4283, Int.negSucc 4576, Int.ofNat 3468, Int.negSucc 3214,
    Int.ofNat 2287, Int.negSucc 1364, Int.ofNat 771, Int.ofNat 857, Int.negSucc 955, Int.ofNat 3155, Int.negSucc 2640, Int.ofNat 5041,
    Int.negSucc 3919, Int.ofNat 5928, Int.negSucc 4402, Int.ofNat 5375, Int.negSucc 3845, Int.ofNat 3396, Int.negSucc 2325, Int.ofNat 659,
    Int.negSucc 338, Int.negSucc 1695, Int.ofNat 1327, Int.negSucc 2661, Int.ofNat 1960, Int.negSucc 2038, Int.ofNat 1395, Int.negSucc 590,
    Int.ofNat 224, Int.ofNat 570, Int.negSucc 603, Int.ofNat 836, Int.negSucc 609, Int.ofNat 427, Int.negSucc 158, Int.negSucc 31,
    Int.ofNat 143, Int.negSucc 168, Int.ofNat 136, Int.negSucc 81, Int.ofNat 31, Int.ofNat 1, Int.negSucc 15, Int.ofNat 17,
    Int.negSucc 12, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 776, Int.negSucc 423, Int.ofNat 1640, Int.negSucc 654, Int.ofNat 1890, Int.negSucc 1103, Int.ofNat 2262, Int.negSucc 1736,
    Int.ofNat 2678, Int.negSucc 2474, Int.ofNat 3021, Int.negSucc 3177, Int.ofNat 3142, Int.negSucc 3634, Int.ofNat 2892, Int.negSucc 3602,
    Int.ofNat 2194, Int.negSucc 2896, Int.ofNat 1109, Int.negSucc 1526, Int.negSucc 120, Int.ofNat 186, Int.negSucc 1126, Int.ofNat 1639,
    Int.negSucc 1569, Int.ofNat 2213, Int.negSucc 1337, Int.ofNat 1693, Int.negSucc 627, Int.ofNat 511, Int.ofNat 142, Int.negSucc 505,
    Int.ofNat 569, Int.negSucc 790, Int.ofNat 505, Int.negSucc 453, Int.ofNat 154, Int.negSucc 20, Int.negSucc 116, Int.ofNat 153,
    Int.negSucc 144, Int.ofNat 100, Int.negSucc 51, Int.ofNat 12, Int.ofNat 9, Int.negSucc 16, Int.ofNat 15, Int.negSucc 10,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1851, Int.ofNat 3466, Int.negSucc 3688, Int.ofNat 3408, Int.negSucc 3625, Int.ofNat 3266, Int.negSucc 3474, Int.ofNat 2997,
    Int.negSucc 3172, Int.ofNat 2550, Int.negSucc 2655, Int.ofNat 1891, Int.negSucc 1884, Int.ofNat 1030, Int.negSucc 880, Int.ofNat 48,
    Int.ofNat 240, Int.negSucc 888, Int.ofNat 1258, Int.negSucc 1565, Int.ofNat 1903, Int.negSucc 1792, Int.ofNat 1963, Int.negSucc 1502,
    Int.ofNat 1420, Int.negSucc 820, Int.ofNat 523, Int.negSucc 45, Int.negSucc 299, Int.ofNat 488, Int.negSucc 680, Int.ofNat 595,
    Int.negSucc 557, Int.ofNat 350, Int.negSucc 190, Int.ofNat 26, Int.ofNat 85, Int.negSucc 134, Int.ofNat 139, Int.negSucc 108,
    Int.ofNat 65, Int.negSucc 26, Int.negSucc 0, Int.ofNat 13, Int.negSucc 16, Int.ofNat 12, Int.negSucc 7, Int.ofNat 3,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc7_p9 : List (List Int) := [
  [
    Int.ofNat 1070, Int.negSucc 2570, Int.ofNat 2087, Int.negSucc 2413, Int.ofNat 1923, Int.negSucc 2084, Int.ofNat 1635, Int.negSucc 1568,
    Int.ofNat 1214, Int.negSucc 862, Int.ofNat 669, Int.negSucc 8, Int.ofNat 39, Int.ofNat 885, Int.negSucc 595, Int.ofNat 1640,
    Int.negSucc 1117, Int.ofNat 2043, Int.negSucc 1404, Int.ofNat 1937, Int.negSucc 1372, Int.ofNat 1330, Int.negSucc 1026, Int.ofNat 450,
    Int.negSucc 476, Int.negSucc 324, Int.ofNat 78, Int.negSucc 686, Int.ofNat 428, Int.negSucc 589, Int.ofNat 457, Int.negSucc 255,
    Int.ofNat 236, Int.ofNat 33, Int.negSucc 11, Int.ofNat 144, Int.negSucc 109, Int.ofNat 112, Int.negSucc 69, Int.ofNat 36,
    Int.negSucc 7, Int.negSucc 8, Int.ofNat 14, Int.negSucc 14, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2, Int.ofNat 441, Int.ofNat 27, Int.ofNat 351, Int.ofNat 120, Int.ofNat 171, Int.ofNat 266, Int.negSucc 92,
    Int.ofNat 445, Int.negSucc 421, Int.ofNat 624, Int.negSucc 772, Int.ofNat 760, Int.negSucc 1072, Int.ofNat 804, Int.negSucc 1226,
    Int.ofNat 722, Int.negSucc 1147, Int.ofNat 518, Int.negSucc 806, Int.ofNat 241, Int.negSucc 279, Int.negSucc 25, Int.ofNat 246,
    Int.negSucc 203, Int.ofNat 553, Int.negSucc 258, Int.ofNat 532, Int.negSucc 207, Int.ofNat 269, Int.negSucc 95, Int.negSucc 12,
    Int.ofNat 17, Int.negSucc 142, Int.ofNat 74, Int.negSucc 120, Int.ofNat 57, Int.negSucc 46, Int.ofNat 11, Int.ofNat 2,
    Int.negSucc 12, Int.ofNat 13, Int.negSucc 11, Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 473, Int.ofNat 823, Int.negSucc 948, Int.ofNat 820, Int.negSucc 947, Int.ofNat 809, Int.negSucc 933, Int.ofNat 778,
    Int.negSucc 887, Int.ofNat 713, Int.negSucc 789, Int.ofNat 601, Int.negSucc 624, Int.ofNat 436, Int.negSucc 389, Int.ofNat 226,
    Int.negSucc 109, Int.negSucc 1, Int.ofNat 167, Int.negSucc 206, Int.ofNat 371, Int.negSucc 338, Int.ofNat 446, Int.negSucc 364,
    Int.ofNat 374, Int.negSucc 284, Int.ofNat 204, Int.negSucc 137, Int.ofNat 23, Int.ofNat 8, Int.negSucc 88, Int.ofNat 91,
    Int.negSucc 106, Int.ofNat 91, Int.negSucc 64, Int.ofNat 44, Int.negSucc 15, Int.ofNat 1, Int.ofNat 9, Int.negSucc 12,
    Int.ofNat 11, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 410, Int.negSucc 926, Int.ofNat 807, Int.negSucc 884, Int.ofNat 766, Int.negSucc 794, Int.ofNat 691, Int.negSucc 650,
    Int.ofNat 577, Int.negSucc 447, Int.ofNat 420, Int.negSucc 194, Int.ofNat 227, Int.ofNat 80, Int.ofNat 15, Int.ofNat 329,
    Int.negSucc 183, Int.ofNat 492, Int.negSucc 332, Int.ofNat 519, Int.negSucc 398, Int.ofNat 407, Int.negSucc 368, Int.ofNat 208,
    Int.negSucc 255, Int.ofNat 16, Int.negSucc 100, Int.negSucc 93, Int.ofNat 36, Int.negSucc 106, Int.ofNat 103, Int.negSucc 65,
    Int.ofNat 89, Int.negSucc 21, Int.ofNat 36, Int.ofNat 4, Int.negSucc 1, Int.ofNat 12, Int.negSucc 10, Int.ofNat 9,
    Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 173, Int.ofNat 495, Int.negSucc 336, Int.ofNat 460, Int.negSucc 302, Int.ofNat 387, Int.negSucc 245, Int.ofNat 275,
    Int.negSucc 167, Int.ofNat 126, Int.negSucc 72, Int.negSucc 47, Int.ofNat 28, Int.negSucc 222, Int.ofNat 118, Int.negSucc 359,
    Int.ofNat 182, Int.negSucc 416, Int.ofNat 209, Int.negSucc 367, Int.ofNat 196, Int.negSucc 226, Int.ofNat 152, Int.negSucc 49,
    Int.ofNat 90, Int.ofNat 83, Int.ofNat 24, Int.ofNat 124, Int.negSucc 29, Int.ofNat 85, Int.negSucc 53, Int.ofNat 24,
    Int.negSucc 41, Int.negSucc 11, Int.negSucc 13, Int.negSucc 16, Int.ofNat 4, Int.negSucc 10, Int.ofNat 5, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3, Int.negSucc 90, Int.ofNat 1, Int.negSucc 76, Int.negSucc 12, Int.negSucc 48, Int.negSucc 32, Int.negSucc 7,
    Int.negSucc 57, Int.ofNat 44, Int.negSucc 81, Int.ofNat 100, Int.negSucc 97, Int.ofNat 149, Int.negSucc 99, Int.ofNat 177,
    Int.negSucc 85, Int.ofNat 171, Int.negSucc 58, Int.ofNat 125, Int.negSucc 27, Int.ofNat 51, Int.negSucc 3, Int.negSucc 24,
    Int.ofNat 8, Int.negSucc 69, Int.ofNat 12, Int.negSucc 69, Int.ofNat 12, Int.negSucc 36, Int.ofNat 12, Int.negSucc 1,
    Int.ofNat 6, Int.ofNat 14, Int.negSucc 0, Int.ofNat 11, Int.negSucc 3, Int.ofNat 5, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 59, Int.negSucc 101, Int.ofNat 118, Int.negSucc 100, Int.ofNat 117, Int.negSucc 97, Int.ofNat 114, Int.negSucc 92,
    Int.ofNat 108, Int.negSucc 83, Int.ofNat 95, Int.negSucc 68, Int.ofNat 74, Int.negSucc 47, Int.ofNat 45, Int.negSucc 23,
    Int.ofNat 12, Int.ofNat 1, Int.negSucc 19, Int.ofNat 21, Int.negSucc 41, Int.ofNat 34, Int.negSucc 48, Int.ofNat 36,
    Int.negSucc 39, Int.ofNat 28, Int.negSucc 21, Int.ofNat 16, Int.negSucc 4, Int.ofNat 3, Int.ofNat 6, Int.negSucc 5,
    Int.ofNat 8, Int.negSucc 7, Int.ofNat 5, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 56, Int.ofNat 129, Int.negSucc 111, Int.ofNat 123, Int.negSucc 105, Int.ofNat 111, Int.negSucc 96, Int.ofNat 91,
    Int.negSucc 81, Int.ofNat 63, Int.negSucc 61, Int.ofNat 29, Int.negSucc 36, Int.negSucc 7, Int.negSucc 9, Int.negSucc 41,
    Int.ofNat 16, Int.negSucc 61, Int.ofNat 35, Int.negSucc 64, Int.ofNat 46, Int.negSucc 49, Int.ofNat 46, Int.negSucc 24,
    Int.ofNat 35, Int.negSucc 2, Int.ofNat 18, Int.ofNat 8, Int.ofNat 1, Int.ofNat 8, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 9, Int.ofNat 1, Int.negSucc 5, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc7_M : List (List Int) := st_LL_ccc7_p0 ++ st_LL_ccc7_p1 ++ st_LL_ccc7_p2 ++ st_LL_ccc7_p3 ++ st_LL_ccc7_p4 ++ st_LL_ccc7_p5 ++ st_LL_ccc7_p6 ++ st_LL_ccc7_p7 ++ st_LL_ccc7_p8 ++ st_LL_ccc7_p9
private def st_LL_ccc7 : List (List Int) × Nat := (st_LL_ccc7_M, 487394656334030)
private theorem cert_LL_ccc7_s0 :
    bsCheckConv80Slice (bsPrepC2 true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 0 (st_LL_ccc7).1 360769558413219 = true := by decide +kernel
private theorem cert_LL_ccc7_s1 :
    bsCheckConv80Slice (bsPrepC2 true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 16 (st_LL_ccc7).1 9461957750 = true := by decide +kernel
private theorem cert_LL_ccc7_s2 :
    bsCheckConv80Slice (bsPrepC2 true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 32 (st_LL_ccc7).1 115893067 = true := by decide +kernel
private theorem cert_LL_ccc7_s3 :
    bsCheckConv80Slice (bsPrepC2 true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 48 (st_LL_ccc7).1 20831551 = true := by decide +kernel
private theorem cert_LL_ccc7_s4 :
    bsCheckConv80Slice (bsPrepC2 true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 64 (st_LL_ccc7).1 113713 = true := by decide +kernel
private theorem cert_LL_ccc7_sj :
    bsCheckConv80Join (bsPrepC2 true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_ccc7 360769558413219 9461957750 115893067 20831551 113713 = true := by decide +kernel

private theorem cert_LL_ccc7 :
    bTube2DEq (fStageC2Chunk true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc7 = true :=
  cert_fStageC2Chunk_split5 true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs st_LL_ccc7
    360769558413219 9461957750 115893067 20831551 113713 cert_LL_ccc7_s0 cert_LL_ccc7_s1 cert_LL_ccc7_s2 cert_LL_ccc7_s3 cert_LL_ccc7_s4 cert_LL_ccc7_sj
private def st_LL_cc1_p0 : List (List Int) := [
  [
    Int.negSucc 183533644023710, Int.ofNat 317862045167350, Int.negSucc 197112320418261, Int.ofNat 65888588491854, Int.ofNat 22179476375377, Int.negSucc 50513734170029, Int.ofNat 37738290494623, Int.negSucc 13861241977429,
    Int.negSucc 1684391724955, Int.ofNat 5649858284877, Int.negSucc 3590472154957, Int.ofNat 990859159096, Int.ofNat 177261895646, Int.negSucc 303851319272, Int.ofNat 153856572437, Int.negSucc 55289993679,
    Int.ofNat 21270340894, Int.negSucc 8314962344, Int.ofNat 1050548090, Int.ofNat 1622142789, Int.negSucc 1289659109, Int.ofNat 286833202, Int.ofNat 295577564, Int.negSucc 438467505,
    Int.ofNat 346162543, Int.negSucc 146495898, Int.negSucc 80542677, Int.ofNat 218254987, Int.negSucc 172356564, Int.ofNat 14266260, Int.ofNat 101951887, Int.negSucc 100028858,
    Int.ofNat 16939852, Int.ofNat 47225603, Int.negSucc 40631665, Int.ofNat 3738921, Int.ofNat 16012764, Int.negSucc 14592404, Int.ofNat 2577146, Int.ofNat 7872243,
    Int.negSucc 6333849, Int.negSucc 1700457, Int.ofNat 4027350, Int.negSucc 556947, Int.negSucc 1653731, Int.ofNat 780979, Int.ofNat 505091, Int.negSucc 520235,
    Int.negSucc 152642, Int.ofNat 282092, Int.ofNat 98492, Int.negSucc 120828, Int.negSucc 92612, Int.ofNat 18442, Int.ofNat 56127, Int.ofNat 22269,
    Int.negSucc 6705, Int.negSucc 11397, Int.negSucc 10564, Int.negSucc 4359, Int.ofNat 1830, Int.ofNat 2399, Int.ofNat 1781, Int.ofNat 910,
    Int.ofNat 55, Int.negSucc 118, Int.negSucc 144, Int.negSucc 95, Int.negSucc 40, Int.negSucc 18, Int.negSucc 5, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 322010328242438, Int.ofNat 581902016902126, Int.negSucc 423800985927991, Int.ofNat 236292592761378, Int.negSucc 84143701921448, Int.negSucc 1693770649216, Int.ofNat 28493245697986, Int.negSucc 23230861343069,
    Int.ofNat 10547269304276, Int.negSucc 2255976350573, Int.negSucc 540617354532, Int.ofNat 655072738626, Int.negSucc 271816449023, Int.ofNat 67083837526, Int.negSucc 2002257205, Int.negSucc 21621623148,
    Int.ofNat 25609437588, Int.negSucc 14796860981, Int.ofNat 2299989634, Int.ofNat 3152390426, Int.negSucc 2633016680, Int.ofNat 605869321, Int.ofNat 577603811, Int.negSucc 866104308,
    Int.ofNat 699127987, Int.negSucc 307837179, Int.negSucc 154481318, Int.ofNat 434534730, Int.negSucc 344685737, Int.ofNat 36292170, Int.ofNat 194611868, Int.negSucc 203044167,
    Int.ofNat 44093445, Int.ofNat 93339960, Int.negSucc 87792647, Int.ofNat 9050983, Int.ofNat 35202165, Int.negSucc 29813988, Int.ofNat 3777785, Int.ofNat 15698663,
    Int.negSucc 12080236, Int.negSucc 3168231, Int.ofNat 7806150, Int.negSucc 1310192, Int.negSucc 3208457, Int.ofNat 1686759, Int.ofNat 972810, Int.negSucc 1115073,
    Int.negSucc 288309, Int.ofNat 609707, Int.ofNat 183653, Int.negSucc 268391, Int.negSucc 171585, Int.ofNat 48322, Int.ofNat 101204, Int.ofNat 44236,
    Int.negSucc 8431, Int.negSucc 26119, Int.negSucc 21216, Int.negSucc 7202, Int.ofNat 2791, Int.ofNat 4984, Int.ofNat 3714, Int.ofNat 1637,
    Int.ofNat 189, Int.negSucc 261, Int.negSucc 290, Int.negSucc 180, Int.negSucc 84, Int.negSucc 34, Int.negSucc 11, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 188422854504984, Int.ofNat 384012595853155, Int.negSucc 388810327210782, Int.ofNat 358371224369481, Int.negSucc 277604518342428, Int.ofNat 165951328699090, Int.negSucc 62638584957857, Int.negSucc 2431454885095,
    Int.ofNat 25167265924512, Int.negSucc 21388646911229, Int.ofNat 10112513577106, Int.negSucc 2102112209399, Int.negSucc 859012080680, Int.ofNat 1011876653473, Int.negSucc 486887082638, Int.ofNat 131319623133,
    Int.negSucc 6382644809, Int.negSucc 11126002956, Int.ofNat 2779840731, Int.ofNat 2896353073, Int.negSucc 2742262128, Int.ofNat 717674172, Int.ofNat 528927456, Int.negSucc 849010663,
    Int.ofNat 715816458, Int.negSucc 341433498, Int.negSucc 132368856, Int.ofNat 428499533, Int.negSucc 350538170, Int.ofNat 53632071, Int.ofNat 178854116, Int.negSucc 207657895,
    Int.ofNat 61078408, Int.ofNat 89041470, Int.negSucc 96880526, Int.ofNat 13280826, Int.ofNat 38534093, Int.negSucc 31332619, Int.ofNat 2650717, Int.ofNat 15621053,
    Int.negSucc 11554393, Int.negSucc 2730636, Int.ofNat 7494886, Int.negSucc 1640103, Int.negSucc 3035778, Int.ofNat 1871025, Int.ofNat 886651, Int.negSucc 1213693,
    Int.negSucc 243942, Int.ofNat 666791, Int.ofNat 155494, Int.negSucc 301900, Int.negSucc 150513, Int.ofNat 62880, Int.ofNat 87474, Int.ofNat 43854,
    Int.negSucc 3296, Int.negSucc 30425, Int.negSucc 20919, Int.negSucc 5284, Int.ofNat 1800, Int.ofNat 5258, Int.ofNat 3843, Int.ofNat 1392,
    Int.ofNat 273, Int.negSucc 296, Int.negSucc 291, Int.negSucc 169, Int.negSucc 87, Int.negSucc 30, Int.negSucc 11, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 6202598639242, Int.ofNat 37147657945971, Int.negSucc 150541278954852, Int.ofNat 249987432900750, Int.negSucc 274066174303960, Int.ofNat 217097895387351, Int.negSucc 121237299315031, Int.ofNat 37313395859944,
    Int.ofNat 8345390960160, Int.negSucc 19265942160084, Int.ofNat 13145435296997, Int.negSucc 4907488994329, Int.ofNat 422537261319, Int.ofNat 719576865681, Int.negSucc 515745106461, Int.ofNat 181665482466,
    Int.negSucc 25489734406, Int.negSucc 8211577685, Int.ofNat 3430623279, Int.ofNat 2481831989, Int.negSucc 2839579550, Int.ofNat 919137264, Int.ofNat 431182682, Int.negSucc 836485419,
    Int.ofNat 738998799, Int.negSucc 381742562, Int.negSucc 94022885, Int.ofNat 416896339, Int.negSucc 366902043, Int.ofNat 75063360, Int.ofNat 169264568, Int.negSucc 210725820,
    Int.ofNat 70080645, Int.ofNat 82634959, Int.negSucc 97474198, Int.ofNat 17741730, Int.ofNat 35790632, Int.negSucc 32117201, Int.ofNat 4671923, Int.ofNat 14944325,
    Int.negSucc 12277666, Int.negSucc 2085412, Int.ofNat 7567579, Int.negSucc 1946507, Int.negSucc 2946881, Int.ofNat 1966106, Int.ofNat 806808, Int.negSucc 1231742,
    Int.negSucc 197505, Int.ofNat 669327, Int.ofNat 133594, Int.negSucc 305380, Int.negSucc 143972, Int.ofNat 67150, Int.ofNat 88712, Int.ofNat 41562,
    Int.negSucc 5650, Int.negSucc 30283, Int.negSucc 20388, Int.negSucc 4978, Int.ofNat 2136, Int.ofNat 5269, Int.ofNat 3749, Int.ofNat 1340,
    Int.ofNat 233, Int.negSucc 303, Int.negSucc 289, Int.negSucc 167, Int.negSucc 84, Int.negSucc 30, Int.negSucc 11, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 179002687124150, Int.negSucc 309180723536555, Int.ofNat 185081419735159, Int.negSucc 39834593270228, Int.negSucc 70978534911619, Int.ofNat 118131891698872, Int.negSucc 107436232829121, Int.ofNat 67242019201417,
    Int.negSucc 27030205672005, Int.ofNat 2531709583378, Int.ofNat 5776846785682, Int.negSucc 5092251347222, Int.ofNat 2263341891549, Int.negSucc 440514904426, Int.negSucc 123454033820, Int.ofNat 115357438399,
    Int.negSucc 26717519793, Int.negSucc 6390046724, Int.ofNat 4253000682, Int.ofNat 1862983640, Int.negSucc 2891899721, Int.ofNat 1196992432, Int.ofNat 270487215, Int.negSucc 813776490,
    Int.ofNat 767946669, Int.negSucc 432067434, Int.negSucc 37791380, Int.ofNat 395669135, Int.negSucc 390415321, Int.ofNat 104855900, Int.ofNat 159460807, Int.negSucc 213871491,
    Int.ofNat 77113445, Int.ofNat 73853089, Int.negSucc 93708092, Int.ofNat 23177433, Int.ofNat 29309341, Int.negSucc 32686640, Int.ofNat 8692706, Int.ofNat 13884678,
    Int.negSucc 13746345, Int.negSucc 1274907, Int.ofNat 7824881, Int.negSucc 2249455, Int.negSucc 2869772, Int.ofNat 2001917, Int.ofNat 707933, Int.negSucc 1192867,
    Int.negSucc 137844, Int.ofNat 632543, Int.ofNat 110113, Int.negSucc 287001, Int.negSucc 145140, Int.ofNat 63822, Int.ofNat 100104, Int.ofNat 38025,
    Int.negSucc 13666, Int.negSucc 26960, Int.negSucc 19502, Int.negSucc 5876, Int.ofNat 3473, Int.ofNat 5093, Int.ofNat 3461, Int.ofNat 1435,
    Int.ofNat 90, Int.negSucc 291, Int.negSucc 281, Int.negSucc 169, Int.negSucc 76, Int.negSucc 30, Int.negSucc 10, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 242406700431094, Int.negSucc 467120371718401, Int.ofNat 409601405580680, Int.negSucc 308849894416922, Int.ofNat 179512492021923, Int.negSucc 55809200570265, Int.negSucc 27694214936511, Int.ofNat 58122656186309,
    Int.negSucc 48876133168548, Int.ofNat 25231596915181, Int.negSucc 6392096030354, Int.negSucc 1825251138044, Int.ofNat 2755986726477, Int.negSucc 1383222977522, Int.ofNat 337758500212, Int.negSucc 745716027,
    Int.negSucc 17299419176, Int.negSucc 4683077485, Int.ofNat 5147724266, Int.ofNat 951280751, Int.negSucc 2860538350, Int.ofNat 1523434446, Int.ofNat 38146755, Int.negSucc 753164950,
    Int.ofNat 797797600, Int.negSucc 498448469, Int.ofNat 36240142, Int.ofNat 360028931, Int.negSucc 412305818, Int.ofNat 147028927, Int.ofNat 137720860, Int.negSucc 217898066,
    Int.ofNat 92218798, Int.ofNat 62103000, Int.negSucc 92556573, Int.ofNat 30102532, Int.ofNat 23274819, Int.negSucc 33135723, Int.ofNat 12529556, Int.ofNat 12282201,
    Int.negSucc 14978963, Int.negSucc 81149, Int.ofNat 7894406, Int.negSucc 2730052, Int.negSucc 2691327, Int.ofNat 2104926, Int.ofNat 565941, Int.negSucc 1180374,
    Int.negSucc 60658, Int.ofNat 610735, Int.ofNat 77471, Int.negSucc 279951, Int.negSucc 139791, Int.ofNat 67660, Int.ofNat 107123, Int.ofNat 32413,
    Int.negSucc 19828, Int.negSucc 24498, Int.negSucc 18777, Int.negSucc 5986, Int.ofNat 4597, Int.ofNat 4897, Int.ofNat 3228, Int.ofNat 1446,
    Int.negSucc 37, Int.negSucc 283, Int.negSucc 275, Int.negSucc 167, Int.negSucc 69, Int.negSucc 29, Int.negSucc 8, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 133938952965606, Int.negSucc 284625630214309, Int.ofNat 314974920897217, Int.negSucc 317277837528078, Int.ofNat 265175202537399, Int.negSucc 169748642468540, Int.ofNat 69208809646966, Int.ofNat 729392596755,
    Int.negSucc 28559183588492, Int.ofNat 26240844691274, Int.negSucc 13438115541332, Int.ofNat 3367137413929, Int.ofNat 698624453927, Int.negSucc 1050580013078, Int.ofNat 442147423777, Int.negSucc 69633184385,
    Int.negSucc 8613797048, Int.negSucc 2019688257, Int.ofNat 5774503831, Int.negSucc 305984038, Int.negSucc 2660932322, Int.ofNat 1860317631, Int.negSucc 269051079, Int.negSucc 627261781,
    Int.ofNat 816403520, Int.negSucc 584623896, Int.ofNat 129210360, Int.ofNat 306390491, Int.negSucc 423943549, Int.ofNat 202631879, Int.ofNat 93603421, Int.negSucc 221316350,
    Int.ofNat 123933257, Int.ofNat 45518782, Int.negSucc 100070636, Int.ofNat 39750443, Int.ofNat 21515895, Int.negSucc 34009651, Int.ofNat 14066108, Int.ofNat 10248379,
    Int.negSucc 14967249, Int.ofNat 1572263, Int.ofNat 7362780, Int.negSucc 3506516, Int.negSucc 2264734, Int.ofNat 2376474, Int.ofNat 332675, Int.negSucc 1266554,
    Int.ofNat 54558, Int.ofNat 650754, Int.ofNat 18426, Int.negSucc 310594, Int.negSucc 109818, Int.ofNat 88090, Int.ofNat 95473, Int.ofNat 26401,
    Int.negSucc 18143, Int.negSucc 27078, Int.negSucc 17973, Int.negSucc 3781, Int.ofNat 4331, Int.ofNat 4965, Int.ofNat 3197, Int.ofNat 1173,
    Int.negSucc 44, Int.negSucc 307, Int.negSucc 273, Int.negSucc 154, Int.negSucc 66, Int.negSucc 26, Int.negSucc 7, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 49670301969106, Int.ofNat 73437823018425, Int.negSucc 7901167968147, Int.negSucc 66888668952259, Int.ofNat 118008387951852, Int.negSucc 127143272716994, Int.ofNat 98824755236268, Int.negSucc 54321230684589,
    Int.ofNat 16275725413982, Int.ofNat 4011769959834, Int.negSucc 8509825165469, Int.ofNat 5520284509803, Int.negSucc 1912844624600, Int.ofNat 173093221455, Int.ofNat 148137626250, Int.negSucc 50206033613,
    Int.negSucc 7374133897, Int.ofNat 1924761244, Int.ofNat 5433420202, Int.negSucc 1794673862, Int.negSucc 2128549079, Int.ofNat 2155888797, Int.negSucc 648656109, Int.negSucc 430382148,
    Int.ofNat 798232288, Int.negSucc 671925006, Int.ofNat 242836535, Int.ofNat 231402906, Int.negSucc 422692560, Int.ofNat 258702617, Int.ofNat 36490315, Int.negSucc 212208282,
    Int.ofNat 156630557, Int.ofNat 19690685, Int.negSucc 103666720, Int.ofNat 52274321, Int.ofNat 17074628, Int.negSucc 34792265, Int.ofNat 16299931, Int.ofNat 7707792,
    Int.negSucc 14794590, Int.ofNat 3467626, Int.ofNat 6573164, Int.negSucc 4331700, Int.negSucc 1684458, Int.ofNat 2636984, Int.ofNat 29465, Int.negSucc 1338150,
    Int.ofNat 201246, Int.ofNat 683881, Int.negSucc 57554, Int.negSucc 339904, Int.negSucc 69889, Int.ofNat 108797, Int.ofNat 79333, Int.ofNat 20810,
    Int.negSucc 15788, Int.negSucc 30613, Int.negSucc 16562, Int.negSucc 1141, Int.ofNat 3741, Int.ofNat 5128, Int.ofNat 3149, Int.ofNat 822,
    Int.negSucc 16, Int.negSucc 343, Int.negSucc 267, Int.negSucc 136, Int.negSucc 65, Int.negSucc 21, Int.negSucc 7, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_cc1_p1 : List (List Int) := [
  [
    Int.negSucc 138090292162348, Int.ofNat 264368239498610, Int.negSucc 225871809001901, Int.ofNat 158765009571293, Int.negSucc 74423251281590, Int.negSucc 2212713234220, Int.ofNat 47569210633178, Int.negSucc 55367160068714,
    Int.ofNat 38424896891909, Int.negSucc 16356615185698, Int.ofNat 1990561078393, Int.ofNat 2793603821831, Int.negSucc 2322180698320, Int.ofNat 877799095125, Int.negSucc 139690705412, Int.negSucc 4242836451,
    Int.negSucc 7809908314, Int.ofNat 5615740132, Int.ofNat 3665116536, Int.negSucc 3048957060, Int.negSucc 1147268685, Int.ofNat 2284830714, Int.negSucc 1091739620, Int.negSucc 156019149,
    Int.ofNat 727244517, Int.negSucc 738684376, Int.ofNat 373019838, Int.ofNat 129345163, Int.negSucc 407742376, Int.ofNat 311462373, Int.negSucc 23764634, Int.negSucc 190575231,
    Int.ofNat 178794302, Int.negSucc 11348352, Int.negSucc 96161998, Int.ofNat 63903683, Int.ofNat 6800419, Int.negSucc 33665788, Int.ofNat 20379013, Int.ofNat 4237098,
    Int.negSucc 14882801, Int.ofNat 5499002, Int.ofNat 5702471, Int.negSucc 5020398, Int.negSucc 1029436, Int.ofNat 2748101, Int.negSucc 308733, Int.negSucc 1307906,
    Int.ofNat 361386, Int.ofNat 656804, Int.negSucc 135702, Int.negSucc 337632, Int.negSucc 35549, Int.ofNat 117950, Int.ofNat 71707, Int.ofNat 14906,
    Int.negSucc 18798, Int.negSucc 30871, Int.negSucc 14464, Int.ofNat 171, Int.ofNat 3977, Int.ofNat 5130, Int.ofNat 2884, Int.ofNat 621,
    Int.negSucc 65, Int.negSucc 363, Int.negSucc 254, Int.negSucc 124, Int.negSucc 60, Int.negSucc 17, Int.negSucc 7, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 99012799359602, Int.ofNat 203070429130949, Int.negSucc 208458189839640, Int.ofNat 194404440794462, Int.negSucc 150389202296551, Int.ofNat 86170902285387, Int.negSucc 25037626587672, Int.negSucc 13296122580314,
    Int.ofNat 24613186500404, Int.negSucc 18568196871758, Int.ofNat 8262078727221, Int.negSucc 1493663998085, Int.negSucc 726041390402, Int.ofNat 633545184510, Int.negSucc 187810518261, Int.ofNat 13006499010,
    Int.negSucc 3422538311, Int.ofNat 6999712077, Int.ofNat 900561266, Int.negSucc 3526494072, Int.ofNat 151890831, Int.ofNat 2078258572, Int.negSucc 1527120807, Int.ofNat 214738859,
    Int.ofNat 579229781, Int.negSucc 766404020, Int.ofNat 509955654, Int.negSucc 4983185, Int.negSucc 367490795, Int.ofNat 355658948, Int.negSucc 89573411, Int.negSucc 152462429,
    Int.ofNat 188805491, Int.negSucc 48318848, Int.negSucc 76398146, Int.ofNat 74413644, Int.negSucc 9493883, Int.negSucc 30658492, Int.ofNat 26189825, Int.ofNat 87621,
    Int.negSucc 15161103, Int.ofNat 7426999, Int.ofNat 4746809, Int.negSucc 5425204, Int.negSucc 317826, Int.ofNat 2634721, Int.negSucc 665193, Int.negSucc 1138880,
    Int.ofNat 523549, Int.ofNat 550456, Int.negSucc 208141, Int.negSucc 294466, Int.negSucc 12315, Int.ofNat 112746, Int.ofNat 75776, Int.ofNat 7912,
    Int.negSucc 28099, Int.negSucc 26586, Int.negSucc 11959, Int.negSucc 175, Int.ofNat 5322, Int.ofNat 4828, Int.ofNat 2388, Int.ofNat 622,
    Int.negSucc 218, Int.negSucc 348, Int.negSucc 233, Int.negSucc 119, Int.negSucc 47, Int.negSucc 17, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5893299511464, Int.negSucc 209177798819, Int.negSucc 29404458969338, Int.ofNat 63421944129423, Int.negSucc 85395339438580, Int.ofNat 84733853286990, Int.negSucc 63101982080322, Int.ofNat 32822891202470,
    Int.negSucc 7949112399935, Int.negSucc 4508940650450, Int.ofNat 6407294653393, Int.negSucc 3751441210438, Int.ofNat 1192500714413, Int.negSucc 115245709428, Int.negSucc 41885650636, Int.negSucc 1138822491,
    Int.ofNat 4935231898, Int.ofNat 4964646275, Int.negSucc 1757598069, Int.negSucc 2908943684, Int.ofNat 1416393855, Int.ofNat 1429744802, Int.negSucc 1820159934, Int.ofNat 673696708,
    Int.ofNat 334796585, Int.negSucc 737591312, Int.ofNat 632771724, Int.negSucc 169551835, Int.negSucc 289165055, Int.ofNat 389845352, Int.negSucc 165717315, Int.negSucc 104576496,
    Int.ofNat 193448873, Int.negSucc 83082323, Int.negSucc 53132379, Int.ofNat 78873093, Int.negSucc 24839130, Int.negSucc 23716046, Int.ofNat 29869020, Int.negSucc 5504713,
    Int.negSucc 14034289, Int.ofNat 9623975, Int.ofNat 3221702, Int.negSucc 5795470, Int.ofNat 532677, Int.ofNat 2473032, Int.negSucc 1021307, Int.negSucc 950386,
    Int.ofNat 665792, Int.ofNat 442848, Int.negSucc 271903, Int.negSucc 257787, Int.ofNat 13572, Int.ofNat 114746, Int.ofNat 73470, Int.negSucc 2503,
    Int.negSucc 33494, Int.negSucc 22482, Int.negSucc 10127, Int.ofNat 316, Int.ofNat 6359, Int.ofNat 4359, Int.ofNat 1992, Int.ofNat 558,
    Int.negSucc 354, Int.negSucc 324, Int.negSucc 217, Int.negSucc 112, Int.negSucc 37, Int.negSucc 15, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 74056570299829, Int.negSucc 142005972153526, Int.ofNat 121074788933297, Int.negSucc 82677468453443, Int.ofNat 33009317190700, Int.ofNat 12179197560118, Int.negSucc 37559501739979, Int.ofNat 39171135014012,
    Int.negSucc 25741727459283, Int.ofNat 10273872932797, Int.negSucc 839391584718, Int.negSucc 1965719524023, Int.ofNat 1450180021195, Int.negSucc 504299940073, Int.ofNat 86207789923, Int.negSucc 15166795935,
    Int.ofNat 9985770331, Int.ofNat 592264866, Int.negSucc 2845595296, Int.negSucc 1416577006, Int.ofNat 2145771549, Int.ofNat 400035129, Int.negSucc 1788012905, Int.ofNat 1159749439,
    Int.negSucc 31753544, Int.negSucc 628024329, Int.ofNat 717741677, Int.negSucc 351286520, Int.negSucc 157121975, Int.ofNat 395154316, Int.negSucc 256737224, Int.negSucc 35770329,
    Int.ofNat 195516779, Int.negSucc 121470072, Int.negSucc 29753540, Int.ofNat 81072029, Int.negSucc 36480540, Int.negSucc 15362532, Int.ofNat 29862157, Int.negSucc 11161864,
    Int.negSucc 10819084, Int.ofNat 11518918, Int.ofNat 867426, Int.negSucc 5970542, Int.ofNat 1619288, Int.ofNat 2253184, Int.negSucc 1419680, Int.negSucc 766231,
    Int.ofNat 813204, Int.ofNat 353818, Int.negSucc 346413, Int.negSucc 236353, Int.ofNat 57963, Int.ofNat 123586, Int.ofNat 54747, Int.negSucc 11948,
    Int.negSucc 31787, Int.negSucc 22007, Int.negSucc 8206, Int.ofNat 2500, Int.ofNat 6139, Int.ofNat 4031, Int.ofNat 1774, Int.ofNat 282,
    Int.negSucc 379, Int.negSucc 317, Int.negSucc 202, Int.negSucc 94, Int.negSucc 32, Int.negSucc 13, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 55748732942569, Int.negSucc 113975163539439, Int.ofNat 116408208118040, Int.negSucc 108463067769175, Int.ofNat 84276775107567, Int.negSucc 48616323138054, Int.ofNat 14030180775695, Int.ofNat 8147944226369,
    Int.negSucc 14912523652778, Int.ofNat 11416520685019, Int.negSucc 5259795846786, Int.ofNat 1152664671014, Int.ofNat 245062194714, Int.negSucc 268455211082, Int.ofNat 75424978303, Int.negSucc 10230147712,
    Int.ofNat 7943945244, Int.negSucc 3004361428, Int.negSucc 1989673889, Int.ofNat 56806994, Int.ofNat 2077891648, Int.negSucc 677968815, Int.negSucc 1310876974, Int.ofNat 1499452434,
    Int.negSucc 506791461, Int.negSucc 392066305, Int.ofNat 732123286, Int.negSucc 523852825, Int.ofNat 19603112, Int.ofNat 346962960, Int.negSucc 332661041, Int.ofNat 56263409,
    Int.ofNat 172288124, Int.negSucc 156465806, Int.ofNat 4132053, Int.ofNat 75675944, Int.negSucc 48071815, Int.negSucc 3693028, Int.ofNat 27527711, Int.negSucc 17058855,
    Int.negSucc 6194163, Int.ofNat 12875630, Int.negSucc 1941917, Int.negSucc 5752262, Int.ofNat 2756220, Int.ofNat 1864525, Int.negSucc 1777971, Int.negSucc 528138,
    Int.ofNat 929432, Int.ofNat 250459, Int.negSucc 412594, Int.negSucc 211347, Int.ofNat 108272, Int.ofNat 131144, Int.ofNat 27742, Int.negSucc 19887,
    Int.negSucc 26461, Int.negSucc 23146, Int.negSucc 5925, Int.ofNat 5337, Int.ofNat 5143, Int.ofNat 3823, Int.ofNat 1609, Int.negSucc 96,
    Int.negSucc 321, Int.negSucc 326, Int.negSucc 187, Int.negSucc 72, Int.negSucc 31, Int.negSucc 8, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6094627484973, Int.ofNat 6650794030090, Int.ofNat 8509933183837, Int.negSucc 28272233523319, Int.ofNat 44260457413300, Int.negSucc 48625199440743, Int.ofNat 39536482417650, Int.negSucc 22758348158302,
    Int.ofNat 7163197505182, Int.ofNat 1609474602429, Int.negSucc 3655559406069, Int.ofNat 2403111974914, Int.negSucc 893389984235, Int.ofNat 181986532435, Int.negSucc 22145861208, Int.ofNat 7575166115,
    Int.ofNat 1748347223, Int.negSucc 4134364655, Int.negSucc 189806466, Int.ofNat 829883457, Int.ofNat 1416904575, Int.negSucc 1435141304, Int.negSucc 480105831, Int.ofNat 1511619421,
    Int.negSucc 987849395, Int.negSucc 9730195, Int.ofNat 634270603, Int.negSucc 657294010, Int.ofNat 226244445, Int.ofNat 236413027, Int.negSucc 372680953, Int.ofNat 163412977,
    Int.ofNat 116272719, Int.negSucc 181776157, Int.ofNat 48792034, Int.ofNat 62379596, Int.negSucc 59316082, Int.ofNat 9151717, Int.ofNat 23335301, Int.negSucc 21316512,
    Int.negSucc 771804, Int.ofNat 12656874, Int.negSucc 4838507, Int.negSucc 4672186, Int.ofNat 3804318, Int.ofNat 1101766, Int.negSucc 2066626, Int.negSucc 132108,
    Int.ofNat 1014237, Int.ofNat 67520, Int.negSucc 466765, Int.negSucc 139397, Int.ofNat 151249, Int.ofNat 115196, Int.ofNat 8196, Int.negSucc 22610,
    Int.negSucc 26459, Int.negSucc 21741, Int.negSucc 2286, Int.ofNat 6365, Int.ofNat 4651, Int.ofNat 3607, Int.ofNat 1196, Int.negSucc 301,
    Int.negSucc 303, Int.negSucc 324, Int.negSucc 160, Int.negSucc 58, Int.negSucc 28, Int.negSucc 5, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 40835966163686, Int.ofNat 79159331917849, Int.negSucc 69457629307049, Int.ofNat 49533891960334, Int.negSucc 21671912807398, Int.negSucc 5242707893513, Int.ofNat 21491811445453, Int.negSucc 23668836403805,
    Int.ofNat 16282770903775, Int.negSucc 7050602424975, Int.ofNat 1120118498649, Int.ofNat 858678293475, Int.negSucc 751302457719, Int.ofNat 285695335626, Int.negSucc 64546031459, Int.ofNat 16028754606,
    Int.negSucc 3821464177, Int.negSucc 2792837485, Int.ofNat 1455464348, Int.ofNat 683105921, Int.ofNat 547004352, Int.negSucc 1640162478, Int.ofNat 470629852, Int.ofNat 1095020975,
    Int.negSucc 1309026494, Int.ofNat 482950450, Int.ofNat 381844623, Int.negSucc 702365957, Int.ofNat 431326104, Int.ofNat 59682386, Int.negSucc 345412772, Int.ofNat 266181638,
    Int.ofNat 16417437, Int.negSucc 181341121, Int.ofNat 105408812, Int.ofNat 34086247, Int.negSucc 70444750, Int.ofNat 25258419, Int.ofNat 18328012, Int.negSucc 24403796,
    Int.ofNat 4312378, Int.ofNat 10983671, Int.negSucc 7062695, Int.negSucc 2778805, Int.ofNat 4363761, Int.negSucc 18074, Int.negSucc 2093251, Int.ofNat 419686,
    Int.ofNat 971509, Int.negSucc 194928, Int.negSucc 456953, Int.negSucc 24593, Int.ofNat 160325, Int.ofNat 83375, Int.ofNat 5249, Int.negSucc 26866,
    Int.negSucc 31697, Int.negSucc 14873, Int.ofNat 906, Int.ofNat 5443, Int.ofNat 5281, Int.ofNat 3021, Int.ofNat 612, Int.negSucc 258,
    Int.negSucc 384, Int.negSucc 288, Int.negSucc 128, Int.negSucc 52, Int.negSucc 18, Int.negSucc 4, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 28710857909307, Int.ofNat 59106541143819, Int.negSucc 61595125655985, Int.ofNat 59302213606126, Int.negSucc 48355726519860, Int.ofNat 30206336390807, Int.negSucc 11061310474644, Int.negSucc 2451435230800,
    Int.ofNat 7645180774338, Int.negSucc 6594422506027, Int.ofNat 3405734918855, Int.negSucc 1002269305973, Int.ofNat 47306287135, Int.ofNat 83691164922, Int.negSucc 30746034417, Int.ofNat 9014942314,
    Int.negSucc 5540211018, Int.ofNat 104583658, Int.ofNat 1839494083, Int.negSucc 114925567, Int.negSucc 23900835, Int.negSucc 1291729811, Int.ofNat 1180181052, Int.ofNat 320545578,
    Int.negSucc 1273396415, Int.ofNat 950603677, Int.negSucc 33133545, Int.negSucc 609237335, Int.ofNat 593928839, Int.negSucc 148803038, Int.negSucc 253089384, Int.ofNat 322557357,
    Int.negSucc 94352029, Int.negSucc 138032128, Int.ofNat 144178236, Int.negSucc 10202110, Int.negSucc 65740735, Int.ofNat 42318945, Int.ofNat 6667915, Int.negSucc 25268431,
    Int.ofNat 10684735, Int.ofNat 7936038, Int.negSucc 8963038, Int.negSucc 465660, Int.ofNat 4493110, Int.negSucc 1165374, Int.negSucc 1868159, Int.ofNat 921316,
    Int.ofNat 810144, Int.negSucc 422253, Int.negSucc 399240, Int.ofNat 76442, Int.ofNat 157369, Int.ofNat 55159, Int.negSucc 378, Int.negSucc 31958,
    Int.negSucc 32970, Int.negSucc 7937, Int.ofNat 2975, Int.ofNat 4820, Int.ofNat 5719, Int.ofNat 2234, Int.ofNat 157, Int.negSucc 205,
    Int.negSucc 463, Int.negSucc 232, Int.negSucc 102, Int.negSucc 48, Int.negSucc 9, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LL_cc1_p2 : List (List Int) := [
  [
    Int.ofNat 10451440747110, Int.negSucc 17934958816758, Int.ofNat 8797092015390, Int.ofNat 5480129659354, Int.negSucc 20262413440030, Int.ofNat 28845181478470, Int.negSucc 27419038354871, Int.ofNat 18240401089574,
    Int.negSucc 7519066824064, Int.ofNat 390561139518, Int.ofNat 2041985499730, Int.negSucc 1688273616204, Int.ofNat 752261718242, Int.negSucc 209785972177, Int.ofNat 41621683562, Int.negSucc 6709317201,
    Int.negSucc 2714665412, Int.ofNat 2390008453, Int.ofNat 666145557, Int.negSucc 678232068, Int.negSucc 82169888, Int.negSucc 732244857, Int.ofNat 1415397029, Int.negSucc 528759670,
    Int.negSucc 814787610, Int.ofNat 1193651562, Int.negSucc 541940845, Int.negSucc 325073240, Int.ofNat 661885939, Int.negSucc 377149990, Int.negSucc 97241086, Int.ofNat 329882355,
    Int.negSucc 199535017, Int.negSucc 64566516, Int.ofNat 157751522, Int.negSucc 57789274, Int.negSucc 45988970, Int.ofNat 53861880, Int.negSucc 9024294, Int.negSucc 21924288,
    Int.ofNat 16639435, Int.ofNat 3282416, Int.negSucc 9837320, Int.ofNat 2122609, Int.ofNat 3985514, Int.negSucc 2212684, Int.negSucc 1347259, Int.ofNat 1303159,
    Int.ofNat 521908, Int.negSucc 578972, Int.negSucc 291289, Int.ofNat 145865, Int.ofNat 143967, Int.ofNat 37302, Int.negSucc 13250, Int.negSucc 37507,
    Int.negSucc 26929, Int.negSucc 3501, Int.ofNat 3732, Int.ofNat 5604, Int.ofNat 5161, Int.ofNat 1459, Int.negSucc 10, Int.negSucc 313,
    Int.negSucc 448, Int.negSucc 183, Int.negSucc 88, Int.negSucc 36, Int.negSucc 6, Int.negSucc 4, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24597767767445, Int.negSucc 48526699982348, Int.ofNat 44897265205466, Int.negSucc 35491521323929, Int.ofNat 20269222567946, Int.negSucc 3563405539989, Int.negSucc 8571652807508, Int.ofNat 12771637638324,
    Int.negSucc 10369348207673, Int.ofNat 5508167972987, Int.negSucc 1698269465728, Int.ofNat 11589657203, Int.ofNat 271456382326, Int.negSucc 135827319606, Int.ofNat 36382562969, Int.negSucc 8458023769,
    Int.ofNat 312337038, Int.ofNat 2539668731, Int.negSucc 916273625, Int.negSucc 394647831, Int.ofNat 28985975, Int.negSucc 255274343, Int.ofNat 1199080566, Int.negSucc 1148987917,
    Int.negSucc 47150429, Int.ofNat 1040806642, Int.negSucc 965900369, Int.ofNat 135913445, Int.ofNat 543931929, Int.negSucc 554701699, Int.ofNat 121473915, Int.ofNat 251403338,
    Int.negSucc 273521320, Int.ofNat 42222232, Int.ofNat 130903246, Int.negSucc 102807795, Int.negSucc 7115838, Int.ofNat 56437246, Int.negSucc 28751449, Int.negSucc 13808514,
    Int.ofNat 21780334, Int.negSucc 2523248, Int.negSucc 9600624, Int.ofNat 4517688, Int.ofNat 2917440, Int.negSucc 2883189, Int.negSucc 622045, Int.ofNat 1429178,
    Int.ofNat 171185, Int.negSucc 606100, Int.negSucc 171654, Int.ofNat 165985, Int.ofNat 140080, Int.ofNat 27437, Int.negSucc 40117, Int.negSucc 36998,
    Int.negSucc 13986, Int.negSucc 4310, Int.ofNat 4733, Int.ofNat 7589, Int.ofNat 3215, Int.ofNat 1067, Int.ofNat 1, Int.negSucc 586,
    Int.negSucc 308, Int.negSucc 167, Int.negSucc 76, Int.negSucc 18, Int.negSucc 8, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11822936995551, Int.negSucc 24895892180288, Int.ofNat 27602473379571, Int.negSucc 29167918017595, Int.ofNat 26978131956150, Int.negSucc 20306922450083, Int.ofNat 11142576935087, Int.negSucc 2947070901970,
    Int.negSucc 1756756068370, Int.ofNat 2837223043614, Int.negSucc 1941231125635, Int.ofNat 804082384516, Int.negSucc 186725259958, Int.ofNat 11956065448, Int.ofNat 4268512883, Int.negSucc 2481350716,
    Int.ofNat 1178075594, Int.ofNat 1411075431, Int.negSucc 1701347245, Int.ofNat 394306633, Int.negSucc 66944268, Int.ofNat 85483854, Int.ofNat 697465630, Int.negSucc 1321546750,
    Int.ofNat 735283919, Int.ofNat 477237109, Int.negSucc 1089363826, Int.ofNat 646785660, Int.ofNat 213520482, Int.negSucc 611915532, Int.ofNat 357419887, Int.ofNat 104407530,
    Int.negSucc 297205016, Int.ofNat 142163078, Int.ofNat 75649586, Int.negSucc 120078034, Int.ofNat 32969847, Int.ofNat 40750573, Int.negSucc 41239303, Int.ofNat 1299753,
    Int.ofNat 21395584, Int.negSucc 9920050, Int.negSucc 6880134, Int.ofNat 6965133, Int.ofNat 1076504, Int.negSucc 3422099, Int.ofNat 259649, Int.ofNat 1500455,
    Int.negSucc 196868, Int.negSucc 642958, Int.negSucc 39004, Int.ofNat 219965, Int.ofNat 113442, Int.negSucc 9785, Int.negSucc 46659, Int.negSucc 28086,
    Int.negSucc 10952, Int.negSucc 2198, Int.ofNat 7270, Int.ofNat 6837, Int.ofNat 2087, Int.ofNat 857, Int.negSucc 267, Int.negSucc 628,
    Int.negSucc 213, Int.negSucc 157, Int.negSucc 53, Int.negSucc 9, Int.negSucc 9, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 10100738986128, Int.ofNat 18606692091555, Int.negSucc 13179573086750, Int.ofNat 3582887442514, Int.ofNat 7737971501856, Int.negSucc 15992568834605, Int.ofNat 17599760695051, Int.negSucc 13102426034845,
    Int.ofNat 6380222360885, Int.negSucc 1271298342602, Int.negSucc 887020668122, Int.ofNat 1006474449391, Int.negSucc 512135517247, Int.ofNat 161081730386, Int.negSucc 34623810487, Int.ofNat 5294986565,
    Int.ofNat 564658500, Int.ofNat 124481855, Int.negSucc 1559570742, Int.ofNat 1111365679, Int.negSucc 409772482, Int.ofNat 359610551, Int.ofNat 102669704, Int.negSucc 1028389503,
    Int.ofNat 1222967289, Int.negSucc 319076603, Int.negSucc 766829959, Int.ofNat 990378187, Int.negSucc 301782609, Int.negSucc 441331958, Int.ofNat 553280565, Int.negSucc 135477903,
    Int.negSucc 248269666, Int.ofNat 240770509, Int.negSucc 7094676, Int.negSucc 118911007, Int.ofNat 69732506, Int.ofNat 17125651, Int.negSucc 44401285, Int.ofNat 16288899,
    Int.ofNat 15097639, Int.negSucc 15275231, Int.negSucc 1716048, Int.ofNat 7943487, Int.negSucc 1525164, Int.negSucc 3254239, Int.ofNat 1342514, Int.ofNat 1286981,
    Int.negSucc 634645, Int.negSucc 573553, Int.ofNat 139909, Int.ofNat 237747, Int.ofNat 54963, Int.negSucc 36419, Int.negSucc 39266, Int.negSucc 23367,
    Int.negSucc 9779, Int.ofNat 2912, Int.ofNat 8253, Int.ofNat 4953, Int.ofNat 1848, Int.ofNat 421, Int.negSucc 581, Int.negSucc 470,
    Int.negSucc 205, Int.negSucc 125, Int.negSucc 29, Int.negSucc 10, Int.negSucc 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.negSucc 18168773076553, Int.ofNat 36367073302161, Int.negSucc 35018511220569, Int.ofNat 29565571217687, Int.negSucc 19188104958661, Int.ofNat 6597771314082, Int.ofNat 3588548558039, Int.negSucc 8219950624563,
    Int.ofNat 7590975688601, Int.negSucc 4484221626065, Int.ofNat 1657372103546, Int.negSucc 225141378186, Int.negSucc 130001985135, Int.ofNat 89426091765, Int.negSucc 26729703065, Int.ofNat 5416482451,
    Int.negSucc 26221558, Int.negSucc 851301515, Int.negSucc 590332878, Int.ofNat 1306408613, Int.negSucc 849686332, Int.ofNat 610464524, Int.negSucc 429500446, Int.negSucc 381862157,
    Int.ofNat 1183905430, Int.negSucc 1001840224, Int.negSucc 55333757, Int.ofNat 912674946, Int.negSucc 771811285, Int.negSucc 18025795, Int.ofNat 541947382, Int.negSucc 388855779,
    Int.negSucc 72476221, Int.ofNat 272993784, Int.negSucc 117769014, Int.negSucc 72864259, Int.ofNat 96328501, Int.negSucc 19755517, Int.negSucc 36301675, Int.ofNat 30638930,
    Int.ofNat 3930167, Int.negSucc 17778319, Int.ofNat 4513069, Int.ofNat 7147553, Int.negSucc 4006137, Int.negSucc 2331104, Int.ofNat 2182810, Int.ofNat 804980,
    Int.negSucc 940846, Int.negSucc 418373, Int.ofNat 281801, Int.ofNat 235733, Int.negSucc 8809, Int.negSucc 64074, Int.negSucc 20682, Int.negSucc 17427,
    Int.negSucc 12590, Int.ofNat 9848, Int.ofNat 8497, Int.ofNat 1980, Int.ofNat 2368, Int.negSucc 171, Int.negSucc 873, Int.negSucc 183,
    Int.negSucc 266, Int.negSucc 70, Int.negSucc 12, Int.negSucc 15, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3
],
  [
    Int.ofNat 1247423333347, Int.negSucc 1219373422365, Int.negSucc 2898932189498, Int.ofNat 9544620998088, Int.negSucc 16184984135804, Int.ofNat 19047815055942, Int.negSucc 16261811047015, Int.ofNat 9635603567666,
    Int.negSucc 3026953523268, Int.negSucc 816045158707, Int.ofNat 1741588748012, Int.negSucc 1197018625600, Int.ofNat 507936840019, Int.negSucc 145762325188, Int.ofNat 30311869328, Int.negSucc 4749303231,
    Int.ofNat 700287627, Int.negSucc 1067058622, Int.ofNat 616512670, Int.ofNat 629665011, Int.negSucc 1009192376, Int.ofNat 842980015, Int.negSucc 778014509, Int.ofNat 324862484,
    Int.ofNat 633683939, Int.negSucc 1216472285, Int.ofNat 725427573, Int.ofNat 375859507, Int.negSucc 935350356, Int.ofNat 497340380, Int.ofNat 275221946, Int.negSucc 532201715,
    Int.ofNat 175704800, Int.ofNat 208794958, Int.negSucc 208460121, Int.ofNat 3714328, Int.ofNat 95032419, Int.negSucc 52419628, Int.negSucc 15277789, Int.ofNat 34923399,
    Int.negSucc 10194629, Int.negSucc 13884264, Int.ofNat 10508844, Int.ofNat 3530464, Int.negSucc 5939303, Int.negSucc 363090, Int.ofNat 2744077, Int.negSucc 73621,
    Int.negSucc 1166342, Int.negSucc 71157, Int.ofNat 418740, Int.ofNat 123156, Int.negSucc 73241, Int.negSucc 37711, Int.negSucc 15071, Int.negSucc 24710,
    Int.negSucc 1455, Int.ofNat 13050, Int.ofNat 4500, Int.ofNat 2339, Int.ofNat 1889, Int.negSucc 959, Int.negSucc 608, Int.negSucc 155,
    Int.negSucc 254, Int.negSucc 17, Int.negSucc 14, Int.negSucc 12, Int.ofNat 4, Int.negSucc 5, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 7178581425579, Int.negSucc 14016915646309, Int.ofNat 12563552996461, Int.negSucc 9236550465375, Int.ofNat 4066694751646, Int.ofNat 1539425671296, Int.negSucc 5504497869756, Int.ofNat 6572451118530,
    Int.negSucc 5178663195860, Int.ofNat 2889306629499, Int.negSucc 1090621999947, Int.ofNat 219124149217, Int.ofNat 17008863768, Int.negSucc 26026956673, Int.ofNat 9351516499, Int.negSucc 2895211611,
    Int.ofNat 932407126, Int.negSucc 954418013, Int.ofNat 1235606108, Int.negSucc 466466772, Int.negSucc 468762661, Int.ofNat 816837154, Int.negSucc 955683276, Int.ofNat 867777462,
    Int.negSucc 160992133, Int.negSucc 833146374, Int.ofNat 1169392227, Int.negSucc 436362220, Int.negSucc 596544817, Int.ofNat 860728600, Int.negSucc 236252216, Int.negSucc 437764116,
    Int.ofNat 439730994, Int.ofNat 15906076, Int.negSucc 254255295, Int.ofNat 112258140, Int.ofNat 68142930, Int.negSucc 80881603, Int.ofNat 9180553, Int.ofNat 31284936,
    Int.negSucc 20032154, Int.negSucc 5744699, Int.ofNat 12387648, Int.negSucc 1659957, Int.negSucc 5520209, Int.ofNat 2111163, Int.ofNat 2193191, Int.negSucc 1144164,
    Int.negSucc 894834, Int.ofNat 372586, Int.ofNat 334871, Int.negSucc 27440, Int.negSucc 45277, Int.negSucc 16766, Int.negSucc 39556, Int.negSucc 12916,
    Int.ofNat 13094, Int.ofNat 5651, Int.ofNat 3755, Int.ofNat 4019, Int.negSucc 474, Int.negSucc 823, Int.negSucc 225, Int.negSucc 392,
    Int.negSucc 80, Int.negSucc 18, Int.negSucc 22, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 10502088897644, Int.negSucc 21038776846054, Int.ofNat 20243024302745, Int.negSucc 16997736253637, Int.ofNat 11003804888722, Int.negSucc 4055359516081, Int.negSucc 1240667295653, Int.ofNat 3430443404029,
    Int.negSucc 2998669119083, Int.ofNat 1530112252971, Int.negSucc 349165061715, Int.negSucc 134461301646, Int.ofNat 163020968738, Int.negSucc 74338638352, Int.ofNat 19960681799, Int.negSucc 4043371132,
    Int.ofNat 917411603, Int.negSucc 598899497, Int.ofNat 1198886706, Int.negSucc 1214204020, Int.ofNat 464409899, Int.ofNat 228032170, Int.negSucc 715766211, Int.ofNat 1060850402,
    Int.negSucc 881408788, Int.ofNat 2236057, Int.ofNat 950065494, Int.negSucc 1033455482, Int.ofNat 163292024, Int.ofNat 698489815, Int.negSucc 691440168, Int.negSucc 76718,
    Int.ofNat 471473886, Int.negSucc 272670072, Int.negSucc 131419607, Int.ofNat 207023301, Int.negSucc 28673990, Int.negSucc 83953949, Int.ofNat 50148419, Int.ofNat 15880219,
    Int.negSucc 29728242, Int.ofNat 4706060, Int.ofNat 11981886, Int.negSucc 6091071, Int.negSucc 3729960, Int.ofNat 3582969, Int.ofNat 1061058, Int.negSucc 1599346,
    Int.negSucc 423216, Int.ofNat 527088, Int.ofNat 217769, Int.negSucc 67414, Int.negSucc 49420, Int.negSucc 25385, Int.negSucc 27663, Int.negSucc 2035,
    Int.ofNat 11965, Int.ofNat 4941, Int.ofNat 3999, Int.ofNat 2524, Int.negSucc 1164, Int.negSucc 559, Int.negSucc 251, Int.negSucc 351,
    Int.ofNat 4, Int.negSucc 34, Int.negSucc 11, Int.ofNat 5, Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 3, Int.ofNat 0
]
]

private def st_LL_cc1_p3 : List (List Int) := [
  [
    Int.negSucc 2349668694665, Int.ofNat 3628373011027, Int.negSucc 46270273800, Int.negSucc 5957457060270, Int.ofNat 12178549555364, Int.negSucc 15143921389979, Int.ofNat 13064508985897, Int.negSucc 7520529187224,
    Int.ofNat 1961501530469, Int.ofNat 1177745037829, Int.negSucc 1792765325833, Int.ofNat 1179676126607, Int.negSucc 498468770664, Int.ofNat 144563442012, Int.negSucc 30179041855, Int.ofNat 4684858443,
    Int.negSucc 305861724, Int.negSucc 55001590, Int.ofNat 533150531, Int.negSucc 1208981397, Int.ofNat 1124535092, Int.negSucc 549848199, Int.negSucc 44807071, Int.ofNat 677072557,
    Int.negSucc 1105741471, Int.ofNat 822089396, Int.ofNat 174320711, Int.negSucc 1010385482, Int.ofNat 829340699, Int.ofNat 104821684, Int.negSucc 728664387, Int.ofNat 452410866,
    Int.ofNat 205974626, Int.negSucc 402603421, Int.ofNat 87101824, Int.ofNat 172810489, Int.negSucc 121237895, Int.negSucc 27962229, Int.ofNat 68704686, Int.negSucc 16982880,
    Int.negSucc 25220167, Int.ofNat 17721644, Int.ofNat 5763195, Int.negSucc 9922002, Int.negSucc 147813, Int.ofNat 4454678, Int.negSucc 526550, Int.negSucc 1817820,
    Int.ofNat 178595, Int.ofNat 648655, Int.ofNat 37125, Int.negSucc 134237, Int.negSucc 17675, Int.negSucc 15959, Int.negSucc 30368, Int.ofNat 7965,
    Int.ofNat 14037, Int.ofNat 1613, Int.ofNat 3985, Int.ofNat 1571, Int.negSucc 1770, Int.negSucc 256, Int.negSucc 259, Int.negSucc 282,
    Int.ofNat 47, Int.negSucc 39, Int.negSucc 3, Int.ofNat 4, Int.negSucc 5, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 12461985534865, Int.ofNat 24767431116659, Int.negSucc 23156260221460, Int.ofNat 18054405280646, Int.negSucc 9232612028952, Int.negSucc 604134067984, Int.ofNat 7561140529019, Int.negSucc 9500958823588,
    Int.ofNat 7363285106971, Int.negSucc 3868564323464, Int.ofNat 1237232600370, Int.negSucc 70272341258, Int.negSucc 155255316775, Int.ofNat 88248472221, Int.negSucc 26840834611, Int.ofNat 6436882882,
    Int.negSucc 1549760417, Int.ofNat 537406311, Int.negSucc 306930314, Int.negSucc 456220860, Int.ofNat 1121660744, Int.negSucc 1086650491, Int.ofNat 675146434, Int.negSucc 67691136,
    Int.negSucc 695446655, Int.ofNat 1157987574, Int.negSucc 743119147, Int.negSucc 346571834, Int.ofNat 1046143397, Int.negSucc 643636860, Int.negSucc 326239896, Int.ofNat 723270848,
    Int.negSucc 226203274, Int.negSucc 342198249, Int.ofNat 299478030, Int.ofNat 52391061, Int.negSucc 170393978, Int.ofNat 43197811, Int.ofNat 58952207, Int.negSucc 41888076,
    Int.negSucc 9247370, Int.ofNat 21848635, Int.negSucc 3764156, Int.negSucc 8566925, Int.ofNat 4115434, Int.ofNat 2884264, Int.negSucc 2225370, Int.negSucc 965108,
    Int.ofNat 815159, Int.ofNat 306600, Int.negSucc 145109, Int.negSucc 12383, Int.negSucc 23042, Int.negSucc 64153, Int.ofNat 11623, Int.ofNat 19665,
    Int.negSucc 5441, Int.ofNat 8206, Int.ofNat 5261, Int.negSucc 3481, Int.ofNat 152, Int.negSucc 191, Int.negSucc 713, Int.ofNat 154,
    Int.negSucc 72, Int.negSucc 20, Int.ofNat 16, Int.negSucc 9, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.ofNat 2148177992187, Int.negSucc 3384362267830, Int.ofNat 95132876254, Int.ofNat 5832783772789, Int.negSucc 12337071248142, Int.ofNat 15739534932908, Int.negSucc 13920047047418, Int.ofNat 8308641210790,
    Int.negSucc 2464692413939, Int.negSucc 968864198554, Int.ofNat 1762358792048, Int.negSucc 1210085283510, Int.ofNat 527604711964, Int.negSucc 157721277719, Int.ofNat 32740114133, Int.negSucc 3740629181,
    Int.negSucc 1036384138, Int.ofNat 1153357103, Int.negSucc 972796315, Int.ofNat 596957966, Int.ofNat 255953228, Int.negSucc 945785216, Int.ofNat 1109370697, Int.negSucc 843772149,
    Int.ofNat 191075174, Int.ofNat 694495759, Int.negSucc 1183844863, Int.ofNat 682719715, Int.ofNat 430714679, Int.negSucc 1023350447, Int.ofNat 492167267, Int.ofNat 450288629,
    Int.negSucc 646110381, Int.ofNat 53312829, Int.ofNat 369755082, Int.negSucc 188953678, Int.negSucc 118231993, Int.ofNat 135104565, Int.ofNat 8092649, Int.negSucc 62131913,
    Int.ofNat 15895180, Int.ofNat 20908786, Int.negSucc 12361021, Int.negSucc 5065967, Int.ofNat 6136706, Int.ofNat 769664, Int.negSucc 2442987, Int.negSucc 122879,
    Int.ofNat 737021, Int.ofNat 127151, Int.negSucc 64194, Int.negSucc 68310, Int.negSucc 74152, Int.ofNat 7178, Int.ofNat 22103, Int.negSucc 8962,
    Int.ofNat 6718, Int.ofNat 11497, Int.negSucc 3053, Int.negSucc 1447, Int.ofNat 918, Int.negSucc 1180, Int.negSucc 160, Int.ofNat 174,
    Int.negSucc 158, Int.ofNat 43, Int.negSucc 1, Int.negSucc 12, Int.ofNat 5, Int.negSucc 5, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 2655706637535, Int.negSucc 5386064952085, Int.ofNat 5488627539988, Int.negSucc 5192773290897, Int.ofNat 3911670663793, Int.negSucc 1509581064113, Int.negSucc 1241449882038, Int.ofNat 3112780263216,
    Int.negSucc 3434103934506, Int.ofNat 2563902001069, Int.negSucc 1390010851837, Int.ofNat 550300887047, Int.negSucc 155787224392, Int.ofNat 30028142278, Int.negSucc 2950666204, Int.negSucc 413058036,
    Int.negSucc 216866980, Int.ofNat 809974308, Int.negSucc 1083974877, Int.ofNat 1216595579, Int.negSucc 854454096, Int.ofNat 66222832, Int.ofNat 676281157, Int.negSucc 1060662112,
    Int.ofNat 965225712, Int.negSucc 311847972, Int.negSucc 642195271, Int.ofNat 1109706515, Int.negSucc 583976880, Int.negSucc 438263849, Int.ofNat 890250594, Int.negSucc 325695158,
    Int.negSucc 454877790, Int.ofNat 484763294, Int.ofNat 45165138, Int.negSucc 305171570, Int.ofNat 98813262, Int.ofNat 122699907, Int.negSucc 89861724, Int.negSucc 31415670,
    Int.ofNat 49199135, Int.ofNat 2098564, Int.negSucc 21058273, Int.ofNat 2918306, Int.ofNat 7844909, Int.negSucc 1941144, Int.negSucc 2790957, Int.ofNat 622802,
    Int.ofNat 978180, Int.ofNat 3829, Int.negSucc 280345, Int.negSucc 87143, Int.ofNat 53784, Int.ofNat 9611, Int.negSucc 27670, Int.ofNat 13434,
    Int.ofNat 18258, Int.negSucc 4707, Int.negSucc 1275, Int.ofNat 1967, Int.negSucc 1899, Int.negSucc 376, Int.ofNat 319, Int.negSucc 252,
    Int.ofNat 46, Int.ofNat 12, Int.negSucc 21, Int.ofNat 8, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3
],
  [
    Int.ofNat 4982718582127, Int.negSucc 9777127172226, Int.ofNat 8772800389784, Int.negSucc 6331679311874, Int.ofNat 2810159088204, Int.ofNat 385495934093, Int.negSucc 1957137683636, Int.ofNat 1767788149943,
    Int.negSucc 724721933991, Int.negSucc 160994318759, Int.ofNat 478182488920, Int.negSucc 385822615234, Int.ofNat 192632362817, Int.negSucc 65659150744, Int.ofNat 16189457259, Int.negSucc 3666602872,
    Int.ofNat 1082703412, Int.negSucc 279240833, Int.negSucc 255618598, Int.ofNat 867341840, Int.negSucc 1205920116, Int.ofNat 983564334, Int.negSucc 340528754, Int.negSucc 418515439,
    Int.ofNat 965939834, Int.negSucc 991458072, Int.ofNat 316024207, Int.ofNat 627700797, Int.negSucc 972278708, Int.ofNat 391385904, Int.ofNat 481023877, Int.negSucc 686823846,
    Int.ofNat 102396908, Int.ofNat 409780524, Int.negSucc 276322987, Int.negSucc 111313434, Int.ofNat 201651087, Int.negSucc 19942250, Int.negSucc 97099910, Int.ofNat 40668935,
    Int.ofNat 35760486, Int.negSucc 27398718, Int.negSucc 10636684, Int.ofNat 13626580, Int.ofNat 2738893, Int.negSucc 5734466, Int.negSucc 816244, Int.ofNat 2063193,
    Int.ofNat 360073, Int.negSucc 565929, Int.negSucc 111950, Int.ofNat 105371, Int.negSucc 17652, Int.negSucc 33561, Int.ofNat 17871, Int.ofNat 16057,
    Int.ofNat 431, Int.negSucc 695, Int.ofNat 707, Int.negSucc 779, Int.negSucc 1087, Int.ofNat 127, Int.negSucc 8, Int.negSucc 125,
    Int.ofNat 65, Int.negSucc 21, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 3023512130585, Int.negSucc 6507626166356, Int.ofNat 7704256949973, Int.negSucc 8949738920352, Int.ofNat 9117152590024, Int.negSucc 7396385761807, Int.ofNat 4154552085785, Int.negSucc 820357589647,
    Int.negSucc 1242042459375, Int.ofNat 1708269013336, Int.negSucc 1216646075255, Int.ofNat 576930381430, Int.negSucc 187278684493, Int.ofNat 40488474590, Int.negSucc 5081373558, Int.negSucc 806566227,
    Int.ofNat 1404530681, Int.negSucc 1078355974, Int.ofNat 762657428, Int.negSucc 193616060, Int.negSucc 611204224, Int.ofNat 1120336072, Int.negSucc 1088593390, Int.ofNat 565146511,
    Int.ofNat 242771434, Int.negSucc 967479454, Int.ofNat 1054805712, Int.negSucc 270009506, Int.negSucc 718116508, Int.ofNat 924865420, Int.negSucc 180880184, Int.negSucc 595948709,
    Int.ofNat 514412789, Int.ofNat 110230478, Int.negSucc 368120887, Int.ofNat 102712100, Int.ofNat 153066763, Int.negSucc 111896486, Int.negSucc 35059126, Int.ofNat 65731038,
    Int.negSucc 3065478, Int.negSucc 29556438, Int.ofNat 8017333, Int.ofNat 11393601, Int.negSucc 5023324, Int.negSucc 4016627, Int.ofNat 2103174, Int.ofNat 1270601,
    Int.negSucc 586391, Int.negSucc 253162, Int.ofNat 97787, Int.negSucc 33443, Int.negSucc 19677, Int.ofNat 23717, Int.negSucc 966, Int.ofNat 7076,
    Int.ofNat 7828, Int.negSucc 4580, Int.negSucc 372, Int.ofNat 511, Int.negSucc 1399, Int.ofNat 265, Int.ofNat 75, Int.negSucc 166,
    Int.ofNat 84, Int.negSucc 25, Int.negSucc 3, Int.ofNat 4, Int.negSucc 5, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 11583489612127, Int.ofNat 22486807640434, Int.negSucc 19118687043642, Int.ofNat 11198229856523, Int.ofNat 66800205731, Int.negSucc 10024321413920, Int.ofNat 14208759941009, Int.negSucc 12003416278803,
    Int.ofNat 6596124861915, Int.negSucc 1835788104088, Int.negSucc 499493895614, Int.ofNat 877021969194, Int.negSucc 516717396688, Int.ofNat 186462431032, Int.negSucc 45270713034, Int.ofNat 7559035250,
    Int.negSucc 36561345, Int.negSucc 1106176411, Int.ofNat 1194240220, Int.negSucc 1218091769, Int.ofNat 712805394, Int.ofNat 210398386, Int.negSucc 975189235, Int.ofNat 1241971603,
    Int.negSucc 915759133, Int.ofNat 22142982, Int.ofNat 993156217, Int.negSucc 1237628559, Int.ofNat 357780061, Int.ofNat 803837411, Int.negSucc 991618171, Int.ofNat 72631525,
    Int.ofNat 690195065, Int.negSucc 419714657, Int.negSucc 230532086, Int.ofNat 336092074, Int.negSucc 2566973, Int.negSucc 168508200, Int.ofNat 52332257, Int.ofNat 63105502,
    Int.negSucc 38122189, Int.negSucc 18812111, Int.ofNat 18896774, Int.ofNat 4699297, Int.negSucc 7597715, Int.negSucc 1245231, Int.ofNat 2467128, Int.ofNat 545110,
    Int.negSucc 509811, Int.negSucc 278535, Int.ofNat 3179, Int.ofNat 117539, Int.negSucc 3203, Int.negSucc 61174, Int.ofNat 34445, Int.ofNat 26706,
    Int.negSucc 20559, Int.ofNat 1257, Int.ofNat 5445, Int.negSucc 4938, Int.ofNat 491, Int.ofNat 814, Int.negSucc 697, Int.ofNat 227,
    Int.negSucc 1, Int.negSucc 44, Int.ofNat 24, Int.negSucc 10, Int.negSucc 0, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 2169255226883, Int.ofNat 5341940028559, Int.negSucc 8558429332245, Int.ofNat 13463516837751, Int.negSucc 17455676574363, Int.ofNat 17252322836129, Int.negSucc 12047575463846, Int.ofNat 4595459433538,
    Int.ofNat 1203858298815, Int.negSucc 3450353962475, Int.ofNat 2960179385227, Int.negSucc 1607328449149, Int.ofNat 605255203556, Int.negSucc 159825794724, Int.ofNat 28659625226, Int.negSucc 2020818341,
    Int.negSucc 1084482648, Int.ofNat 325450856, Int.ofNat 351704610, Int.negSucc 965137203, Int.ofNat 1448087287, Int.negSucc 1276630620, Int.ofNat 466099730, Int.ofNat 507075308,
    Int.negSucc 1226805937, Int.ofNat 1323350320, Int.negSucc 489433362, Int.negSucc 807596946, Int.ofNat 1400503455, Int.negSucc 617124395, Int.negSucc 736957730, Int.ofNat 1060609515,
    Int.negSucc 101652231, Int.negSucc 682861744, Int.ofNat 384852782, Int.ofNat 246040822, Int.negSucc 302298787, Int.negSucc 34030717, Int.ofNat 158855700, Int.negSucc 19471020,
    Int.negSucc 67545238, Int.ofNat 17974049, Int.ofNat 25727320, Int.negSucc 8826117, Int.negSucc 9478942, Int.ofNat 3074889, Int.ofNat 3512088, Int.negSucc 659300,
    Int.negSucc 1260114, Int.ofNat 37422, Int.ofNat 439792, Int.negSucc 29382, Int.negSucc 185553, Int.ofNat 56677, Int.ofNat 76747, Int.negSucc 40216,
    Int.negSucc 11379, Int.ofNat 19556, Int.negSucc 7057, Int.negSucc 3962, Int.ofNat 3960, Int.negSucc 1295, Int.negSucc 324, Int.ofNat 529,
    Int.negSucc 271, Int.ofNat 60, Int.ofNat 11, Int.negSucc 20, Int.ofNat 9, Int.negSucc 5, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LL_cc1_p4 : List (List Int) := [
  [
    Int.ofNat 11635256021495, Int.negSucc 22810836666448, Int.ofNat 20110796300528, Int.negSucc 13079192314141, Int.ofNat 2253503252927, Int.ofNat 8344042478436, Int.negSucc 14099246329919, Int.ofNat 13472492069568,
    Int.negSucc 8782057948045, Int.ofNat 3758242258039, Int.negSucc 692576608361, Int.negSucc 335172294460, Int.ofNat 335860751729, Int.negSucc 142359928034, Int.ofNat 37076005922, Int.negSucc 5908209782,
    Int.negSucc 757056798, Int.ofNat 1551846243, Int.negSucc 1158947956, Int.ofNat 684039317, Int.ofNat 127823553, Int.negSucc 1053935484, Int.ofNat 1457854764, Int.negSucc 1120144469,
    Int.ofNat 281446159, Int.ofNat 786840107, Int.negSucc 1449999927, Int.ofNat 996003618, Int.ofNat 345266333, Int.negSucc 1333771471, Int.ofNat 861862513, Int.ofNat 492294490,
    Int.negSucc 980437093, Int.ofNat 191397854, Int.ofNat 544724374, Int.negSucc 347320672, Int.negSucc 183542766, Int.ofNat 246081132, Int.ofNat 30703048, Int.negSucc 126445087,
    Int.ofNat 5521775, Int.ofNat 55334457, Int.negSucc 6249259, Int.negSucc 22400635, Int.ofNat 2501295, Int.ofNat 8646007, Int.negSucc 543872, Int.negSucc 3140192,
    Int.ofNat 92786, Int.ofNat 1101568, Int.negSucc 121123, Int.negSucc 422270, Int.ofNat 123337, Int.ofNat 154234, Int.negSucc 81013, Int.negSucc 26586,
    Int.ofNat 40899, Int.negSucc 10128, Int.negSucc 10150, Int.ofNat 7663, Int.negSucc 1485, Int.negSucc 1249, Int.ofNat 1092, Int.negSucc 380,
    Int.ofNat 3, Int.ofNat 67, Int.negSucc 45, Int.ofNat 12, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 239829982289, Int.negSucc 1463252188950, Int.ofNat 4856203857451, Int.negSucc 10566277228696, Int.ofNat 16080756273348, Int.negSucc 17626756075294, Int.ofNat 13658840760727, Int.negSucc 6515264322095,
    Int.ofNat 266746704506, Int.ofNat 2674132687438, Int.negSucc 2704418606587, Int.ofNat 1585897334419, Int.negSucc 632878525002, Int.ofNat 176577019200, Int.negSucc 33892754454, Int.ofNat 3446570210,
    Int.ofNat 356666149, Int.ofNat 307028158, Int.negSucc 905861733, Int.ofNat 1233940136, Int.negSucc 1297363392, Int.ofNat 799185409, Int.ofNat 149656404, Int.negSucc 964998055,
    Int.ofNat 1291548598, Int.negSucc 955504162, Int.negSucc 79744984, Int.ofNat 1128947901, Int.negSucc 1242166633, Int.ofNat 179818960, Int.ofNat 1018042459, Int.negSucc 933838318,
    Int.negSucc 195714206, Int.ofNat 776100263, Int.negSucc 255757767, Int.negSucc 368030764, Int.ofNat 289679582, Int.ofNat 111978902, Int.negSucc 181080350, Int.negSucc 19676426,
    Int.ofNat 87823708, Int.ofNat 310907, Int.negSucc 37324840, Int.ofNat 639841, Int.ofNat 14657553, Int.ofNat 34644, Int.negSucc 5362103, Int.negSucc 14438,
    Int.ofNat 1880841, Int.negSucc 141241, Int.negSucc 693250, Int.ofNat 137938, Int.ofNat 252530, Int.negSucc 88390, Int.negSucc 67981, Int.ofNat 54906,
    Int.ofNat 5524, Int.negSucc 23655, Int.ofNat 7572, Int.ofNat 3638, Int.negSucc 4403, Int.ofNat 1444, Int.ofNat 329, Int.negSucc 582,
    Int.ofNat 298, Int.negSucc 72, Int.negSucc 14, Int.ofNat 21, Int.negSucc 13, Int.ofNat 3, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 7543966814008, Int.ofNat 14935152554060, Int.negSucc 13633840253197, Int.ofNat 9698009689185, Int.negSucc 3042910399707, Int.negSucc 4159205391088, Int.ofNat 8861376691027, Int.negSucc 9489560094743,
    Int.ofNat 6969242869771, Int.negSucc 3606552317173, Int.ofNat 1192154249620, Int.negSucc 126642260927, Int.negSucc 101077531843, Int.ofNat 63415994101, Int.negSucc 18703451781, Int.ofNat 2919042394,
    Int.ofNat 825972578, Int.negSucc 1165830419, Int.ofNat 684057491, Int.negSucc 155825245, Int.negSucc 476336739, Int.ofNat 1059186277, Int.negSucc 1140825697, Int.ofNat 630747243,
    Int.ofNat 130098811, Int.negSucc 882035322, Int.ofNat 1136143713, Int.negSucc 523037228, Int.negSucc 549551707, Int.ofNat 1121173349, Int.negSucc 510247762, Int.negSucc 586095723,
    Int.ofNat 786389501, Int.negSucc 36924596, Int.negSucc 500473166, Int.ofNat 256037632, Int.ofNat 193907712, Int.negSucc 210824740, Int.negSucc 46181726, Int.ofNat 115009498,
    Int.ofNat 4628422, Int.negSucc 50925889, Int.ofNat 837240, Int.ofNat 20007162, Int.negSucc 347910, Int.negSucc 7283865, Int.ofNat 213694, Int.ofNat 2581927,
    Int.negSucc 274035, Int.negSucc 956788, Int.ofNat 198103, Int.ofNat 347074, Int.negSucc 114916, Int.negSucc 102072, Int.ofNat 72254, Int.ofNat 17319,
    Int.negSucc 34541, Int.ofNat 6596, Int.ofNat 7817, Int.negSucc 6150, Int.ofNat 1028, Int.ofNat 1059, Int.negSucc 882, Int.ofNat 286,
    Int.ofNat 5, Int.negSucc 61, Int.ofNat 34, Int.negSucc 14, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 107690681188, Int.ofNat 410488977778, Int.negSucc 2618198068537, Int.ofNat 6436228604694, Int.negSucc 10275264192812, Int.ofNat 11616585065641, Int.negSucc 9308991321387, Int.ofNat 4755901108057,
    Int.negSucc 604188861725, Int.negSucc 1478750749479, Int.ofNat 1645949592377, Int.negSucc 999448059431, Int.ofNat 407729313489, Int.negSucc 115822791013, Int.ofNat 22712753652, Int.negSucc 2564913720,
    Int.ofNat 24991181, Int.negSucc 432727775, Int.ofNat 777365358, Int.negSucc 876049528, Int.ofNat 765130497, Int.negSucc 332580827, Int.negSucc 330802637, Int.ofNat 788569258,
    Int.negSucc 851428137, Int.ofNat 480341161, Int.ofNat 264048163, Int.negSucc 853095164, Int.ofNat 758914863, Int.ofNat 36770018, Int.negSucc 777584921, Int.ofNat 579742359,
    Int.ofNat 225445082, Int.negSucc 549056032, Int.ofNat 147339645, Int.ofNat 274815375, Int.negSucc 207069630, Int.negSucc 82427495, Int.ofNat 134471107, Int.ofNat 10737485,
    Int.negSucc 62879867, Int.ofNat 2885979, Int.ofNat 23954060, Int.negSucc 2246647, Int.negSucc 7981722, Int.ofNat 1001222, Int.ofNat 2557467, Int.negSucc 468067,
    Int.negSucc 892202, Int.ofNat 179898, Int.ofNat 324972, Int.negSucc 59821, Int.negSucc 116654, Int.ofNat 39967, Int.ofNat 45756, Int.negSucc 30286,
    Int.negSucc 10889, Int.ofNat 15500, Int.negSucc 3580, Int.negSucc 3559, Int.ofNat 3163, Int.negSucc 827, Int.negSucc 374, Int.ofNat 457,
    Int.negSucc 218, Int.ofNat 42, Int.ofNat 12, Int.negSucc 20, Int.ofNat 7, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 3, Int.negSucc 1
],
  [
    Int.ofNat 3609318333983, Int.negSucc 7184546191119, Int.ofNat 6665112676130, Int.negSucc 4878044418250, Int.ofNat 1652338682151, Int.ofNat 2046716849493, Int.negSucc 4661834114113, Int.ofNat 5224477357653,
    Int.negSucc 4037072934533, Int.ofNat 2245894204535, Int.negSucc 857586649903, Int.ofNat 178833119366, Int.ofNat 12570323231, Int.negSucc 22471662901, Int.ofNat 7649340578, Int.negSucc 1158184282,
    Int.negSucc 521941369, Int.ofNat 609035787, Int.negSucc 282474060, Int.negSucc 59596378, Int.ofNat 398291546, Int.negSucc 667615633, Int.ofNat 622708802, Int.negSucc 247687278,
    Int.negSucc 203949597, Int.ofNat 589817492, Int.negSucc 632207322, Int.ofNat 195203871, Int.ofNat 412604994, Int.negSucc 664951762, Int.ofNat 232396714, Int.ofNat 402548791,
    Int.negSucc 458256684, Int.negSucc 415790, Int.ofNat 304452149, Int.negSucc 163616023, Int.negSucc 108508966, Int.ofNat 139513340, Int.ofNat 11715953, Int.negSucc 71889077,
    Int.ofNat 10926213, Int.ofNat 26728725, Int.negSucc 8578826, Int.negSucc 7459549, Int.ofNat 3978096, Int.ofNat 1628699, Int.negSucc 1442916, Int.negSucc 363192,
    Int.ofNat 370198, Int.ofNat 117571, Int.negSucc 48477, Int.negSucc 63433, Int.ofNat 11776, Int.ofNat 46929, Int.negSucc 18112, Int.negSucc 19771,
    Int.ofNat 14852, Int.ofNat 314, Int.negSucc 5554, Int.ofNat 2900, Int.ofNat 6, Int.negSucc 802, Int.ofNat 477, Int.negSucc 109,
    Int.negSucc 37, Int.ofNat 41, Int.negSucc 21, Int.ofNat 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 293708778697, Int.negSucc 878987104588, Int.ofNat 1878676374429, Int.negSucc 3545836933451, Int.ofNat 5126134106696, Int.negSucc 5503570540350, Int.ofNat 4235060245365, Int.negSucc 2034290517111,
    Int.ofNat 123495985238, Int.ofNat 779098885476, Int.negSucc 799102831481, Int.ofNat 469614812846, Int.negSucc 187173358500, Int.ofNat 52069271973, Int.negSucc 10020321346, Int.ofNat 1130679156,
    Int.negSucc 85485714, Int.ofNat 293172849, Int.negSucc 433925472, Int.ofNat 439220454, Int.negSucc 333557399, Int.ofNat 87711603, Int.ofNat 249641238, Int.negSucc 437250145,
    Int.ofNat 413405285, Int.negSucc 179182928, Int.negSucc 211035299, Int.ofNat 462694333, Int.negSucc 356572423, Int.negSucc 74674615, Int.ofNat 429938521, Int.negSucc 283034023,
    Int.negSucc 137694905, Int.ofNat 290949588, Int.negSucc 87386894, Int.negSucc 138482519, Int.ofNat 126994658, Int.ofNat 24442004, Int.negSucc 78541985, Int.ofNat 14644742,
    Int.ofNat 30664834, Int.negSucc 15507222, Int.negSucc 7136202, Int.ofNat 8291826, Int.ofNat 145301, Int.negSucc 3102980, Int.ofNat 707972, Int.ofNat 721965,
    Int.negSucc 384746, Int.negSucc 7319, Int.ofNat 100895, Int.negSucc 71777, Int.ofNat 24385, Int.ofNat 29020, Int.negSucc 35354, Int.ofNat 2778,
    Int.ofNat 13357, Int.negSucc 8572, Int.negSucc 103, Int.ofNat 2991, Int.negSucc 1799, Int.ofNat 249, Int.ofNat 333, Int.negSucc 290,
    Int.ofNat 115, Int.negSucc 17, Int.negSucc 14, Int.ofNat 10, Int.negSucc 7, Int.ofNat 0, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 1343678326926, Int.ofNat 2658433131214, Int.negSucc 2390906091504, Int.ofNat 1558666197177, Int.negSucc 128114525477, Int.negSucc 1433494482681, Int.ofNat 2438084555707, Int.negSucc 2508515433440,
    Int.ofNat 1843256739444, Int.negSucc 980694192028, Int.ofNat 352633251622, Int.negSucc 62189406812, Int.negSucc 12005446279, Int.ofNat 11511584303, Int.negSucc 3617966888, Int.ofNat 515236078,
    Int.ofNat 230785159, Int.negSucc 236285768, Int.ofNat 79671845, Int.ofNat 78468288, Int.negSucc 214692578, Int.ofNat 310874670, Int.negSucc 256188890, Int.ofNat 63031841,
    Int.ofNat 136322769, Int.negSucc 291574450, Int.ofNat 272113609, Int.negSucc 47317957, Int.negSucc 221341778, Int.ofNat 309260837, Int.negSucc 84842987, Int.negSucc 203123227,
    Int.ofNat 214200830, Int.negSucc 6137962, Int.negSucc 140968373, Int.ofNat 97026632, Int.ofNat 34291170, Int.negSucc 79150330, Int.ofNat 17923124, Int.ofNat 35259399,
    Int.negSucc 24303420, Int.negSucc 7948300, Int.ofNat 15040221, Int.negSucc 1172710, Int.negSucc 6337930, Int.ofNat 2051771, Int.ofNat 1769421, Int.negSucc 1139044,
    Int.negSucc 200648, Int.ofNat 401691, Int.negSucc 90031, Int.negSucc 63097, Int.ofNat 64444, Int.negSucc 19650, Int.negSucc 15843, Int.ofNat 15601,
    Int.negSucc 3100, Int.negSucc 3692, Int.ofNat 3053, Int.negSucc 610, Int.negSucc 517, Int.ofNat 464, Int.negSucc 151, Int.negSucc 19,
    Int.ofNat 42, Int.negSucc 25, Int.ofNat 5, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 517010823432, Int.ofNat 1136336058506, Int.negSucc 1442049272183, Int.ofNat 1852996222336, Int.negSucc 2085599114210, Int.ofNat 1845245171594, Int.negSucc 1129916513668, Int.ofNat 283240802854,
    Int.ofNat 294873403495, Int.negSucc 459598629357, Int.ofNat 348082722841, Int.negSucc 175824540636, Int.ofNat 62277709849, Int.negSucc 15439834521, Int.ofNat 2608068887, Int.negSucc 224598508,
    Int.ofNat 43168845, Int.negSucc 139803694, Int.ofNat 178283378, Int.negSucc 165715863, Int.ofNat 109649289, Int.negSucc 3883812, Int.negSucc 129690528, Int.ofNat 183931412,
    Int.negSucc 156256350, Int.ofNat 46710458, Int.ofNat 115248555, Int.negSucc 198384002, Int.ofNat 135017250, Int.ofNat 51798329, Int.negSucc 190046824, Int.ofNat 115414698,
    Int.ofNat 58511043, Int.negSucc 126576113, Int.ofNat 53169670, Int.ofNat 51058008, Int.negSucc 70075593, Int.ofNat 8446842, Int.ofNat 39107942, Int.negSucc 25681642,
    Int.negSucc 10859044, Int.ofNat 19556451, Int.negSucc 1073691, Int.negSucc 9458998, Int.ofNat 2963210, Int.ofNat 3047985, Int.negSucc 1885968, Int.negSucc 510719,
    Int.ofNat 767050, Int.negSucc 88177, Int.negSucc 189019, Int.ofNat 109683, Int.ofNat 8097, Int.negSucc 44640, Int.ofNat 18013, Int.ofNat 6402,
    Int.negSucc 9682, Int.ofNat 3084, Int.ofNat 1423, Int.negSucc 1817, Int.ofNat 698, Int.ofNat 62, Int.negSucc 228, Int.ofNat 136,
    Int.negSucc 43, Int.negSucc 1, Int.ofNat 6, Int.negSucc 8, Int.ofNat 1, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1
]
]

private def st_LL_cc1_p5 : List (List Int) := [
  [
    Int.ofNat 374984145804, Int.negSucc 711674662877, Int.ofNat 522881765910, Int.negSucc 77090290174, Int.negSucc 560621806646, Int.ofNat 1118088101005, Int.negSucc 1316227593640, Int.ofNat 1100146810904,
    Int.negSucc 663984304525, Int.ofNat 266700538264, Int.negSucc 43660025050, Int.negSucc 25048912300, Int.ofNat 22754718593, Int.negSucc 9154601658, Int.ofNat 2257592880, Int.negSucc 301462585,
    Int.negSucc 73247860, Int.ofNat 66072422, Int.negSucc 9630409, Int.negSucc 45392315, Int.ofNat 86750784, Int.negSucc 113121729, Int.ofNat 79306124, Int.negSucc 2377491,
    Int.negSucc 65681635, Int.ofNat 115978414, Int.negSucc 93178990, Int.ofNat 866029, Int.ofNat 96397342, Int.negSucc 119687570, Int.ofNat 24579134, Int.ofNat 82482205,
    Int.negSucc 86108908, Int.ofNat 12049849, Int.ofNat 53809339, Int.negSucc 53169083, Int.negSucc 794155, Int.ofNat 39702285, Int.negSucc 24380729, Int.negSucc 14511827,
    Int.ofNat 23133916, Int.ofNat 388433, Int.negSucc 12980720, Int.ofNat 3147833, Int.ofNat 4940096, Int.negSucc 2426224, Int.negSucc 1214494, Int.ofNat 1131553,
    Int.ofNat 98994, Int.negSucc 358606, Int.ofNat 83124, Int.ofNat 75339, Int.negSucc 54081, Int.negSucc 4371, Int.ofNat 18166, Int.negSucc 6235,
    Int.negSucc 2960, Int.ofNat 3375, Int.negSucc 825, Int.negSucc 563, Int.ofNat 560, Int.negSucc 184, Int.negSucc 34, Int.ofNat 66,
    Int.negSucc 37, Int.ofNat 9, Int.negSucc 1, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.ofNat 448879287352, Int.negSucc 921856218644, Int.ofNat 953796284167, Int.negSucc 896068066951, Int.ofNat 666089559737, Int.negSucc 283024183267, Int.negSucc 114778229473, Int.ofNat 363803916706,
    Int.negSucc 399574565219, Int.ofNat 288320193836, Int.negSucc 147640451716, Int.ofNat 52740918501, Int.negSucc 11936233811, Int.ofNat 1154790310, Int.ofNat 198727999, Int.negSucc 111758409,
    Int.negSucc 7511052, Int.ofNat 51441617, Int.negSucc 54705088, Int.ofNat 46107988, Int.negSucc 24826816, Int.negSucc 11683620, Int.ofNat 53642880, Int.negSucc 60704181,
    Int.ofNat 46180040, Int.negSucc 4089584, Int.negSucc 51358322, Int.ofNat 70965459, Int.negSucc 42064648, Int.negSucc 27031309, Int.ofNat 71423627, Int.negSucc 41620719,
    Int.negSucc 17722627, Int.ofNat 48821222, Int.negSucc 30680480, Int.negSucc 13482044, Int.ofNat 34731800, Int.negSucc 15151020, Int.negSucc 16949767, Int.ofNat 20890358,
    Int.ofNat 2757655, Int.negSucc 13828426, Int.ofNat 2299572, Int.ofNat 5997501, Int.negSucc 2375685, Int.negSucc 1769685, Int.ofNat 1253479, Int.ofNat 302573,
    Int.negSucc 452618, Int.ofNat 28894, Int.ofNat 126508, Int.negSucc 49473, Int.negSucc 26155, Int.ofNat 25103, Int.negSucc 1236, Int.negSucc 7939,
    Int.ofNat 4283, Int.ofNat 303, Int.negSucc 1506, Int.ofNat 802, Int.negSucc 79, Int.negSucc 162, Int.ofNat 123, Int.negSucc 47,
    Int.ofNat 3, Int.ofNat 3, Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 43371859158, Int.ofNat 52528293375, Int.ofNat 78453849216, Int.negSucc 326992061374, Int.ofNat 609859182377, Int.negSucc 764208652912, Int.ofNat 687591175722, Int.negSucc 433998015708,
    Int.ofNat 159376498882, Int.ofNat 12742740184, Int.negSucc 64276448607, Int.ofNat 49100799582, Int.negSucc 22452654571, Int.ofNat 6899906444, Int.negSucc 1456493298, Int.ofNat 184339072,
    Int.ofNat 14765014, Int.negSucc 9486051, Int.negSucc 4920998, Int.ofNat 18895495, Int.negSucc 27239661, Int.ofNat 32227312, Int.negSucc 15723590, Int.negSucc 8580120,
    Int.ofNat 26121976, Int.negSucc 39148188, Int.ofNat 24715144, Int.ofNat 7112621, Int.negSucc 37063032, Int.ofNat 40508552, Int.negSucc 5148778, Int.negSucc 28329242,
    Int.ofNat 32195239, Int.negSucc 10885888, Int.negSucc 18053247, Int.ofNat 26424202, Int.negSucc 7057870, Int.negSucc 17460274, Int.ofNat 17469974, Int.ofNat 5033329,
    Int.negSucc 13859504, Int.ofNat 960708, Int.ofNat 6873133, Int.negSucc 1907658, Int.negSucc 2426343, Int.ofNat 1158700, Int.ofNat 648795, Int.negSucc 472789,
    Int.negSucc 126072, Int.ofNat 172619, Int.ofNat 6563, Int.negSucc 64362, Int.ofNat 14931, Int.ofNat 18558, Int.negSucc 12650, Int.negSucc 1054,
    Int.ofNat 4825, Int.negSucc 2134, Int.negSucc 357, Int.ofNat 843, Int.negSucc 408, Int.ofNat 21, Int.ofNat 88, Int.negSucc 67,
    Int.ofNat 22, Int.negSucc 3, Int.negSucc 4, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 282048691055, Int.ofNat 563719981411, Int.negSucc 525161256191, Int.ofNat 379424468804, Int.negSucc 113469791155, Int.negSucc 187570289125, Int.ofNat 392881745339, Int.negSucc 427046366719,
    Int.ofNat 321567965179, Int.negSucc 173279069413, Int.ofNat 62454914207, Int.negSucc 10529656583, Int.negSucc 2694282434, Int.ofNat 2373529158, Int.negSucc 774164970, Int.ofNat 158670796,
    Int.negSucc 5600241, Int.negSucc 14582061, Int.ofNat 10827287, Int.negSucc 7322069, Int.ofNat 1493009, Int.ofNat 8897422, Int.negSucc 18895063, Int.ofNat 15049818,
    Int.negSucc 9835320, Int.negSucc 4631668, Int.ofNat 20467258, Int.negSucc 22129326, Int.ofNat 10776666, Int.ofNat 12575944, Int.negSucc 24025814, Int.ofNat 14525255,
    Int.ofNat 2825775, Int.negSucc 18121982, Int.ofNat 16181653, Int.ofNat 1476105, Int.negSucc 15348935, Int.ofNat 11022770, Int.ofNat 6209787, Int.negSucc 11235141,
    Int.negSucc 247890, Int.ofNat 6168290, Int.negSucc 1211385, Int.negSucc 2328210, Int.ofNat 787342, Int.ofNat 717843, Int.negSucc 299079, Int.negSucc 218857,
    Int.ofNat 120804, Int.ofNat 68171, Int.negSucc 65789, Int.negSucc 10146, Int.ofNat 29642, Int.negSucc 8099, Int.negSucc 7106, Int.ofNat 6144,
    Int.negSucc 794, Int.negSucc 1464, Int.ofNat 1028, Int.negSucc 186, Int.negSucc 159, Int.ofNat 136, Int.negSucc 50, Int.negSucc 1,
    Int.ofNat 7, Int.negSucc 6, Int.ofNat 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2
],
  [
    Int.negSucc 52496120961, Int.ofNat 128259903343, Int.negSucc 206139113433, Int.ofNat 330985136995, Int.negSucc 439526741762, Int.ofNat 445384403899, Int.negSucc 321826022539, Int.ofNat 134543346091,
    Int.ofNat 16815266831, Int.negSucc 80123068725, Int.ofNat 72560681315, Int.negSucc 40544707408, Int.ofNat 15653120102, Int.negSucc 4253546760, Int.ofNat 811441267, Int.negSucc 94546412,
    Int.negSucc 752500, Int.negSucc 3075967, Int.ofNat 4217676, Int.negSucc 6123621, Int.ofNat 6188010, Int.negSucc 6492476, Int.negSucc 858621, Int.ofNat 6452914,
    Int.negSucc 9283864, Int.ofNat 11726199, Int.negSucc 4085884, Int.negSucc 5321655, Int.ofNat 13681852, Int.negSucc 12618875, Int.ofNat 521468, Int.ofNat 8447549,
    Int.negSucc 12337561, Int.ofNat 7149192, Int.ofNat 5447506, Int.negSucc 11970923, Int.ofNat 6004704, Int.ofNat 6628568, Int.negSucc 8879040, Int.negSucc 1195929,
    Int.ofNat 5503715, Int.negSucc 604683, Int.negSucc 2191688, Int.ofNat 394027, Int.ofNat 758066, Int.negSucc 55577, Int.negSucc 328528, Int.ofNat 19632,
    Int.ofNat 164372, Int.negSucc 52291, Int.negSucc 60708, Int.ofNat 44294, Int.ofNat 7121, Int.negSucc 20000, Int.ofNat 6374, Int.ofNat 3964,
    Int.negSucc 4138, Int.ofNat 920, Int.ofNat 760, Int.negSucc 721, Int.ofNat 224, Int.ofNat 47, Int.negSucc 89, Int.ofNat 46,
    Int.negSucc 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 159691740606, Int.negSucc 313291987662, Int.ofNat 268321422850, Int.negSucc 141040987091, Int.negSucc 60767414843, Int.ofNat 258478606521, Int.negSucc 358624665671, Int.ofNat 328489758413,
    Int.negSucc 215336676159, Int.ofNat 97514168134, Int.negSucc 24080387580, Int.negSucc 2987939474, Int.ofNat 5675450886, Int.negSucc 2632365043, Int.ofNat 714712343, Int.negSucc 129732957,
    Int.ofNat 7710566, Int.ofNat 2691472, Int.ofNat 471388, Int.negSucc 1407488, Int.ofNat 2071004, Int.negSucc 4676067, Int.ofNat 5863058, Int.negSucc 1882087,
    Int.ofNat 771506, Int.ofNat 4206939, Int.negSucc 7728112, Int.ofNat 6415273, Int.negSucc 2130566, Int.negSucc 5600583, Int.ofNat 7540758, Int.negSucc 5630852,
    Int.ofNat 879434, Int.ofNat 6830728, Int.negSucc 7896231, Int.ofNat 1268437, Int.ofNat 6161134, Int.negSucc 5763744, Int.negSucc 1684626, Int.ofNat 4167236,
    Int.negSucc 336473, Int.negSucc 1520629, Int.ofNat 194314, Int.ofNat 378231, Int.ofNat 184012, Int.negSucc 194423, Int.negSucc 163870, Int.ofNat 170217,
    Int.ofNat 31869, Int.negSucc 97260, Int.ofNat 23558, Int.ofNat 30347, Int.negSucc 21679, Int.negSucc 1655, Int.ofNat 8252, Int.negSucc 3352,
    Int.negSucc 955, Int.ofNat 1504, Int.negSucc 537, Int.negSucc 113, Int.ofNat 200, Int.negSucc 93, Int.ofNat 7, Int.ofNat 13,
    Int.negSucc 12, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 58699000920, Int.negSucc 132374112180, Int.ofNat 178468115542, Int.negSucc 242950741677, Int.ofNat 282856214649, Int.negSucc 251652624074, Int.ofNat 147810988801, Int.negSucc 23901945061,
    Int.negSucc 58754853862, Int.ofNat 78616417942, Int.negSucc 57546200524, Int.ofNat 28781581693, Int.negSucc 10228486671, Int.ofNat 2578933609, Int.negSucc 455815148, Int.ofNat 47807012,
    Int.negSucc 859228, Int.ofNat 3476037, Int.negSucc 1992432, Int.ofNat 1378068, Int.negSucc 491404, Int.ofNat 324112, Int.ofNat 3002639, Int.negSucc 3256980,
    Int.ofNat 3204447, Int.negSucc 3225318, Int.negSucc 404798, Int.ofNat 2807725, Int.negSucc 5258951, Int.ofNat 3745000, Int.negSucc 47555, Int.negSucc 2187570,
    Int.ofNat 5095018, Int.negSucc 3956658, Int.negSucc 1253366, Int.ofNat 5142012, Int.negSucc 3478981, Int.negSucc 2105797, Int.ofNat 3373103, Int.negSucc 87852,
    Int.negSucc 1256791, Int.ofNat 155020, Int.ofNat 142788, Int.ofNat 297342, Int.negSucc 51262, Int.negSucc 324176, Int.ofNat 156788, Int.ofNat 134105,
    Int.negSucc 138387, Int.negSucc 8577, Int.ofNat 64172, Int.negSucc 22998, Int.negSucc 15260, Int.ofNat 15377, Int.negSucc 1685, Int.negSucc 4502,
    Int.ofNat 2902, Int.negSucc 154, Int.negSucc 798, Int.ofNat 519, Int.negSucc 105, Int.negSucc 71, Int.ofNat 69, Int.negSucc 33,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 89865120736, Int.ofNat 174615447773, Int.negSucc 141470005341, Int.ofNat 52562384132, Int.ofNat 83258404153, Int.negSucc 209668120714, Int.ofNat 264267133945, Int.negSucc 229944338607,
    Int.ofNat 143982910033, Int.negSucc 61066155515, Int.ofNat 12289987344, Int.ofNat 4061194655, Int.negSucc 4549058854, Int.ofNat 1950502620, Int.negSucc 511376517, Int.ofNat 90400472,
    Int.negSucc 6379207, Int.ofNat 38536, Int.negSucc 1926071, Int.ofNat 2030976, Int.negSucc 1362966, Int.ofNat 2241245, Int.negSucc 1604511, Int.negSucc 704737,
    Int.ofNat 594927, Int.negSucc 2488551, Int.ofNat 2827175, Int.negSucc 2013510, Int.ofNat 147202, Int.ofNat 2318867, Int.negSucc 2245793, Int.ofNat 2579597,
    Int.negSucc 1136152, Int.negSucc 2464926, Int.ofNat 3722009, Int.negSucc 1266185, Int.negSucc 2309058, Int.ofNat 2343602, Int.ofNat 157708, Int.negSucc 963196,
    Int.ofNat 271403, Int.negSucc 126125, Int.ofNat 187365, Int.ofNat 235985, Int.negSucc 372566, Int.negSucc 9482, Int.ofNat 239318, Int.negSucc 96965,
    Int.negSucc 78981, Int.ofNat 76009, Int.ofNat 2383, Int.negSucc 31297, Int.ofNat 12504, Int.ofNat 5738, Int.negSucc 6969, Int.ofNat 1465,
    Int.ofNat 1457, Int.negSucc 1203, Int.ofNat 228, Int.ofNat 199, Int.negSucc 177, Int.ofNat 52, Int.ofNat 8, Int.negSucc 20,
    Int.ofNat 7, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
]
]

private def st_LL_cc1_p6 : List (List Int) := [
  [
    Int.negSucc 40034016410, Int.ofNat 89968560087, Int.negSucc 120181293043, Int.ofNat 161619330930, Int.negSucc 185339568979, Int.ofNat 161036908277, Int.negSucc 89317914858, Int.ofNat 6563019349,
    Int.ofNat 46453121970, Int.negSucc 56744151133, Int.ofNat 40300043512, Int.negSucc 19810561033, Int.ofNat 6951572083, Int.negSucc 1734008560, Int.ofNat 303182669, Int.negSucc 31361797,
    Int.ofNat 812089, Int.negSucc 1998269, Int.ofNat 889253, Int.ofNat 29608, Int.negSucc 427801, Int.ofNat 499384, Int.negSucc 2107530, Int.ofNat 1350680,
    Int.negSucc 1213312, Int.ofNat 793238, Int.ofNat 621693, Int.negSucc 1295925, Int.ofNat 2120551, Int.negSucc 1041973, Int.ofNat 248826, Int.ofNat 444013,
    Int.negSucc 2037100, Int.ofNat 2046648, Int.negSucc 1441, Int.negSucc 2155737, Int.ofNat 1575065, Int.ofNat 520954, Int.negSucc 962825, Int.ofNat 236276,
    Int.negSucc 53554, Int.ofNat 40269, Int.ofNat 337465, Int.negSucc 322282, Int.negSucc 144561, Int.ofNat 298220, Int.negSucc 39377, Int.negSucc 150423,
    Int.ofNat 82623, Int.ofNat 36520, Int.negSucc 52457, Int.ofNat 8054, Int.ofNat 17068, Int.negSucc 11183, Int.negSucc 573, Int.ofNat 4115,
    Int.negSucc 2020, Int.negSucc 165, Int.ofNat 699, Int.negSucc 376, Int.ofNat 41, Int.ofNat 68, Int.negSucc 58, Int.ofNat 20,
    Int.negSucc 4, Int.negSucc 4, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.ofNat 51401892495, Int.negSucc 100440628402, Int.ofNat 82107413682, Int.negSucc 29508470792, Int.negSucc 53945453175, Int.ofNat 134641918433, Int.negSucc 172619738352, Int.ofNat 154208639607,
    Int.negSucc 100489976266, Int.ofNat 45967535565, Int.negSucc 12055600764, Int.negSucc 691936002, Int.ofNat 2266413572, Int.negSucc 1089007892, Int.ofNat 299696433, Int.negSucc 54943139,
    Int.ofNat 4386462, Int.negSucc 166802, Int.ofNat 1366063, Int.negSucc 1318021, Int.ofNat 517719, Int.negSucc 1154933, Int.ofNat 375789, Int.ofNat 620653,
    Int.negSucc 468022, Int.ofNat 1155121, Int.negSucc 1022906, Int.ofNat 825215, Int.ofNat 182746, Int.negSucc 750509, Int.ofNat 621307, Int.negSucc 1164994,
    Int.ofNat 811024, Int.ofNat 703849, Int.negSucc 1712601, Int.ofNat 695758, Int.ofNat 806775, Int.negSucc 762833, Int.ofNat 86391, Int.ofNat 44340,
    Int.negSucc 102727, Int.ofNat 353837, Int.negSucc 155594, Int.negSucc 280806, Int.ofNat 251615, Int.ofNat 83086, Int.negSucc 187467, Int.ofNat 31389,
    Int.ofNat 82268, Int.negSucc 50195, Int.negSucc 14066, Int.ofNat 27112, Int.negSucc 7243, Int.negSucc 6414, Int.ofNat 5660, Int.negSucc 772,
    Int.negSucc 1361, Int.ofNat 956, Int.negSucc 143, Int.negSucc 180, Int.ofNat 141, Int.negSucc 41, Int.negSucc 10, Int.ofNat 13,
    Int.negSucc 9, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 25476074782, Int.negSucc 57362948784, Int.ofNat 77709699291, Int.negSucc 107488418679, Int.ofNat 128005630442, Int.negSucc 117518872323, Int.ofNat 73519933693, Int.negSucc 18266556904,
    Int.negSucc 20547142734, Int.ofNat 31936641344, Int.negSucc 24446855127, Int.ofNat 12559277476, Int.negSucc 4564339212, Int.ofNat 1177398029, Int.negSucc 213663320, Int.ofNat 23676253,
    Int.negSucc 692075, Int.ofNat 938664, Int.negSucc 574317, Int.negSucc 309682, Int.ofNat 241151, Int.negSucc 341370, Int.ofNat 1081304, Int.negSucc 550100,
    Int.ofNat 522138, Int.negSucc 158204, Int.negSucc 173192, Int.ofNat 571863, Int.negSucc 776017, Int.ofNat 275863, Int.negSucc 241421, Int.ofNat 54644,
    Int.ofNat 603344, Int.negSucc 1025133, Int.ofNat 220691, Int.ofNat 843670, Int.negSucc 589990, Int.negSucc 144256, Int.ofNat 216949, Int.negSucc 83980,
    Int.ofNat 195808, Int.negSucc 37579, Int.negSucc 280795, Int.ofNat 170530, Int.ofNat 160006, Int.negSucc 190536, Int.negSucc 23817, Int.ofNat 122227,
    Int.negSucc 40750, Int.negSucc 42801, Int.ofNat 39002, Int.negSucc 67, Int.negSucc 16023, Int.ofNat 8256, Int.ofNat 1511, Int.negSucc 3717,
    Int.ofNat 1607, Int.ofNat 226, Int.negSucc 620, Int.ofNat 319, Int.negSucc 39, Int.negSucc 57, Int.ofNat 45, Int.negSucc 20,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 38328436807, Int.ofNat 76398897107, Int.negSucc 68102284893, Int.ofNat 38282990041, Int.ofNat 14413187593, Int.negSucc 71204329159, Int.ofNat 105224656557, Int.negSucc 102844596637,
    Int.ofNat 73202329487, Int.negSucc 37835352776, Int.ofNat 13045945483, Int.negSucc 1970593234, Int.negSucc 668205884, Int.ofNat 519192737, Int.negSucc 164731576, Int.ofNat 33097707,
    Int.negSucc 3135071, Int.negSucc 220954, Int.negSucc 779052, Int.ofNat 694158, Int.negSucc 132558, Int.ofNat 630676, Int.negSucc 123584, Int.negSucc 218920,
    Int.ofNat 247683, Int.negSucc 358781, Int.ofNat 398798, Int.negSucc 374322, Int.negSucc 112585, Int.ofNat 125053, Int.negSucc 100979, Int.ofNat 373472,
    Int.negSucc 512361, Int.negSucc 77264, Int.ofNat 694186, Int.negSucc 288389, Int.negSucc 293264, Int.ofNat 218311, Int.ofNat 4616, Int.ofNat 56802,
    Int.ofNat 33100, Int.negSucc 214540, Int.ofNat 54151, Int.ofNat 196990, Int.negSucc 130572, Int.negSucc 89266, Int.ofNat 124615, Int.negSucc 2831,
    Int.negSucc 66129, Int.ofNat 32379, Int.ofNat 15117, Int.negSucc 21535, Int.ofNat 4830, Int.ofNat 5701, Int.negSucc 4834, Int.ofNat 763,
    Int.ofNat 1098, Int.negSucc 872, Int.ofNat 206, Int.ofNat 99, Int.negSucc 114, Int.ofNat 44, Int.negSucc 4, Int.negSucc 7,
    Int.ofNat 4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 3
],
  [
    Int.negSucc 7966421680, Int.ofNat 20120166290, Int.negSucc 35584446834, Int.ofNat 63250032438, Int.negSucc 91225714976, Int.ofNat 99858897413, Int.negSucc 79891494743, Int.ofNat 42197047674,
    Int.negSucc 7722980945, Int.negSucc 10122083302, Int.ofNat 12361885087, Int.negSucc 7715725129, Int.ofNat 3201909771, Int.negSucc 925646107, Int.ofNat 188022748, Int.negSucc 25054139,
    Int.ofNat 1221942, Int.negSucc 360440, Int.ofNat 518575, Int.ofNat 211067, Int.negSucc 34999, Int.ofNat 129907, Int.negSucc 420764, Int.ofNat 300479,
    Int.negSucc 207691, Int.ofNat 57768, Int.negSucc 71951, Int.negSucc 202238, Int.ofNat 203773, Int.negSucc 64949, Int.ofNat 77276, Int.negSucc 194592,
    Int.negSucc 21034, Int.ofNat 433338, Int.negSucc 181345, Int.negSucc 298600, Int.ofNat 206716, Int.ofNat 115718, Int.negSucc 68181, Int.negSucc 1892,
    Int.negSucc 86967, Int.negSucc 1713, Int.ofNat 160986, Int.negSucc 70803, Int.negSucc 120698, Int.ofNat 111387, Int.ofNat 32767, Int.negSucc 84291,
    Int.ofNat 20954, Int.ofNat 33915, Int.negSucc 26767, Int.negSucc 1932, Int.ofNat 12460, Int.negSucc 5938, Int.negSucc 1442, Int.ofNat 2961,
    Int.negSucc 1262, Int.negSucc 187, Int.ofNat 496, Int.negSucc 265, Int.ofNat 33, Int.ofNat 43, Int.negSucc 40, Int.ofNat 14,
    Int.negSucc 4, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.ofNat 26082133516, Int.negSucc 53704214855, Int.ofNat 54271032791, Int.negSucc 44904972340, Int.ofNat 19978313110, Int.ofNat 15219245669, Int.negSucc 45678512088, Int.ofNat 57709106669,
    Int.negSucc 49581290951, Int.ofNat 31175838663, Int.negSucc 14309634707, Int.ofNat 4535833047, Int.negSucc 832283905, Int.ofNat 11705018, Int.ofNat 39238145, Int.negSucc 12915438,
    Int.ofNat 1825805, Int.ofNat 397025, Int.ofNat 358731, Int.negSucc 326302, Int.ofNat 34965, Int.negSucc 289952, Int.ofNat 123324, Int.ofNat 16468,
    Int.negSucc 94685, Int.ofNat 30603, Int.negSucc 154669, Int.ofNat 135873, Int.ofNat 5149, Int.ofNat 13266, Int.negSucc 66496, Int.negSucc 16153,
    Int.ofNat 231781, Int.negSucc 91205, Int.negSucc 196455, Int.ofNat 109576, Int.ofNat 133787, Int.negSucc 78266, Int.negSucc 46589, Int.ofNat 6216,
    Int.negSucc 24471, Int.ofNat 89855, Int.negSucc 5475, Int.negSucc 116312, Int.ofNat 68457, Int.ofNat 59486, Int.negSucc 78571, Int.ofNat 2305,
    Int.ofNat 43492, Int.negSucc 23420, Int.negSucc 8879, Int.ofNat 15299, Int.negSucc 4605, Int.negSucc 3484, Int.ofNat 3708, Int.negSucc 966,
    Int.negSucc 641, Int.ofNat 687, Int.negSucc 245, Int.negSucc 35, Int.ofNat 83, Int.negSucc 47, Int.ofNat 9, Int.negSucc 0,
    Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 4102857425, Int.ofNat 6145681384, Int.ofNat 3528667643, Int.negSucc 24940299590, Int.ofNat 52522670704, Int.negSucc 71408328222, Int.ofNat 69806593163, Int.negSucc 49619858274,
    Int.ofNat 23908850773, Int.negSucc 5207817837, Int.negSucc 2672161052, Int.ofNat 3341037798, Int.negSucc 1787829015, Int.ofNat 605090708, Int.negSucc 138876270, Int.ofNat 21533464,
    Int.negSucc 1448155, Int.ofNat 82301, Int.negSucc 405361, Int.negSucc 18316, Int.negSucc 28676, Int.ofNat 16622, Int.ofNat 101986, Int.negSucc 172434,
    Int.ofNat 70074, Int.negSucc 57443, Int.ofNat 103111, Int.ofNat 12493, Int.negSucc 17257, Int.negSucc 12514, Int.ofNat 21971, Int.ofNat 141947,
    Int.negSucc 124523, Int.negSucc 107525, Int.ofNat 102978, Int.ofNat 93506, Int.negSucc 73445, Int.negSucc 89717, Int.ofNat 59504, Int.ofNat 7885,
    Int.ofNat 10693, Int.ofNat 19637, Int.negSucc 81685, Int.ofNat 30185, Int.ofNat 70469, Int.negSucc 66051, Int.negSucc 15950, Int.ofNat 50851,
    Int.negSucc 17324, Int.negSucc 17652, Int.ofNat 17600, Int.negSucc 1440, Int.negSucc 6523, Int.ofNat 4067, Int.ofNat 158, Int.negSucc 1490,
    Int.ofNat 780, Int.ofNat 20, Int.negSucc 253, Int.ofNat 146, Int.negSucc 23, Int.negSucc 27, Int.ofNat 21, Int.negSucc 11,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2
],
  [
    Int.negSucc 8298266031, Int.ofNat 18470327331, Int.negSucc 23426818112, Int.ofNat 28261093732, Int.negSucc 27106014735, Int.ofNat 16147014375, Int.ofNat 1209475192, Int.negSucc 16010549142,
    Int.ofNat 21390890662, Int.negSucc 17724076875, Int.ofNat 10452390446, Int.negSucc 4501667995, Int.ofNat 1401804211, Int.negSucc 307501380, Int.ofNat 44993810, Int.negSucc 2875905,
    Int.negSucc 368109, Int.negSucc 243115, Int.negSucc 76975, Int.ofNat 129712, Int.negSucc 16245, Int.ofNat 95462, Int.negSucc 91444, Int.ofNat 41471,
    Int.ofNat 14377, Int.ofNat 34465, Int.ofNat 32715, Int.negSucc 31209, Int.ofNat 24533, Int.negSucc 17624, Int.ofNat 69277, Int.negSucc 75375,
    Int.negSucc 39794, Int.ofNat 84141, Int.ofNat 5005, Int.negSucc 33592, Int.negSucc 60725, Int.ofNat 47925, Int.ofNat 29030, Int.negSucc 39078,
    Int.ofNat 26168, Int.negSucc 30868, Int.negSucc 6898, Int.ofNat 60129, Int.negSucc 40393, Int.negSucc 26830, Int.ofNat 47672, Int.negSucc 10883,
    Int.negSucc 21770, Int.ofNat 18397, Int.negSucc 13, Int.negSucc 8176, Int.ofNat 4664, Int.ofNat 455, Int.negSucc 1923, Int.ofNat 944,
    Int.ofNat 66, Int.negSucc 331, Int.ofNat 177, Int.negSucc 17, Int.negSucc 39, Int.ofNat 28, Int.negSucc 12, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LL_cc1_p7 : List (List Int) := [
  [
    Int.ofNat 2588446492, Int.negSucc 4753975920, Int.ofNat 2076310888, Int.ofNat 4998565480, Int.negSucc 15572177706, Int.ofNat 24861419084, Int.negSucc 27718933253, Int.ofNat 22975476409,
    Int.negSucc 14131774713, Int.ofNat 6049580861, Int.negSucc 1362811708, Int.negSucc 244367987, Int.ofNat 356201459, Int.negSucc 157064829, Int.ofNat 41535464, Int.negSucc 7339025,
    Int.ofNat 604109, Int.negSucc 34775, Int.ofNat 205632, Int.negSucc 61287, Int.ofNat 53940, Int.negSucc 49710, Int.ofNat 8228, Int.ofNat 58403,
    Int.negSucc 28231, Int.ofNat 42057, Int.negSucc 67031, Int.ofNat 38521, Int.negSucc 32312, Int.ofNat 25555, Int.negSucc 30209, Int.negSucc 48796,
    Int.ofNat 89648, Int.negSucc 18927, Int.negSucc 26230, Int.negSucc 17433, Int.ofNat 20907, Int.ofNat 45182, Int.negSucc 48301, Int.ofNat 5837,
    Int.ofNat 10832, Int.negSucc 23134, Int.ofNat 39288, Int.negSucc 14816, Int.negSucc 33229, Int.ofNat 39493, Int.negSucc 1788, Int.negSucc 25139,
    Int.ofNat 16921, Int.ofNat 2701, Int.negSucc 9572, Int.ofNat 4522, Int.ofNat 1061, Int.negSucc 2208, Int.ofNat 889, Int.ofNat 172,
    Int.negSucc 346, Int.ofNat 133, Int.ofNat 17, Int.negSucc 45, Int.ofNat 19, Int.negSucc 2, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 930646159, Int.negSucc 2528690052, Int.ofNat 4782748347, Int.negSucc 8342699440, Int.ofNat 11171738983, Int.negSucc 10682646131, Int.ofNat 6410062629, Int.negSucc 768430669,
    Int.negSucc 3137937447, Int.ofNat 4072481676, Int.negSucc 2997027036, Int.ofNat 1524928057, Int.negSucc 557517241, Int.ofNat 146608766, Int.negSucc 27279820, Int.ofNat 3238670,
    Int.negSucc 106779, Int.ofNat 91715, Int.negSucc 26922, Int.negSucc 11017, Int.negSucc 6283, Int.negSucc 19728, Int.ofNat 32405, Int.negSucc 40635,
    Int.ofNat 16572, Int.negSucc 36120, Int.ofNat 13308, Int.negSucc 5744, Int.negSucc 12144, Int.ofNat 16150, Int.negSucc 37441, Int.ofNat 55076,
    Int.negSucc 18546, Int.negSucc 31756, Int.ofNat 28145, Int.negSucc 3686, Int.ofNat 27571, Int.negSucc 26843, Int.negSucc 11628, Int.ofNat 32406,
    Int.negSucc 23858, Int.ofNat 12347, Int.ofNat 7321, Int.negSucc 30495, Int.ofNat 25614, Int.ofNat 6027, Int.negSucc 25161, Int.ofNat 14294,
    Int.ofNat 5057, Int.negSucc 10882, Int.ofNat 4611, Int.ofNat 1739, Int.negSucc 2848, Int.ofNat 1083, Int.ofNat 291, Int.negSucc 499,
    Int.ofNat 196, Int.ofNat 21, Int.negSucc 67, Int.ofNat 30, Int.negSucc 3, Int.negSucc 6, Int.ofNat 2, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.negSucc 51245284, Int.ofNat 111730232, Int.negSucc 108563379, Int.negSucc 29111600, Int.ofNat 469533456, Int.negSucc 1207397772, Int.ofNat 1924527112, Int.negSucc 2201529183,
    Int.ofNat 1895231874, Int.negSucc 1246481293, Int.ofNat 624755786, Int.negSucc 235102886, Int.ofNat 64902222, Int.negSucc 12736954, Int.ofNat 1582453, Int.negSucc 22467,
    Int.negSucc 38724, Int.ofNat 35916, Int.negSucc 66864, Int.ofNat 38829, Int.negSucc 42229, Int.ofNat 26094, Int.negSucc 17117, Int.negSucc 5571,
    Int.ofNat 14096, Int.negSucc 20421, Int.ofNat 34265, Int.negSucc 27286, Int.ofNat 32304, Int.negSucc 15650, Int.ofNat 13800, Int.ofNat 11358,
    Int.negSucc 37139, Int.ofNat 31264, Int.negSucc 9681, Int.ofNat 591, Int.negSucc 1, Int.negSucc 22371, Int.ofNat 29039, Int.negSucc 10726,
    Int.negSucc 8513, Int.ofNat 18716, Int.negSucc 22113, Int.ofNat 10234, Int.ofNat 12510, Int.negSucc 22031, Int.ofNat 9357, Int.ofNat 7378,
    Int.negSucc 10962, Int.ofNat 3901, Int.ofNat 2438, Int.negSucc 3237, Int.ofNat 1131, Int.ofNat 424, Int.negSucc 625, Int.ofNat 243,
    Int.ofNat 28, Int.negSucc 84, Int.ofNat 39, Int.negSucc 5, Int.negSucc 9, Int.ofNat 3, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 461280753, Int.ofNat 921727596, Int.negSucc 919835282, Int.ofNat 917038021, Int.negSucc 904673664, Int.ofNat 856476044, Int.negSucc 741676176, Int.ofNat 558732611,
    Int.negSucc 350731240, Int.ofNat 176763166, Int.negSucc 69024676, Int.ofNat 20093443, Int.negSucc 4178382, Int.ofNat 539811, Int.negSucc 562, Int.negSucc 37974,
    Int.ofNat 28687, Int.negSucc 39477, Int.ofNat 28038, Int.negSucc 18818, Int.ofNat 12922, Int.ofNat 4081, Int.negSucc 9423, Int.ofNat 23409,
    Int.negSucc 20621, Int.ofNat 25160, Int.negSucc 16875, Int.ofNat 7767, Int.ofNat 3058, Int.negSucc 14977, Int.ofNat 20778, Int.negSucc 25170,
    Int.ofNat 14581, Int.ofNat 5812, Int.negSucc 16102, Int.ofNat 15386, Int.negSucc 17707, Int.ofNat 12587, Int.ofNat 5110, Int.negSucc 18738,
    Int.ofNat 18464, Int.negSucc 10254, Int.negSucc 2617, Int.ofNat 15341, Int.negSucc 16313, Int.ofNat 3575, Int.ofNat 8959, Int.negSucc 9841,
    Int.ofNat 2593, Int.ofNat 3042, Int.negSucc 3328, Int.ofNat 1023, Int.ofNat 559, Int.negSucc 711, Int.ofNat 268, Int.ofNat 39,
    Int.negSucc 101, Int.ofNat 49, Int.negSucc 7, Int.negSucc 10, Int.ofNat 5, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 150846953, Int.negSucc 296588183, Int.ofNat 281299058, Int.negSucc 255918022, Int.ofNat 220554322, Int.negSucc 176113874, Int.ofNat 126200096, Int.negSucc 78113545,
    Int.ofNat 40081607, Int.negSucc 16325559, Int.ofNat 5039344, Int.negSucc 1116132, Int.ofNat 167462, Int.negSucc 12323, Int.ofNat 11636, Int.negSucc 10915,
    Int.ofNat 17713, Int.negSucc 14746, Int.ofNat 21374, Int.negSucc 16139, Int.ofNat 17434, Int.negSucc 12327, Int.ofNat 7686, Int.negSucc 2244,
    Int.negSucc 5859, Int.ofNat 8964, Int.negSucc 16946, Int.ofNat 15528, Int.negSucc 17670, Int.ofNat 9802, Int.negSucc 4038, Int.negSucc 7025,
    Int.ofNat 17024, Int.negSucc 18572, Int.ofNat 12976, Int.negSucc 3417, Int.negSucc 3806, Int.ofNat 14488, Int.negSucc 17686, Int.ofNat 10371,
    Int.ofNat 1120, Int.negSucc 10190, Int.ofNat 13952, Int.negSucc 9330, Int.negSucc 1566, Int.ofNat 9316, Int.negSucc 7784, Int.ofNat 1007,
    Int.ofNat 3431, Int.negSucc 3123, Int.ofNat 782, Int.ofNat 682, Int.negSucc 749, Int.ofNat 267, Int.ofNat 53, Int.negSucc 114,
    Int.ofNat 54, Int.negSucc 8, Int.negSucc 11, Int.ofNat 5, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 26927266, Int.ofNat 52313401, Int.negSucc 47838778, Int.ofNat 40899428, Int.negSucc 32256923, Int.ofNat 22985258, Int.negSucc 14365754, Int.ofNat 7590923,
    Int.negSucc 3242985, Int.ofNat 1066017, Int.negSucc 254527, Int.ofNat 45082, Int.negSucc 11237, Int.ofNat 12142, Int.negSucc 15416, Int.ofNat 16405,
    Int.negSucc 17437, Int.ofNat 15189, Int.negSucc 13407, Int.ofNat 7103, Int.negSucc 3388, Int.negSucc 4499, Int.ofNat 8280, Int.negSucc 13330,
    Int.ofNat 14062, Int.negSucc 12644, Int.ofNat 9231, Int.negSucc 1496, Int.negSucc 3838, Int.ofNat 11889, Int.negSucc 13863, Int.ofNat 14451,
    Int.negSucc 9090, Int.negSucc 432, Int.ofNat 8002, Int.negSucc 13032, Int.ofNat 13434, Int.negSucc 9583, Int.ofNat 211, Int.ofNat 8487,
    Int.negSucc 11851, Int.ofNat 9439, Int.negSucc 2714, Int.negSucc 4993, Int.ofNat 8357, Int.negSucc 5221, Int.negSucc 501, Int.ofNat 3512,
    Int.negSucc 2670, Int.ofNat 459, Int.ofNat 774, Int.negSucc 738, Int.ofNat 240, Int.ofNat 71, Int.negSucc 122, Int.ofNat 57,
    Int.negSucc 7, Int.negSucc 11, Int.ofNat 5, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 3402890, Int.negSucc 6543700, Int.ofNat 5800921, Int.negSucc 4705282, Int.ofNat 3442075, Int.negSucc 2222858, Int.ofNat 1228730, Int.negSucc 560386,
    Int.ofNat 201413, Int.negSucc 56084, Int.ofNat 12107, Int.negSucc 2694, Int.negSucc 1239, Int.ofNat 3205, Int.negSucc 6556, Int.ofNat 8687,
    Int.negSucc 11261, Int.ofNat 12774, Int.negSucc 13727, Int.ofNat 13702, Int.negSucc 12088, Int.ofNat 9922, Int.negSucc 5680, Int.ofNat 1545,
    Int.ofNat 3819, Int.negSucc 8131, Int.ofNat 11674, Int.negSucc 13200, Int.ofNat 11928, Int.negSucc 8511, Int.ofNat 2431, Int.ofNat 3996,
    Int.negSucc 9945, Int.ofNat 12768, Int.negSucc 11091, Int.ofNat 6382, Int.ofNat 212, Int.negSucc 6869, Int.ofNat 10465, Int.negSucc 8986,
    Int.ofNat 3817, Int.ofNat 2175, Int.negSucc 6299, Int.ofNat 6380, Int.negSucc 2654, Int.negSucc 1641, Int.ofNat 3265, Int.negSucc 2051,
    Int.ofNat 115, Int.ofNat 818, Int.negSucc 677, Int.ofNat 194, Int.ofNat 87, Int.negSucc 125, Int.ofNat 55, Int.negSucc 6,
    Int.negSucc 12, Int.ofNat 7, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 337204, Int.ofNat 642379, Int.negSucc 553926, Int.ofNat 428656, Int.negSucc 293721, Int.ofNat 174463, Int.negSucc 88049, Int.ofNat 37175,
    Int.negSucc 13899, Int.ofNat 4923, Int.negSucc 1527, Int.negSucc 1188, Int.ofNat 3348, Int.negSucc 5832, Int.ofNat 7531, Int.negSucc 9031,
    Int.ofNat 9354, Int.negSucc 8944, Int.ofNat 7248, Int.negSucc 4557, Int.ofNat 1155, Int.ofNat 2846, Int.negSucc 6293, Int.ofNat 9245,
    Int.negSucc 10274, Int.ofNat 9730, Int.negSucc 6950, Int.ofNat 2645, Int.ofNat 2377, Int.negSucc 7215, Int.ofNat 10205, Int.negSucc 10878,
    Int.ofNat 8487, Int.negSucc 3716, Int.negSucc 1919, Int.ofNat 6551, Int.negSucc 8874, Int.ofNat 8018, Int.negSucc 4084, Int.negSucc 943,
    Int.ofNat 4682, Int.negSucc 5740, Int.ofNat 3938, Int.negSucc 515, Int.negSucc 2255, Int.ofNat 2740, Int.negSucc 1375, Int.negSucc 185,
    Int.ofNat 804, Int.negSucc 579, Int.ofNat 134, Int.ofNat 101, Int.negSucc 119, Int.ofNat 50, Int.negSucc 5, Int.negSucc 13,
    Int.ofNat 7, Int.negSucc 4, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LL_cc1_p8 : List (List Int) := [
  [
    Int.ofNat 20852, Int.negSucc 38131, Int.ofNat 30828, Int.negSucc 19506, Int.ofNat 9580, Int.negSucc 747, Int.negSucc 3280, Int.ofNat 5510,
    Int.negSucc 4361, Int.ofNat 3563, Int.negSucc 1095, Int.negSucc 370, Int.ofNat 3022, Int.negSucc 4787, Int.ofNat 7204, Int.negSucc 8954,
    Int.ofNat 10580, Int.negSucc 11798, Int.ofNat 12044, Int.negSucc 12104, Int.ofNat 10546, Int.negSucc 8976, Int.ofNat 5695, Int.negSucc 2590,
    Int.negSucc 1484, Int.ofNat 5005, Int.negSucc 8054, Int.ofNat 9947, Int.negSucc 9974, Int.ofNat 8500, Int.negSucc 5033, Int.ofNat 849,
    Int.ofNat 3558, Int.negSucc 6752, Int.ofNat 7838, Int.negSucc 6646, Int.ofNat 3526, Int.ofNat 409, Int.negSucc 3677, Int.ofNat 4950,
    Int.negSucc 4026, Int.ofNat 1630, Int.ofNat 926, Int.negSucc 2334, Int.ofNat 2046, Int.negSucc 742, Int.negSucc 403, Int.ofNat 735,
    Int.negSucc 458, Int.ofNat 74, Int.ofNat 109, Int.negSucc 110, Int.ofNat 43, Int.negSucc 1, Int.negSucc 12, Int.ofNat 6,
    Int.negSucc 4, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 3226, Int.negSucc 7379, Int.ofNat 6994, Int.negSucc 8160, Int.ofNat 7551, Int.negSucc 8053, Int.ofNat 6560, Int.negSucc 6114,
    Int.ofNat 3881, Int.negSucc 2722, Int.ofNat 93, Int.ofNat 1587, Int.negSucc 4229, Int.ofNat 6071, Int.negSucc 8072, Int.ofNat 9411,
    Int.negSucc 9948, Int.ofNat 10001, Int.negSucc 8483, Int.ofNat 6799, Int.negSucc 3441, Int.ofNat 472, Int.ofNat 3353, Int.negSucc 6078,
    Int.ofNat 8257, Int.negSucc 8865, Int.ofNat 7900, Int.negSucc 5682, Int.ofNat 2178, Int.ofNat 1325, Int.negSucc 4611, Int.ofNat 6452,
    Int.negSucc 6733, Int.ofNat 5241, Int.negSucc 2518, Int.negSucc 543, Int.ofNat 3071, Int.negSucc 4222, Int.ofNat 3727, Int.negSucc 1985,
    Int.negSucc 103, Int.ofNat 1612, Int.negSucc 2001, Int.ofNat 1316, Int.negSucc 229, Int.negSucc 517, Int.ofNat 621, Int.negSucc 330,
    Int.ofNat 18, Int.ofNat 109, Int.negSucc 96, Int.ofNat 35, Int.ofNat 0, Int.negSucc 13, Int.ofNat 5, Int.negSucc 4,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 3847, Int.negSucc 7677, Int.ofNat 7429, Int.negSucc 7149, Int.ofNat 6694, Int.negSucc 6172, Int.ofNat 5538, Int.negSucc 4751,
    Int.ofNat 3928, Int.negSucc 2846, Int.ofNat 1854, Int.negSucc 510, Int.negSucc 584, Int.ofNat 2091, Int.negSucc 3178, Int.ofNat 4666,
    Int.negSucc 5578, Int.ofNat 6777, Int.negSucc 7295, Int.ofNat 7849, Int.negSucc 7701, Int.ofNat 7239, Int.negSucc 6184, Int.ofNat 4526,
    Int.negSucc 2593, Int.ofNat 101, Int.ofNat 2091, Int.negSucc 4297, Int.ofNat 5535, Int.negSucc 6024, Int.ofNat 5284, Int.negSucc 3592,
    Int.ofNat 1317, Int.ofNat 1087, Int.negSucc 2833, Int.ofNat 3641, Int.negSucc 3240, Int.ofNat 1946, Int.negSucc 281, Int.negSucc 1076,
    Int.ofNat 1672, Int.negSucc 1441, Int.ofNat 670, Int.ofNat 119, Int.negSucc 532, Int.ofNat 481, Int.negSucc 211, Int.negSucc 24,
    Int.ofNat 103, Int.negSucc 81, Int.ofNat 25, Int.ofNat 2, Int.negSucc 12, Int.ofNat 5, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 5575, Int.ofNat 11860, Int.negSucc 10823, Int.ofNat 11171, Int.negSucc 9793, Int.ofNat 9689, Int.negSucc 7933, Int.ofNat 7253,
    Int.negSucc 5111, Int.ofNat 3771, Int.negSucc 1354, Int.negSucc 592, Int.ofNat 2981, Int.negSucc 5243, Int.ofNat 7077, Int.negSucc 9074,
    Int.ofNat 9713, Int.negSucc 10706, Int.ofNat 9694, Int.negSucc 9123, Int.ofNat 6571, Int.negSucc 4505, Int.ofNat 1332, Int.ofNat 1309,
    Int.negSucc 3650, Int.ofNat 5449, Int.negSucc 5807, Int.ofNat 5765, Int.negSucc 4172, Int.ofNat 2542, Int.negSucc 306, Int.negSucc 1482,
    Int.ofNat 2700, Int.negSucc 3179, Int.ofNat 2671, Int.negSucc 1698, Int.ofNat 345, Int.ofNat 740, Int.negSucc 1359, Int.ofNat 1330,
    Int.negSucc 843, Int.ofNat 185, Int.ofNat 306, Int.negSucc 469, Int.ofNat 338, Int.negSucc 111, Int.negSucc 52, Int.ofNat 91,
    Int.negSucc 61, Int.ofNat 16, Int.ofNat 4, Int.negSucc 10, Int.ofNat 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 544, Int.ofNat 469, Int.negSucc 1068, Int.ofNat 436, Int.negSucc 1025, Int.ofNat 401, Int.negSucc 984, Int.ofNat 415,
    Int.negSucc 986, Int.ofNat 525, Int.negSucc 1043, Int.ofNat 733, Int.negSucc 1103, Int.ofNat 942, Int.negSucc 1014, Int.ofNat 919,
    Int.negSucc 546, Int.ofNat 382, Int.ofNat 476, Int.negSucc 798, Int.ofNat 1919, Int.negSucc 2292, Int.ofNat 3153, Int.negSucc 3238,
    Int.ofNat 3246, Int.negSucc 2703, Int.ofNat 1693, Int.negSucc 614, Int.negSucc 797, Int.ofNat 1722, Int.negSucc 2478, Int.ofNat 2501,
    Int.negSucc 2076, Int.ofNat 1228, Int.negSucc 221, Int.negSucc 605, Int.ofNat 1118, Int.negSucc 1157, Int.ofNat 841, Int.negSucc 341,
    Int.negSucc 112, Int.ofNat 356, Int.negSucc 365, Int.ofNat 210, Int.negSucc 38, Int.negSucc 64, Int.ofNat 75, Int.negSucc 45,
    Int.ofNat 9, Int.ofNat 5, Int.negSucc 9, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 4709, Int.negSucc 9442, Int.ofNat 9180, Int.negSucc 8936, Int.ofNat 8427, Int.negSucc 7857, Int.ofNat 7076, Int.negSucc 6114,
    Int.ofNat 5045, Int.negSucc 3666, Int.ofNat 2350, Int.negSucc 625, Int.negSucc 784, Int.ofNat 2628, Int.negSucc 3859, Int.ofNat 5436,
    Int.negSucc 6135, Int.ofNat 6992, Int.negSucc 6871, Int.ofNat 6688, Int.negSucc 5718, Int.ofNat 4536, Int.negSucc 3063, Int.ofNat 1372,
    Int.negSucc 9, Int.negSucc 1445, Int.ofNat 2144, Int.negSucc 2767, Int.ofNat 2629, Int.negSucc 2315, Int.ofNat 1611, Int.negSucc 781,
    Int.ofNat 34, Int.ofNat 638, Int.negSucc 935, Int.ofNat 1001, Int.negSucc 750, Int.ofNat 381, Int.negSucc 6, Int.negSucc 245,
    Int.ofNat 316, Int.negSucc 248, Int.ofNat 108, Int.ofNat 7, Int.negSucc 64, Int.ofNat 56, Int.negSucc 30, Int.ofNat 2,
    Int.ofNat 4, Int.negSucc 9, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 2661, Int.ofNat 5739, Int.negSucc 5203, Int.ofNat 5478, Int.negSucc 4817, Int.ofNat 4894, Int.negSucc 4088, Int.ofNat 3894,
    Int.negSucc 2937, Int.ofNat 2408, Int.negSucc 1342, Int.ofNat 479, Int.ofNat 563, Int.negSucc 1641, Int.ofNat 2424, Int.negSucc 3449,
    Int.ofNat 3689, Int.negSucc 4303, Int.ofNat 3808, Int.negSucc 3727, Int.ofNat 2592, Int.negSucc 1835, Int.ofNat 529, Int.ofNat 487,
    Int.negSucc 1311, Int.ofNat 1979, Int.negSucc 1925, Int.ofNat 1899, Int.negSucc 1181, Int.ofNat 668, Int.ofNat 58, Int.negSucc 523,
    Int.ofNat 759, Int.negSucc 827, Int.ofNat 596, Int.negSucc 362, Int.ofNat 36, Int.ofNat 156, Int.negSucc 262, Int.ofNat 233,
    Int.negSucc 145, Int.ofNat 36, Int.ofNat 31, Int.negSucc 56, Int.ofNat 40, Int.negSucc 18, Int.negSucc 1, Int.ofNat 4,
    Int.negSucc 6, Int.ofNat 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 1366, Int.ofNat 2404, Int.negSucc 2646, Int.ofNat 2231, Int.negSucc 2385, Int.ofNat 1880, Int.negSucc 1940, Int.ofNat 1357,
    Int.negSucc 1316, Int.ofNat 687, Int.negSucc 548, Int.negSucc 61, Int.ofNat 280, Int.negSucc 780, Int.ofNat 1038, Int.negSucc 1336,
    Int.ofNat 1581, Int.negSucc 1616, Int.ofNat 1790, Int.negSucc 1581, Int.ofNat 1643, Int.negSucc 1287, Int.ofNat 1208, Int.negSucc 830,
    Int.ofNat 609, Int.negSucc 295, Int.negSucc 16, Int.ofNat 224, Int.negSucc 506, Int.ofNat 572, Int.negSucc 670, Int.ofNat 569,
    Int.negSucc 438, Int.ofNat 230, Int.negSucc 22, Int.negSucc 126, Int.ofNat 212, Int.negSucc 206, Int.ofNat 146, Int.negSucc 67,
    Int.negSucc 5, Int.ofNat 37, Int.negSucc 44, Int.ofNat 25, Int.negSucc 11, Int.negSucc 4, Int.ofNat 4, Int.negSucc 6,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

private def st_LL_cc1_p9 : List (List Int) := [
  [
    Int.ofNat 2778, Int.negSucc 5531, Int.ofNat 5422, Int.negSucc 5243, Int.ofNat 4993, Int.negSucc 4625, Int.ofNat 4216, Int.negSucc 3623,
    Int.ofNat 3040, Int.negSucc 2209, Int.ofNat 1477, Int.negSucc 461, Int.negSucc 328, Int.ofNat 1384, Int.negSucc 2061, Int.ofNat 2915,
    Int.negSucc 3269, Int.ofNat 3662, Int.negSucc 3536, Int.ofNat 3323, Int.negSucc 2745, Int.ofNat 2031, Int.negSucc 1265, Int.ofNat 407,
    Int.ofNat 167, Int.negSucc 756, Int.ofNat 911, Int.negSucc 1046, Int.ofNat 859, Int.negSucc 673, Int.ofNat 411, Int.negSucc 164,
    Int.ofNat 5, Int.ofNat 140, Int.negSucc 170, Int.ofNat 184, Int.negSucc 133, Int.ofNat 73, Int.negSucc 16, Int.negSucc 24,
    Int.ofNat 34, Int.negSucc 31, Int.ofNat 13, Int.negSucc 5, Int.negSucc 5, Int.ofNat 3, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 1434, Int.ofNat 3007, Int.negSucc 2820, Int.ofNat 2898, Int.negSucc 2658, Int.ofNat 2648, Int.negSucc 2344, Int.ofNat 2209,
    Int.negSucc 1829, Int.ofNat 1542, Int.negSucc 1099, Int.ofNat 655, Int.negSucc 197, Int.negSucc 347, Int.ofNat 722, Int.negSucc 1246,
    Int.ofNat 1413, Int.negSucc 1754, Int.ofNat 1626, Int.negSucc 1655, Int.ofNat 1260, Int.negSucc 982, Int.ofNat 501, Int.negSucc 91,
    Int.negSucc 219, Int.ofNat 515, Int.negSucc 515, Int.ofNat 566, Int.negSucc 358, Int.ofNat 241, Int.negSucc 50, Int.negSucc 65,
    Int.ofNat 109, Int.negSucc 146, Int.ofNat 94, Int.negSucc 74, Int.ofNat 14, Int.ofNat 6, Int.negSucc 29, Int.ofNat 24,
    Int.negSucc 20, Int.ofNat 6, Int.negSucc 1, Int.negSucc 4, Int.ofNat 1, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 371, Int.ofNat 606, Int.negSucc 699, Int.ofNat 522, Int.negSucc 573, Int.ofNat 358, Int.negSucc 368, Int.ofNat 123,
    Int.negSucc 93, Int.negSucc 161, Int.ofNat 219, Int.negSucc 445, Int.ofNat 516, Int.negSucc 668, Int.ofNat 726, Int.negSucc 761,
    Int.ofNat 781, Int.negSucc 685, Int.ofNat 658, Int.negSucc 467, Int.ofNat 404, Int.negSucc 196, Int.ofNat 127, Int.ofNat 13,
    Int.negSucc 65, Int.ofNat 100, Int.negSucc 135, Int.ofNat 102, Int.negSucc 126, Int.ofNat 81, Int.negSucc 94, Int.ofNat 63,
    Int.negSucc 50, Int.ofNat 28, Int.negSucc 3, Int.negSucc 11, Int.ofNat 23, Int.negSucc 24, Int.ofNat 16, Int.negSucc 12,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 4, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 1114, Int.negSucc 2181, Int.ofNat 2163, Int.negSucc 2043, Int.ofNat 1955, Int.negSucc 1750, Int.ofNat 1587, Int.negSucc 1288,
    Int.ofNat 1049, Int.negSucc 659, Int.ofNat 356, Int.ofNat 88, Int.negSucc 406, Int.ofNat 831, Int.negSucc 1089, Int.ofNat 1385,
    Int.negSucc 1491, Int.ofNat 1561, Int.negSucc 1461, Int.ofNat 1272, Int.negSucc 1000, Int.ofNat 643, Int.negSucc 332, Int.negSucc 13,
    Int.ofNat 200, Int.negSucc 375, Int.ofNat 375, Int.negSucc 358, Int.ofNat 253, Int.negSucc 158, Int.ofNat 75, Int.negSucc 10,
    Int.negSucc 12, Int.ofNat 31, Int.negSucc 27, Int.ofNat 26, Int.negSucc 19, Int.ofNat 10, Int.negSucc 6, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 862, Int.ofNat 1730, Int.negSucc 1682, Int.ofNat 1642, Int.negSucc 1551, Int.ofNat 1452, Int.negSucc 1311, Int.ofNat 1138,
    Int.negSucc 944, Int.ofNat 694, Int.negSucc 456, Int.ofNat 143, Int.ofNat 106, Int.negSucc 433, Int.ofNat 634, Int.negSucc 898,
    Int.ofNat 980, Int.negSucc 1097, Int.ofNat 1014, Int.negSucc 940, Int.ofNat 720, Int.negSucc 500, Int.ofNat 249, Int.negSucc 11,
    Int.negSucc 136, Int.ofNat 268, Int.negSucc 259, Int.ofNat 254, Int.negSucc 160, Int.ofNat 96, Int.negSucc 29, Int.negSucc 14,
    Int.ofNat 19, Int.negSucc 32, Int.ofNat 12, Int.negSucc 16, Int.ofNat 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 304, Int.negSucc 640, Int.ofNat 602, Int.negSucc 622, Int.ofNat 573, Int.negSucc 577, Int.ofNat 518, Int.negSucc 498,
    Int.ofNat 423, Int.negSucc 371, Int.ofNat 283, Int.negSucc 200, Int.ofNat 105, Int.ofNat 0, Int.negSucc 80, Int.ofNat 186,
    Int.negSucc 227, Int.ofNat 300, Int.negSucc 285, Int.ofNat 298, Int.negSucc 233, Int.ofNat 188, Int.negSucc 108, Int.ofNat 36,
    Int.ofNat 9, Int.negSucc 63, Int.ofNat 56, Int.negSucc 72, Int.ofNat 32, Int.negSucc 27, Int.ofNat 2, Int.ofNat 3,
    Int.negSucc 7, Int.ofNat 8, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 75, Int.negSucc 132, Int.ofNat 140, Int.negSucc 110, Int.ofNat 107, Int.negSucc 67, Int.ofNat 53, Int.negSucc 5,
    Int.negSucc 16, Int.ofNat 68, Int.negSucc 96, Int.ofNat 145, Int.negSucc 170, Int.ofNat 203, Int.negSucc 218, Int.ofNat 222,
    Int.negSucc 220, Int.ofNat 192, Int.negSucc 170, Int.ofNat 112, Int.negSucc 80, Int.ofNat 20, Int.ofNat 8, Int.negSucc 49,
    Int.ofNat 60, Int.negSucc 68, Int.ofNat 59, Int.negSucc 44, Int.ofNat 28, Int.negSucc 11, Int.ofNat 2, Int.ofNat 3,
    Int.negSucc 6, Int.ofNat 3, Int.negSucc 6, Int.ofNat 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 201, Int.ofNat 388, Int.negSucc 386, Int.ofNat 357, Int.negSucc 341, Int.ofNat 296, Int.negSucc 264, Int.ofNat 198,
    Int.negSucc 152, Int.ofNat 69, Int.negSucc 13, Int.negSucc 78, Int.ofNat 134, Int.negSucc 218, Int.ofNat 259, Int.negSucc 312,
    Int.ofNat 318, Int.negSucc 321, Int.ofNat 285, Int.negSucc 237, Int.ofNat 169, Int.negSucc 93, Int.ofNat 25, Int.ofNat 38,
    Int.negSucc 72, Int.ofNat 94, Int.negSucc 88, Int.ofNat 69, Int.negSucc 44, Int.ofNat 17, Int.negSucc 3, Int.negSucc 9,
    Int.ofNat 6, Int.negSucc 9, Int.ofNat 2, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

def st_LL_cc1_M : List (List Int) := st_LL_cc1_p0 ++ st_LL_cc1_p1 ++ st_LL_cc1_p2 ++ st_LL_cc1_p3 ++ st_LL_cc1_p4 ++ st_LL_cc1_p5 ++ st_LL_cc1_p6 ++ st_LL_cc1_p7 ++ st_LL_cc1_p8 ++ st_LL_cc1_p9
def st_LL_cc1 : List (List Int) × Nat := (st_LL_cc1_M, 3424758657331693)
private theorem cert_LL_cc1_join :
    bTube2DEq (bsSum4IntTube2D st_LL_ccc4 st_LL_ccc5 st_LL_ccc6 st_LL_ccc7) st_LL_cc1 = true := by decide +kernel

theorem cert_LL_cc1 :
    bTube2DEq (fStageC2Half true 16 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_cc1 = true := by
  unfold fStageC2Half
  simp only [Nat.add_eq, Nat.reduceAdd]
  with_reducible rw [eq_of_bTube2DEq cert_LL_ccc4, eq_of_bTube2DEq cert_LL_ccc5, eq_of_bTube2DEq cert_LL_ccc6, eq_of_bTube2DEq cert_LL_ccc7]
  exact cert_LL_cc1_join

end TruthMines.UnconditionalPrimeGaps

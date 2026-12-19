import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C2a2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc3_p0 : List (List Int) := [
  [
    Int.negSucc 2333591331331213, Int.ofNat 3939535773991511, Int.negSucc 2194800244528698, Int.ofNat 403099005678003, Int.ofNat 646844549574830, Int.negSucc 805279440664973, Int.ofNat 454722840335343, Int.negSucc 71602964359123,
    Int.negSucc 105988575592969, Int.ofNat 101850233135681, Int.negSucc 37797660276960, Int.negSucc 5360661956185, Int.ofNat 15177577992276, Int.negSucc 9733140983020, Int.ofNat 3733489866231, Int.negSucc 988895127032,
    Int.ofNat 239522181833, Int.negSucc 86588183387, Int.ofNat 32687539109, Int.negSucc 4926025103, Int.negSucc 1980358180, Int.ofNat 463323455, Int.negSucc 232554254, Int.ofNat 1672390641,
    Int.negSucc 1852720806, Int.ofNat 525086855, Int.ofNat 681391112, Int.negSucc 943587610, Int.ofNat 495271855, Int.ofNat 154108139, Int.negSucc 455597909, Int.ofNat 245243893,
    Int.ofNat 89909187, Int.negSucc 194274693, Int.ofNat 70222840, Int.ofNat 69059839, Int.negSucc 65558709, Int.negSucc 9648043, Int.ofNat 27856811, Int.negSucc 2889207,
    Int.negSucc 6574295, Int.ofNat 1861299, Int.ofNat 359007, Int.negSucc 134614, Int.ofNat 240173, Int.negSucc 487646, Int.ofNat 36749, Int.ofNat 552501,
    Int.negSucc 74296, Int.negSucc 444227, Int.negSucc 71407, Int.ofNat 268318, Int.ofNat 195312, Int.negSucc 64302, Int.negSucc 171253, Int.negSucc 67223,
    Int.ofNat 41353, Int.ofNat 55171, Int.ofNat 33357, Int.ofNat 4803, Int.negSucc 14744, Int.negSucc 11995, Int.negSucc 5159, Int.negSucc 1268,
    Int.ofNat 1163, Int.ofNat 1064, Int.ofNat 672, Int.ofNat 365, Int.ofNat 122, Int.ofNat 59, Int.ofNat 12, Int.ofNat 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4275046870316502, Int.ofNat 7693889487284084, Int.negSucc 5531562442984478, Int.ofNat 3009034189448769, Int.negSucc 1019160153829747, Int.negSucc 49255434544748, Int.ofNat 342123516243603, Int.negSucc 249185264684192,
    Int.ofNat 93741362087349, Int.negSucc 9232872542857, Int.negSucc 8844088125938, Int.ofNat 2994113920826, Int.ofNat 1836404843424, Int.negSucc 1997660100272, Int.ofNat 852576147344, Int.negSucc 277944584502,
    Int.ofNat 178213284361, Int.negSucc 139589249169, Int.ofNat 66038470234, Int.negSucc 11301605056, Int.negSucc 3932981542, Int.ofNat 1136326810, Int.negSucc 146945385, Int.ofNat 2946691190,
    Int.negSucc 4004776684, Int.ofNat 1565500946, Int.ofNat 1438051944, Int.negSucc 2238370102, Int.ofNat 1010113614, Int.ofNat 477828911, Int.negSucc 925454249, Int.ofNat 417694516,
    Int.ofNat 177077955, Int.negSucc 356474027, Int.ofNat 147969668, Int.ofNat 124281207, Int.negSucc 136887823, Int.negSucc 14383628, Int.ofNat 58920782, Int.negSucc 6792395,
    Int.negSucc 14637815, Int.ofNat 3484982, Int.ofNat 1304966, Int.ofNat 150369, Int.ofNat 290029, Int.negSucc 1291665, Int.ofNat 119781, Int.ofNat 1309808,
    Int.negSucc 161086, Int.negSucc 1022573, Int.negSucc 120718, Int.ofNat 619228, Int.ofNat 356492, Int.negSucc 166494, Int.negSucc 311753, Int.negSucc 129146,
    Int.ofNat 66767, Int.ofNat 118656, Int.ofNat 68572, Int.ofNat 4082, Int.negSucc 26854, Int.negSucc 24081, Int.negSucc 11070, Int.negSucc 1764,
    Int.ofNat 2016, Int.ofNat 2186, Int.ofNat 1378, Int.ofNat 679, Int.ofNat 273, Int.ofNat 101, Int.ofNat 32, Int.ofNat 10,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2509723974974498, Int.ofNat 5249557754897270, Int.negSucc 5590334075776427, Int.ofNat 5350338275713530, Int.negSucc 4190586868504722, Int.ofNat 2451308384508647, Int.negSucc 842462498436237, Int.negSucc 120810298413371,
    Int.ofNat 401145499334049, Int.negSucc 292828374763400, Int.ofNat 108964834547335, Int.negSucc 603643400146, Int.negSucc 27216184585742, Int.ofNat 19557796955280, Int.negSucc 8267755882358, Int.ofNat 2323341387698,
    Int.negSucc 339659440662, Int.negSucc 72718433262, Int.ofNat 66415801306, Int.negSucc 14733254228, Int.negSucc 3438649551, Int.ofNat 1492274501, Int.ofNat 199903253, Int.ofNat 2340584898,
    Int.negSucc 4266211469, Int.ofNat 2287925892, Int.ofNat 1353600899, Int.negSucc 2638139972, Int.ofNat 1135345089, Int.ofNat 624863744, Int.negSucc 966052453, Int.ofNat 359256107,
    Int.ofNat 170612289, Int.negSucc 322413909, Int.ofNat 160542279, Int.ofNat 104683180, Int.negSucc 144430799, Int.negSucc 5988756, Int.ofNat 62471466, Int.negSucc 9019280,
    Int.negSucc 16225503, Int.ofNat 3463146, Int.ofNat 1986803, Int.ofNat 606461, Int.ofNat 19736, Int.negSucc 1660859, Int.ofNat 220968, Int.ofNat 1549863,
    Int.negSucc 210771, Int.negSucc 1181792, Int.negSucc 72194, Int.ofNat 721475, Int.ofNat 304773, Int.negSucc 216698, Int.negSucc 272184, Int.negSucc 121107,
    Int.ofNat 49028, Int.ofNat 129756, Int.ofNat 69379, Int.negSucc 3380, Int.negSucc 23604, Int.negSucc 24256, Int.negSucc 11755, Int.negSucc 736,
    Int.ofNat 1649, Int.ofNat 2266, Int.ofNat 1398, Int.ofNat 613, Int.ofNat 302, Int.ofNat 81, Int.ofNat 38, Int.ofNat 7,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 474690045707681, Int.negSucc 129946157642035, Int.negSucc 1742108287776569, Int.ofNat 3387934655123811, Int.negSucc 3828315554157487, Int.ofNat 3010430918539615, Int.negSucc 1627645721484989, Int.ofNat 458701358771566,
    Int.ofNat 136354731397567, Int.negSucc 249116294045650, Int.ofNat 150928207708198, Int.negSucc 44259268452294, Int.negSucc 5496455383032, Int.ofNat 13516579642749, Int.negSucc 7944208044123, Int.ofNat 2831477105270,
    Int.negSucc 584348998708, Int.negSucc 17808334562, Int.ofNat 65465048982, Int.negSucc 19116671820, Int.negSucc 2101508526, Int.ofNat 1507618964, Int.ofNat 72062173, Int.ofNat 2434301418,
    Int.negSucc 4165361738, Int.ofNat 2195241334, Int.ofNat 1140182611, Int.negSucc 2388464341, Int.ofNat 1207553314, Int.ofNat 405309639, Int.negSucc 923145404, Int.ofNat 458159254,
    Int.ofNat 121015475, Int.negSucc 344187244, Int.ofNat 181492523, Int.ofNat 102900662, Int.negSucc 147487151, Int.negSucc 2675930, Int.ofNat 60726991, Int.negSucc 10417305,
    Int.negSucc 14707069, Int.ofNat 3931675, Int.ofNat 1326350, Int.ofNat 338517, Int.ofNat 205441, Int.negSucc 1430137, Int.ofNat 205542, Int.ofNat 1368268,
    Int.negSucc 230181, Int.negSucc 1063479, Int.negSucc 68840, Int.ofNat 664940, Int.ofNat 327254, Int.negSucc 207378, Int.negSucc 305043, Int.negSucc 108666,
    Int.ofNat 69750, Int.ofNat 118556, Int.ofNat 67059, Int.negSucc 842, Int.negSucc 27427, Int.negSucc 23142, Int.negSucc 10764, Int.negSucc 1146,
    Int.ofNat 2076, Int.ofNat 2153, Int.ofNat 1357, Int.ofNat 627, Int.ofNat 268, Int.ofNat 89, Int.ofNat 32, Int.ofNat 8,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3211663638793617, Int.negSucc 5727113378438993, Int.ofNat 3911677847433324, Int.negSucc 1667223145256793, Int.negSucc 227866832261017, Int.ofNat 1268637731079031, Int.negSucc 1413528948725226, Int.ofNat 997756802215399,
    Int.negSucc 458420065120369, Int.ofNat 82664845601141, Int.ofNat 68599520772912, Int.negSucc 76148091343236, Int.ofNat 39300619233742, Int.negSucc 11028136281660, Int.ofNat 221659305059, Int.ofNat 1245150019963,
    Int.negSucc 497078453682, Int.ofNat 18372767072, Int.ofNat 62128515296, Int.negSucc 24501843128, Int.ofNat 209089922, Int.ofNat 1377434855, Int.negSucc 122683013, Int.ofNat 2494780601,
    Int.negSucc 3934017556, Int.ofNat 2077918803, Int.ofNat 758400075, Int.negSucc 2016374122, Int.ofNat 1349979126, Int.ofNat 88796966, Int.negSucc 885421848, Int.ofNat 593106045,
    Int.ofNat 67091465, Int.negSucc 369372974, Int.ofNat 201222227, Int.ofNat 97136572, Int.negSucc 147335503, Int.ofNat 3504176, Int.ofNat 56904058, Int.negSucc 13008810,
    Int.negSucc 12422091, Int.ofNat 4801253, Int.ofNat 540068, Int.negSucc 72358, Int.ofNat 332465, Int.negSucc 1134008, Int.ofNat 267730, Int.ofNat 1151164,
    Int.negSucc 309676, Int.negSucc 925504, Int.negSucc 27367, Int.ofNat 600606, Int.ofNat 329820, Int.negSucc 195937, Int.negSucc 331767, Int.negSucc 98910,
    Int.ofNat 92996, Int.ofNat 109817, Int.ofNat 61436, Int.ofNat 1393, Int.negSucc 30849, Int.negSucc 22405, Int.negSucc 9330, Int.negSucc 1531,
    Int.ofNat 2507, Int.ofNat 2061, Int.ofNat 1280, Int.ofNat 648, Int.ofNat 221, Int.ofNat 100, Int.ofNat 22, Int.ofNat 10,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3733472791031586, Int.negSucc 7353509979598717, Int.ofNat 6815875163656866, Int.negSucc 5532767553502280, Int.ofNat 3552297788514624, Int.negSucc 1433336183076139, Int.negSucc 128488249429033, Int.ofNat 795980004328662,
    Int.negSucc 740835571998067, Int.ofNat 392428292261111, Int.negSucc 95569276429639, Int.negSucc 35936483697505, Int.ofNat 50019475086035, Int.negSucc 26377321072448, Int.ofNat 7736679515828, Int.negSucc 815084909068,
    Int.negSucc 250104042293, Int.ofNat 46753688439, Int.ofNat 54879089242, Int.negSucc 30896067152, Int.ofNat 3658163980, Int.ofNat 1128149789, Int.negSucc 101377271, Int.ofNat 2078496206,
    Int.negSucc 3832892119, Int.ofNat 2482233750, Int.ofNat 315302099, Int.negSucc 1927865411, Int.ofNat 1549484952, Int.negSucc 96677898, Int.negSucc 862172287, Int.ofNat 657404472,
    Int.ofNat 12840545, Int.negSucc 354207008, Int.ofNat 222149750, Int.ofNat 71564575, Int.negSucc 148124671, Int.ofNat 17226538, Int.ofNat 54185216, Int.negSucc 17539734,
    Int.negSucc 11126533, Int.ofNat 5730672, Int.ofNat 388707, Int.negSucc 156295, Int.ofNat 136329, Int.negSucc 1128029, Int.ofNat 479174, Int.ofNat 1133206,
    Int.negSucc 471375, Int.negSucc 920502, Int.ofNat 84642, Int.ofNat 615913, Int.ofNat 266612, Int.negSucc 215576, Int.negSucc 313607, Int.negSucc 91827,
    Int.ofNat 99741, Int.ofNat 114033, Int.ofNat 54208, Int.negSucc 2479, Int.negSucc 30243, Int.negSucc 22421, Int.negSucc 8444, Int.negSucc 965,
    Int.ofNat 2476, Int.ofNat 2085, Int.ofNat 1215, Int.ofNat 611, Int.ofNat 208, Int.ofNat 90, Int.ofNat 21, Int.ofNat 9,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1214970322205040, Int.negSucc 2811255082371716, Int.ofNat 3617296111509966, Int.negSucc 4118025118552855, Int.ofNat 3784083456514450, Int.negSucc 2669716800888885, Int.ofNat 1300416058949509, Int.negSucc 238938162959433,
    Int.negSucc 268357389892544, Int.ofNat 327097629585383, Int.negSucc 192457233743350, Int.ofNat 60729051566004, Int.ofNat 1645544440696, Int.negSucc 12650575139329, Int.ofNat 6590133950484, Int.negSucc 1433861546143,
    Int.negSucc 87260536439, Int.ofNat 81807641026, Int.ofNat 39879180184, Int.negSucc 37484461716, Int.ofNat 8530803162, Int.ofNat 506449521, Int.ofNat 356480032, Int.ofNat 1077472608,
    Int.negSucc 3967132513, Int.ofNat 3555791522, Int.negSucc 155918004, Int.negSucc 2220511633, Int.ofNat 1786635818, Int.negSucc 97283053, Int.negSucc 837572287, Int.ofNat 625757045,
    Int.negSucc 53080485, Int.negSucc 289773665, Int.ofNat 251286505, Int.ofNat 24655156, Int.negSucc 153560658, Int.ofNat 37777175, Int.ofNat 54166814, Int.negSucc 23132785,
    Int.negSucc 11309392, Int.ofNat 6172511, Int.ofNat 902792, Int.ofNat 350465, Int.negSucc 281769, Int.negSucc 1521189, Int.ofNat 732155, Int.ofNat 1359317,
    Int.negSucc 635596, Int.negSucc 1073806, Int.ofNat 218226, Int.ofNat 733085, Int.ofNat 160880, Int.negSucc 287563, Int.negSucc 254139, Int.negSucc 73224,
    Int.ofNat 84289, Int.ofNat 127395, Int.ofNat 49660, Int.negSucc 13761, Int.negSucc 26098, Int.negSucc 22310, Int.negSucc 8519, Int.ofNat 585,
    Int.ofNat 2033, Int.ofNat 2172, Int.ofNat 1186, Int.ofNat 508, Int.ofNat 231, Int.ofNat 61, Int.ofNat 27, Int.ofNat 5,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1740265666006741, Int.ofNat 3096873984954965, Int.negSucc 2047259697861439, Int.ofNat 642374525490337, Int.ofNat 649887126493433, Int.negSucc 1398546809998893, Int.ofNat 1450469544721330, Int.negSucc 1004477248546328,
    Int.ofNat 437970529225615, Int.negSucc 43305792964837, Int.negSucc 105840025080426, Int.ofNat 97286637850348, Int.negSucc 45804943557853, Int.ofNat 11412669273207, Int.negSucc 231374387062, Int.negSucc 577213292928,
    Int.negSucc 72403715438, Int.ofNat 121053566979, Int.ofNat 11514328790, Int.negSucc 40237871006, Int.ofNat 15262760130, Int.negSucc 1322503339, Int.ofNat 466043880, Int.ofNat 484457925,
    Int.negSucc 3517421176, Int.ofNat 3976324274, Int.negSucc 908715303, Int.negSucc 1912616914, Int.ofNat 1987955930, Int.negSucc 411274908, Int.negSucc 717608432, Int.ofNat 703421397,
    Int.negSucc 163689142, Int.negSucc 256072704, Int.ofNat 285676474, Int.negSucc 12401734, Int.negSucc 152841882, Int.ofNat 54368869, Int.ofNat 48824893, Int.negSucc 27508342,
    Int.negSucc 8785228, Int.ofNat 6717051, Int.ofNat 331602, Int.ofNat 349279, Int.negSucc 323312, Int.negSucc 1422694, Int.ofNat 864217, Int.ofNat 1219751,
    Int.negSucc 750252, Int.negSucc 981934, Int.ofNat 301323, Int.ofNat 709699, Int.ofNat 121420, Int.negSucc 309616, Int.negSucc 255948, Int.negSucc 45699,
    Int.ofNat 99630, Int.ofNat 118426, Int.ofNat 43959, Int.negSucc 16633, Int.negSucc 28041, Int.negSucc 20544, Int.negSucc 7397, Int.ofNat 931,
    Int.ofNat 2237, Int.ofNat 2064, Int.ofNat 1121, Int.ofNat 461, Int.ofNat 210, Int.ofNat 52, Int.ofNat 25, Int.ofNat 3,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p1 : List (List Int) := [
  [
    Int.negSucc 2362369722677579, Int.ofNat 4654134780788822, Int.negSucc 4302985260275007, Int.ofNat 3443060814312062, Int.negSucc 2104817922569925, Int.ofNat 679940597290467, Int.ofNat 341550750977062, Int.negSucc 725874968537011,
    Int.ofNat 606590558230455, Int.negSucc 302577725201141, Int.ofNat 64783842145362, Int.ofNat 32871475310977, Int.negSucc 38095846094903, Int.ofNat 17597301232433, Int.negSucc 4081558250408, Int.ofNat 241970171530,
    Int.negSucc 64431635879, Int.ofNat 139614718437, Int.negSucc 28343021223, Int.negSucc 33535145289, Int.ofNat 22233302206, Int.negSucc 5118797336, Int.ofNat 1005071218, Int.ofNat 369778762,
    Int.negSucc 3000290964, Int.ofNat 3775882061, Int.negSucc 1552686248, Int.negSucc 1141912486, Int.ofNat 1952165127, Int.negSucc 893790056, Int.negSucc 443542842, Int.ofNat 804212596,
    Int.negSucc 323144890, Int.negSucc 218378858, Int.ofNat 321787410, Int.negSucc 49456933, Int.negSucc 145239070, Int.ofNat 68592657, Int.ofNat 39002684, Int.negSucc 30319045,
    Int.negSucc 4353946, Int.ofNat 6803325, Int.negSucc 947665, Int.ofNat 276634, Int.negSucc 81749, Int.negSucc 1130679, Int.ofNat 861458, Int.ofNat 912557,
    Int.negSucc 789826, Int.negSucc 777480, Int.ofNat 332266, Int.ofNat 632491, Int.ofNat 120355, Int.negSucc 324661, Int.negSucc 280573, Int.negSucc 4931,
    Int.ofNat 123534, Int.ofNat 98003, Int.ofNat 38967, Int.negSucc 16557, Int.negSucc 32666, Int.negSucc 17567, Int.negSucc 5757, Int.ofNat 647,
    Int.ofNat 2813, Int.ofNat 1813, Int.ofNat 1035, Int.ofNat 454, Int.ofNat 155, Int.ofNat 61, Int.ofNat 14, Int.ofNat 5,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 801810079618954, Int.ofNat 1777448404975139, Int.negSucc 2150189584880072, Int.ofNat 2386139331106066, Int.negSucc 2210927916803905, Int.ofNat 1609091091998237, Int.negSucc 823011244309473, Int.ofNat 167849065858178,
    Int.ofNat 175880604148738, Int.negSucc 232991650854077, Int.ofNat 148273656430572, Int.negSucc 54700644952071, Int.ofNat 6465093344434, Int.ofNat 4533686232261, Int.negSucc 2361463083660, Int.ofNat 233620972307,
    Int.ofNat 27996923520, Int.ofNat 114177618511, Int.negSucc 67487387309, Int.negSucc 14198022151, Int.ofNat 26046544849, Int.negSucc 10131620608, Int.ofNat 2331179703, Int.negSucc 375396475,
    Int.negSucc 2037307165, Int.ofNat 3690553911, Int.negSucc 2481903531, Int.negSucc 329481699, Int.ofNat 1967884448, Int.negSucc 1329916709, Int.negSucc 196565522, Int.ofNat 832613310,
    Int.negSucc 437445567, Int.negSucc 137671414, Int.ofNat 321163163, Int.negSucc 102833334, Int.negSucc 119508487, Int.ofNat 87658584, Int.ofNat 23507523, Int.negSucc 34575783,
    Int.ofNat 755011, Int.ofNat 7399184, Int.negSucc 1739172, Int.ofNat 44957, Int.negSucc 303762, Int.negSucc 829794, Int.ofNat 1142168, Int.ofNat 638262,
    Int.negSucc 1002689, Int.negSucc 598259, Int.ofNat 485457, Int.ofNat 558388, Int.ofNat 31691, Int.negSucc 322988, Int.negSucc 259166, Int.ofNat 13233,
    Int.ofNat 139633, Int.ofNat 91007, Int.ofNat 26446, Int.negSucc 18467, Int.negSucc 33091, Int.negSucc 16212, Int.negSucc 3909, Int.ofNat 832,
    Int.ofNat 2976, Int.ofNat 1697, Int.ofNat 914, Int.ofNat 430, Int.ofNat 113, Int.ofNat 62, Int.ofNat 7, Int.ofNat 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 970533727705876, Int.negSucc 1767642150367862, Int.ofNat 1252619193854528, Int.negSucc 473539446840160, Int.negSucc 342122552943208, Int.ofNat 890103024971618, Int.negSucc 991416359025343, Int.ofNat 721022966381173,
    Int.negSucc 328563909417672, Int.ofNat 39143471606670, Int.ofNat 75106567222069, Int.negSucc 71060612271855, Int.ofNat 33833839888443, Int.negSucc 9073117112493, Int.ofNat 1104145573205, Int.negSucc 171972279821,
    Int.ofNat 137314249493, Int.ofNat 46714231238, Int.negSucc 86492148631, Int.ofNat 15120174674, Int.ofNat 22099145166, Int.negSucc 15371066038, Int.ofNat 5210849542, Int.negSucc 1665129985,
    Int.negSucc 1215545159, Int.ofNat 3718474487, Int.negSucc 3134062126, Int.ofNat 293075909, Int.ofNat 1741927580, Int.negSucc 1510731782, Int.ofNat 122068108, Int.ofNat 693565099,
    Int.negSucc 538351518, Int.ofNat 9041857, Int.ofNat 300562458, Int.negSucc 171293883, Int.negSucc 86095779, Int.ofNat 106886077, Int.ofNat 7472624, Int.negSucc 37055219,
    Int.ofNat 4815193, Int.ofNat 6796354, Int.negSucc 1830936, Int.ofNat 484686, Int.negSucc 758643, Int.negSucc 918405, Int.ofNat 1440759, Int.ofNat 605901,
    Int.negSucc 1196147, Int.negSucc 579637, Int.ofNat 657527, Int.ofNat 585565, Int.negSucc 115206, Int.negSucc 368260, Int.negSucc 177146, Int.ofNat 35173,
    Int.ofNat 124824, Int.ofNat 98426, Int.ofNat 15236, Int.negSucc 28698, Int.negSucc 27518, Int.negSucc 15509, Int.negSucc 3213, Int.ofNat 2233,
    Int.ofNat 2455, Int.ofNat 1724, Int.ofNat 825, Int.ofNat 333, Int.ofNat 122, Int.ofNat 38, Int.ofNat 11, Int.ofNat 3,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1246484120242194, Int.negSucc 2476168619823805, Int.ofNat 2339644859984507, Int.negSucc 1930804026130089, Int.ofNat 1232061322928811, Int.negSucc 439245712649674, Int.negSucc 166710285093682, Int.ofNat 424177869350911,
    Int.negSucc 379965609504229, Int.ofNat 207348657689443, Int.negSucc 59813193496026, Int.negSucc 7561360240814, Int.ofNat 17091856449584, Int.negSucc 8277083231658, Int.ofNat 1913933608323, Int.negSucc 269929677855,
    Int.ofNat 153811694328, Int.negSucc 27978865417, Int.negSucc 72655828738, Int.ofNat 43360942819, Int.ofNat 7631123139, Int.negSucc 17290239593, Int.ofNat 9112679799, Int.negSucc 4016049066,
    Int.ofNat 173811882, Int.ofNat 3596063782, Int.negSucc 3871739108, Int.ofNat 991593074, Int.ofNat 1444104489, Int.negSucc 1606483710, Int.ofNat 430417485, Int.ofNat 488553947,
    Int.negSucc 589601763, Int.ofNat 167906579, Int.ofNat 245186851, Int.negSucc 231599649, Int.negSucc 38538662, Int.ofNat 119024853, Int.negSucc 12301820, Int.negSucc 36889386,
    Int.ofNat 9378126, Int.ofNat 5838530, Int.negSucc 1835862, Int.ofNat 681494, Int.negSucc 1294964, Int.negSucc 751353, Int.ofNat 1771869, Int.ofNat 392963,
    Int.negSucc 1403308, Int.negSucc 432909, Int.ofNat 836773, Int.ofNat 522483, Int.negSucc 257870, Int.negSucc 366157, Int.negSucc 110036, Int.ofNat 49783,
    Int.ofNat 122537, Int.ofNat 96890, Int.ofNat 1281, Int.negSucc 34178, Int.negSucc 23459, Int.negSucc 14437, Int.negSucc 1971, Int.ofNat 3145,
    Int.ofNat 2050, Int.ofNat 1710, Int.ofNat 716, Int.ofNat 251, Int.ofNat 128, Int.ofNat 16, Int.ofNat 15, Int.ofNat 0,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 241753492772033, Int.negSucc 577147692818232, Int.ofNat 807515294262941, Int.negSucc 1039689274306423, Int.ofNat 1115304904393207, Int.negSucc 949775842630551, Int.ofNat 598338998623840, Int.negSucc 220750775548917,
    Int.negSucc 34492042769165, Int.ofNat 122960814366684, Int.negSucc 100069183851803, Int.ofNat 47783755470875, Int.negSucc 13260342325576, Int.ofNat 1337100259553, Int.ofNat 182231558723, Int.negSucc 1778595266,
    Int.ofNat 77191369418, Int.negSucc 72565408964, Int.negSucc 32200483640, Int.ofNat 56959152714, Int.negSucc 13925585700, Int.negSucc 13113519917, Int.ofNat 12033843201, Int.negSucc 5975114638,
    Int.ofNat 2112578815, Int.ofNat 1798803540, Int.negSucc 3946802122, Int.ofNat 2445285995, Int.ofNat 526874771, Int.negSucc 1838345587, Int.ofNat 974072678, Int.ofNat 306517053,
    Int.negSucc 681512354, Int.ofNat 285970284, Int.ofNat 186988630, Int.negSucc 252512685, Int.ofNat 12991263, Int.ofNat 108879482, Int.negSucc 34212139, Int.negSucc 28129282,
    Int.ofNat 15569574, Int.ofNat 2740849, Int.negSucc 3148685, Int.ofNat 915327, Int.negSucc 918940, Int.negSucc 202682, Int.ofNat 1525954, Int.negSucc 164834,
    Int.negSucc 1248929, Int.negSucc 53881, Int.ofNat 777511, Int.ofNat 345272, Int.negSucc 247639, Int.negSucc 350934, Int.negSucc 118406, Int.ofNat 101671,
    Int.ofNat 136293, Int.ofNat 63683, Int.negSucc 3579, Int.negSucc 32671, Int.negSucc 26378, Int.negSucc 10047, Int.negSucc 483, Int.ofNat 2766,
    Int.ofNat 2405, Int.ofNat 1389, Int.ofNat 623, Int.ofNat 226, Int.ofNat 88, Int.ofNat 19, Int.ofNat 10, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 650622881904560, Int.ofNat 1229652591878477, Int.negSucc 987377896619756, Int.ofNat 556153249239441, Int.negSucc 29500393113757, Int.negSucc 397484676817452, Int.ofNat 565026225533424, Int.negSucc 470453047044436,
    Int.ofNat 251532099252548, Int.negSucc 62671132497111, Int.negSucc 27060857953313, Int.ofNat 38046354329209, Int.negSucc 20664183488920, Int.ofNat 6494804083262, Int.negSucc 1249080852728, Int.ofNat 229971698156,
    Int.negSucc 9944326900, Int.negSucc 75873260707, Int.ofNat 15573823863, Int.ofNat 47670787012, Int.negSucc 34616307145, Int.negSucc 624560114, Int.ofNat 12484759816, Int.negSucc 8677700393,
    Int.ofNat 3984175615, Int.negSucc 48071914, Int.negSucc 3170229891, Int.ofNat 3345579912, Int.negSucc 703208540, Int.negSucc 1556722042, Int.ofNat 1439810513, Int.negSucc 89584933,
    Int.negSucc 657972874, Int.ofNat 444173885, Int.ofNat 78084036, Int.negSucc 267784629, Int.ofNat 74165948, Int.ofNat 92542102, Int.negSucc 53995484, Int.negSucc 17535739,
    Int.ofNat 19125882, Int.negSucc 537036, Int.negSucc 3137686, Int.ofNat 1165179, Int.negSucc 1033657, Int.ofNat 238848, Int.ofNat 1440261, Int.negSucc 605789,
    Int.negSucc 1162291, Int.ofNat 261273, Int.ofNat 773206, Int.ofNat 178103, Int.negSucc 291814, Int.negSucc 317257, Int.negSucc 89342, Int.ofNat 133522,
    Int.ofNat 139760, Int.ofNat 38259, Int.negSucc 11800, Int.negSucc 30840, Int.negSucc 27068, Int.negSucc 6343, Int.ofNat 1063, Int.ofNat 2290,
    Int.ofNat 2689, Int.ofNat 1066, Int.ofNat 521, Int.ofNat 218, Int.ofNat 40, Int.ofNat 30, Int.ofNat 0, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 557909388994340, Int.ofNat 1130414642910481, Int.negSucc 1130161277241877, Int.ofNat 1024132663254756, Int.negSucc 763201844808072, Int.ofNat 398821890322708, Int.negSucc 57473571607866, Int.negSucc 148381954690728,
    Int.ofNat 193525535233087, Int.negSucc 137451966298543, Int.ofNat 62099000166938, Int.negSucc 14874628654719, Int.negSucc 1058413126872, Int.ofNat 2057452969728, Int.negSucc 621362731593, Int.ofNat 129508226264,
    Int.negSucc 38676352696, Int.negSucc 49959740879, Int.ofNat 50006851123, Int.ofNat 16943896529, Int.negSucc 42086438031, Int.ofNat 17596320359, Int.ofNat 5794355473, Int.negSucc 10495777551,
    Int.ofNat 7082811534, Int.negSucc 2317081774, Int.negSucc 2178914324, Int.ofNat 3784542641, Int.negSucc 1784873723, Int.negSucc 922800634, Int.ofNat 1588616003, Int.negSucc 545128749,
    Int.negSucc 438977650, Int.ofNat 554703683, Int.negSucc 98136989, Int.negSucc 242773227, Int.ofNat 147338265, Int.ofNat 60176633, Int.negSucc 72902381, Int.negSucc 3413253,
    Int.ofNat 21315123, Int.negSucc 3836082, Int.negSucc 2667159, Int.ofNat 1110739, Int.negSucc 1191875, Int.ofNat 776873, Int.ofNat 1299706, Int.negSucc 1032174,
    Int.negSucc 1022313, Int.ofNat 548693, Int.ofNat 747991, Int.ofNat 21891, Int.negSucc 352714, Int.negSucc 278720, Int.negSucc 27527, Int.ofNat 152586,
    Int.ofNat 124038, Int.ofNat 24199, Int.negSucc 20469, Int.negSucc 32585, Int.negSucc 22958, Int.negSucc 3878, Int.ofNat 1884, Int.ofNat 2529,
    Int.ofNat 2443, Int.ofNat 884, Int.ofNat 433, Int.ofNat 175, Int.ofNat 22, Int.ofNat 28, Int.negSucc 2, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 71065249801217, Int.negSucc 90716681163018, Int.negSucc 59615610379127, Int.ofNat 274694332981757, Int.negSucc 466731800371230, Int.ofNat 533287636203507, Int.negSucc 437870383588869, Int.ofNat 244144730139732,
    Int.negSucc 62119415251800, Int.negSucc 36891803421425, Int.ofNat 54654443650672, Int.negSucc 34468096352454, Int.ofNat 13400259077320, Int.negSucc 3317873637783, Int.ofNat 578712038210, Int.negSucc 90302843049,
    Int.negSucc 15904366968, Int.negSucc 17091241062, Int.ofNat 58061972332, Int.negSucc 21086357671, Int.negSucc 28960436199, Int.ofNat 31235003013, Int.negSucc 6996901922, Int.negSucc 8043297682,
    Int.ofNat 8994134622, Int.negSucc 4600132416, Int.negSucc 115411664, Int.ofNat 2980958157, Int.negSucc 2718511180, Int.ofNat 355805334, Int.ofNat 1357804141, Int.negSucc 1104407356,
    Int.negSucc 48503377, Int.ofNat 621531766, Int.negSucc 294793467, Int.negSucc 185078582, Int.ofNat 201147506, Int.ofNat 18199235, Int.negSucc 76336775, Int.ofNat 11837740,
    Int.ofNat 16540405, Int.negSucc 7185207, Int.ofNat 218127, Int.ofNat 1479190, Int.negSucc 2083008, Int.ofNat 739339, Int.ofNat 1385666, Int.negSucc 984868,
    Int.negSucc 989601, Int.ofNat 540616, Int.ofNat 831365, Int.negSucc 8908, Int.negSucc 532684, Int.negSucc 246208, Int.ofNat 122452, Int.ofNat 131932,
    Int.ofNat 77185, Int.ofNat 39531, Int.negSucc 34949, Int.negSucc 40265, Int.negSucc 10455, Int.negSucc 4507, Int.ofNat 1998, Int.ofNat 3956,
    Int.ofNat 1301, Int.ofNat 1003, Int.ofNat 341, Int.ofNat 74, Int.ofNat 60, Int.negSucc 1, Int.ofNat 6, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p2 : List (List Int) := [
  [
    Int.ofNat 395047574252177, Int.negSucc 767184645855047, Int.ofNat 673151605263189, Int.negSucc 471741186114208, Int.ofNat 186100756294242, Int.ofNat 87558965354724, Int.negSucc 245554190466561, Int.ofNat 255030134155392,
    Int.negSucc 168250156134436, Int.ofNat 68375153378084, Int.negSucc 7464425058136, Int.negSucc 11034227755616, Int.ofNat 8552401427819, Int.negSucc 3201610940385, Int.ofNat 726728373517, Int.negSucc 131985989335,
    Int.ofNat 3470444702, Int.ofNat 7125864643, Int.ofNat 41798592359, Int.negSucc 47905767250, Int.ofNat 1172751317, Int.ofNat 30471994023, Int.negSucc 21881525075, Int.ofNat 885473945,
    Int.ofNat 9054634693, Int.negSucc 7555622333, Int.ofNat 2170983960, Int.ofNat 1997139159, Int.negSucc 2993626072, Int.ofNat 1316883869, Int.ofNat 712521733, Int.negSucc 1237719380,
    Int.ofNat 426149446, Int.ofNat 433853695, Int.negSucc 464373266, Int.negSucc 27679737, Int.ofNat 230203292, Int.negSucc 50604724, Int.negSucc 72963334, Int.ofNat 30407622,
    Int.ofNat 12883473, Int.negSucc 8829752, Int.ofNat 994901, Int.negSucc 528, Int.negSucc 1700451, Int.ofNat 1959951, Int.ofNat 868310, Int.negSucc 1742572,
    Int.negSucc 623431, Int.ofNat 1059025, Int.ofNat 640935, Int.negSucc 357884, Int.negSucc 464894, Int.negSucc 89536, Int.ofNat 102365, Int.ofNat 126354,
    Int.ofNat 92372, Int.ofNat 5202, Int.negSucc 44070, Int.negSucc 28974, Int.negSucc 10745, Int.negSucc 2155, Int.ofNat 3669, Int.ofNat 3016,
    Int.ofNat 1299, Int.ofNat 827, Int.ofNat 218, Int.ofNat 72, Int.ofNat 41, Int.negSucc 2, Int.ofNat 6, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 212628954817902, Int.negSucc 446156983742911, Int.ofNat 491269176615499, Int.negSucc 514483439999786, Int.ofNat 466038472427960, Int.negSucc 331163901428601, Int.ofNat 150885026279023, Int.ofNat 2938573912096,
    Int.negSucc 80348345158138, Int.ofNat 83788897375754, Int.negSucc 51820987746960, Int.ofNat 21130844655585, Int.negSucc 5393616461525, Int.ofNat 730910856433, Int.negSucc 53096350680, Int.ofNat 3546857792,
    Int.negSucc 6441993512, Int.ofNat 23280540908, Int.ofNat 9693022205, Int.negSucc 49308073441, Int.ofNat 33835349666, Int.ofNat 9172636776, Int.negSucc 27118303908, Int.ofNat 15125096287,
    Int.ofNat 2211264361, Int.negSucc 9227742652, Int.ofNat 6178077899, Int.negSucc 48033873, Int.negSucc 3210633441, Int.ofNat 2297646924, Int.ofNat 66582859, Int.negSucc 1154205286,
    Int.ofNat 717226950, Int.ofNat 136597777, Int.negSucc 465598932, Int.ofNat 153242330, Int.ofNat 169931111, Int.negSucc 119579547, Int.negSucc 35847778, Int.ofNat 48998578,
    Int.ofNat 91761, Int.negSucc 12322570, Int.ofNat 2998187, Int.ofNat 524156, Int.negSucc 789314, Int.ofNat 1735091, Int.negSucc 274636, Int.negSucc 1585410,
    Int.ofNat 169753, Int.ofNat 1014170, Int.ofNat 234342, Int.negSucc 376497, Int.negSucc 358454, Int.negSucc 87996, Int.ofNat 140416, Int.ofNat 156006,
    Int.ofNat 50862, Int.negSucc 16314, Int.negSucc 37062, Int.negSucc 28618, Int.negSucc 7661, Int.ofNat 1362, Int.ofNat 3193, Int.ofNat 2824,
    Int.ofNat 1162, Int.ofNat 572, Int.ofNat 190, Int.ofNat 42, Int.ofNat 31, Int.negSucc 2, Int.ofNat 5, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 188554045597801, Int.ofNat 347077886481636, Int.negSucc 242967842058942, Int.ofNat 56627489687202, Int.ofNat 162195848900908, Int.negSucc 316548615002613, Int.ofNat 337122966547452, Int.negSucc 239976969823346,
    Int.ofNat 105891947736272, Int.negSucc 9792521256628, Int.negSucc 26198433725292, Int.ofNat 23598262434187, Int.negSucc 11345217808797, Int.ofNat 3517594802802, Int.negSucc 779107429672, Int.ofNat 154114048485,
    Int.negSucc 32922355564, Int.ofNat 30042238638, Int.negSucc 23232189437, Int.negSucc 21673728684, Int.ofNat 46497343887, Int.negSucc 21739818584, Int.negSucc 13885321368, Int.ofNat 23203630743,
    Int.negSucc 9665844365, Int.negSucc 5020305541, Int.ofNat 8626405071, Int.negSucc 3639034638, Int.negSucc 1793945740, Int.ofNat 2980469696, Int.negSucc 1060308282, Int.negSucc 736697217,
    Int.ofNat 990345102, Int.negSucc 233827195, Int.negSucc 398650315, Int.ofNat 300267642, Int.ofNat 83053974, Int.negSucc 150748303, Int.ofNat 4810128, Int.ofNat 47319531,
    Int.negSucc 11498404, Int.negSucc 7481730, Int.ofNat 4520925, Int.negSucc 2018933, Int.negSucc 247890, Int.ofNat 2675044, Int.negSucc 864518, Int.negSucc 1985608,
    Int.ofNat 581756, Int.ofNat 1354621, Int.negSucc 40694, Int.negSucc 701441, Int.negSucc 198758, Int.ofNat 102403, Int.ofNat 66444, Int.ofNat 134969,
    Int.ofNat 77690, Int.negSucc 61078, Int.negSucc 38925, Int.negSucc 9161, Int.negSucc 13586, Int.ofNat 4883, Int.ofNat 4909, Int.ofNat 536,
    Int.ofNat 1929, Int.ofNat 151, Int.ofNat 102, Int.ofNat 116, Int.negSucc 39, Int.ofNat 27, Int.negSucc 8, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 219577652581044, Int.ofNat 443510195830388, Int.negSucc 441340248944537, Int.ofNat 398913664028788, Int.negSucc 293733181540877, Int.ofNat 141445509361800, Int.ofNat 6189891633555, Int.negSucc 96339737024561,
    Int.ofNat 112702728058733, Int.negSucc 80634177271426, Int.ofNat 39341465730883, Int.negSucc 12524375384455, Int.ofNat 2047992872708, Int.ofNat 85113599760, Int.negSucc 124210483855, Int.ofNat 61223308439,
    Int.negSucc 35454198051, Int.ofNat 30148592301, Int.negSucc 39768650660, Int.ofNat 17137726120, Int.ofNat 27727599997, Int.negSucc 40528994101, Int.ofNat 13146774736, Int.ofNat 15682391915,
    Int.negSucc 19404813981, Int.ofNat 5359842753, Int.ofNat 6648904689, Int.negSucc 7331332158, Int.ofNat 1360662332, Int.ofNat 2760019505, Int.negSucc 2245180706, Int.ofNat 36591552,
    Int.ofNat 1000190764, Int.negSucc 597254175, Int.negSucc 175355630, Int.ofNat 378407715, Int.negSucc 58312747, Int.negSucc 145482880, Int.ofNat 58433862, Int.ofNat 36990339,
    Int.negSucc 24638291, Int.negSucc 4293687, Int.ofNat 5417567, Int.negSucc 1371809, Int.ofNat 1063949, Int.ofNat 1194156, Int.negSucc 2056018, Int.negSucc 782997,
    Int.ofNat 1389355, Int.ofNat 614717, Int.negSucc 467279, Int.negSucc 328165, Int.negSucc 131315, Int.negSucc 41134, Int.ofNat 199815, Int.ofNat 156718,
    Int.negSucc 35251, Int.negSucc 37681, Int.negSucc 20777, Int.negSucc 26669, Int.ofNat 388, Int.ofNat 5983, Int.ofNat 1372, Int.ofNat 2539,
    Int.ofNat 803, Int.ofNat 120, Int.ofNat 188, Int.negSucc 3, Int.ofNat 8, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 22353567905330, Int.negSucc 27292431883499, Int.negSucc 28525775100259, Int.ofNat 117954924575225, Int.negSucc 207043339145336, Int.ofNat 245911282307798, Int.negSucc 210109572542019, Int.ofNat 123733556463789,
    Int.negSucc 37664459560150, Int.negSucc 12035160742647, Int.ofNat 23533243504977, Int.negSucc 15964419349043, Int.ofNat 6740603144308, Int.negSucc 1951947458831, Int.ofNat 434631415376, Int.negSucc 81506096396,
    Int.ofNat 904712150, Int.ofNat 18056098642, Int.negSucc 36584795510, Int.ofNat 42452355001, Int.negSucc 11212231752, Int.negSucc 28297753809, Int.ofNat 34241090872, Int.negSucc 8592848427,
    Int.negSucc 15460780165, Int.ofNat 16734839026, Int.negSucc 2566662763, Int.negSucc 7779883787, Int.ofNat 5998963195, Int.ofNat 673000983, Int.negSucc 3156631285, Int.ofNat 1199858023,
    Int.ofNat 758457120, Int.negSucc 846852857, Int.ofNat 85886653, Int.ofNat 317076738, Int.negSucc 169487834, Int.negSucc 66003557, Int.ofNat 89270122, Int.negSucc 3386319,
    Int.negSucc 30973775, Int.ofNat 9603934, Int.ofNat 7290251, Int.negSucc 4388901, Int.negSucc 437602, Int.ofNat 1036852, Int.negSucc 814622, Int.negSucc 200034,
    Int.ofNat 578713, Int.ofNat 363836, Int.negSucc 17096, Int.negSucc 464531, Int.negSucc 354476, Int.ofNat 241452, Int.ofNat 273795, Int.negSucc 22069,
    Int.negSucc 18658, Int.negSucc 2856, Int.negSucc 54026, Int.negSucc 12255, Int.ofNat 10695, Int.negSucc 1059, Int.ofNat 3627, Int.ofNat 2468,
    Int.negSucc 294, Int.ofNat 549, Int.ofNat 5, Int.negSucc 18, Int.ofNat 41, Int.negSucc 18, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 123065151607940, Int.negSucc 237736407919047, Int.ofNat 203705218772709, Int.negSucc 131895630105134, Int.ofNat 32109604306465, Int.ofNat 59956198721967, Int.negSucc 107632612562432, Int.ofNat 101621038816521,
    Int.negSucc 63533606882773, Int.ofNat 24402723549788, Int.negSucc 1962105778695, Int.negSucc 4302589676584, Int.ofNat 3151948823676, Int.negSucc 1207045658569, Int.ofNat 330612424500, Int.negSucc 101622690135,
    Int.ofNat 41546316310, Int.negSucc 15758930997, Int.negSucc 10333957092, Int.ofNat 39308268950, Int.negSucc 40358673482, Int.ofNat 6846646449, Int.ofNat 25685289286, Int.negSucc 27133150619,
    Int.ofNat 4881890336, Int.ofNat 13569138651, Int.negSucc 12798700037, Int.ofNat 459804318, Int.ofNat 7024970552, Int.negSucc 4109146764, Int.negSucc 1541048214, Int.ofNat 2696503522,
    Int.negSucc 431454296, Int.negSucc 1027339777, Int.ofNat 546068722, Int.ofNat 239755733, Int.negSucc 269975106, Int.negSucc 11284468, Int.ofNat 84434007, Int.negSucc 21383398,
    Int.negSucc 13288117, Int.ofNat 13242656, Int.negSucc 3726782, Int.negSucc 4942237, Int.ofNat 4644342, Int.ofNat 1337553, Int.negSucc 3091706, Int.negSucc 495394,
    Int.ofNat 1885114, Int.ofNat 574707, Int.negSucc 973705, Int.negSucc 557645, Int.ofNat 269813, Int.ofNat 210065, Int.ofNat 25317, Int.ofNat 77697,
    Int.negSucc 6278, Int.negSucc 74163, Int.negSucc 18244, Int.ofNat 779, Int.negSucc 1489, Int.ofNat 5586, Int.ofNat 2802, Int.ofNat 584,
    Int.ofNat 620, Int.ofNat 86, Int.ofNat 24, Int.ofNat 22, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 107346726543781, Int.negSucc 220374087405786, Int.ofNat 229094815337902, Int.negSucc 220513400111083, Int.ofNat 176444872072508, Int.negSucc 98475885278215, Int.ofNat 12772327218435, Int.ofNat 47073246470424,
    Int.negSucc 64969527846439, Int.ofNat 50893185529242, Int.negSucc 27223818175085, Int.ofNat 9976987086924, Int.negSucc 2306091991211, Int.ofNat 256979991540, Int.ofNat 24477199587, Int.negSucc 46096495867,
    Int.ofNat 47109216484, Int.negSucc 41930502457, Int.ofNat 28592397555, Int.ofNat 6205572224, Int.negSucc 39869280792, Int.ofNat 36453591758, Int.negSucc 2299383227, Int.negSucc 23947158536,
    Int.ofNat 20613289888, Int.negSucc 551609263, Int.negSucc 12093942242, Int.ofNat 8415704244, Int.ofNat 1679256445, Int.negSucc 5556610533, Int.ofNat 2023087211, Int.ofNat 1848463423,
    Int.negSucc 1823473317, Int.negSucc 167397962, Int.ofNat 904326856, Int.negSucc 187158791, Int.negSucc 323746301, Int.ofNat 133517450, Int.ofNat 85286118, Int.negSucc 51935983,
    Int.negSucc 13063625, Int.ofNat 11769332, Int.negSucc 1875069, Int.ofNat 1043742, Int.ofNat 2710272, Int.negSucc 3148561, Int.negSucc 1782263, Int.ofNat 2267037,
    Int.ofNat 1130496, Int.negSucc 977425, Int.negSucc 533527, Int.ofNat 109647, Int.negSucc 31048, Int.ofNat 112695, Int.ofNat 222041, Int.negSucc 20427,
    Int.negSucc 79824, Int.negSucc 11246, Int.negSucc 22974, Int.negSucc 6649, Int.ofNat 10976, Int.ofNat 1370, Int.ofNat 1749, Int.ofNat 1564,
    Int.negSucc 275, Int.ofNat 275, Int.ofNat 1, Int.negSucc 20, Int.ofNat 27, Int.negSucc 13, Int.ofNat 6, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 74464683224008, Int.ofNat 130825045721056, Int.negSucc 66505427554060, Int.negSucc 49186023222625, Int.ofNat 179772675361490, Int.negSucc 258158320697374, Int.ofNat 242445209572960, Int.negSucc 153468846464747,
    Int.ofNat 52852823992715, Int.ofNat 10160183177790, Int.negSucc 27661833937048, Int.ofNat 20206011753473, Int.negSucc 9075973303099, Int.ofNat 2786365094168, Int.negSucc 626737767816, Int.ofNat 107354195661,
    Int.ofNat 4178539018, Int.negSucc 32482568572, Int.ofNat 47250954678, Int.negSucc 39395572716, Int.negSucc 2135081326, Int.ofNat 40214919984, Int.negSucc 35808052100, Int.ofNat 468221766,
    Int.ofNat 24123655572, Int.negSucc 17751727747, Int.negSucc 2892565135, Int.ofNat 12110496091, Int.negSucc 5166954632, Int.negSucc 3680273993, Int.ofNat 4288648018, Int.negSucc 162933133,
    Int.negSucc 1887286318, Int.ofNat 815828693, Int.ofNat 522315537, Int.negSucc 516769995, Int.negSucc 57429987, Int.ofNat 216335355, Int.negSucc 33071552, Int.negSucc 69532105,
    Int.ofNat 26941078, Int.ofNat 17424515, Int.negSucc 11822909, Int.negSucc 2951737, Int.ofNat 3687206, Int.negSucc 33302, Int.negSucc 1046158, Int.ofNat 151826,
    Int.ofNat 724303, Int.ofNat 316940, Int.negSucc 770001, Int.negSucc 601623, Int.ofNat 520361, Int.ofNat 378789, Int.negSucc 199964, Int.ofNat 7388,
    Int.ofNat 56052, Int.negSucc 110559, Int.negSucc 5083, Int.ofNat 29790, Int.negSucc 14371, Int.ofNat 7707, Int.ofNat 4094, Int.negSucc 2707,
    Int.ofNat 1787, Int.negSucc 361, Int.negSucc 51, Int.ofNat 136, Int.negSucc 83, Int.ofNat 38, Int.negSucc 13, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p3 : List (List Int) := [
  [
    Int.negSucc 147219184054426, Int.ofNat 298862937495099, Int.negSucc 301121723497223, Int.ofNat 274955597255908, Int.negSucc 199236857423601, Int.ofNat 81992370191091, Int.ofNat 35758361528786, Int.negSucc 107478190593955,
    Int.ofNat 116265419963406, Int.negSucc 82816309289610, Int.ofNat 41767074405643, Int.negSucc 14614257256808, Int.ofNat 3210231580267, Int.negSucc 282054638069, Int.negSucc 96060400638, Int.ofNat 87866703549,
    Int.negSucc 49823629120, Int.ofNat 16064356339, Int.ofNat 15348197185, Int.negSucc 48349876912, Int.ofNat 50709643867, Int.negSucc 7935190901, Int.negSucc 37081173562, Int.ofNat 37957559144,
    Int.negSucc 2812262267, Int.negSucc 23511034536, Int.ofNat 16909592474, Int.ofNat 4284189714, Int.negSucc 11754266866, Int.ofNat 3163840326, Int.ofNat 4567781236, Int.negSucc 3201270682,
    Int.negSucc 975126204, Int.ofNat 1645451073, Int.negSucc 48265030, Int.negSucc 594379735, Int.ofNat 148634516, Int.ofNat 148583801, Int.negSucc 80889576, Int.negSucc 12274819,
    Int.ofNat 31629492, Int.negSucc 13590355, Int.negSucc 10636006, Int.ofNat 11712198, Int.ofNat 3524828, Int.negSucc 7016957, Int.negSucc 1609439, Int.ofNat 4025084,
    Int.ofNat 1244022, Int.negSucc 2247097, Int.negSucc 926994, Int.ofNat 1042742, Int.ofNat 289684, Int.negSucc 362598, Int.ofNat 193441, Int.ofNat 104952,
    Int.negSucc 198467, Int.negSucc 2565, Int.ofNat 40505, Int.negSucc 27660, Int.ofNat 11167, Int.ofNat 7917, Int.negSucc 4300, Int.ofNat 2314,
    Int.ofNat 9, Int.negSucc 335, Int.ofNat 251, Int.negSucc 83, Int.ofNat 12, Int.ofNat 6, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 61878102216074, Int.negSucc 106480309554198, Int.ofNat 43625308161448, Int.ofNat 72027509424785, Int.negSucc 204867261122860, Int.ofNat 286033846254449, Int.negSucc 270389420077899, Int.ofNat 176994609475682,
    Int.negSucc 68835898576084, Int.negSucc 1676248706298, Int.ofNat 24305050684472, Int.negSucc 19318083513525, Int.ofNat 8978328941566, Int.negSucc 2806230941416, Int.ofNat 613766239376, Int.negSucc 69571001335,
    Int.negSucc 41504845883, Int.ofNat 53731108905, Int.negSucc 42900238227, Int.ofNat 10381406389, Int.ofNat 37086794776, Int.negSucc 55816909491, Int.ofNat 22875469394, Int.ofNat 25322099923,
    Int.negSucc 37899316557, Int.ofNat 9739487758, Int.ofNat 19086115986, Int.negSucc 17183629743, Int.negSucc 2701555264, Int.ofNat 10845971678, Int.negSucc 2712605914, Int.negSucc 4568757280,
    Int.ofNat 2555568664, Int.ofNat 1474253743, Int.negSucc 1338088088, Int.negSucc 389100896, Int.ofNat 514275845, Int.ofNat 86680925, Int.negSucc 145746589, Int.negSucc 14591350,
    Int.ofNat 21231093, Int.negSucc 598739, Int.ofNat 8685832, Int.ofNat 2945128, Int.negSucc 10676444, Int.negSucc 2699977, Int.ofNat 7189860, Int.ofNat 2002624,
    Int.negSucc 3889968, Int.negSucc 1047548, Int.ofNat 1740838, Int.ofNat 33573, Int.negSucc 696120, Int.ofNat 466890, Int.ofNat 268548, Int.negSucc 345517,
    Int.negSucc 27897, Int.ofNat 95477, Int.negSucc 60955, Int.ofNat 3092, Int.ofNat 26917, Int.negSucc 11678, Int.ofNat 2321, Int.ofNat 2772,
    Int.negSucc 2145, Int.ofNat 901, Int.negSucc 117, Int.negSucc 97, Int.ofNat 94, Int.negSucc 49, Int.ofNat 19, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 112814566966546, Int.negSucc 230506327046527, Int.ofNat 237987179036139, Int.negSucc 228511362115539, Int.ofNat 181187365093575, Int.negSucc 94436698529721, Int.negSucc 3582605339605, Int.ofNat 72453268611761,
    Int.negSucc 90993094142443, Int.ofNat 70391423594719, Int.negSucc 38260244684967, Int.ofNat 14741072710035, Int.negSucc 3850119809553, Int.ofNat 588478638346, Int.ofNat 15508977652, Int.negSucc 63425144145,
    Int.ofNat 26712441484, Int.ofNat 11541377169, Int.negSucc 38489863937, Int.ofNat 53179770005, Int.negSucc 35259393951, Int.negSucc 13470594534, Int.ofNat 47712760214, Int.negSucc 32835089473,
    Int.negSucc 9840166954, Int.ofNat 31168095208, Int.negSucc 13897085347, Int.negSucc 12012600627, Int.ofNat 14567920314, Int.ofNat 518480491, Int.negSucc 8199490800, Int.ofNat 2340113214,
    Int.ofNat 3491532108, Int.negSucc 1843517243, Int.negSucc 1280518107, Int.ofNat 934337877, Int.ofNat 437108654, Int.negSucc 368789132, Int.negSucc 145345721, Int.ofNat 115338670,
    Int.ofNat 47313919, Int.negSucc 24482199, Int.negSucc 14417241, Int.negSucc 987944, Int.ofNat 3737391, Int.ofNat 4891206, Int.negSucc 845560, Int.negSucc 3356925,
    Int.ofNat 666061, Int.ofNat 1527269, Int.negSucc 1062681, Int.negSucc 573601, Int.ofNat 983878, Int.ofNat 170571, Int.negSucc 469844, Int.ofNat 61196,
    Int.ofNat 88200, Int.negSucc 106752, Int.ofNat 16938, Int.ofNat 33542, Int.negSucc 16430, Int.ofNat 4396, Int.ofNat 3491, Int.negSucc 2642,
    Int.ofNat 1026, Int.negSucc 50, Int.negSucc 144, Int.ofNat 100, Int.negSucc 37, Int.ofNat 8, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 40808867311768, Int.ofNat 70608084292188, Int.negSucc 30021911117810, Int.negSucc 45846449296472, Int.ofNat 134758756774389, Int.negSucc 191606218154055, Int.ofNat 185148536275100, Int.negSucc 125696538761112,
    Int.ofNat 53714419650736, Int.negSucc 4640676897327, Int.negSucc 13042535565703, Int.ofNat 11587977439833, Int.negSucc 5598685221112, Int.ofNat 1780276954329, Int.negSucc 380243808317, Int.ofNat 24680660344,
    Int.ofNat 45288154586, Int.negSucc 43984907080, Int.ofNat 23794624997, Int.ofNat 8043384351, Int.negSucc 40821109638, Int.ofNat 44479968975, Int.negSucc 10041521635, Int.negSucc 28749332089,
    Int.ofNat 33001039179, Int.negSucc 4099569090, Int.negSucc 20367557528, Int.ofNat 14898118785, Int.ofNat 4966168159, Int.negSucc 10967117552, Int.ofNat 1315248585, Int.ofNat 5433178209,
    Int.negSucc 2023156048, Int.negSucc 2241012821, Int.ofNat 1277415360, Int.ofNat 853610580, Int.negSucc 609523164, Int.negSucc 318350250, Int.ofNat 244896341, Int.ofNat 119782023,
    Int.negSucc 85035899, Int.negSucc 45434256, Int.ofNat 25174935, Int.ofNat 17146479, Int.negSucc 6092704, Int.negSucc 6789184, Int.ofNat 1276324, Int.ofNat 3415300,
    Int.negSucc 389310, Int.negSucc 2213635, Int.ofNat 133418, Int.ofNat 1241174, Int.negSucc 39488, Int.negSucc 402233, Int.ofNat 99455, Int.ofNat 48476,
    Int.negSucc 103040, Int.negSucc 2894, Int.ofNat 38130, Int.negSucc 5424, Int.negSucc 4504, Int.ofNat 7389, Int.negSucc 1573, Int.negSucc 973,
    Int.ofNat 1222, Int.negSucc 555, Int.ofNat 101, Int.ofNat 55, Int.negSucc 60, Int.ofNat 33, Int.negSucc 13, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 68027206154101, Int.ofNat 138903995015643, Int.negSucc 143016303619488, Int.ofNat 136477614140082, Int.negSucc 106966592412784, Int.ofNat 54128506284607, Int.ofNat 4669333441500, Int.negSucc 45249293592285,
    Int.ofNat 55415581125531, Int.negSucc 42368388141550, Int.ofNat 22814697670970, Int.negSucc 8693433266069, Int.ofNat 2224657879160, Int.negSucc 317061086725, Int.negSucc 21104324660, Int.ofNat 37435322379,
    Int.negSucc 7697064292, Int.negSucc 19181054958, Int.ofNat 34173687198, Int.negSucc 36723242053, Int.ofNat 17729528807, Int.ofNat 16658623391, Int.negSucc 36236087422, Int.ofNat 21603169001,
    Int.ofNat 9862180404, Int.negSucc 23965049920, Int.ofNat 10087275409, Int.ofNat 9395953060, Int.negSucc 11311637225, Int.negSucc 213108768, Int.ofNat 6280870247, Int.negSucc 1897145705,
    Int.negSucc 2611822762, Int.ofNat 1437707086, Int.ofNat 970587831, Int.negSucc 765437935, Int.negSucc 361829430, Int.ofNat 355330227, Int.ofNat 144745639, Int.negSucc 152383417,
    Int.negSucc 62933330, Int.ofNat 61908969, Int.ofNat 28763550, Int.negSucc 24671474, Int.negSucc 13552497, Int.ofNat 10110377, Int.ofNat 6762524, Int.negSucc 4267014,
    Int.negSucc 3422672, Int.ofNat 1673988, Int.ofNat 1338036, Int.negSucc 603926, Int.negSucc 192012, Int.ofNat 275895, Int.negSucc 73621, Int.negSucc 124175,
    Int.ofNat 17881, Int.ofNat 25292, Int.negSucc 2615, Int.negSucc 1089, Int.ofNat 6165, Int.negSucc 536, Int.negSucc 1132, Int.ofNat 1074,
    Int.negSucc 342, Int.negSucc 12, Int.ofNat 83, Int.negSucc 49, Int.ofNat 16, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 16884977085526, Int.negSucc 27580170258550, Int.ofNat 5123668835621, Int.ofNat 35970010366710, Int.negSucc 82611865793013, Int.ofNat 109923518531809, Int.negSucc 101938189165510, Int.ofNat 66098802306390,
    Int.negSucc 25604890647191, Int.negSucc 534581814608, Int.ofNat 8870891094422, Int.negSucc 7038143514456, Int.ofNat 3256097347961, Int.negSucc 1003534354253, Int.ofNat 202817250567, Int.negSucc 5082120007,
    Int.negSucc 29978217018, Int.ofNat 24400868787, Int.negSucc 8646101761, Int.negSucc 11361571635, Int.ofNat 28206038371, Int.negSucc 26233251509, Int.ofNat 3386311401, Int.ofNat 19833824807,
    Int.negSucc 21395072347, Int.ofNat 2908486352, Int.ofNat 12943537671, Int.negSucc 10529125324, Int.negSucc 1847619770, Int.ofNat 6927185515, Int.negSucc 1946392505, Int.negSucc 2688137330,
    Int.ofNat 1689472570, Int.ofNat 746346161, Int.negSucc 866967779, Int.negSucc 178700172, Int.ofNat 390471970, Int.ofNat 54430659, Int.negSucc 176268926, Int.negSucc 27682796,
    Int.ofNat 80954574, Int.ofNat 17338557, Int.negSucc 37429012, Int.negSucc 10406810, Int.ofNat 17308480, Int.ofNat 5573150, Int.negSucc 7677095, Int.negSucc 2289075,
    Int.ofNat 2969304, Int.ofNat 201649, Int.negSucc 923727, Int.ofNat 563029, Int.ofNat 203268, Int.negSucc 345483, Int.ofNat 40580, Int.ofNat 19406,
    Int.negSucc 64240, Int.ofNat 46417, Int.ofNat 3668, Int.negSucc 12188, Int.ofNat 11957, Int.negSucc 3469, Int.negSucc 900, Int.ofNat 1799,
    Int.negSucc 1056, Int.ofNat 338, Int.negSucc 2, Int.negSucc 69, Int.ofNat 51, Int.negSucc 25, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 39520068299655, Int.negSucc 79780211242539, Int.ofNat 78717502318428, Int.negSucc 68543627900614, Int.ofNat 44530220631441, Int.negSucc 10817980964601, Int.negSucc 20136043737844, Int.ofNat 36241139622793,
    Int.negSucc 34811677339774, Int.ofNat 23119165183150, Int.negSucc 10944221144433, Int.ofNat 3517735812552, Int.negSucc 633752018029, Int.negSucc 10477334834, Int.ofNat 49180093484, Int.negSucc 21483039173,
    Int.negSucc 949259674, Int.ofNat 14865669824, Int.negSucc 20467835726, Int.ofNat 18789924649, Int.negSucc 6377781912, Int.negSucc 12001041610, Int.ofNat 20985235548, Int.negSucc 11901270974,
    Int.negSucc 5653707686, Int.ofNat 13985541857, Int.negSucc 7308911878, Int.negSucc 3810594300, Int.ofNat 6975516565, Int.negSucc 1966481250, Int.negSucc 2550374412, Int.ofNat 2191420085,
    Int.ofNat 135823622, Int.negSucc 1036861235, Int.ofNat 347729793, Int.ofNat 350348263, Int.negSucc 229587180, Int.negSucc 117096436, Int.ofNat 96520977, Int.ofNat 50972922,
    Int.negSucc 33168543, Int.negSucc 26668371, Int.ofNat 10064170, Int.ofNat 13789248, Int.negSucc 3186791, Int.negSucc 6211064, Int.ofNat 1960395, Int.ofNat 2073793,
    Int.negSucc 2004067, Int.negSucc 305789, Int.ofNat 1514309, Int.negSucc 220644, Int.negSucc 567800, Int.ofNat 297097, Int.negSucc 12490, Int.negSucc 164884,
    Int.ofNat 91790, Int.ofNat 15269, Int.negSucc 28779, Int.ofNat 18539, Int.negSucc 1521, Int.negSucc 3467, Int.ofNat 2739, Int.negSucc 916,
    Int.ofNat 22, Int.ofNat 166, Int.negSucc 106, Int.ofNat 37, Int.negSucc 6, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3578137655448, Int.ofNat 3589100585346, Int.ofNat 8924536743604, Int.negSucc 30721605332264, Int.ofNat 53489988315947, Int.negSucc 63485823608536, Int.ofNat 53603742163421, Int.negSucc 30314593919176,
    Int.ofNat 7534160573934, Int.ofNat 5101143694828, Int.negSucc 7434792682804, Int.ofNat 4854588964565, Int.negSucc 2054549776322, Int.ofNat 595901603016, Int.negSucc 113402026360, Int.ofNat 2292631183,
    Int.ofNat 14179098125, Int.negSucc 9443929024, Int.ofNat 872471789, Int.ofNat 8544493407, Int.negSucc 15173277541, Int.ofNat 12373707567, Int.negSucc 379225923, Int.negSucc 10958883994,
    Int.ofNat 11711056054, Int.negSucc 2631449608, Int.negSucc 6215577146, Int.ofNat 6870414138, Int.negSucc 1217812477, Int.negSucc 3207973127, Int.ofNat 2845074384, Int.negSucc 120537597,
    Int.negSucc 1505689122, Int.ofNat 949562302, Int.ofNat 365076004, Int.negSucc 650912855, Int.ofNat 20719157, Int.ofNat 297286279, Int.negSucc 59212813, Int.negSucc 117117869,
    Int.ofNat 31928855, Int.ofNat 46333319, Int.negSucc 13545731, Int.negSucc 20086368, Int.ofNat 6372924, Int.ofNat 10066544, Int.negSucc 3809959, Int.negSucc 5652751,
    Int.ofNat 2447603, Int.ofNat 2798544, Int.negSucc 1510794, Int.negSucc 782380, Int.ofNat 884527, Int.negSucc 93200, Int.negSucc 383453, Int.ofNat 179248,
    Int.ofNat 58600, Int.negSucc 75984, Int.ofNat 28204, Int.ofNat 10702, Int.negSucc 13229, Int.ofNat 5055, Int.ofNat 443, Int.negSucc 1507,
    Int.ofNat 888, Int.negSucc 259, Int.negSucc 7, Int.ofNat 55, Int.negSucc 37, Int.ofNat 16, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p4 : List (List Int) := [
  [
    Int.negSucc 22521585585220, Int.ofNat 44833263566945, Int.negSucc 41850992337413, Int.ofNat 31660318038852, Int.negSucc 13212690961923, Int.negSucc 8158561317812, Int.ofNat 23695419137860, Int.negSucc 27791224632845,
    Int.ofNat 21906938597139, Int.negSucc 12333772262379, Int.ofNat 4748215132300, Int.negSucc 992836787740, Int.negSucc 76432400483, Int.ofNat 133899531242, Int.negSucc 50870858730, Int.ofNat 11600802708,
    Int.ofNat 3005348544, Int.negSucc 8524418668, Int.ofNat 9465253250, Int.negSucc 7281606753, Int.ofNat 891540129, Int.ofNat 7154241351, Int.negSucc 10356479887, Int.ofNat 5562698596,
    Int.ofNat 2725405696, Int.negSucc 7221042946, Int.ofNat 5008548780, Int.ofNat 550538240, Int.negSucc 3947304424, Int.ofNat 3034465419, Int.ofNat 163139697, Int.negSucc 2229444794,
    Int.ofNat 1431241373, Int.ofNat 605029153, Int.negSucc 1174894912, Int.ofNat 146825060, Int.ofNat 577196375, Int.negSucc 239249817, Int.negSucc 223997563, Int.ofNat 149164867,
    Int.ofNat 83646233, Int.negSucc 72935089, Int.negSucc 35151719, Int.ofNat 33926380, Int.ofNat 16921345, Int.negSucc 16218923, Int.negSucc 8302241, Int.ofNat 7821087,
    Int.ofNat 3236457, Int.negSucc 3666279, Int.negSucc 457851, Int.ofNat 1620395, Int.negSucc 388654, Int.negSucc 548999, Int.ofNat 292286, Int.ofNat 63593,
    Int.negSucc 101542, Int.ofNat 34796, Int.ofNat 16211, Int.negSucc 15030, Int.ofNat 3506, Int.ofNat 1867, Int.negSucc 1700, Int.ofNat 516,
    Int.ofNat 66, Int.negSucc 136, Int.ofNat 65, Int.negSucc 14, Int.negSucc 2, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 822892407537, Int.ofNat 3637635565068, Int.negSucc 10387937450570, Int.ofNat 21529335435625, Int.negSucc 32039112430434, Int.ofNat 34617195559854, Int.negSucc 26449673425702, Int.ofNat 12282462077287,
    Int.negSucc 96895701902, Int.negSucc 5497755821693, Int.ofNat 5404726215366, Int.negSucc 3130277848820, Int.ofNat 1237128716643, Int.negSucc 341003090907, Int.ofNat 62445914110, Int.negSucc 2472981739,
    Int.negSucc 4841113808, Int.ofNat 2048850031, Int.ofNat 1624654891, Int.negSucc 5079522492, Int.ofNat 6855694871, Int.negSucc 4707525494, Int.negSucc 847024017, Int.ofNat 5539923861,
    Int.negSucc 5767853279, Int.ofNat 1842520141, Int.ofNat 2759919487, Int.negSucc 4245993010, Int.ofNat 2079645797, Int.ofNat 1256271686, Int.negSucc 2780404979, Int.ofNat 1273608153,
    Int.ofNat 1137448076, Int.negSucc 1545229666, Int.ofNat 109172236, Int.ofNat 875298714, Int.negSucc 426869809, Int.negSucc 337337917, Int.ofNat 320202202, Int.ofNat 104923752,
    Int.negSucc 170604345, Int.negSucc 33998216, Int.ofNat 79627770, Int.ofNat 14457229, Int.negSucc 35674311, Int.negSucc 6599434, Int.ofNat 15547887, Int.ofNat 1791661,
    Int.negSucc 6423406, Int.ofNat 577309, Int.ofNat 2404752, Int.negSucc 859592, Int.negSucc 676107, Int.ofNat 406997, Int.ofNat 67721, Int.negSucc 119118,
    Int.ofNat 26638, Int.ofNat 29293, Int.negSucc 13678, Int.negSucc 3654, Int.ofNat 6081, Int.negSucc 1961, Int.negSucc 644, Int.ofNat 972,
    Int.negSucc 485, Int.ofNat 105, Int.ofNat 30, Int.negSucc 42, Int.ofNat 24, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 11521181044827, Int.negSucc 22644508572917, Int.ofNat 20032627892454, Int.negSucc 12825820980677, Int.ofNat 1248678768715, Int.ofNat 10620031734341, Int.negSucc 17567197811401, Int.ofNat 17334477739493,
    Int.negSucc 12037032385441, Int.ofNat 5854613186669, Int.negSucc 1715948380191, Int.ofNat 34523999168, Int.ofNat 241281344520, Int.negSucc 126865830165, Int.ofNat 36290079517, Int.negSucc 5754413430,
    Int.negSucc 2349335350, Int.ofNat 3937355849, Int.negSucc 3475965876, Int.ofNat 1905286421, Int.ofNat 879991500, Int.negSucc 3843182747, Int.ofNat 4550896983, Int.negSucc 2107989013,
    Int.negSucc 1414935769, Int.ofNat 3616733934, Int.negSucc 3009672376, Int.ofNat 288433265, Int.ofNat 2211488660, Int.negSucc 2624541277, Int.ofNat 550414212, Int.ofNat 1748844157,
    Int.negSucc 1622426703, Int.negSucc 192383235, Int.ofNat 1161718825, Int.negSucc 507499694, Int.negSucc 479363038, Int.ofNat 500358174, Int.ofNat 117803961, Int.negSucc 298226502,
    Int.negSucc 8503973, Int.ofNat 142320577, Int.negSucc 7098075, Int.negSucc 60687097, Int.ofNat 5309390, Int.ofNat 24041530, Int.negSucc 4058414, Int.negSucc 8702696,
    Int.ofNat 3188717, Int.ofNat 2653176, Int.negSucc 1747246, Int.negSucc 473851, Int.ofNat 555037, Int.negSucc 65560, Int.negSucc 90052, Int.ofNat 45427,
    Int.ofNat 10083, Int.negSucc 2182, Int.negSucc 5018, Int.ofNat 2529, Int.ofNat 1275, Int.negSucc 1758, Int.ofNat 743, Int.ofNat 12,
    Int.negSucc 192, Int.ofNat 122, Int.negSucc 39, Int.ofNat 2, Int.ofNat 5, Int.negSucc 4, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1612399361939, Int.negSucc 4182748058027, Int.ofNat 7285399501690, Int.negSucc 12055155852071, Int.ofNat 15939213295592, Int.negSucc 15712875695177, Int.ofNat 10634212199937, Int.negSucc 3473240207348,
    Int.negSucc 1944345741343, Int.ofNat 3843140859283, Int.negSucc 3123155924256, Int.ofNat 1659490121827, Int.negSucc 618398496732, Int.ofNat 162277745752, Int.negSucc 28622078662, Int.ofNat 1627558524,
    Int.ofNat 984117516, Int.ofNat 319512414, Int.negSucc 1585561564, Int.ofNat 2524374354, Int.negSucc 2609252542, Int.ofNat 1328953080, Int.ofNat 1039713574, Int.negSucc 2662403523,
    Int.ofNat 2578866446, Int.negSucc 921429602, Int.negSucc 1362680930, Int.ofNat 2417591462, Int.negSucc 1567694855, Int.negSucc 530175307, Int.ofNat 2018150114, Int.negSucc 1194544541,
    Int.negSucc 684350008, Int.ofNat 1280916756, Int.negSucc 382877058, Int.negSucc 633349631, Int.ofNat 617680638, Int.ofNat 143972268, Int.negSucc 434504772, Int.ofNat 32323587,
    Int.ofNat 219924241, Int.negSucc 49885489, Int.negSucc 91032042, Int.ofNat 31118915, Int.ofNat 32199679, Int.negSucc 16212576, Int.negSucc 9441971, Int.ofNat 7862123,
    Int.ofNat 1813320, Int.negSucc 3021717, Int.ofNat 212002, Int.ofNat 656164, Int.negSucc 327938, Int.ofNat 5399, Int.ofNat 67305, Int.negSucc 29750,
    Int.ofNat 21500, Int.negSucc 7463, Int.negSucc 4139, Int.ofNat 6898, Int.negSucc 3546, Int.ofNat 325, Int.ofNat 797, Int.negSucc 634,
    Int.ofNat 248, Int.negSucc 33, Int.negSucc 26, Int.ofNat 24, Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4960029199358, Int.ofNat 9594911437807, Int.negSucc 7915601643717, Int.ofNat 3837375887617, Int.ofNat 2131427231341, Int.negSucc 7573127888557, Int.ofNat 9943110769066, Int.negSucc 8644110423045,
    Int.ofNat 5284259088901, Int.negSucc 2095018178362, Int.ofNat 287348593112, Int.ofNat 255259615662, Int.negSucc 213252195849, Int.ofNat 85232244184, Int.negSucc 21149664124, Int.ofNat 2705361988,
    Int.ofNat 1202892281, Int.negSucc 1428099461, Int.ofNat 934100395, Int.negSucc 75884777, Int.negSucc 942550859, Int.ofNat 1832021961, Int.negSucc 1749650514, Int.ofNat 546542857,
    Int.ofNat 819149435, Int.negSucc 1774926179, Int.ofNat 1528109211, Int.negSucc 175517762, Int.negSucc 1228839227, Int.ofNat 1668513830, Int.negSucc 457775716, Int.negSucc 1107388427,
    Int.ofNat 1158871041, Int.negSucc 56397577, Int.negSucc 772742867, Int.ofNat 597927581, Int.ofNat 216446890, Int.negSucc 537740432, Int.ofNat 57998860, Int.ofNat 302125767,
    Int.negSucc 102949528, Int.negSucc 125860086, Int.ofNat 70169343, Int.ofNat 39614354, Int.negSucc 36021359, Int.negSucc 7853883, Int.ofNat 15410720, Int.negSucc 715998,
    Int.negSucc 4956750, Int.ofNat 1678987, Int.ofNat 778869, Int.negSucc 848517, Int.ofNat 159303, Int.ofNat 153631, Int.negSucc 108175, Int.ofNat 36105,
    Int.ofNat 8988, Int.negSucc 16811, Int.ofNat 8661, Int.negSucc 605, Int.negSucc 1958, Int.ofNat 1351, Int.negSucc 333, Int.negSucc 113,
    Int.ofNat 144, Int.negSucc 67, Int.ofNat 13, Int.ofNat 4, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1350971723624, Int.ofNat 3063073417129, Int.negSucc 4126341480142, Int.ofNat 5507079305635, Int.negSucc 6186793851738, Int.ofNat 5185989570905, Int.negSucc 2626691726639, Int.negSucc 186682327860,
    Int.ofNat 1883515469867, Int.negSucc 2095736619274, Int.ofNat 1432595490952, Int.negSucc 685249441068, Int.ofNat 234026170469, Int.negSucc 56312295080, Int.ofNat 9084048710, Int.negSucc 531443272,
    Int.ofNat 88592109, Int.negSucc 573817995, Int.ofNat 893134709, Int.negSucc 1017962979, Int.ofNat 769947024, Int.negSucc 151304892, Int.negSucc 761803991, Int.ofNat 1180894138,
    Int.negSucc 1011915418, Int.ofNat 299185044, Int.ofNat 758159949, Int.negSucc 1236741140, Int.ofNat 827207520, Int.ofNat 296563873, Int.negSucc 1191358879, Int.ofNat 746808432,
    Int.ofNat 340097480, Int.negSucc 796601399, Int.ofNat 415319572, Int.ofNat 320175297, Int.negSucc 562745722, Int.ofNat 41508182, Int.ofNat 372026305, Int.negSucc 144938197,
    Int.negSucc 164406736, Int.ofNat 114440198, Int.ofNat 48042307, Int.negSucc 61898581, Int.negSucc 4631267, Int.ofNat 25772176, Int.negSucc 4882140, Int.negSucc 7562443,
    Int.ofNat 3949693, Int.ofNat 889549, Int.negSucc 1602583, Int.ofNat 383518, Int.ofNat 272434, Int.negSucc 210779, Int.ofNat 51435, Int.ofNat 29582,
    Int.negSucc 29974, Int.ofNat 9374, Int.ofNat 2640, Int.negSucc 3859, Int.ofNat 1546, Int.ofNat 54, Int.negSucc 405, Int.ofNat 242,
    Int.negSucc 67, Int.negSucc 5, Int.ofNat 16, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1707235715660, Int.negSucc 3206985378504, Int.ofNat 2300022774697, Int.negSucc 350457782483, Int.negSucc 2207832955592, Int.ofNat 4173820035093, Int.negSucc 4547553198033, Int.ofNat 3388250040563,
    Int.negSucc 1658538989572, Int.ofNat 339291792002, Int.ofNat 225357953256, Int.negSucc 265434669573, Int.ofNat 141559357588, Int.negSucc 47781058836, Int.ofNat 10671404210, Int.negSucc 1230319312,
    Int.negSucc 420354303, Int.ofNat 340202632, Int.negSucc 93415288, Int.negSucc 274997859, Int.ofNat 559045315, Int.negSucc 737600279, Int.ofNat 540246342, Int.ofNat 1048744,
    Int.negSucc 470316892, Int.ofNat 821963271, Int.negSucc 643159530, Int.negSucc 18919618, Int.ofNat 659558839, Int.negSucc 863801878, Int.ofNat 224194034, Int.ofNat 602917384,
    Int.negSucc 660967367, Int.ofNat 128937788, Int.ofNat 412594201, Int.negSucc 484008948, Int.negSucc 27387381, Int.ofNat 406516371, Int.negSucc 152320886, Int.negSucc 201492540,
    Int.ofNat 150271333, Int.ofNat 59074623, Int.negSucc 89383035, Int.negSucc 1325411, Int.ofNat 38175856, Int.negSucc 10126313, Int.negSucc 10884198, Int.ofNat 6915639,
    Int.ofNat 1081472, Int.negSucc 2594422, Int.ofNat 627006, Int.ofNat 448762, Int.negSucc 319383, Int.ofNat 44758, Int.ofNat 56759, Int.negSucc 33812,
    Int.ofNat 1862, Int.ofNat 6681, Int.negSucc 2884, Int.negSucc 536, Int.ofNat 1064, Int.negSucc 423, Int.negSucc 46, Int.ofNat 144,
    Int.negSucc 86, Int.ofNat 26, Int.ofNat 0, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 872966238941, Int.negSucc 1833014118002, Int.ofNat 2008145147532, Int.negSucc 2027257232634, Int.ofNat 1614029408276, Int.negSucc 718144148580, Int.negSucc 339778876902, Int.ofNat 1074518637045,
    Int.negSucc 1225377495319, Int.ofNat 923628148840, Int.negSucc 500014373496, Int.ofNat 194632183522, Int.negSucc 52305023069, Int.ofNat 8805185959, Int.negSucc 662812315, Int.negSucc 82579977,
    Int.negSucc 190865653, Int.ofNat 324140895, Int.negSucc 350792961, Int.ofNat 299802371, Int.negSucc 113495287, Int.negSucc 126593138, Int.ofNat 424317097, Int.negSucc 461078418,
    Int.ofNat 323500444, Int.negSucc 16401977, Int.negSucc 425946247, Int.ofNat 565948471, Int.negSucc 334600864, Int.negSucc 195421432, Int.ofNat 610373086, Int.negSucc 379148187,
    Int.negSucc 147952276, Int.ofNat 424713751, Int.negSucc 313948855, Int.negSucc 120329225, Int.ofNat 386569707, Int.negSucc 116526482, Int.negSucc 228387797, Int.ofNat 164567285,
    Int.ofNat 73386950, Int.negSucc 111987217, Int.negSucc 205647, Int.ofNat 50725523, Int.negSucc 15186877, Int.negSucc 14584058, Int.ofNat 10104109, Int.ofNat 1331342,
    Int.negSucc 3659733, Int.ofNat 873597, Int.ofNat 617643, Int.negSucc 411395, Int.ofNat 40553, Int.ofNat 69419, Int.negSucc 30383, Int.negSucc 2601,
    Int.ofNat 5643, Int.negSucc 91, Int.negSucc 1787, Int.ofNat 870, Int.ofNat 88, Int.negSucc 313, Int.ofNat 180, Int.negSucc 43,
    Int.negSucc 9, Int.ofNat 14, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_ccc3_p5 : List (List Int) := [
  [
    Int.negSucc 403290105580, Int.ofNat 695625570621, Int.negSucc 276720670683, Int.negSucc 505576674420, Int.ofNat 1380872008510, Int.negSucc 1849903147912, Int.ofNat 1627581220535, Int.negSucc 912916796347,
    Int.ofNat 183513070195, Int.ofNat 219422096655, Int.negSucc 281064522802, Int.ofNat 180620737999, Int.negSucc 76954869442, Int.ofNat 22721387635, Int.negSucc 4615145050, Int.ofNat 517754014,
    Int.ofNat 70246704, Int.ofNat 11032184, Int.negSucc 86520681, Int.ofNat 205905584, Int.negSucc 242143402, Int.ofNat 230529952, Int.negSucc 96494546, Int.negSucc 115964263,
    Int.ofNat 248975049, Int.negSucc 348287795, Int.ofNat 216050211, Int.ofNat 92040594, Int.negSucc 337593628, Int.ofNat 387309175, Int.negSucc 75227106, Int.negSucc 297772079,
    Int.ofNat 334572491, Int.negSucc 110515175, Int.negSucc 194214968, Int.ofNat 310200050, Int.negSucc 46926561, Int.negSucc 235122409, Int.ofNat 149924565, Int.ofNat 88869871,
    Int.negSucc 123353960, Int.negSucc 2677902, Int.ofNat 61030459, Int.negSucc 18874493, Int.negSucc 18143670, Int.ofNat 13033924, Int.ofNat 1590198, Int.negSucc 4654473,
    Int.ofNat 1104871, Int.ofNat 743322, Int.negSucc 469183, Int.ofNat 42697, Int.ofNat 59646, Int.negSucc 16644, Int.negSucc 3039, Int.negSucc 2177,
    Int.ofNat 5304, Int.negSucc 2181, Int.negSucc 780, Int.ofNat 1291, Int.negSucc 610, Int.ofNat 40, Int.ofNat 130, Int.negSucc 96,
    Int.ofNat 35, Int.negSucc 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 469126300256, Int.ofNat 931137986320, Int.negSucc 837209598108, Int.ofNat 529692288944, Int.negSucc 4616235038, Int.negSucc 550698223141, Int.ofNat 882726495619, Int.negSucc 872634235564,
    Int.ofNat 613809820916, Int.negSucc 306594115036, Int.ofNat 96379847450, Int.negSucc 7364432274, Int.negSucc 9938727458, Int.ofNat 5757792523, Int.negSucc 1632179374, Int.ofNat 248566116,
    Int.ofNat 98452819, Int.negSucc 114907138, Int.ofNat 84573680, Int.negSucc 34207090, Int.negSucc 54632898, Int.ofNat 123870137, Int.negSucc 193851826, Int.ofNat 149906933,
    Int.negSucc 66831843, Int.negSucc 62877839, Int.ofNat 226585542, Int.negSucc 234632738, Int.ofNat 102809982, Int.ofNat 125988329, Int.negSucc 286207410, Int.ofNat 172758403,
    Int.ofNat 58271155, Int.negSucc 209888701, Int.ofNat 193916235, Int.ofNat 29480106, Int.negSucc 214547928, Int.ofNat 109705243, Int.ofNat 101206841, Int.negSucc 120092839,
    Int.negSucc 8988555, Int.ofNat 67082932, Int.negSucc 20214455, Int.negSucc 21018319, Int.ofNat 15226697, Int.ofNat 1740803, Int.negSucc 5405084, Int.ofNat 1358996,
    Int.ofNat 746840, Int.negSucc 498341, Int.ofNat 92427, Int.ofNat 16477, Int.negSucc 8987, Int.ofNat 13328, Int.negSucc 15394, Int.ofNat 6628,
    Int.ofNat 1712, Int.negSucc 3319, Int.ofNat 1455, Int.ofNat 77, Int.negSucc 420, Int.ofNat 222, Int.negSucc 30, Int.negSucc 32,
    Int.ofNat 27, Int.negSucc 10, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2963085008, Int.ofNat 55835317519, Int.negSucc 215381276610, Int.ofNat 454818726212, Int.negSucc 639340924648, Int.ofNat 610072457063, Int.negSucc 346332705344, Int.ofNat 4153893427,
    Int.ofNat 224630904429, Int.negSucc 268566564478, Int.ofNat 191928828831, Int.negSucc 95737599373, Int.ofNat 34329339747, Int.negSucc 8796575572, Int.ofNat 1583171159, Int.negSucc 178250770,
    Int.ofNat 30267514, Int.negSucc 71398242, Int.ofNat 75940292, Int.negSucc 99249800, Int.ofNat 77032247, Int.negSucc 40037305, Int.negSucc 26322377, Int.ofNat 96421468,
    Int.negSucc 120926500, Int.ofNat 134433955, Int.negSucc 49469883, Int.negSucc 85629111, Int.ofNat 166345796, Int.negSucc 159071142, Int.ofNat 14472501, Int.ofNat 138515480,
    Int.negSucc 161647010, Int.ofNat 73102216, Int.ofNat 84166054, Int.negSucc 168508023, Int.ofNat 55614087, Int.ofNat 105779246, Int.negSucc 102398368, Int.negSucc 18004054,
    Int.ofNat 67671247, Int.negSucc 18828274, Int.negSucc 22847359, Int.ofNat 16477837, Int.ofNat 1709021, Int.negSucc 5903160, Int.ofNat 1701697, Int.ofNat 627894,
    Int.negSucc 542307, Int.ofNat 204108, Int.negSucc 45129, Int.negSucc 18579, Int.ofNat 44095, Int.negSucc 28586, Int.ofNat 2835, Int.ofNat 7991,
    Int.negSucc 5306, Int.ofNat 551, Int.ofNat 1177, Int.negSucc 797, Int.ofNat 147, Int.ofNat 113, Int.negSucc 107, Int.ofNat 43,
    Int.negSucc 6, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 218313566057, Int.negSucc 410517858080, Int.ofNat 288440332195, Int.negSucc 15945040943, Int.negSucc 346078348344, Int.ofNat 622394216300, Int.negSucc 667261517838, Int.ofNat 491051191721,
    Int.negSucc 235747748077, Int.ofNat 43897689910, Int.ofNat 36385899928, Int.negSucc 40430394184, Int.ofNat 21322530768, Int.negSucc 7197844069, Int.ofNat 1612754619, Int.negSucc 216852143,
    Int.negSucc 27880438, Int.ofNat 18021660, Int.ofNat 6396590, Int.negSucc 32072091, Int.ofNat 64422747, Int.negSucc 73093875, Int.ofNat 75601230, Int.negSucc 35433191,
    Int.negSucc 7042433, Int.ofNat 61537453, Int.negSucc 114297618, Int.ofNat 91022012, Int.negSucc 20188229, Int.negSucc 74796275, Int.ofNat 128781320, Int.negSucc 77613083,
    Int.negSucc 19267296, Int.ofNat 100040218, Int.negSucc 106095959, Int.ofNat 3694386, Int.ofNat 98755934, Int.negSucc 74291623, Int.negSucc 27372343, Int.ofNat 62751420,
    Int.negSucc 14826784, Int.negSucc 23639711, Int.ofNat 16690467, Int.ofNat 1611352, Int.negSucc 6219302, Int.ofNat 2143841, Int.ofNat 432922, Int.negSucc 651905,
    Int.ofNat 386627, Int.negSucc 101841, Int.negSucc 64604, Int.ofNat 88495, Int.negSucc 31977, Int.negSucc 11233, Int.ofNat 15196, Int.negSucc 3591,
    Int.negSucc 2801, Int.ofNat 2345, Int.negSucc 334, Int.negSucc 505, Int.ofNat 385, Int.negSucc 98, Int.negSucc 35, Int.ofNat 46,
    Int.negSucc 22, Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 82013493368, Int.negSucc 182700534092, Int.ofNat 226805064624, Int.negSucc 256431569178, Int.ofNat 216043253694, Int.negSucc 83316172985, Int.negSucc 92580899038, Int.ofNat 221230061942,
    Int.negSucc 246857064891, Int.ofNat 187628147643, Int.negSucc 103878410139, Int.ofNat 42062526450, Int.negSucc 12158436811, Int.ofNat 2397172769, Int.negSucc 306118695, Int.ofNat 32456042,
    Int.negSucc 37232527, Int.ofNat 53489362, Int.negSucc 40083283, Int.ofNat 36972125, Int.negSucc 12916672, Int.negSucc 12521765, Int.ofNat 40521975, Int.negSucc 58314064,
    Int.ofNat 55944295, Int.negSucc 48840189, Int.negSucc 355036, Int.ofNat 57233384, Int.negSucc 81108164, Int.ofNat 64291493, Int.ofNat 707163, Int.negSucc 61371772,
    Int.ofNat 78321220, Int.negSucc 44170655, Int.negSucc 31907180, Int.ofNat 80277120, Int.negSucc 42183660, Int.negSucc 34499420, Int.ofNat 53017082, Int.negSucc 8720596,
    Int.negSucc 23441788, Int.ofNat 15785845, Int.ofNat 1661621, Int.negSucc 6463018, Int.ofNat 2617741, Int.ofNat 292142, Int.negSucc 873007, Int.ofNat 594025,
    Int.negSucc 107159, Int.negSucc 146920, Int.ofNat 125662, Int.negSucc 17133, Int.negSucc 29942, Int.ofNat 17198, Int.ofNat 2223, Int.negSucc 6129,
    Int.ofNat 1995, Int.ofNat 930, Int.negSucc 1091, Int.ofNat 351, Int.ofNat 81, Int.negSucc 134, Int.ofNat 63, Int.negSucc 10,
    Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 94134115797, Int.ofNat 165687450059, Int.negSucc 74984185392, Int.negSucc 103290953377, Int.ofNat 311048540707, Int.negSucc 431102181828, Int.ofNat 390939262872, Int.negSucc 230581109012,
    Int.ofNat 59433862499, Int.ofNat 40103755109, Int.negSucc 60278755218, Int.ofNat 40474450360, Int.negSucc 17708824335, Int.ofNat 5357317142, Int.negSucc 1116450808, Int.ofNat 147601829,
    Int.negSucc 1103166, Int.ofNat 11521808, Int.negSucc 23349513, Int.ofNat 33702971, Int.negSucc 42505029, Int.ofNat 36351994, Int.negSucc 26312404, Int.ofNat 2045878,
    Int.ofNat 17662721, Int.negSucc 42063699, Int.ofNat 56573303, Int.negSucc 35823251, Int.negSucc 313330, Int.ofNat 40519375, Int.negSucc 57567125, Int.ofNat 37999994,
    Int.ofNat 2547508, Int.negSucc 45195640, Int.ofNat 53629557, Int.negSucc 12899149, Int.negSucc 36737975, Int.ofNat 39829062, Int.negSucc 1684542, Int.negSucc 22213507,
    Int.ofNat 13715628, Int.ofNat 2090382, Int.negSucc 6629278, Int.ofNat 2922914, Int.ofNat 321289, Int.negSucc 1169942, Int.ofNat 755536, Int.negSucc 37971,
    Int.negSucc 250568, Int.ofNat 138662, Int.ofNat 19801, Int.negSucc 48964, Int.ofNat 9841, Int.ofNat 12994, Int.negSucc 8308, Int.negSucc 950,
    Int.ofNat 3292, Int.negSucc 1416, Int.negSucc 224, Int.ofNat 536, Int.negSucc 256, Int.ofNat 17, Int.ofNat 52, Int.negSucc 38,
    Int.ofNat 13, Int.negSucc 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 70716274200, Int.ofNat 147338597698, Int.negSucc 151114691540, Int.ofNat 121679554555, Int.negSucc 39024474389, Int.negSucc 78967423736, Int.ofNat 180123813944, Int.negSucc 216639926252,
    Int.ofNat 182879329352, Int.negSucc 114144889804, Int.ofNat 52306175512, Int.negSucc 16670635061, Int.ofNat 3159443412, Int.negSucc 116434672, Int.negSucc 101135978, Int.ofNat 16177273,
    Int.ofNat 24625037, Int.negSucc 30349095, Int.ofNat 17586764, Int.negSucc 11200680, Int.negSucc 4577534, Int.ofNat 17997501, Int.negSucc 29478331, Int.ofNat 31407572,
    Int.negSucc 26680705, Int.ofNat 18705385, Int.ofNat 8113455, Int.negSucc 32394156, Int.ofNat 40397992, Int.negSucc 27948307, Int.ofNat 60915, Int.ofNat 24953578,
    Int.negSucc 38049908, Int.ofNat 25988905, Int.ofNat 7553545, Int.negSucc 33249681, Int.ofNat 25371703, Int.ofNat 4846403, Int.negSucc 19780581, Int.ofNat 10524882,
    Int.ofNat 2858691, Int.negSucc 6542868, Int.ofNat 2882823, Int.ofNat 547509, Int.negSucc 1457130, Int.ofNat 794031, Int.ofNat 110001, Int.negSucc 337140,
    Int.ofNat 104143, Int.ofNat 71446, Int.negSucc 53264, Int.negSucc 10519, Int.ofNat 23391, Int.negSucc 4955, Int.negSucc 6416, Int.ofNat 4778,
    Int.negSucc 321, Int.negSucc 1285, Int.ofNat 781, Int.negSucc 82, Int.negSucc 153, Int.ofNat 110, Int.negSucc 31, Int.negSucc 4,
    Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 43762725490, Int.negSucc 71685930736, Int.ofNat 11891939043, Int.ofNat 98294597415, Int.negSucc 216542984460, Int.ofNat 269536087915, Int.negSucc 220657188782, Int.ofNat 106525650341,
    Int.negSucc 495762803, Int.negSucc 50673033830, Int.ofNat 50868399469, Int.negSucc 30240064779, Int.ofNat 12355801917, Int.negSucc 3561995090, Int.ofNat 717391945, Int.negSucc 95207589,
    Int.ofNat 7703292, Int.negSucc 14355377, Int.ofNat 18826892, Int.negSucc 23028999, Int.ofNat 24155209, Int.negSucc 18000340, Int.ofNat 9308191, Int.ofNat 3342390,
    Int.negSucc 12311049, Int.ofNat 24971236, Int.negSucc 28535953, Int.ofNat 16772878, Int.ofNat 1471398, Int.negSucc 19226327, Int.ofNat 25568016, Int.negSucc 20900210,
    Int.ofNat 4029246, Int.ofNat 17233123, Int.negSucc 24896994, Int.ofNat 11929839, Int.ofNat 9251408, Int.negSucc 16060403, Int.ofNat 6703017, Int.ofNat 3657502,
    Int.negSucc 6025711, Int.ofNat 2423493, Int.ofNat 879085, Int.negSucc 1599032, Int.ofNat 678420, Int.ofNat 282676, Int.negSucc 365162, Int.ofNat 25603,
    Int.ofNat 119702, Int.negSucc 35746, Int.negSucc 40813, Int.ofNat 29503, Int.ofNat 4910, Int.negSucc 13697, Int.ofNat 4710, Int.ofNat 2369,
    Int.negSucc 2740, Int.ofNat 719, Int.ofNat 416, Int.negSucc 445, Int.ofNat 155, Int.ofNat 17, Int.negSucc 48, Int.ofNat 27,
    Int.negSucc 8, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc3_p6 : List (List Int) := [
  [
    Int.ofNat 45344176287, Int.negSucc 92996987579, Int.ofNat 89354744420, Int.negSucc 58451006368, Int.negSucc 8385399708, Int.ofNat 91235725320, Int.negSucc 151363566806, Int.ofNat 161074080541,
    Int.negSucc 124971034925, Int.ofNat 72049432824, Int.negSucc 29915377150, Int.ofNat 8009476489, Int.negSucc 812115094, Int.negSucc 298054493, Int.ofNat 143459103, Int.negSucc 21612146,
    Int.negSucc 14475717, Int.ofNat 16387530, Int.negSucc 8139422, Int.ofNat 3333514, Int.ofNat 5498415, Int.negSucc 12350272, Int.ofNat 17789596, Int.negSucc 16303791,
    Int.ofNat 14382102, Int.negSucc 9284029, Int.negSucc 4371594, Int.ofNat 16104482, Int.negSucc 20391500, Int.ofNat 13732986, Int.negSucc 3281612, Int.negSucc 7944065,
    Int.ofNat 16885556, Int.negSucc 14639612, Int.ofNat 1976482, Int.ofNat 10822918, Int.negSucc 11586460, Int.ofNat 2930030, Int.ofNat 4113241, Int.negSucc 4993036,
    Int.ofNat 1680638, Int.ofNat 1129060, Int.negSucc 1529193, Int.ofNat 458072, Int.ofNat 415338, Int.negSucc 312970, Int.negSucc 80571, Int.ofNat 141187,
    Int.ofNat 11032, Int.negSucc 73105, Int.ofNat 22473, Int.ofNat 22344, Int.negSucc 18963, Int.ofNat 395, Int.ofNat 6442, Int.negSucc 3256,
    Int.negSucc 402, Int.ofNat 1194, Int.negSucc 534, Int.negSucc 24, Int.ofNat 151, Int.negSucc 83, Int.ofNat 16, Int.ofNat 8,
    Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 26715966921, Int.ofNat 42977787716, Int.negSucc 3742408002, Int.negSucc 67958850902, Int.ofNat 143760296787, Int.negSucc 175639399984, Int.ofNat 140680291190, Int.negSucc 64315066093,
    Int.negSucc 4811836450, Int.ofNat 36728476253, Int.negSucc 35138037744, Int.ofNat 20498397244, Int.negSucc 8282916838, Int.ofNat 2369693320, Int.negSucc 475972322, Int.ofNat 63833764,
    Int.negSucc 6547014, Int.ofNat 9877689, Int.negSucc 11669251, Int.ofNat 13936216, Int.negSucc 13387862, Int.ofNat 10289954, Int.negSucc 4509032, Int.negSucc 1290821,
    Int.ofNat 5836905, Int.negSucc 13082165, Int.ofNat 14753175, Int.negSucc 10069572, Int.ofNat 856440, Int.ofNat 6750527, Int.negSucc 10522808, Int.ofNat 11325233,
    Int.negSucc 5453016, Int.negSucc 3844159, Int.ofNat 9719541, Int.negSucc 7016687, Int.negSucc 4713, Int.ofNat 3969271, Int.negSucc 3660416, Int.ofNat 909409,
    Int.ofNat 1182815, Int.negSucc 1270174, Int.ofNat 228222, Int.ofNat 443391, Int.negSucc 195616, Int.negSucc 168259, Int.ofNat 118348, Int.ofNat 74674,
    Int.negSucc 93874, Int.ofNat 611, Int.ofNat 43328, Int.negSucc 19797, Int.negSucc 8029, Int.ofNat 11128, Int.negSucc 2521, Int.negSucc 2513,
    Int.ofNat 2136, Int.negSucc 388, Int.negSucc 409, Int.ofNat 350, Int.negSucc 103, Int.negSucc 23, Int.ofNat 39, Int.negSucc 20,
    Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 23096886023, Int.ofNat 48578390299, Int.negSucc 49356965483, Int.ofNat 34769702931, Int.ofNat 2949293373, Int.negSucc 54135772653, Int.ofNat 94900764501, Int.negSucc 105251818662,
    Int.ofNat 84962615583, Int.negSucc 51257211552, Int.ofNat 22701549956, Int.negSucc 6902315326, Int.ofNat 1170154720, Int.ofNat 17803117, Int.negSucc 59418901, Int.ofNat 10698677,
    Int.ofNat 8884281, Int.negSucc 9420030, Int.ofNat 5130170, Int.negSucc 1882102, Int.negSucc 2323500, Int.ofNat 6461597, Int.negSucc 9419913, Int.ofNat 8239452,
    Int.negSucc 8488436, Int.ofNat 6224394, Int.negSucc 210866, Int.negSucc 6615896, Int.ofNat 9413832, Int.negSucc 7093200, Int.ofNat 4177514, Int.ofNat 521502,
    Int.negSucc 5476614, Int.ofNat 7114069, Int.negSucc 3368578, Int.negSucc 1805614, Int.ofNat 3397719, Int.negSucc 2299508, Int.ofNat 298823, Int.ofNat 1016897,
    Int.negSucc 939561, Int.ofNat 93240, Int.ofNat 369783, Int.negSucc 70477, Int.negSucc 203435, Int.ofNat 54559, Int.ofNat 137692, Int.negSucc 90859,
    Int.negSucc 37111, Int.ofNat 61813, Int.negSucc 11082, Int.negSucc 20796, Int.ofNat 13920, Int.ofNat 1138, Int.negSucc 5465, Int.ofNat 2391,
    Int.ofNat 478, Int.negSucc 977, Int.ofNat 408, Int.ofNat 28, Int.negSucc 120, Int.ofNat 65, Int.negSucc 12, Int.negSucc 5,
    Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 19886234326, Int.negSucc 33479092727, Int.ofNat 8501797233, Int.ofNat 39688521689, Int.negSucc 93946434055, Int.ofNat 121781110556, Int.negSucc 104873806328, Int.ofNat 56805064005,
    Int.negSucc 9058315313, Int.negSucc 16475037480, Int.ofNat 19541269991, Int.negSucc 12314073663, Int.ofNat 5212936377, Int.negSucc 1544053230, Int.ofNat 319731000, Int.negSucc 43578046,
    Int.ofNat 3633707, Int.negSucc 4563140, Int.ofNat 6096057, Int.negSucc 7515356, Int.ofNat 7371377, Int.negSucc 6630031, Int.ofNat 3345160, Int.negSucc 1143179,
    Int.negSucc 1382754, Int.ofNat 5140791, Int.negSucc 7184447, Int.ofNat 6245967, Int.negSucc 2205171, Int.negSucc 693207, Int.ofNat 3149185, Int.negSucc 4775133,
    Int.ofNat 4076921, Int.negSucc 778932, Int.negSucc 2467972, Int.ofNat 2561422, Int.negSucc 1217308, Int.negSucc 66569, Int.ofNat 770046, Int.negSucc 656736,
    Int.ofNat 66748, Int.ofNat 242551, Int.ofNat 6481, Int.negSucc 167367, Int.negSucc 24888, Int.ofNat 170172, Int.negSucc 59888, Int.negSucc 78267,
    Int.ofNat 69373, Int.ofNat 6679, Int.negSucc 34754, Int.ofNat 13443, Int.ofNat 7529, Int.negSucc 8848, Int.ofNat 1812, Int.ofNat 2065,
    Int.negSucc 1712, Int.ofNat 325, Int.ofNat 313, Int.negSucc 277, Int.ofNat 88, Int.ofNat 14, Int.negSucc 29, Int.ofNat 16,
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 5929029742, Int.negSucc 15063968302, Int.ofNat 22208566576, Int.negSucc 25706618457, Int.ofNat 16194577557, Int.ofNat 8514385553, Int.negSucc 37859881648, Int.ofNat 55639332795,
    Int.negSucc 53794857864, Int.ofNat 37922919702, Int.negSucc 19916016192, Int.ofNat 7705854616, Int.negSucc 2123411692, Int.ofNat 394051699, Int.negSucc 45609728, Int.ofNat 4283661,
    Int.negSucc 6118028, Int.ofNat 6095159, Int.negSucc 4229722, Int.ofNat 2138201, Int.negSucc 546482, Int.negSucc 2353930, Int.ofNat 3978768, Int.negSucc 3797453,
    Int.ofNat 4610069, Int.negSucc 4481279, Int.ofNat 2478656, Int.ofNat 1527848, Int.negSucc 3211974, Int.ofNat 3108692, Int.negSucc 2735512, Int.ofNat 1678320,
    Int.ofNat 473085, Int.negSucc 2419890, Int.ofNat 1826801, Int.negSucc 429872, Int.negSucc 302121, Int.ofNat 531163, Int.negSucc 457866, Int.ofNat 113411,
    Int.ofNat 136325, Int.ofNat 2389, Int.negSucc 88576, Int.negSucc 80970, Int.ofNat 160471, Int.negSucc 10876, Int.negSucc 110194, Int.ofNat 60038,
    Int.ofNat 32187, Int.negSucc 45270, Int.ofNat 6572, Int.ofNat 16430, Int.negSucc 10842, Int.negSucc 718, Int.ofNat 4256, Int.negSucc 2044,
    Int.negSucc 227, Int.ofNat 742, Int.negSucc 366, Int.ofNat 19, Int.ofNat 80, Int.negSucc 53, Int.ofNat 15, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 11939353465, Int.ofNat 21164745124, Int.negSucc 8500761962, Int.negSucc 19307494527, Int.ofNat 54788156916, Int.negSucc 78848460496, Int.ofNat 77071552540, Int.negSucc 52757507905,
    Int.ofNat 22665902197, Int.negSucc 1913432024, Int.negSucc 5673121170, Int.ofNat 5104520873, Int.negSucc 2520249136, Int.ofNat 821085525, Int.negSucc 182439575, Int.ofNat 25956475,
    Int.negSucc 1270077, Int.ofNat 901160, Int.negSucc 2574185, Int.ofNat 3228790, Int.negSucc 3683925, Int.ofNat 3876467, Int.negSucc 2544800, Int.ofNat 1711700,
    Int.negSucc 630989, Int.negSucc 722195, Int.ofNat 2651520, Int.negSucc 3098568, Int.ofNat 1984172, Int.negSucc 894844, Int.negSucc 79837, Int.ofNat 1043851,
    Int.negSucc 1840069, Int.ofNat 1142056, Int.ofNat 24183, Int.negSucc 428564, Int.ofNat 402923, Int.negSucc 320650, Int.ofNat 133380, Int.ofNat 85999,
    Int.negSucc 51471, Int.negSucc 6074, Int.negSucc 90021, Int.ofNat 109561, Int.ofNat 35283, Int.negSucc 116538, Int.ofNat 35708, Int.ofNat 55710,
    Int.negSucc 47818, Int.negSucc 5295, Int.ofNat 25602, Int.negSucc 10682, Int.negSucc 5099, Int.ofNat 6859, Int.negSucc 1839, Int.negSucc 1353,
    Int.ofNat 1369, Int.negSucc 376, Int.negSucc 176, Int.ofNat 211, Int.negSucc 85, Int.ofNat 1, Int.ofNat 19, Int.negSucc 12,
    Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 122791238, Int.ofNat 2880464939, Int.negSucc 10686533938, Int.ofNat 20818460917, Int.negSucc 25696156436, Int.ofNat 18465578983, Int.negSucc 984953512, Int.negSucc 16443524958,
    Int.ofNat 24257766250, Int.negSucc 21242009707, Int.ofNat 13119412060, Int.negSucc 5931280375, Int.ofNat 1961315333, Int.negSucc 468006970, Int.ofNat 79873462, Int.negSucc 10379645,
    Int.ofNat 3924326, Int.negSucc 3870256, Int.ofNat 3221488, Int.negSucc 2192210, Int.ofNat 1665270, Int.negSucc 7535, Int.negSucc 961525, Int.ofNat 1250349,
    Int.negSucc 1840386, Int.ofNat 2548615, Int.negSucc 2309721, Int.ofNat 545162, Int.ofNat 414035, Int.negSucc 761842, Int.ofNat 944640, Int.negSucc 1239369,
    Int.ofNat 680551, Int.ofNat 323316, Int.negSucc 497909, Int.ofNat 292687, Int.negSucc 178613, Int.ofNat 111581, Int.ofNat 82530, Int.negSucc 111017,
    Int.ofNat 38114, Int.negSucc 53065, Int.ofNat 45468, Int.ofNat 59481, Int.negSucc 96451, Int.ofNat 4255, Int.ofNat 69679, Int.negSucc 39478,
    Int.negSucc 20186, Int.ofNat 31490, Int.negSucc 6720, Int.negSucc 10584, Int.ofNat 8508, Int.negSucc 527, Int.negSucc 2822, Int.ofNat 1794,
    Int.negSucc 132, Int.negSucc 468, Int.ofNat 323, Int.negSucc 74, Int.negSucc 35, Int.ofNat 40, Int.negSucc 18, Int.ofNat 3,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4288705077, Int.negSucc 8133325114, Int.ofNat 4469294194, Int.ofNat 6006399421, Int.negSucc 22034509691, Int.ofNat 36203564403, Int.negSucc 40583376443, Int.ofNat 33468277163,
    Int.negSucc 20279226115, Int.ofNat 8370140347, Int.negSucc 1608435072, Int.negSucc 582973419, Int.ofNat 619747205, Int.negSucc 260506705, Int.ofNat 66699739, Int.negSucc 10351117,
    Int.ofNat 65826, Int.ofNat 468110, Int.ofNat 661957, Int.negSucc 822132, Int.ofNat 1233117, Int.negSucc 1549653, Int.ofNat 1255735, Int.negSucc 910232,
    Int.ofNat 713349, Int.negSucc 637769, Int.negSucc 394361, Int.ofNat 979614, Int.negSucc 950454, Int.ofNat 523413, Int.negSucc 423633, Int.ofNat 191375,
    Int.ofNat 387409, Int.negSucc 479943, Int.ofNat 227914, Int.negSucc 37073, Int.ofNat 25341, Int.ofNat 82457, Int.negSucc 121281, Int.ofNat 42018,
    Int.negSucc 627, Int.negSucc 7978, Int.ofNat 54021, Int.negSucc 56534, Int.negSucc 21047, Int.ofNat 67159, Int.negSucc 23559, Int.negSucc 32315,
    Int.ofNat 32280, Int.negSucc 229, Int.negSucc 15895, Int.ofNat 8868, Int.ofNat 1807, Int.negSucc 4518, Int.ofNat 1908, Int.ofNat 460,
    Int.negSucc 891, Int.ofNat 392, Int.ofNat 17, Int.negSucc 117, Int.ofNat 68, Int.negSucc 15, Int.negSucc 5, Int.ofNat 6,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc3_p7 : List (List Int) := [
  [
    Int.ofNat 2889332583, Int.negSucc 6660624598, Int.ofNat 9540013953, Int.negSucc 13881895809, Int.ofNat 16994675634, Int.negSucc 15652301177, Int.ofNat 9448451427, Int.negSucc 1640970035,
    Int.negSucc 3726847258, Int.ofNat 5100847920, Int.negSucc 3788774085, Int.ofNat 1925200203, Int.negSucc 698475449, Int.ofNat 181440597, Int.negSucc 33763006, Int.ofNat 4718399,
    Int.negSucc 1515275, Int.ofNat 1650341, Int.negSucc 1612331, Int.ofNat 1306095, Int.negSucc 1198273, Int.ofNat 640017, Int.negSucc 162157, Int.negSucc 71674,
    Int.ofNat 333831, Int.negSucc 795621, Int.ofNat 1073987, Int.negSucc 648720, Int.ofNat 251640, Int.negSucc 56349, Int.negSucc 58356, Int.ofNat 353848,
    Int.negSucc 399806, Int.ofNat 106854, Int.ofNat 39394, Int.negSucc 36875, Int.ofNat 59036, Int.negSucc 91450, Int.ofNat 15902, Int.ofNat 37381,
    Int.negSucc 29770, Int.ofNat 28304, Int.negSucc 15672, Int.negSucc 32898, Int.ofNat 50329, Int.negSucc 4483, Int.negSucc 37889, Int.ofNat 26649,
    Int.ofNat 7245, Int.negSucc 18897, Int.ofNat 7352, Int.ofNat 4415, Int.negSucc 5692, Int.ofNat 1594, Int.ofNat 1154, Int.negSucc 1244,
    Int.ofNat 383, Int.ofNat 142, Int.negSucc 198, Int.ofNat 88, Int.negSucc 6, Int.negSucc 16, Int.ofNat 12, Int.negSucc 4,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1521229183, Int.ofNat 3089797125, Int.negSucc 2676721947, Int.ofNat 762460166, Int.ofNat 2874501638, Int.negSucc 6938078922, Int.ofNat 9384349476, Int.negSucc 9049907677,
    Int.ofNat 6533704969, Int.negSucc 3508770363, Int.ofNat 1323383890, Int.negSucc 286861958, Int.negSucc 6715005, Int.ofNat 28305653, Int.negSucc 10129946, Int.ofNat 1634863,
    Int.ofNat 359635, Int.negSucc 588326, Int.ofNat 239096, Int.negSucc 220862, Int.ofNat 58335, Int.ofNat 141251, Int.negSucc 188433, Int.ofNat 187537,
    Int.negSucc 266414, Int.ofNat 470254, Int.negSucc 210601, Int.negSucc 32081, Int.ofNat 141970, Int.negSucc 56153, Int.ofNat 137825, Int.negSucc 192408,
    Int.ofNat 19179, Int.ofNat 82972, Int.negSucc 63846, Int.ofNat 15701, Int.negSucc 34000, Int.negSucc 6330, Int.ofNat 43173, Int.negSucc 24977,
    Int.negSucc 917, Int.ofNat 12466, Int.negSucc 28807, Int.ofNat 25836, Int.ofNat 10567, Int.negSucc 35115, Int.ofNat 16946, Int.ofNat 13368,
    Int.negSucc 19071, Int.ofNat 4467, Int.ofNat 6833, Int.negSucc 6192, Int.ofNat 858, Int.ofNat 1900, Int.negSucc 1469, Int.ofNat 257,
    Int.ofNat 305, Int.negSucc 266, Int.ofNat 83, Int.ofNat 15, Int.negSucc 30, Int.ofNat 15, Int.negSucc 3, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2000668241, Int.ofNat 4024594539, Int.negSucc 4100437842, Int.ofNat 4195971168, Int.negSucc 4167995289, Int.ofNat 3810538763, Int.negSucc 3034449860, Int.ofNat 1998585483,
    Int.negSucc 1025861831, Int.ofNat 369355155, Int.negSucc 64379293, Int.negSucc 16666296, Int.ofNat 15705130, Int.negSucc 5375035, Int.ofNat 1179694, Int.negSucc 173536,
    Int.ofNat 173873, Int.negSucc 234638, Int.ofNat 318795, Int.negSucc 249792, Int.ofNat 287043, Int.negSucc 208608, Int.ofNat 120632, Int.negSucc 77996,
    Int.ofNat 35666, Int.ofNat 36005, Int.negSucc 200860, Int.ofNat 155760, Int.negSucc 99505, Int.ofNat 43793, Int.negSucc 51693, Int.negSucc 20701,
    Int.ofNat 87588, Int.negSucc 36709, Int.ofNat 1117, Int.ofNat 8146, Int.negSucc 9830, Int.ofNat 26435, Int.negSucc 5214, Int.negSucc 18429,
    Int.ofNat 20574, Int.negSucc 15008, Int.ofNat 3402, Int.ofNat 18028, Int.negSucc 25654, Int.ofNat 5825, Int.ofNat 16481, Int.negSucc 16170,
    Int.ofNat 951, Int.ofNat 8318, Int.negSucc 5881, Int.negSucc 32, Int.ofNat 2488, Int.negSucc 1564, Int.ofNat 96, Int.ofNat 460,
    Int.negSucc 323, Int.ofNat 73, Int.ofNat 40, Int.negSucc 44, Int.ofNat 19, Int.negSucc 2, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 641111851, Int.negSucc 1258015076, Int.ofNat 1184536202, Int.negSucc 1058573681, Int.ofNat 877580020, Int.negSucc 651134832, Int.ofNat 411663539, Int.negSucc 206548643,
    Int.ofNat 71397521, Int.negSucc 8561805, Int.negSucc 7265729, Int.ofNat 5357540, Int.negSucc 1866289, Int.ofNat 453989, Int.negSucc 135380, Int.ofNat 138075,
    Int.negSucc 175664, Int.ofNat 204286, Int.negSucc 192176, Int.ofNat 185565, Int.negSucc 156813, Int.ofNat 105759, Int.negSucc 61186, Int.ofNat 13246,
    Int.ofNat 37714, Int.negSucc 100720, Int.ofNat 95803, Int.negSucc 62612, Int.ofNat 33729, Int.negSucc 25828, Int.negSucc 3200, Int.ofNat 31731,
    Int.negSucc 12175, Int.negSucc 11073, Int.ofNat 9654, Int.negSucc 998, Int.ofNat 1561, Int.ofNat 9616, Int.negSucc 20444, Int.ofNat 13274,
    Int.ofNat 318, Int.negSucc 10176, Int.ofNat 16998, Int.negSucc 13346, Int.negSucc 3338, Int.ofNat 16104, Int.negSucc 11213, Int.negSucc 2397,
    Int.ofNat 8661, Int.negSucc 4833, Int.negSucc 964, Int.ofNat 2840, Int.negSucc 1499, Int.negSucc 91, Int.ofNat 592, Int.negSucc 360,
    Int.ofNat 56, Int.ofNat 65, Int.negSucc 58, Int.ofNat 22, Int.negSucc 1, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 98794959, Int.ofNat 190601432, Int.negSucc 170376932, Int.ofNat 139330484, Int.negSucc 101612864, Int.ofNat 63297459, Int.negSucc 31128233, Int.ofNat 9918581,
    Int.negSucc 33654, Int.negSucc 2197098, Int.ofNat 1420971, Int.negSucc 501951, Int.ofNat 101463, Int.negSucc 28381, Int.ofNat 12046, Int.negSucc 45970,
    Int.ofNat 41619, Int.negSucc 67696, Int.ofNat 57386, Int.negSucc 73772, Int.ofNat 56372, Int.negSucc 50577, Int.ofNat 33875, Int.negSucc 8473,
    Int.negSucc 6518, Int.ofNat 28544, Int.negSucc 13958, Int.ofNat 27486, Int.negSucc 20215, Int.ofNat 21137, Int.negSucc 5984, Int.ofNat 4625,
    Int.negSucc 10227, Int.negSucc 3223, Int.ofNat 9391, Int.negSucc 13489, Int.ofNat 11723, Int.negSucc 11306, Int.ofNat 866, Int.ofNat 10032,
    Int.negSucc 13308, Int.ofNat 10194, Int.negSucc 2248, Int.negSucc 8431, Int.ofNat 12765, Int.negSucc 5612, Int.negSucc 4834, Int.ofNat 7879,
    Int.negSucc 3285, Int.negSucc 1786, Int.ofNat 2910, Int.negSucc 1279, Int.negSucc 291, Int.ofNat 684, Int.negSucc 370, Int.ofNat 32,
    Int.ofNat 88, Int.negSucc 69, Int.ofNat 24, Int.ofNat 0, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9708662, Int.negSucc 18411248, Int.ofNat 15585752, Int.negSucc 11560294, Int.ofNat 7184050, Int.negSucc 3393987, Int.ofNat 837684, Int.ofNat 335217,
    Int.negSucc 523839, Int.ofNat 310805, Int.negSucc 103940, Int.ofNat 15897, Int.ofNat 8083, Int.negSucc 1887, Int.ofNat 1759, Int.ofNat 12831,
    Int.negSucc 11347, Int.ofNat 25886, Int.negSucc 22767, Int.ofNat 31422, Int.negSucc 24271, Int.ofNat 22992, Int.negSucc 13982, Int.ofNat 2887,
    Int.ofNat 2201, Int.negSucc 12752, Int.ofNat 12216, Int.negSucc 21642, Int.ofNat 14631, Int.negSucc 10871, Int.ofNat 2409, Int.ofNat 2537,
    Int.negSucc 8574, Int.ofNat 15253, Int.negSucc 10540, Int.ofNat 5874, Int.ofNat 972, Int.negSucc 7328, Int.ofNat 11714, Int.negSucc 8875,
    Int.ofNat 2004, Int.ofNat 4825, Int.negSucc 9119, Int.ofNat 7798, Int.negSucc 726, Int.negSucc 5913, Int.ofNat 6216, Int.negSucc 1572,
    Int.negSucc 2355, Int.ofNat 2698, Int.negSucc 939, Int.negSucc 477, Int.ofNat 726, Int.negSucc 349, Int.ofNat 2, Int.ofNat 108,
    Int.negSucc 77, Int.ofNat 24, Int.ofNat 2, Int.negSucc 7, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 607309, Int.ofNat 1120956, Int.negSucc 863993, Int.ofNat 527288, Int.negSucc 204556, Int.negSucc 18201, Int.ofNat 114740, Int.negSucc 109619,
    Int.ofNat 64806, Int.negSucc 26082, Int.ofNat 8371, Int.negSucc 4870, Int.ofNat 4377, Int.negSucc 7054, Int.ofNat 6764, Int.negSucc 9653,
    Int.ofNat 7854, Int.negSucc 9755, Int.ofNat 6096, Int.negSucc 5552, Int.ofNat 763, Int.ofNat 1908, Int.negSucc 5773, Int.ofNat 8673,
    Int.negSucc 8728, Int.ofNat 9819, Int.negSucc 6541, Int.ofNat 4263, Int.ofNat 2356, Int.negSucc 5952, Int.ofNat 8798, Int.negSucc 9543,
    Int.ofNat 7730, Int.negSucc 3011, Int.negSucc 3651, Int.ofNat 7148, Int.negSucc 8839, Int.ofNat 7095, Int.negSucc 2014, Int.negSucc 3901,
    Int.ofNat 7087, Int.negSucc 6607, Int.ofNat 2806, Int.ofNat 2519, Int.negSucc 5609, Int.ofNat 4093, Int.negSucc 35, Int.negSucc 2579,
    Int.ofNat 2255, Int.negSucc 538, Int.negSucc 622, Int.ofNat 714, Int.negSucc 301, Int.negSucc 30, Int.ofNat 123, Int.negSucc 80,
    Int.ofNat 23, Int.ofNat 4, Int.negSucc 8, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9512, Int.negSucc 13479, Int.negSucc 1399, Int.ofNat 18012, Int.negSucc 30016, Int.ofNat 32612, Int.negSucc 27693, Int.ofNat 19362,
    Int.negSucc 12737, Int.ofNat 8971, Int.negSucc 7249, Int.ofNat 6083, Int.negSucc 4649, Int.ofNat 3183, Int.negSucc 1041, Int.negSucc 863,
    Int.ofNat 3424, Int.negSucc 5300, Int.ofNat 7510, Int.negSucc 8471, Int.ofNat 9108, Int.negSucc 8251, Int.ofNat 6531, Int.negSucc 3747,
    Int.ofNat 262, Int.ofNat 2942, Int.negSucc 6192, Int.ofNat 7954, Int.negSucc 8368, Int.ofNat 6436, Int.negSucc 3284, Int.negSucc 559,
    Int.ofNat 4537, Int.negSucc 7155, Int.ofNat 7166, Int.negSucc 4687, Int.ofNat 971, Int.ofNat 3185, Int.negSucc 5882, Int.ofNat 5634,
    Int.negSucc 2831, Int.negSucc 917, Int.ofNat 3840, Int.negSucc 4279, Int.ofNat 1980, Int.ofNat 1072, Int.negSucc 2447, Int.ofNat 1665,
    Int.negSucc 144, Int.negSucc 706, Int.ofNat 651, Int.negSucc 232, Int.negSucc 64, Int.ofNat 130, Int.negSucc 79, Int.ofNat 20,
    Int.ofNat 6, Int.negSucc 10, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p8 : List (List Int) := [
  [
    Int.ofNat 2660, Int.negSucc 5453, Int.ofNat 5548, Int.negSucc 5372, Int.ofNat 4553, Int.negSucc 3177, Int.ofNat 1592, Int.negSucc 113,
    Int.negSucc 930, Int.ofNat 1892, Int.negSucc 2566, Int.ofNat 3490, Int.negSucc 4056, Int.ofNat 4893, Int.negSucc 5147, Int.ofNat 5564,
    Int.negSucc 5191, Int.ofNat 4803, Int.negSucc 3572, Int.ofNat 2178, Int.negSucc 232, Int.negSucc 1805, Int.ofNat 3706, Int.negSucc 5338,
    Int.ofNat 5984, Int.negSucc 5963, Int.ofNat 4599, Int.negSucc 2512, Int.negSucc 389, Int.ofNat 3131, Int.negSucc 5150, Int.ofNat 5935,
    Int.negSucc 5112, Int.ofNat 2776, Int.ofNat 448, Int.negSucc 3224, Int.ofNat 4817, Int.negSucc 4584, Int.ofNat 2507, Int.ofNat 433,
    Int.negSucc 2780, Int.ofNat 3550, Int.negSucc 2494, Int.ofNat 273, Int.ofNat 1636, Int.negSucc 2026, Int.ofNat 1035, Int.ofNat 182,
    Int.negSucc 718, Int.ofNat 547, Int.negSucc 152, Int.negSucc 92, Int.ofNat 131, Int.negSucc 73, Int.ofNat 16, Int.ofNat 8,
    Int.negSucc 10, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2803, Int.negSucc 5591, Int.ofNat 5732, Int.negSucc 5846, Int.ofNat 6082, Int.negSucc 6234, Int.ofNat 6384, Int.negSucc 6372,
    Int.ofNat 6253, Int.negSucc 5963, Int.ofNat 5482, Int.negSucc 4822, Int.ofNat 3872, Int.negSucc 2765, Int.ofNat 1337, Int.ofNat 139,
    Int.negSucc 1826, Int.ofNat 3332, Int.negSucc 4763, Int.ofNat 5698, Int.negSucc 6173, Int.ofNat 5914, Int.negSucc 4943, Int.ofNat 3321,
    Int.negSucc 1163, Int.negSucc 1096, Int.ofNat 3236, Int.negSucc 4693, Int.ofNat 5256, Int.negSucc 4666, Int.ofNat 3072, Int.negSucc 834,
    Int.negSucc 1547, Int.ofNat 3392, Int.negSucc 4115, Int.ofNat 3507, Int.negSucc 1836, Int.negSucc 359, Int.ofNat 2205, Int.negSucc 2928,
    Int.ofNat 2327, Int.negSucc 817, Int.negSucc 806, Int.ofNat 1689, Int.negSucc 1439, Int.ofNat 465, Int.ofNat 402, Int.negSucc 661,
    Int.ofNat 419, Int.negSucc 73, Int.negSucc 112, Int.ofNat 124, Int.negSucc 63, Int.ofNat 10, Int.ofNat 10, Int.negSucc 11,
    Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 932, Int.ofNat 1876, Int.negSucc 1786, Int.ofNat 1703, Int.negSucc 1530, Int.ofNat 1315, Int.negSucc 1038, Int.ofNat 653,
    Int.negSucc 267, Int.negSucc 299, Int.ofNat 772, Int.negSucc 1483, Int.ofNat 1970, Int.negSucc 2706, Int.ofNat 3055, Int.negSucc 3587,
    Int.ofNat 3580, Int.negSucc 3616, Int.ofNat 3051, Int.negSucc 2381, Int.ofNat 1251, Int.ofNat 19, Int.negSucc 1343, Int.ofNat 2638,
    Int.negSucc 3421, Int.ofNat 3876, Int.negSucc 3444, Int.ofNat 2557, Int.negSucc 989, Int.negSucc 678, Int.ofNat 2207, Int.negSucc 3171,
    Int.ofNat 3254, Int.negSucc 2503, Int.ofNat 1025, Int.ofNat 584, Int.negSucc 1892, Int.ofNat 2412, Int.negSucc 2007, Int.ofNat 899,
    Int.ofNat 368, Int.negSucc 1240, Int.ofNat 1376, Int.negSucc 826, Int.ofNat 26, Int.ofNat 503, Int.negSucc 551, Int.ofNat 285,
    Int.negSucc 5, Int.negSucc 122, Int.ofNat 111, Int.negSucc 51, Int.ofNat 5, Int.ofNat 11, Int.negSucc 11, Int.ofNat 5,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1994, Int.ofNat 3962, Int.negSucc 4042, Int.ofNat 4071, Int.negSucc 4180, Int.ofNat 4234, Int.negSucc 4317, Int.ofNat 4340,
    Int.negSucc 4309, Int.ofNat 4215, Int.negSucc 3964, Int.ofNat 3652, Int.negSucc 3085, Int.ofNat 2482, Int.negSucc 1570, Int.ofNat 691,
    Int.ofNat 448, Int.negSucc 1430, Int.ofNat 2491, Int.negSucc 3232, Int.ofNat 3772, Int.negSucc 3874, Int.ofNat 3538, Int.negSucc 2808,
    Int.ofNat 1638, Int.negSucc 359, Int.negSucc 1036, Int.ofNat 2111, Int.negSucc 2830, Int.ofNat 2929, Int.negSucc 2449, Int.ofNat 1484,
    Int.negSucc 238, Int.negSucc 935, Int.ofNat 1768, Int.negSucc 2000, Int.ofNat 1626, Int.negSucc 776, Int.negSucc 201, Int.ofNat 934,
    Int.negSucc 1168, Int.ofNat 888, Int.negSucc 304, Int.negSucc 246, Int.ofNat 498, Int.negSucc 411, Int.ofNat 161, Int.ofNat 46,
    Int.negSucc 120, Int.ofNat 93, Int.negSucc 37, Int.negSucc 0, Int.ofNat 12, Int.negSucc 10, Int.ofNat 5, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1237, Int.negSucc 2480, Int.ofNat 2437, Int.negSucc 2395, Int.ofNat 2307, Int.negSucc 2189, Int.ofNat 2035, Int.negSucc 1802,
    Int.ofNat 1552, Int.negSucc 1166, Int.ofNat 801, Int.negSucc 251, Int.negSucc 214, Int.ofNat 874, Int.negSucc 1357, Int.ofNat 1983,
    Int.negSucc 2317, Int.ofNat 2674, Int.negSucc 2652, Int.ofNat 2505, Int.negSucc 1996, Int.ofNat 1285, Int.negSucc 404, Int.negSucc 591,
    Int.ofNat 1406, Int.negSucc 2103, Int.ofNat 2298, Int.negSucc 2185, Int.ofNat 1554, Int.negSucc 705, Int.negSucc 269, Int.ofNat 1105,
    Int.negSucc 1576, Int.ofNat 1636, Int.negSucc 1222, Int.ofNat 556, Int.ofNat 192, Int.negSucc 752, Int.ofNat 972, Int.negSucc 814,
    Int.ofNat 401, Int.ofNat 57, Int.negSucc 363, Int.ofNat 416, Int.negSucc 268, Int.ofNat 61, Int.ofNat 77, Int.negSucc 109,
    Int.ofNat 73, Int.negSucc 24, Int.negSucc 4, Int.ofNat 12, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 921, Int.negSucc 1820, Int.ofNat 1887, Int.negSucc 1914, Int.ofNat 2011, Int.negSucc 2077, Int.ofNat 2173, Int.negSucc 2255,
    Int.ofNat 2302, Int.negSucc 2357, Int.ofNat 2295, Int.negSucc 2267, Int.ofNat 2032, Int.negSucc 1862, Int.ofNat 1419, Int.negSucc 1076,
    Int.ofNat 455, Int.ofNat 20, Int.negSucc 685, Int.ofNat 1162, Int.negSucc 1644, Int.ofNat 1917, Int.negSucc 1985, Int.ofNat 1879,
    Int.negSucc 1456, Int.ofNat 972, Int.negSucc 249, Int.negSucc 358, Int.ofNat 960, Int.negSucc 1298, Int.ofNat 1396, Int.negSucc 1220,
    Int.ofNat 787, Int.negSucc 259, Int.negSucc 290, Int.ofNat 664, Int.negSucc 816, Int.ofNat 696, Int.negSucc 393, Int.ofNat 32,
    Int.ofNat 246, Int.negSucc 357, Int.ofNat 298, Int.negSucc 142, Int.negSucc 9, Int.ofNat 89, Int.negSucc 91, Int.ofNat 52,
    Int.negSucc 13, Int.negSucc 7, Int.ofNat 11, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1245, Int.ofNat 2487, Int.negSucc 2487, Int.ofNat 2477, Int.negSucc 2462, Int.ofNat 2421, Int.negSucc 2365, Int.ofNat 2256,
    Int.negSucc 2116, Int.ofNat 1897, Int.negSucc 1634, Int.ofNat 1269, Int.negSucc 865, Int.ofNat 363, Int.ofNat 144, Int.negSucc 703,
    Int.ofNat 1197, Int.negSucc 1649, Int.ofNat 1939, Int.negSucc 2080, Int.ofNat 1991, Int.negSucc 1695, Int.ofNat 1204, Int.negSucc 570,
    Int.negSucc 89, Int.ofNat 713, Int.negSucc 1141, Int.ofNat 1361, Int.negSucc 1285, Int.ofNat 996, Int.negSucc 541, Int.ofNat 48,
    Int.ofNat 366, Int.negSucc 634, Int.ofNat 693, Int.negSucc 580, Int.ofNat 335, Int.negSucc 55, Int.negSucc 175, Int.ofNat 290,
    Int.negSucc 279, Int.ofNat 176, Int.negSucc 46, Int.negSucc 49, Int.ofNat 85, Int.negSucc 70, Int.ofNat 34, Int.negSucc 4,
    Int.negSucc 9, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 34, Int.negSucc 86, Int.ofNat 44, Int.negSucc 30, Int.negSucc 32, Int.ofNat 82, Int.negSucc 160, Int.ofNat 251,
    Int.negSucc 335, Int.ofNat 463, Int.negSucc 536, Int.ofNat 686, Int.negSucc 722, Int.ofNat 861, Int.negSucc 826, Int.ofNat 903,
    Int.negSucc 768, Int.ofNat 730, Int.negSucc 491, Int.ofNat 317, Int.negSucc 21, Int.negSucc 241, Int.ofNat 486, Int.negSucc 714,
    Int.ofNat 777, Int.negSucc 826, Int.ofNat 647, Int.negSucc 468, Int.ofNat 141, Int.ofNat 135, Int.negSucc 385, Int.ofNat 533,
    Int.negSucc 532, Int.ofNat 441, Int.negSucc 237, Int.ofNat 36, Int.ofNat 145, Int.negSucc 237, Int.ofNat 244, Int.negSucc 175,
    Int.ofNat 75, Int.ofNat 14, Int.negSucc 65, Int.ofNat 71, Int.negSucc 48, Int.ofNat 19, Int.ofNat 1, Int.negSucc 9,
    Int.ofNat 9, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_p9 : List (List Int) := [
  [
    Int.ofNat 800, Int.negSucc 1587, Int.ofNat 1611, Int.negSucc 1610, Int.ofNat 1635, Int.negSucc 1635, Int.ofNat 1638, Int.negSucc 1617,
    Int.ofNat 1566, Int.negSucc 1496, Int.ofNat 1358, Int.negSucc 1209, Int.ofNat 959, Int.negSucc 720, Int.ofNat 367, Int.negSucc 63,
    Int.negSucc 328, Int.ofNat 620, Int.negSucc 932, Int.ofNat 1102, Int.negSucc 1201, Int.ofNat 1157, Int.negSucc 985, Int.ofNat 733,
    Int.negSucc 377, Int.ofNat 56, Int.ofNat 274, Int.negSucc 473, Int.ofNat 594, Int.negSucc 579, Int.ofNat 476, Int.negSucc 317,
    Int.ofNat 130, Int.ofNat 28, Int.negSucc 153, Int.ofNat 210, Int.negSucc 212, Int.ofNat 158, Int.negSucc 82, Int.ofNat 6,
    Int.ofNat 44, Int.negSucc 62, Int.ofNat 53, Int.negSucc 30, Int.ofNat 7, Int.ofNat 5, Int.negSucc 9, Int.ofNat 7,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 585, Int.ofNat 1174, Int.negSucc 1164, Int.ofNat 1158, Int.negSucc 1138, Int.ofNat 1111, Int.negSucc 1068, Int.ofNat 1003,
    Int.negSucc 920, Int.ofNat 799, Int.negSucc 661, Int.ofNat 472, Int.negSucc 279, Int.ofNat 33, Int.ofNat 189, Int.negSucc 445,
    Int.ofNat 638, Int.negSucc 823, Int.ofNat 902, Int.negSucc 928, Int.ofNat 833, Int.negSucc 664, Int.ofNat 418, Int.negSucc 130,
    Int.negSucc 136, Int.ofNat 374, Int.negSucc 493, Int.ofNat 536, Int.negSucc 448, Int.ofNat 309, Int.negSucc 128, Int.negSucc 32,
    Int.ofNat 140, Int.negSucc 196, Int.ofNat 184, Int.negSucc 142, Int.ofNat 76, Int.negSucc 15, Int.negSucc 30, Int.ofNat 51,
    Int.negSucc 50, Int.ofNat 34, Int.negSucc 15, Int.ofNat 0, Int.ofNat 6, Int.negSucc 7, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 33, Int.ofNat 56, Int.negSucc 76, Int.ofNat 77, Int.negSucc 103, Int.ofNat 117, Int.negSucc 145, Int.ofNat 173,
    Int.negSucc 198, Int.ofNat 239, Int.negSucc 251, Int.ofNat 297, Int.negSucc 288, Int.ofNat 328, Int.negSucc 286, Int.ofNat 303,
    Int.negSucc 225, Int.ofNat 206, Int.negSucc 101, Int.ofNat 44, Int.ofNat 60, Int.negSucc 136, Int.ofNat 200, Int.negSucc 257,
    Int.ofNat 247, Int.negSucc 251, Int.ofNat 169, Int.negSucc 116, Int.ofNat 11, Int.ofNat 56, Int.negSucc 116, Int.ofNat 145,
    Int.negSucc 132, Int.ofNat 108, Int.negSucc 55, Int.ofNat 14, Int.ofNat 24, Int.negSucc 41, Int.ofNat 44, Int.negSucc 34,
    Int.ofNat 19, Int.negSucc 5, Int.negSucc 3, Int.ofNat 7, Int.negSucc 6, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 374, Int.negSucc 740, Int.ofNat 751, Int.negSucc 746, Int.ofNat 754, Int.negSucc 748, Int.ofNat 742, Int.negSucc 725,
    Int.ofNat 692, Int.negSucc 652, Int.ofNat 577, Int.negSucc 502, Int.ofNat 377, Int.negSucc 267, Int.ofNat 100, Int.ofNat 29,
    Int.negSucc 203, Int.ofNat 316, Int.negSucc 441, Int.ofNat 491, Int.negSucc 513, Int.ofNat 470, Int.negSucc 375, Int.ofNat 259,
    Int.negSucc 103, Int.negSucc 16, Int.ofNat 137, Int.negSucc 188, Int.ofNat 212, Int.negSucc 184, Int.ofNat 136, Int.negSucc 82,
    Int.ofNat 28, Int.ofNat 6, Int.negSucc 32, Int.ofNat 40, Int.negSucc 41, Int.ofNat 32, Int.negSucc 20, Int.ofNat 8,
    Int.ofNat 0, Int.negSucc 5, Int.ofNat 6, Int.negSucc 4, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 328, Int.ofNat 655, Int.negSucc 653, Int.ofNat 649, Int.negSucc 642, Int.ofNat 629, Int.negSucc 608, Int.ofNat 578,
    Int.negSucc 533, Int.ofNat 476, Int.negSucc 399, Int.ofNat 307, Int.negSucc 196, Int.ofNat 76, Int.ofNat 55, Int.negSucc 181,
    Int.ofNat 300, Int.negSucc 392, Int.ofNat 450, Int.negSucc 465, Int.ofNat 430, Int.negSucc 352, Int.ofNat 234, Int.negSucc 102,
    Int.negSucc 29, Int.ofNat 134, Int.negSucc 198, Int.ofNat 214, Int.negSucc 183, Int.ofNat 127, Int.negSucc 59, Int.ofNat 4,
    Int.ofNat 31, Int.negSucc 45, Int.ofNat 42, Int.negSucc 33, Int.ofNat 21, Int.negSucc 9, Int.ofNat 1, Int.ofNat 3,
    Int.negSucc 5, Int.ofNat 4, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 127, Int.negSucc 257, Int.ofNat 251, Int.negSucc 250, Int.ofNat 240, Int.negSucc 232, Int.ofNat 217, Int.negSucc 198,
    Int.ofNat 174, Int.negSucc 141, Int.ofNat 107, Int.negSucc 59, Int.ofNat 16, Int.ofNat 41, Int.negSucc 84, Int.ofNat 140,
    Int.negSucc 169, Int.ofNat 202, Int.negSucc 201, Int.ofNat 194, Int.negSucc 156, Int.ofNat 109, Int.negSucc 48, Int.negSucc 14,
    Int.ofNat 62, Int.negSucc 102, Int.ofNat 106, Int.negSucc 101, Int.ofNat 67, Int.negSucc 33, Int.negSucc 1, Int.ofNat 24,
    Int.negSucc 32, Int.ofNat 31, Int.negSucc 20, Int.ofNat 12, Int.negSucc 2, Int.negSucc 1, Int.ofNat 4, Int.negSucc 4,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 26, Int.negSucc 49, Int.ofNat 54, Int.negSucc 53, Int.ofNat 58, Int.negSucc 59, Int.ofNat 63, Int.negSucc 66,
    Int.ofNat 68, Int.negSucc 71, Int.ofNat 69, Int.negSucc 71, Int.ofNat 62, Int.negSucc 62, Int.ofNat 45, Int.negSucc 41,
    Int.ofNat 17, Int.negSucc 9, Int.negSucc 14, Int.ofNat 24, Int.negSucc 40, Int.ofNat 47, Int.negSucc 49, Int.ofNat 49,
    Int.negSucc 36, Int.ofNat 29, Int.negSucc 8, Int.ofNat 0, Int.ofNat 14, Int.negSucc 18, Int.ofNat 21, Int.negSucc 19,
    Int.ofNat 12, Int.negSucc 8, Int.ofNat 1, Int.ofNat 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 81, Int.ofNat 160, Int.negSucc 162, Int.ofNat 160, Int.negSucc 161, Int.ofNat 158, Int.negSucc 155, Int.ofNat 150,
    Int.negSucc 140, Int.ofNat 130, Int.negSucc 111, Int.ofNat 93, Int.negSucc 65, Int.ofNat 40, Int.negSucc 4, Int.negSucc 22,
    Int.ofNat 58, Int.negSucc 79, Int.ofNat 101, Int.negSucc 106, Int.ofNat 105, Int.negSucc 90, Int.ofNat 66, Int.negSucc 39,
    Int.ofNat 6, Int.ofNat 16, Int.negSucc 36, Int.ofNat 41, Int.negSucc 40, Int.ofNat 29, Int.negSucc 17, Int.ofNat 6,
    Int.ofNat 1, Int.negSucc 4, Int.ofNat 5, Int.negSucc 4, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc3_M : List (List Int) := st_LL_ccc3_p0 ++ st_LL_ccc3_p1 ++ st_LL_ccc3_p2 ++ st_LL_ccc3_p3 ++ st_LL_ccc3_p4 ++ st_LL_ccc3_p5 ++ st_LL_ccc3_p6 ++ st_LL_ccc3_p7 ++ st_LL_ccc3_p8 ++ st_LL_ccc3_p9
private def st_LL_ccc3 : List (List Int) × Nat := (st_LL_ccc3_M, 1383449535112332)
private theorem cert_LL_ccc3_s0 :
    bsCheckConv80Slice (bsPrepC2 true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 0 (st_LL_ccc3).1 1292367640056112 = true := by decide +kernel
private theorem cert_LL_ccc3_s1 :
    bsCheckConv80Slice (bsPrepC2 true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 16 (st_LL_ccc3).1 96168716040 = true := by decide +kernel
private theorem cert_LL_ccc3_s2 :
    bsCheckConv80Slice (bsPrepC2 true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 32 (st_LL_ccc3).1 4311888360 = true := by decide +kernel
private theorem cert_LL_ccc3_s3 :
    bsCheckConv80Slice (bsPrepC2 true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 48 (st_LL_ccc3).1 19094627 = true := by decide +kernel
private theorem cert_LL_ccc3_s4 :
    bsCheckConv80Slice (bsPrepC2 true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 64 (st_LL_ccc3).1 124898 = true := by decide +kernel
private theorem cert_LL_ccc3_sj :
    bsCheckConv80Join (bsPrepC2 true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_ccc3 1292367640056112 96168716040 4311888360 19094627 124898 = true := by decide +kernel

private theorem cert_LL_ccc3 :
    bTube2DEq (fStageC2Chunk true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc3 = true :=
  cert_fStageC2Chunk_split5 true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs st_LL_ccc3
    1292367640056112 96168716040 4311888360 19094627 124898 cert_LL_ccc3_s0 cert_LL_ccc3_s1 cert_LL_ccc3_s2 cert_LL_ccc3_s3 cert_LL_ccc3_s4 cert_LL_ccc3_sj
private def st_LL_cc0_p0 : List (List Int) := [
  [
    Int.negSucc 4321686014721154353937, Int.ofNat 21317727639959885824910, Int.negSucc 48781031221652858615853, Int.ofNat 68747801596606014369273, Int.negSucc 66110986068211834886185, Int.ofNat 43584021516042221972518, Int.negSucc 16180192452404965289970, Int.negSucc 2417131657340142550144,
    Int.ofNat 8405345547569112066172, Int.negSucc 6315180088702868279629, Int.ofNat 2393920632724897421975, Int.negSucc 9746031879921068790, Int.negSucc 600543874305431966794, Int.ofNat 413876745506983481824, Int.negSucc 159615023828369695506, Int.ofNat 38789582903938862379,
    Int.negSucc 5968383748665328264, Int.ofNat 635965306902732720, Int.negSucc 5714172721395078, Int.negSucc 32919178996352767, Int.negSucc 6180056874450538, Int.ofNat 4442653781374445, Int.ofNat 2731620614568039, Int.negSucc 3389962627134,
    Int.negSucc 666325243861257, Int.negSucc 296275351230126, Int.ofNat 71777882412638, Int.ofNat 118670045505197, Int.ofNat 29073022767299, Int.negSucc 11526688825564, Int.negSucc 28692521956114, Int.negSucc 9973432404556,
    Int.ofNat 11954595247436, Int.negSucc 1809768746208, Int.ofNat 2057568333362, Int.ofNat 11262425258469, Int.negSucc 6603599593503, Int.negSucc 11156677630753, Int.ofNat 4720735850514, Int.ofNat 6746523075197,
    Int.negSucc 1896376830876, Int.negSucc 2736178734737, Int.ofNat 560847454720, Int.ofNat 555675861516, Int.negSucc 455371610064, Int.ofNat 181007325507, Int.ofNat 702655337488, Int.negSucc 178017698589,
    Int.negSucc 852358549613, Int.negSucc 95856854018, Int.ofNat 813064530379, Int.ofNat 400239419045, Int.negSucc 567725246072, Int.negSucc 597172155560, Int.ofNat 140028845205, Int.ofNat 521653873412,
    Int.ofNat 281569993272, Int.negSucc 108786263438, Int.negSucc 311480136493, Int.negSucc 213577062585, Int.ofNat 3382062192, Int.ofNat 96803020611, Int.ofNat 94878103110, Int.ofNat 53380610934,
    Int.ofNat 6266404776, Int.negSucc 10282274798, Int.negSucc 13234744475, Int.negSucc 9785196557, Int.negSucc 4840606397, Int.negSucc 2437805595, Int.negSucc 818882000, Int.negSucc 328009563,
    Int.negSucc 82235183, Int.negSucc 27649643, Int.negSucc 5342656, Int.negSucc 1547662, Int.negSucc 229721, Int.negSucc 56894, Int.negSucc 5705, Int.negSucc 1032
],
  [
    Int.ofNat 36975517218228950968031, Int.negSucc 86243576713698072727992, Int.ofNat 110589489371146393986152, Int.negSucc 121211124930707226383614, Int.ofNat 102544631636207582295905, Int.negSucc 61564566714842212482352, Int.ofNat 19375571542519450424989, Int.ofNat 6779518872514585081344,
    Int.negSucc 13836010421372585188886, Int.ofNat 9637415572766458270446, Int.negSucc 3456925313727669697223, Int.negSucc 82671513269310860322, Int.ofNat 917754504388487871533, Int.negSucc 603240571118254033652, Int.ofNat 222125972201057553753, Int.negSucc 49981000421361411723,
    Int.ofNat 6638727884378340557, Int.negSucc 596509286226681881, Int.negSucc 31586185136626607, Int.ofNat 62931885894409141, Int.ofNat 11306447392588052, Int.negSucc 8773297597083670, Int.negSucc 5358780992297576, Int.ofNat 119145643395973,
    Int.ofNat 1446806471804207, Int.ofNat 544238214382636, Int.negSucc 158239974382336, Int.negSucc 247489499065902, Int.negSucc 70952433747775, Int.ofNat 78582110163935, Int.ofNat 37231612847389, Int.negSucc 10193029399504,
    Int.negSucc 7377639349963, Int.negSucc 23229987554557, Int.ofNat 7178171555840, Int.ofNat 32131177224191, Int.negSucc 9743077533826, Int.negSucc 24623583713943, Int.ofNat 6562013870575, Int.ofNat 13028878263673,
    Int.negSucc 2427723240199, Int.negSucc 4518252030377, Int.ofNat 715618147019, Int.ofNat 317407273016, Int.negSucc 883416750161, Int.ofNat 906048859892, Int.ofNat 1493424833546, Int.negSucc 738367968940,
    Int.negSucc 1798728650154, Int.ofNat 121305405922, Int.ofNat 1643046399467, Int.ofNat 566769939582, Int.negSucc 1075920585465, Int.negSucc 1062147882148, Int.ofNat 182587597619, Int.ofNat 1016292227386,
    Int.ofNat 651003397276, Int.negSucc 272591025410, Int.negSucc 643155621706, Int.negSucc 378708505413, Int.negSucc 20264396813, Int.ofNat 197772003690, Int.ofNat 200161420619, Int.ofNat 94664618171,
    Int.ofNat 18262292893, Int.negSucc 22247069392, Int.negSucc 27196251712, Int.negSucc 18333559153, Int.negSucc 10499372900, Int.negSucc 4365006168, Int.negSucc 1841823994, Int.negSucc 565184801,
    Int.negSucc 191823751, Int.negSucc 45777275, Int.negSucc 12978420, Int.negSucc 2450998, Int.negSucc 586092, Int.negSucc 84851, Int.negSucc 16028, Int.negSucc 1234
],
  [
    Int.negSucc 65229126914837832926561, Int.ofNat 116533451806221687972837, Int.negSucc 81472306463285272772803, Int.ofNat 40837872810851910836958, Int.negSucc 9197079316687528021539, Int.negSucc 7200744319263565641611, Int.ofNat 10769963010052848631720, Int.negSucc 7853869186532908997713,
    Int.ofNat 3837245227196716415261, Int.negSucc 1183041458055142183762, Int.ofNat 82757959587333659675, Int.ofNat 128829247699385364971, Int.negSucc 54889363930612225723, Int.negSucc 17478331050636606989, Int.ofNat 31719116308003925688, Int.negSucc 17922156224595604891,
    Int.ofNat 5298404261805074758, Int.negSucc 707051450059375679, Int.ofNat 70071175307366721, Int.negSucc 44458054509225583, Int.negSucc 10184459620746209, Int.ofNat 8692623855740303, Int.ofNat 5015114247704557, Int.negSucc 550033516631985,
    Int.negSucc 1644082860057058, Int.negSucc 563065883565620, Int.ofNat 317976538478502, Int.ofNat 343003379443965, Int.ofNat 49536748003512, Int.negSucc 79697636030033, Int.negSucc 92281901049691, Int.negSucc 14705082864034,
    Int.ofNat 43548841234921, Int.ofNat 7418670590895, Int.ofNat 2963550768854, Int.ofNat 14574836645075, Int.negSucc 18539710968131, Int.negSucc 20384130550828, Int.ofNat 13637281313021, Int.ofNat 14613613098302,
    Int.negSucc 5322507074927, Int.negSucc 7010143081916, Int.ofNat 985022371111, Int.ofNat 2071763160304, Int.negSucc 204453055019, Int.negSucc 18242938308, Int.ofNat 695920926804, Int.negSucc 295286282660,
    Int.negSucc 1155729312837, Int.negSucc 153474204990, Int.ofNat 1237194078804, Int.ofNat 795497307138, Int.negSucc 886999377572, Int.negSucc 1273127127459, Int.ofNat 161470413219, Int.ofNat 1185444262256,
    Int.ofNat 572767612388, Int.negSucc 340136612880, Int.negSucc 579322434375, Int.negSucc 394466866097, Int.negSucc 22665799854, Int.ofNat 217066630276, Int.ofNat 189043535941, Int.ofNat 95052528714,
    Int.ofNat 17744519740, Int.negSucc 24163770916, Int.negSucc 26187530124, Int.negSucc 18630202433, Int.negSucc 10142010191, Int.negSucc 4347657099, Int.negSucc 1775300705, Int.negSucc 556446938,
    Int.negSucc 183885263, Int.negSucc 44717473, Int.negSucc 12347769, Int.negSucc 2377580, Int.negSucc 552999, Int.negSucc 81266, Int.negSucc 15007, Int.negSucc 1092
],
  [
    Int.negSucc 9573820661155672225084, Int.ofNat 40992009640400941383418, Int.negSucc 88024383241910502479214, Int.ofNat 121478103883551787664542, Int.negSucc 115694371050822077805350, Int.ofNat 76245475967675473347632, Int.negSucc 29396214747216020077092, Int.negSucc 1860035367945331445783,
    Int.ofNat 11877951494188072622201, Int.negSucc 8780624188325201753942, Int.ofNat 2923130404601384052283, Int.ofNat 449599709802812194722, Int.negSucc 1144642590928694141684, Int.ofNat 729683018235613079544, Int.negSucc 284556187499944546434, Int.ofNat 73795231780295533825,
    Int.negSucc 11993108781665010173, Int.ofNat 840224221233606005, Int.ofNat 39892512219549644, Int.ofNat 13192981166547706, Int.ofNat 7821195653223097, Int.negSucc 7158309154718441, Int.negSucc 4652891469955862, Int.ofNat 722508649973591,
    Int.ofNat 1876364231524712, Int.ofNat 552438535708669, Int.negSucc 391200618597609, Int.negSucc 420778234680556, Int.negSucc 71487577815343, Int.ofNat 160774595353841, Int.ofNat 91457418336583, Int.negSucc 11082057440811,
    Int.negSucc 37150359140864, Int.negSucc 42521277985548, Int.ofNat 11705779362966, Int.ofNat 42566935486177, Int.negSucc 5614077683148, Int.negSucc 25093842391822, Int.ofNat 3303565174073, Int.ofNat 9830469861394,
    Int.negSucc 1799641255589, Int.negSucc 1618981175329, Int.ofNat 1572187511483, Int.negSucc 1320280099722, Int.negSucc 2097791976001, Int.ofNat 1624475204733, Int.ofNat 2562100014751, Int.negSucc 1015355474123,
    Int.negSucc 2641796693753, Int.ofNat 260667926416, Int.ofNat 2320176355638, Int.ofNat 409721983595, Int.negSucc 1606956862550, Int.negSucc 856706634797, Int.ofNat 526521495847, Int.ofNat 815495054730,
    Int.ofNat 543422825494, Int.negSucc 152407131413, Int.negSucc 717196939833, Int.negSucc 395480372076, Int.ofNat 62789966861, Int.ofNat 172733953628, Int.ofNat 194505148951, Int.ofNat 103465750244,
    Int.ofNat 3229531330, Int.negSucc 18909081981, Int.negSucc 27367846815, Int.negSucc 18969362936, Int.negSucc 9006158635, Int.negSucc 4773332521, Int.negSucc 1425743114, Int.negSucc 643876099,
    Int.negSucc 135018729, Int.negSucc 54232395, Int.negSucc 8252589, Int.negSucc 3028752, Int.negSucc 328101, Int.negSucc 111283, Int.negSucc 6642, Int.negSucc 2082
],
  [
    Int.ofNat 121473882521072182432583, Int.negSucc 244279637804916215874473, Int.ofNat 237719369588740334598437, Int.negSucc 204271157959101147311095, Int.ofNat 140046480683111401691020, Int.negSucc 64508164306288000872900, Int.ofNat 5523179996128199542816, Int.ofNat 21833598685005888592857,
    Int.negSucc 22471307077499081796979, Int.ofNat 11801355544352792969044, Int.negSucc 2402949356035272112576, Int.negSucc 1588930086705443306105, Int.ofNat 1817066729984780932965, Int.negSucc 942790852816624925157, Int.ofNat 303859381739464411605, Int.negSucc 58920530398099397014,
    Int.ofNat 4619424037120635640, Int.ofNat 593247170495831711, Int.negSucc 148011336148239020, Int.ofNat 2888208793235945, Int.negSucc 8249885287961711, Int.ofNat 2808073616419274, Int.ofNat 4337136911545023, Int.ofNat 52827607756668,
    Int.negSucc 1619416014903793, Int.negSucc 735895153271848, Int.ofNat 326854234165904, Int.ofNat 449218762513948, Int.ofNat 101633927942135, Int.negSucc 111324858187809, Int.negSucc 140564784401179, Int.negSucc 24089034460643,
    Int.ofNat 59281749630263, Int.ofNat 23638145690055, Int.ofNat 8778660668947, Int.ofNat 5452243407573, Int.negSucc 28616435558744, Int.negSucc 18436281166963, Int.ofNat 19838909248912, Int.ofNat 15896032634685,
    Int.negSucc 7224775690709, Int.negSucc 8589898819478, Int.ofNat 606999636020, Int.ofNat 2890978762777, Int.ofNat 845350095793, Int.negSucc 146248218573, Int.negSucc 271967065971, Int.negSucc 520434816720,
    Int.negSucc 456548638789, Int.ofNat 150839647700, Int.ofNat 770833073331, Int.ofNat 600559528376, Int.negSucc 618665059377, Int.negSucc 1268469796127, Int.ofNat 64063924456, Int.ofNat 1342682238818,
    Int.ofNat 561720172816, Int.negSucc 524568124399, Int.negSucc 539377131686, Int.negSucc 327135352094, Int.negSucc 41020066898, Int.ofNat 246765407151, Int.ofNat 187175071872, Int.ofNat 75184804126,
    Int.ofNat 20513987185, Int.negSucc 29033013958, Int.negSucc 25939485507, Int.negSucc 16959589837, Int.negSucc 10327532314, Int.negSucc 3530370409, Int.negSucc 1831468460, Int.negSucc 409813283,
    Int.negSucc 191585505, Int.negSucc 29757871, Int.negSucc 12977412, Int.negSucc 1405666, Int.negSucc 585833, Int.negSucc 39595, Int.negSucc 16194, Int.ofNat 18
],
  [
    Int.negSucc 82281787104149902664188, Int.ofNat 149358006858097420600473, Int.negSucc 108774987100974606733275, Int.ofNat 56243745908950490615769, Int.negSucc 8533397976847339921341, Int.negSucc 21449400648381359783422, Int.ofNat 30223981145031260204823, Int.negSucc 23770778954581084795478,
    Int.ofNat 12129029618523899155714, Int.negSucc 2991848953191825466927, Int.negSucc 1167015190050077414088, Int.ofNat 1728939063221668382802, Int.negSucc 989833666751669976302, Int.ofNat 325533130573136067314, Int.negSucc 43637460942377293691, Int.negSucc 12736548696641550177,
    Int.ofNat 7386098963738405239, Int.negSucc 1139075557548662439, Int.negSucc 80885350615753491, Int.ofNat 4250291645707281, Int.ofNat 15893353049996270, Int.ofNat 6623076248538324, Int.negSucc 3832304390723096, Int.negSucc 2503877560313566,
    Int.ofNat 546414462422678, Int.ofNat 943186932332476, Int.ofNat 182783487288431, Int.negSucc 285281123415916, Int.negSucc 195877626224288, Int.ofNat 43207493772817, Int.ofNat 72585400939604, Int.ofNat 29947372673397,
    Int.negSucc 9779122425397, Int.negSucc 41989589631721, Int.ofNat 4297817483575, Int.ofNat 31868101036873, Int.negSucc 9861438829317, Int.negSucc 17747470636612, Int.ofNat 9123083433456, Int.ofNat 7399685985714,
    Int.negSucc 5294648991893, Int.negSucc 1750681522848, Int.ofNat 2782977848515, Int.negSucc 613516706505, Int.negSucc 2121580750265, Int.ofNat 1157541556712, Int.ofNat 2216163975244, Int.negSucc 859016807042,
    Int.negSucc 2321754734092, Int.ofNat 261829711529, Int.ofNat 2177511559669, Int.ofNat 370846589631, Int.negSucc 1641199763422, Int.negSucc 866830973611, Int.ofNat 661893959180, Int.ofNat 914507960027,
    Int.ofNat 415779174160, Int.negSucc 271342294132, Int.negSucc 679851148654, Int.negSucc 355510786196, Int.ofNat 85494141437, Int.ofNat 196329873001, Int.ofNat 182931599132, Int.ofNat 89814026778,
    Int.negSucc 616032046, Int.negSucc 22873762972, Int.negSucc 26502349895, Int.negSucc 17804471854, Int.negSucc 8450084424, Int.negSucc 4142012084, Int.negSucc 1315635057, Int.negSucc 525462311,
    Int.negSucc 123410652, Int.negSucc 41674883, Int.negSucc 7538232, Int.negSucc 2174681, Int.negSucc 303945, Int.negSucc 72255, Int.negSucc 6601, Int.negSucc 926
],
  [
    Int.negSucc 60021734042562373091561, Int.ofNat 125788238065905161627636, Int.negSucc 133870069001014040113712, Int.ofNat 126483388527461001962387, Int.negSucc 95675895612400291283841, Int.ofNat 51435789427983332878299, Int.negSucc 12583735254325059969442, Int.negSucc 8419355661431787790680,
    Int.ofNat 12156875921994854398672, Int.negSucc 7301519594654677882421, Int.ofNat 1961912028650451714417, Int.ofNat 623890867367615985353, Int.negSucc 981922707587771674428, Int.ofNat 568867419977442119629, Int.negSucc 208810380758525659446, Int.ofNat 51000891996801606123,
    Int.negSucc 6755212744538827111, Int.negSucc 560970163000440296, Int.ofNat 388650230681406244, Int.ofNat 53123075816979651, Int.negSucc 32945213609039364, Int.negSucc 20799600935087275, Int.ofNat 1461426858376698, Int.ofNat 5904065455354348,
    Int.ofNat 1591706399738838, Int.negSucc 1089405768334195, Int.negSucc 881610585215731, Int.negSucc 60448537269556, Int.ofNat 267151568179213, Int.ofNat 169174470308276, Int.negSucc 42667449110658, Int.negSucc 73423093546982,
    Int.negSucc 18799296027219, Int.negSucc 1442786323486, Int.ofNat 32724621656820, Int.ofNat 25410201369799, Int.negSucc 26948302541927, Int.negSucc 21498899106108, Int.ofNat 14446231365934, Int.ofNat 11297718846197,
    Int.negSucc 4911103557562, Int.negSucc 3594879726940, Int.ofNat 921608363724, Int.negSucc 346118501976, Int.negSucc 438861311792, Int.ofNat 1601085335368, Int.ofNat 1061236657460, Int.negSucc 1480446708237,
    Int.negSucc 1584874062978, Int.ofNat 811571333406, Int.ofNat 1689833757259, Int.ofNat 35078968747, Int.negSucc 1351487326005, Int.negSucc 780352522845, Int.ofNat 562227942034, Int.ofNat 1005747966472,
    Int.ofNat 398037888614, Int.negSucc 399437840004, Int.negSucc 653094166348, Int.negSucc 305504607333, Int.ofNat 89358034814, Int.ofNat 209937307682, Int.ofNat 177510201668, Int.ofNat 79176897601,
    Int.negSucc 3270921647, Int.negSucc 24727106214, Int.negSucc 26051570516, Int.negSucc 17050955946, Int.negSucc 7931082350, Int.negSucc 3858416559, Int.negSucc 1176173915, Int.negSucc 485173266,
    Int.negSucc 103476809, Int.negSucc 38679235, Int.negSucc 5749305, Int.negSucc 2063569, Int.negSucc 195944, Int.negSucc 72193, Int.negSucc 2160, Int.negSucc 1175
],
  [
    Int.ofNat 90178814092572893660774, Int.negSucc 171670955806950517178757, Int.ofNat 143436199676722944558717, Int.negSucc 95060583585501750433208, Int.ofNat 36748273057146817323607, Int.ofNat 12095259688471328238156, Int.negSucc 35960750503765511434174, Int.ofNat 34236694510075065801252,
    Int.negSucc 19219856801757435764806, Int.ofNat 4807168080954434327799, Int.ofNat 2404148711295580068703, Int.negSucc 3437809279082120960777, Int.ofNat 2046635642561343842589, Int.negSucc 757557525094292352429, Int.ofNat 174384258262481197836, Int.negSucc 19377676824022761874,
    Int.negSucc 1784771168746638327, Int.ofNat 1382523486129801716, Int.negSucc 167384120002901064, Int.negSucc 174273528833785773, Int.ofNat 24068785584812153, Int.ofNat 38899847311701368, Int.ofNat 4761416582288716, Int.negSucc 8310769794707477,
    Int.negSucc 4312891316362339, Int.ofNat 656251877333273, Int.ofNat 1620818467403621, Int.ofNat 522115361605813, Int.negSucc 276468844177125, Int.negSucc 312536367514216, Int.negSucc 100866334623966, Int.ofNat 79367757008958,
    Int.ofNat 86815557153131, Int.ofNat 1322130693510, Int.negSucc 7376611302816, Int.negSucc 5849530453529, Int.negSucc 28100694135641, Int.negSucc 3875736698875, Int.ofNat 24950131079779, Int.ofNat 7727552828268,
    Int.negSucc 11743733989825, Int.negSucc 5824695241260, Int.ofNat 3003086951620, Int.ofNat 2481893980810, Int.negSucc 1431098247, Int.negSucc 208042461374, Int.negSucc 118874659544, Int.negSucc 604089953694,
    Int.negSucc 486270732020, Int.ofNat 419738665698, Int.ofNat 944083554982, Int.ofNat 248356940340, Int.negSucc 962536413297, Int.negSucc 989879707081, Int.ofNat 448850248018, Int.ofNat 1284425613968,
    Int.ofNat 332210067099, Int.negSucc 651951618274, Int.negSucc 537253875180, Int.negSucc 226722524322, Int.ofNat 32820973070, Int.ofNat 259521685837, Int.ofNat 171440935693, Int.ofNat 49720734730,
    Int.ofNat 8220244508, Int.negSucc 32643401215, Int.negSucc 25170648487, Int.negSucc 14400830288, Int.negSucc 9008717768, Int.negSucc 2521357047, Int.negSucc 1517793883, Int.negSucc 241441735,
    Int.negSucc 153420006, Int.negSucc 13376161, Int.negSucc 10146559, Int.negSucc 378561, Int.negSucc 450192, Int.ofNat 3111, Int.negSucc 12280, Int.ofNat 1070
]
]

private def st_LL_cc0_p1 : List (List Int) := [
  [
    Int.negSucc 272715346228944466564, Int.negSucc 6377559544192949718311, Int.ofNat 24055133775929612712757, Int.negSucc 44044875260577917837542, Int.ofNat 55903198481595007285291, Int.negSucc 53016333535911882642995, Int.ofNat 37088276228461295502373, Int.negSucc 16811687313255644895533,
    Int.ofNat 1383232248194956430774, Int.ofNat 5334637936577651405729, Int.negSucc 5372929486517569804309, Int.ofNat 2971718756241952188957, Int.negSucc 1012889279547347044735, Int.ofNat 168940953624453704220, Int.ofNat 14343788774835984224, Int.negSucc 12279710937971882705,
    Int.ofNat 2128207678627662376, Int.negSucc 384096588659003682, Int.negSucc 130263596603433241, Int.ofNat 191979482029871956, Int.ofNat 32676110453486575, Int.negSucc 46210614152029242, Int.negSucc 17303178904090556, Int.ofNat 7111612178580784,
    Int.ofNat 6930596335132353, Int.ofNat 547235068198101, Int.negSucc 1815506395617582, Int.negSucc 996105925030461, Int.ofNat 145245807136850, Int.ofNat 426070665164364, Int.ofNat 138150920995046, Int.negSucc 65451617560443,
    Int.negSucc 94537771590859, Int.negSucc 42935700393158, Int.ofNat 43874658750122, Int.ofNat 39570824632215, Int.negSucc 20400813483317, Int.negSucc 16677653157496, Int.ofNat 9663175346892, Int.ofNat 2971377804359,
    Int.negSucc 4326890775087, Int.ofNat 1922818441613, Int.ofNat 2222423420435, Int.negSucc 2911675416562, Int.negSucc 1881068697242, Int.ofNat 2619822468609, Int.ofNat 2117872163968, Int.negSucc 1965589378775,
    Int.negSucc 2337092281079, Int.ofNat 1213165913650, Int.ofNat 2327554104391, Int.negSucc 406847568719, Int.negSucc 1955346389280, Int.negSucc 365496708881, Int.ofNat 1074164920230, Int.ofNat 756916628416,
    Int.ofNat 131977602125, Int.negSucc 356016997356, Int.negSucc 679407267480, Int.negSucc 263373458119, Int.ofNat 202687444450, Int.ofNat 194383735285, Int.ofNat 153806688940, Int.ofNat 73370941787,
    Int.negSucc 22385633333, Int.negSucc 23982920229, Int.negSucc 24489562904, Int.negSucc 16311444691, Int.negSucc 5784149018, Int.negSucc 3662273040, Int.negSucc 686411409, Int.negSucc 455694454,
    Int.negSucc 46030077, Int.negSucc 35789765, Int.negSucc 1662146, Int.negSucc 1864107, Int.negSucc 10768, Int.negSucc 62599, Int.ofNat 2877, Int.negSucc 945
],
  [
    Int.negSucc 51957188464940002577581, Int.ofNat 101438653508807331338387, Int.negSucc 91940291294560359280115, Int.ofNat 72259168112931382497318, Int.negSucc 43791239127729452084609, Int.ofNat 14176978323141912541828, Int.ofNat 7219196482887136955396, Int.negSucc 15715986133122140401582,
    Int.ofNat 13675670204811729515418, Int.negSucc 7384502740545371603996, Int.ofNat 2131852363628154938482, Int.ofNat 265459443183107774119, Int.negSucc 621237920551529898420, Int.ofNat 312289217088765741170, Int.negSucc 73697087238472135224, Int.ofNat 3947404714291836615,
    Int.ofNat 298811576463320307, Int.ofNat 617904961305391690, Int.ofNat 219324322631091828, Int.negSucc 159998633213723546, Int.negSucc 98990687505779484, Int.ofNat 27455625516697121, Int.ofNat 31544226071728939, Int.ofNat 137528404345682,
    Int.negSucc 8209117522383582, Int.negSucc 2655875231820864, Int.ofNat 1418727444421024, Int.ofNat 1336423871705674, Int.ofNat 135799120117616, Int.negSucc 383018020075564, Int.negSucc 260050369369847, Int.ofNat 31328747176037,
    Int.ofNat 107358914195157, Int.ofNat 36575742682859, Int.ofNat 6605715815882, Int.negSucc 23627130244183, Int.negSucc 39410559067881, Int.ofNat 4598874674732, Int.ofNat 29370824949378, Int.ofNat 3991150578691,
    Int.negSucc 12535450577718, Int.negSucc 4341319492407, Int.ofNat 2563493284124, Int.ofNat 1800730198863, Int.ofNat 698549182854, Int.ofNat 331591552265, Int.negSucc 734145509155, Int.negSucc 1194534301157,
    Int.negSucc 76864091442, Int.ofNat 1053966583391, Int.ofNat 777433853214, Int.negSucc 340172328721, Int.negSucc 1044295326200, Int.negSucc 563976544810, Int.ofNat 695816232649, Int.ofNat 1123715293694,
    Int.ofNat 131901274612, Int.negSucc 723483642241, Int.negSucc 529826716932, Int.negSucc 124201232321, Int.ofNat 110153200152, Int.ofNat 247060961765, Int.ofNat 153320174150, Int.ofNat 31731003343,
    Int.negSucc 6724043788, Int.negSucc 31876712782, Int.negSucc 24157440174, Int.negSucc 12528390284, Int.negSucc 7222796915, Int.negSucc 2110128021, Int.negSucc 1071065885, Int.negSucc 203224972,
    Int.negSucc 95483769, Int.negSucc 12274060, Int.negSucc 5472641, Int.negSucc 477048, Int.negSucc 199454, Int.negSucc 9303, Int.negSucc 3370, Int.ofNat 322
],
  [
    Int.ofNat 21460999461440062363989, Int.negSucc 37803351515357453307151, Int.ofNat 22943448401472425132479, Int.negSucc 1316921845108948525649, Int.negSucc 20032227707830281720065, Int.ofNat 32577131457691819291033, Int.negSucc 32053768033799764100911, Int.ofNat 21605720241647205384274,
    Int.negSucc 8914786207868941669075, Int.ofNat 292851307661213224163, Int.ofNat 2726371950431622353118, Int.negSucc 2270999741177941494975, Int.ofNat 1007328033804833271206, Int.negSucc 239741748751979913920, Int.ofNat 13781676541390648734, Int.ofNat 1707860298633554938,
    Int.ofNat 3682960705540982333, Int.negSucc 645691370807573744, Int.negSucc 789058473261904034, Int.ofNat 56081041120544919, Int.ofNat 174631754421601271, Int.ofNat 18638526265576774, Int.negSucc 38052300904728352, Int.negSucc 12925206387807267,
    Int.ofNat 6405438303672752, Int.ofNat 5114463428806508, Int.negSucc 100386759468407, Int.negSucc 1500597137644503, Int.negSucc 515992070895203, Int.ofNat 253054856828598, Int.ofNat 252264088849654, Int.ofNat 51067852326231,
    Int.negSucc 76389103637979, Int.negSucc 59642412689736, Int.ofNat 26930872617157, Int.ofNat 20194746499768, Int.negSucc 18609820234758, Int.ofNat 606150806886, Int.ofNat 13275348850022, Int.negSucc 4255295475300,
    Int.negSucc 7050913086233, Int.ofNat 2948538901673, Int.ofNat 2750952272266, Int.negSucc 2066287563252, Int.negSucc 988784881144, Int.ofNat 1920232806054, Int.ofNat 769588616659, Int.negSucc 1821982455852,
    Int.negSucc 1110116163065, Int.ofNat 1447244478594, Int.ofNat 1471684358571, Int.negSucc 749431141104, Int.negSucc 1546573934497, Int.negSucc 162061294185, Int.ofNat 1073175065455, Int.ofNat 847884822308,
    Int.negSucc 80242265728, Int.negSucc 623215665573, Int.negSucc 525853327414, Int.negSucc 120058885763, Int.ofNat 193842470541, Int.ofNat 229256678771, Int.ofNat 126803317348, Int.ofNat 35423184294,
    Int.negSucc 20113971612, Int.negSucc 30596667502, Int.negSucc 21766369330, Int.negSucc 12821180068, Int.negSucc 5498551924, Int.negSucc 2226225601, Int.negSucc 740609918, Int.negSucc 215894206,
    Int.negSucc 62687248, Int.negSucc 12553264, Int.negSucc 3596952, Int.negSucc 414622, Int.negSucc 140866, Int.negSucc 2617, Int.negSucc 2954, Int.ofNat 593
],
  [
    Int.ofNat 16326254409785237363999, Int.negSucc 34232076245844329927554, Int.ofNat 37923632113105129215827, Int.negSucc 40743534278350009787649, Int.ofNat 38943080857708995469080, Int.negSucc 30590332267876430052809, Int.ofNat 17650665039145791128113, Int.negSucc 5066439671118560503430,
    Int.negSucc 2783269529053142166004, Int.ofNat 4943249519420967768537, Int.negSucc 3597381260185766948567, Int.ofNat 1575958312338798775852, Int.negSucc 370629487731637426881, Int.ofNat 8833012826878718448, Int.ofNat 6054801057862100296, Int.ofNat 10640291017600724537,
    Int.negSucc 3707480878347208753, Int.negSucc 2154206550813067804, Int.ofNat 975978977892772003, Int.ofNat 419445554329824644, Int.negSucc 182882336641108487, Int.negSucc 101639556997110027, Int.ofNat 24447272000352934, Int.ofNat 27385991232700404,
    Int.ofNat 166926519421032, Int.negSucc 6716250626173310, Int.negSucc 1890462438895861, Int.ofNat 1189981918546442, Int.ofNat 952069695697678, Int.negSucc 15211588988010, Int.negSucc 315790211409404, Int.negSucc 99485626431032,
    Int.ofNat 48335559229300, Int.ofNat 57866465756608, Int.ofNat 33621256849617, Int.negSucc 27721608745137, Int.negSucc 39325761511569, Int.ofNat 12042902849109, Int.ofNat 23692451266141, Int.negSucc 3657053380115,
    Int.negSucc 9573265836522, Int.ofNat 482654423417, Int.ofNat 2112454876093, Int.negSucc 398183868359, Int.ofNat 355707293554, Int.ofNat 1162569139853, Int.negSucc 435893027424, Int.negSucc 1604172378028,
    Int.negSucc 243497717999, Int.ofNat 1485942766689, Int.ofNat 971440512531, Int.negSucc 902359996362, Int.negSucc 1397310253371, Int.ofNat 27579284164, Int.ofNat 1175505669213, Int.ofNat 718913585580,
    Int.negSucc 221138793952, Int.negSucc 628691070078, Int.negSucc 502309429423, Int.negSucc 51593551611, Int.ofNat 234513040596, Int.ofNat 206540728484, Int.ofNat 116798895426, Int.ofNat 24420084988,
    Int.negSucc 28384861631, Int.negSucc 27839701841, Int.negSucc 21430161995, Int.negSucc 11394891063, Int.negSucc 4550248628, Int.negSucc 2073132685, Int.negSucc 487840648, Int.negSucc 224763217,
    Int.negSucc 28153851, Int.negSucc 16115330, Int.negSucc 669685, Int.negSucc 795253, Int.ofNat 23188, Int.negSucc 25393, Int.ofNat 3089, Int.negSucc 292
],
  [
    Int.negSucc 17948865362689161071301, Int.ofNat 34700365790924583996057, Int.negSucc 30793831398293020400484, Int.ofNat 23743560968263769452592, Int.negSucc 14086454934930445666433, Int.ofNat 3933529483566238816847, Int.ofNat 3796380695863677476834, Int.negSucc 7162485819367410013789,
    Int.ofNat 6468426008632541107291, Int.negSucc 3808094751835734334707, Int.ofNat 1376271724636567659128, Int.negSucc 149345245416076511909, Int.negSucc 113823524559313875714, Int.ofNat 37797196158448203021, Int.ofNat 16214946664609121192, Int.negSucc 8227654186864271916,
    Int.negSucc 4537992094698511550, Int.ofNat 3245714308157304640, Int.ofNat 612112680743042447, Int.negSucc 812205015220043484, Int.negSucc 88766037527531176, Int.ofNat 171598966615789643, Int.ofNat 28744007165646825, Int.negSucc 33632880642011820,
    Int.negSucc 11978112176215134, Int.ofNat 5491992244875769, Int.ofNat 4303862676488042, Int.negSucc 270178457293400, Int.negSucc 1223288804747258, Int.negSucc 347300974458057, Int.ofNat 225917787256879, Int.ofNat 214030763676775,
    Int.negSucc 4182123573984, Int.negSucc 62572735358959, Int.negSucc 5430177877166, Int.negSucc 7441580972714, Int.negSucc 8596639608439, Int.ofNat 19898567056546, Int.ofNat 10778495574671, Int.negSucc 12149846995019,
    Int.negSucc 6287681894546, Int.ofNat 4685934789677, Int.ofNat 1917483417956, Int.negSucc 1817466929527, Int.ofNat 211916677153, Int.ofNat 1555463676982, Int.negSucc 575313848188, Int.negSucc 1845020929415,
    Int.ofNat 110903770465, Int.ofNat 1835816464591, Int.ofNat 554920118186, Int.negSucc 1324230905574, Int.negSucc 1047289585714, Int.ofNat 345073515182, Int.ofNat 1010260241718, Int.ofNat 672581403999,
    Int.negSucc 270184269385, Int.negSucc 784664923581, Int.negSucc 385903731458, Int.ofNat 54094883870, Int.ofNat 197958669990, Int.ofNat 223916783001, Int.ofNat 99574625542, Int.negSucc 476799946,
    Int.negSucc 21927530736, Int.negSucc 31747287231, Int.negSucc 19227015123, Int.negSucc 9170613275, Int.negSucc 4712318784, Int.negSucc 1185136828, Int.negSucc 630454313, Int.negSucc 77814293,
    Int.negSucc 53525794, Int.negSucc 1907813, Int.negSucc 3069237, Int.ofNat 90104, Int.negSucc 117308, Int.ofNat 11021, Int.negSucc 2335, Int.ofNat 635
],
  [
    Int.ofNat 3244221293567270290682, Int.negSucc 5300170890527523980179, Int.ofNat 1916761007537216824716, Int.ofNat 2885618088078565341264, Int.negSucc 7511637529519083313935, Int.ofNat 10076705409729876136856, Int.negSucc 9579943619946537060857, Int.ofNat 6664196101060853755842,
    Int.negSucc 3131741376865524794938, Int.ofNat 614681497217148101171, Int.ofNat 387211221177078594762, Int.negSucc 388653233633854713739, Int.ofNat 131604426500946492945, Int.ofNat 2004622432337887255, Int.negSucc 8167342031695023994, Int.negSucc 8661114095215131633,
    Int.ofNat 6786972716509876983, Int.ofNat 739916031895160449, Int.negSucc 2052521244345031552, Int.ofNat 165639928493200598, Int.ofNat 478170061728871163, Int.negSucc 72823961652798820, Int.negSucc 105654178970966001, Int.ofNat 12056862783298313,
    Int.ofNat 24675077742252001, Int.ofNat 806515875999824, Int.negSucc 5766360135131906, Int.negSucc 1533983538667664, Int.ofNat 1138041009249844, Int.ofNat 725452305950660, Int.negSucc 98682180615565, Int.negSucc 228922909229175,
    Int.negSucc 68557510355244, Int.ofNat 62963313301587, Int.ofNat 58327174928614, Int.negSucc 28018483500811, Int.negSucc 30863436064292, Int.ofNat 17941784731165, Int.ofNat 13448868166533, Int.negSucc 9079552198428,
    Int.negSucc 4669147631372, Int.ofNat 3045204126885, Int.ofNat 569250585787, Int.negSucc 854900902468, Int.ofNat 986069326513, Int.ofNat 816085013490, Int.negSucc 1121322007994, Int.negSucc 1259974885402,
    Int.ofNat 542389978260, Int.ofNat 1442489607343, Int.ofNat 319172205328, Int.negSucc 1171328769211, Int.negSucc 1112275873722, Int.ofNat 446533230993, Int.ofNat 1337818825354, Int.ofNat 424127782900,
    Int.negSucc 585122772973, Int.negSucc 609195511813, Int.negSucc 326800161293, Int.ofNat 43608207080, Int.ofNat 284839945752, Int.ofNat 183784340777, Int.ofNat 68786858876, Int.ofNat 6402589914,
    Int.negSucc 36707951874, Int.negSucc 26782369414, Int.negSucc 16976650915, Int.negSucc 9248110919, Int.negSucc 2854862697, Int.negSucc 1513111361, Int.negSucc 240914832, Int.negSucc 148538081,
    Int.negSucc 9547188, Int.negSucc 9534516, Int.ofNat 20867, Int.negSucc 405296, Int.ofNat 23807, Int.negSucc 9655, Int.ofNat 1699, Int.ofNat 51
],
  [
    Int.ofNat 4308955553736255647045, Int.negSucc 8904063367625465609766, Int.ofNat 9583231627120129716217, Int.negSucc 10099607964380904542488, Int.ofNat 9671031876349282464472, Int.negSucc 7806618634109007914729, Int.ofNat 4835734881488239106931, Int.negSucc 1825523535136449175047,
    Int.negSucc 170789403469161716819, Int.ofNat 840070179080879748441, Int.negSucc 643561754227448449065, Int.ofNat 254848755403282773127, Int.negSucc 41914320564799046468, Int.ofNat 4333321928181296491, Int.negSucc 14966093215219310255, Int.ofNat 10317146464607643152,
    Int.ofNat 1164265016290649469, Int.negSucc 3866931480459244808, Int.ofNat 707538604292647771, Int.ofNat 963078585712076149, Int.negSucc 369927769789449950, Int.negSucc 197319143864521752, Int.ofNat 106857513047302064, Int.ofNat 43372030576740897,
    Int.negSucc 23809323818566322, Int.negSucc 11884199033269278, Int.ofNat 4151292125801319, Int.ofNat 3626121274027156, Int.negSucc 285770337265598, Int.negSucc 1072920926540238, Int.negSucc 204529943819333, Int.ofNat 268172485487167,
    Int.ofNat 130895084900656, Int.negSucc 20522798089854, Int.negSucc 47725572175826, Int.negSucc 39578362622962, Int.ofNat 11122130767638, Int.ofNat 35748591813286, Int.ofNat 206278426505, Int.negSucc 18725862730820,
    Int.negSucc 1850061209823, Int.ofNat 6865449744263, Int.ofNat 625979906680, Int.negSucc 2084927083954, Int.ofNat 615186295564, Int.ofNat 1208635916587, Int.negSucc 1027833342463, Int.negSucc 1557105000243,
    Int.ofNat 726077437323, Int.ofNat 1903847906540, Int.negSucc 52162305533, Int.negSucc 1794915425743, Int.negSucc 661935004822, Int.ofNat 1029021058276, Int.ofNat 979118700588, Int.ofNat 174231088974,
    Int.negSucc 471063394662, Int.negSucc 723400707046, Int.negSucc 258519359929, Int.ofNat 201644741773, Int.ofNat 226360297856, Int.ofNat 173090050534, Int.ofNat 66384417544, Int.negSucc 23594170475,
    Int.negSucc 28664515276, Int.negSucc 27251284402, Int.negSucc 16153264408, Int.negSucc 6269601621, Int.negSucc 3288641685, Int.negSucc 695120956, Int.negSucc 372026886, Int.negSucc 41123460,
    Int.negSucc 26253437, Int.negSucc 1162256, Int.negSucc 1188368, Int.ofNat 5884, Int.negSucc 29731, Int.ofNat 2623, Int.ofNat 187, Int.ofNat 202
],
  [
    Int.negSucc 3422460441297751519710, Int.ofNat 6701224569688277908180, Int.negSucc 6223358272843931598455, Int.ofNat 5295033007271645523549, Int.negSucc 3846186292828869072873, Int.ofNat 2044152318543497949940, Int.negSucc 350397244641134311974, Int.negSucc 725827148452595016870,
    Int.ofNat 998560486277354696618, Int.negSucc 720864802422225270383, Int.ofNat 327496050065231658803, Int.negSucc 92208159011200438063, Int.ofNat 25979711527394356485, Int.negSucc 21344495324247724054, Int.ofNat 11580238337484864929, Int.ofNat 2379675767089389931,
    Int.negSucc 5747312598117062563, Int.ofNat 1262026125279942169, Int.ofNat 1618449020377887580, Int.negSucc 877924544578311856, Int.negSucc 283977761390723786, Int.ofNat 305228898157509233, Int.ofNat 33445179955280395, Int.negSucc 81649456150097664,
    Int.negSucc 5037260488811745, Int.ofNat 19873094095642814, Int.ofNat 2437493971243883, Int.negSucc 4639394551801983, Int.negSucc 1323325689902233, Int.ofNat 938003177437857, Int.ofNat 592256856469077, Int.negSucc 109386356716589,
    Int.negSucc 219921274872089, Int.negSucc 8597650969070, Int.ofNat 59758969479037, Int.negSucc 3675470662922, Int.negSucc 5340692679391, Int.ofNat 12157080727260, Int.negSucc 5184347344314, Int.negSucc 8348997899355,
    Int.ofNat 4002158227785, Int.ofNat 2905291897684, Int.negSucc 2620108642850, Int.negSucc 308531368608, Int.ofNat 2365928238834, Int.ofNat 28699201266, Int.negSucc 2268073967451, Int.negSucc 591783810374,
    Int.ofNat 1790742149150, Int.ofNat 1115588229205, Int.negSucc 885533305566, Int.negSucc 1236705498248, Int.negSucc 255062981612, Int.ofNat 782401275781, Int.ofNat 1090590891379, Int.ofNat 121719381590,
    Int.negSucc 831425144082, Int.negSucc 576598238712, Int.negSucc 77520101621, Int.ofNat 150442635711, Int.ofNat 271437253432, Int.ofNat 154260075020, Int.ofNat 21279865379, Int.negSucc 14734700818,
    Int.negSucc 36235509418, Int.negSucc 24924651328, Int.negSucc 12189412379, Int.negSucc 6610326407, Int.negSucc 1768356361, Int.negSucc 873766342, Int.negSucc 141304515, Int.negSucc 67769818,
    Int.negSucc 6846584, Int.negSucc 3185597, Int.negSucc 221317, Int.negSucc 75412, Int.negSucc 3719, Int.ofNat 1218, Int.ofNat 236, Int.ofNat 196
]
]

private def st_LL_cc0_p2 : List (List Int) := [
  [
    Int.ofNat 889418627070989120164, Int.negSucc 1646886961558763602781, Int.ofNat 1264192031525703292802, Int.negSucc 678119805184744961293, Int.negSucc 4974864049017629885, Int.ofNat 606534748063176908597, Int.negSucc 934604495131677671980, Int.ofNat 909043276821189358713,
    Int.negSucc 634176650736800979882, Int.ofNat 319754401536214069410, Int.negSucc 118089281882152946262, Int.ofNat 42068495925224129242, Int.negSucc 22998108242149681949, Int.ofNat 9045388154998360466, Int.ofNat 4221789751005161703, Int.negSucc 6716134125105836447,
    Int.ofNat 1274881792742473799, Int.ofNat 2371938051397731061, Int.negSucc 1439388594620999786, Int.negSucc 381305151271577814, Int.ofNat 603031834797945609, Int.negSucc 25778653129482178, Int.negSucc 175397437260702376, Int.ofNat 33148244802846812,
    Int.ofNat 44134733188020790, Int.negSucc 10782137784192692, Int.negSucc 11292651861405002, Int.ofNat 2187477087689114, Int.ofNat 3097759235153597, Int.negSucc 175461645546676, Int.negSucc 842290328327507, Int.negSucc 121021499036774,
    Int.ofNat 210056782931461, Int.ofNat 110554734184951, Int.negSucc 55416029069068, Int.negSucc 70448433294479, Int.ofNat 21158547694873, Int.ofNat 38041904782728, Int.negSucc 8819100535648, Int.negSucc 16789314942999,
    Int.ofNat 2202472697619, Int.ofNat 5392682804274, Int.ofNat 5938766848, Int.negSucc 794134912410, Int.ofNat 196417491021, Int.negSucc 177045052226, Int.negSucc 803461132717, Int.negSucc 300095029997,
    Int.ofNat 944168202408, Int.ofNat 1103968264315, Int.negSucc 536174724382, Int.negSucc 1656447734538, Int.negSucc 213238123488, Int.ofNat 1486534761062, Int.ofNat 843102416402, Int.negSucc 423075216927,
    Int.negSucc 644317942026, Int.negSucc 490891230507, Int.negSucc 96871522852, Int.ofNat 291995645075, Int.ofNat 236141565240, Int.ofNat 103569587935, Int.ofNat 27967282126, Int.negSucc 36120303765,
    Int.negSucc 32499602060, Int.negSucc 20796743821, Int.negSucc 12264136977, Int.negSucc 3974199153, Int.negSucc 1944091619, Int.negSucc 408876380, Int.negSucc 167931899, Int.negSucc 26749787,
    Int.negSucc 8140988, Int.negSucc 1308700, Int.negSucc 161725, Int.negSucc 50692, Int.ofNat 6867, Int.negSucc 943, Int.ofNat 754, Int.ofNat 41
],
  [
    Int.ofNat 248686847239979831032, Int.negSucc 534638357166201095303, Int.ofNat 632410720652111949272, Int.negSucc 750696827588390800002, Int.ofNat 830910881646236445884, Int.negSucc 815215111736738490193, Int.ofNat 680847965514053871099, Int.negSucc 466373304823092554470,
    Int.ofNat 253677015126084625604, Int.negSucc 109502348780450796808, Int.ofNat 42464982498125438841, Int.negSucc 17822502406190732070, Int.ofNat 3944104962578543832, Int.ofNat 5430466431849295763, Int.negSucc 5897049653313950169, Int.ofNat 410355773675396943,
    Int.ofNat 2989810332486824380, Int.negSucc 1732445889468737203, Int.negSucc 556014986362895891, Int.ofNat 935093675298129020, Int.negSucc 112137519823190546, Int.negSucc 298197266483461083, Int.ofNat 111174921045771513, Int.ofNat 70800881914371978,
    Int.negSucc 43641845307586688, Int.negSucc 15412284889140895, Int.ofNat 12742847108309696, Int.ofNat 3981085404895035, Int.negSucc 3226980451661237, Int.negSucc 1321946143103728, Int.ofNat 745723706099977, Int.ofNat 472790580409528,
    Int.negSucc 131736666976154, Int.negSucc 152195333775704, Int.negSucc 18167786505392, Int.ofNat 37983291438240, Int.ofNat 40688528385503, Int.negSucc 4530936059442, Int.negSucc 28094021146964, Int.negSucc 1766963528639,
    Int.ofNat 13522557441683, Int.ofNat 1119188144639, Int.negSucc 5760457677677, Int.ofNat 38995404594, Int.ofNat 3223691730690, Int.negSucc 318222483847, Int.negSucc 2758865001745, Int.negSucc 78883589904,
    Int.ofNat 2574756630068, Int.ofNat 688037276217, Int.negSucc 2000962463792, Int.negSucc 1129085526364, Int.ofNat 873324421952, Int.ofNat 1040469111029, Int.ofNat 443970696231, Int.negSucc 238918324663,
    Int.negSucc 843484724693, Int.negSucc 460957409538, Int.ofNat 161005428572, Int.ofNat 241959488791, Int.ofNat 209238401154, Int.ofNat 107014498865, Int.negSucc 15859772902, Int.negSucc 31490199497,
    Int.negSucc 30721425995, Int.negSucc 20727608744, Int.negSucc 7950263995, Int.negSucc 4088545059, Int.negSucc 1034557982, Int.negSucc 401929567, Int.negSucc 85197576, Int.negSucc 20318007,
    Int.negSucc 5260540, Int.negSucc 287167, Int.negSucc 261740, Int.ofNat 31895, Int.negSucc 8623, Int.ofNat 2815, Int.negSucc 51, Int.ofNat 125
],
  [
    Int.negSucc 341349008731232959641, Int.ofNat 677638035171416711501, Int.negSucc 658251832319664560731, Int.ofNat 614209321981512156340, Int.negSucc 535485214635747034302, Int.ofNat 421520755087855906760, Int.negSucc 288385198336314473461, Int.ofNat 165237503724806292132,
    Int.negSucc 77487143465182638475, Int.ofNat 30218926879974066543, Int.negSucc 9551546234439717559, Int.negSucc 240267243184178292, Int.ofNat 4693724341385048888, Int.negSucc 3429789671244616795, Int.negSucc 913463565639768616, Int.ofNat 3074475641438970085,
    Int.negSucc 1470144509057041870, Int.negSucc 838156284289749679, Int.ofNat 1171279401278024595, Int.negSucc 150533599503381973, Int.negSucc 436239753568739238, Int.ofNat 211797774357615817, Int.ofNat 96587699220761126, Int.negSucc 97080539851229994,
    Int.negSucc 11515399686804197, Int.ofNat 31641572479663343, Int.negSucc 152076529558989, Int.negSucc 8942796070968072, Int.ofNat 217913233603572, Int.ofNat 2445386754689297, Int.ofNat 116634423663208, Int.negSucc 681328415891312,
    Int.negSucc 114587317502692, Int.ofNat 191411836806822, Int.ofNat 39284391256209, Int.negSucc 49758051836086, Int.ofNat 107430503907, Int.ofNat 10043077450514, Int.negSucc 6072426440290, Int.negSucc 263155168834,
    Int.ofNat 1975988711003, Int.negSucc 2107975022949, Int.ofNat 656726938965, Int.ofNat 2802653539342, Int.negSucc 655001440470, Int.negSucc 2662536076702, Int.negSucc 260185238092, Int.ofNat 1861128930544,
    Int.ofNat 903410541911, Int.negSucc 651562802270, Int.negSucc 916842669339, Int.negSucc 620730508947, Int.ofNat 320579535033, Int.ofNat 1358737904359, Int.ofNat 537091615338, Int.negSucc 877551094646,
    Int.negSucc 729740564639, Int.negSucc 147425534025, Int.ofNat 90461641368, Int.ofNat 297646815080, Int.ofNat 209914650624, Int.ofNat 34660360589, Int.negSucc 9621955946, Int.negSucc 37998728739,
    Int.negSucc 31163713826, Int.negSucc 14194358218, Int.negSucc 8072393296, Int.negSucc 2334362147, Int.negSucc 927670064, Int.negSucc 235875425, Int.negSucc 50231745, Int.negSucc 17501925,
    Int.negSucc 393348, Int.negSucc 1030843, Int.ofNat 127071, Int.negSucc 42912, Int.ofNat 10157, Int.negSucc 832, Int.ofNat 450, Int.ofNat 14
],
  [
    Int.ofNat 177127947657997999247, Int.negSucc 344776134483976089176, Int.ofNat 316517665119578519053, Int.negSucc 270735405610419792603, Int.ofNat 211412987884195874402, Int.negSucc 146527536363579089877, Int.ofNat 87028387978049454061, Int.negSucc 42516651140043362428,
    Int.ofNat 16117671409867051212, Int.negSucc 3690195332144805035, Int.negSucc 1224109208105595130, Int.ofNat 2304305530435776064, Int.negSucc 709103419044883227, Int.negSucc 1724402789120756063, Int.ofNat 2366330300340713438, Int.negSucc 694760495624162533,
    Int.negSucc 1104879259650598438, Int.ofNat 1161015876706043310, Int.negSucc 63508940257489159, Int.negSucc 561023335127752806, Int.ofNat 288173454444739824, Int.ofNat 127867859142458001, Int.negSucc 161709791263427900, Int.ofNat 429343300826385,
    Int.ofNat 57327986474164598, Int.negSucc 12028450193359953, Int.negSucc 16309803291192450, Int.ofNat 5585304754274912, Int.ofNat 4350328177398694, Int.negSucc 1728739040324637, Int.negSucc 1213018668190307, Int.ofNat 420462566128863,
    Int.ofNat 385213174938291, Int.negSucc 89242083564928, Int.negSucc 153704247778326, Int.ofNat 25015019813820, Int.ofNat 73875664244374, Int.negSucc 10517822510880, Int.negSucc 35246962738381, Int.ofNat 2898495519478,
    Int.ofNat 14369483952135, Int.ofNat 609827899117, Int.negSucc 4730155982662, Int.negSucc 952466661713, Int.ofNat 1590185831308, Int.ofNat 316436125577, Int.negSucc 1314029499685, Int.negSucc 19285491097,
    Int.ofNat 1838206192305, Int.ofNat 284020511614, Int.negSucc 2162722950220, Int.negSucc 830849258778, Int.ofNat 1716702888131, Int.ofNat 1137964084564, Int.negSucc 414590605862, Int.negSucc 609940322111,
    Int.negSucc 568283716386, Int.negSucc 244986975491, Int.ofNat 308352792909, Int.ofNat 289137497782, Int.ofNat 117499580010, Int.ofNat 47091257138, Int.negSucc 35768953031, Int.negSucc 39768603349,
    Int.negSucc 22547207732, Int.negSucc 14820817234, Int.negSucc 4742253046, Int.negSucc 2053570150, Int.negSucc 583331543, Int.negSucc 123566324, Int.negSucc 51160224, Int.negSucc 352011,
    Int.negSucc 3480119, Int.ofNat 447290, Int.negSucc 170491, Int.ofNat 34999, Int.negSucc 4693, Int.ofNat 1561, Int.negSucc 3, Int.ofNat 43
],
  [
    Int.negSucc 61775402309746425484, Int.ofNat 118666065468722904056, Int.negSucc 104741030779063992499, Int.ofNat 83976928226275630110, Int.negSucc 59929958333111794496, Int.ofNat 36917961270221158536, Int.negSucc 18757113909058174373, Int.ofNat 7265360214337660215,
    Int.negSucc 1698481858063427004, Int.negSucc 131354494097498442, Int.ofNat 102172113037937274, Int.ofNat 738232584087428717, Int.negSucc 1457217972210640845, Int.ofNat 1136456684604199453, Int.ofNat 144843602311184405, Int.negSucc 1122915179123699674,
    Int.ofNat 844165031186469322, Int.ofNat 139772000079624912, Int.negSucc 618154918209858339, Int.ofNat 284522023360412924, Int.ofNat 173738912273473257, Int.negSucc 217147895842656912, Int.ofNat 10583059259207575, Int.ofNat 86523062461396860,
    Int.negSucc 30386673646673863, Int.negSucc 23852627088043247, Int.ofNat 15496683552609386, Int.ofNat 5247090849599737, Int.negSucc 5519924442040603, Int.negSucc 1095323023065326, Int.ofNat 1682578399910831, Int.ofNat 276458224789934,
    Int.negSucc 470076671248946, Int.negSucc 113405952062194, Int.ofNat 118433526407562, Int.ofNat 71009170191267, Int.negSucc 25098023899733, Int.negSucc 44818673432814, Int.ofNat 4289272363092, Int.ofNat 24028056272436,
    Int.negSucc 1153711520014, Int.negSucc 11681130413753, Int.ofNat 934304119534, Int.ofNat 6386382626396, Int.negSucc 507514459554, Int.negSucc 4532352492592, Int.negSucc 246891008020, Int.ofNat 3609455432479,
    Int.ofNat 931917822284, Int.negSucc 2537552250742, Int.negSucc 1228644923347, Int.ofNat 1034635186283, Int.ofNat 903218975258, Int.ofNat 508508372845, Int.ofNat 37130266422, Int.negSucc 940747205351,
    Int.negSucc 655444094699, Int.ofNat 183395125557, Int.ofNat 262158325238, Int.ofNat 219863473172, Int.ofNat 144824741542, Int.negSucc 15612331210, Int.negSucc 37946542842, Int.negSucc 31540134880,
    Int.negSucc 24973537737, Int.negSucc 8707159303, Int.negSucc 4328431730, Int.negSucc 1305404365, Int.negSucc 300957944, Int.negSucc 134767149, Int.negSucc 264989, Int.negSucc 10502287,
    Int.ofNat 1415070, Int.negSucc 590030, Int.ofNat 114334, Int.negSucc 20082, Int.ofNat 5201, Int.negSucc 212, Int.ofNat 153, Int.ofNat 11
],
  [
    Int.ofNat 16313766470599479953, Int.negSucc 30985059241361270943, Int.ofNat 26435157896989032722, Int.negSucc 20023354650146287568, Int.ofNat 13193317638025217617, Int.negSucc 7349086735642379519, Int.ofNat 3367420579550560882, Int.negSucc 1318209367680162152,
    Int.ofNat 629421139194878227, Int.negSucc 582804180933837305, Int.ofNat 666864749967410098, Int.negSucc 558084121971798325, Int.ofNat 89087785672777354, Int.ofNat 542449916726015378, Int.negSucc 788981978354190098, Int.ofNat 351666894105691360,
    Int.ofNat 332760044686086628, Int.negSucc 548732530778267930, Int.ofNat 179783254640351574, Int.ofNat 225737076162993634, Int.negSucc 236319401346570293, Int.ofNat 3697477360508181, Int.ofNat 114282257491177786, Int.negSucc 48137489932460936,
    Int.negSucc 31555508586843423, Int.ofNat 28776457414734837, Int.ofNat 4382438204721901, Int.negSucc 11105236636716319, Int.ofNat 428392333750152, Int.ofNat 3531894273317982, Int.negSucc 474413051747879, Int.negSucc 1043530385671777,
    Int.ofNat 187501699536044, Int.ofNat 285427672498784, Int.negSucc 58805931382326, Int.negSucc 61455146587957, Int.ofNat 15373156922275, Int.ofNat 7518128954443, Int.negSucc 2090413321182, Int.negSucc 1757388518874,
    Int.negSucc 2042325667728, Int.ofNat 3182445708341, Int.ofNat 3400343699234, Int.negSucc 2758640494785, Int.negSucc 3355781903544, Int.ofNat 1207466048896, Int.ofNat 2350344289329, Int.negSucc 50205701147,
    Int.negSucc 831391086229, Int.negSucc 220772603884, Int.negSucc 708049147822, Int.negSucc 246194205885, Int.ofNat 1576158720232, Int.ofNat 932768855787, Int.negSucc 1048881328563, Int.negSucc 873204335239,
    Int.negSucc 104387170713, Int.ofNat 45381048709, Int.ofNat 312234255469, Int.ofNat 266319697604, Int.ofNat 29332751469, Int.negSucc 11784178552, Int.negSucc 37975518446, Int.negSucc 37854477031,
    Int.negSucc 14451950545, Int.negSucc 8615188579, Int.negSucc 2660016979, Int.negSucc 717343755, Int.negSucc 324002947, Int.negSucc 1991115, Int.negSucc 28900335, Int.ofNat 4064741,
    Int.negSucc 1841463, Int.ofNat 352495, Int.negSucc 73642, Int.ofNat 16613, Int.negSucc 1272, Int.ofNat 513, Int.ofNat 23, Int.ofNat 9
],
  [
    Int.negSucc 3594857250780625980, Int.ofNat 6772554809838714087, Int.negSucc 5644410125175699096, Int.ofNat 4129201722233569245, Int.negSucc 2627758673838214206, Int.ofNat 1460078125145480189, Int.negSucc 746761806510082432, Int.ofNat 400163642073251270,
    Int.negSucc 233316580559073058, Int.ofNat 92998555461280232, Int.ofNat 85943060660760590, Int.negSucc 287004822506342855, Int.ofNat 405883725750512237, Int.negSucc 295464148223669830, Int.negSucc 50729954213195337, Int.ofNat 370214612061389404,
    Int.negSucc 351180481011241445, Int.ofNat 20965100448478347, Int.ofNat 249644797584209483, Int.negSucc 199595461972024706, Int.negSucc 26627063305703773, Int.ofNat 131989667811802115, Int.negSucc 54456068353076785, Int.negSucc 40800733435396692,
    Int.ofNat 41864741593079027, Int.ofNat 2833041637224421, Int.negSucc 17862733270351950, Int.ofNat 3575583123578070, Int.ofNat 5663672014865122, Int.negSucc 2201788873640112, Int.negSucc 1551878772511669, Int.ofNat 851083535696644,
    Int.ofNat 404785892778056, Int.negSucc 301989141451110, Int.negSucc 92773115680807, Int.ofNat 124104584171059, Int.ofNat 11856907061558, Int.negSucc 58498093139928, Int.ofNat 982397805557, Int.ofNat 26620190818552,
    Int.ofNat 976906309352, Int.negSucc 10672857630841, Int.negSucc 2293122434834, Int.ofNat 4200563516288, Int.ofNat 1854765243189, Int.negSucc 2530732240326, Int.negSucc 1250109406850, Int.ofNat 2607725382840,
    Int.ofNat 1154068548681, Int.negSucc 2797030575111, Int.negSucc 1379650047165, Int.ofNat 2222223503238, Int.ofNat 1378849608489, Int.negSucc 689989966591, Int.negSucc 589784860288, Int.negSucc 530216077715,
    Int.negSucc 373281043362, Int.ofNat 353359805806, Int.ofNat 356113582483, Int.ofNat 100780735760, Int.ofNat 54695313970, Int.negSucc 37244013566, Int.negSucc 49764680071, Int.negSucc 21625019387,
    Int.negSucc 16048414722, Int.negSucc 4947104048, Int.negSucc 1650415863, Int.negSucc 715744277, Int.negSucc 14146922, Int.negSucc 73332912, Int.ofNat 10670523, Int.negSucc 5277116,
    Int.ofNat 1023999, Int.negSucc 242101, Int.ofNat 50747, Int.negSucc 5501, Int.ofNat 1627, Int.ofNat 30, Int.ofNat 30, Int.ofNat 4
],
  [
    Int.ofNat 646197797763481813, Int.negSucc 1203269785298961300, Int.ofNat 966221290785341524, Int.negSucc 658046938818453941, Int.ofNat 365454697421963359, Int.negSucc 145868913388959277, Int.ofNat 8171923384744433, Int.ofNat 73573432393423253,
    Int.negSucc 126907233952632004, Int.ofNat 157562295072439161, Int.negSucc 151115982351907875, Int.ofNat 87065326638131438, Int.ofNat 39694551966763215, Int.negSucc 182748061863777259, Int.ofNat 234922303306589129, Int.negSucc 116077053984810602,
    Int.negSucc 99506951907039160, Int.ofNat 211786501393745805, Int.negSucc 114438246652451006, Int.negSucc 66301320161542374, Int.ofNat 128344541241163236, Int.negSucc 41758496385265417, Int.negSucc 51291320641795625, Int.ofNat 49381189444138276,
    Int.ofNat 3291238246445725, Int.negSucc 24642966900714134, Int.ofNat 7300658310605021, Int.ofNat 7931985194248090, Int.negSucc 4900509532919145, Int.negSucc 1799354004506803, Int.ofNat 1995410226245985, Int.ofNat 286778397249870,
    Int.negSucc 663362301048443, Int.negSucc 26274731929469, Int.ofNat 228123125774126, Int.negSucc 4560077063297, Int.negSucc 97337129364358, Int.ofNat 6449749996865, Int.ofNat 47469148566091, Int.negSucc 5098748691940,
    Int.negSucc 23356545083094, Int.ofNat 3247769796681, Int.ofNat 12186232288027, Int.negSucc 1514021217348, Int.negSucc 7590086271008, Int.ofNat 103019369917, Int.ofNat 5461836671290, Int.ofNat 829108163424,
    Int.negSucc 3763359676659, Int.negSucc 1139831064806, Int.ofNat 1774926680523, Int.ofNat 727560232065, Int.ofNat 240536812832, Int.ofNat 280899771477, Int.negSucc 1006209714754, Int.negSucc 854250478932,
    Int.ofNat 298256598451, Int.ofNat 321581110917, Int.ofNat 193641265388, Int.ofNat 170060256863, Int.negSucc 24611163292, Int.negSucc 51980767361, Int.negSucc 29019207884, Int.negSucc 27695458693,
    Int.negSucc 8393003018, Int.negSucc 3621066112, Int.negSucc 1457322744, Int.negSucc 65233108, Int.negSucc 172704572, Int.ofNat 25675997, Int.negSucc 14032293, Int.ofNat 2801589,
    Int.negSucc 729148, Int.ofNat 147948, Int.negSucc 20126, Int.ofNat 4936, Int.negSucc 45, Int.ofNat 99, Int.ofNat 15, Int.negSucc 1
]
]

private def st_LL_cc0_p3 : List (List Int) := [
  [
    Int.negSucc 64356979789552657, Int.ofNat 113726621734991426, Int.negSucc 75026721103067155, Int.ofNat 27747342871487102, Int.ofNat 12296106853661053, Int.negSucc 35863370377591536, Int.ofNat 41673489934294555, Int.negSucc 32302732588557250,
    Int.ofNat 9727428556958659, Int.ofNat 24387280099714506, Int.negSucc 64462860611742129, Int.ofNat 97433252945322511, Int.negSucc 101953470864430376, Int.ofNat 56488632595001552, Int.ofNat 35379876542029314, Int.negSucc 119750106344194267,
    Int.ofNat 119738524597671429, Int.negSucc 20611228319568584, Int.negSucc 87506614246442410, Int.ofNat 97518668353367248, Int.negSucc 13284493617543490, Int.negSucc 58366465955076790, Int.ofNat 46456659726656321, Int.ofNat 7802023429361262,
    Int.negSucc 29636283025739008, Int.ofNat 9531487092425379, Int.ofNat 10339890890974672, Int.negSucc 7903680546215247, Int.negSucc 1878623025757498, Int.ofNat 3580996174619682, Int.negSucc 141220477802461, Int.negSucc 1197851376584671,
    Int.ofNat 239048563179025, Int.ofNat 332807988147207, Int.negSucc 94283101370463, Int.negSucc 88473233197541, Int.ofNat 24416080944096, Int.ofNat 28260569194035, Int.negSucc 9302670075014, Int.negSucc 12977214659902,
    Int.ofNat 8235288061076, Int.ofNat 8325569058880, Int.negSucc 6659339295775, Int.negSucc 6154595864830, Int.ofNat 3888964295470, Int.ofNat 4194274202889, Int.negSucc 1686755208002, Int.negSucc 1989432439682,
    Int.ofNat 758260473409, Int.negSucc 197189997907, Int.negSucc 874308341762, Int.ofNat 1630314978311, Int.ofNat 1349484546832, Int.negSucc 1369303580544, Int.negSucc 1089902446564, Int.ofNat 102541356838,
    Int.ofNat 67007795894, Int.ofNat 297589394873, Int.ofNat 319824849136, Int.ofNat 3141900855, Int.negSucc 29678345096, Int.negSucc 34674885980, Int.negSucc 43691369666, Int.negSucc 12950726647,
    Int.negSucc 7505647769, Int.negSucc 2736127926, Int.negSucc 232612460, Int.negSucc 378948233, Int.ofNat 56618849, Int.negSucc 34854686, Int.ofNat 7219791, Int.negSucc 2036634,
    Int.ofNat 411074, Int.negSucc 65723, Int.ofNat 14326, Int.negSucc 523, Int.ofNat 307, Int.ofNat 40, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 16164588066702647, Int.negSucc 30948182918482573, Int.ofNat 27783236821908286, Int.negSucc 25090338070500635, Int.ofNat 24827078253340998, Int.negSucc 27522692428444370, Int.ofNat 32194332714629048, Int.negSucc 36906353360434000,
    Int.ofNat 39091711479160246, Int.negSucc 35406477771864734, Int.ofNat 22378746593307523, Int.ofNat 1697008567872481, Int.negSucc 33351254032838768, Int.ofNat 60517773492010199, Int.negSucc 62948646365579710, Int.ofNat 26094170198583920,
    Int.ofNat 35224203286869067, Int.negSucc 73146206269765972, Int.ofNat 48972569096201919, Int.ofNat 16073011958810506, Int.negSucc 55002121156936169, Int.ofNat 32176392353127385, Int.ofNat 15273347060186498, Int.negSucc 30605839715176499,
    Int.ofNat 8391142559743204, Int.ofNat 12746538064584919, Int.negSucc 10075674553177454, Int.negSucc 2126779836136342, Int.ofNat 5281570911576502, Int.negSucc 735578661533397, Int.negSucc 1887536513637984, Int.ofNat 709571149054613,
    Int.ofNat 488538365049206, Int.negSucc 301761863766275, Int.negSucc 65595842685235, Int.ofNat 82051441914038, Int.negSucc 23770860340831, Int.negSucc 15254917803750, Int.ofNat 25158256448085, Int.ofNat 5593208727102,
    Int.negSucc 13317994960344, Int.negSucc 5954500170603, Int.ofNat 5661978021378, Int.ofNat 5061180520121, Int.negSucc 2984976627461, Int.negSucc 3480210605402, Int.ofNat 2877645411272, Int.ofNat 2497212662373,
    Int.negSucc 3321905782456, Int.negSucc 2142514560813, Int.ofNat 2999510283470, Int.ofNat 1783790051398, Int.negSucc 1366852172156, Int.negSucc 727094935512, Int.negSucc 276281602001, Int.negSucc 434566407012,
    Int.ofNat 399216138491, Int.ofNat 450200754304, Int.ofNat 47355906588, Int.ofNat 36111508358, Int.negSucc 36660335967, Int.negSucc 61692937660, Int.negSucc 18080428976, Int.negSucc 14595242795,
    Int.negSucc 4727231506, Int.negSucc 697488673, Int.negSucc 776266162, Int.ofNat 113977102, Int.negSucc 81251743, Int.ofNat 17538072, Int.negSucc 5318925, Int.ofNat 1088012,
    Int.negSucc 196402, Int.ofNat 39795, Int.negSucc 2469, Int.ofNat 905, Int.ofNat 94, Int.ofNat 4, Int.ofNat 2, Int.negSucc 0
],
  [
    Int.negSucc 6786574232800864, Int.ofNat 13093212455616838, Int.negSucc 11718953070481829, Int.ofNat 9748648112293840, Int.negSucc 7358937123546473, Int.ofNat 4529283255016143, Int.negSucc 775087665956509, Int.negSucc 4382346166662102,
    Int.ofNat 11131063768700304, Int.negSucc 18621571441633521, Int.ofNat 24879762465755102, Int.negSucc 26588425903288459, Int.ofNat 20130248238938120, Int.negSucc 3454866975653037, Int.negSucc 19991953919151615, Int.ofNat 38231494909098203,
    Int.negSucc 35030702635397681, Int.ofNat 5610065679951513, Int.ofNat 29745592804851945, Int.negSucc 38671019331707746, Int.ofNat 11967387677109035, Int.ofNat 21125510473155727, Int.negSucc 25863126858974271, Int.ofNat 3592865613148375,
    Int.ofNat 14493631477853127, Int.negSucc 10316603168968632, Int.negSucc 2907448179670198, Int.ofNat 6636281713953397, Int.negSucc 1196135052368383, Int.negSucc 2601443480108098, Int.ofNat 1276677672742616, Int.ofNat 686837674219379,
    Int.negSucc 612769568949343, Int.negSucc 72551047894089, Int.ofNat 198473221822700, Int.negSucc 62841116391122, Int.negSucc 40659760746051, Int.ofNat 63180457484751, Int.ofNat 655440942105, Int.negSucc 39433073032512,
    Int.ofNat 3451664628437, Int.ofNat 21616545595597, Int.negSucc 1316704182811, Int.negSucc 12561649065383, Int.negSucc 408883458333, Int.ofNat 8444349102554, Int.ofNat 1251908538876, Int.negSucc 5960337387977,
    Int.negSucc 1387294159232, Int.ofNat 3437486877738, Int.ofNat 810830738574, Int.negSucc 680858803541, Int.ofNat 366926782773, Int.negSucc 864272760282, Int.negSucc 1056704883412, Int.ofNat 477878036426,
    Int.ofNat 463553624624, Int.ofNat 110189631411, Int.ofNat 161192531477, Int.negSucc 34445457548, Int.negSucc 74799050266, Int.negSucc 22685632260, Int.negSucc 26474475468, Int.negSucc 7477373398,
    Int.negSucc 1834728131, Int.negSucc 1485253677, Int.ofNat 207378081, Int.negSucc 178348348, Int.ofNat 40187914, Int.negSucc 13060674, Int.ofNat 2742731, Int.negSucc 544539,
    Int.ofNat 105795, Int.negSucc 9035, Int.ofNat 2534, Int.ofNat 198, Int.ofNat 18, Int.ofNat 11, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 3920604987712260, Int.ofNat 7955445624967858, Int.negSucc 8215317840154563, Int.ofNat 8621700120013679, Int.negSucc 9077113565061804, Int.ofNat 9544245592764408, Int.negSucc 9724489140644392, Int.ofNat 9217730847658662,
    Int.negSucc 7426827136420084, Int.ofNat 3914958341519525, Int.ofNat 1491177013501984, Int.negSucc 8236724970783806, Int.ofNat 14673918348900245, Int.negSucc 17858273700015524, Int.ofNat 14230627633753581, Int.negSucc 2235329722904548,
    Int.negSucc 14008695416531430, Int.ofNat 23568525193217882, Int.negSucc 16369542202373483, Int.negSucc 4454640961246005, Int.ofNat 20533562142298055, Int.negSucc 16081885932077261, Int.negSucc 2740789944272696, Int.ofNat 14321152482141520,
    Int.negSucc 8066640749605563, Int.negSucc 4254517311828763, Int.ofNat 7189581600578200, Int.negSucc 1163666197665587, Int.negSucc 3229504560203580, Int.ofNat 1769439850742672, Int.ofNat 872033798539779, Int.negSucc 966948396976039,
    Int.negSucc 86907059556099, Int.ofNat 358507270439495, Int.negSucc 68496521398636, Int.negSucc 95912060171945, Int.ofNat 67041137014533, Int.ofNat 9562299306251, Int.negSucc 43504024614722, Int.ofNat 11475979837100,
    Int.ofNat 25673654446596, Int.negSucc 11815475757608, Int.negSucc 15517527336154, Int.ofNat 7425141646809, Int.ofNat 9703406069446, Int.negSucc 3680815491207, Int.negSucc 5510378780802, Int.ofNat 1813133041018,
    Int.ofNat 1862509756226, Int.negSucc 1487439923660, Int.ofNat 932561323400, Int.ofNat 1824270632913, Int.negSucc 1619381748012, Int.negSucc 1481126712686, Int.ofNat 489430339324, Int.ofNat 240922119748,
    Int.ofNat 200255107157, Int.ofNat 344643857172, Int.negSucc 30026529913, Int.negSucc 69652181644, Int.negSucc 25473743214, Int.negSucc 44538316750, Int.negSucc 10723878198, Int.negSucc 4336281302,
    Int.negSucc 2651388748, Int.ofNat 333543912, Int.negSucc 369474111, Int.ofNat 86924042, Int.negSucc 30275798, Int.ofNat 6585479, Int.negSucc 1412589, Int.ofNat 269073,
    Int.negSucc 28650, Int.ofNat 6755, Int.ofNat 361, Int.ofNat 64, Int.ofNat 35, Int.negSucc 5, Int.ofNat 0, Int.negSucc 3
],
  [
    Int.ofNat 39750645116019, Int.ofNat 30018541233060, Int.negSucc 332035461356928, Int.ofNat 853367284243272, Int.negSucc 1557478428693914, Int.ofNat 2464916954597941, Int.negSucc 3554099254899422, Int.ofNat 4804240806839284,
    Int.negSucc 6031718005312922, Int.ofNat 6889018309736446, Int.negSucc 6838552514545182, Int.ofNat 5281503327013995, Int.negSucc 1835152286258684, Int.negSucc 3274120165691263, Int.ofNat 8604548572706010, Int.negSucc 11430723039756347,
    Int.ofNat 8670160627337996, Int.ofNat 152836500893384, Int.negSucc 10252834055237371, Int.ofNat 13274681755947724, Int.negSucc 5244990001299762, Int.negSucc 6993694788332765, Int.ofNat 11287126873704789, Int.negSucc 3933709430663559,
    Int.negSucc 5501577643987888, Int.ofNat 6506031026855939, Int.negSucc 408883602157366, Int.negSucc 3682449574662534, Int.ofNat 1965887464192988, Int.ofNat 1068629317908074, Int.negSucc 1297232780874229, Int.negSucc 67568454290091,
    Int.ofNat 534218161615596, Int.negSucc 84343507567384, Int.negSucc 168023499350974, Int.ofNat 44942863208755, Int.ofNat 38223990638911, Int.negSucc 14201756731101, Int.ofNat 3807044360358, Int.ofNat 4975159436917,
    Int.negSucc 14269311760485, Int.negSucc 3213533056742, Int.ofNat 12731485177835, Int.ofNat 1971310009532, Int.negSucc 8449970924546, Int.ofNat 75389978460, Int.ofNat 5278278968280, Int.negSucc 2256563323629,
    Int.negSucc 3675257790646, Int.ofNat 3356633483753, Int.ofNat 2719052864419, Int.negSucc 2340982300753, Int.negSucc 1274186464284, Int.ofNat 342688707768, Int.negSucc 299858026980, Int.ofNat 337148244149,
    Int.ofNat 551669493979, Int.negSucc 27174337664, Int.negSucc 26114547117, Int.negSucc 25979502523, Int.negSucc 68970117751, Int.negSucc 13695085889, Int.negSucc 9344637651, Int.negSucc 4402474019,
    Int.ofNat 449155449, Int.negSucc 723592678, Int.ofNat 177564771, Int.negSucc 66471119, Int.ofNat 15068969, Int.negSucc 3449395, Int.ofNat 654954, Int.negSucc 82160,
    Int.ofNat 17191, Int.ofNat 514, Int.ofNat 195, Int.ofNat 89, Int.negSucc 9, Int.ofNat 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 1335749002103405, Int.negSucc 2637295483118297, Int.ofNat 2561923956977398, Int.negSucc 2422883091328472, Int.ofNat 2264950579711622, Int.negSucc 2059094857446365, Int.ofNat 1743208827353819, Int.negSucc 1169630736534304,
    Int.ofNat 228008825359982, Int.ofNat 1075585231750397, Int.negSucc 2606130935001440, Int.ofNat 4009592981308559, Int.negSucc 4829111018557176, Int.ofNat 4403516882275982, Int.negSucc 2309930368346084, Int.negSucc 1373785039192606,
    Int.ofNat 5294052268312853, Int.negSucc 7038994938206751, Int.ofNat 4440954510726320, Int.ofNat 1783607256149738, Int.negSucc 6990462084595132, Int.ofNat 6235281060521667, Int.ofNat 148870888095518, Int.negSucc 5567866038972084,
    Int.ofNat 4507473400811830, Int.ofNat 822492412027762, Int.negSucc 3710676632153918, Int.ofNat 1645083667980782, Int.ofNat 1344570288039376, Int.negSucc 1500476796076794, Int.negSucc 71527124993735, Int.ofNat 714645207434154,
    Int.negSucc 151029582105816, Int.negSucc 243678255557401, Int.ofNat 51627779208809, Int.ofNat 73069003475053, Int.ofNat 20866821457735, Int.negSucc 19498222624510, Int.negSucc 32696033766876, Int.ofNat 103991977127,
    Int.ofNat 23243729591514, Int.ofNat 6080843974608, Int.negSucc 14483711691005, Int.negSucc 6304587385319, Int.ofNat 10106532171702, Int.ofNat 4873489064999, Int.negSucc 7980857965080, Int.negSucc 3419884770859,
    Int.ofNat 5799941618216, Int.ofNat 1930868926646, Int.negSucc 2592545506126, Int.negSucc 105357423150, Int.negSucc 109653268844, Int.negSucc 1121053264567, Int.ofNat 547090360420, Int.ofNat 700362121000,
    Int.negSucc 27083693599, Int.ofNat 79681170236, Int.negSucc 26225738675, Int.negSucc 97126991042, Int.negSucc 15011400132, Int.negSucc 18538236824, Int.negSucc 6758599826, Int.ofNat 420878823,
    Int.negSucc 1341058479, Int.ofNat 342662940, Int.negSucc 138585922, Int.ofNat 32881314, Int.negSucc 7962796, Int.ofNat 1526027, Int.negSucc 217481, Int.ofNat 41857,
    Int.ofNat 325, Int.ofNat 544, Int.ofNat 207, Int.negSucc 19, Int.ofNat 6, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 524551008580711, Int.negSucc 1077403438517220, Int.ofNat 1120172757354546, Int.negSucc 1222610743477873, Int.ofNat 1354159646558409, Int.negSucc 1573873140599157, Int.ofNat 1800214826695977, Int.negSucc 2020440282893066,
    Int.ofNat 2064291007779770, Int.negSucc 1900979119183896, Int.ofNat 1371384592687810, Int.negSucc 508722205079701, Int.negSucc 710662772149896, Int.ofNat 2015278104020202, Int.negSucc 3014819064745229, Int.ofNat 3091450296905156,
    Int.negSucc 1754248778144372, Int.negSucc 804301018590815, Int.ofNat 3407244364662200, Int.negSucc 4014167261801256, Int.ofNat 1635348138467659, Int.ofNat 2240214853541016, Int.negSucc 4083564279449787, Int.ofNat 1957337563110018,
    Int.ofNat 1768092672730043, Int.negSucc 3029545844750890, Int.ofNat 829872295739237, Int.ofNat 1587651859618344, Int.negSucc 1415595846107839, Int.negSucc 213181973023824, Int.ofNat 866467198939297, Int.negSucc 210759532107025,
    Int.negSucc 334070288340743, Int.ofNat 120353734469362, Int.ofNat 104900416833724, Int.ofNat 11464640621093, Int.negSucc 42220138727893, Int.negSucc 55122648253624, Int.ofNat 24217938441845, Int.ofNat 47755240830722,
    Int.negSucc 13641568021216, Int.negSucc 31482234299596, Int.ofNat 6401741776953, Int.ofNat 19874936528575, Int.negSucc 2432817885869, Int.negSucc 12480010665274, Int.ofNat 966825655656, Int.ofNat 6733015072087,
    Int.negSucc 1109212483697, Int.negSucc 1737175712199, Int.ofNat 1955848452870, Int.negSucc 1034183799408, Int.negSucc 1992698494580, Int.ofNat 842260550379, Int.ofNat 663404762609, Int.negSucc 20016469173,
    Int.ofNat 267512010180, Int.negSucc 32490645561, Int.negSucc 121551158957, Int.negSucc 12872078118, Int.negSucc 34075508481, Int.negSucc 9485872329, Int.negSucc 52655785, Int.negSucc 2353120835,
    Int.ofNat 624669502, Int.negSucc 274992981, Int.ofNat 68469983, Int.negSucc 17431784, Int.ofNat 3403331, Int.negSucc 537338, Int.ofNat 97521, Int.negSucc 1197,
    Int.ofNat 1400, Int.ofNat 455, Int.negSucc 37, Int.ofNat 18, Int.negSucc 4, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 298639587596173, Int.ofNat 564080872063074, Int.negSucc 528467369559874, Int.ofNat 427432449114816, Int.negSucc 328045943064730, Int.ofNat 167546488209813, Int.ofNat 10023130258435, Int.negSucc 278054610298465,
    Int.ofNat 591128044167727, Int.negSucc 954253176007956, Int.ofNat 1268699344710901, Int.negSucc 1444616392606333, Int.ofNat 1370514308192448, Int.negSucc 924404812786176, Int.ofNat 129448588940011, Int.ofNat 920155291336894,
    Int.negSucc 1777243100455970, Int.ofNat 1967000840606964, Int.negSucc 1046681219413124, Int.negSucc 690780796030429, Int.ofNat 2127239356122264, Int.negSucc 1979823883948155, Int.ofNat 78197639632350, Int.ofNat 1818589372009280,
    Int.negSucc 1800966932062076, Int.negSucc 47046527245504, Int.ofNat 1512697651881008, Int.negSucc 973391609817717, Int.negSucc 459654859486883, Int.ofNat 883465420541608, Int.negSucc 146968968788028, Int.negSucc 439334532903505,
    Int.ofNat 195871336913684, Int.ofNat 150919951177042, Int.negSucc 60347421481571, Int.negSucc 56166472134045, Int.negSucc 27265062069970, Int.ofNat 40324173715727, Int.ofNat 45060806111852, Int.negSucc 34341759642725,
    Int.negSucc 34721811676903, Int.ofNat 24501878586216, Int.ofNat 21677716219946, Int.negSucc 14893212604940, Int.negSucc 11741742370000, Int.ofNat 8664540220022, Int.ofNat 4326935683178, Int.negSucc 5647656077677,
    Int.ofNat 833151578815, Int.ofNat 4219011219561, Int.negSucc 2516009836607, Int.negSucc 2481745810691, Int.ofNat 1183703362402, Int.ofNat 294326309598, Int.ofNat 24771037468, Int.ofNat 540665251385,
    Int.negSucc 56099980375, Int.negSucc 128195918181, Int.negSucc 5719750243, Int.negSucc 58289501907, Int.negSucc 11905606619, Int.negSucc 1544285487, Int.negSucc 3908503379, Int.ofNat 1075211779,
    Int.negSucc 520356109, Int.ofNat 136182404, Int.negSucc 36283007, Int.ofNat 7267953, Int.negSucc 1249128, Int.ofNat 217818, Int.negSucc 6660, Int.ofNat 3366,
    Int.ofNat 944, Int.negSucc 68, Int.ofNat 45, Int.negSucc 8, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LL_cc0_p4 : List (List Int) := [
  [
    Int.negSucc 331946146209628, Int.ofNat 659181478506229, Int.negSucc 657589563964657, Int.ofNat 648902403978012, Int.negSucc 654978106932027, Int.ofNat 675356777250595, Int.negSucc 700431006119121, Int.ofNat 693359796741181,
    Int.negSucc 608079314498160, Int.ofNat 434885398491648, Int.negSucc 156763911963799, Int.negSucc 177464316429081, Int.ofNat 552674839890667, Int.negSucc 852836143206583, Int.ofNat 1000543667224960, Int.negSucc 841467212856278,
    Int.ofNat 349653176373212, Int.ofNat 383625087150124, Int.negSucc 1028943652917760, Int.ofNat 1128808222708297, Int.negSucc 479201678737580, Int.negSucc 598219863740220, Int.ofNat 1186605349509668, Int.negSucc 678284818857120,
    Int.negSucc 475847512475675, Int.ofNat 1040337902357875, Int.negSucc 384097410407085, Int.negSucc 584130208835312, Int.ofNat 670524796272579, Int.ofNat 47504569561052, Int.negSucc 492335018235227, Int.ofNat 172863433771900,
    Int.ofNat 226032406668937, Int.negSucc 141101758414716, Int.negSucc 79750434541331, Int.ofNat 52820997851988, Int.ofNat 42411679845414, Int.negSucc 2456787301262, Int.negSucc 40065942120560, Int.negSucc 10481392521129,
    Int.ofNat 35036872755812, Int.ofNat 7967945420736, Int.negSucc 24861794265545, Int.negSucc 2278357066135, Int.ofNat 15504028424950, Int.negSucc 2670790202259, Int.negSucc 9333895934212, Int.ofNat 5311140081052,
    Int.ofNat 5399092787938, Int.negSucc 4416964324054, Int.negSucc 2040478376913, Int.ofNat 1440367780479, Int.negSucc 520770741286, Int.ofNat 165679824835, Int.ofNat 871739206698, Int.negSucc 111965475908,
    Int.negSucc 95769167359, Int.ofNat 6539499049, Int.negSucc 93059610641, Int.negSucc 12703498724, Int.negSucc 5010298852, Int.negSucc 6139771359, Int.ofNat 1745537159, Int.negSucc 940671860,
    Int.ofNat 258948595, Int.negSucc 71953002, Int.ofNat 14866935, Int.negSucc 2746377, Int.ofNat 466930, Int.negSucc 22013, Int.ofNat 7632, Int.ofNat 1845,
    Int.negSucc 107, Int.ofNat 102, Int.negSucc 19, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 9838628516105, Int.negSucc 16543342218060, Int.negSucc 3675565951369, Int.ofNat 35187264263688, Int.negSucc 90027887230817, Int.ofNat 166462038491268, Int.negSucc 261002516253237, Int.ofNat 366625258911102,
    Int.negSucc 458443330808847, Int.ofNat 536583470706137, Int.negSucc 559267369624923, Int.ofNat 534407920176329, Int.negSucc 404473427142209, Int.ofNat 199451045200754, Int.ofNat 102428847659672, Int.negSucc 400977465194587,
    Int.ofNat 617785947999746, Int.negSucc 614111622411948, Int.ofNat 324372857808203, Int.ofNat 146086674979155, Int.negSucc 562480324265998, Int.ofNat 562714248333457, Int.negSucc 122808256671793, Int.negSucc 411927151881455,
    Int.ofNat 495738366832078, Int.negSucc 8599784467779, Int.negSucc 435499564134663, Int.ofNat 310467780728393, Int.ofNat 205705589089303, Int.negSucc 399477944921754, Int.ofNat 25661573854786, Int.ofNat 290121860943838,
    Int.negSucc 140727272526574, Int.negSucc 134971445450905, Int.ofNat 136101152229658, Int.ofNat 49787520376235, Int.negSucc 86318479328463, Int.negSucc 28907855476946, Int.ofNat 45651391216432, Int.ofNat 26892824731363,
    Int.negSucc 25101223963832, Int.negSucc 22348767476919, Int.ofNat 17224914274947, Int.ofNat 15183488191448, Int.negSucc 14128461976989, Int.negSucc 8790305599837, Int.ofNat 11132990088177, Int.ofNat 3959479934697,
    Int.negSucc 6265677903714, Int.negSucc 186065391518, Int.ofNat 1367853765437, Int.negSucc 1799572465593, Int.ofNat 486020384839, Int.ofNat 1192056931251, Int.negSucc 214159731678, Int.ofNat 2873576906,
    Int.ofNat 20935984853, Int.negSucc 138889145484, Int.negSucc 9818066721, Int.negSucc 11876949075, Int.negSucc 9104380370, Int.ofNat 2667630513, Int.negSucc 1627308696, Int.ofNat 471201444,
    Int.negSucc 136187384, Int.ofNat 29138732, Int.negSucc 5731207, Int.ofNat 960669, Int.negSucc 59288, Int.ofNat 16264, Int.ofNat 3445, Int.negSucc 140,
    Int.ofNat 220, Int.negSucc 43, Int.ofNat 5, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 173064785092898, Int.negSucc 332284972013056, Int.ofNat 337904632292238, Int.negSucc 312432128042512, Int.ofNat 308622705028403, Int.negSucc 270698823074853, Int.ofNat 255516159497796, Int.negSucc 189397409495456,
    Int.ofNat 135126009451652, Int.negSucc 17354937259288, Int.negSucc 83487462750333, Int.ofNat 226165916325698, Int.negSucc 325762443691923, Int.ofNat 405758274459773, Int.negSucc 403171247232504, Int.ofNat 300786450243944,
    Int.negSucc 120621544829501, Int.negSucc 142550814020865, Int.ofNat 326296689086765, Int.negSucc 402018443472549, Int.ofNat 237928146690640, Int.ofNat 42655863589445, Int.negSucc 245351276655728, Int.ofNat 228505568683069,
    Int.ofNat 33264476905040, Int.negSucc 169835924166172, Int.ofNat 47664485400987, Int.ofNat 166741437696346, Int.negSucc 173674585477396, Int.negSucc 127099062619538, Int.ofNat 261312568139875, Int.negSucc 26365052437911,
    Int.negSucc 201387935713895, Int.ofNat 150188286091004, Int.ofNat 88125326055271, Int.negSucc 166544108201583, Int.negSucc 20899667207345, Int.ofNat 122202047636438, Int.ofNat 2641987368276, Int.negSucc 75400397746395,
    Int.negSucc 2077046046324, Int.ofNat 45471591111633, Int.ofNat 2408605145713, Int.negSucc 28461860052185, Int.negSucc 922573186777, Int.ofNat 16972780021937, Int.negSucc 1338192772765, Int.negSucc 7276228592390,
    Int.ofNat 3297005115834, Int.ofNat 631023058314, Int.negSucc 3415407904528, Int.ofNat 1078699977229, Int.ofNat 1391285045148, Int.negSucc 369245857938, Int.ofNat 196788354545, Int.ofNat 29964832305,
    Int.negSucc 193878148710, Int.negSucc 506058350, Int.negSucc 24053241323, Int.negSucc 12702105125, Int.ofNat 3825702890, Int.negSucc 2698330740, Int.ofNat 821366081, Int.negSucc 246388798,
    Int.ofNat 54745370, Int.negSucc 11385360, Int.ofNat 1898881, Int.negSucc 141538, Int.ofNat 32844, Int.ofNat 6083, Int.negSucc 100, Int.ofNat 450,
    Int.negSucc 90, Int.ofNat 13, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.ofNat 72167292236430, Int.negSucc 124489582228059, Int.ofNat 152020593037792, Int.negSucc 144042406448647, Int.ofNat 186518393167766, Int.negSucc 201264485939517, Int.ofNat 254472903696643, Int.negSucc 272572287042029,
    Int.ofNat 296929071113527, Int.negSucc 287382389444939, Int.ofNat 256334841905361, Int.negSucc 208931411778862, Int.ofNat 109240937023241, Int.negSucc 19185284379695, Int.negSucc 130813828766237, Int.ofNat 217259474334429,
    Int.negSucc 308911303015722, Int.ofNat 278946995291490, Int.negSucc 180576459749076, Int.ofNat 15331504066984, Int.ofNat 170378088607500, Int.negSucc 214808780342114, Int.ofNat 181756049774845, Int.negSucc 24006943739529,
    Int.negSucc 63399407057082, Int.ofNat 25319258961866, Int.negSucc 8863036047007, Int.ofNat 24649475513226, Int.negSucc 134521856812815, Int.ofNat 113739566885789, Int.ofNat 121810606699653, Int.negSucc 212789994076373,
    Int.ofNat 61664524536104, Int.ofNat 151518844233750, Int.negSucc 189944169358208, Int.negSucc 42522105161486, Int.ofNat 191537072050730, Int.negSucc 18438554483063, Int.negSucc 134086846169022, Int.ofNat 30439952443320,
    Int.ofNat 79394430847531, Int.negSucc 23487102552995, Int.negSucc 43561685698622, Int.ofNat 15572146313567, Int.ofNat 21251203515032, Int.negSucc 10927165330908, Int.negSucc 6559592667830, Int.ofNat 8235917550046,
    Int.negSucc 1119330378792, Int.negSucc 5096015387454, Int.ofNat 2021180478421, Int.ofNat 1332251061454, Int.negSucc 569867570248, Int.ofNat 510844798944, Int.ofNat 21005425801, Int.negSucc 252948735887,
    Int.ofNat 18339655122, Int.negSucc 43820913051, Int.negSucc 16582012706, Int.ofNat 5122167798, Int.negSucc 4295302439, Int.ofNat 1372951511, Int.negSucc 426662365, Int.ofNat 98638551,
    Int.negSucc 21577529, Int.ofNat 3607235, Int.negSucc 309213, Int.ofNat 63086, Int.ofNat 10091, Int.ofNat 189, Int.ofNat 865, Int.negSucc 178,
    Int.ofNat 28, Int.negSucc 3, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 66821075926230, Int.ofNat 123581137083041, Int.negSucc 129370223351383, Int.ofNat 109531767411178, Int.negSucc 105015974191486, Int.ofNat 61913650018187, Int.negSucc 42200074137282, Int.negSucc 22548497615584,
    Int.ofNat 45468618890250, Int.negSucc 119044561287510, Int.ofNat 138183062127199, Int.negSucc 206323282606286, Int.ofNat 208916769632195, Int.negSucc 231675024100690, Int.ofNat 188674160457144, Int.negSucc 121530410606562,
    Int.ofNat 28864879759255, Int.ofNat 105408237441037, Int.negSucc 172328912678800, Int.ofNat 239362490366883, Int.negSucc 172608275424958, Int.ofNat 75932556491248, Int.ofNat 44082038397554, Int.negSucc 142584794572071,
    Int.ofNat 112807638596235, Int.negSucc 99425005876675, Int.ofNat 46329497854757, Int.ofNat 8032686131571, Int.negSucc 57332837730828, Int.ofNat 172623858566338, Int.negSucc 123293031503609, Int.negSucc 80661562820294,
    Int.ofNat 190800076965296, Int.negSucc 126909771701663, Int.negSucc 97622384846760, Int.ofNat 219160575015831, Int.negSucc 12200124372184, Int.negSucc 186092786652908, Int.ofNat 58901145120292, Int.ofNat 115037239866329,
    Int.negSucc 56494460026454, Int.negSucc 58142911162088, Int.ofNat 39171548719402, Int.ofNat 23024896147198, Int.negSucc 24207996866819, Int.negSucc 3503032029777, Int.ofNat 14111245395073, Int.negSucc 4129023981308,
    Int.negSucc 6488151575937, Int.ofNat 3349597444725, Int.ofNat 881378537304, Int.negSucc 792232739232, Int.ofNat 958905516432, Int.negSucc 22617418810, Int.negSucc 307771085476, Int.ofNat 49617323474,
    Int.negSucc 73571235943, Int.negSucc 20066459733, Int.ofNat 6347817531, Int.negSucc 6573960475, Int.ofNat 2203031169, Int.negSucc 708053826, Int.ofNat 170530576, Int.negSucc 39083003,
    Int.ofNat 6587214, Int.negSucc 627596, Int.ofNat 114944, Int.ofNat 15920, Int.ofNat 1006, Int.ofNat 1628, Int.negSucc 355, Int.ofNat 62,
    Int.negSucc 9, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 78527241963745, Int.ofNat 133369814221200, Int.negSucc 159686086009240, Int.ofNat 139701725614865, Int.negSucc 168473193988732, Int.ofNat 151802890871786, Int.negSucc 174773042606861, Int.ofNat 152104865133477,
    Int.negSucc 152992062441719, Int.ofNat 118350243820020, Int.negSucc 87985912048895, Int.ofNat 44305482515440, Int.ofNat 19631227930366, Int.negSucc 63278641718824, Int.ofNat 142059134074621, Int.negSucc 157943018686742,
    Int.ofNat 196772745470401, Int.negSucc 149175734796100, Int.ofNat 93904707162127, Int.ofNat 2577242265365, Int.negSucc 113272355394478, Int.ofNat 151038421442307, Int.negSucc 177650033935910, Int.ofNat 92211446894042,
    Int.negSucc 5044174854349, Int.negSucc 66812035637617, Int.ofNat 139642643631761, Int.negSucc 113862949099002, Int.ofNat 76872999340585, Int.ofNat 24563393009174, Int.negSucc 173302843189242, Int.ofNat 153754830032959,
    Int.negSucc 1522037168472, Int.negSucc 153495410966023, Int.ofNat 181937100073213, Int.ofNat 30205336224353, Int.negSucc 212758097569828, Int.ofNat 64173859636170, Int.ofNat 147255661521032, Int.negSucc 85017158677562,
    Int.negSucc 72363495717419, Int.ofNat 65417506444472, Int.ofNat 22777720434930, Int.negSucc 39664264391044, Int.ofNat 1815792263999, Int.ofNat 20258372083893, Int.negSucc 8416620102190, Int.negSucc 7279190345431,
    Int.ofNat 5042825826937, Int.negSucc 51024035012, Int.negSucc 1000549519076, Int.ofNat 1538410884929, Int.negSucc 118576191354, Int.negSucc 347767216628, Int.ofNat 95299685311, Int.negSucc 115398460666,
    Int.negSucc 22131699266, Int.ofNat 7171314948, Int.negSucc 9688165004, Int.ofNat 3397000780, Int.negSucc 1127363850, Int.ofNat 283033976, Int.negSucc 67747426, Int.ofNat 11564502,
    Int.negSucc 1195658, Int.ofNat 199516, Int.ofNat 23605, Int.ofNat 2975, Int.ofNat 2937, Int.negSucc 676, Int.ofNat 127, Int.negSucc 19,
    Int.ofNat 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 897427280393, Int.ofNat 1230620514988, Int.negSucc 1059870135608, Int.ofNat 10942611240908, Int.negSucc 17288510441932, Int.ofNat 43584019465634, Int.negSucc 57419310094178, Int.ofNat 94424718275496,
    Int.negSucc 99747293985453, Int.ofNat 133597737552902, Int.negSucc 123606894911638, Int.ofNat 147746429172807, Int.negSucc 119991488679565, Int.ofNat 116431797568070, Int.negSucc 65658735448123, Int.ofNat 18902376991612,
    Int.ofNat 40526475583204, Int.negSucc 110636763219633, Int.ofNat 133481419311914, Int.negSucc 161800869833500, Int.ofNat 106024030554119, Int.negSucc 44133068741482, Int.negSucc 45776576953680, Int.ofNat 129847474896707,
    Int.negSucc 132096093831924, Int.ofNat 117463787758134, Int.negSucc 26625952688759, Int.negSucc 73482094584157, Int.ofNat 121603113123383, Int.negSucc 145212540525841, Int.ofNat 43386084896310, Int.ofNat 114900489860082,
    Int.negSucc 162030014704930, Int.ofNat 86585982807499, Int.ofNat 90138699887613, Int.negSucc 198376402578901, Int.ofNat 36517891892950, Int.ofNat 168736445248519, Int.negSucc 96264235591564, Int.negSucc 86902795928154,
    Int.ofNat 87818181382031, Int.ofNat 22519916346045, Int.negSucc 55182979462523, Int.ofNat 8382015690396, Int.ofNat 26123316672442, Int.negSucc 13685463632022, Int.negSucc 7334807222543, Int.ofNat 7022729322264,
    Int.negSucc 1471610411524, Int.negSucc 1158878569795, Int.ofNat 2228346307581, Int.negSucc 280836009891, Int.negSucc 362298232971, Int.ofNat 155788409215, Int.negSucc 170608799920, Int.negSucc 21486883552,
    Int.ofNat 7164238622, Int.negSucc 13767716796, Int.ofNat 5039005310, Int.negSucc 1724075777, Int.ofNat 451232896, Int.negSucc 112511796, Int.ofNat 19517503, Int.negSucc 2150515,
    Int.ofNat 330244, Int.ofNat 32555, Int.ofNat 7278, Int.ofNat 4993, Int.negSucc 1194, Int.ofNat 227, Int.negSucc 29, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 50649505082964, Int.negSucc 85592582920478, Int.ofNat 101458193484382, Int.negSucc 85138900617453, Int.ofNat 97926155784596, Int.negSucc 75848871860226, Int.ofNat 78974269058455, Int.negSucc 49726140573097,
    Int.ofNat 42639078010785, Int.negSucc 11217474298316, Int.negSucc 7662613760430, Int.ofNat 37992004204306, Int.negSucc 69148991084219, Int.ofNat 88479495419953, Int.negSucc 118107800941309, Int.ofNat 108610733925914,
    Int.negSucc 110457044766091, Int.ofNat 61982107976956, Int.negSucc 18902385638670, Int.negSucc 45030349105543, Int.ofNat 104447086049925, Int.negSucc 120356828059564, Int.ofNat 123346339123617, Int.negSucc 55847573095555,
    Int.negSucc 18739429380741, Int.ofNat 87790760187349, Int.negSucc 137171140638081, Int.ofNat 97277612887885, Int.negSucc 24984391166812, Int.negSucc 70784728284829, Int.ofNat 151787759917701, Int.negSucc 102179265829506,
    Int.negSucc 26419583204795, Int.ofNat 130258860370433, Int.negSucc 139831738224041, Int.negSucc 15808684581650, Int.ofNat 170592527159942, Int.negSucc 82364995958467, Int.negSucc 100939831049517, Int.ofNat 99585387349215,
    Int.ofNat 24888029738854, Int.negSucc 68377497791415, Int.ofNat 14345982703594, Int.ofNat 31416356029190, Int.negSucc 19306321330872, Int.negSucc 6792174498750, Int.ofNat 9167838687636, Int.negSucc 3278791338595,
    Int.negSucc 1247085388099, Int.ofNat 2991439703651, Int.negSucc 514400307223, Int.negSucc 343716687587, Int.ofNat 229589388120, Int.negSucc 239244575823, Int.negSucc 16779149455, Int.ofNat 5873142017,
    Int.negSucc 18892315248, Int.ofNat 7198270071, Int.negSucc 2535132827, Int.ofNat 691410266, Int.negSucc 179188579, Int.ofNat 31670421, Int.negSucc 3670292, Int.ofNat 522770,
    Int.ofNat 41291, Int.ofNat 15486, Int.ofNat 8245, Int.negSucc 2082, Int.ofNat 414, Int.negSucc 55, Int.ofNat 3, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
]
]

private def st_LL_cc0_p5 : List (List Int) := [
  [
    Int.ofNat 26305554268767, Int.negSucc 51592707782667, Int.ofNat 54579288304939, Int.negSucc 57250278799934, Int.ofNat 62758348408601, Int.negSucc 71802217243902, Int.ofNat 77623786767171, Int.negSucc 88613496762178,
    Int.ofNat 85958632228271, Int.negSucc 92450061082784, Int.ofNat 77567023452854, Int.negSucc 76467239890743, Int.ofNat 48436868386472, Int.negSucc 33543868108810, Int.negSucc 5167166711783, Int.ofNat 34595888189923,
    Int.negSucc 68105333545983, Int.ofNat 95696955286780, Int.negSucc 96318655853234, Int.ofNat 91634617088243, Int.negSucc 44498616310637, Int.negSucc 4268630648182, Int.ofNat 62662903097898, Int.negSucc 107398269590663,
    Int.ofNat 101152658896502, Int.negSucc 70084556674317, Int.negSucc 6367744178773, Int.ofNat 83532963439421, Int.negSucc 110246881171308, Int.ofNat 94107587256245, Int.negSucc 4346835220562, Int.negSucc 102778653503167,
    Int.ofNat 120780826862312, Int.negSucc 53416418488193, Int.negSucc 68621590461779, Int.ofNat 146245585705854, Int.negSucc 45267702830618, Int.negSucc 110709893687280, Int.ofNat 95852404692068, Int.ofNat 31544708889449,
    Int.negSucc 76841200184784, Int.ofNat 17535162603702, Int.ofNat 36055080370913, Int.negSucc 24388242269598, Int.negSucc 6054588532819, Int.ofNat 11330055795510, Int.negSucc 5261662621603, Int.negSucc 1274417050408,
    Int.ofNat 3779721253930, Int.negSucc 811048003043, Int.negSucc 290521310244, Int.ofNat 313471621404, Int.negSucc 319734522021, Int.negSucc 6917756161, Int.ofNat 2936452003, Int.negSucc 25065189528,
    Int.ofNat 9912890141, Int.negSucc 3587949429, Int.ofNat 1018816062, Int.negSucc 273874427, Int.ofNat 49405703, Int.negSucc 5961460, Int.ofNat 792632, Int.ofNat 46698,
    Int.ofNat 30106, Int.ofNat 13127, Int.negSucc 3533, Int.ofNat 749, Int.negSucc 111, Int.ofNat 12, Int.negSucc 5, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 19475685280762, Int.ofNat 32393397706988, Int.negSucc 37945586287867, Int.ofNat 29337699788749, Int.negSucc 30968587348202, Int.ofNat 15767985554780, Int.negSucc 10203490346253, Int.negSucc 9727759538345,
    Int.ofNat 17710416232861, Int.negSucc 36008618304386, Int.ofNat 45151341066592, Int.negSucc 59900391071950, Int.ofNat 69544823106088, Int.negSucc 73785042704436, Int.ofNat 75527501193616, Int.negSucc 59640308486110,
    Int.ofNat 43913085480930, Int.negSucc 7821454804969, Int.negSucc 24203096947059, Int.ofNat 59764245902147, Int.negSucc 84473807362284, Int.ofNat 82878874258919, Int.negSucc 65622141802416, Int.ofNat 15367870767859,
    Int.ofNat 38878204714483, Int.negSucc 80347969109418, Int.ofNat 98101039390933, Int.negSucc 59579235982358, Int.negSucc 5160413108539, Int.ofNat 70173275836625, Int.negSucc 108777138991633, Int.ofNat 63243063384041,
    Int.ofNat 28859607962561, Int.negSucc 95064822157499, Int.ofNat 97128809136428, Int.ofNat 2617205154614, Int.negSucc 110353325037789, Int.ofNat 75776282336684, Int.ofNat 41749169018363, Int.negSucc 78454790887136,
    Int.ofNat 16249200820402, Int.ofNat 39922581734218, Int.negSucc 27936151275720, Int.negSucc 5668502760666, Int.ofNat 13343594741636, Int.negSucc 7127136615032, Int.negSucc 1283556789623, Int.ofNat 4541133194568,
    Int.negSucc 1147523624079, Int.negSucc 209570101076, Int.ofNat 403078496311, Int.negSucc 408757234416, Int.ofNat 8537667801, Int.negSucc 1774208094, Int.negSucc 32190832223, Int.ofNat 13173548596,
    Int.negSucc 4892475421, Int.ofNat 1444542790, Int.negSucc 401972947, Int.ofNat 74095420, Int.negSucc 9236389, Int.ofNat 1151160, Int.ofNat 45263, Int.ofNat 53855,
    Int.ofNat 20187, Int.negSucc 5700, Int.ofNat 1224, Int.negSucc 166, Int.ofNat 12, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.negSucc 27838064821994, Int.ofNat 54378870572690, Int.negSucc 56706902515021, Int.ofNat 56676087824583, Int.negSucc 59039359922870, Int.ofNat 59023078563956, Int.negSucc 58536038563012, Int.ofNat 56303612120233,
    Int.negSucc 50720329142706, Int.ofNat 45286269603894, Int.negSucc 33408276521389, Int.ofNat 23197204757421, Int.negSucc 4338959576228, Int.negSucc 11275782983613, Int.ofNat 32998630140265, Int.negSucc 49167124583598,
    Int.ofNat 62296791223005, Int.negSucc 67390332761554, Int.ofNat 57785388069038, Int.negSucc 39981494242744, Int.ofNat 6072267454145, Int.ofNat 29062922177769, Int.negSucc 59761273794081, Int.ofNat 77208918307501,
    Int.negSucc 63187829980714, Int.ofNat 29858112453216, Int.ofNat 21909015837290, Int.negSucc 69785205621714, Int.ofNat 78952388194620, Int.negSucc 54623679621438, Int.negSucc 8686006160033, Int.ofNat 75033556779683,
    Int.negSucc 82179889868602, Int.ofNat 35672193634194, Int.ofNat 43313102394217, Int.negSucc 95225785153151, Int.ofNat 43638816359426, Int.ofNat 52078029220889, Int.negSucc 71911412036554, Int.ofNat 10038715265235,
    Int.ofNat 42606907566372, Int.negSucc 29074323563951, Int.negSucc 6115378290340, Int.ofNat 15023777987457, Int.negSucc 8551947475820, Int.negSucc 1340740120469, Int.ofNat 5224576774706, Int.negSucc 1487060990708,
    Int.negSucc 116346015792, Int.ofNat 493736886966, Int.negSucc 501354455602, Int.ofNat 29027762295, Int.negSucc 8027422720, Int.negSucc 40061446794, Int.ofNat 16910633182, Int.negSucc 6433826499,
    Int.ofNat 1971867882, Int.negSucc 566834959, Int.ofNat 106818754, Int.negSucc 13675079, Int.ofNat 1605385, Int.ofNat 30723, Int.ofNat 90542, Int.ofNat 29896,
    Int.negSucc 8866, Int.ofNat 1944, Int.negSucc 255, Int.ofNat 13, Int.ofNat 2, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3
],
  [
    Int.negSucc 169844864556, Int.ofNat 1509415772374, Int.negSucc 1580626165787, Int.ofNat 4621477120862, Int.negSucc 7635889933737, Int.ofNat 14931509239416, Int.negSucc 21792707279294, Int.ofNat 30988508812767,
    Int.negSucc 37165130945782, Int.ofNat 43867337194618, Int.negSucc 47643924960389, Int.ofNat 50840167502286, Int.negSucc 50930487104959, Int.ofNat 46868182639084, Int.negSucc 38832454673136, Int.ofNat 23883245497953,
    Int.negSucc 5980462523664, Int.negSucc 16279260531703, Int.ofNat 37244251206912, Int.negSucc 52373077720590, Int.ofNat 59526010189409, Int.negSucc 49301971601460, Int.ofNat 28192573434995, Int.ofNat 5899378493488,
    Int.negSucc 40922982815127, Int.ofNat 60574677104013, Int.negSucc 62896094214043, Int.ofNat 31767019640173, Int.ofNat 13947755381897, Int.negSucc 53533070617149, Int.ofNat 72011820348724, Int.negSucc 39291265102736,
    Int.negSucc 18400183544214, Int.ofNat 61829066954432, Int.negSucc 65724568274206, Int.ofNat 8064340683403, Int.ofNat 57729288267170, Int.negSucc 57412210145737, Int.ofNat 103277296826, Int.ofNat 43335148880797,
    Int.negSucc 27292326159150, Int.negSucc 7595974770820, Int.ofNat 16165510845989, Int.negSucc 9249661588004, Int.negSucc 1512956806825, Int.ofNat 5781986257551, Int.negSucc 1784295854956, Int.negSucc 32693598942,
    Int.ofNat 581088329696, Int.negSucc 591279569418, Int.ofNat 52809757182, Int.negSucc 15167913168, Int.negSucc 48356001426, Int.ofNat 20987905937, Int.negSucc 8167083635, Int.ofNat 2592760175,
    Int.negSucc 768261015, Int.ofNat 148019530, Int.negSucc 19373737, Int.ofNat 2151516, Int.negSucc 3220, Int.ofNat 144215, Int.ofNat 42204, Int.negSucc 13038,
    Int.ofNat 2928, Int.negSucc 409, Int.ofNat 47, Int.negSucc 14, Int.ofNat 4, Int.negSucc 4, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 19837009230228, Int.negSucc 39771415005439, Int.ofNat 39994500170308, Int.negSucc 40076564534617, Int.ofNat 39313857381742, Int.negSucc 37052282776753, Int.ofNat 33032176867644, Int.negSucc 27708216607880,
    Int.ofNat 21435838155175, Int.negSucc 14282586849434, Int.ofNat 5948181275379, Int.ofNat 3994847278954, Int.negSucc 14697092255312, Int.ofNat 26307918216282, Int.negSucc 35672817139617, Int.ofNat 43689743899173,
    Int.negSucc 44894512514364, Int.ofNat 42056572439534, Int.negSucc 29495352433660, Int.ofNat 12235880514845, Int.ofNat 10233659468022, Int.negSucc 32815655555841, Int.ofNat 46417040218604, Int.negSucc 51590437113886,
    Int.ofNat 36004358216904, Int.negSucc 10308811586381, Int.negSucc 22732613981324, Int.ofNat 50519883030775, Int.negSucc 51947663130492, Int.ofNat 33427828622973, Int.ofNat 8251442139390, Int.negSucc 47685946663890,
    Int.ofNat 53750304898281, Int.negSucc 28757433592847, Int.negSucc 20860749757525, Int.ofNat 54888362131549, Int.negSucc 37166563375360, Int.negSucc 10948212484968, Int.ofNat 41219216107297, Int.negSucc 22645700077360,
    Int.negSucc 9900604927696, Int.ofNat 16558219750195, Int.negSucc 9038293898799, Int.negSucc 1839313562516, Int.ofNat 6168200465326, Int.negSucc 1992835283784, Int.ofNat 17817504161, Int.ofNat 661240922760,
    Int.negSucc 671536080449, Int.ofNat 77048926674, Int.negSucc 22156106968, Int.negSucc 56654492719, Int.ofNat 25205414071, Int.negSucc 10015870056, Int.ofNat 3285369719, Int.negSucc 1001124684,
    Int.ofNat 197142299, Int.negSucc 26299538, Int.ofNat 2780072, Int.negSucc 64118, Int.ofNat 217688, Int.ofNat 57839, Int.negSucc 18795, Int.ofNat 4384,
    Int.negSucc 646, Int.ofNat 82, Int.negSucc 18, Int.ofNat 4, Int.negSucc 4, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 8027626038377, Int.negSucc 15448833277408, Int.ofNat 17096201997748, Int.negSucc 17726303021210, Int.ofNat 21208804682487, Int.negSucc 23794224030462, Int.ofNat 28950663198375, Int.negSucc 31595147732230,
    Int.ofNat 35581429517342, Int.negSucc 35881120418132, Int.ofNat 37412708519819, Int.negSucc 34762291415845, Int.ofNat 32509693537566, Int.negSucc 25253506159430, Int.ofNat 17016832039603, Int.negSucc 4758944679021,
    Int.negSucc 8728019826784, Int.ofNat 21731031918249, Int.negSucc 34178510627264, Int.ofNat 38703610862477, Int.negSucc 39549784972773, Int.ofNat 27494238143740, Int.negSucc 11094305130034, Int.negSucc 11746057018181,
    Int.ofNat 32853832924950, Int.negSucc 41825213911670, Int.ofNat 40511420593229, Int.negSucc 17840729946366, Int.negSucc 10381783041165, Int.ofNat 35754898917811, Int.negSucc 46644239035043, Int.ofNat 27188767351915,
    Int.ofNat 4737217389856, Int.negSucc 35580685555810, Int.ofNat 42873738592012, Int.negSucc 15208186540949, Int.negSucc 19964097223815, Int.ofNat 35734128537705, Int.negSucc 15830888073663, Int.negSucc 12433242926886,
    Int.ofNat 16028595609364, Int.negSucc 7892026100781, Int.negSucc 2307583777822, Int.ofNat 6341301152428, Int.negSucc 2074158557998, Int.ofNat 15903408047, Int.ofNat 730410572022, Int.negSucc 735058376342,
    Int.ofNat 98227773649, Int.negSucc 27726505923, Int.negSucc 64467790439, Int.ofNat 29312452733, Int.negSucc 11875645510, Int.ofNat 4013457453, Int.negSucc 1254605146, Int.ofNat 252356485,
    Int.negSucc 34239233, Int.ofNat 3468738, Int.negSucc 157581, Int.ofNat 313113, Int.ofNat 76426, Int.negSucc 26338, Int.ofNat 6540, Int.negSucc 1094,
    Int.ofNat 162, Int.negSucc 18, Int.negSucc 10, Int.ofNat 8, Int.negSucc 6, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 11956956158019, Int.ofNat 25274331183923, Int.negSucc 23873981167199, Int.ofNat 24799194914540, Int.negSucc 22230319956142, Int.ofNat 20639256012685, Int.negSucc 15388869841426, Int.ofNat 11275720045597,
    Int.negSucc 5255885836165, Int.ofNat 230420241453, Int.ofNat 5875828887115, Int.negSucc 12553298311883, Int.ofNat 18705255778759, Int.negSucc 25902799965706, Int.ofNat 29209714354014, Int.negSucc 33053562874237,
    Int.ofNat 29631978543458, Int.negSucc 25909159921919, Int.ofNat 14127857906060, Int.negSucc 2009874065707, Int.negSucc 13243220770275, Int.ofNat 26743450130300, Int.negSucc 33001414828359, Int.ofNat 34500744022874,
    Int.negSucc 21536904774942, Int.ofNat 5262357232179, Int.ofNat 16771002118592, Int.negSucc 33036600104620, Int.ofNat 34207909029544, Int.negSucc 24236629867462, Int.negSucc 2310822024626, Int.ofNat 25070553219359,
    Int.negSucc 34227191704863, Int.ofNat 24772145957684, Int.ofNat 3690275445917, Int.negSucc 24418387153873, Int.ofNat 27174010080355, Int.negSucc 8072963564307, Int.negSucc 14396510789076, Int.ofNat 14505143756857,
    Int.negSucc 5961493881488, Int.negSucc 2846674720394, Int.ofNat 6266378225461, Int.negSucc 2006117556881, Int.negSucc 47703529198, Int.ofNat 784352588780, Int.negSucc 775494149403, Int.ofNat 112816279640,
    Int.negSucc 30642736283, Int.negSucc 71280983590, Int.ofNat 33029933944, Int.negSucc 13621947846, Int.ofNat 4728317872, Int.negSucc 1512337989, Int.ofNat 310471771, Int.negSucc 42793326,
    Int.ofNat 4190354, Int.negSucc 283954, Int.ofNat 427082, Int.ofNat 98715, Int.negSucc 35731, Int.ofNat 9063, Int.negSucc 1445, Int.ofNat 151,
    Int.ofNat 9, Int.negSucc 16, Int.ofNat 5, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 9047168856634, Int.ofNat 17584924364184, Int.negSucc 18856133258926, Int.ofNat 19062483845756, Int.negSucc 21450264793599, Int.ofNat 22296560461963, Int.negSucc 25388698311880, Int.ofNat 25512000776096,
    Int.negSucc 27816909170061, Int.ofNat 25966413616794, Int.negSucc 26734033231342, Int.ofNat 22450509305420, Int.negSucc 20628869140134, Int.ofNat 13222285483960, Int.negSucc 7659128489351, Int.negSucc 2129353664517,
    Int.ofNat 10522350988474, Int.negSucc 18990706138721, Int.ofNat 26066046599832, Int.negSucc 27195324622584, Int.ofNat 26869136887826, Int.negSucc 16725448285998, Int.ofNat 6492884899400, Int.ofNat 9583578676044,
    Int.negSucc 21955743875737, Int.ofNat 28091055658620, Int.negSucc 27683937713545, Int.ofNat 13232391933416, Int.ofNat 2348618564008, Int.negSucc 20716847642668, Int.ofNat 28619033090868, Int.negSucc 21143754997221,
    Int.ofNat 6110029564880, Int.ofNat 15669706965807, Int.negSucc 23366172142503, Int.ofNat 16798042022481, Int.negSucc 825156024207, Int.negSucc 15073238212609, Int.ofNat 12078762957470, Int.negSucc 3552383963072,
    Int.negSucc 3340627806548, Int.ofNat 5923828849753, Int.negSucc 1789081206284, Int.negSucc 168639428112, Int.ofNat 818086241630, Int.negSucc 788039421724, Int.ofNat 118047345476, Int.negSucc 29989370771,
    Int.negSucc 76605397290, Int.ofNat 36079357564, Int.negSucc 15122814969, Int.ofNat 5373473098, Int.negSucc 1753799190, Int.ofNat 367115010, Int.negSucc 51376610, Int.ofNat 4909510,
    Int.negSucc 440611, Int.ofNat 555411, Int.ofNat 124046, Int.negSucc 47176, Int.ofNat 12216, Int.negSucc 1796, Int.ofNat 31, Int.ofNat 98,
    Int.negSucc 41, Int.negSucc 2, Int.ofNat 7, Int.negSucc 10, Int.ofNat 2, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LL_cc0_p6 : List (List Int) := [
  [
    Int.ofNat 7147869661526, Int.negSucc 16230405962565, Int.ofNat 14155783262755, Int.negSucc 15671337916489, Int.ofNat 12572502448046, Int.negSucc 12130260460258, Int.ofNat 6986070811893, Int.negSucc 4802839970547,
    Int.negSucc 619371559720, Int.ofNat 3189779312262, Int.negSucc 8191136904894, Int.ofNat 11806325222978, Int.negSucc 16201035803104, Int.ofNat 20202266350457, Int.negSucc 21806901076403, Int.ofNat 23790888037966,
    Int.negSucc 20139060858548, Int.ofNat 17706086855388, Int.negSucc 8303211550435, Int.ofNat 1149258691925, Int.ofNat 10109534737164, Int.negSucc 17920776596135, Int.ofNat 22678572385326, Int.negSucc 23802365210634,
    Int.ofNat 15528558723709, Int.negSucc 6772347670804, Int.negSucc 8686329556779, Int.ofNat 18316745349734, Int.negSucc 22608787574245, Int.ofNat 19128080893952, Int.negSucc 4393775807345, Int.negSucc 7717975593145,
    Int.ofNat 19220082048972, Int.negSucc 17737915830239, Int.ofNat 6526385949545, Int.ofNat 4636956358428, Int.negSucc 14092154427873, Int.ofNat 9024795907872, Int.negSucc 1062367502790, Int.negSucc 3661400205858,
    Int.ofNat 5320083286047, Int.negSucc 1447868332680, Int.negSucc 328790892869, Int.ofNat 826336974830, Int.negSucc 770235116254, Int.ofNat 112584526371, Int.negSucc 25419567621, Int.negSucc 80032451007,
    Int.ofNat 38214708494, Int.negSucc 16253909960, Int.ofNat 5891565028, Int.negSucc 1956801702, Int.ofNat 417228737, Int.negSucc 59291632, Int.ofNat 5587055, Int.negSucc 613249,
    Int.ofNat 686831, Int.ofNat 151129, Int.negSucc 58957, Int.ofNat 15064, Int.negSucc 2023, Int.ofNat 35, Int.ofNat 32, Int.ofNat 21,
    Int.negSucc 29, Int.ofNat 11, Int.negSucc 4, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.ofNat 7293694575516, Int.negSucc 14803463296443, Int.ofNat 15127432011664, Int.negSucc 15765895936557, Int.ofNat 16849159417751, Int.negSucc 17650621593806, Int.ofNat 19181223902774, Int.negSucc 19159219800447,
    Int.ofNat 20352849170860, Int.negSucc 18719224484721, Int.ofNat 19210325863123, Int.negSucc 15562177388166, Int.ofNat 14673493034603, Int.negSucc 8591594503845, Int.ofNat 5611000528533, Int.ofNat 2175991004782,
    Int.negSucc 6781811311251, Int.ofNat 13545483429965, Int.negSucc 17536279405777, Int.ofNat 19089412383332, Int.negSucc 19158784853749, Int.ofNat 12682174690564, Int.negSucc 7332139177481, Int.negSucc 4194833739495,
    Int.ofNat 11194529669012, Int.negSucc 17880736674378, Int.ofNat 18807402789110, Int.negSucc 12285244064927, Int.ofNat 4876014345055, Int.ofNat 8328655210162, Int.negSucc 13811273851448, Int.ofNat 15630217575120,
    Int.negSucc 9839916428949, Int.negSucc 1705994179570, Int.ofNat 7580113735411, Int.negSucc 11566560014885, Int.ofNat 5762895810151, Int.ofNat 1110042133535, Int.negSucc 3709448430912, Int.ofNat 4495885887403,
    Int.negSucc 1028284342748, Int.negSucc 500033185536, Int.ofNat 804769251064, Int.negSucc 722575622112, Int.ofNat 96882172284, Int.negSucc 17281715804, Int.negSucc 81281604004, Int.ofNat 39252561464,
    Int.negSucc 16914223664, Int.ofNat 6232505470, Int.negSucc 2100795439, Int.ofNat 455777142, Int.negSucc 65799618, Int.ofNat 6183202, Int.negSucc 787293, Int.ofNat 809938,
    Int.ofNat 179195, Int.negSucc 71070, Int.ofNat 17611, Int.negSucc 1936, Int.negSucc 50, Int.negSucc 81, Int.ofNat 148, Int.negSucc 93,
    Int.ofNat 26, Int.ofNat 0, Int.negSucc 11, Int.ofNat 4, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 5048486868993, Int.ofNat 11983907076990, Int.negSucc 9991427871679, Int.ofNat 11633125869030, Int.negSucc 8839952620488, Int.ofNat 9173090200517, Int.negSucc 4795850808736, Int.ofNat 4040228602888,
    Int.ofNat 623706436109, Int.negSucc 1460062620976, Int.ofNat 5894197155230, Int.negSucc 7402873943505, Int.ofNat 11464425483913, Int.negSucc 13438165057615, Int.ofNat 15513635170581, Int.negSucc 16636943828949,
    Int.ofNat 14858429740647, Int.negSucc 13783462699040, Int.ofNat 7514219111969, Int.negSucc 3901488955168, Int.negSucc 4662849254624, Int.ofNat 8946926334640, Int.negSucc 14426628874349, Int.ofNat 15672325882086,
    Int.negSucc 12832299315334, Int.ofNat 8956347690632, Int.ofNat 891888786922, Int.negSucc 6180103750257, Int.ofNat 13052021148213, Int.negSucc 12661210625558, Int.ofNat 8204997749368, Int.negSucc 2328538506995,
    Int.negSucc 6630707607938, Int.ofNat 7989208518629, Int.negSucc 8047660270547, Int.ofNat 2758033405375, Int.ofNat 2659465950853, Int.negSucc 3447016732410, Int.ofNat 3526815538307, Int.negSucc 588427718804,
    Int.negSucc 650911975855, Int.ofNat 751629545177, Int.negSucc 648743118210, Int.ofNat 73122969812, Int.negSucc 6580887944, Int.negSucc 80235196167, Int.ofNat 39096141708, Int.negSucc 17039984346,
    Int.ofNat 6361216439, Int.negSucc 2170251083, Int.ofNat 478593939, Int.negSucc 70245274, Int.ofNat 6653633, Int.negSucc 938556, Int.ofNat 912272, Int.ofNat 203360,
    Int.negSucc 80819, Int.ofNat 19855, Int.negSucc 2498, Int.ofNat 417, Int.negSucc 346, Int.ofNat 186, Int.negSucc 37, Int.negSucc 25,
    Int.ofNat 23, Int.negSucc 11, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 4684621465057, Int.ofNat 10397510864218, Int.negSucc 9741950136116, Int.ofNat 11055944838279, Int.negSucc 10991233336219, Int.ofNat 12466132192595, Int.negSucc 12886434526956, Int.ofNat 13788374286300,
    Int.negSucc 14158006642649, Int.ofNat 13798473484258, Int.negSucc 13980342607798, Int.ofNat 12020007914311, Int.negSucc 11723876986692, Int.ofNat 7725653113166, Int.negSucc 6469349173255, Int.ofNat 680695471694,
    Int.ofNat 1465765322478, Int.negSucc 7409978647412, Int.ofNat 9470796787035, Int.negSucc 12684279397273, Int.ofNat 13034109376453, Int.negSucc 10887768749556, Int.ofNat 8555486423198, Int.negSucc 1462286751932,
    Int.negSucc 2107858396202, Int.ofNat 9049198017989, Int.negSucc 10184558556368, Int.ofNat 10475525780841, Int.negSucc 7302332521721, Int.ofNat 691098040518, Int.ofNat 2840689859905, Int.negSucc 8053149084459,
    Int.ofNat 6500510656004, Int.negSucc 4329495489991, Int.ofNat 403576137510, Int.ofNat 3437245851507, Int.negSucc 2909685177500, Int.ofNat 2512650167067, Int.negSucc 186496150745, Int.negSucc 754345692578,
    Int.ofNat 669112802601, Int.negSucc 555312405706, Int.ofNat 44746129673, Int.ofNat 5220509332, Int.negSucc 76954947630, Int.ofNat 37749324373, Int.negSucc 16614385116, Int.ofNat 6263502598,
    Int.negSucc 2157410641, Int.ofNat 483101074, Int.negSucc 72153382, Int.ofNat 6966603, Int.negSucc 1051019, Int.ofNat 981600, Int.ofNat 223428, Int.negSucc 88108,
    Int.ofNat 21266, Int.negSucc 3143, Int.ofNat 1222, Int.negSucc 831, Int.ofNat 272, Int.ofNat 62, Int.negSucc 125, Int.ofNat 72,
    Int.negSucc 20, Int.negSucc 4, Int.ofNat 5, Int.negSucc 6, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 4276292943732, Int.negSucc 9872655900077, Int.ofNat 8542171227490, Int.negSucc 9832056482204, Int.ofNat 7951078084300, Int.negSucc 8537683919998, Int.ofNat 5448055885311, Int.negSucc 5481742784098,
    Int.ofNat 1940784937820, Int.negSucc 2119954151392, Int.negSucc 1613708182974, Int.ofNat 1761736223038, Int.negSucc 5706962897090, Int.ofNat 6269565555457, Int.negSucc 9373620778811, Int.ofNat 9778850320973,
    Int.negSucc 10575557834214, Int.ofNat 10173942399645, Int.negSucc 7630197710542, Int.ofNat 6127283479920, Int.negSucc 723741607997, Int.negSucc 1224519682161, Int.ofNat 6757172367380, Int.negSucc 7518579717180,
    Int.ofNat 9304849660359, Int.negSucc 7648487707238, Int.ofNat 4062845281313, Int.negSucc 1219726504356, Int.negSucc 4317680898197, Int.ofNat 4970152492208, Int.negSucc 6702502331978, Int.ofNat 4001706336779,
    Int.negSucc 1082183034787, Int.negSucc 1147459066236, Int.ofNat 3509747729135, Int.negSucc 2214422145171, Int.ofNat 1565974649470, Int.ofNat 128637873564, Int.negSucc 793337332025, Int.ofNat 563654180277,
    Int.negSucc 450893333315, Int.ofNat 15714868683, Int.ofNat 16509295086, Int.negSucc 71677403581, Int.ofNat 35318156114, Int.negSucc 15671167939, Int.ofNat 5948534230, Int.negSucc 2063676305,
    Int.ofNat 468820985, Int.negSucc 71319856, Int.ofNat 7089099, Int.negSucc 1107444, Int.ofNat 1011751, Int.ofNat 235416, Int.negSucc 92848, Int.ofNat 23488,
    Int.negSucc 4667, Int.ofNat 1956, Int.negSucc 824, Int.ofNat 21, Int.ofNat 213, Int.negSucc 140, Int.ofNat 30, Int.ofNat 14,
    Int.negSucc 18, Int.ofNat 7, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 1706998672348, Int.negSucc 5109820296788, Int.ofNat 3699080832211, Int.negSucc 5681338807767, Int.ofNat 4781650574006, Int.negSucc 7182001243438, Int.ofNat 6871842093826, Int.negSucc 9179159816066,
    Int.ofNat 8937065604519, Int.negSucc 10451117261336, Int.ofNat 10211669875248, Int.negSucc 10661071020189, Int.ofNat 10422708629643, Int.negSucc 9258104748946, Int.ofNat 8681535006622, Int.negSucc 5528872766859,
    Int.ofNat 4482304903973, Int.ofNat 155125281009, Int.negSucc 1327901831546, Int.ofNat 5822376890671, Int.negSucc 6327270742467, Int.ofNat 8400081345593, Int.negSucc 7523802663770, Int.ofNat 5763192913771,
    Int.negSucc 3823646357827, Int.negSucc 577525203096, Int.ofNat 1884469021090, Int.negSucc 5308514780133, Int.ofNat 4388205721683, Int.negSucc 4083061536742, Int.ofNat 1810724559912, Int.ofNat 800255255179,
    Int.negSucc 1553478316485, Int.ofNat 2819405952126, Int.negSucc 1364204141575, Int.ofNat 717517140850, Int.ofNat 350529976093, Int.negSucc 770765992080, Int.ofNat 445914175332, Int.negSucc 344746583462,
    Int.negSucc 10431349773, Int.ofNat 25915073173, Int.negSucc 64788161686, Int.ofNat 31999185410, Int.negSucc 14291351726, Int.ofNat 5447829841, Int.negSucc 1899601771, Int.ofNat 437543343,
    Int.negSucc 67810416, Int.ofNat 7008214, Int.negSucc 1099833, Int.ofNat 995268, Int.ofNat 239516, Int.negSucc 92892, Int.ofNat 24504, Int.negSucc 6673,
    Int.ofNat 3272, Int.negSucc 936, Int.negSucc 403, Int.ofNat 533, Int.negSucc 206, Int.negSucc 36, Int.ofNat 85, Int.negSucc 54,
    Int.ofNat 13, Int.ofNat 1, Int.negSucc 8, Int.ofNat 3, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 3292109532597, Int.ofNat 6460374844680, Int.negSucc 6500705220767, Int.ofNat 6334185975761, Int.negSucc 5969727791816, Int.ofNat 5455711891854, Int.negSucc 4243576357675, Int.ofNat 3478368463515,
    Int.negSucc 1700664805834, Int.ofNat 1158100380159, Int.ofNat 1087996053842, Int.negSucc 1491654159343, Int.ofNat 4258176023683, Int.negSucc 4459844787988, Int.ofNat 7190922946197, Int.negSucc 6837425273327,
    Int.ofNat 8605317211588, Int.negSucc 7411137404501, Int.ofNat 7317417617072, Int.negSucc 5333332111049, Int.ofNat 3107056678328, Int.negSucc 991244449149, Int.negSucc 2421097057204, Int.ofNat 3492016532420,
    Int.negSucc 6084496594438, Int.ofNat 5218452966687, Int.negSucc 5303887205989, Int.ofNat 3027011592739, Int.negSucc 957473168993, Int.negSucc 735492199416, Int.ofNat 2668006015477, Int.negSucc 2280597676549,
    Int.ofNat 2440257325404, Int.negSucc 932858248419, Int.ofNat 169041820949, Int.ofNat 444685620139, Int.negSucc 715460631391, Int.ofNat 341758521425, Int.negSucc 254080286784, Int.negSucc 27965408775,
    Int.ofNat 31630694952, Int.negSucc 56589925899, Int.ofNat 28057708767, Int.negSucc 12591737857, Int.ofNat 4809118235, Int.negSucc 1681940749, Int.ofNat 392153038, Int.negSucc 61664740,
    Int.ofNat 6836104, Int.negSucc 1030946, Int.ofNat 938897, Int.ofNat 233874, Int.negSucc 90144, Int.ofNat 25759, Int.negSucc 8749, Int.ofNat 4209,
    Int.negSucc 853, Int.negSucc 706, Int.ofNat 662, Int.negSucc 192, Int.negSucc 72, Int.ofNat 96, Int.negSucc 47, Int.ofNat 5,
    Int.ofNat 4, Int.negSucc 7, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 1177574758951, Int.negSucc 1377481840975, Int.ofNat 2193514054476, Int.negSucc 1010508451160, Int.ofNat 1483541641191, Int.ofNat 145660427251, Int.negSucc 175853231293, Int.ofNat 2031541483478,
    Int.negSucc 2190787481302, Int.ofNat 3829848378719, Int.negSucc 4080100002169, Int.ofNat 5439097123487, Int.negSucc 5858589876148, Int.ofNat 6585904249922, Int.negSucc 6894731051681, Int.ofNat 6475181234692,
    Int.negSucc 6367516682632, Int.ofNat 4575066467682, Int.negSucc 3940734554374, Int.ofNat 1140512595546, Int.negSucc 225267233136, Int.negSucc 2504099910378, Int.ofNat 3118989757110, Int.negSucc 4401228393770,
    Int.ofNat 4211226131098, Int.negSucc 3366871296317, Int.ofNat 2541504321469, Int.negSucc 405402734611, Int.negSucc 162677016923, Int.ofNat 1768088571919, Int.negSucc 1418663018401, Int.ofNat 1498952649647,
    Int.negSucc 741874932324, Int.ofNat 67326849421, Int.ofNat 130463800770, Int.negSucc 463242830498, Int.ofNat 143896321030, Int.negSucc 150386485689, Int.negSucc 49498700380, Int.ofNat 34746372111,
    Int.negSucc 47685818387, Int.ofNat 23658921226, Int.negSucc 10698515760, Int.ofNat 4093187010, Int.negSucc 1433138173, Int.ofNat 338438305, Int.negSucc 54430612, Int.ofNat 6442155,
    Int.negSucc 562701, Int.ofNat 848039, Int.ofNat 218324, Int.negSucc 83462, Int.ofNat 27624, Int.negSucc 12386, Int.ofNat 5527, Int.negSucc 140,
    Int.negSucc 1664, Int.ofNat 983, Int.negSucc 46, Int.negSucc 276, Int.ofNat 179, Int.negSucc 39, Int.negSucc 27, Int.ofNat 26,
    Int.negSucc 13, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
]
]

private def st_LL_cc0_p7 : List (List Int) := [
  [
    Int.ofNat 965735138902, Int.negSucc 1398800126131, Int.ofNat 1843822281970, Int.negSucc 1248298469031, Int.ofNat 1525614630664, Int.negSucc 811049136626, Int.ofNat 780271593560, Int.ofNat 24585811742,
    Int.negSucc 324832843400, Int.ofNat 1019011858052, Int.negSucc 1529213244255, Int.ofNat 1992671736386, Int.negSucc 2707592146582, Int.ofNat 2812011997737, Int.negSucc 3591335628641, Int.ofNat 3166236385772,
    Int.negSucc 3760940408318, Int.ofNat 2743520793584, Int.negSucc 2908834964744, Int.ofNat 1477874937411, Int.negSucc 1120970783326, Int.negSucc 250135235019, Int.ofNat 945195718623, Int.negSucc 1644698689838,
    Int.ofNat 2267756375113, Int.negSucc 1942355853592, Int.ofNat 2143450395248, Int.negSucc 1074613351269, Int.ofNat 872821224489, Int.ofNat 131195185509, Int.negSucc 389455504673, Int.ofNat 690039964711,
    Int.negSucc 746733177379, Int.ofNat 453900333699, Int.negSucc 387796816483, Int.ofNat 51702019294, Int.negSucc 31480095139, Int.negSucc 81802590101, Int.ofNat 49501673595, Int.negSucc 44155588592,
    Int.ofNat 20630998818, Int.negSucc 9161741499, Int.ofNat 3349802258, Int.negSucc 1175137249, Int.ofNat 281391310, Int.negSucc 46468658, Int.ofNat 6208395, Int.negSucc 962660,
    Int.ofNat 497220, Int.ofNat 197512, Int.negSucc 76998, Int.ofNat 29924, Int.negSucc 15431, Int.ofNat 6163, Int.ofNat 807, Int.negSucc 2608,
    Int.ofNat 1284, Int.ofNat 82, Int.negSucc 470, Int.ofNat 278, Int.negSucc 52, Int.negSucc 44, Int.ofNat 41, Int.negSucc 20,
    Int.ofNat 2, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 1173358484394, Int.ofNat 2342267530526, Int.negSucc 2320929765660, Int.ofNat 2274269349276, Int.negSucc 2156569277678, Int.ofNat 1962031055322, Int.negSucc 1665652420672, Int.ofNat 1347030200549,
    Int.negSucc 976507048089, Int.ofNat 628405850145, Int.negSucc 189539113642, Int.negSucc 243212437782, Int.ofNat 783094089054, Int.negSucc 1259759061052, Int.ofNat 1775893459870, Int.negSucc 2134178316857,
    Int.ofNat 2429188886502, Int.negSucc 2484499266440, Int.ofNat 2376429104871, Int.negSucc 2014191618371, Int.ofNat 1461506910789, Int.negSucc 768251842251, Int.negSucc 8836548512, Int.ofNat 692970895738,
    Int.negSucc 1256963425443, Int.ofNat 1511910863902, Int.negSucc 1511525302893, Int.ofNat 1203848757754, Int.negSucc 735359953066, Int.ofNat 216853893173, Int.ofNat 216539103426, Int.negSucc 450155567444,
    Int.ofNat 497220658216, Int.negSucc 378851865821, Int.ofNat 213141246825, Int.negSucc 67540817336, Int.negSucc 12308796770, Int.ofNat 35373252294, Int.negSucc 29844278958, Int.ofNat 16892817663,
    Int.negSucc 7709681065, Int.ofNat 2757145908, Int.negSucc 938778398, Int.ofNat 222766888, Int.negSucc 37621431, Int.ofNat 5049305, Int.negSucc 568921, Int.ofNat 198062,
    Int.negSucc 165570, Int.negSucc 71065, Int.ofNat 32605, Int.negSucc 17758, Int.ofNat 5637, Int.ofNat 2454, Int.negSucc 3549, Int.ofNat 1244,
    Int.ofNat 477, Int.negSucc 723, Int.ofNat 314, Int.ofNat 6, Int.negSucc 95, Int.ofNat 58, Int.negSucc 18, Int.negSucc 2,
    Int.ofNat 4, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.ofNat 288101052438, Int.negSucc 554022730924, Int.ofNat 561626610167, Int.negSucc 523978798183, Int.ofNat 507947268884, Int.negSucc 451098183265, Int.ofNat 411499107733, Int.negSucc 347746348961,
    Int.ofNat 288259716049, Int.negSucc 211629847420, Int.ofNat 110139430097, Int.negSucc 7124806985, Int.negSucc 136133480706, Int.ofNat 244655264138, Int.negSucc 395834029134, Int.ofNat 471498743484,
    Int.negSucc 580849453177, Int.ofNat 581549492263, Int.negSucc 596135691559, Int.ofNat 496445847696, Int.negSucc 392533109229, Int.ofNat 215861303032, Int.negSucc 34826931679, Int.negSucc 133829012638,
    Int.ofNat 287508538375, Int.negSucc 344468649620, Int.ofNat 373054841445, Int.negSucc 287239774932, Int.ofNat 195457868711, Int.negSucc 58364896831, Int.negSucc 41291496635, Int.ofNat 102120694900,
    Int.negSucc 119211951854, Int.ofNat 87115740814, Int.negSucc 53920166990, Int.ofNat 14283740460, Int.ofNat 1147493076, Int.negSucc 8503751715, Int.ofNat 6209282811, Int.negSucc 3666905658,
    Int.ofNat 1534672422, Int.negSucc 542766709, Int.ofNat 172257804, Int.negSucc 29207332, Int.ofNat 3915116, Int.negSucc 433311, Int.ofNat 70903, Int.negSucc 66864,
    Int.ofNat 43108, Int.ofNat 33930, Int.negSucc 18133, Int.ofNat 4270, Int.ofNat 3970, Int.negSucc 4173, Int.ofNat 1061, Int.ofNat 881,
    Int.negSucc 953, Int.ofNat 333, Int.ofNat 71, Int.negSucc 148, Int.ofNat 79, Int.negSucc 18, Int.negSucc 9, Int.ofNat 7,
    Int.negSucc 5, Int.ofNat 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 35100192513, Int.ofNat 64633317421, Int.negSucc 69025269095, Int.ofNat 62637384749, Int.negSucc 65211820415, Int.ofNat 58497378347, Int.negSucc 58745231420, Int.ofNat 51484744028,
    Int.negSucc 46210458893, Int.ofNat 35133326178, Int.negSucc 20421677050, Int.ofNat 5373111455, Int.ofNat 17070826715, Int.negSucc 31783283141, Int.ofNat 56848268910, Int.negSucc 65830942222,
    Int.ofNat 85991697900, Int.negSucc 83473683993, Int.ofNat 90007608321, Int.negSucc 72865377508, Int.ofNat 60872331207, Int.negSucc 33269594819, Int.ofNat 7577546486, Int.ofNat 17430963063,
    Int.negSucc 41701846355, Int.ofNat 48823555273, Int.negSucc 56106170580, Int.ofNat 41444137531, Int.negSucc 30493363802, Int.ofNat 8659668253, Int.ofNat 5175668275, Int.negSucc 14579033957,
    Int.ofNat 17647193076, Int.negSucc 12377156267, Int.ofNat 8329626909, Int.negSucc 1852520324, Int.ofNat 63162770, Int.ofNat 1299520624, Int.negSucc 831511408, Int.ofNat 527580663,
    Int.negSucc 206668165, Int.ofNat 74394604, Int.negSucc 22522467, Int.ofNat 2914173, Int.negSucc 335513, Int.ofNat 54880, Int.negSucc 30089, Int.ofNat 10084,
    Int.ofNat 8411, Int.negSucc 16512, Int.ofNat 2244, Int.ofNat 5160, Int.negSucc 4361, Int.ofNat 717, Int.ofNat 1259, Int.negSucc 1127,
    Int.ofNat 326, Int.ofNat 143, Int.negSucc 202, Int.ofNat 96, Int.negSucc 16, Int.negSucc 15, Int.ofNat 11, Int.negSucc 8,
    Int.ofNat 0, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 2335854725, Int.negSucc 3929067890, Int.ofNat 4956321199, Int.negSucc 4524161880, Int.ofNat 5647954413, Int.negSucc 5380378093, Int.ofNat 6163228356, Int.negSucc 5616390060,
    Int.ofNat 5338995947, Int.negSucc 4102314165, Int.ofNat 2500857236, Int.negSucc 873503444, Int.negSucc 1683532589, Int.ofNat 3149877664, Int.negSucc 6124101378, Int.ofNat 6874202076,
    Int.negSucc 9427881953, Int.ofNat 8877084792, Int.negSucc 9979930383, Int.ofNat 7856751544, Int.negSucc 6852761335, Int.ofNat 3689314587, Int.negSucc 990614078, Int.negSucc 1737421547,
    Int.ofNat 4514870966, Int.negSucc 5149632954, Int.ofNat 6215434701, Int.negSucc 4413023324, Int.ofNat 3460419212, Int.negSucc 926662309, Int.negSucc 492157407, Int.ofNat 1553088096,
    Int.negSucc 1933294852, Int.ofNat 1305659562, Int.negSucc 944196685, Int.ofNat 177362035, Int.negSucc 28549561, Int.negSucc 147369318, Int.ofNat 83789795, Int.negSucc 57259099,
    Int.ofNat 21207358, Int.negSucc 7809595, Int.ofNat 2283350, Int.negSucc 244792, Int.ofNat 45206, Int.negSucc 18168, Int.negSucc 1477, Int.ofNat 13286,
    Int.negSucc 9523, Int.negSucc 57, Int.ofNat 5845, Int.negSucc 4079, Int.ofNat 234, Int.ofNat 1571, Int.negSucc 1218, Int.ofNat 284,
    Int.ofNat 214, Int.negSucc 249, Int.ofNat 110, Int.negSucc 11, Int.negSucc 23, Int.ofNat 16, Int.negSucc 9, Int.ofNat 0,
    Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 11406935, Int.negSucc 42950400, Int.negSucc 117962620, Int.ofNat 138206664, Int.negSucc 339969522, Int.ofNat 379564008, Int.negSucc 520031434, Int.ofNat 491714226,
    Int.negSucc 486793958, Int.ofNat 373010972, Int.negSucc 233283687, Int.ofNat 93682770, Int.ofNat 136201146, Int.negSucc 251335002, Int.ofNat 528077655, Int.negSucc 573260748,
    Int.ofNat 822665661, Int.negSucc 750974992, Int.ofNat 877515467, Int.negSucc 671529692, Int.ofNat 608845838, Int.negSucc 321592087, Int.ofNat 96338806, Int.ofNat 139781302,
    Int.negSucc 390404029, Int.ofNat 432859912, Int.negSucc 546700655, Int.ofNat 373056705, Int.negSucc 310097119, Int.ofNat 77828344, Int.ofNat 37448592, Int.negSucc 132094434,
    Int.ofNat 168494964, Int.negSucc 109597975, Int.ofNat 84782551, Int.negSucc 13297425, Int.ofNat 4224548, Int.ofNat 13298348, Int.negSucc 6729625, Int.ofNat 4968985,
    Int.negSucc 1748032, Int.ofNat 669309, Int.negSucc 202624, Int.ofNat 30780, Int.negSucc 7943, Int.negSucc 6706, Int.ofNat 12326, Int.negSucc 6437,
    Int.negSucc 2583, Int.ofNat 5910, Int.negSucc 3377, Int.negSucc 321, Int.ofNat 1780, Int.negSucc 1210, Int.ofNat 206, Int.ofNat 282,
    Int.negSucc 283, Int.ofNat 117, Int.negSucc 6, Int.negSucc 30, Int.ofNat 21, Int.negSucc 11, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1
],
  [
    Int.negSucc 18160884, Int.ofNat 40174663, Int.negSucc 21010151, Int.ofNat 12262051, Int.ofNat 12402108, Int.negSucc 21322378, Int.ofNat 36904631, Int.negSucc 35826074,
    Int.ofNat 36353518, Int.negSucc 27523906, Int.ofNat 17498682, Int.negSucc 7707741, Int.negSucc 9227733, Int.ofNat 16527450, Int.negSucc 37576903, Int.ofNat 39305596,
    Int.negSucc 59058399, Int.ofNat 52147321, Int.negSucc 63360192, Int.ofNat 47038282, Int.negSucc 44315366, Int.ofNat 22884914, Int.negSucc 7482889, Int.negSucc 9289399,
    Int.ofNat 27817137, Int.negSucc 29882179, Int.ofNat 39512948, Int.negSucc 25846661, Int.ofNat 22782025, Int.negSucc 5318153, Int.negSucc 2312493, Int.ofNat 9237088,
    Int.negSucc 12067384, Int.ofNat 7543963, Int.negSucc 6256956, Int.ofNat 804302, Int.negSucc 440148, Int.negSucc 977087, Int.ofNat 438553, Int.negSucc 361969,
    Int.ofNat 130676, Int.negSucc 58917, Int.ofNat 20433, Int.ofNat 414, Int.negSucc 8734, Int.ofNat 9248, Int.negSucc 2757, Int.negSucc 3956,
    Int.ofNat 5393, Int.negSucc 2385, Int.negSucc 858, Int.ofNat 1856, Int.negSucc 1103, Int.ofNat 100, Int.ofNat 341, Int.negSucc 302,
    Int.ofNat 115, Int.ofNat 1, Int.negSucc 37, Int.ofNat 25, Int.negSucc 12, Int.ofNat 1, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 2621108, Int.negSucc 5341024, Int.ofNat 3509548, Int.negSucc 2289316, Int.negSucc 13137, Int.ofNat 1005698, Int.negSucc 2273304, Int.ofNat 2219981,
    Int.negSucc 2274221, Int.ofNat 1694790, Int.negSucc 1097169, Int.ofNat 526823, Int.ofNat 516553, Int.negSucc 893357, Int.ofNat 2232713, Int.negSucc 2241196,
    Int.ofNat 3545350, Int.negSucc 3019695, Int.ofNat 3829784, Int.negSucc 2753762, Int.ofNat 2704508, Int.negSucc 1367254, Int.ofNat 491262, Int.ofNat 505758,
    Int.negSucc 1654405, Int.ofNat 1719334, Int.negSucc 2393910, Int.ofNat 1500157, Int.negSucc 1410271, Int.ofNat 310979, Int.ofNat 109469, Int.negSucc 538849,
    Int.ofNat 728188, Int.negSucc 442568, Int.ofNat 397740, Int.negSucc 46719, Int.ofNat 37239, Int.ofNat 64777, Int.negSucc 33119, Int.ofNat 31947,
    Int.negSucc 13551, Int.ofNat 3109, Int.ofNat 4824, Int.negSucc 8001, Int.ofNat 5382, Int.ofNat 366, Int.negSucc 4529, Int.ofNat 4322,
    Int.negSucc 1286, Int.negSucc 1287, Int.ofNat 1787, Int.negSucc 914, Int.negSucc 24, Int.ofNat 382, Int.negSucc 304, Int.ofNat 107,
    Int.ofNat 10, Int.negSucc 44, Int.ofNat 27, Int.negSucc 14, Int.ofNat 1, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def st_LL_cc0_p8 : List (List Int) := [
  [
    Int.negSucc 235921, Int.ofNat 463938, Int.negSucc 319773, Int.ofNat 204777, Int.negSucc 33533, Int.negSucc 43326, Int.ofNat 122336, Int.negSucc 116198,
    Int.ofNat 118378, Int.negSucc 85794, Int.ofNat 55697, Int.negSucc 27169, Int.negSucc 27438, Int.ofNat 43796, Int.negSucc 115967, Int.ofNat 111455,
    Int.negSucc 183678, Int.ofNat 150604, Int.negSucc 198099, Int.ofNat 136952, Int.negSucc 138977, Int.ofNat 66375, Int.negSucc 22735, Int.negSucc 29006,
    Int.ofNat 89989, Int.negSucc 90044, Int.ofNat 127943, Int.negSucc 75973, Int.ofNat 72953, Int.negSucc 10660, Int.negSucc 11630, Int.ofNat 35387,
    Int.negSucc 44966, Int.ofNat 26347, Int.negSucc 20834, Int.negSucc 2952, Int.ofNat 5552, Int.negSucc 11547, Int.ofNat 6719, Int.negSucc 1766,
    Int.negSucc 3777, Int.ofNat 6296, Int.negSucc 5399, Int.ofNat 1736, Int.ofNat 2394, Int.negSucc 4254, Int.ofNat 2969, Int.negSucc 263,
    Int.negSucc 1535, Int.ofNat 1584, Int.negSucc 667, Int.negSucc 144, Int.ofNat 405, Int.negSucc 288, Int.ofNat 90, Int.ofNat 19,
    Int.negSucc 46, Int.ofNat 30, Int.negSucc 13, Int.ofNat 0, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 22336, Int.negSucc 43300, Int.ofNat 34070, Int.negSucc 25917, Int.ofNat 15923, Int.negSucc 11685, Int.ofNat 8095, Int.negSucc 8851,
    Int.ofNat 8625, Int.negSucc 9913, Int.ofNat 10219, Int.negSucc 10472, Int.ofNat 10841, Int.negSucc 9509, Int.ofNat 9602, Int.negSucc 6373,
    Int.ofNat 5866, Int.negSucc 1076, Int.negSucc 43, Int.ofNat 5109, Int.negSucc 6267, Int.ofNat 9491, Int.negSucc 9656, Int.ofNat 9083,
    Int.negSucc 7501, Int.ofNat 3086, Int.negSucc 386, Int.negSucc 5000, Int.ofNat 6495, Int.negSucc 8584, Int.ofNat 6811, Int.negSucc 3906,
    Int.negSucc 42, Int.ofNat 4361, Int.negSucc 6297, Int.ofNat 6645, Int.negSucc 4029, Int.ofNat 456, Int.ofNat 3301, Int.negSucc 5273,
    Int.ofNat 4800, Int.negSucc 2276, Int.negSucc 940, Int.ofNat 3190, Int.negSucc 3333, Int.ofNat 1589, Int.ofNat 527, Int.negSucc 1575,
    Int.ofNat 1279, Int.negSucc 403, Int.negSucc 247, Int.ofNat 401, Int.negSucc 256, Int.ofNat 66, Int.ofNat 30, Int.negSucc 51,
    Int.ofNat 29, Int.negSucc 13, Int.ofNat 0, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2885, Int.ofNat 5565, Int.negSucc 5133, Int.ofNat 4549, Int.negSucc 4101, Int.ofNat 3743, Int.negSucc 3562, Int.ofNat 3318,
    Int.negSucc 3091, Int.ofNat 2655, Int.negSucc 2192, Int.ofNat 1476, Int.negSucc 737, Int.negSucc 238, Int.ofNat 1165, Int.negSucc 2209,
    Int.ofNat 3038, Int.negSucc 3744, Int.ofNat 4014, Int.negSucc 3876, Int.ofNat 3164, Int.negSucc 1928, Int.ofNat 283, Int.ofNat 1598,
    Int.negSucc 3287, Int.ofNat 4536, Int.negSucc 4848, Int.ofNat 4156, Int.negSucc 2372, Int.negSucc 75, Int.ofNat 2666, Int.negSucc 4628,
    Int.ofNat 5334, Int.negSucc 4520, Int.ofNat 2291, Int.ofNat 561, Int.negSucc 3111, Int.ofNat 4431, Int.negSucc 4059, Int.ofNat 2169,
    Int.ofNat 325, Int.negSucc 2308, Int.ofNat 2944, Int.negSucc 2098, Int.ofNat 411, Int.ofNat 1006, Int.negSucc 1423, Int.ofNat 919,
    Int.negSucc 157, Int.negSucc 319, Int.ofNat 373, Int.negSucc 214, Int.ofNat 41, Int.ofNat 38, Int.negSucc 51, Int.ofNat 28,
    Int.negSucc 12, Int.ofNat 0, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 4270, Int.ofNat 8513, Int.negSucc 8697, Int.ofNat 8825, Int.negSucc 9066, Int.ofNat 9259, Int.negSucc 9414, Int.ofNat 9560,
    Int.negSucc 9441, Int.ofNat 9360, Int.negSucc 8733, Int.ofNat 8200, Int.negSucc 6852, Int.ofNat 5694, Int.negSucc 3579, Int.ofNat 1810,
    Int.ofNat 791, Int.negSucc 2813, Int.ofNat 5197, Int.negSucc 6746, Int.ofNat 7933, Int.negSucc 8175, Int.ofNat 7420, Int.negSucc 5970,
    Int.ofNat 3435, Int.negSucc 901, Int.negSucc 2057, Int.ofNat 4144, Int.negSucc 5652, Int.ofNat 5828, Int.negSucc 4912, Int.ofNat 3069,
    Int.negSucc 641, Int.negSucc 1615, Int.ofNat 3339, Int.negSucc 3909, Int.ofNat 3341, Int.negSucc 1779, Int.negSucc 171, Int.ofNat 1784,
    Int.negSucc 2470, Int.ofNat 2061, Int.negSucc 886, Int.negSucc 407, Int.ofNat 1164, Int.negSucc 1131, Int.ofNat 559, Int.ofNat 45,
    Int.negSucc 349, Int.ofNat 326, Int.negSucc 162, Int.ofNat 15, Int.ofNat 44, Int.negSucc 49, Int.ofNat 26, Int.negSucc 11,
    Int.negSucc 1, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 2661, Int.negSucc 5257, Int.ofNat 5373, Int.negSucc 5349, Int.ofNat 5472, Int.negSucc 5449, Int.ofNat 5497, Int.negSucc 5392,
    Int.ofNat 5242, Int.negSucc 4937, Int.ofNat 4452, Int.negSucc 3834, Int.ofNat 2911, Int.negSucc 1939, Int.ofNat 611, Int.ofNat 594,
    Int.negSucc 2052, Int.ofNat 3125, Int.negSucc 4178, Int.ofNat 4578, Int.negSucc 4621, Int.ofNat 3932, Int.negSucc 2731, Int.ofNat 1120,
    Int.ofNat 735, Int.negSucc 2296, Int.ofNat 3501, Int.negSucc 3771, Int.ofNat 3285, Int.negSucc 1939, Int.ofNat 200, Int.ofNat 1499,
    Int.negSucc 2710, Int.ofNat 3025, Int.negSucc 2476, Int.ofNat 1202, Int.ofNat 273, Int.negSucc 1505, Int.ofNat 2065, Int.negSucc 1836,
    Int.ofNat 990, Int.ofNat 44, Int.negSucc 828, Int.ofNat 1061, Int.negSucc 775, Int.ofNat 244, Int.ofNat 182, Int.negSucc 340,
    Int.ofNat 263, Int.negSucc 112, Int.negSucc 6, Int.ofNat 48, Int.negSucc 46, Int.ofNat 21, Int.negSucc 9, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 2244, Int.negSucc 4485, Int.ofNat 4548, Int.negSucc 4610, Int.ofNat 4698, Int.negSucc 4801, Int.ofNat 4843, Int.negSucc 4932,
    Int.ofNat 4828, Int.negSucc 4811, Int.ofNat 4447, Int.negSucc 4217, Int.ofNat 3495, Int.negSucc 2968, Int.ofNat 1874, Int.negSucc 1052,
    Int.negSucc 273, Int.ofNat 1236, Int.negSucc 2458, Int.ofNat 3243, Int.negSucc 3908, Int.ofNat 4139, Int.negSucc 3895, Int.ofNat 3367,
    Int.negSucc 2254, Int.ofNat 1151, Int.ofNat 293, Int.negSucc 1394, Int.ofNat 2381, Int.negSucc 2829, Int.ofNat 2807, Int.negSucc 2321,
    Int.ofNat 1384, Int.negSucc 326, Int.negSucc 767, Int.ofNat 1510, Int.negSucc 1822, Int.ofNat 1572, Int.negSucc 919, Int.ofNat 93,
    Int.ofNat 581, Int.negSucc 900, Int.ofNat 800, Int.negSucc 428, Int.ofNat 6, Int.ofNat 253, Int.negSucc 299, Int.ofNat 195,
    Int.negSucc 64, Int.negSucc 24, Int.ofNat 47, Int.negSucc 40, Int.ofNat 18, Int.negSucc 7, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2937, Int.ofNat 5813, Int.negSucc 5934, Int.ofNat 5940, Int.negSucc 6077, Int.ofNat 6103, Int.negSucc 6168, Int.ofNat 6131,
    Int.negSucc 5989, Int.ofNat 5769, Int.negSucc 5268, Int.ofNat 4733, Int.negSucc 3760, Int.ofNat 2844, Int.negSucc 1413, Int.ofNat 203,
    Int.ofNat 1424, Int.negSucc 2610, Int.ofNat 3913, Int.negSucc 4567, Int.ofNat 4928, Int.negSucc 4605, Int.ofNat 3717, Int.negSucc 2447,
    Int.ofNat 726, Int.ofNat 764, Int.negSucc 2223, Int.ofNat 2899, Int.negSucc 3102, Int.ofNat 2516, Int.negSucc 1522, Int.ofNat 343,
    Int.ofNat 746, Int.negSucc 1400, Int.ofNat 1628, Int.negSucc 1349, Int.ofNat 795, Int.negSucc 120, Int.negSucc 442, Int.ofNat 741,
    Int.negSucc 735, Int.ofNat 484, Int.negSucc 143, Int.negSucc 141, Int.ofNat 263, Int.negSucc 239, Int.ofNat 128, Int.negSucc 26,
    Int.negSucc 35, Int.ofNat 45, Int.negSucc 34, Int.ofNat 13, Int.negSucc 4, Int.negSucc 3, Int.ofNat 1, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 69, Int.ofNat 148, Int.negSucc 131, Int.ofNat 144, Int.negSucc 120, Int.ofNat 135, Int.negSucc 104, Int.ofNat 128,
    Int.negSucc 92, Int.ofNat 128, Int.negSucc 91, Int.ofNat 143, Int.negSucc 109, Int.ofNat 172, Int.negSucc 142, Int.ofNat 197,
    Int.negSucc 161, Int.ofNat 170, Int.negSucc 102, Int.ofNat 21, Int.ofNat 102, Int.negSucc 284, Int.ofNat 441, Int.negSucc 648,
    Int.ofNat 734, Int.negSucc 800, Int.ofNat 673, Int.negSucc 455, Int.ofNat 81, Int.ofNat 333, Int.negSucc 719, Int.ofNat 977,
    Int.negSucc 1011, Int.ofNat 822, Int.negSucc 437, Int.negSucc 16, Int.ofNat 410, Int.negSucc 634, Int.ofNat 641, Int.negSucc 469,
    Int.ofNat 198, Int.ofNat 49, Int.negSucc 205, Int.ofNat 232, Int.negSucc 172, Int.ofNat 72, Int.ofNat 1, Int.negSucc 40,
    Int.ofNat 39, Int.negSucc 27, Int.ofNat 10, Int.negSucc 3, Int.negSucc 3, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
]
]

private def st_LL_cc0_p9 : List (List Int) := [
  [
    Int.ofNat 2141, Int.negSucc 4250, Int.ofNat 4314, Int.negSucc 4317, Int.ofNat 4380, Int.negSucc 4391, Int.ofNat 4386, Int.negSucc 4350,
    Int.ofNat 4187, Int.negSucc 4026, Int.ofNat 3604, Int.negSucc 3238, Int.ofNat 2490, Int.negSucc 1879, Int.ofNat 835, Int.negSucc 44,
    Int.negSucc 1105, Int.ofNat 1863, Int.negSucc 2766, Int.ofNat 3179, Int.negSucc 3436, Int.ofNat 3240, Int.negSucc 2677, Int.ofNat 1905,
    Int.negSucc 798, Int.negSucc 121, Int.ofNat 1105, Int.negSucc 1597, Int.ofNat 1880, Int.negSucc 1704, Int.ofNat 1293, Int.negSucc 755,
    Int.ofNat 167, Int.ofNat 247, Int.negSucc 563, Int.ofNat 646, Int.negSucc 612, Int.ofNat 434, Int.negSucc 216, Int.negSucc 2,
    Int.ofNat 148, Int.negSucc 207, Int.ofNat 177, Int.negSucc 107, Int.ofNat 26, Int.ofNat 19, Int.negSucc 40, Int.ofNat 32,
    Int.negSucc 22, Int.ofNat 5, Int.negSucc 2, Int.negSucc 3, Int.ofNat 0, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.negSucc 1530, Int.ofNat 3018, Int.negSucc 3085, Int.ofNat 3072, Int.negSucc 3141, Int.ofNat 3132, Int.negSucc 3159, Int.ofNat 3112,
    Int.negSucc 3025, Int.ofNat 2881, Int.negSucc 2606, Int.ofNat 2302, Int.negSucc 1788, Int.ofNat 1302, Int.negSucc 568, Int.negSucc 41,
    Int.ofNat 851, Int.negSucc 1412, Int.ofNat 2025, Int.negSucc 2286, Int.ofNat 2404, Int.negSucc 2173, Int.ofNat 1685, Int.negSucc 1035,
    Int.ofNat 197, Int.ofNat 475, Int.negSucc 1105, Int.ofNat 1323, Int.negSucc 1335, Int.ofNat 994, Int.negSucc 532, Int.ofNat 43,
    Int.ofNat 348, Int.negSucc 530, Int.ofNat 549, Int.negSucc 407, Int.ofNat 219, Int.negSucc 28, Int.negSucc 109, Int.ofNat 171,
    Int.negSucc 169, Int.ofNat 115, Int.negSucc 54, Int.negSucc 2, Int.ofNat 28, Int.negSucc 36, Int.ofNat 24, Int.negSucc 15,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 160, Int.ofNat 319, Int.negSucc 314, Int.ofNat 309, Int.negSucc 295, Int.ofNat 286, Int.negSucc 258, Int.ofNat 245,
    Int.negSucc 201, Int.ofNat 182, Int.negSucc 121, Int.ofNat 97, Int.negSucc 23, Int.negSucc 1, Int.ofNat 80, Int.negSucc 103,
    Int.ofNat 170, Int.negSucc 188, Int.ofNat 229, Int.negSucc 241, Int.ofNat 249, Int.negSucc 256, Int.ofNat 232, Int.negSucc 231,
    Int.ofNat 177, Int.negSucc 154, Int.ofNat 67, Int.negSucc 3, Int.negSucc 99, Int.ofNat 183, Int.negSucc 256, Int.ofNat 290,
    Int.negSucc 269, Int.ofNat 202, Int.negSucc 97, Int.negSucc 13, Int.ofNat 101, Int.negSucc 151, Int.ofNat 148, Int.negSucc 116,
    Int.ofNat 61, Int.negSucc 16, Int.negSucc 19, Int.ofNat 30, Int.negSucc 30, Int.ofNat 18, Int.negSucc 10, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 4, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 1097, Int.negSucc 2176, Int.ofNat 2204, Int.negSucc 2192, Int.ofNat 2209, Int.negSucc 2192, Int.ofNat 2166, Int.negSucc 2117,
    Int.ofNat 2003, Int.negSucc 1887, Int.ofNat 1640, Int.negSucc 1423, Int.ofNat 1018, Int.negSucc 694, Int.ofNat 159, Int.ofNat 223,
    Int.negSucc 779, Int.ofNat 1109, Int.negSucc 1504, Int.ofNat 1628, Int.negSucc 1681, Int.ofNat 1502, Int.negSucc 1162, Int.ofNat 744,
    Int.negSucc 195, Int.negSucc 221, Int.ofNat 638, Int.negSucc 791, Int.ofNat 845, Int.negSucc 694, Int.ofNat 469, Int.negSucc 230,
    Int.ofNat 4, Int.ofNat 112, Int.negSucc 193, Int.ofNat 186, Int.negSucc 168, Int.ofNat 115, Int.negSucc 71, Int.ofNat 22,
    Int.ofNat 6, Int.negSucc 27, Int.ofNat 26, Int.negSucc 23, Int.ofNat 10, Int.negSucc 7, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 966, Int.ofNat 1902, Int.negSucc 1937, Int.ofNat 1919, Int.negSucc 1949, Int.ofNat 1926, Int.negSucc 1920, Int.ofNat 1869,
    Int.negSucc 1787, Int.ofNat 1674, Int.negSucc 1475, Int.ofNat 1270, Int.negSucc 929, Int.ofNat 626, Int.negSucc 166, Int.negSucc 188,
    Int.ofNat 670, Int.negSucc 972, Int.ofNat 1308, Int.negSucc 1416, Int.ofNat 1446, Int.negSucc 1272, Int.ofNat 952, Int.negSucc 565,
    Int.ofNat 74, Int.ofNat 287, Int.negSucc 633, Int.ofNat 722, Int.negSucc 722, Int.ofNat 528, Int.negSucc 297, Int.ofNat 64,
    Int.ofNat 114, Int.negSucc 183, Int.ofNat 195, Int.negSucc 146, Int.ofNat 91, Int.negSucc 38, Int.ofNat 0, Int.ofNat 16,
    Int.negSucc 25, Int.ofNat 20, Int.negSucc 17, Int.ofNat 6, Int.negSucc 4, Int.negSucc 3, Int.negSucc 0, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.ofNat 378, Int.negSucc 747, Int.ofNat 761, Int.negSucc 757, Int.ofNat 769, Int.negSucc 764, Int.ofNat 765, Int.negSucc 747,
    Int.ofNat 720, Int.negSucc 678, Int.ofNat 603, Int.negSucc 522, Int.ofNat 389, Int.negSucc 269, Int.ofNat 87, Int.ofNat 55,
    Int.negSucc 248, Int.ofNat 367, Int.negSucc 505, Int.ofNat 542, Int.negSucc 556, Int.ofNat 476, Int.negSucc 351, Int.ofNat 186,
    Int.ofNat 3, Int.negSucc 147, Int.ofNat 266, Int.negSucc 290, Int.ofNat 265, Int.negSucc 173, Int.ofNat 65, Int.ofNat 26,
    Int.negSucc 91, Int.ofNat 98, Int.negSucc 86, Int.ofNat 45, Int.negSucc 16, Int.negSucc 10, Int.ofNat 18, Int.negSucc 21,
    Int.ofNat 13, Int.negSucc 11, Int.ofNat 2, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.ofNat 78, Int.negSucc 160, Int.ofNat 156, Int.negSucc 158, Int.ofNat 152, Int.negSucc 151, Int.ofNat 139, Int.negSucc 137,
    Int.ofNat 118, Int.negSucc 111, Int.ofNat 84, Int.negSucc 69, Int.ofNat 32, Int.negSucc 14, Int.negSucc 28, Int.ofNat 47,
    Int.negSucc 88, Int.ofNat 101, Int.negSucc 127, Int.ofNat 127, Int.negSucc 127, Int.ofNat 111, Int.negSucc 87, Int.ofNat 57,
    Int.negSucc 21, Int.negSucc 8, Int.ofNat 39, Int.negSucc 55, Int.ofNat 65, Int.negSucc 65, Int.ofNat 54, Int.negSucc 44,
    Int.ofNat 22, Int.negSucc 11, Int.negSucc 6, Int.ofNat 13, Int.negSucc 20, Int.ofNat 17, Int.negSucc 17, Int.ofNat 9,
    Int.negSucc 6, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 251, Int.ofNat 492, Int.negSucc 502, Int.ofNat 493, Int.negSucc 499, Int.ofNat 488, Int.negSucc 483, Int.ofNat 463,
    Int.negSucc 438, Int.ofNat 403, Int.negSucc 346, Int.ofNat 288, Int.negSucc 198, Int.ofNat 118, Int.negSucc 0, Int.negSucc 87,
    Int.ofNat 206, Int.negSucc 278, Int.ofNat 354, Int.negSucc 373, Int.ofNat 370, Int.negSucc 320, Int.ofNat 232, Int.negSucc 134,
    Int.ofNat 7, Int.ofNat 77, Int.negSucc 163, Int.ofNat 180, Int.negSucc 181, Int.ofNat 132, Int.negSucc 81, Int.ofNat 24,
    Int.ofNat 15, Int.negSucc 33, Int.ofNat 37, Int.negSucc 30, Int.ofNat 20, Int.negSucc 13, Int.ofNat 5, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0, Int.negSucc 2, Int.negSucc 0
]
]

def st_LL_cc0_M : List (List Int) := st_LL_cc0_p0 ++ st_LL_cc0_p1 ++ st_LL_cc0_p2 ++ st_LL_cc0_p3 ++ st_LL_cc0_p4 ++ st_LL_cc0_p5 ++ st_LL_cc0_p6 ++ st_LL_cc0_p7 ++ st_LL_cc0_p8 ++ st_LL_cc0_p9
def st_LL_cc0 : List (List Int) × Nat := (st_LL_cc0_M, 435086385477294869)
private theorem cert_LL_cc0_join :
    bTube2DEq (bsSum4IntTube2D st_LL_ccc0 st_LL_ccc1 st_LL_ccc2 st_LL_ccc3) st_LL_cc0 = true := by decide +kernel

theorem cert_LL_cc0 :
    bTube2DEq (fStageC2Half true 0 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_cc0 = true := by
  unfold fStageC2Half
  simp only [Nat.add_eq, Nat.reduceAdd]
  with_reducible rw [eq_of_bTube2DEq cert_LL_ccc0, eq_of_bTube2DEq cert_LL_ccc1, eq_of_bTube2DEq cert_LL_ccc2, eq_of_bTube2DEq cert_LL_ccc3]
  exact cert_LL_cc0_join

end TruthMines.UnconditionalPrimeGaps

import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C2a1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc2_p0 : List (List Int) := [
  [
    Int.ofNat 2637151962906214, Int.negSucc 5258214922485775, Int.ofNat 4848789391101594, Int.negSucc 3503885969933392, Int.ofNat 1399679761087507, Int.ofNat 503504571349415, Int.negSucc 1322750003606698, Int.ofNat 1010787387406045,
    Int.negSucc 231610456125104, Int.negSucc 336263434579006, Int.ofNat 470494357664777, Int.negSucc 333089420065827, Int.ofNat 155026396855975, Int.negSucc 46999162799521, Int.ofNat 7464320542824, Int.negSucc 198632321732,
    Int.ofNat 521988467169, Int.negSucc 614215711210, Int.ofNat 260007850157, Int.negSucc 69298719558, Int.negSucc 23756383059, Int.ofNat 104745674872, Int.negSucc 84045378888, Int.negSucc 9200116071,
    Int.ofNat 47194204519, Int.negSucc 16056116508, Int.negSucc 10630859044, Int.ofNat 8061644257, Int.negSucc 301280336, Int.negSucc 1060461883, Int.ofNat 947652594, Int.negSucc 729554264,
    Int.negSucc 264404474, Int.ofNat 453696391, Int.ofNat 19613837, Int.negSucc 35296269, Int.negSucc 11022194, Int.negSucc 110680400, Int.ofNat 25064611, Int.ofNat 100045934,
    Int.negSucc 19704328, Int.negSucc 59494509, Int.ofNat 5472388, Int.ofNat 30686071, Int.ofNat 6740010, Int.negSucc 13956797, Int.negSucc 12849208, Int.ofNat 3699536,
    Int.ofNat 13220381, Int.ofNat 2915389, Int.negSucc 9588239, Int.negSucc 6474246, Int.ofNat 3637116, Int.ofNat 6345033, Int.ofNat 2117168, Int.negSucc 2506437,
    Int.negSucc 3797134, Int.negSucc 1350712, Int.ofNat 1206407, Int.ofNat 1408551, Int.ofNat 680465, Int.ofNat 78010, Int.negSucc 257612, Int.negSucc 220912,
    Int.negSucc 102454, Int.negSucc 34604, Int.ofNat 3882, Int.ofNat 8385, Int.ofNat 6008, Int.ofNat 3224, Int.ofNat 1153, Int.ofNat 457,
    Int.ofNat 115, Int.ofNat 37, Int.ofNat 7, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4296373707284766, Int.ofNat 7393220897482284, Int.negSucc 4506332869477222, Int.ofNat 1504327635737937, Int.ofNat 340143623539010, Int.negSucc 786053596468015, Int.ofNat 434078855186852, Int.negSucc 13507112354274,
    Int.negSucc 135018301677758, Int.ofNat 69697068893546, Int.ofNat 27461822970631, Int.negSucc 60737990942261, Int.ofNat 41452881716328, Int.negSucc 13388634286515, Int.negSucc 605727745073, Int.ofNat 2004069441706,
    Int.ofNat 417031951779, Int.negSucc 1578628071339, Int.ofNat 1056216482454, Int.negSucc 145473350001, Int.negSucc 298378466090, Int.ofNat 262179925970, Int.negSucc 72972754780, Int.negSucc 46494590033,
    Int.ofNat 60187476660, Int.negSucc 22988478741, Int.negSucc 8895431240, Int.ofNat 14642625260, Int.negSucc 4913617420, Int.negSucc 2674696044, Int.ofNat 3159764996, Int.negSucc 797645358,
    Int.negSucc 724295276, Int.ofNat 551048971, Int.negSucc 43336136, Int.ofNat 42505450, Int.ofNat 67513231, Int.negSucc 223372987, Int.ofNat 7840491, Int.ofNat 174954551,
    Int.negSucc 30967846, Int.negSucc 98721661, Int.ofNat 16340004, Int.ofNat 50895787, Int.ofNat 5521488, Int.negSucc 23882002, Int.negSucc 19104621, Int.ofNat 6172657,
    Int.ofNat 21789760, Int.ofNat 6385044, Int.negSucc 16136852, Int.negSucc 13736929, Int.ofNat 5546381, Int.ofNat 13821865, Int.ofNat 4827809, Int.negSucc 6039590,
    Int.negSucc 7434020, Int.negSucc 2252079, Int.ofNat 2110778, Int.ofNat 2851646, Int.ofNat 1454998, Int.ofNat 58282, Int.negSucc 488043, Int.negSucc 433788,
    Int.negSucc 217315, Int.negSucc 59716, Int.ofNat 4944, Int.ofNat 17198, Int.ofNat 12314, Int.ofNat 6094, Int.ofNat 2457, Int.ofNat 838,
    Int.ofNat 251, Int.ofNat 66, Int.ofNat 15, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17663186837936360, Int.ofNat 32893852186791741, Int.negSucc 26052170495451619, Int.ofNat 16411230198707737, Int.negSucc 6757178405221424, Int.negSucc 58032390088483, Int.ofNat 2771125869429023, Int.negSucc 2301469809869243,
    Int.ofNat 694123379881771, Int.ofNat 465158470808004, Int.negSucc 757006603107307, Int.ofNat 540037739668540, Int.negSucc 253997203776254, Int.ofNat 85660100190404, Int.negSucc 22859546885159, Int.ofNat 5906464570042,
    Int.negSucc 572865792353, Int.negSucc 1754290773667, Int.ofNat 1614002448343, Int.negSucc 262180296071, Int.negSucc 509089937664, Int.ofNat 346011471094, Int.negSucc 1869612126, Int.negSucc 79428806174,
    Int.ofNat 33328762147, Int.negSucc 12766534787, Int.ofNat 1967029497, Int.ofNat 12265678514, Int.negSucc 8966192856, Int.negSucc 2670220922, Int.ofNat 4385074077, Int.negSucc 363685124,
    Int.negSucc 936788967, Int.ofNat 252532621, Int.negSucc 96583181, Int.ofNat 154006680, Int.ofNat 135971136, Int.negSucc 233249942, Int.negSucc 24935955, Int.ofNat 154989195,
    Int.negSucc 24944081, Int.negSucc 80478000, Int.ofNat 21521895, Int.ofNat 40941702, Int.negSucc 1711635, Int.negSucc 19977924, Int.negSucc 13200584, Int.ofNat 5069306,
    Int.ofNat 17782085, Int.ofNat 6793774, Int.negSucc 13739105, Int.negSucc 14410101, Int.ofNat 4393552, Int.ofNat 14906323, Int.ofNat 5066647, Int.negSucc 7077701,
    Int.negSucc 7200090, Int.negSucc 1788011, Int.ofNat 1876836, Int.ofNat 2893195, Int.ofNat 1506675, Int.negSucc 46710, Int.negSucc 464262, Int.negSucc 426510,
    Int.negSucc 224685, Int.negSucc 49334, Int.ofNat 2770, Int.ofNat 17795, Int.ofNat 12420, Int.ofNat 5727, Int.ofNat 2547, Int.ofNat 753,
    Int.ofNat 265, Int.ofNat 57, Int.ofNat 17, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14742202311627546, Int.ofNat 29374842165958795, Int.negSucc 28123482059294445, Int.ofNat 24101411984102547, Int.negSucc 17086235529034914, Int.ofNat 8988247196784496, Int.negSucc 2479077547274662, Int.negSucc 948918621844787,
    Int.ofNat 1661979367383371, Int.negSucc 1050084230438266, Int.ofNat 318439515767189, Int.ofNat 54559725948519, Int.negSucc 124218173073001, Int.ofNat 80238173964282, Int.negSucc 34002180241225, Int.ofNat 10264794685363,
    Int.negSucc 1400572994324, Int.negSucc 1072430279012, Int.ofNat 1111816383692, Int.negSucc 403971916141, Int.negSucc 177557098302, Int.ofNat 307723562754, Int.negSucc 133465528584, Int.negSucc 39351469255,
    Int.ofNat 72534563281, Int.negSucc 26856145387, Int.negSucc 9091216712, Int.ofNat 14018120067, Int.negSucc 5308329715, Int.negSucc 1685362296, Int.ofNat 3129731591, Int.negSucc 1207553389,
    Int.negSucc 659403878, Int.ofNat 632226010, Int.negSucc 38564951, Int.ofNat 48711911, Int.ofNat 35480352, Int.negSucc 233755417, Int.ofNat 32752048, Int.ofNat 177893843,
    Int.negSucc 43389368, Int.negSucc 98348959, Int.ofNat 21409735, Int.ofNat 50644777, Int.ofNat 3603522, Int.negSucc 24635210, Int.negSucc 18666841, Int.ofNat 7523714,
    Int.ofNat 22309263, Int.ofNat 5082471, Int.negSucc 17279373, Int.negSucc 12969014, Int.ofNat 6853853, Int.ofNat 13754077, Int.ofNat 3934294, Int.negSucc 6397122,
    Int.negSucc 7246034, Int.negSucc 1972608, Int.ofNat 2297841, Int.ofNat 2835984, Int.ofNat 1347744, Int.ofNat 1221, Int.negSucc 502382, Int.negSucc 426421,
    Int.negSucc 204650, Int.negSucc 53331, Int.ofNat 7193, Int.ofNat 17407, Int.ofNat 11969, Int.ofNat 5808, Int.ofNat 2315, Int.ofNat 774,
    Int.ofNat 232, Int.ofNat 60, Int.ofNat 14, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6825594311245057, Int.negSucc 10202986129676737, Int.ofNat 1600606575035095, Int.ofNat 7884891455870381, Int.negSucc 13843600920145712, Int.ofNat 14187351888571045, Int.negSucc 10051042934381198, Int.ofNat 4533324944704280,
    Int.negSucc 405559928026122, Int.negSucc 1355591140261841, Int.ofNat 1380690547207983, Int.negSucc 782127227830957, Int.ofNat 278168764372178, Int.negSucc 44726006852843, Int.negSucc 13147352494732, Int.ofNat 10640797627159,
    Int.negSucc 2313651187267, Int.negSucc 626543248733, Int.ofNat 726842143381, Int.negSucc 399388292757, Int.ofNat 59402262043, Int.ofNat 221338117750, Int.negSucc 217154072076, Int.ofNat 14485776414,
    Int.ofNat 91594049412, Int.negSucc 44151177413, Int.negSucc 13341329623, Int.ofNat 16559984828, Int.negSucc 3368980947, Int.negSucc 1063751484, Int.ofNat 2098672691, Int.negSucc 1847531302,
    Int.negSucc 313675394, Int.ofNat 931325534, Int.negSucc 43641725, Int.negSucc 45724827, Int.negSucc 41062735, Int.negSucc 222644249, Int.ofNat 88063504, Int.ofNat 189402287,
    Int.negSucc 66132188, Int.negSucc 110255282, Int.ofNat 25937144, Int.ofNat 58475106, Int.ofNat 5588695, Int.negSucc 29420079, Int.negSucc 22070187, Int.ofNat 10733456,
    Int.ofNat 25657124, Int.ofNat 2687359, Int.negSucc 20230750, Int.negSucc 11179694, Int.ofNat 9092218, Int.ofNat 12629222, Int.ofNat 2838021, Int.negSucc 5958912,
    Int.negSucc 7269093, Int.negSucc 1978039, Int.ofNat 2706275, Int.ofNat 2758719, Int.ofNat 1186326, Int.ofNat 22549, Int.negSucc 539834, Int.negSucc 422080,
    Int.negSucc 183416, Int.negSucc 54987, Int.ofNat 11715, Int.ofNat 17113, Int.ofNat 11390, Int.ofNat 5843, Int.ofNat 2040, Int.ofNat 787,
    Int.ofNat 193, Int.ofNat 61, Int.ofNat 11, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24296188140539330, Int.negSucc 45473039633779550, Int.ofNat 36477674567111093, Int.negSucc 23215023942724690, Int.ofNat 9061613242651473, Int.ofNat 1883188867742392, Int.negSucc 7074357786428101, Int.ofNat 6941822872199353,
    Int.negSucc 4105566395173427, Int.ofNat 1274393553380520, Int.ofNat 251407943459550, Int.negSucc 584601123922207, Int.ofNat 385675400813257, Int.negSucc 147873808252780, Int.ofNat 27754577983820, Int.ofNat 3595758775005,
    Int.negSucc 3086506509276, Int.negSucc 510281071538, Int.ofNat 1198927519207, Int.negSucc 492844711563, Int.negSucc 88475217151, Int.ofNat 241919897224, Int.negSucc 154637441645, Int.ofNat 16435537390,
    Int.ofNat 56691713277, Int.negSucc 43340149633, Int.ofNat 1870005633, Int.ofNat 15147583395, Int.negSucc 8064617154, Int.negSucc 789675912, Int.ofNat 2994915352, Int.negSucc 1567843990,
    Int.negSucc 281033651, Int.ofNat 686283150, Int.negSucc 160651601, Int.ofNat 38566593, Int.ofNat 13299689, Int.negSucc 215858760, Int.ofNat 79347686, Int.ofNat 161556855,
    Int.negSucc 75017006, Int.negSucc 89982033, Int.ofNat 37932602, Int.ofNat 49409419, Int.negSucc 4300059, Int.negSucc 27538162, Int.negSucc 15389313, Int.ofNat 11858025,
    Int.ofNat 21824817, Int.ofNat 1156586, Int.negSucc 18525973, Int.negSucc 10515561, Int.ofNat 8762451, Int.ofNat 13148240, Int.ofNat 2544577, Int.negSucc 7051362,
    Int.negSucc 6984587, Int.negSucc 1294042, Int.ofNat 2647695, Int.ofNat 2724380, Int.ofNat 1157741, Int.negSucc 103520, Int.negSucc 533200, Int.negSucc 404432,
    Int.negSucc 180171, Int.negSucc 42363, Int.ofNat 11819, Int.ofNat 17393, Int.ofNat 11207, Int.ofNat 5342, Int.ofNat 1989, Int.ofNat 687,
    Int.ofNat 186, Int.ofNat 51, Int.ofNat 10, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16897429593657397, Int.negSucc 34490833050368834, Int.ofNat 35185518225000985, Int.negSucc 32973637880585692, Int.ofNat 26137739083520664, Int.negSucc 15895734367410978, Int.ofNat 5695541305165761, Int.ofNat 1222140205044892,
    Int.negSucc 3821679641406064, Int.ofNat 3330405899970799, Int.negSucc 1776092832655542, Int.ofNat 551240949345756, Int.negSucc 12517685277868, Int.negSucc 82838246599274, Int.ofNat 39836634425065, Int.negSucc 4330638886554,
    Int.negSucc 3079457704029, Int.negSucc 34785500205, Int.ofNat 1707264893094, Int.negSucc 788728811646, Int.negSucc 225888020098, Int.ofNat 324456276241, Int.negSucc 89317289286, Int.negSucc 3892932518,
    Int.ofNat 16292910163, Int.negSucc 32971869589, Int.ofNat 19894413306, Int.ofNat 10357942035, Int.negSucc 13885327356, Int.ofNat 207411548, Int.ofNat 4336314642, Int.negSucc 1230033019,
    Int.negSucc 401170220, Int.ofNat 299849072, Int.negSucc 251328143, Int.ofNat 193707902, Int.ofNat 80793270, Int.negSucc 223977992, Int.ofNat 55967196, Int.ofNat 127107220,
    Int.negSucc 77036060, Int.negSucc 60425951, Int.ofNat 49123352, Int.ofNat 34058159, Int.negSucc 16017456, Int.negSucc 22425806, Int.negSucc 6454113, Int.ofNat 11576679,
    Int.ofNat 16235990, Int.ofNat 250899, Int.negSucc 15800612, Int.negSucc 10302083, Int.ofNat 8106830, Int.ofNat 14155617, Int.ofNat 2107501, Int.negSucc 8571325,
    Int.negSucc 6435975, Int.negSucc 424533, Int.ofNat 2454870, Int.ofNat 2714333, Int.ofNat 1132977, Int.negSucc 277659, Int.negSucc 507404, Int.negSucc 383673,
    Int.negSucc 179349, Int.negSucc 24737, Int.ofNat 10351, Int.ofNat 17942, Int.ofNat 11017, Int.ofNat 4642, Int.ofNat 2001, Int.ofNat 540,
    Int.ofNat 191, Int.ofNat 37, Int.ofNat 11, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 6692950929568092, Int.ofNat 10116731005984395, Int.negSucc 1632632012937773, Int.negSucc 8503970997110004, Int.ofNat 15909395563324017, Int.negSucc 17623307525553597, Int.ofNat 13807069391714175, Int.negSucc 7382020243997001,
    Int.ofNat 1802288725459563, Int.ofNat 1111135594540235, Int.negSucc 1629786908099834, Int.ofNat 1039906309687297, Int.negSucc 396822241621081, Int.ofNat 71430017772309, Int.ofNat 10590732804899, Int.negSucc 6864324300810,
    Int.negSucc 1688477094604, Int.ofNat 1410672238857, Int.ofNat 916892150542, Int.negSucc 1233609263921, Int.ofNat 282321303210, Int.ofNat 319667596906, Int.negSucc 256686464235, Int.ofNat 31213064260,
    Int.ofNat 52350693325, Int.negSucc 37906341932, Int.ofNat 11399209973, Int.ofNat 6336305695, Int.negSucc 10361238316, Int.ofNat 3146151080, Int.ofNat 2879271765, Int.negSucc 2387845257,
    Int.negSucc 78715735, Int.ofNat 622276072, Int.negSucc 164085739, Int.ofNat 138151452, Int.negSucc 46421912, Int.negSucc 230390095, Int.ofNat 124287435, Int.ofNat 138966503,
    Int.negSucc 98137337, Int.negSucc 67165031, Int.ofNat 50464065, Int.ofNat 37112402, Int.negSucc 12767968, Int.negSucc 24434339, Int.negSucc 9828742, Int.ofNat 13780949,
    Int.ofNat 19453718, Int.negSucc 2199217, Int.negSucc 19124014, Int.negSucc 8130469, Int.ofNat 11230586, Int.ofNat 12830412, Int.ofNat 79933, Int.negSucc 8219680,
    Int.negSucc 6009741, Int.negSucc 283367, Int.ofNat 2876414, Int.ofNat 2610950, Int.ofNat 880889, Int.negSucc 288753, Int.negSucc 532751, Int.negSucc 371808,
    Int.negSucc 150624, Int.negSucc 22224, Int.ofNat 14615, Int.ofNat 17529, Int.ofNat 10192, Int.ofNat 4416, Int.ofNat 1719, Int.ofNat 501,
    Int.ofNat 157, Int.ofNat 33, Int.ofNat 9, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p1 : List (List Int) := [
  [
    Int.negSucc 20865019635001318, Int.ofNat 39995538233774002, Int.negSucc 34421303611820492, Int.ofNat 24791417244220415, Int.negSucc 12598279850525018, Int.ofNat 1184118922094981, Int.ofNat 6094062809430705, Int.negSucc 8044174954417880,
    Int.ofNat 6139860822920869, Int.negSucc 3058675355059666, Int.ofNat 785063261964077, Int.ofNat 170443369756852, Int.negSucc 277224483652272, Int.ofNat 131967238739983, Int.negSucc 27941712389449, Int.negSucc 1253696760292,
    Int.ofNat 566849205643, Int.ofNat 1626292532330, Int.negSucc 527782435468, Int.negSucc 906103360779, Int.ofNat 857772536388, Int.negSucc 19930630744, Int.negSucc 369118293769, Int.ofNat 168307501119,
    Int.ofNat 59240548637, Int.negSucc 68832394935, Int.ofNat 9024024841, Int.ofNat 9335571780, Int.negSucc 6298346009, Int.ofNat 3940473413, Int.ofNat 360300796, Int.negSucc 2989756896,
    Int.ofNat 785364317, Int.ofNat 917145879, Int.negSucc 249979353, Int.ofNat 974911, Int.negSucc 151874814, Int.negSucc 178094043, Int.ofNat 209108230, Int.ofNat 128150100,
    Int.negSucc 134967174, Int.negSucc 70797650, Int.ofNat 60174532, Int.ofNat 43348890, Int.negSucc 12904513, Int.negSucc 30310782, Int.negSucc 12029272, Int.ofNat 19156592,
    Int.ofNat 22223469, Int.negSucc 7052230, Int.negSucc 22208922, Int.negSucc 4220634, Int.ofNat 14169768, Int.ofNat 10469692, Int.negSucc 1755278, Int.negSucc 7544738,
    Int.negSucc 5762379, Int.negSucc 49638, Int.ofNat 3401833, Int.ofNat 2385431, Int.ofNat 612099, Int.negSucc 274034, Int.negSucc 573253, Int.negSucc 350784,
    Int.negSucc 117019, Int.negSucc 22766, Int.ofNat 20418, Int.ofNat 16515, Int.ofNat 9174, Int.ofNat 4309, Int.ofNat 1326, Int.ofNat 506,
    Int.ofNat 105, Int.ofNat 35, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10200959946393333, Int.ofNat 21828600720473001, Int.negSucc 24858451009563467, Int.ofNat 26543524173652755, Int.negSucc 24237132595001963, Int.ofNat 17558897963082899, Int.negSucc 8810382667264570, Int.ofNat 1374718674486277,
    Int.ofNat 2585893971613090, Int.negSucc 3198824326994667, Int.ofNat 2091475925569750, Int.negSucc 854137964153562, Int.ofNat 172087827761098, Int.ofNat 27039682227184, Int.negSucc 29362795273449, Int.ofNat 7317476598573,
    Int.negSucc 365928192489, Int.ofNat 393943740811, Int.negSucc 306746290753, Int.negSucc 381804059314, Int.ofNat 621050137944, Int.negSucc 241453716988, Int.negSucc 168442911955, Int.ofNat 204494792829,
    Int.negSucc 31994173223, Int.negSucc 59234326714, Int.ofNat 34836238062, Int.ofNat 2809065797, Int.negSucc 10703858343, Int.ofNat 4947171081, Int.ofNat 408450362, Int.negSucc 2445403699,
    Int.ofNat 1083855059, Int.ofNat 509415583, Int.negSucc 386061902, Int.ofNat 95962918, Int.negSucc 117733248, Int.negSucc 137576494, Int.ofNat 210904641, Int.ofNat 73311730,
    Int.negSucc 146018594, Int.negSucc 36873447, Int.ofNat 72472692, Int.ofNat 28838450, Int.negSucc 23827147, Int.negSucc 27072677, Int.negSucc 3706180, Int.ofNat 20996784,
    Int.ofNat 16991978, Int.negSucc 10298280, Int.negSucc 19958035, Int.negSucc 1671997, Int.ofNat 14200736, Int.ofNat 9702629, Int.negSucc 2773887, Int.negSucc 8291613,
    Int.negSucc 5079167, Int.ofNat 831255, Int.ofNat 3379860, Int.ofNat 2190950, Int.ofNat 480724, Int.negSucc 394775, Int.negSucc 560027, Int.negSucc 316101,
    Int.negSucc 102296, Int.negSucc 10472, Int.ofNat 21183, Int.ofNat 15941, Int.ofNat 8509, Int.ofNat 3742, Int.ofNat 1160, Int.ofNat 419,
    Int.ofNat 86, Int.ofNat 28, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9221184415533415, Int.negSucc 16328755584597324, Int.ofNat 10352098035450366, Int.negSucc 1918897436138791, Int.negSucc 6307214821765782, Int.ofNat 11361218746723680, Int.negSucc 11762774574673783, Int.ofNat 8487872466151507,
    Int.negSucc 4096656421538175, Int.ofNat 839142219794123, Int.ofNat 556807242535286, Int.negSucc 656783255754474, Int.ofNat 335609537549580, Int.negSucc 91270176187992, Int.ofNat 3156187244514, Int.ofNat 8457544934604,
    Int.negSucc 4172534647897, Int.ofNat 927733742108, Int.ofNat 340001855274, Int.negSucc 482448923493, Int.ofNat 337873779373, Int.negSucc 225904809254, Int.ofNat 30310526378, Int.ofNat 144498895203,
    Int.negSucc 111478636591, Int.negSucc 17967434411, Int.ofNat 54155969943, Int.negSucc 11147140199, Int.negSucc 13623056758, Int.ofNat 6804429830, Int.ofNat 610395770, Int.negSucc 1608763722,
    Int.ofNat 1147511328, Int.negSucc 147089363, Int.negSucc 467415504, Int.ofNat 283410342, Int.negSucc 51952953, Int.negSucc 105059361, Int.ofNat 176429445, Int.ofNat 1373883,
    Int.negSucc 139117794, Int.ofNat 13824045, Int.ofNat 81017602, Int.ofNat 3643488, Int.negSucc 37356325, Int.negSucc 18160839, Int.ofNat 8809637, Int.ofNat 20101718,
    Int.ofNat 7974028, Int.negSucc 12226422, Int.negSucc 14997716, Int.ofNat 67120, Int.ofNat 12823618, Int.ofNat 9653100, Int.negSucc 3571522, Int.negSucc 9645477,
    Int.negSucc 3998290, Int.ofNat 1993405, Int.ofNat 3019327, Int.ofNat 2019315, Int.ofNat 407474, Int.negSucc 585770, Int.negSucc 506471, Int.negSucc 275063,
    Int.negSucc 97819, Int.ofNat 9283, Int.ofNat 18297, Int.ofNat 15681, Int.ofNat 8030, Int.ofNat 2863, Int.ofNat 1169, Int.ofNat 262,
    Int.ofNat 94, Int.ofNat 14, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 13933179151738102, Int.negSucc 27737021793407052, Int.ofNat 26566108467741349, Int.negSucc 22808372600924871, Int.ofNat 15873307268687361, Int.negSucc 7204213307461645, Int.negSucc 374381132180831, Int.ofNat 4568033155032221,
    Int.negSucc 5085594285723409, Int.ofNat 3440505677374088, Int.negSucc 1515309768038857, Int.ofNat 338803673074170, Int.ofNat 61886544504452, Int.negSucc 82837875944733, Int.ofNat 29306860722701, Int.negSucc 445283171742,
    Int.negSucc 5700984615699, Int.ofNat 3710309572242, Int.negSucc 687045226534, Int.negSucc 707284968094, Int.ofNat 613051182932, Int.negSucc 235801716049, Int.ofNat 39480246699, Int.ofNat 81073420071,
    Int.negSucc 109916334360, Int.ofNat 26490761187, Int.ofNat 41454791102, Int.negSucc 26618340125, Int.negSucc 6580237857, Int.ofNat 10095181832, Int.negSucc 1265276184, Int.negSucc 1836479136,
    Int.ofNat 1166727492, Int.negSucc 297121100, Int.negSucc 226019601, Int.ofNat 345246254, Int.negSucc 173432024, Int.negSucc 100058550, Int.ofNat 197591271, Int.negSucc 20184366,
    Int.negSucc 126573625, Int.ofNat 33002216, Int.ofNat 68672216, Int.negSucc 9339530, Int.negSucc 32720404, Int.negSucc 11243667, Int.ofNat 9138567, Int.ofNat 18038883,
    Int.ofNat 6643606, Int.negSucc 13336268, Int.negSucc 15019999, Int.ofNat 2435513, Int.ofNat 14675210, Int.ofNat 7828351, Int.negSucc 5994501, Int.negSucc 9215949,
    Int.negSucc 2729225, Int.ofNat 2347728, Int.ofNat 3068861, Int.ofNat 1816873, Int.ofNat 126713, Int.negSucc 625578, Int.negSucc 476622, Int.negSucc 248035,
    Int.negSucc 70323, Int.ofNat 15632, Int.ofNat 18833, Int.ofNat 14879, Int.ofNat 6962, Int.ofNat 2411, Int.ofNat 982, Int.ofNat 188,
    Int.ofNat 80, Int.ofNat 7, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1508723501748399, Int.negSucc 4361032104636383, Int.ofNat 7868698430409524, Int.negSucc 11981037044518309, Int.ofNat 14513156814148730, Int.negSucc 13822903859008343, Int.ofNat 10019164915829391, Int.negSucc 4968590837881616,
    Int.ofNat 915201802018505, Int.ofNat 1029371540094793, Int.negSucc 1227680023542736, Int.ofNat 707586739711113, Int.negSucc 233984249736265, Int.ofNat 21429056444533, Int.ofNat 22472720300809, Int.negSucc 13077829066080,
    Int.negSucc 10330833686, Int.ofNat 5560355289821, Int.negSucc 3954349697799, Int.ofNat 227467379692, Int.ofNat 1278630095316, Int.negSucc 645967853931, Int.negSucc 61808936949, Int.ofNat 140515943800,
    Int.negSucc 47258360581, Int.ofNat 24484037036, Int.ofNat 475298089, Int.negSucc 25353308350, Int.ofNat 11172181472, Int.ofNat 9151248730, Int.negSucc 6723068244, Int.negSucc 1860413877,
    Int.ofNat 2170477358, Int.ofNat 57364775, Int.negSucc 117619815, Int.ofNat 75554308, Int.negSucc 364787504, Int.ofNat 15701464, Int.ofNat 286888700, Int.negSucc 45360462,
    Int.negSucc 144637770, Int.ofNat 28736874, Int.ofNat 61742168, Int.negSucc 2403174, Int.negSucc 23760654, Int.negSucc 16003831, Int.ofNat 3810293, Int.ofNat 22372368,
    Int.ofNat 9403262, Int.negSucc 18603715, Int.negSucc 17247138, Int.ofNat 8218844, Int.ofNat 17283181, Int.ofNat 3220347, Int.negSucc 8236610, Int.negSucc 7189080,
    Int.negSucc 2007801, Int.ofNat 2371953, Int.ofNat 3503294, Int.ofNat 1392490, Int.negSucc 223213, Int.negSucc 531739, Int.negSucc 493049, Int.negSucc 214484,
    Int.negSucc 29286, Int.ofNat 9243, Int.ofNat 23698, Int.ofNat 12818, Int.ofNat 5591, Int.ofNat 2375, Int.ofNat 574, Int.ofNat 225,
    Int.ofNat 33, Int.ofNat 12, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8519137942384411, Int.ofNat 16207586516758594, Int.negSucc 13521659614164539, Int.ofNat 8841242031455809, Int.negSucc 2887578358584044, Int.negSucc 2610295115478715, Int.ofNat 5835170041726921, Int.negSucc 6121869282019150,
    Int.ofNat 4341870210002027, Int.negSucc 2095220083129113, Int.ofNat 545078228956935, Int.ofNat 80015809197465, Int.negSucc 148524213600900, Int.ofNat 61822119274706, Int.negSucc 110206987699, Int.negSucc 16860691249902,
    Int.ofNat 11024727868923, Int.negSucc 245018729251, Int.negSucc 5033288371962, Int.ofNat 3284759591207, Int.ofNat 185083529941, Int.negSucc 1234875900840, Int.ofNat 454419867027, Int.ofNat 160922934185,
    Int.negSucc 157088414042, Int.ofNat 26005234931, Int.ofNat 11353603477, Int.negSucc 14968274789, Int.ofNat 11729237954, Int.ofNat 1372565115, Int.negSucc 7081976959, Int.ofNat 1443162355,
    Int.ofNat 2285906763, Int.negSucc 829723774, Int.negSucc 239353917, Int.ofNat 109502264, Int.negSucc 256029241, Int.ofNat 145960689, Int.ofNat 223702809, Int.negSucc 141798603,
    Int.negSucc 121109582, Int.ofNat 75844225, Int.ofNat 60212263, Int.negSucc 21305484, Int.negSucc 31372509, Int.negSucc 10054380, Int.ofNat 13771487, Int.ofNat 22446845,
    Int.ofNat 536508, Int.negSucc 21614254, Int.negSucc 11343741, Int.ofNat 12073396, Int.ofNat 15017036, Int.ofNat 594976, Int.negSucc 8684278, Int.negSucc 6811904,
    Int.negSucc 985226, Int.ofNat 3147231, Int.ofNat 3218889, Int.ofNat 978052, Int.negSucc 349738, Int.negSucc 578997, Int.negSucc 452164, Int.negSucc 164098,
    Int.negSucc 14027, Int.ofNat 15334, Int.ofNat 23203, Int.ofNat 11104, Int.ofNat 4710, Int.ofNat 1956, Int.ofNat 389, Int.ofNat 193,
    Int.ofNat 12, Int.ofNat 12, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8155385705493269, Int.ofNat 16803359560996295, Int.negSucc 17623179629416133, Int.ofNat 17251743022744464, Int.negSucc 14448571815219362, Int.ofNat 9349393906969746, Int.negSucc 3599158461026332, Int.negSucc 736529555885506,
    Int.ofNat 2586493575464464, Int.negSucc 2376531313672867, Int.ofNat 1334184670456066, Int.negSucc 452632068025309, Int.ofNat 40392893390225, Int.ofNat 49368180047213, Int.negSucc 27346676897903, Int.negSucc 1710261091510,
    Int.ofNat 13121567129891, Int.negSucc 9211038395936, Int.ofNat 229064454199, Int.ofNat 4118829584413, Int.negSucc 2437680848226, Int.negSucc 369933435501, Int.ofNat 1008656686909, Int.negSucc 273580785378,
    Int.negSucc 191560303504, Int.ofNat 131251350806, Int.ofNat 2942596909, Int.negSucc 27650449388, Int.ofNat 10907699986, Int.negSucc 227785888, Int.negSucc 4324402420, Int.ofNat 3028201771,
    Int.ofNat 806342438, Int.negSucc 1408033063, Int.ofNat 160821879, Int.ofNat 203691566, Int.negSucc 229625547, Int.ofNat 189752831, Int.ofNat 127825522, Int.negSucc 195091201,
    Int.negSucc 60535261, Int.ofNat 112062557, Int.ofNat 37783625, Int.negSucc 42854355, Int.negSucc 30285881, Int.ofNat 1800318, Int.ofNat 21261316, Int.ofNat 17254003,
    Int.negSucc 8484925, Int.negSucc 21048210, Int.negSucc 4436143, Int.ofNat 13989478, Int.ofNat 11950325, Int.negSucc 1303899, Int.negSucc 9038203, Int.negSucc 6519387,
    Int.ofNat 411876, Int.ofNat 3838420, Int.ofNat 2631045, Int.ofNat 633248, Int.negSucc 424771, Int.negSucc 655901, Int.negSucc 374714, Int.negSucc 114624,
    Int.negSucc 9233, Int.ofNat 26055, Int.ofNat 19537, Int.ofNat 9613, Int.ofNat 4202, Int.ofNat 1254, Int.ofNat 408, Int.ofNat 94,
    Int.ofNat 21, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3478878964775011, Int.negSucc 5815605498273836, Int.ofNat 2444548649196308, Int.ofNat 2588336704887170, Int.negSucc 7690622491818882, Int.ofNat 10729785682651677, Int.negSucc 10447957590743500, Int.ofNat 7444440662469679,
    Int.negSucc 3662008887716685, Int.ofNat 882243733386475, Int.ofNat 325322133617220, Int.negSucc 449425205451306, Int.ofNat 218469626174258, Int.negSucc 38112322638551, Int.negSucc 23005417952270, Int.ofNat 19252439994606,
    Int.ofNat 473907616010, Int.negSucc 11389684936878, Int.ofNat 7995663891649, Int.ofNat 430495219018, Int.negSucc 3711156621263, Int.ofNat 1572078426057, Int.ofNat 676665485982, Int.negSucc 740652271834,
    Int.ofNat 34995326640, Int.ofNat 179502808814, Int.negSucc 54495091700, Int.negSucc 19765990005, Int.ofNat 16195759474, Int.negSucc 5640453575, Int.negSucc 2045433514, Int.ofNat 4786454100,
    Int.negSucc 531987849, Int.negSucc 1820428839, Int.ofNat 400168296, Int.ofNat 228624100, Int.negSucc 87600805, Int.ofNat 247746310, Int.negSucc 25785942, Int.negSucc 251150104,
    Int.ofNat 20739842, Int.ofNat 151389283, Int.ofNat 11068807, Int.negSucc 68483082, Int.negSucc 30263913, Int.ofNat 17834286, Int.ofNat 31226017, Int.ofNat 8242267,
    Int.negSucc 20299482, Int.negSucc 17286346, Int.ofNat 4997028, Int.ofNat 13682890, Int.ofNat 7190517, Int.negSucc 2070615, Int.negSucc 8870623, Int.negSucc 6555116,
    Int.ofNat 2118718, Int.ofNat 4475748, Int.ofNat 1692007, Int.ofNat 399448, Int.negSucc 443059, Int.negSucc 766114, Int.negSucc 254008, Int.negSucc 75354,
    Int.negSucc 11801, Int.ofNat 40628, Int.ofNat 12116, Int.ofNat 9274, Int.ofNat 3513, Int.ofNat 576, Int.ofNat 507, Int.negSucc 28,
    Int.ofNat 45, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p2 : List (List Int) := [
  [
    Int.ofNat 11366598752794356, Int.negSucc 22969185393797819, Int.ofNat 22864403510643760, Int.negSucc 20684017991169309, Int.ofNat 15384092720701394, Int.negSucc 7863079840833172, Int.ofNat 668022343693391, Int.ofNat 3749142747125416,
    Int.negSucc 4699065256638714, Int.ofNat 3380195640857622, Int.negSucc 1588259690043719, Int.ofNat 417572344678492, Int.ofNat 16101288475789, Int.negSucc 59151520466206, Int.ofNat 8504651426347, Int.ofNat 21698652002241,
    Int.negSucc 19333696155609, Int.ofNat 2215685100150, Int.ofNat 9011310232339, Int.negSucc 6850200579064, Int.negSucc 365162872249, Int.ofNat 3031601949910, Int.negSucc 1094457406558, Int.negSucc 670904948958,
    Int.ofNat 545246020561, Int.ofNat 58111453808, Int.negSucc 155104032733, Int.ofNat 13710543797, Int.ofNat 29327382585, Int.negSucc 7295446673, Int.negSucc 1390181171, Int.ofNat 1908113474,
    Int.negSucc 2216864143, Int.negSucc 196864670, Int.ofNat 1365187213, Int.negSucc 182054599, Int.negSucc 428398629, Int.ofNat 177121843, Int.ofNat 7369893, Int.negSucc 111997083,
    Int.ofNat 84734528, Int.ofNat 67842674, Int.negSucc 57752741, Int.negSucc 40170711, Int.ofNat 17123283, Int.ofNat 17746915, Int.ofNat 4719326, Int.ofNat 894957,
    Int.negSucc 7313243, Int.negSucc 12941326, Int.negSucc 1174671, Int.ofNat 15182047, Int.ofNat 11054709, Int.negSucc 7337122, Int.negSucc 11842475, Int.negSucc 1908546,
    Int.ofNat 3344090, Int.ofNat 2926290, Int.ofNat 2074497, Int.ofNat 89732, Int.negSucc 905156, Int.negSucc 469151, Int.negSucc 245533, Int.negSucc 71054,
    Int.ofNat 38216, Int.ofNat 19565, Int.ofNat 16582, Int.ofNat 7009, Int.ofNat 2059, Int.ofNat 861, Int.ofNat 152, Int.ofNat 46,
    Int.ofNat 11, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3713695425128645, Int.ofNat 6360337195843357, Int.negSucc 2957119488324136, Int.negSucc 2641757384720139, Int.ofNat 8828030268091037, Int.negSucc 12883964034639627, Int.ofNat 12915399756451423, Int.negSucc 9407504575169466,
    Int.ofNat 4739900634748126, Int.negSucc 1227616627399249, Int.negSucc 332054464803646, Int.ofNat 520895919260536, Int.negSucc 253006245286073, Int.ofNat 42891874895404, Int.ofNat 20876709163453, Int.negSucc 8524779136367,
    Int.negSucc 14627477699785, Int.ofNat 18742425716404, Int.negSucc 5422882182437, Int.negSucc 6546737198843, Int.ofNat 6219871639909, Int.negSucc 2265523218, Int.negSucc 2516011205995, Int.ofNat 840855712887,
    Int.ofNat 624296552333, Int.negSucc 403081132502, Int.negSucc 110726893282, Int.ofNat 121343480483, Int.ofNat 16716014044, Int.negSucc 27264689800, Int.negSucc 2496279037, Int.ofNat 3520891434,
    Int.ofNat 89553173, Int.ofNat 1008657513, Int.ofNat 222375046, Int.negSucc 1103647807, Int.negSucc 109375782, Int.ofNat 549422902, Int.ofNat 3716409, Int.negSucc 182804856,
    Int.ofNat 31512519, Int.ofNat 38942457, Int.negSucc 23772768, Int.negSucc 1845095, Int.ofNat 4153489, Int.negSucc 7092904, Int.ofNat 9715258, Int.ofNat 14389462,
    Int.negSucc 12576555, Int.negSucc 21331007, Int.ofNat 5820161, Int.ofNat 22364122, Int.ofNat 4565038, Int.negSucc 13285760, Int.negSucc 8237604, Int.ofNat 815635,
    Int.ofNat 2523388, Int.ofNat 3154799, Int.ofNat 1944932, Int.negSucc 662639, Int.negSucc 835353, Int.negSucc 320578, Int.negSucc 261902, Int.negSucc 9735,
    Int.ofNat 47788, Int.ofNat 8867, Int.ofNat 19619, Int.ofNat 3895, Int.ofNat 1336, Int.ofNat 1026, Int.negSucc 179, Int.ofNat 152,
    Int.negSucc 38, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8789685267552483, Int.ofNat 17945389891254690, Int.negSucc 18512590474199614, Int.ofNat 17961195123225339, Int.negSucc 15046414062313320, Int.ofNat 9733094773146159, Int.negSucc 3609478098788720, Int.negSucc 1087463190927930,
    Int.ofNat 3082866656741520, Int.negSucc 2784910351787784, Int.ofNat 1566973794277619, Int.negSucc 557089663702048, Int.ofNat 93724274068272, Int.ofNat 5298508814617, Int.ofNat 13125809057444, Int.negSucc 28248093315191,
    Int.ofNat 17208017803738, Int.ofNat 3858904575301, Int.negSucc 13467431421064, Int.ofNat 6799963073843, Int.ofNat 3020177596720, Int.negSucc 4677936107274, Int.ofNat 653872779191, Int.ofNat 1629345667975,
    Int.negSucc 718479288161, Int.negSucc 387548520575, Int.ofNat 300410725779, Int.ofNat 77686603893, Int.negSucc 91862469771, Int.negSucc 18385726868, Int.ofNat 23770728714, Int.ofNat 5714617127,
    Int.negSucc 4758193071, Int.negSucc 1589995152, Int.ofNat 1785437, Int.ofNat 143058818, Int.ofNat 736000751, Int.ofNat 200858277, Int.negSucc 508858658, Int.negSucc 187417295,
    Int.ofNat 224703639, Int.ofNat 118543762, Int.negSucc 60543007, Int.negSucc 68137370, Int.negSucc 11141345, Int.ofNat 35808396, Int.ofNat 35163946, Int.negSucc 13046154,
    Int.negSucc 36070717, Int.negSucc 3312413, Int.ofNat 24266551, Int.ofNat 11325598, Int.negSucc 6696598, Int.negSucc 7535944, Int.negSucc 5199996, Int.negSucc 1758287,
    Int.ofNat 4541725, Int.ofNat 4023859, Int.negSucc 81329, Int.negSucc 567021, Int.negSucc 492334, Int.negSucc 581715, Int.negSucc 66732, Int.ofNat 26351,
    Int.ofNat 5902, Int.ofNat 36110, Int.ofNat 6029, Int.ofNat 4252, Int.ofNat 1693, Int.negSucc 30, Int.ofNat 231, Int.negSucc 36,
    Int.ofNat 16, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4264832191878616, Int.negSucc 7924355606732489, Int.ofNat 5806557818537346, Int.negSucc 1887221306822624, Int.negSucc 3055160547393750, Int.ofNat 7117811002992692, Int.negSucc 8550474483217801, Int.ofNat 7131837124952574,
    Int.negSucc 4240386624314098, Int.ofNat 1629467731660587, Int.negSucc 200873136119311, Int.negSucc 193820124698637, Int.ofNat 130627180408663, Int.negSucc 21101484706314, Int.negSucc 14888278707706, Int.ofNat 2094990847117,
    Int.ofNat 16052568722269, Int.negSucc 16783137000028, Int.ofNat 3024446782908, Int.ofNat 7742404648199, Int.negSucc 6137372450213, Int.negSucc 702169929742, Int.ofNat 3056273504025, Int.negSucc 826008845752,
    Int.negSucc 918627322878, Int.ofNat 523530346057, Int.ofNat 204543430158, Int.negSucc 193573644574, Int.negSucc 44544732819, Int.ofNat 57667315971, Int.ofNat 13721163780, Int.negSucc 15600872127,
    Int.negSucc 5188334704, Int.ofNat 3713061694, Int.ofNat 1546361495, Int.negSucc 505757777, Int.negSucc 126244296, Int.negSucc 180170298, Int.negSucc 224312288, Int.ofNat 184777184,
    Int.ofNat 205295124, Int.negSucc 77183813, Int.negSucc 118280588, Int.ofNat 3946162, Int.ofNat 48333097, Int.ofNat 22485907, Int.negSucc 6588637, Int.negSucc 19814070,
    Int.negSucc 12132934, Int.ofNat 5219659, Int.ofNat 13449361, Int.ofNat 8268814, Int.negSucc 3117633, Int.negSucc 10419302, Int.negSucc 6349277, Int.ofNat 2676945,
    Int.ofNat 5029655, Int.ofNat 2000671, Int.ofNat 17213, Int.negSucc 608501, Int.negSucc 739013, Int.negSucc 330421, Int.negSucc 25513, Int.ofNat 12486,
    Int.ofNat 29908, Int.ofNat 23686, Int.ofNat 5188, Int.ofNat 3463, Int.ofNat 976, Int.negSucc 80, Int.ofNat 220, Int.negSucc 70,
    Int.ofNat 29, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3919412880718435, Int.negSucc 8164975220242373, Int.ofNat 8964603975436447, Int.negSucc 9639129710553645, Int.ofNat 9294029976927826, Int.negSucc 7361421104232731, Int.ofNat 4243095993009352, Int.negSucc 1166203373863797,
    Int.negSucc 742824261718712, Int.ofNat 1241285563161169, Int.negSucc 891968384875635, Int.ofNat 397659234444786, Int.negSucc 107507655520371, Int.ofNat 18929499576516, Int.negSucc 15655964522584, Int.ofNat 20395082854929,
    Int.negSucc 11439442184787, Int.negSucc 3672143794544, Int.ofNat 10554801970884, Int.negSucc 5284831992194, Int.negSucc 2645673894811, Int.ofNat 4127698079180, Int.negSucc 651802565687, Int.negSucc 1542195747121,
    Int.ofNat 780105331324, Int.ofNat 361784551883, Int.negSucc 354445485883, Int.negSucc 59102632634, Int.ofNat 116711268413, Int.ofNat 11408934498, Int.negSucc 33625676840, Int.negSucc 5717741966,
    Int.ofNat 9501140638, Int.ofNat 3166316388, Int.negSucc 2733342926, Int.negSucc 1232893449, Int.ofNat 755724128, Int.ofNat 257802560, Int.negSucc 181576037, Int.ofNat 53780838,
    Int.ofNat 41672658, Int.negSucc 81816040, Int.negSucc 17878593, Int.ofNat 39262969, Int.ofNat 9261203, Int.negSucc 4697562, Int.ofNat 3306151, Int.negSucc 7028478,
    Int.negSucc 14814246, Int.ofNat 1908224, Int.ofNat 17800522, Int.ofNat 8944611, Int.negSucc 9336312, Int.negSucc 12220074, Int.negSucc 1769811, Int.ofNat 4743374,
    Int.ofNat 3604066, Int.ofNat 1428626, Int.negSucc 40262, Int.negSucc 986884, Int.negSucc 637196, Int.negSucc 126292, Int.negSucc 50735, Int.ofNat 34071,
    Int.ofNat 41060, Int.ofNat 7240, Int.ofNat 8687, Int.ofNat 1509, Int.ofNat 209, Int.ofNat 381, Int.negSucc 106, Int.ofNat 52,
    Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2525888254880869, Int.ofNat 4834451695886166, Int.negSucc 4021805331936761, Int.ofNat 2388053020310256, Int.negSucc 123962818043738, Int.negSucc 2024895304066863, Int.ofNat 3204694735864571, Int.negSucc 3094215711617684,
    Int.ofNat 2110190774585148, Int.negSucc 1001547295125364, Int.ofNat 279341988414719, Int.negSucc 2876722243530, Int.negSucc 27648774385175, Int.ofNat 430525053004, Int.ofNat 9535730160379, Int.negSucc 866442952375,
    Int.negSucc 9433922666953, Int.ofNat 10027598020365, Int.negSucc 2029166905676, Int.negSucc 4801042632016, Int.ofNat 4252714097442, Int.ofNat 152711503963, Int.negSucc 2147525780078, Int.ofNat 852566972433,
    Int.ofNat 579523687952, Int.negSucc 517196692192, Int.negSucc 70588605744, Int.ofNat 191144772399, Int.negSucc 10281971820, Int.negSucc 55766911301, Int.ofNat 6271135873, Int.ofNat 15139279556,
    Int.negSucc 335219453, Int.negSucc 4596874637, Int.negSucc 1003870963, Int.ofNat 1737633940, Int.ofNat 737644496, Int.negSucc 741823176, Int.negSucc 351485893, Int.ofNat 305805640,
    Int.ofNat 143972385, Int.negSucc 104873162, Int.negSucc 62285272, Int.ofNat 15445940, Int.ofNat 29069444, Int.ofNat 20148042, Int.negSucc 8335763, Int.negSucc 27499045,
    Int.negSucc 7608120, Int.ofNat 18435899, Int.ofNat 15502056, Int.negSucc 2168395, Int.negSucc 10760739, Int.negSucc 7873466, Int.negSucc 184762, Int.ofNat 4895908,
    Int.ofNat 3733018, Int.ofNat 614702, Int.negSucc 692579, Int.negSucc 830129, Int.negSucc 488184, Int.negSucc 101590, Int.ofNat 12727, Int.ofNat 37092,
    Int.ofNat 29194, Int.ofNat 8930, Int.ofNat 5003, Int.ofNat 1050, Int.ofNat 169, Int.ofNat 195, Int.negSucc 63, Int.ofNat 35,
    Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1250956958603668, Int.ofNat 2653992501556739, Int.negSucc 3051405994099398, Int.ofNat 3472616027006258, Int.negSucc 3544599171783948, Int.ofNat 2979851985832805, Int.negSucc 1867359563425845, Int.ofNat 665641473938710,
    Int.ofNat 148319497863220, Int.negSucc 420525265357378, Int.ofNat 333015423661601, Int.negSucc 157436901303459, Int.ofNat 45500245000070, Int.negSucc 9260260104334, Int.ofNat 7587986661316, Int.negSucc 9634428688250,
    Int.ofNat 5656203679060, Int.ofNat 1570259270994, Int.negSucc 5394417190299, Int.ofNat 3187786982413, Int.ofNat 1068359666333, Int.negSucc 2427687634727, Int.ofNat 758115702974, Int.ofNat 797445398440,
    Int.negSucc 675621488198, Int.negSucc 79009614783, Int.ofNat 289920207491, Int.negSucc 53689076605, Int.negSucc 87313535842, Int.ofNat 35446249204, Int.ofNat 21161013947, Int.negSucc 12826081850,
    Int.negSucc 4921472887, Int.ofNat 3100614552, Int.ofNat 1549857826, Int.negSucc 189214324, Int.negSucc 749337492, Int.negSucc 357793384, Int.ofNat 395679726, Int.ofNat 300416169,
    Int.negSucc 174331249, Int.negSucc 169074755, Int.ofNat 49447454, Int.ofNat 73529959, Int.ofNat 2723091, Int.negSucc 17908699, Int.negSucc 11033609, Int.negSucc 8126416,
    Int.negSucc 161534, Int.ofNat 12619354, Int.ofNat 12875275, Int.negSucc 3033934, Int.negSucc 13874573, Int.negSucc 6480454, Int.ofNat 4006388, Int.ofNat 4929894,
    Int.ofNat 2221271, Int.ofNat 317867, Int.negSucc 996290, Int.negSucc 842273, Int.negSucc 249734, Int.negSucc 75568, Int.ofNat 38452, Int.ofNat 45958,
    Int.ofNat 14168, Int.ofNat 10987, Int.ofNat 1813, Int.ofNat 730, Int.ofNat 288, Int.negSucc 58, Int.ofNat 47, Int.negSucc 14,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 844530075164847, Int.negSucc 1613923843608782, Int.ofNat 1324267229277200, Int.negSucc 731491926705924, Int.negSucc 87014227627791, Int.ofNat 843877024894931, Int.negSucc 1225742304572266, Int.ofNat 1134012752706742,
    Int.negSucc 742944244847091, Int.ofNat 332274338260974, Int.negSucc 78339932848504, Int.negSucc 10659388781728, Int.ofNat 14247758403410, Int.negSucc 1077920593298, Int.negSucc 3503977747063, Int.ofNat 323944946035,
    Int.ofNat 3830603901174, Int.negSucc 4355476824991, Int.ofNat 1228934456033, Int.ofNat 1922722787818, Int.negSucc 2175248563675, Int.ofNat 327077295908, Int.ofNat 973787574151, Int.negSucc 693238947098,
    Int.negSucc 121241825199, Int.ofNat 367124194459, Int.negSucc 95992189721, Int.negSucc 116823289242, Int.ofNat 75606700079, Int.ofNat 23884551591, Int.negSucc 33845759638, Int.negSucc 2084764188,
    Int.ofNat 12041182989, Int.negSucc 651904693, Int.negSucc 3616875322, Int.ofNat 325647795, Int.ofNat 811071612, Int.negSucc 16130550, Int.negSucc 28823096, Int.negSucc 57443369,
    Int.negSucc 101697399, Int.ofNat 39528665, Int.ofNat 67152218, Int.negSucc 19810915, Int.negSucc 21815893, Int.ofNat 18003922, Int.ofNat 590561, Int.negSucc 24195243,
    Int.negSucc 835160, Int.ofNat 25182289, Int.ofNat 10156880, Int.negSucc 14458486, Int.negSucc 12937208, Int.ofNat 254601, Int.ofNat 4633403, Int.ofNat 3710611,
    Int.ofNat 2023124, Int.negSucc 468311, Int.negSucc 1258468, Int.negSucc 532439, Int.negSucc 165389, Int.negSucc 33360, Int.ofNat 64676, Int.ofNat 33166,
    Int.ofNat 10762, Int.ofNat 8271, Int.ofNat 661, Int.ofNat 408, Int.ofNat 255, Int.negSucc 113, Int.ofNat 64, Int.negSucc 23,
    Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p3 : List (List Int) := [
  [
    Int.ofNat 477482629124869, Int.negSucc 1004320813502099, Int.ofNat 1123751039753099, Int.negSucc 1220570142420369, Int.ofNat 1162739831830671, Int.negSucc 875749881424513, Int.ofNat 432642422717277, Int.negSucc 19462861672840,
    Int.negSucc 208541753057709, Int.ofNat 234124759065302, Int.negSucc 151946802267518, Int.ofNat 64974001137735, Int.negSucc 17569113949589, Int.ofNat 3343956817586, Int.negSucc 2612277612174, Int.ofNat 3376026036033,
    Int.negSucc 2115975208729, Int.negSucc 416638924991, Int.ofNat 2023114079048, Int.negSucc 1499205739933, Int.negSucc 138777661688, Int.ofNat 1030907010631, Int.negSucc 606545614799, Int.negSucc 198715600415,
    Int.ofNat 428897291018, Int.negSucc 117172906419, Int.negSucc 152866783443, Int.ofNat 116070401979, Int.ofNat 27063657622, Int.negSucc 58176026364, Int.ofNat 3477637112, Int.ofNat 22818157490,
    Int.negSucc 5135793473, Int.negSucc 8181885848, Int.ofNat 2760539382, Int.ofNat 2864335445, Int.negSucc 1171878395, Int.negSucc 971646456, Int.ofNat 425730859, Int.ofNat 313942502,
    Int.negSucc 119875893, Int.negSucc 103068295, Int.ofNat 5179523, Int.ofNat 37869653, Int.ofNat 33638101, Int.negSucc 10580085, Int.negSucc 40010303, Int.negSucc 7395708,
    Int.ofNat 28649219, Int.ofNat 16878350, Int.negSucc 8619153, Int.negSucc 12451955, Int.negSucc 5543261, Int.ofNat 80111, Int.ofNat 4852954, Int.ofNat 4648823,
    Int.ofNat 374354, Int.negSucc 1320050, Int.negSucc 758285, Int.negSucc 447312, Int.negSucc 137064, Int.ofNat 76051, Int.ofNat 41101, Int.ofNat 21875,
    Int.ofNat 14536, Int.ofNat 1656, Int.ofNat 1212, Int.ofNat 261, Int.negSucc 46, Int.ofNat 45, Int.negSucc 11, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 189203740483419, Int.ofNat 342833569226459, Int.negSucc 210331318505134, Int.negSucc 45017024263886, Int.ofNat 364419352398041, Int.negSucc 606032198681131, Int.ofNat 650464263799906, Int.negSucc 500453793561247,
    Int.ofNat 270258898151416, Int.negSucc 84610115079599, Int.negSucc 5298214038723, Int.ofNat 22542093148681, Int.negSucc 12445696086961, Int.ofNat 2704480537924, Int.ofNat 533015674841, Int.ofNat 12264211307,
    Int.negSucc 1238500289702, Int.ofNat 1489665898804, Int.negSucc 577440966765, Int.negSucc 544985794654, Int.ofNat 876763330441, Int.negSucc 355340580569, Int.negSucc 284537556257, Int.ofNat 413929509482,
    Int.negSucc 96884683892, Int.negSucc 176702944582, Int.ofNat 141928001973, Int.ofNat 27682067385, Int.negSucc 80009863140, Int.ofNat 12886662659, Int.ofNat 32239681002, Int.negSucc 12502256388,
    Int.negSucc 11464758363, Int.ofNat 6554456684, Int.ofNat 4295192044, Int.negSucc 2889114624, Int.negSucc 1830273373, Int.ofNat 1180795455, Int.ofNat 835209578, Int.negSucc 432024889,
    Int.negSucc 377479790, Int.ofNat 116759299, Int.ofNat 157911791, Int.negSucc 1150349, Int.negSucc 51628899, Int.negSucc 23884326, Int.ofNat 3183883, Int.ofNat 12417538,
    Int.ofNat 11168936, Int.ofNat 6116401, Int.negSucc 4112548, Int.negSucc 12577583, Int.negSucc 6870433, Int.ofNat 4684629, Int.ofNat 6497513, Int.ofNat 1958425,
    Int.negSucc 549600, Int.negSucc 1048803, Int.negSucc 811095, Int.negSucc 277962, Int.ofNat 4263, Int.ofNat 62694, Int.ofNat 38089, Int.ofNat 17764,
    Int.ofNat 8991, Int.ofNat 471, Int.ofNat 870, Int.ofNat 137, Int.negSucc 117, Int.ofNat 91, Int.negSucc 41, Int.ofNat 15,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 230005691750566, Int.ofNat 474463311124706, Int.negSucc 502268415814168, Int.ofNat 499786607541541, Int.negSucc 417413996566566, Int.ofNat 244616567291244, Int.negSucc 36314646316807, Int.negSucc 120456367237249,
    Int.ofNat 174195909520846, Int.negSucc 141801801014052, Int.ofNat 79175468437688, Int.negSucc 30692448230753, Int.ofNat 7778773811843, Int.negSucc 1364074679529, Int.ofNat 787244734690, Int.negSucc 953712784261,
    Int.ofNat 619363852942, Int.ofNat 83823891403, Int.negSucc 618389370227, Int.ofNat 581559633961, Int.negSucc 93455614321, Int.negSucc 341274423109, Int.ofNat 348938592125, Int.negSucc 34919180637,
    Int.negSucc 199365920700, Int.ofNat 143219984152, Int.ofNat 37132391245, Int.negSucc 95555919300, Int.ofNat 20547293029, Int.ofNat 38960486790, Int.negSucc 21404222883, Int.negSucc 11765026819,
    Int.ofNat 11488796063, Int.ofNat 3308402948, Int.negSucc 4949139573, Int.negSucc 1337257014, Int.ofNat 1981225899, Int.ofNat 793529903, Int.negSucc 766001291, Int.negSucc 471683579,
    Int.ofNat 269580210, Int.ofNat 237278050, Int.negSucc 78509229, Int.negSucc 93565993, Int.ofNat 23073797, Int.ofNat 25052701, Int.negSucc 19694672, Int.negSucc 5568826,
    Int.ofNat 24464460, Int.ofNat 10085490, Int.negSucc 17366541, Int.negSucc 14231935, Int.ofNat 2461954, Int.ofNat 6681198, Int.ofNat 3677312, Int.ofNat 1192165,
    Int.negSucc 916603, Int.negSucc 1310643, Int.negSucc 512163, Int.negSucc 98319, Int.ofNat 36960, Int.ofNat 63718, Int.ofNat 29853, Int.ofNat 13305,
    Int.ofNat 3623, Int.ofNat 936, Int.ofNat 312, Int.negSucc 30, Int.ofNat 29, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 35918858091388, Int.negSucc 53328925870374, Int.negSucc 12786763700735, Int.ofNat 132576359060157, Int.negSucc 268543146864807, Int.ofNat 349036550398785, Int.negSucc 326335180255856, Int.ofNat 219572158173546,
    Int.negSucc 95462054614970, Int.ofNat 11449958468164, Int.ofNat 19389681036846, Int.negSucc 17815359937966, Int.ofNat 8281420797171, Int.negSucc 2194500615188, Int.ofNat 218027462743, Int.negSucc 94999330893,
    Int.ofNat 357487636850, Int.negSucc 434849003881, Int.ofNat 215608258837, Int.ofNat 121564041160, Int.negSucc 307245392719, Int.ofNat 212357275426, Int.ofNat 41475483132, Int.negSucc 192809069621,
    Int.ofNat 115904903697, Int.ofNat 50226430651, Int.negSucc 101685797459, Int.ofNat 24170372663, Int.ofNat 44112883339, Int.negSucc 30620393752, Int.negSucc 10309403294, Int.ofNat 17406996960,
    Int.negSucc 58153849, Int.negSucc 7229363505, Int.ofNat 1113605112, Int.ofNat 2553171751, Int.negSucc 434895998, Int.negSucc 858538867, Int.ofNat 22775527, Int.ofNat 302185149,
    Int.ofNat 63362341, Int.negSucc 123323696, Int.negSucc 38992728, Int.ofNat 69595434, Int.ofNat 14841917, Int.negSucc 53489809, Int.negSucc 11891092, Int.ofNat 39597679,
    Int.ofNat 17872783, Int.negSucc 17605171, Int.negSucc 15304888, Int.negSucc 1845137, Int.ofNat 2582145, Int.ofNat 5324265, Int.ofNat 4320927, Int.negSucc 517943,
    Int.negSucc 1761265, Int.negSucc 672141, Int.negSucc 359246, Int.negSucc 52874, Int.ofNat 119100, Int.ofNat 32014, Int.ofNat 21443, Int.ofNat 12204,
    Int.negSucc 1200, Int.ofNat 1697, Int.negSucc 129, Int.negSucc 80, Int.ofNat 108, Int.negSucc 59, Int.ofNat 24, Int.negSucc 8,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 93552240765259, Int.negSucc 191332727730797, Int.ofNat 196425025109180, Int.negSucc 182920274148049, Int.ofNat 132590509665572, Int.negSucc 48077949472048, Int.negSucc 40506809810132, Int.ofNat 95470220096572,
    Int.negSucc 101061582183634, Int.ofNat 72357671409079, Int.negSucc 37161393685371, Int.ofNat 13461087987098, Int.negSucc 3219011930452, Int.ofNat 516855210007, Int.negSucc 210231294065, Int.ofNat 221556667457,
    Int.negSucc 139614473095, Int.negSucc 25963231640, Int.ofNat 176604539605, Int.negSucc 201320286759, Int.ofNat 73262774288, Int.ofNat 101154221810, Int.negSucc 162394622087, Int.ofNat 63968837721,
    Int.ofNat 70231207004, Int.negSucc 95336757808, Int.ofNat 16352353099, Int.ofNat 48750406419, Int.negSucc 35792562189, Int.negSucc 9467076323, Int.ofNat 23051282815, Int.negSucc 4284377403,
    Int.negSucc 9574627352, Int.ofNat 4965090373, Int.ofNat 2842827859, Int.negSucc 2825171196, Int.negSucc 568955703, Int.ofNat 1245600828, Int.ofNat 57005723, Int.negSucc 492070346,
    Int.negSucc 20654602, Int.ofNat 190970938, Int.ofNat 48997132, Int.negSucc 69837582, Int.negSucc 54976106, Int.ofNat 14471783, Int.ofNat 36407876, Int.ofNat 8280709,
    Int.negSucc 8319041, Int.negSucc 6311066, Int.negSucc 8897863, Int.negSucc 5660651, Int.ofNat 6589745, Int.ofNat 7791355, Int.ofNat 374495, Int.negSucc 1699251,
    Int.negSucc 856010, Int.negSucc 754980, Int.negSucc 199778, Int.ofNat 142636, Int.ofNat 48324, Int.ofNat 31354, Int.ofNat 21053, Int.ofNat 784,
    Int.ofNat 1415, Int.ofNat 443, Int.negSucc 179, Int.ofNat 74, Int.negSucc 4, Int.negSucc 8, Int.ofNat 6, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3021269810560, Int.negSucc 2479173932004, Int.ofNat 31830196063759, Int.negSucc 82163376896561, Int.ofNat 134244296787642, Int.negSucc 156695676140489, Int.ofNat 133111614184972, Int.negSucc 78007807017655,
    Int.ofNat 23361420564814, Int.ofNat 8088508436615, Int.negSucc 15289903743084, Int.ofNat 10385458623818, Int.negSucc 4385259179724, Int.ofNat 1210612522711, Int.negSucc 219948936626, Int.ofNat 69013174284,
    Int.negSucc 100641174738, Int.ofNat 115888619184, Int.negSucc 64557652630, Int.negSucc 32335884113, Int.ofNat 107340266745, Int.negSucc 96361638347, Int.ofNat 5661428906, Int.ofNat 78339666784,
    Int.negSucc 74063370151, Int.ofNat 313284086, Int.ofNat 51909912690, Int.negSucc 35139675907, Int.negSucc 11415948943, Int.ofNat 27666978416, Int.negSucc 7200661053, Int.negSucc 12011916209,
    Int.ofNat 8792145592, Int.ofNat 2956796385, Int.negSucc 5571632197, Int.ofNat 91676791, Int.ofNat 2829646537, Int.negSucc 531763314, Int.negSucc 1305652642, Int.ofNat 313749767,
    Int.ofNat 571431277, Int.negSucc 102480494, Int.negSucc 232115141, Int.ofNat 11028064, Int.ofNat 80252243, Int.ofNat 710161, Int.negSucc 22404576, Int.ofNat 13770386,
    Int.ofNat 12943304, Int.negSucc 18524093, Int.negSucc 16653234, Int.ofNat 7333696, Int.ofNat 10507854, Int.ofNat 1450230, Int.negSucc 758360, Int.negSucc 809458,
    Int.negSucc 1343994, Int.negSucc 451883, Int.ofNat 150947, Int.ofNat 57520, Int.ofNat 41015, Int.ofNat 38109, Int.ofNat 3592, Int.ofNat 712,
    Int.ofNat 1881, Int.negSucc 585, Int.ofNat 110, Int.ofNat 62, Int.negSucc 60, Int.ofNat 31, Int.negSucc 12, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 29908206320581, Int.ofNat 60514983206656, Int.negSucc 59288035753083, Int.ofNat 48673352839484, Int.negSucc 23907033924792, Int.negSucc 10233122406551, Int.ofNat 40022718775153, Int.negSucc 52593589281447,
    Int.ofNat 45978225905511, Int.negSucc 29224726901177, Int.ofNat 13525036649591, Int.negSucc 4336065890939, Int.ofNat 846317615245, Int.negSucc 79390474927, Int.ofNat 27504642279, Int.negSucc 34247082141,
    Int.ofNat 17024914193, Int.ofNat 18203364292, Int.negSucc 55773593569, Int.ofNat 65879663381, Int.negSucc 27772459885, Int.negSucc 35455495651, Int.ofNat 68604244975, Int.negSucc 39744653100,
    Int.negSucc 20567586862, Int.ofNat 49919003154, Int.negSucc 25570261857, Int.negSucc 16673550267, Int.ofNat 29381044637, Int.negSucc 7202638971, Int.negSucc 14405527935, Int.ofNat 11543729113,
    Int.ofNat 3102449549, Int.negSucc 7897454444, Int.ofNat 971929008, Int.ofNat 4163897720, Int.negSucc 1377576976, Int.negSucc 1989674308, Int.ofNat 850106600, Int.ofNat 904775908,
    Int.negSucc 389051813, Int.negSucc 384083974, Int.ofNat 155975078, Int.ofNat 147548337, Int.negSucc 73856521, Int.negSucc 56099896, Int.ofNat 50019800, Int.ofNat 32212912,
    Int.negSucc 30558541, Int.negSucc 24487066, Int.ofNat 7603882, Int.ofNat 9787946, Int.ofNat 2588898, Int.ofNat 1785700, Int.negSucc 622852, Int.negSucc 2127942,
    Int.negSucc 678644, Int.ofNat 53581, Int.ofNat 32601, Int.ofNat 82170, Int.ofNat 47272, Int.ofNat 10493, Int.ofNat 3311, Int.ofNat 985,
    Int.ofNat 336, Int.negSucc 224, Int.ofNat 119, Int.negSucc 22, Int.negSucc 8, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1809326136960, Int.ofNat 7019204876337, Int.negSucc 18115619387518, Int.ofNat 35632978429331, Int.negSucc 51226299415046, Int.ofNat 53677923201027, Int.negSucc 39386689466571, Int.ofNat 16543709920493,
    Int.ofNat 2207140498266, Int.negSucc 10102685439576, Int.ofNat 9134541144438, Int.negSucc 5087416279968, Int.ofNat 1947615537077, Int.negSucc 525839629028, Int.ofNat 110421936029, Int.negSucc 32298178386,
    Int.ofNat 27539210888, Int.negSucc 27823967463, Int.ofNat 12526813724, Int.ofNat 17410708693, Int.negSucc 41348255446, Int.ofNat 36881922356, Int.negSucc 3540573182, Int.negSucc 32297110189,
    Int.ofNat 38076451571, Int.negSucc 9741984195, Int.negSucc 22634713467, Int.ofNat 26923175710, Int.negSucc 3375459952, Int.negSucc 16822409014, Int.ofNat 12484871952, Int.ofNat 3821240592,
    Int.negSucc 9567230363, Int.ofNat 1807943541, Int.ofNat 4941252155, Int.negSucc 2363017521, Int.negSucc 2172610005, Int.ofNat 1495636522, Int.ofNat 912585229, Int.negSucc 744140908,
    Int.negSucc 369516352, Int.ofNat 343757880, Int.ofNat 140227044, Int.negSucc 170115904, Int.negSucc 56892818, Int.ofNat 92330942, Int.ofNat 34532773, Int.negSucc 41636044,
    Int.negSucc 21927831, Int.ofNat 6510866, Int.ofNat 3525646, Int.ofNat 3846523, Int.ofNat 6022172, Int.negSucc 279814, Int.negSucc 2924584, Int.negSucc 866188,
    Int.negSucc 180482, Int.negSucc 43191, Int.ofNat 142030, Int.ofNat 58991, Int.ofNat 19522, Int.ofNat 8250, Int.ofNat 139, Int.ofNat 1248,
    Int.negSucc 467, Int.ofNat 150, Int.ofNat 9, Int.negSucc 35, Int.ofNat 23, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p4 : List (List Int) := [
  [
    Int.ofNat 7206078722649, Int.negSucc 14007328733905, Int.ofNat 11493250485407, Int.negSucc 4636520455286, Int.negSucc 6414061330087, Int.ofNat 17713000311893, Int.negSucc 23938920801455, Int.ofNat 22586743885207,
    Int.negSucc 15778218231333, Int.ofNat 8057704017371, Int.negSucc 2760320601481, Int.ofNat 432249952967, Int.ofNat 111460803917, Int.negSucc 83547598679, Int.ofNat 21343514667, Int.negSucc 4500654116,
    Int.ofNat 5649725001, Int.negSucc 12614067017, Int.ofNat 20378397784, Int.negSucc 19435117719, Int.ofNat 4204646943, Int.ofNat 17402975631, Int.negSucc 28453420703, Int.ofNat 17840101316,
    Int.ofNat 6912232997, Int.negSucc 24362258055, Int.ofNat 18591006544, Int.ofNat 3659438104, Int.negSucc 18021626265, Int.ofNat 10757478167, Int.ofNat 5548023509, Int.negSucc 10639182333,
    Int.ofNat 2136513103, Int.ofNat 5496904434, Int.negSucc 3354197874, Int.negSucc 1893175798, Int.ofNat 2184323504, Int.ofNat 443578172, Int.negSucc 1080709608, Int.negSucc 38934435,
    Int.ofNat 498848830, Int.negSucc 32301093, Int.negSucc 242776355, Int.ofNat 20260517, Int.ofNat 119440590, Int.negSucc 74021, Int.negSucc 43670819, Int.negSucc 1626434,
    Int.ofNat 1583671, Int.negSucc 9893942, Int.ofNat 5982624, Int.ofNat 11780212, Int.negSucc 164279, Int.negSucc 3475703, Int.negSucc 810260, Int.negSucc 637043,
    Int.negSucc 229912, Int.ofNat 247905, Int.ofNat 70844, Int.ofNat 21543, Int.ofNat 23462, Int.negSucc 2026, Int.ofNat 1135, Int.ofNat 578,
    Int.negSucc 446, Int.ofNat 204, Int.negSucc 44, Int.negSucc 9, Int.ofNat 15, Int.negSucc 9, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 951931113295, Int.negSucc 3006947060891, Int.ofNat 6269290336992, Int.negSucc 10610386391091, Int.ofNat 13124090987204, Int.negSucc 11009019651385, Int.ofNat 4586199146751, Int.ofNat 2510093173938,
    Int.negSucc 6520822325822, Int.ofNat 6526647765806, Int.negSucc 4294828864309, Int.ofNat 2016607307111, Int.negSucc 685607763856, Int.ofNat 172726716227, Int.negSucc 37215374403, Int.ofNat 10262119703,
    Int.negSucc 5724407261, Int.ofNat 4213087822, Int.ofNat 1912148370, Int.negSucc 11493257092, Int.ofNat 16570241550, Int.negSucc 11738452697, Int.negSucc 1786140477, Int.ofNat 14966957621,
    Int.negSucc 17778320182, Int.ofNat 6525965134, Int.ofNat 10273386425, Int.negSucc 16180284183, Int.ofNat 5938412824, Int.ofNat 8040001823, Int.negSucc 10605375278, Int.ofNat 1300969764,
    Int.ofNat 6298488129, Int.negSucc 4056779423, Int.negSucc 1668999709, Int.ofNat 2912345230, Int.negSucc 331953742, Int.negSucc 1392597096, Int.ofNat 632665320, Int.ofNat 567710094,
    Int.negSucc 424280204, Int.negSucc 237991578, Int.ofNat 207693696, Int.ofNat 99315250, Int.negSucc 84083354, Int.negSucc 22699624, Int.ofNat 38772293, Int.negSucc 12087150,
    Int.negSucc 29304763, Int.ofNat 10578787, Int.ofNat 17706615, Int.negSucc 763406, Int.negSucc 3185106, Int.negSucc 434560, Int.negSucc 1409505, Int.negSucc 501598,
    Int.ofNat 369788, Int.ofNat 79970, Int.ofNat 28334, Int.ofNat 40672, Int.negSucc 1684, Int.ofNat 522, Int.ofNat 1342, Int.negSucc 533,
    Int.ofNat 99, Int.ofNat 39, Int.negSucc 40, Int.ofNat 18, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1300227241402, Int.ofNat 2100466232371, Int.negSucc 193075755482, Int.negSucc 3453735107661, Int.ofNat 7731862024196, Int.negSucc 10353325631887, Int.ofNat 9755654837875, Int.negSucc 6513848320891,
    Int.ofNat 2725669548735, Int.negSucc 188010114305, Int.negSucc 703724524006, Int.ofNat 609687827299, Int.negSucc 290433044936, Int.ofNat 91845765042, Int.negSucc 22409884238, Int.ofNat 7228722008,
    Int.negSucc 5544959537, Int.ofNat 6576336843, Int.negSucc 7206092391, Int.ofNat 3614862488, Int.ofNat 2998175274, Int.negSucc 9611000566, Int.ofNat 11499590539, Int.negSucc 6015701039,
    Int.negSucc 3936826799, Int.ofNat 12103186645, Int.negSucc 10263084941, Int.negSucc 649513725, Int.ofNat 9641518426, Int.negSucc 8460845487, Int.negSucc 869958561, Int.ofNat 7147538020,
    Int.negSucc 3967008036, Int.negSucc 2091628906, Int.ofNat 3595646690, Int.negSucc 921009619, Int.negSucc 1763761161, Int.ofNat 1464076629, Int.ofNat 581224112, Int.negSucc 1009648593,
    Int.negSucc 133073025, Int.ofNat 510638236, Int.ofNat 3230526, Int.negSucc 218476884, Int.ofNat 37973829, Int.ofNat 95740958, Int.negSucc 41438643, Int.negSucc 50970838,
    Int.ofNat 20061096, Int.ofNat 21709437, Int.negSucc 2820799, Int.negSucc 1361605, Int.ofNat 410556, Int.negSucc 2605942, Int.negSucc 853038, Int.ofNat 507208,
    Int.ofNat 75120, Int.ofNat 39683, Int.ofNat 62531, Int.ofNat 1637, Int.negSucc 1162, Int.ofNat 2187, Int.negSucc 143, Int.negSucc 367,
    Int.ofNat 269, Int.negSucc 94, Int.ofNat 9, Int.ofNat 11, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 93961942171, Int.ofNat 393263897565, Int.negSucc 818795603408, Int.ofNat 928676163807, Int.negSucc 132864241079, Int.negSucc 1604198592686, Int.ofNat 3481171108915, Int.negSucc 4421218074828,
    Int.ofNat 3994333223254, Int.negSucc 2692839573023, Int.ofNat 1361547317232, Int.negSucc 506812955162, Int.ofNat 134914703592, Int.negSucc 26744103504, Int.ofNat 5052717737, Int.negSucc 1132664050,
    Int.negSucc 397773768, Int.ofNat 1287671243, Int.negSucc 3807996665, Int.ofNat 6230185063, Int.negSucc 5750917894, Int.ofNat 2367751297, Int.ofNat 3334517135, Int.negSucc 7422144166,
    Int.ofNat 7647710678, Int.negSucc 2508053976, Int.negSucc 5523127706, Int.ofNat 8536936547, Int.negSucc 4155087292, Int.negSucc 3500474263, Int.ofNat 7066868553, Int.negSucc 2670848092,
    Int.negSucc 3183639541, Int.ofNat 3917162094, Int.negSucc 809177631, Int.negSucc 2244399810, Int.ofNat 2100356363, Int.ofNat 659312798, Int.negSucc 1660859680, Int.ofNat 23498890,
    Int.ofNat 898531064, Int.negSucc 169628812, Int.negSucc 392621400, Int.ofNat 149021053, Int.ofNat 160801869, Int.negSucc 93152436, Int.negSucc 68914262, Int.ofNat 37024501,
    Int.ofNat 20921677, Int.negSucc 6951851, Int.ofNat 2864710, Int.ofNat 1684045, Int.negSucc 4345047, Int.negSucc 1169612, Int.ofNat 628561, Int.ofNat 16089,
    Int.ofNat 82111, Int.ofNat 85093, Int.ofNat 2402, Int.ofNat 2270, Int.ofNat 677, Int.ofNat 604, Int.negSucc 345, Int.ofNat 26,
    Int.ofNat 81, Int.negSucc 58, Int.ofNat 19, Int.negSucc 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 347918116877, Int.negSucc 398904436023, Int.negSucc 553277052434, Int.ofNat 2004972990455, Int.negSucc 3200873708253, Int.ofNat 3223047810159, Int.negSucc 1907492968174, Int.ofNat 85454733805,
    Int.ofNat 1174253497504, Int.negSucc 1444012050365, Int.ofNat 1045638499371, Int.negSucc 526943715525, Int.ofNat 191008420918, Int.negSucc 51491165123, Int.ofNat 11897646307, Int.negSucc 3713339732,
    Int.ofNat 2520750261, Int.negSucc 2352891400, Int.ofNat 1739293922, Int.ofNat 982351551, Int.negSucc 3334241047, Int.ofNat 4776164937, Int.negSucc 4124116148, Int.ofNat 1000888468,
    Int.ofNat 2841608849, Int.negSucc 6052383336, Int.ofNat 4675993453, Int.ofNat 602817474, Int.negSucc 4931912621, Int.ofNat 5220520853, Int.negSucc 437530502, Int.negSucc 4188210406,
    Int.ofNat 3464424545, Int.ofNat 125866897, Int.negSucc 2695410443, Int.ofNat 2176116097, Int.ofNat 913487587, Int.negSucc 2168728720, Int.ofNat 118477595, Int.ofNat 1304294320,
    Int.negSucc 375105610, Int.negSucc 589165475, Int.ofNat 304757471, Int.ofNat 225900874, Int.negSucc 170387948, Int.negSucc 77852935, Int.ofNat 63638111, Int.ofNat 12823721,
    Int.negSucc 13689617, Int.ofNat 10223310, Int.ofNat 3311882, Int.negSucc 6726744, Int.negSucc 1348092, Int.ofNat 732792, Int.negSucc 134035, Int.ofNat 157427,
    Int.ofNat 117870, Int.negSucc 2793, Int.ofNat 9383, Int.negSucc 656, Int.ofNat 586, Int.ofNat 120, Int.negSucc 290, Int.ofNat 191,
    Int.negSucc 61, Int.ofNat 0, Int.ofNat 11, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 60195644275, Int.ofNat 184331819776, Int.negSucc 491631922551, Int.ofNat 1189331170316, Int.negSucc 2125585921322, Int.ofNat 2819275728004, Int.negSucc 2835719825487, Int.ofNat 2165261529139,
    Int.negSucc 1214833967709, Int.ofNat 443527654863, Int.negSucc 46865905209, Int.negSucc 58202177064, Int.ofNat 43010977963, Int.negSucc 15550345061, Int.ofNat 4016309393, Int.negSucc 1183088908,
    Int.ofNat 1338952189, Int.negSucc 1664235823, Int.ofNat 2479606299, Int.negSucc 2506910941, Int.ofNat 1187651795, Int.ofNat 451894281, Int.negSucc 2677828451, Int.ofNat 3501539954,
    Int.negSucc 2855176479, Int.ofNat 310707394, Int.ofNat 3266053766, Int.negSucc 4110428416, Int.ofNat 2075907771, Int.ofNat 1669220250, Int.negSucc 4150696946, Int.ofNat 2125026923,
    Int.ofNat 1424187632, Int.negSucc 2794229873, Int.ofNat 1550289459, Int.ofNat 1315073493, Int.negSucc 2317930546, Int.ofNat 38316401, Int.ofNat 1632261790, Int.negSucc 529495938,
    Int.negSucc 786584752, Int.ofNat 475467766, Int.ofNat 288013918, Int.negSucc 268363720, Int.negSucc 76288109, Int.ofNat 100335288, Int.negSucc 3646268, Int.negSucc 23192960,
    Int.ofNat 21096999, Int.ofNat 5075971, Int.negSucc 9805462, Int.negSucc 1227062, Int.ofNat 805376, Int.negSucc 426246, Int.ofNat 280755, Int.ofNat 168091,
    Int.negSucc 22050, Int.ofNat 22427, Int.negSucc 76, Int.negSucc 1996, Int.ofNat 1711, Int.negSucc 607, Int.negSucc 17, Int.ofNat 166,
    Int.negSucc 110, Int.ofNat 39, Int.negSucc 5, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 270017688872, Int.ofNat 431291428136, Int.negSucc 140733557666, Int.negSucc 168501003374, Int.ofNat 211106896519, Int.ofNat 184992985833, Int.negSucc 839478606621, Int.ofNat 1329775564009,
    Int.negSucc 1366482822136, Int.ofNat 1017180622518, Int.negSucc 564434778739, Int.ofNat 233659832480, Int.negSucc 71191811318, Int.ofNat 16641883862, Int.negSucc 3551729555, Int.ofNat 1026501159,
    Int.negSucc 634573148, Int.ofNat 321727574, Int.ofNat 169271551, Int.negSucc 1527987862, Int.ofNat 1977744417, Int.negSucc 1924177896, Int.ofNat 1064854692, Int.ofNat 565379366,
    Int.negSucc 1873842472, Int.ofNat 2868913808, Int.negSucc 1725874579, Int.negSucc 761382821, Int.ofNat 2513315721, Int.negSucc 2778837864, Int.ofNat 373406553, Int.ofNat 2302101146,
    Int.negSucc 2281989896, Int.ofNat 447894714, Int.ofNat 1660284194, Int.negSucc 1994423398, Int.negSucc 242174041, Int.ofNat 1778183181, Int.negSucc 546760150, Int.negSucc 956364292,
    Int.ofNat 611773723, Int.ofNat 349218371, Int.negSucc 372367414, Int.negSucc 68450193, Int.ofNat 145013910, Int.negSucc 26909898, Int.negSucc 35364982, Int.ofNat 35181525,
    Int.ofNat 6850079, Int.negSucc 13572045, Int.negSucc 722645, Int.ofNat 867201, Int.negSucc 880339, Int.ofNat 436141, Int.ofNat 244489, Int.negSucc 49654,
    Int.ofNat 33477, Int.ofNat 4840, Int.negSucc 5138, Int.ofNat 2027, Int.ofNat 99, Int.negSucc 494, Int.ofNat 267, Int.negSucc 52,
    Int.negSucc 22, Int.ofNat 23, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 52520598945, Int.ofNat 12401272494, Int.ofNat 302774925504, Int.negSucc 819340961696, Int.ofNat 1295313718483, Int.negSucc 1389988554261, Int.ofNat 992363233192, Int.negSucc 347454012662,
    Int.negSucc 168548743603, Int.ofNat 362746681653, Int.negSucc 303151868654, Int.ofNat 164745309722, Int.negSucc 63015000219, Int.ofNat 17369155584, Int.negSucc 4032875085, Int.ofNat 1031935450,
    Int.negSucc 893111055, Int.ofNat 959580971, Int.negSucc 1081279335, Int.ofNat 595667379, Int.ofNat 302242050, Int.negSucc 852940532, Int.ofNat 1568702730, Int.negSucc 1433378581,
    Int.ofNat 798572351, Int.ofNat 437416121, Int.negSucc 1866071612, Int.ofNat 1819388981, Int.negSucc 798677515, Int.negSucc 950271926, Int.ofNat 2229820880, Int.negSucc 1241280432,
    Int.negSucc 631613402, Int.ofNat 1691707854, Int.negSucc 1270873892, Int.negSucc 615826946, Int.ofNat 1668136024, Int.negSucc 389995723, Int.negSucc 1061567150, Int.ofNat 662138251,
    Int.ofNat 411563243, Int.negSucc 459331957, Int.negSucc 63279734, Int.ofNat 192264727, Int.negSucc 52359052, Int.negSucc 49593956, Int.ofNat 51215272, Int.ofNat 8584375,
    Int.negSucc 17864768, Int.ofNat 182479, Int.ofNat 923194, Int.negSucc 1493388, Int.ofNat 618978, Int.ofNat 343565, Int.negSucc 82915, Int.ofNat 42515,
    Int.ofNat 12754, Int.negSucc 7920, Int.ofNat 1087, Int.ofNat 1441, Int.negSucc 978, Int.ofNat 192, Int.ofNat 122, Int.negSucc 120,
    Int.ofNat 50, Int.negSucc 8, Int.negSucc 3, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc2_p5 : List (List Int) := [
  [
    Int.ofNat 184829903758, Int.negSucc 360430559240, Int.ofNat 372559118998, Int.negSucc 483987156293, Int.ofNat 715803745496, Int.negSucc 972083016889, Int.ofNat 1090789364294, Int.negSucc 978158606314,
    Int.ofNat 688820483952, Int.negSucc 372179121394, Int.ofNat 147011528112, Int.negSucc 38240036783, Int.ofNat 4340903020, Int.ofNat 572509590, Int.negSucc 312478270, Int.ofNat 95566952,
    Int.negSucc 72261981, Int.ofNat 303082647, Int.negSucc 527586258, Int.ofNat 999448762, Int.negSucc 828919823, Int.ofNat 552224512, Int.ofNat 565633, Int.negSucc 727918038,
    Int.ofNat 1068524115, Int.negSucc 1228051110, Int.ofNat 441669760, Int.ofNat 651538301, Int.negSucc 1283744201, Int.ofNat 1322870480, Int.negSucc 114144705, Int.negSucc 1205620201,
    Int.ofNat 1299472530, Int.negSucc 402469105, Int.negSucc 894236257, Int.ofNat 1302261807, Int.negSucc 102408172, Int.negSucc 1063628495, Int.ofNat 597143880, Int.ofNat 469582130,
    Int.negSucc 504531285, Int.negSucc 69917744, Int.ofNat 233940654, Int.negSucc 73456292, Int.negSucc 64701604, Int.ofNat 67078319, Int.ofNat 10384911, Int.negSucc 22379259,
    Int.ofNat 1362483, Int.ofNat 995363, Int.negSucc 2211617, Int.ofNat 803582, Int.ofNat 453092, Int.negSucc 106782, Int.ofNat 46169, Int.ofNat 18465,
    Int.negSucc 5549, Int.negSucc 2028, Int.ofNat 2126, Int.negSucc 205, Int.negSucc 526, Int.ofNat 353, Int.negSucc 67, Int.negSucc 47,
    Int.ofNat 47, Int.negSucc 20, Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 134531546254, Int.negSucc 210412160547, Int.ofNat 35882746493, Int.ofNat 197154876852, Int.negSucc 335768807903, Int.ofNat 238238450641, Int.ofNat 64719718775, Int.negSucc 374808815836,
    Int.ofNat 505193885406, Int.negSucc 431470312004, Int.ofNat 263808194801, Int.negSucc 118737136187, Int.ofNat 39396338158, Int.negSucc 9755364046, Int.ofNat 2127206060, Int.negSucc 471340233,
    Int.ofNat 390207523, Int.negSucc 368644462, Int.ofNat 301351395, Int.ofNat 105273850, Int.negSucc 512093155, Int.ofNat 604402885, Int.negSucc 744651976, Int.ofNat 465219800,
    Int.negSucc 67860031, Int.negSucc 503747724, Int.ofNat 972383859, Int.negSucc 749218364, Int.ofNat 220461544, Int.ofNat 587126563, Int.negSucc 1110298325, Int.ofNat 630086082,
    Int.ofNat 293265462, Int.negSucc 925129694, Int.ofNat 773724046, Int.ofNat 206410042, Int.negSucc 940212156, Int.ofNat 427576018, Int.ofNat 507801005, Int.negSucc 491203330,
    Int.negSucc 92552796, Int.ofNat 261017682, Int.negSucc 83754100, Int.negSucc 78875564, Int.ofNat 80120289, Int.ofNat 12368916, Int.negSucc 26624149, Int.ofNat 2610870,
    Int.ofNat 1056171, Int.negSucc 2948770, Int.ofNat 990565, Int.ofNat 545071, Int.negSucc 118182, Int.ofNat 54307, Int.ofNat 16379, Int.ofNat 22,
    Int.negSucc 3741, Int.ofNat 844, Int.ofNat 1203, Int.negSucc 957, Int.ofNat 196, Int.ofNat 148, Int.negSucc 143, Int.ofNat 56,
    Int.negSucc 6, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 72984057817, Int.ofNat 170175041268, Int.negSucc 265927958292, Int.ofNat 450349606760, Int.negSucc 655753001516, Int.ofNat 750120213840, Int.negSucc 652256090154, Int.ofNat 411233897262,
    Int.negSucc 159773416201, Int.ofNat 1995778648, Int.ofNat 48540776591, Int.negSucc 38999834724, Int.ofNat 18035513914, Int.negSucc 5510232752, Int.ofNat 1305102072, Int.negSucc 324357205,
    Int.ofNat 203429347, Int.negSucc 331107405, Int.ofNat 406587947, Int.negSucc 473372228, Int.ofNat 225583042, Int.negSucc 43184804, Int.negSucc 243397668, Int.ofNat 502902620,
    Int.negSucc 547287618, Int.ofNat 458763667, Int.negSucc 5012783, Int.negSucc 433242210, Int.ofNat 659229363, Int.negSucc 575751724, Int.negSucc 7099447, Int.ofNat 603249481,
    Int.negSucc 690894062, Int.ofNat 241405377, Int.ofNat 416347933, Int.negSucc 704545898, Int.ofNat 203240830, Int.ofNat 506288680, Int.negSucc 418160342, Int.negSucc 127155666,
    Int.ofNat 266307187, Int.negSucc 79406255, Int.negSucc 89912361, Int.ofNat 87944376, Int.ofNat 14551108, Int.negSucc 30094174, Int.ofNat 3707937, Int.ofNat 1079613,
    Int.negSucc 3615404, Int.ofNat 1181765, Int.ofNat 593722, Int.negSucc 114370, Int.ofNat 74620, Int.ofNat 1262, Int.ofNat 8210, Int.negSucc 1626,
    Int.negSucc 3659, Int.ofNat 3147, Int.negSucc 584, Int.negSucc 667, Int.ofNat 590, Int.negSucc 187, Int.negSucc 32, Int.ofNat 66,
    Int.negSucc 36, Int.ofNat 10, Int.negSucc 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 139291178443, Int.ofNat 252193094136, Int.negSucc 185453161215, Int.ofNat 124155200681, Int.negSucc 134261687388, Int.ofNat 242081306425, Int.negSucc 386823512351, Int.ofNat 463679349488,
    Int.negSucc 417989254353, Int.ofNat 286883732599, Int.negSucc 149686716710, Int.ofNat 58559957505, Int.negSucc 16838209625, Int.ofNat 3613839490, Int.negSucc 701725857, Int.ofNat 113366342,
    Int.negSucc 111533785, Int.ofNat 75348699, Int.ofNat 261717, Int.negSucc 244163225, Int.ofNat 360320110, Int.negSucc 334236866, Int.ofNat 294337121, Int.negSucc 95175511,
    Int.negSucc 112692454, Int.ofNat 368514443, Int.negSucc 462547606, Int.ofNat 304974336, Int.negSucc 18138790, Int.negSucc 348298200, Int.ofNat 524175639, Int.negSucc 317754713,
    Int.negSucc 140412572, Int.ofNat 460113973, Int.negSucc 409637677, Int.negSucc 7692048, Int.ofNat 451596350, Int.negSucc 301781156, Int.negSucc 162470435, Int.ofNat 247177904,
    Int.negSucc 60628833, Int.negSucc 95820024, Int.ofNat 89019323, Int.ofNat 16825831, Int.negSucc 32367106, Int.ofNat 4479604, Int.ofNat 1032160, Int.negSucc 4149662,
    Int.ofNat 1407430, Int.ofNat 579316, Int.negSucc 114967, Int.ofNat 123105, Int.negSucc 24263, Int.ofNat 9512, Int.ofNat 7859, Int.negSucc 8961,
    Int.ofNat 2624, Int.ofNat 1455, Int.negSucc 1609, Int.ofNat 495, Int.ofNat 148, Int.negSucc 211, Int.ofNat 89, Int.negSucc 6,
    Int.negSucc 14, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4441377161, Int.negSucc 18325770854, Int.ofNat 109761033795, Int.negSucc 256566912885, Int.ofNat 384849291162, Int.negSucc 395962625392, Int.ofNat 263727954412, Int.negSucc 67739622055,
    Int.negSucc 79662351494, Int.ofNat 126276578383, Int.negSucc 98778307641, Int.ofNat 51910930890, Int.negSucc 19443272285, Int.ofNat 5268980310, Int.negSucc 1168414961, Int.ofNat 252106878,
    Int.negSucc 159282320, Int.ofNat 214295464, Int.negSucc 242310543, Int.ofNat 171475666, Int.negSucc 2891755, Int.negSucc 84490205, Int.ofNat 218266119, Int.negSucc 280049792,
    Int.ofNat 271667727, Int.negSucc 141897927, Int.negSucc 79217286, Int.ofNat 251548028, Int.negSucc 342607273, Int.ofNat 238050452, Int.ofNat 14156096, Int.negSucc 294454907,
    Int.ofNat 352416244, Int.negSucc 131492043, Int.negSucc 148084442, Int.ofNat 346865133, Int.negSucc 170429570, Int.negSucc 184880983, Int.ofNat 206570549, Int.negSucc 31654651,
    Int.negSucc 95293887, Int.ofNat 83079791, Int.ofNat 18967569, Int.negSucc 33253218, Int.ofNat 4838050, Int.ofNat 955459, Int.negSucc 4552661, Int.ofNat 1676847,
    Int.ofNat 520194, Int.negSucc 143243, Int.ofNat 200478, Int.negSucc 51212, Int.negSucc 925, Int.ofNat 23534, Int.negSucc 12810, Int.negSucc 948,
    Int.ofNat 4636, Int.negSucc 2158, Int.negSucc 205, Int.ofNat 735, Int.negSucc 374, Int.ofNat 35, Int.ofNat 70, Int.negSucc 53,
    Int.ofNat 20, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 109006647073, Int.negSucc 209340918120, Int.ofNat 195367108618, Int.negSucc 204226768655, Int.ofNat 254503153264, Int.negSucc 328623238606, Int.ofNat 375576881771, Int.negSucc 352665646820,
    Int.ofNat 263783185475, Int.negSucc 153935152229, Int.ofNat 68035906024, Int.negSucc 21724320821, Int.ofNat 4582851466, Int.negSucc 576012512, Int.ofNat 32156352, Int.ofNat 24268283,
    Int.ofNat 1624294, Int.ofNat 19690086, Int.negSucc 73778930, Int.ofNat 201038841, Int.negSucc 198643226, Int.ofNat 172741224, Int.negSucc 94918411, Int.negSucc 3806172,
    Int.ofNat 116292725, Int.negSucc 225342923, Int.ofNat 210502620, Int.negSucc 140816829, Int.negSucc 29708424, Int.ofNat 181407566, Int.negSucc 247824335, Int.ofNat 172517256,
    Int.ofNat 62586806, Int.negSucc 194887879, Int.ofNat 213499544, Int.negSucc 54139908, Int.negSucc 184175248, Int.ofNat 152273187, Int.ofNat 607265, Int.negSucc 88118142,
    Int.ofNat 71085170, Int.ofNat 20764275, Int.negSucc 32756893, Int.ofNat 4703861, Int.ofNat 954202, Int.negSucc 4842418, Int.ofNat 1970522, Int.ofNat 456428,
    Int.negSucc 225740, Int.ofNat 300123, Int.negSucc 61845, Int.negSucc 30803, Int.ofNat 40926, Int.negSucc 8972, Int.negSucc 9099, Int.ofNat 7054,
    Int.negSucc 453, Int.negSucc 1942, Int.ofNat 1138, Int.negSucc 56, Int.negSucc 283, Int.ofNat 181, Int.negSucc 40, Int.negSucc 17,
    Int.ofNat 19, Int.negSucc 9, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 37955676425, Int.negSucc 54368034492, Int.negSucc 13483878490, Int.ofNat 112839983435, Int.negSucc 186459415705, Int.ofNat 170976141191, Int.negSucc 64152668170, Int.negSucc 65086978313,
    Int.ofNat 139567093147, Int.negSucc 137152729227, Int.ofNat 90634454534, Int.negSucc 43197836387, Int.ofNat 15055494459, Int.negSucc 3871101527, Int.ofNat 817861091, Int.negSucc 150485791,
    Int.ofNat 97327016, Int.negSucc 116058919, Int.ofNat 138979685, Int.negSucc 41464300, Int.negSucc 41182743, Int.ofNat 87505246, Int.negSucc 140979862, Int.ofNat 145457501,
    Int.negSucc 142726802, Int.ofNat 32311041, Int.ofNat 52891338, Int.negSucc 140066906, Int.ofNat 175602207, Int.negSucc 104859987, Int.ofNat 12114108, Int.ofNat 143398387,
    Int.negSucc 162936767, Int.ofNat 83570478, Int.ofNat 25333984, Int.negSucc 158095510, Int.ofNat 94713174, Int.ofNat 28810402, Int.negSucc 75111783, Int.ofNat 54866644,
    Int.ofNat 21945164, Int.negSucc 30950955, Int.ofNat 4020120, Int.ofNat 1158736, Int.negSucc 5034210, Int.ofNat 2211197, Int.ofNat 453945, Int.negSucc 364270,
    Int.ofNat 389686, Int.negSucc 40161, Int.negSucc 73958, Int.ofNat 50640, Int.ofNat 4005, Int.negSucc 18570, Int.ofNat 6599, Int.ofNat 3211,
    Int.negSucc 3698, Int.ofNat 883, Int.ofNat 643, Int.negSucc 623, Int.ofNat 194, Int.ofNat 39, Int.negSucc 71, Int.ofNat 36,
    Int.negSucc 8, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 78929358678, Int.ofNat 155878556897, Int.negSucc 158990229498, Int.ofNat 183693502398, Int.negSucc 231252842456, Int.ofNat 276536843261, Int.negSucc 283853663477, Int.ofNat 238043340988,
    Int.negSucc 158174519748, Int.ofNat 80421716667, Int.negSucc 29251600914, Int.ofNat 6393355723, Int.negSucc 115976351, Int.negSucc 393454167, Int.ofNat 164785238, Int.negSucc 47722406,
    Int.ofNat 28382318, Int.negSucc 26641941, Int.ofNat 70688091, Int.negSucc 129642229, Int.ofNat 103590794, Int.negSucc 93664917, Int.ofNat 24044739, Int.ofNat 7032607,
    Int.negSucc 83880383, Int.ofNat 119810176, Int.negSucc 102427655, Int.ofNat 79135711, Int.ofNat 24940580, Int.negSucc 72938764, Int.ofNat 126840342, Int.negSucc 91896412,
    Int.negSucc 13155700, Int.ofNat 61048931, Int.negSucc 113183997, Int.ofNat 43978653, Int.ofNat 47141339, Int.negSucc 57990251, Int.ofNat 36874236, Int.ofNat 22163781,
    Int.negSucc 27913568, Int.ofNat 2749070, Int.ofNat 1623981, Int.negSucc 5060964, Int.ofNat 2290450, Int.ofNat 545464, Int.negSucc 529715, Int.ofNat 435885,
    Int.ofNat 22173, Int.negSucc 121631, Int.ofNat 43119, Int.ofNat 28088, Int.negSucc 25952, Int.ofNat 133, Int.ofNat 9222, Int.negSucc 4265,
    Int.negSucc 1016, Int.ofNat 1902, Int.negSucc 722, Int.negSucc 147, Int.ofNat 285, Int.negSucc 133, Int.ofNat 11, Int.ofNat 23,
    Int.negSucc 17, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p6 : List (List Int) := [
  [
    Int.negSucc 42727169574, Int.ofNat 69796344613, Int.negSucc 21743466825, Int.negSucc 45837977195, Int.ofNat 92046233232, Int.negSucc 75335603680, Int.negSucc 658366827, Int.ofNat 84717037663,
    Int.negSucc 124780196192, Int.ofNat 110654657820, Int.negSucc 69353550954, Int.ofNat 31900425004, Int.negSucc 10789741367, Int.ofNat 2713074690, Int.negSucc 547507734, Int.ofNat 88850186,
    Int.negSucc 52761319, Int.ofNat 62465720, Int.negSucc 86173067, Int.ofNat 1214974, Int.ofNat 26669894, Int.negSucc 64514738, Int.ofNat 73496807, Int.negSucc 80747018,
    Int.ofNat 79936239, Int.negSucc 7128313, Int.negSucc 14206252, Int.ofNat 78191183, Int.negSucc 79524311, Int.ofNat 61424593, Int.negSucc 23483869, Int.negSucc 62006217,
    Int.ofNat 60349043, Int.negSucc 61838013, Int.ofNat 7415875, Int.ofNat 53010068, Int.negSucc 39264660, Int.ofNat 19720924, Int.ofNat 21031318, Int.negSucc 23735219,
    Int.ofNat 1021941, Int.ofNat 2228766, Int.negSucc 4820609, Int.ofNat 2130810, Int.ofNat 719219, Int.negSucc 661207, Int.ofNat 402998, Int.ofNat 115051,
    Int.negSucc 150792, Int.ofNat 11265, Int.ofNat 56269, Int.negSucc 24898, Int.negSucc 12138, Int.ofNat 14680, Int.negSucc 2296, Int.negSucc 4008,
    Int.ofNat 2817, Int.negSucc 243, Int.negSucc 706, Int.ofNat 475, Int.negSucc 94, Int.negSucc 61, Int.ofNat 60, Int.negSucc 24,
    Int.ofNat 3, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 60885293335, Int.negSucc 120641764857, Int.ofNat 123597130848, Int.negSucc 141556565838, Int.ofNat 174088290498, Int.negSucc 202457091875, Int.ofNat 202384597064, Int.negSucc 165453412940,
    Int.ofNat 107030761512, Int.negSucc 52608549422, Int.ofNat 18102293372, Int.negSucc 3383680472, Int.negSucc 287099693, Int.ofNat 368217328, Int.negSucc 145312072, Int.ofNat 33188129,
    Int.negSucc 29384458, Int.ofNat 7629409, Int.negSucc 50935920, Int.ofNat 71026429, Int.negSucc 60977164, Int.ofNat 52832957, Int.negSucc 8594981, Int.ofNat 7638888,
    Int.ofNat 52029848, Int.negSucc 50889398, Int.ofNat 60817455, Int.negSucc 43732075, Int.negSucc 3588612, Int.ofNat 17347384, Int.negSucc 66255833, Int.ofNat 39501025,
    Int.negSucc 17375706, Int.negSucc 12454801, Int.ofNat 47612201, Int.negSucc 21721498, Int.ofNat 5760483, Int.ofNat 18333190, Int.negSucc 18753404, Int.negSucc 823548,
    Int.ofNat 2744051, Int.negSucc 4231834, Int.ofNat 1742139, Int.ofNat 887219, Int.negSucc 693797, Int.ofNat 295214, Int.ofNat 206803, Int.negSucc 144238,
    Int.negSucc 43448, Int.ofNat 80997, Int.negSucc 10557, Int.negSucc 30603, Int.ofNat 17614, Int.ofNat 3845, Int.negSucc 8311, Int.ofNat 2772,
    Int.ofNat 1337, Int.negSucc 1590, Int.ofNat 472, Int.ofNat 187, Int.negSucc 240, Int.ofNat 97, Int.negSucc 1, Int.negSucc 21,
    Int.ofNat 14, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 32328854256, Int.negSucc 53567366378, Int.ofNat 19271731814, Int.ofNat 29580483024, Int.negSucc 64089171140, Int.ofNat 54231533362, Int.negSucc 1743062739, Int.negSucc 57567395777,
    Int.ofNat 86567653030, Int.negSucc 77448997675, Int.ofNat 48818994821, Int.negSucc 22580555707, Int.ofNat 7665386222, Int.negSucc 1942697540, Int.ofNat 377845288, Int.negSucc 61969849,
    Int.ofNat 23094420, Int.negSucc 39198163, Int.ofNat 55653668, Int.ofNat 916347, Int.negSucc 6371647, Int.ofNat 41010219, Int.negSucc 27159116, Int.ofNat 51996857,
    Int.negSucc 40749156, Int.ofNat 12587581, Int.negSucc 4144676, Int.negSucc 37025615, Int.ofNat 26850910, Int.negSucc 43988000, Int.ofNat 15447765, Int.ofNat 11778336,
    Int.negSucc 17794914, Int.ofNat 34977479, Int.negSucc 7899666, Int.negSucc 3591190, Int.ofNat 14356936, Int.negSucc 13542568, Int.negSucc 2348338, Int.ofNat 2939255,
    Int.negSucc 3350793, Int.ofNat 1250007, Int.ofNat 956824, Int.negSucc 608124, Int.ofNat 149506, Int.ofNat 256138, Int.negSucc 90614, Int.negSucc 106119,
    Int.ofNat 86121, Int.ofNat 19746, Int.negSucc 49230, Int.ofNat 13524, Int.ofNat 13953, Int.negSucc 11966, Int.ofNat 875, Int.ofNat 3674,
    Int.negSucc 2233, Int.ofNat 81, Int.ofNat 612, Int.negSucc 380, Int.ofNat 66, Int.ofNat 52, Int.negSucc 48, Int.ofNat 19,
    Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 52165176106, Int.ofNat 101652463548, Int.negSucc 97799306523, Int.ofNat 101376296937, Int.negSucc 116560745409, Int.ofNat 135279747290, Int.negSucc 141150611874, Int.ofNat 123297290031,
    Int.negSucc 86828777786, Int.ofNat 47817856942, Int.negSucc 19797974885, Int.ofNat 5733699771, Int.negSucc 974125960, Int.ofNat 36218495, Int.ofNat 45439986, Int.negSucc 15848654,
    Int.ofNat 21145692, Int.ofNat 9192580, Int.ofNat 29748080, Int.negSucc 30164371, Int.ofNat 43663031, Int.negSucc 24649863, Int.ofNat 13302975, Int.negSucc 11303085,
    Int.negSucc 22202907, Int.ofNat 15232331, Int.negSucc 37908384, Int.ofNat 17750965, Int.negSucc 14608308, Int.negSucc 1274991, Int.ofNat 23629780, Int.negSucc 14143701,
    Int.ofNat 20372125, Int.ofNat 902506, Int.negSucc 8251858, Int.ofNat 9764347, Int.negSucc 8820627, Int.negSucc 3215331, Int.ofNat 2775818, Int.negSucc 2359476,
    Int.ofNat 796948, Int.ofNat 878121, Int.negSucc 442380, Int.ofNat 35463, Int.ofNat 236817, Int.negSucc 10724, Int.negSucc 150945, Int.ofNat 64626,
    Int.ofNat 60446, Int.negSucc 61493, Int.negSucc 620, Int.ofNat 27840, Int.negSucc 13279, Int.negSucc 4286, Int.ofNat 7071, Int.negSucc 2195,
    Int.negSucc 1160, Int.ofNat 1329, Int.negSucc 408, Int.negSucc 137, Int.ofNat 191, Int.negSucc 81, Int.ofNat 5, Int.ofNat 15,
    Int.negSucc 10, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 12464189659, Int.ofNat 17957594672, Int.ofNat 4520076701, Int.negSucc 38569735204, Int.ofNat 65408006413, Int.negSucc 62971505612, Int.ofNat 28937858484, Int.ofNat 14620399379,
    Int.negSucc 41496620203, Int.ofNat 43075994726, Int.negSucc 29237129079, Int.ofNat 14223728338, Int.negSucc 5025287671, Int.ofNat 1321656130, Int.negSucc 255957719, Int.ofNat 48559496,
    Int.negSucc 5149706, Int.ofNat 29297654, Int.negSucc 31500691, Int.ofNat 11511169, Int.negSucc 2530840, Int.negSucc 15742577, Int.ofNat 4664113, Int.negSucc 29885692,
    Int.ofNat 16339826, Int.negSucc 18835523, Int.ofNat 4770148, Int.ofNat 5965468, Int.negSucc 6735360, Int.ofNat 22328389, Int.negSucc 7150582, Int.ofNat 7643857,
    Int.ofNat 4709546, Int.negSucc 9213018, Int.ofNat 5372354, Int.negSucc 5121967, Int.negSucc 3416793, Int.ofNat 2346855, Int.negSucc 1473031, Int.ofNat 480440,
    Int.ofNat 695004, Int.negSucc 278856, Int.negSucc 6343, Int.ofNat 161415, Int.ofNat 62243, Int.negSucc 155831, Int.ofNat 18037, Int.ofNat 96745,
    Int.negSucc 57079, Int.negSucc 24073, Int.ofNat 39789, Int.negSucc 8927, Int.negSucc 12263, Int.ofNat 9886, Int.negSucc 678, Int.negSucc 3111,
    Int.ofNat 1970, Int.negSucc 157, Int.negSucc 491, Int.ofNat 341, Int.negSucc 82, Int.negSucc 32, Int.ofNat 40, Int.negSucc 18,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 46363640440, Int.negSucc 88326090513, Int.ofNat 77320970133, Int.negSucc 66668730220, Int.ofNat 65616730694, Int.negSucc 76517612826, Int.ofNat 89611676514, Int.negSucc 90436059387,
    Int.ofNat 73739137909, Int.negSucc 47310519650, Int.ofNat 23459587102, Int.negSucc 8761707802, Int.ofNat 2400069409, Int.negSucc 471510677, Int.ofNat 60587499, Int.ofNat 4706071,
    Int.negSucc 11150951, Int.negSucc 11612792, Int.negSucc 10170053, Int.ofNat 12087958, Int.negSucc 30370579, Int.ofNat 10387982, Int.negSucc 16021898, Int.ofNat 8257488,
    Int.ofNat 367914, Int.negSucc 3618159, Int.ofNat 16656119, Int.negSucc 6066457, Int.ofNat 15310287, Int.negSucc 1605508, Int.negSucc 465429, Int.ofNat 5103839,
    Int.negSucc 8201484, Int.ofNat 1900701, Int.negSucc 2698148, Int.negSucc 3118693, Int.ofNat 1814007, Int.negSucc 838673, Int.ofNat 273786, Int.ofNat 492601,
    Int.negSucc 171968, Int.ofNat 24637, Int.ofNat 70196, Int.ofNat 90762, Int.negSucc 118485, Int.negSucc 32138, Int.ofNat 112991, Int.negSucc 35933,
    Int.negSucc 50205, Int.ofNat 45002, Int.ofNat 2267, Int.negSucc 21931, Int.ofNat 10401, Int.ofNat 3335, Int.negSucc 5739, Int.ofNat 1984,
    Int.ofNat 804, Int.negSucc 1092, Int.ofNat 404, Int.ofNat 63, Int.negSucc 145, Int.ofNat 74, Int.negSucc 13, Int.negSucc 8,
    Int.ofNat 7, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8260778574, Int.ofNat 19395041823, Int.negSucc 29489192959, Int.ofNat 46403766161, Int.negSucc 61436816845, Int.ofNat 62163854423, Int.negSucc 44530859627, Int.ofNat 17880519135,
    Int.ofNat 3513846495, Int.negSucc 12234356823, Int.ofNat 10827122225, Int.negSucc 6021908135, Int.ofNat 2324830975, Int.negSucc 653703705, Int.ofNat 131402387, Int.negSucc 29279295,
    Int.negSucc 3190627, Int.negSucc 16638170, Int.ofNat 12444654, Int.negSucc 16121080, Int.ofNat 2837305, Int.negSucc 1191104, Int.ofNat 1649997, Int.ofNat 9391234,
    Int.negSucc 4417365, Int.ofNat 12843678, Int.negSucc 1376731, Int.ofNat 6260764, Int.ofNat 1596480, Int.negSucc 4004405, Int.ofNat 3484444, Int.negSucc 5322062,
    Int.negSucc 325865, Int.negSucc 846922, Int.negSucc 2434988, Int.ofNat 1380028, Int.negSucc 381935, Int.ofNat 139160, Int.ofNat 353191, Int.negSucc 132915,
    Int.ofNat 77888, Int.ofNat 7960, Int.ofNat 70572, Int.negSucc 57824, Int.negSucc 65755, Int.ofNat 100601, Int.negSucc 3931, Int.negSucc 67978,
    Int.ofNat 38746, Int.ofNat 17242, Int.negSucc 28771, Int.ofNat 7214, Int.ofNat 8686, Int.negSucc 7723, Int.ofNat 993, Int.ofNat 2224,
    Int.negSucc 1642, Int.ofNat 269, Int.ofNat 333, Int.negSucc 286, Int.ofNat 92, Int.ofNat 12, Int.negSucc 30, Int.ofNat 17,
    Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 29509698671, Int.ofNat 55284010674, Int.negSucc 44742081612, Int.ofNat 31529183161, Int.negSucc 24164166278, Int.ofNat 28653065219, Int.negSucc 40925400415, Int.ofNat 49394246932,
    Int.negSucc 46035324041, Int.ofNat 32853957824, Int.negSucc 17930147588, Int.ofNat 7398456467, Int.negSucc 2276788638, Int.ofNat 516106851, Int.negSucc 86627342, Int.ofNat 1264353,
    Int.ofNat 4001421, Int.ofNat 6313230, Int.negSucc 884989, Int.negSucc 6719599, Int.ofNat 14903375, Int.negSucc 6263488, Int.ofNat 9492567, Int.negSucc 6069066,
    Int.ofNat 5367441, Int.ofNat 326041, Int.negSucc 3516886, Int.ofNat 2540342, Int.negSucc 6429086, Int.ofNat 2685152, Int.negSucc 3063865, Int.negSucc 637205,
    Int.ofNat 978129, Int.negSucc 1193356, Int.ofNat 1559628, Int.ofNat 130772, Int.ofNat 181001, Int.ofNat 345535, Int.negSucc 93586, Int.ofNat 114795,
    Int.negSucc 7447, Int.ofNat 18999, Int.negSucc 2961, Int.negSucc 67724, Int.ofNat 66525, Int.ofNat 24610, Int.negSucc 70998, Int.ofNat 23542,
    Int.ofNat 31407, Int.negSucc 30492, Int.ofNat 474, Int.ofNat 14167, Int.negSucc 8017, Int.negSucc 1312, Int.ofNat 3804, Int.negSucc 1719,
    Int.negSucc 271, Int.ofNat 704, Int.negSucc 346, Int.ofNat 17, Int.ofNat 79, Int.negSucc 54, Int.ofNat 16, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p7 : List (List Int) := [
  [
    Int.ofNat 12987976131, Int.negSucc 26268654712, Int.ofNat 27757538072, Int.negSucc 31006322561, Int.ofNat 34380534148, Int.negSucc 34456701043, Int.ofNat 28987037878, Int.negSucc 19336268087,
    Int.ofNat 9463634270, Int.negSucc 2730507900, Int.negSucc 185855759, Int.ofNat 683354503, Int.negSucc 387431012, Int.ofNat 132958331, Int.negSucc 28541175, Int.ofNat 8172944,
    Int.ofNat 5109631, Int.ofNat 3745099, Int.negSucc 2389025, Int.ofNat 8451288, Int.negSucc 2125868, Int.ofNat 3546581, Int.negSucc 3328831, Int.ofNat 277751,
    Int.negSucc 1159005, Int.negSucc 3819735, Int.negSucc 672681, Int.negSucc 4008622, Int.ofNat 255203, Int.negSucc 1307810, Int.negSucc 400056, Int.ofNat 987668,
    Int.ofNat 22609, Int.ofNat 1189902, Int.ofNat 508127, Int.ofNat 219232, Int.ofNat 350414, Int.negSucc 28575, Int.ofNat 105785, Int.ofNat 14026,
    Int.negSucc 25704, Int.ofNat 25898, Int.negSucc 44578, Int.ofNat 24955, Int.ofNat 40172, Int.negSucc 57451, Int.ofNat 4361, Int.ofNat 38898,
    Int.negSucc 25907, Int.negSucc 7148, Int.ofNat 17535, Int.negSucc 6639, Int.negSucc 3903, Int.ofNat 4973, Int.negSucc 1413, Int.negSucc 945,
    Int.ofNat 1042, Int.negSucc 336, Int.negSucc 102, Int.ofNat 158, Int.negSucc 74, Int.ofNat 8, Int.ofNat 11, Int.negSucc 9,
    Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6096110274, Int.negSucc 11045532546, Int.ofNat 7662067427, Int.negSucc 3151917730, Int.ofNat 395899642, Int.negSucc 1886735528, Int.ofNat 6807475957, Int.negSucc 11344908609,
    Int.ofNat 12267285013, Int.negSucc 9547125285, Int.ofNat 5538746590, Int.negSucc 2405427855, Int.ofNat 775964729, Int.negSucc 185105964, Int.ofNat 32088502, Int.negSucc 1182251,
    Int.negSucc 1754235, Int.negSucc 2375701, Int.ofNat 1196805, Int.ofNat 1343213, Int.negSucc 3657071, Int.ofNat 1436855, Int.negSucc 1902216, Int.ofNat 1989680,
    Int.negSucc 1613813, Int.ofNat 481863, Int.ofNat 502342, Int.negSucc 68843, Int.ofNat 1239924, Int.negSucc 782612, Int.ofNat 881940, Int.negSucc 244677,
    Int.ofNat 55844, Int.ofNat 49566, Int.negSucc 343847, Int.ofNat 57756, Int.negSucc 133038, Int.negSucc 183, Int.ofNat 12073, Int.negSucc 51408,
    Int.ofNat 23244, Int.negSucc 11205, Int.negSucc 6914, Int.ofNat 38412, Int.negSucc 34348, Int.negSucc 11762, Int.ofNat 38203, Int.negSucc 16889,
    Int.negSucc 13770, Int.ofNat 18108, Int.negSucc 3802, Int.negSucc 6279, Int.ofNat 5393, Int.negSucc 691, Int.negSucc 1602, Int.ofNat 1209,
    Int.negSucc 215, Int.negSucc 236, Int.ofNat 208, Int.negSucc 67, Int.negSucc 9, Int.ofNat 21, Int.negSucc 11, Int.ofNat 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4160863354, Int.ofNat 8188405758, Int.negSucc 7845417781, Int.ofNat 7477376602, Int.negSucc 7269236537, Int.ofNat 7143301101, Int.negSucc 6692440181, Int.ofNat 5566712209,
    Int.negSucc 3890720572, Int.ofNat 2198778871, Int.negSucc 974700365, Int.ofNat 328432482, Int.negSucc 83440678, Int.ofNat 15085223, Int.negSucc 2853094, Int.negSucc 96099,
    Int.negSucc 2048689, Int.ofNat 68486, Int.ofNat 248600, Int.negSucc 2088412, Int.ofNat 1104713, Int.negSucc 1354479, Int.ofNat 1766292, Int.negSucc 1040225,
    Int.ofNat 1138445, Int.ofNat 317171, Int.ofNat 434449, Int.ofNat 860752, Int.negSucc 404582, Int.ofNat 684253, Int.negSucc 332186, Int.ofNat 47791,
    Int.negSucc 136969, Int.negSucc 276848, Int.negSucc 23404, Int.negSucc 116124, Int.negSucc 36551, Int.ofNat 6692, Int.negSucc 40829, Int.ofNat 4272,
    Int.ofNat 13902, Int.negSucc 20624, Int.ofNat 24391, Int.negSucc 10257, Int.negSucc 20433, Int.ofNat 29878, Int.negSucc 6259, Int.negSucc 17334,
    Int.ofNat 15832, Int.negSucc 505, Int.negSucc 7825, Int.ofNat 5171, Int.ofNat 138, Int.negSucc 2144, Int.ofNat 1285, Int.negSucc 68,
    Int.negSucc 367, Int.ofNat 251, Int.negSucc 57, Int.negSucc 28, Int.ofNat 32, Int.negSucc 14, Int.ofNat 2, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1622732426, Int.negSucc 3192730821, Int.ofNat 3038019653, Int.negSucc 2795569333, Int.ofNat 2471338310, Int.negSucc 2062419136, Int.ofNat 1572489335, Int.negSucc 1052650659,
    Int.ofNat 593094407, Int.negSucc 270191046, Int.ofNat 95796380, Int.negSucc 25350127, Int.ofNat 5430519, Int.negSucc 749579, Int.ofNat 925844, Int.negSucc 283150,
    Int.ofNat 924946, Int.ofNat 314477, Int.ofNat 214651, Int.ofNat 427649, Int.ofNat 24836, Int.ofNat 477529, Int.negSucc 475321, Int.ofNat 192547,
    Int.negSucc 474485, Int.negSucc 79137, Int.negSucc 357780, Int.negSucc 340075, Int.negSucc 77073, Int.negSucc 205757, Int.ofNat 66408, Int.negSucc 18469,
    Int.ofNat 86006, Int.ofNat 89841, Int.ofNat 87417, Int.ofNat 44318, Int.ofNat 42956, Int.ofNat 7460, Int.negSucc 5323, Int.ofNat 25089,
    Int.negSucc 16465, Int.ofNat 6701, Int.ofNat 6701, Int.negSucc 20443, Int.ofNat 17627, Int.ofNat 2942, Int.negSucc 17397, Int.ofNat 11481,
    Int.ofNat 2621, Int.negSucc 8329, Int.ofNat 4328, Int.ofNat 985, Int.negSucc 2494, Int.ofNat 1242, Int.ofNat 98, Int.negSucc 483,
    Int.ofNat 282, Int.negSucc 42, Int.negSucc 49, Int.ofNat 42, Int.negSucc 16, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 351380342, Int.ofNat 684965245, Int.negSucc 632772295, Int.ofNat 551695272, Int.negSucc 448756966, Int.ofNat 334559085, Int.negSucc 222082666, Int.ofNat 126883430,
    Int.negSucc 59815067, Int.ofNat 22291865, Int.negSucc 6296106, Int.ofNat 1286705, Int.negSucc 331196, Int.ofNat 83399, Int.negSucc 277526, Int.ofNat 68669,
    Int.negSucc 227290, Int.negSucc 24071, Int.negSucc 212231, Int.ofNat 6707, Int.negSucc 90506, Int.negSucc 61787, Int.ofNat 39913, Int.negSucc 30558,
    Int.ofNat 153554, Int.negSucc 13924, Int.ofNat 137300, Int.ofNat 38763, Int.ofNat 79390, Int.ofNat 44120, Int.negSucc 19328, Int.ofNat 20758,
    Int.negSucc 48308, Int.ofNat 323, Int.negSucc 33076, Int.negSucc 18913, Int.negSucc 145, Int.negSucc 21902, Int.ofNat 14819, Int.negSucc 5804,
    Int.negSucc 7084, Int.ofNat 13169, Int.negSucc 14009, Int.ofNat 5609, Int.ofNat 8562, Int.negSucc 14407, Int.ofNat 6263, Int.ofNat 4956,
    Int.negSucc 7773, Int.ofNat 3027, Int.ofNat 1732, Int.negSucc 2607, Int.ofNat 1076, Int.ofNat 272, Int.negSucc 569, Int.ofNat 294,
    Int.negSucc 22, Int.negSucc 69, Int.ofNat 52, Int.negSucc 17, Int.negSucc 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 51979133, Int.negSucc 100373109, Int.ofNat 90065379, Int.negSucc 74687846, Int.ofNat 56464376, Int.negSucc 38204795, Int.ofNat 22449912, Int.negSucc 11071416,
    Int.ofNat 4365759, Int.negSucc 1316442, Int.ofNat 295524, Int.negSucc 54885, Int.ofNat 39106, Int.negSucc 22496, Int.ofNat 50356, Int.negSucc 14438,
    Int.ofNat 51203, Int.negSucc 20924, Int.ofNat 56507, Int.negSucc 7734, Int.ofNat 18663, Int.ofNat 7130, Int.negSucc 9484, Int.ofNat 20165,
    Int.negSucc 37969, Int.ofNat 9634, Int.negSucc 29627, Int.negSucc 3182, Int.negSucc 6999, Int.negSucc 21538, Int.ofNat 13852, Int.negSucc 12034,
    Int.ofNat 11574, Int.ofNat 6240, Int.negSucc 7252, Int.ofNat 15786, Int.negSucc 8775, Int.ofNat 5296, Int.ofNat 5877, Int.negSucc 11813,
    Int.ofNat 11011, Int.negSucc 5195, Int.negSucc 2968, Int.ofNat 9959, Int.negSucc 9559, Int.ofNat 1446, Int.ofNat 6082, Int.negSucc 6349,
    Int.ofNat 1532, Int.ofNat 2262, Int.negSucc 2472, Int.ofNat 807, Int.ofNat 434, Int.negSucc 616, Int.ofNat 282, Int.ofNat 1,
    Int.negSucc 86, Int.ofNat 59, Int.negSucc 18, Int.negSucc 1, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5826549, Int.ofNat 11147278, Int.negSucc 9724237, Int.ofNat 7683532, Int.negSucc 5414970, Int.ofNat 3334853, Int.negSucc 1735819, Int.ofNat 735732,
    Int.negSucc 240473, Int.ofNat 59184, Int.negSucc 11876, Int.ofNat 2510, Int.negSucc 2023, Int.negSucc 1233, Int.negSucc 41, Int.negSucc 3586,
    Int.negSucc 764, Int.negSucc 3434, Int.ofNat 1798, Int.negSucc 6820, Int.ofNat 3076, Int.negSucc 3593, Int.ofNat 2250, Int.ofNat 179,
    Int.negSucc 2925, Int.ofNat 7694, Int.negSucc 5735, Int.ofNat 9113, Int.negSucc 6157, Int.ofNat 3742, Int.ofNat 2779, Int.negSucc 6494,
    Int.ofNat 9253, Int.negSucc 10750, Int.ofNat 5992, Int.negSucc 680, Int.negSucc 5446, Int.ofNat 9338, Int.negSucc 9508, Int.ofNat 4485,
    Int.ofNat 2027, Int.negSucc 6793, Int.ofNat 7964, Int.negSucc 4376, Int.negSucc 2013, Int.ofNat 5928, Int.negSucc 4414, Int.ofNat 132,
    Int.ofNat 2495, Int.negSucc 2122, Int.ofNat 479, Int.ofNat 563, Int.negSucc 617, Int.ofNat 249, Int.ofNat 28, Int.negSucc 99,
    Int.ofNat 62, Int.negSucc 17, Int.negSucc 3, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 518502, Int.negSucc 982236, Int.ofNat 831436, Int.negSucc 623339, Int.ofNat 405925, Int.negSucc 222887, Int.ofNat 97321, Int.negSucc 29342,
    Int.ofNat 1200, Int.ofNat 7290, Int.negSucc 9262, Int.ofNat 9795, Int.negSucc 9520, Int.ofNat 9129, Int.negSucc 7652, Int.ofNat 6157,
    Int.negSucc 3666, Int.ofNat 1752, Int.ofNat 1228, Int.negSucc 3938, Int.ofNat 6946, Int.negSucc 8605, Int.ofNat 9544, Int.negSucc 9625,
    Int.ofNat 7812, Int.negSucc 4809, Int.ofNat 741, Int.ofNat 2826, Int.negSucc 6667, Int.ofNat 8954, Int.negSucc 8875, Int.ofNat 6615,
    Int.negSucc 2864, Int.negSucc 1952, Int.ofNat 6249, Int.negSucc 7907, Int.ofNat 6988, Int.negSucc 3472, Int.negSucc 1566, Int.ofNat 5548,
    Int.negSucc 6451, Int.ofNat 4287, Int.negSucc 185, Int.negSucc 3704, Int.ofNat 4756, Int.negSucc 2391, Int.negSucc 934, Int.ofNat 2410,
    Int.negSucc 1625, Int.ofNat 145, Int.ofNat 641, Int.negSucc 575, Int.ofNat 197, Int.ofNat 55, Int.negSucc 107, Int.ofNat 63,
    Int.negSucc 15, Int.negSucc 5, Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc2_p8 : List (List Int) := [
  [
    Int.negSucc 35189, Int.ofNat 65641, Int.negSucc 52827, Int.ofNat 35899, Int.negSucc 19328, Int.ofNat 6715, Int.ofNat 822, Int.negSucc 3999,
    Int.ofNat 4756, Int.negSucc 4365, Int.ofNat 3660, Int.negSucc 2597, Int.ofNat 1416, Int.ofNat 63, Int.negSucc 1568, Int.ofNat 3179,
    Int.negSucc 4585, Int.ofNat 5809, Int.negSucc 6615, Int.ofNat 6808, Int.negSucc 6215, Int.ofNat 4751, Int.negSucc 2690, Int.ofNat 5,
    Int.ofNat 2816, Int.negSucc 5260, Int.ofNat 6713, Int.negSucc 6942, Int.ofNat 5739, Int.negSucc 3069, Int.negSucc 400, Int.ofNat 3650,
    Int.negSucc 5936, Int.ofNat 6517, Int.negSucc 4903, Int.ofNat 1764, Int.ofNat 1773, Int.negSucc 4560, Int.ofNat 5363, Int.negSucc 3752,
    Int.ofNat 694, Int.ofNat 2272, Int.negSucc 3779, Int.ofNat 3052, Int.negSucc 664, Int.negSucc 1537, Int.ofNat 2056, Int.negSucc 1069,
    Int.negSucc 143, Int.ofNat 660, Int.negSucc 495, Int.ofNat 135, Int.ofNat 79, Int.negSucc 109, Int.ofNat 59, Int.negSucc 12,
    Int.negSucc 6, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3721, Int.negSucc 7100, Int.ofNat 6389, Int.negSucc 5440, Int.ofNat 4751, Int.negSucc 4397, Int.ofNat 4478, Int.negSucc 4823,
    Int.ofNat 5251, Int.negSucc 5738, Int.ofNat 6045, Int.negSucc 6363, Int.ofNat 6290, Int.negSucc 6188, Int.ofNat 5502, Int.negSucc 4756,
    Int.ofNat 3351, Int.negSucc 1928, Int.negSucc 9, Int.ofNat 1822, Int.negSucc 3710, Int.ofNat 5170, Int.negSucc 6069, Int.ofNat 6295,
    Int.negSucc 5481, Int.ofNat 3985, Int.negSucc 1627, Int.negSucc 826, Int.ofNat 3279, Int.negSucc 4955, Int.ofNat 5514, Int.negSucc 4762,
    Int.ofNat 2829, Int.negSucc 216, Int.negSucc 2392, Int.ofNat 4031, Int.negSucc 4287, Int.ofNat 3012, Int.negSucc 692, Int.negSucc 1645,
    Int.ofNat 2960, Int.negSucc 2786, Int.ofNat 1339, Int.ofNat 525, Int.negSucc 1674, Int.ofNat 1531, Int.negSucc 544, Int.negSucc 350,
    Int.ofNat 619, Int.negSucc 391, Int.ofNat 70, Int.ofNat 96, Int.negSucc 105, Int.ofNat 52, Int.negSucc 8, Int.negSucc 8,
    Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2346, Int.ofNat 4646, Int.negSucc 4640, Int.ofNat 4563, Int.negSucc 4553, Int.ofNat 4478, Int.negSucc 4444, Int.ofNat 4294,
    Int.negSucc 4122, Int.ofNat 3776, Int.negSucc 3348, Int.ofNat 2710, Int.negSucc 1950, Int.ofNat 992, Int.ofNat 73, Int.negSucc 1232,
    Int.ofNat 2387, Int.negSucc 3418, Int.ofNat 4234, Int.negSucc 4641, Int.ofNat 4600, Int.negSucc 3956, Int.ofNat 2810, Int.negSucc 1185,
    Int.negSucc 644, Int.ofNat 2410, Int.negSucc 3759, Int.ofNat 4378, Int.negSucc 4113, Int.ofNat 2927, Int.negSucc 1097, Int.negSucc 937,
    Int.ofNat 2642, Int.negSucc 3539, Int.ofNat 3340, Int.negSucc 2138, Int.ofNat 366, Int.ofNat 1366, Int.negSucc 2406, Int.ofNat 2378,
    Int.negSucc 1404, Int.ofNat 15, Int.ofNat 1109, Int.negSucc 1448, Int.ofNat 956, Int.negSucc 118, Int.negSucc 458, Int.ofNat 529,
    Int.negSucc 278, Int.ofNat 12, Int.ofNat 105, Int.negSucc 96, Int.ofNat 43, Int.negSucc 4, Int.negSucc 9, Int.ofNat 8,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 598, Int.ofNat 1195, Int.negSucc 1318, Int.ofNat 1443, Int.negSucc 1669, Int.ofNat 1912, Int.negSucc 2212, Int.ofNat 2550,
    Int.negSucc 2870, Int.ofNat 3246, Int.negSucc 3495, Int.ofNat 3805, Int.negSucc 3851, Int.ofNat 3944, Int.negSucc 3643, Int.ofNat 3363,
    Int.negSucc 2621, Int.ofNat 1890, Int.negSucc 769, Int.negSucc 295, Int.ofNat 1494, Int.negSucc 2515, Int.ofNat 3277, Int.negSucc 3715,
    Int.ofNat 3554, Int.negSucc 3027, Int.ofNat 1884, Int.negSucc 588, Int.negSucc 899, Int.ofNat 2098, Int.negSucc 2856, Int.ofNat 2962,
    Int.negSucc 2352, Int.ofNat 1238, Int.ofNat 154, Int.negSucc 1339, Int.ofNat 2021, Int.negSucc 1963, Int.ofNat 1246, Int.negSucc 193,
    Int.negSucc 735, Int.ofNat 1179, Int.negSucc 1018, Int.ofNat 439, Int.ofNat 168, Int.negSucc 471, Int.ofNat 410, Int.negSucc 169,
    Int.negSucc 33, Int.ofNat 106, Int.negSucc 82, Int.ofNat 33, Int.negSucc 0, Int.negSucc 10, Int.ofNat 8, Int.negSucc 4,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1661, Int.negSucc 3304, Int.ofNat 3372, Int.negSucc 3398, Int.ofNat 3496, Int.negSucc 3539, Int.ofNat 3618, Int.negSucc 3623,
    Int.ofNat 3608, Int.negSucc 3494, Int.ofNat 3292, Int.negSucc 2969, Int.ofNat 2491, Int.negSucc 1899, Int.ofNat 1121, Int.negSucc 291,
    Int.negSucc 674, Int.ofNat 1554, Int.negSucc 2415, Int.ofNat 2998, Int.negSucc 3345, Int.ofNat 3264, Int.negSucc 2800, Int.ofNat 1951,
    Int.negSucc 808, Int.negSucc 402, Int.ofNat 1551, Int.negSucc 2319, Int.ofNat 2643, Int.negSucc 2370, Int.ofNat 1625, Int.negSucc 571,
    Int.negSucc 520, Int.ofNat 1350, Int.negSucc 1736, Int.ofNat 1579, Int.negSucc 993, Int.ofNat 185, Int.ofNat 543, Int.negSucc 945,
    Int.ofNat 919, Int.negSucc 548, Int.ofNat 54, Int.ofNat 312, Int.negSucc 412, Int.ofNat 282, Int.negSucc 77, Int.negSucc 62,
    Int.ofNat 98, Int.negSucc 66, Int.ofNat 23, Int.ofNat 3, Int.negSucc 10, Int.ofNat 7, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 103, Int.ofNat 208, Int.negSucc 150, Int.ofNat 88, Int.ofNat 21, Int.negSucc 152, Int.ofNat 309, Int.negSucc 511,
    Int.ofNat 702, Int.negSucc 963, Int.ofNat 1159, Int.negSucc 1442, Int.ofNat 1590, Int.negSucc 1825, Int.ofNat 1850, Int.negSucc 1938,
    Int.ofNat 1761, Int.negSucc 1605, Int.ofNat 1188, Int.negSucc 757, Int.ofNat 165, Int.ofNat 434, Int.negSucc 998, Int.ofNat 1504,
    Int.negSucc 1748, Int.ofNat 1848, Int.negSucc 1573, Int.ofNat 1142, Int.negSucc 454, Int.negSucc 244, Int.ofNat 882, Int.negSucc 1302,
    Int.ofNat 1385, Int.negSucc 1166, Int.ofNat 657, Int.negSucc 63, Int.negSucc 475, Int.ofNat 777, Int.negSucc 785, Int.ofNat 532,
    Int.negSucc 158, Int.negSucc 173, Int.ofNat 339, Int.negSucc 312, Int.ofNat 164, Int.negSucc 9, Int.negSucc 76, Int.ofNat 84,
    Int.negSucc 49, Int.ofNat 13, Int.ofNat 5, Int.negSucc 9, Int.ofNat 6, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1065, Int.ofNat 2115, Int.negSucc 2187, Int.ofNat 2229, Int.negSucc 2342, Int.ofNat 2424, Int.negSucc 2543, Int.ofNat 2631,
    Int.negSucc 2701, Int.ofNat 2736, Int.negSucc 2682, Int.ofNat 2592, Int.negSucc 2336, Int.ofNat 2053, Int.negSucc 1550, Int.ofNat 1057,
    Int.negSucc 353, Int.negSucc 267, Int.ofNat 996, Int.negSucc 1538, Int.ofNat 2007, Int.negSucc 2205, Int.ofNat 2156, Int.negSucc 1855,
    Int.ofNat 1270, Int.negSucc 607, Int.negSucc 176, Int.ofNat 780, Int.negSucc 1249, Int.ofNat 1385, Int.negSucc 1258, Int.ofNat 895,
    Int.negSucc 389, Int.negSucc 94, Int.ofNat 491, Int.negSucc 676, Int.ofNat 664, Int.negSucc 465, Int.ofNat 179, Int.ofNat 92,
    Int.negSucc 259, Int.ofNat 287, Int.negSucc 201, Int.ofNat 70, Int.ofNat 33, Int.negSucc 76, Int.ofNat 66, Int.negSucc 34,
    Int.ofNat 6, Int.ofNat 7, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 558, Int.negSucc 1112, Int.ofNat 1112, Int.negSucc 1099, Int.ofNat 1090, Int.negSucc 1058, Int.ofNat 1027, Int.negSucc 957,
    Int.ofNat 887, Int.negSucc 759, Int.ofNat 631, Int.negSucc 431, Int.ofNat 237, Int.ofNat 27, Int.negSucc 266, Int.ofNat 551,
    Int.negSucc 775, Int.ofNat 988, Int.negSucc 1098, Int.ofNat 1128, Int.negSucc 1031, Int.ofNat 812, Int.negSucc 500, Int.ofNat 99,
    Int.ofNat 287, Int.negSucc 649, Int.ofNat 866, Int.negSucc 940, Int.ofNat 819, Int.negSucc 553, Int.ofNat 198, Int.ofNat 161,
    Int.negSucc 430, Int.ofNat 563, Int.negSucc 531, Int.ofNat 376, Int.negSucc 153, Int.negSucc 58, Int.ofNat 201, Int.negSucc 245,
    Int.ofNat 198, Int.negSucc 102, Int.ofNat 6, Int.ofNat 53, Int.negSucc 67, Int.ofNat 48, Int.negSucc 20, Int.ofNat 0,
    Int.ofNat 7, Int.negSucc 7, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc2_p9 : List (List Int) := [
  [
    Int.ofNat 390, Int.negSucc 770, Int.ofNat 817, Int.negSucc 845, Int.ofNat 920, Int.negSucc 983, Int.ofNat 1070, Int.negSucc 1154,
    Int.ofNat 1227, Int.negSucc 1309, Int.ofNat 1329, Int.negSucc 1373, Int.ofNat 1298, Int.negSucc 1260, Int.ofNat 1058, Int.negSucc 908,
    Int.ofNat 582, Int.negSucc 329, Int.negSucc 56, Int.ofNat 345, Int.negSucc 662, Int.ofNat 869, Int.negSucc 980, Int.ofNat 998,
    Int.negSucc 843, Int.ofNat 660, Int.negSucc 332, Int.ofNat 65, Int.ofNat 232, Int.negSucc 410, Int.ofNat 510, Int.negSucc 505,
    Int.ofNat 399, Int.negSucc 259, Int.ofNat 76, Int.ofNat 67, Int.negSucc 174, Int.ofNat 207, Int.negSucc 179, Int.ofNat 109,
    Int.negSucc 29, Int.negSucc 30, Int.ofNat 56, Int.negSucc 52, Int.ofNat 31, Int.negSucc 10, Int.negSucc 3, Int.ofNat 7,
    Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 608, Int.ofNat 1205, Int.negSucc 1239, Int.ofNat 1249, Int.negSucc 1296, Int.ofNat 1318, Int.negSucc 1360, Int.ofNat 1375,
    Int.negSucc 1382, Int.ofNat 1362, Int.negSucc 1297, Int.ofNat 1208, Int.negSucc 1039, Int.ofNat 857, Int.negSucc 574, Int.ofNat 307,
    Int.ofNat 48, Int.negSucc 340, Int.ofNat 666, Int.negSucc 873, Int.ofNat 1030, Int.negSucc 1039, Int.ofNat 935, Int.negSucc 722,
    Int.ofNat 404, Int.negSucc 92, Int.negSucc 235, Int.ofNat 436, Int.negSucc 558, Int.ofNat 528, Int.negSucc 413, Int.ofNat 238,
    Int.negSucc 54, Int.negSucc 81, Int.ofNat 169, Int.negSucc 185, Int.ofNat 161, Int.negSucc 102, Int.ofNat 39, Int.ofNat 13,
    Int.negSucc 43, Int.ofNat 48, Int.negSucc 36, Int.ofNat 18, Int.negSucc 2, Int.negSucc 5, Int.ofNat 6, Int.negSucc 5,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 199, Int.negSucc 398, Int.ofNat 395, Int.negSucc 390, Int.ofNat 383, Int.negSucc 368, Int.ofNat 353, Int.negSucc 323,
    Int.ofNat 293, Int.negSucc 241, Int.ofNat 192, Int.negSucc 114, Int.ofNat 46, Int.ofNat 53, Int.negSucc 131, Int.ofNat 233,
    Int.negSucc 299, Int.ofNat 367, Int.negSucc 388, Int.ofNat 387, Int.negSucc 337, Int.ofNat 250, Int.negSucc 137, Int.negSucc 1,
    Int.ofNat 123, Int.negSucc 235, Int.ofNat 285, Int.negSucc 295, Int.ofNat 240, Int.negSucc 150, Int.ofNat 42, Int.ofNat 57,
    Int.negSucc 121, Int.ofNat 147, Int.negSucc 129, Int.ofNat 89, Int.negSucc 38, Int.negSucc 5, Int.ofNat 32, Int.negSucc 41,
    Int.ofNat 35, Int.negSucc 22, Int.ofNat 8, Int.ofNat 1, Int.negSucc 5, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 202, Int.negSucc 398, Int.ofNat 419, Int.negSucc 427, Int.ofNat 458, Int.negSucc 479, Int.ofNat 512, Int.negSucc 540,
    Int.ofNat 561, Int.negSucc 585, Int.ofNat 579, Int.negSucc 584, Int.ofNat 532, Int.negSucc 502, Int.ofNat 395, Int.negSucc 323,
    Int.ofNat 169, Int.negSucc 64, Int.negSucc 99, Int.ofNat 203, Int.negSucc 319, Int.ofNat 376, Int.negSucc 392, Int.ofNat 372,
    Int.negSucc 282, Int.ofNat 200, Int.negSucc 66, Int.negSucc 18, Int.ofNat 111, Int.negSucc 145, Int.ofNat 156, Int.negSucc 137,
    Int.ofNat 95, Int.negSucc 60, Int.ofNat 16, Int.ofNat 9, Int.negSucc 30, Int.ofNat 35, Int.negSucc 33, Int.ofNat 22,
    Int.negSucc 11, Int.ofNat 1, Int.ofNat 3, Int.negSucc 5, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 293, Int.ofNat 578, Int.negSucc 596, Int.ofNat 599, Int.negSucc 624, Int.ofNat 633, Int.negSucc 654, Int.ofNat 661,
    Int.negSucc 663, Int.ofNat 655, Int.negSucc 621, Int.ofNat 583, Int.negSucc 497, Int.ofNat 417, Int.negSucc 276, Int.ofNat 159,
    Int.ofNat 14, Int.negSucc 140, Int.ofNat 297, Int.negSucc 384, Int.ofNat 458, Int.negSucc 459, Int.ofNat 410, Int.negSucc 319,
    Int.ofNat 176, Int.negSucc 51, Int.negSucc 88, Int.ofNat 158, Int.negSucc 207, Int.ofNat 186, Int.negSucc 142, Int.ofNat 81,
    Int.negSucc 20, Int.negSucc 13, Int.ofNat 37, Int.negSucc 37, Int.ofNat 33, Int.negSucc 22, Int.ofNat 12, Int.negSucc 3,
    Int.negSucc 1, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 169, Int.negSucc 334, Int.ofNat 341, Int.negSucc 340, Int.ofNat 348, Int.negSucc 348, Int.ofNat 352, Int.negSucc 346,
    Int.ofNat 339, Int.negSucc 322, Int.ofNat 295, Int.negSucc 260, Int.ofNat 207, Int.negSucc 151, Int.ofNat 74, Int.negSucc 4,
    Int.negSucc 81, Int.ofNat 146, Int.negSucc 212, Int.ofNat 243, Int.negSucc 258, Int.ofNat 235, Int.negSucc 188, Int.ofNat 119,
    Int.negSucc 35, Int.negSucc 35, Int.ofNat 98, Int.negSucc 122, Int.ofNat 125, Int.negSucc 95, Int.ofNat 55, Int.negSucc 13,
    Int.negSucc 17, Int.ofNat 30, Int.negSucc 32, Int.ofNat 23, Int.negSucc 14, Int.ofNat 5, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 23, Int.ofNat 46, Int.negSucc 45, Int.ofNat 43, Int.negSucc 40, Int.ofNat 37, Int.negSucc 32, Int.ofNat 25,
    Int.negSucc 19, Int.ofNat 8, Int.negSucc 0, Int.negSucc 12, Int.ofNat 21, Int.negSucc 36, Int.ofNat 43, Int.negSucc 55,
    Int.ofNat 57, Int.negSucc 62, Int.ofNat 55, Int.negSucc 48, Int.ofNat 33, Int.negSucc 15, Int.negSucc 3, Int.ofNat 23,
    Int.negSucc 35, Int.ofNat 45, Int.negSucc 42, Int.ofNat 37, Int.negSucc 22, Int.ofNat 7, Int.ofNat 6, Int.negSucc 16,
    Int.ofNat 18, Int.negSucc 17, Int.ofNat 11, Int.negSucc 5, Int.ofNat 0, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 51, Int.ofNat 101, Int.negSucc 106, Int.ofNat 106, Int.negSucc 112, Int.ofNat 115, Int.negSucc 121, Int.ofNat 124,
    Int.negSucc 127, Int.ofNat 129, Int.negSucc 124, Int.ofNat 121, Int.negSucc 106, Int.ofNat 95, Int.negSucc 68, Int.ofNat 50,
    Int.negSucc 15, Int.negSucc 7, Int.ofNat 41, Int.negSucc 59, Int.ofNat 79, Int.negSucc 84, Int.ofNat 80, Int.negSucc 68,
    Int.ofNat 44, Int.negSucc 24, Int.negSucc 3, Int.ofNat 17, Int.negSucc 30, Int.ofNat 30, Int.negSucc 26, Int.ofNat 18,
    Int.negSucc 8, Int.ofNat 3, Int.ofNat 2, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_ccc2_M : List (List Int) := st_LL_ccc2_p0 ++ st_LL_ccc2_p1 ++ st_LL_ccc2_p2 ++ st_LL_ccc2_p3 ++ st_LL_ccc2_p4 ++ st_LL_ccc2_p5 ++ st_LL_ccc2_p6 ++ st_LL_ccc2_p7 ++ st_LL_ccc2_p8 ++ st_LL_ccc2_p9
def st_LL_ccc2 : List (List Int) × Nat := (st_LL_ccc2_M, 1783589027105230)
private theorem cert_LL_ccc2_s0 :
    bsCheckConv80Slice (bsPrepC2 true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 0 (st_LL_ccc2).1 1718661115462078 = true := by decide +kernel
private theorem cert_LL_ccc2_s1 :
    bsCheckConv80Slice (bsPrepC2 true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 16 (st_LL_ccc2).1 503943384176 = true := by decide +kernel
private theorem cert_LL_ccc2_s2 :
    bsCheckConv80Slice (bsPrepC2 true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 32 (st_LL_ccc2).1 4217620894 = true := by decide +kernel
private theorem cert_LL_ccc2_s3 :
    bsCheckConv80Slice (bsPrepC2 true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 48 (st_LL_ccc2).1 25711714 = true := by decide +kernel
private theorem cert_LL_ccc2_s4 :
    bsCheckConv80Slice (bsPrepC2 true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 64 (st_LL_ccc2).1 226334 = true := by decide +kernel
private theorem cert_LL_ccc2_sj :
    bsCheckConv80Join (bsPrepC2 true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_ccc2 1718661115462078 503943384176 4217620894 25711714 226334 = true := by decide +kernel

theorem cert_LL_ccc2 :
    bTube2DEq (fStageC2Chunk true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc2 = true :=
  cert_fStageC2Chunk_split5 true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs st_LL_ccc2
    1718661115462078 503943384176 4217620894 25711714 226334 cert_LL_ccc2_s0 cert_LL_ccc2_s1 cert_LL_ccc2_s2 cert_LL_ccc2_s3 cert_LL_ccc2_s4 cert_LL_ccc2_sj

end TruthMines.UnconditionalPrimeGaps

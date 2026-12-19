import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc4_p0 : List (List Int) := [
  [
    Int.negSucc 174878875821869, Int.ofNat 302281903731862, Int.negSucc 185981259818133, Int.ofNat 60121778476828, Int.ofNat 23555513965861, Int.negSucc 49512884735187, Int.ofNat 36254561354922, Int.negSucc 12923224247687,
    Int.negSucc 1939059025704, Int.ofNat 5530201569159, Int.negSucc 3406651687403, Int.ofNat 875703011492, Int.ofNat 223606671563, Int.negSucc 316849801691, Int.ofNat 156218307174, Int.negSucc 54873262928,
    Int.ofNat 20377599884, Int.negSucc 7841906908, Int.ofNat 1052658507, Int.ofNat 1484554319, Int.negSucc 1249161205, Int.ofNat 318428475, Int.ofNat 266681449, Int.negSucc 440021523,
    Int.ofNat 355712967, Int.negSucc 135126091, Int.negSucc 94378128, Int.ofNat 224192309, Int.negSucc 162181097, Int.negSucc 5770539, Int.ofNat 107763516, Int.negSucc 94984871,
    Int.ofNat 5188650, Int.ofNat 58100675, Int.negSucc 35478381, Int.negSucc 5951687, Int.ofNat 18265633, Int.negSucc 13094281, Int.negSucc 2148619, Int.ofNat 10699307,
    Int.negSucc 2533602, Int.negSucc 4414415, Int.ofNat 1886555, Int.ofNat 787090, Int.negSucc 705085, Int.ofNat 350406, Int.ofNat 164399, Int.negSucc 428532,
    Int.negSucc 48255, Int.ofNat 266825, Int.ofNat 60927, Int.negSucc 118939, Int.negSucc 69013, Int.ofNat 25428, Int.ofNat 41603, Int.ofNat 10189,
    Int.negSucc 5006, Int.negSucc 4703, Int.negSucc 6397, Int.negSucc 3657, Int.ofNat 523, Int.ofNat 1109, Int.ofNat 1181, Int.ofNat 766,
    Int.ofNat 129, Int.negSucc 24, Int.negSucc 82, Int.negSucc 62, Int.negSucc 27, Int.negSucc 13, Int.negSucc 3, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 307918203262141, Int.ofNat 555899817484360, Int.negSucc 403549808646681, Int.ofNat 223370361135018, Int.negSucc 77903981954969, Int.negSucc 3371456234787, Int.ofNat 28000495118140, Int.negSucc 22286522892553,
    Int.ofNat 9915604927083, Int.negSucc 2017971174890, Int.negSucc 559369934021, Int.ofNat 609950714709, Int.negSucc 230838949522, Int.ofNat 43885872707, Int.ofNat 7134978266, Int.negSucc 22909674295,
    Int.ofNat 24338269711, Int.negSucc 13910203711, Int.ofNat 2291033326, Int.ofNat 2880499237, Int.negSucc 2546913095, Int.ofNat 667400152, Int.ofNat 518896669, Int.negSucc 868584233,
    Int.ofNat 718408593, Int.negSucc 285510224, Int.negSucc 182122861, Int.ofNat 446868179, Int.negSucc 324878726, Int.negSucc 3885853, Int.ofNat 206637030, Int.negSucc 193177697,
    Int.ofNat 20735093, Int.ofNat 115289875, Int.negSucc 77821849, Int.negSucc 10376233, Int.ofNat 39881159, Int.negSucc 26848398, Int.negSucc 5680970, Int.ofNat 21381874,
    Int.negSucc 4513625, Int.negSucc 8605824, Int.ofNat 3536634, Int.ofNat 1377177, Int.negSucc 1302583, Int.ofNat 828022, Int.ofNat 277756, Int.negSucc 932349,
    Int.negSucc 68942, Int.ofNat 577631, Int.ofNat 102477, Int.negSucc 261777, Int.negSucc 122032, Int.ofNat 59722, Int.ofNat 72007, Int.ofNat 21248,
    Int.negSucc 5517, Int.negSucc 12717, Int.negSucc 12669, Int.negSucc 6037, Int.ofNat 207, Int.ofNat 2434, Int.ofNat 2485, Int.ofNat 1372,
    Int.ofNat 333, Int.negSucc 72, Int.negSucc 166, Int.negSucc 118, Int.negSucc 58, Int.negSucc 24, Int.negSucc 8, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 181732685744727, Int.ofNat 370201865050273, Int.negSucc 374313307419391, Int.ofNat 344219902661345, Int.negSucc 265685871252973, Int.ofNat 157834851447306, Int.negSucc 58628620600458, Int.negSucc 3334572283312,
    Int.ofNat 24522018283979, Int.negSucc 20464367474829, Int.ofNat 9504748394250, Int.negSucc 1862037836670, Int.negSucc 895316901638, Int.ofNat 989578487452, Int.negSucc 468434705091, Int.ofNat 125577540002,
    Int.negSucc 6520823093, Int.negSucc 10362230632, Int.ofNat 2733348861, Int.ofNat 2632858590, Int.negSucc 2642930978, Int.ofNat 773545363, Int.ofNat 468052131, Int.negSucc 849131270,
    Int.ofNat 735663379, Int.negSucc 320460557, Int.negSucc 160063328, Int.ofNat 442140329, Int.negSucc 332277206, Int.ofNat 13272334, Int.ofNat 192094001, Int.negSucc 198582381,
    Int.ofNat 38100703, Int.ofNat 111649453, Int.negSucc 87873443, Int.negSucc 6244803, Int.ofNat 43697308, Int.negSucc 28570313, Int.negSucc 6783811, Int.ofNat 21518140,
    Int.negSucc 4147672, Int.negSucc 8296570, Int.ofNat 3319454, Int.ofNat 1105073, Int.negSucc 1150219, Int.ofNat 990861, Int.ofNat 181917, Int.negSucc 1023019,
    Int.negSucc 11968, Int.ofNat 629557, Int.ofNat 66532, Int.negSucc 290115, Int.negSucc 97875, Int.ofNat 70105, Int.ofNat 57915, Int.ofNat 22687,
    Int.negSucc 796, Int.negSucc 16943, Int.negSucc 12177, Int.negSucc 4519, Int.negSucc 760, Int.ofNat 2760, Int.ofNat 2593, Int.ofNat 1171,
    Int.ofNat 413, Int.negSucc 107, Int.negSucc 167, Int.negSucc 110, Int.negSucc 61, Int.negSucc 21, Int.negSucc 8, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3735279557032, Int.ofNat 39945880452645, Int.negSucc 148155974577827, Int.ofNat 242252917539083, Int.negSucc 263529388441124, Int.ofNat 207278787284285, Int.negSucc 114618580221599, Int.ofNat 34373922926742,
    Int.ofNat 8698250273529, Int.negSucc 18551274859453, Int.ofNat 12409717580673, Int.negSucc 4510139430855, Int.ofNat 301210356394, Int.ofNat 723617813197, Int.negSucc 499960528618, Int.ofNat 174297657244,
    Int.negSucc 24797126257, Int.negSucc 7545604463, Int.ofNat 3324844738, Int.ofNat 2233060958, Int.negSucc 2721655347, Int.ofNat 964036468, Int.ofNat 367799135, Int.negSucc 831975713,
    Int.ofNat 759652532, Int.negSucc 363170869, Int.negSucc 121883930, Int.ofNat 432555824, Int.negSucc 351138915, Int.ofNat 34651925, Int.ofNat 184527612, Int.negSucc 203168093,
    Int.ofNat 47708895, Int.ofNat 106394684, Int.negSucc 90054860, Int.negSucc 1839431, Int.ofNat 41719757, Int.negSucc 29895451, Int.negSucc 4631962, Int.ofNat 21397006,
    Int.negSucc 5254772, Int.negSucc 8007036, Int.ofNat 3656113, Int.ofNat 974605, Int.negSucc 1172985, Int.ofNat 1014268, Int.ofNat 135028, Int.negSucc 1016270,
    Int.ofNat 26988, Int.ofNat 623990, Int.ofNat 46473, Int.negSucc 290215, Int.negSucc 91698, Int.ofNat 72516, Int.ofNat 58581, Int.ofNat 21080,
    Int.negSucc 2377, Int.negSucc 16656, Int.negSucc 11938, Int.negSucc 4450, Int.negSucc 485, Int.ofNat 2796, Int.ofNat 2545, Int.ofNat 1146,
    Int.ofNat 380, Int.negSucc 115, Int.negSucc 167, Int.negSucc 109, Int.negSucc 59, Int.negSucc 21, Int.negSucc 8, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 169788271668892, Int.negSucc 292875462334359, Int.ofNat 174317221899284, Int.negSucc 35922720887754, Int.negSucc 69126890721663, Int.ofNat 113194032131338, Int.negSucc 102250837255102, Int.ofNat 63605651632135,
    Int.negSucc 25330692021243, Int.ofNat 2196699873477, Int.ofNat 5543862263742, Int.negSucc 4819050175964, Int.ofNat 2123239992778, Int.negSucc 405490377466, Int.negSucc 120202445035, Int.ofNat 109846724067,
    Int.negSucc 25720545549, Int.negSucc 5790214791, Int.ofNat 4065063923, Int.ofNat 1640681275, Int.negSucc 2752052057, Int.ofNat 1224738308, Int.ofNat 205582388, Int.negSucc 802349066,
    Int.ofNat 789097325, Int.negSucc 416998758, Int.negSucc 65647853, Int.ofNat 413958868, Int.negSucc 378205168, Int.ofNat 64747345, Int.ofNat 177431652, Int.negSucc 208601961,
    Int.ofNat 55737377, Int.ofNat 99131401, Int.negSucc 88546430, Int.ofNat 3666992, Int.ofNat 36241576, Int.negSucc 31306771, Int.negSucc 324908, Int.ofNat 21146530,
    Int.negSucc 7350434, Int.negSucc 7708085, Int.ofNat 4345159, Int.ofNat 928359, Int.negSucc 1290777, Int.ofNat 942319, Int.ofNat 105005, Int.negSucc 939590,
    Int.ofNat 63150, Int.ofNat 576524, Int.ofNat 32413, Int.negSucc 269667, Int.negSucc 95932, Int.ofNat 68977, Int.ofNat 69156, Int.ofNat 17475,
    Int.negSucc 8601, Int.negSucc 13194, Int.negSucc 11755, Int.negSucc 5454, Int.ofNat 714, Int.ofNat 2632, Int.ofNat 2363, Int.ofNat 1256,
    Int.ofNat 255, Int.negSucc 104, Int.negSucc 165, Int.negSucc 112, Int.negSucc 52, Int.negSucc 21, Int.negSucc 7, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 231351691374487, Int.negSucc 445904427370883, Int.ofNat 391116344084032, Int.negSucc 294836821112038, Int.ofNat 171046407629097, Int.negSucc 52690640902203, Int.negSucc 26985156755984, Int.ofNat 55727620210257,
    Int.negSucc 46574713194898, Int.ofNat 23850153529796, Int.negSucc 5890401047560, Int.negSucc 1860732719350, Int.ofNat 2676897853366, Int.negSucc 1334688814568, Int.ofNat 327440412439, Int.negSucc 2615482396,
    Int.negSucc 16333814951, Int.negSucc 4180726421, Int.ofNat 4863054034, Int.ofNat 777452394, Int.negSucc 2698419272, Int.ofNat 1527038594, Int.negSucc 25815714, Int.negSucc 733026044,
    Int.ofNat 818391081, Int.negSucc 487812089, Int.ofNat 9046955, Int.ofNat 381342169, Int.negSucc 404861399, Int.ofNat 107832924, Int.ofNat 158908035, Int.negSucc 215657837,
    Int.ofNat 72448587, Int.ofNat 89048662, Int.negSucc 90406440, Int.ofNat 10913668, Int.ofNat 31432576, Int.negSucc 32854985, Int.ofNat 3982049, Int.ofNat 20488788,
    Int.negSucc 9460726, Int.negSucc 7079010, Int.ofNat 5004820, Int.ofNat 723957, Int.negSucc 1375179, Int.ofNat 930449, Int.ofNat 53320, Int.negSucc 887231,
    Int.ofNat 111799, Int.ofNat 543589, Int.ofNat 9978, Int.negSucc 259967, Int.negSucc 93530, Int.ofNat 71870, Int.ofNat 75019, Int.ofNat 12331,
    Int.negSucc 12674, Int.negSucc 10700, Int.negSucc 11830, Int.negSucc 5746, Int.ofNat 1678, Int.ofNat 2476, Int.ofNat 2250, Int.ofNat 1287,
    Int.ofNat 146, Int.negSucc 98, Int.negSucc 165, Int.negSucc 112, Int.negSucc 47, Int.negSucc 21, Int.negSucc 5, Int.negSucc 2,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 127498569741189, Int.negSucc 271067013269908, Int.ofNat 300127524496062, Int.negSucc 302174387554015, Int.ofNat 252083133652092, Int.negSucc 160770845214469, Int.ofNat 64987881945338, Int.ofNat 1251413302929,
    Int.negSucc 27291221680901, Int.ofNat 24804473721336, Int.negSucc 12571993214121, Int.ofNat 3063692208301, Int.ofNat 724618445236, Int.negSucc 1018066589569, Int.ofNat 426136426211, Int.negSucc 68256038099,
    Int.negSucc 7807461020, Int.negSucc 1701244895, Int.ofNat 5403551759, Int.negSucc 401174073, Int.negSucc 2483104097, Int.ofNat 1832775100, Int.negSucc 327416502, Int.negSucc 597548766,
    Int.ofNat 834565593, Int.negSucc 578986586, Int.ofNat 103851946, Int.ofNat 330771056, Int.negSucc 422605945, Int.ofNat 165305174, Int.ofNat 118236075, Int.negSucc 222765706,
    Int.ofNat 106655963, Int.ofNat 73942929, Int.negSucc 101732637, Int.ofNat 21294965, Int.ofNat 31049908, Int.negSucc 34969947, Int.ofNat 6213668, Int.ofNat 19312616,
    Int.negSucc 10556434, Int.negSucc 5863581, Int.ofNat 5172906, Int.ofNat 144008, Int.negSucc 1233544, Int.ofNat 1121400, Int.negSucc 100565, Int.negSucc 943829,
    Int.ofNat 213237, Int.ofNat 572311, Int.negSucc 48449, Int.negSucc 283676, Int.negSucc 62703, Int.ofNat 86849, Int.ofNat 62070, Int.ofNat 9104,
    Int.negSucc 9737, Int.negSucc 13416, Int.negSucc 11491, Int.negSucc 4097, Int.ofNat 1319, Int.ofNat 2660, Int.ofNat 2296, Int.ofNat 1074,
    Int.ofNat 150, Int.negSucc 126, Int.negSucc 167, Int.negSucc 103, Int.negSucc 46, Int.negSucc 19, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 47733997877513, Int.ofNat 70855318844931, Int.negSucc 8593374791049, Int.negSucc 62448466835105, Int.ofNat 111035420848385, Int.negSucc 119841231886407, Int.ofNat 93196709730870, Int.negSucc 51239986059748,
    Int.ofNat 15366351051512, Int.ofNat 3764486840387, Int.negSucc 8012993732166, Int.ofNat 5203314110148, Int.negSucc 1806308874223, Int.ofNat 164966140701, Int.ofNat 140155108304, Int.negSucc 48399137976,
    Int.negSucc 6582091530, Int.ofNat 1951184075, Int.ofNat 5033111993, Int.negSucc 1782746101, Int.negSucc 1953775013, Int.ofNat 2091784428, Int.negSucc 694181091, Int.negSucc 391439347,
    Int.ofNat 811619956, Int.negSucc 671213186, Int.ofNat 220672065, Int.ofNat 258214405, Int.negSucc 428634649, Int.ofNat 224707070, Int.ofNat 64500274, Int.negSucc 217999136,
    Int.ofNat 142815004, Int.ofNat 49112428, Int.negSucc 109856449, Int.ofNat 35210818, Int.ofNat 28054590, Int.negSucc 37262467, Int.ofNat 9405186, Int.ofNat 17609619,
    Int.negSucc 11748103, Int.negSucc 4328609, Int.ofNat 5224793, Int.negSucc 526976, Int.negSucc 991573, Int.ofNat 1311990, Int.negSucc 311665, Int.negSucc 984613,
    Int.ofNat 345499, Int.ofNat 590625, Int.negSucc 124427, Int.negSucc 302756, Int.negSucc 22301, Int.ofNat 99759, Int.ofNat 45409, Int.ofNat 7304,
    Int.negSucc 6530, Int.negSucc 17091, Int.negSucc 10554, Int.negSucc 2211, Int.ofNat 709, Int.ofNat 2971, Int.ofNat 2318, Int.ofNat 803,
    Int.ofNat 181, Int.negSucc 168, Int.negSucc 166, Int.negSucc 91, Int.negSucc 46, Int.negSucc 15, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p1 : List (List Int) := [
  [
    Int.negSucc 131508597763682, Int.ofNat 251939290448090, Int.negSucc 215640784447173, Int.ofNat 151992022385712, Int.negSucc 71672467462419, Int.negSucc 1484525969917, Int.ofNat 44863903216900, Int.negSucc 52408630244330,
    Int.ofNat 36350976457886, Int.negSucc 15408089229123, Int.ofNat 1796500860064, Int.ofNat 2710730090188, Int.negSucc 2236281035208, Int.ofNat 848223305221, Int.negSucc 137707926349, Int.negSucc 3486606082,
    Int.negSucc 7037881108, Int.ofNat 5323034129, Int.ofNat 3337231176, Int.negSucc 2927000364, Int.negSucc 1007794718, Int.ofNat 2185427484, Int.negSucc 1114201630, Int.negSucc 110170930,
    Int.ofNat 733253203, Int.negSucc 742160526, Int.ofNat 355262901, Int.ofNat 157294850, Int.negSucc 421636992, Int.ofNat 282771773, Int.ofNat 7019672, Int.negSucc 201339219,
    Int.ofNat 169546742, Int.ofNat 18262493, Int.negSucc 107394788, Int.ofNat 49132624, Int.ofNat 19033483, Int.negSucc 37966586, Int.ofNat 14892394, Int.ofNat 14914979,
    Int.negSucc 13571350, Int.negSucc 2535649, Int.ofNat 5407680, Int.negSucc 1125661, Int.negSucc 772958, Int.ofNat 1370979, Int.negSucc 517252, Int.negSucc 925265,
    Int.ofNat 474304, Int.ofNat 548730, Int.negSucc 194751, Int.negSucc 291219, Int.ofNat 9109, Int.ofNat 102118, Int.ofNat 37935, Int.ofNat 4870,
    Int.negSucc 8196, Int.negSucc 17610, Int.negSucc 9294, Int.negSucc 1548, Int.ofNat 935, Int.ofNat 3122, Int.ofNat 2161, Int.ofNat 672,
    Int.ofNat 138, Int.negSucc 192, Int.negSucc 159, Int.negSucc 84, Int.negSucc 43, Int.negSucc 12, Int.negSucc 5, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 93269590006431, Int.ofNat 191460219951383, Int.negSucc 196881416407836, Int.ofNat 183854332914052, Int.negSucc 142316403344908, Int.ofNat 81572321852503, Int.negSucc 23767816006999, Int.negSucc 12428420162946,
    Int.ofNat 23089431805009, Int.negSucc 17390786526024, Int.ofNat 7703633483100, Int.negSucc 1359004418338, Int.negSucc 708625137155, Int.ofNat 608469286547, Int.negSucc 181428374947, Int.ofNat 13031816535,
    Int.negSucc 2922310870, Int.ofNat 6495132214, Int.ofNat 741443767, Int.negSucc 3331075092, Int.ofNat 223597125, Int.ofNat 1957380091, Int.negSucc 1516586007, Int.ofNat 261364291,
    Int.ofNat 575635653, Int.negSucc 772291938, Int.ofNat 497586473, Int.ofNat 22148840, Int.negSucc 389294989, Int.ofNat 334520093, Int.negSucc 57295684, Int.negSucc 168511562,
    Int.ofNat 185279674, Int.negSucc 19764015, Int.negSucc 92879960, Int.ofNat 63005152, Int.ofNat 3579035, Int.negSucc 37060074, Int.ofNat 22607164, Int.ofNat 11386827,
    Int.negSucc 15935963, Int.negSucc 670843, Int.ofNat 5708361, Int.negSucc 1520786, Int.negSucc 604316, Int.ofNat 1224481, Int.negSucc 687296, Int.negSucc 728157,
    Int.ofNat 577854, Int.ofNat 428647, Int.negSucc 245552, Int.negSucc 242118, Int.ofNat 23566, Int.ofNat 93248, Int.ofNat 43078, Int.ofNat 114,
    Int.negSucc 15209, Int.negSucc 13759, Int.negSucc 8212, Int.negSucc 2247, Int.ofNat 2249, Int.ofNat 2951, Int.ofNat 1844, Int.ofNat 711,
    Int.negSucc 4, Int.negSucc 185, Int.negSucc 149, Int.negSucc 83, Int.negSucc 34, Int.negSucc 12, Int.negSucc 3, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6904610407287, Int.negSucc 2840735017979, Int.negSucc 25295253521150, Int.ofNat 57834394247660, Int.negSucc 79242220037248, Int.ofNat 79349813641291, Int.negSucc 59500515478516, Int.ofNat 31198463149135,
    Int.negSucc 7741863431330, Int.negSucc 4119351618018, Int.ofNat 6013319450585, Int.negSucc 3555335660488, Int.ofNat 1144543979594, Int.negSucc 117252232479, Int.negSucc 38248343985, Int.negSucc 917490297,
    Int.ofNat 4890114346, Int.ofNat 4468859193, Int.negSucc 1703889898, Int.negSucc 2710516978, Int.ofNat 1403198738, Int.ofNat 1313373495, Int.negSucc 1772072368, Int.ofNat 711153930,
    Int.ofNat 321214723, Int.negSucc 743167853, Int.ofNat 626111401, Int.negSucc 145583924, Int.negSucc 317888745, Int.ofNat 378425855, Int.negSucc 134053196, Int.negSucc 125639910,
    Int.ofNat 196859660, Int.negSucc 57360862, Int.negSucc 74648729, Int.ofNat 71975913, Int.negSucc 11702917, Int.negSucc 32200957, Int.ofNat 28817328, Int.ofNat 5883623,
    Int.negSucc 17235123, Int.ofNat 1929661, Int.ofNat 5593479, Int.negSucc 2132747, Int.negSucc 361114, Int.ofNat 1131956, Int.negSucc 832482, Int.negSucc 547313,
    Int.ofNat 653780, Int.ofNat 319737, Int.negSucc 286092, Int.negSucc 203803, Int.ofNat 40716, Int.ofNat 92240, Int.ofNat 41633, Int.negSucc 7317,
    Int.negSucc 18180, Int.negSucc 10687, Int.negSucc 7849, Int.negSucc 2013, Int.ofNat 3247, Int.ofNat 2666, Int.ofNat 1632, Int.ofNat 672,
    Int.negSucc 128, Int.negSucc 171, Int.negSucc 143, Int.negSucc 79, Int.negSucc 26, Int.negSucc 11, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 70684330182155, Int.negSucc 135703280635552, Int.ofNat 116100668821200, Int.negSucc 79796229769068, Int.ofNat 32530125943531, Int.ofNat 10676795776956, Int.negSucc 35105386490748, Int.ofNat 36882125359747,
    Int.negSucc 24276467381813, Int.ofNat 9665431736470, Int.negSucc 744590865136, Int.negSucc 1899994098452, Int.ofNat 1397927585638, Int.negSucc 489185197155, Int.ofNat 84825622080, Int.negSucc 14508700096,
    Int.ofNat 9474368097, Int.ofNat 332480168, Int.negSucc 2640741285, Int.negSucc 1294827747, Int.ofNat 2063374513, Int.ofNat 320551662, Int.negSucc 1709029315, Int.ofNat 1175860223,
    Int.negSucc 52355330, Int.negSucc 630059124, Int.ofNat 716202826, Int.negSucc 332971949, Int.negSucc 190711234, Int.ofNat 395039655, Int.negSucc 228454767, Int.negSucc 60570394,
    Int.ofNat 206722230, Int.negSucc 100921381, Int.negSucc 55451348, Int.ofNat 79735732, Int.negSucc 24246144, Int.negSucc 25529852, Int.ofNat 31729779, Int.negSucc 542181,
    Int.negSucc 16450809, Int.ofNat 4870279, Int.ofNat 4564789, Int.negSucc 2868654, Int.ofNat 179186, Int.ofNat 1100207, Int.negSucc 1051572, Int.negSucc 404893,
    Int.ofNat 750720, Int.ofNat 235529, Int.negSucc 344623, Int.negSucc 179063, Int.ofNat 78005, Int.ofNat 95063, Int.ofNat 24938, Int.negSucc 11895,
    Int.negSucc 15308, Int.negSucc 11618, Int.negSucc 7084, Int.negSucc 281, Int.ofNat 3107, Int.ofNat 2595, Int.ofNat 1551, Int.ofNat 441,
    Int.negSucc 150, Int.negSucc 178, Int.negSucc 137, Int.negSucc 66, Int.negSucc 23, Int.negSucc 9, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 52030063848920, Int.negSucc 106498789087207, Int.ofNat 109055230273860, Int.negSucc 101888650980046, Int.ofNat 79387610175244, Int.negSucc 46000203084501, Int.ofNat 13529697989846, Int.ofNat 7353553965057,
    Int.negSucc 13798547666863, Int.ofNat 10609351387604, Int.negSucc 4893366612058, Int.ofNat 1067091776252, Int.ofNat 236556831507, Int.negSucc 255903704829, Int.ofNat 72291222110, Int.negSucc 9605812184,
    Int.ofNat 7345744646, Int.negSucc 2976116529, Int.negSucc 1766877901, Int.ofNat 69058885, Int.ofNat 1972869931, Int.negSucc 700498086, Int.negSucc 1221403599, Int.ofNat 1485968468,
    Int.negSucc 526573603, Int.negSucc 388344158, Int.ofNat 733384750, Int.negSucc 513314097, Int.negSucc 15484518, Int.ofNat 358810267, Int.negSucc 310825997, Int.ofNat 29857938,
    Int.ofNat 191325483, Int.negSucc 143611831, Int.negSucc 24014887, Int.ofNat 80739564, Int.negSucc 38017554, Int.negSucc 14946621, Int.ofNat 32615279, Int.negSucc 8142815,
    Int.negSucc 14102001, Int.ofNat 7931586, Int.ofNat 2903803, Int.negSucc 3534463, Int.ofNat 861419, Int.ofNat 1022332, Int.negSucc 1266114, Int.negSucc 246012,
    Int.ofNat 830060, Int.ofNat 145784, Int.negSucc 400138, Int.negSucc 151133, Int.ofNat 122017, Int.ofNat 94914, Int.ofNat 1362, Int.negSucc 13609,
    Int.negSucc 10112, Int.negSucc 14486, Int.negSucc 5666, Int.ofNat 1963, Int.ofNat 2328, Int.ofNat 2694, Int.ofNat 1473, Int.ofNat 123,
    Int.negSucc 105, Int.negSucc 202, Int.negSucc 128, Int.negSucc 50, Int.negSucc 23, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6933530850086, Int.ofNat 8642715943720, Int.ofNat 5746286146977, Int.negSucc 24721292430273, Int.ofNat 40409194165453, Int.negSucc 45232541232947, Int.ofNat 37216839735987, Int.negSucc 21658502888570,
    Int.ofNat 6963026758467, Int.ofNat 1411349867130, Int.negSucc 3432677639952, Int.ofNat 2288760398319, Int.negSucc 862996376074, Int.ofNat 180241938907, Int.negSucc 22795258432, Int.ofNat 7539211556,
    Int.ofNat 1387612492, Int.negSucc 3910560770, Int.negSucc 56602386, Int.ofNat 754762302, Int.ofNat 1337303545, Int.negSucc 1403082925, Int.negSucc 405487534, Int.ofNat 1470139277,
    Int.negSucc 996737647, Int.negSucc 1526461, Int.ofNat 634927299, Int.negSucc 655158473, Int.ofNat 194124525, Int.ofNat 259286145, Int.negSucc 360291175, Int.ofNat 138453109,
    Int.ofNat 141973172, Int.negSucc 178906608, Int.ofNat 20925983, Int.ofNat 74034592, Int.negSucc 52861891, Int.negSucc 2211829, Int.ofNat 31574386, Int.negSucc 15084133,
    Int.negSucc 10411258, Int.ofNat 9983642, Int.ofNat 757288, Int.negSucc 3569507, Int.ofNat 1627135, Int.ofNat 637382, Int.negSucc 1460082, Int.ofNat 59649,
    Int.ofNat 884209, Int.negSucc 23767, Int.negSucc 439633, Int.negSucc 76681, Int.ofNat 153909, Int.ofNat 72764, Int.negSucc 11868, Int.negSucc 11071,
    Int.negSucc 10984, Int.negSucc 14728, Int.negSucc 3074, Int.ofNat 2553, Int.ofNat 2183, Int.ofNat 2752, Int.ofNat 1156, Int.negSucc 32,
    Int.negSucc 107, Int.negSucc 214, Int.negSucc 110, Int.negSucc 41, Int.negSucc 21, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 38872898817561, Int.ofNat 75452809348860, Int.negSucc 66452321184695, Int.ofNat 47725655309051, Int.negSucc 21343786506068, Int.negSucc 4264693818379, Int.ofNat 19828005886473, Int.negSucc 22062622487331,
    Int.ofNat 15210076137487, Int.negSucc 6566902389026, Int.ofNat 1008110657475, Int.ofNat 838829933137, Int.negSucc 724647245625, Int.ofNat 276260211611, Int.negSucc 62602479036, Int.ofNat 15347781720,
    Int.negSucc 3807376852, Int.negSucc 2526101622, Int.ofNat 1442885867, Int.ofNat 581291866, Int.ofNat 525618841, Int.negSucc 1576980068, Int.ofNat 508938215, Int.ofNat 1037954324,
    Int.negSucc 1298882940, Int.ofNat 490476827, Int.ofNat 378932612, Int.negSucc 707196753, Int.ofNat 406808762, Int.ofNat 90658040, Int.negSucc 344548470, Int.ofNat 246197552,
    Int.ofNat 46127235, Int.negSucc 189811084, Int.ofNat 81359990, Int.ofNat 51634425, Int.negSucc 69007716, Int.ofNat 14950757, Int.ofNat 29384495, Int.negSucc 21622414,
    Int.negSucc 6345746, Int.ofNat 10923869, Int.negSucc 1148940, Int.negSucc 2913173, Int.ofNat 2050573, Int.negSucc 64732, Int.negSucc 1409613, Int.ofNat 504908,
    Int.ofNat 797585, Int.negSucc 261394, Int.negSucc 403512, Int.ofNat 30519, Int.ofNat 146591, Int.ofNat 41608, Int.negSucc 7448, Int.negSucc 12501,
    Int.negSucc 16582, Int.negSucc 9756, Int.negSucc 1302, Int.ofNat 1688, Int.ofNat 3147, Int.ofNat 2391, Int.ofNat 712, Int.ofNat 13,
    Int.negSucc 204, Int.negSucc 191, Int.negSucc 88, Int.negSucc 39, Int.negSucc 13, Int.negSucc 3, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26398183214609, Int.ofNat 54433910562998, Int.negSucc 56936954684991, Int.ofNat 55053229188663, Int.negSucc 45112477068227, Int.ofNat 28402061984248, Int.negSucc 10656292479934, Int.negSucc 1958822531989,
    Int.ofNat 6899180902452, Int.negSucc 6031730873969, Int.ofNat 3135345146567, Int.negSucc 926833089325, Int.ofNat 43305792883, Int.ofNat 78660612359, Int.negSucc 28968561967, Int.ofNat 8390050142,
    Int.negSucc 5276752498, Int.ofNat 247238200, Int.ofNat 1716225900, Int.negSucc 165894817, Int.ofNat 7224578, Int.negSucc 1234256139, Int.ofNat 1176888111, Int.ofNat 268698785,
    Int.negSucc 1243575970, Int.ofNat 949064948, Int.negSucc 39839419, Int.negSucc 617337710, Int.ofNat 580449277, Int.negSucc 114729000, Int.negSucc 264350675, Int.ofNat 311243805,
    Int.negSucc 64526771, Int.negSucc 157778724, Int.ofNat 127804152, Int.ofNat 11154002, Int.negSucc 70359219, Int.ofNat 34889323, Int.ofNat 19651031, Int.negSucc 26868454,
    Int.ofNat 161391, Int.ofNat 10850477, Int.negSucc 3434890, Int.negSucc 1971014, Int.ofNat 2336576, Int.negSucc 737523, Int.negSucc 1198885, Int.ofNat 873307,
    Int.ofNat 615856, Int.negSucc 450561, Int.negSucc 325592, Int.ofNat 116747, Int.ofNat 128807, Int.ofNat 17585, Int.negSucc 5617, Int.negSucc 15611,
    Int.negSucc 18603, Int.negSucc 5088, Int.negSucc 499, Int.ofNat 1413, Int.ofNat 3902, Int.ofNat 1826, Int.ofNat 392, Int.ofNat 40,
    Int.negSucc 294, Int.negSucc 151, Int.negSucc 73, Int.negSucc 36, Int.negSucc 6, Int.negSucc 4, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc4_p2 : List (List Int) := [
  [
    Int.ofNat 10742827403093, Int.negSucc 18708030805769, Int.ofNat 10080831087871, Int.ofNat 3564427457357, Int.negSucc 17909865128210, Int.ofNat 26528362609085, Int.negSucc 25643194800041, Int.ofNat 17253484988333,
    Int.negSucc 7211835143245, Int.ofNat 447759661566, Int.ofNat 1904867166620, Int.negSucc 1601251014484, Int.ofNat 721269882564, Int.negSucc 203395569478, Int.ofNat 40624279752, Int.negSucc 6596988576,
    Int.negSucc 2515232362, Int.ofNat 2368937118, Int.ofNat 541622853, Int.negSucc 650731549, Int.negSucc 40462219, Int.negSucc 702436776, Int.ofNat 1384936474, Int.negSucc 558315395,
    Int.negSucc 775461262, Int.ofNat 1176813270, Int.negSucc 548072568, Int.negSucc 332404822, Int.ofNat 660023092, Int.negSucc 346249725, Int.negSucc 118510883, Int.ofNat 330196733,
    Int.negSucc 174750278, Int.negSucc 93492335, Int.ofNat 152418894, Int.negSucc 35938902, Int.negSucc 56577006, Int.ofNat 51083356, Int.ofNat 4139291, Int.negSucc 28256466,
    Int.ofNat 7829688, Int.ofNat 9048232, Int.negSucc 5562655, Int.negSucc 644759, Int.ofNat 2335846, Int.negSucc 1340165, Int.negSucc 806272, Int.ofNat 1118447,
    Int.ofNat 342255, Int.negSucc 561422, Int.negSucc 210445, Int.ofNat 166675, Int.ofNat 105625, Int.ofNat 5573, Int.negSucc 11516, Int.negSucc 19147,
    Int.negSucc 14441, Int.negSucc 3208, Int.negSucc 401, Int.ofNat 2575, Int.ofNat 3676, Int.ofNat 1306, Int.ofNat 296, Int.negSucc 90,
    Int.negSucc 294, Int.negSucc 120, Int.negSucc 66, Int.negSucc 26, Int.negSucc 4, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23183105618526, Int.negSucc 45805014820239, Int.ofNat 42566250667277, Int.negSucc 33926906176042, Int.ofNat 19758357920651, Int.negSucc 4068109569246, Int.negSucc 7460994162283, Int.ofNat 11611853369094,
    Int.negSucc 9552735565526, Int.ofNat 5116043391665, Int.negSucc 1591593346317, Int.ofNat 16310556566, Int.ofNat 253274254749, Int.negSucc 127905128947, Int.ofNat 34348252037, Int.negSucc 7945798091,
    Int.ofNat 319930402, Int.ofNat 2452498793, Int.negSucc 972678177, Int.negSucc 322620023, Int.ofNat 46639538, Int.negSucc 250478227, Int.ofNat 1160935873, Int.negSucc 1150961958,
    Int.negSucc 13427409, Int.ofNat 1009423359, Int.negSucc 964886256, Int.ofNat 131223364, Int.ofNat 551461724, Int.negSucc 532416815, Int.ofNat 94883516, Int.ofNat 264031187,
    Int.negSucc 259141831, Int.ofNat 8649230, Int.ofNat 138613710, Int.negSucc 84748515, Int.negSucc 22380507, Int.ofNat 59807161, Int.negSucc 17667486, Int.negSucc 24630601,
    Int.ofNat 16389950, Int.ofNat 5564205, Int.negSucc 7487586, Int.ofNat 780393, Int.ofNat 2166254, Int.negSucc 1660468, Int.negSucc 360875, Int.ofNat 1127722,
    Int.ofNat 65440, Int.negSucc 547604, Int.negSucc 108085, Int.ofNat 170904, Int.ofNat 100038, Int.negSucc 816, Int.negSucc 31173, Int.negSucc 15971,
    Int.negSucc 5540, Int.negSucc 6316, Int.ofNat 782, Int.ofNat 4694, Int.ofNat 2177, Int.ofNat 1182, Int.ofNat 284, Int.negSucc 358,
    Int.negSucc 183, Int.negSucc 121, Int.negSucc 57, Int.negSucc 12, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10277154670437, Int.negSucc 21759226926466, Int.ofNat 24448614349853, Int.negSucc 26272205303659, Int.ofNat 24759325651498, Int.negSucc 19061830810003, Int.ofNat 10837090308008, Int.negSucc 3238158197922,
    Int.negSucc 1297430727316, Int.ofNat 2493102754342, Int.negSucc 1780134886760, Int.ofNat 762654808909, Int.negSucc 187323047947, Int.ofNat 16478788359, Int.ofNat 2652973060, Int.negSucc 2030569123,
    Int.ofNat 1075572366, Int.ofNat 1344041741, Int.negSucc 1688425745, Int.ofNat 466025123, Int.negSucc 84308196, Int.ofNat 79424292, Int.ofNat 666821153, Int.negSucc 1301469033,
    Int.ofNat 749636348, Int.ofNat 439973220, Int.negSucc 1076015819, Int.ofNat 643344314, Int.ofNat 226696194, Int.negSucc 601478972, Int.ofNat 331998692, Int.ofNat 126871185,
    Int.negSucc 297607160, Int.ofNat 110795028, Int.ofNat 95856666, Int.negSucc 110201337, Int.ofNat 16139111, Int.ofNat 50397861, Int.negSucc 35038334, Int.negSucc 12236060,
    Int.ofNat 21002860, Int.negSucc 1088853, Int.negSucc 7591006, Int.ofNat 3093745, Int.ofNat 1442695, Int.negSucc 2176603, Int.ofNat 186341, Int.ofNat 1187154,
    Int.negSucc 221917, Int.negSucc 571903, Int.ofNat 10024, Int.ofNat 212612, Int.ofNat 69011, Int.negSucc 30868, Int.negSucc 29080, Int.negSucc 7769,
    Int.negSucc 7009, Int.negSucc 5517, Int.ofNat 3477, Int.ofNat 4215, Int.ofNat 1568, Int.ofNat 1126, Int.negSucc 13, Int.negSucc 401,
    Int.negSucc 122, Int.negSucc 122, Int.negSucc 38, Int.negSucc 6, Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 10057110507241, Int.ofNat 18636884456444, Int.negSucc 13552792020522, Int.ofNat 4451218144693, Int.ofNat 6411994919485, Int.negSucc 14481174075800, Int.ofNat 16284134956936, Int.negSucc 12249870370027,
    Int.ofNat 6011162610721, Int.negSucc 1215213067461, Int.negSucc 830533673075, Int.ofNat 953438560983, Int.negSucc 488630425813, Int.ofNat 154729407007, Int.negSucc 33373637375, Int.ofNat 5126016173,
    Int.ofNat 510890459, Int.ofNat 110132780, Int.negSucc 1505684315, Int.ofNat 1144365024, Int.negSucc 452412766, Int.ofNat 361287759, Int.ofNat 85056189, Int.negSucc 1000529453,
    Int.ofNat 1212603427, Int.negSucc 347654811, Int.negSucc 741847964, Int.ofNat 984289257, Int.negSucc 286338449, Int.negSucc 442522544, Int.ofNat 535117129, Int.negSucc 109361120,
    Int.negSucc 264421067, Int.ofNat 219594045, Int.ofNat 21736306, Int.negSucc 120397911, Int.ofNat 55244382, Int.ofNat 31560408, Int.negSucc 44878867, Int.ofNat 2771351,
    Int.ofNat 20032921, Int.negSucc 7600003, Int.negSucc 5137271, Int.ofNat 4802602, Int.negSucc 156193, Int.negSucc 2270025, Int.ofNat 985913, Int.ofNat 1028636,
    Int.negSucc 594088, Int.negSucc 497793, Int.ofNat 175191, Int.ofNat 213896, Int.ofNat 9270, Int.negSucc 45072, Int.negSucc 15454, Int.negSucc 6757,
    Int.negSucc 9539, Int.negSucc 1195, Int.ofNat 4593, Int.ofNat 2900, Int.ofNat 1764, Int.ofNat 749, Int.negSucc 332, Int.negSucc 271,
    Int.negSucc 143, Int.negSucc 97, Int.negSucc 18, Int.negSucc 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 17157620487661, Int.ofNat 34378144695021, Int.negSucc 33190874135398, Int.ofNat 28138344173857, Int.negSucc 18411841324010, Int.ofNat 6554079724660, Int.ofNat 3081792733839, Int.negSucc 7515734154662,
    Int.ofNat 7005140069135, Int.negSucc 4148144611822, Int.ofNat 1529041185473, Int.negSucc 200223056097, Int.negSucc 126851432122, Int.ofNat 85789006293, Int.negSucc 25488040652, Int.ofNat 5084060940,
    Int.ofNat 7569270, Int.negSucc 831746809, Int.negSucc 541455579, Int.ofNat 1288647476, Int.negSucc 885395349, Int.ofNat 627279095, Int.negSucc 442644146, Int.negSucc 358803540,
    Int.ofNat 1156236288, Int.negSucc 1009256162, Int.negSucc 27301005, Int.ofNat 901087390, Int.negSucc 755285793, Int.negSucc 28475565, Int.ofNat 534384879, Int.negSucc 366718629,
    Int.negSucc 100573921, Int.ofNat 268606754, Int.negSucc 87665480, Int.negSucc 86488287, Int.ofNat 88785734, Int.negSucc 3625169, Int.negSucc 44395972, Int.ofNat 20500234,
    Int.ofNat 13563834, Int.negSucc 13323508, Int.negSucc 954039, Int.ofNat 5646322, Int.negSucc 1971458, Int.negSucc 1918612, Int.ofNat 1666129, Int.ofNat 687244,
    Int.negSucc 872670, Int.negSucc 355888, Int.ofNat 312903, Int.ofNat 194276, Int.negSucc 55390, Int.negSucc 54635, Int.ofNat 6468, Int.negSucc 8289,
    Int.negSucc 14220, Int.ofNat 5548, Int.ofNat 4653, Int.ofNat 927, Int.ofNat 2545, Int.ofNat 106, Int.negSucc 572, Int.negSucc 55,
    Int.negSucc 216, Int.negSucc 47, Int.negSucc 8, Int.negSucc 12, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2055133156204, Int.negSucc 2877158119962, Int.negSucc 1175196766353, Int.ofNat 7867573072361, Int.negSucc 14770040943983, Int.ofNat 18089307105214, Int.negSucc 15810559324096, Int.ofNat 9572469108119,
    Int.negSucc 3147780814275, Int.negSucc 680692985250, Int.ofNat 1664004760840, Int.negSucc 1171637937334, Int.ofNat 505320574980, Int.negSucc 147178572084, Int.ofNat 31014888562, Int.negSucc 4982508642,
    Int.ofNat 783386988, Int.negSucc 1057169437, Int.ofNat 636977695, Int.ofNat 586550566, Int.negSucc 1014325620, Int.ofNat 859662888, Int.negSucc 793437180, Int.ofNat 341158567,
    Int.ofNat 601756364, Int.negSucc 1200215739, Int.ofNat 744279638, Int.ofNat 361101170, Int.negSucc 918279533, Int.ofNat 480521031, Int.ofNat 278333832, Int.negSucc 520676250,
    Int.ofNat 144273656, Int.ofNat 223322609, Int.negSucc 186418162, Int.negSucc 18700148, Int.ofNat 97642307, Int.negSucc 39149521, Int.negSucc 29460439, Int.ofNat 31121037,
    Int.ofNat 1701427, Int.negSucc 13883434, Int.ofNat 4518931, Int.ofNat 3991943, Int.negSucc 3849717, Int.negSucc 541991, Int.ofNat 2227347, Int.negSucc 81978,
    Int.negSucc 1081617, Int.negSucc 4136, Int.ofNat 424721, Int.ofNat 61747, Int.negSucc 102294, Int.negSucc 13622, Int.ofNat 7493, Int.negSucc 20383,
    Int.negSucc 4477, Int.ofNat 7997, Int.ofNat 1506, Int.ofNat 2048, Int.ofNat 2112, Int.negSucc 628, Int.negSucc 338, Int.negSucc 79,
    Int.negSucc 209, Int.negSucc 4, Int.negSucc 12, Int.negSucc 9, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6998126177052, Int.negSucc 13720247683823, Int.ofNat 12467490256737, Int.negSucc 9465362463588, Int.ofNat 4656239851556, Int.ofNat 704092420677, Int.negSucc 4652739371056, Int.ofNat 5919879585416,
    Int.negSucc 4811515079977, Int.ofNat 2753719119222, Int.negSucc 1073640682145, Int.ofNat 233397413082, Int.ofNat 6603861118, Int.negSucc 22487553971, Int.ofNat 8558671382, Int.negSucc 2781673140,
    Int.ofNat 985104865, Int.negSucc 977490151, Int.ofNat 1238202727, Int.negSucc 506353648, Int.negSucc 446946462, Int.ofNat 817557432, Int.negSucc 968275230, Int.ofNat 878435746,
    Int.negSucc 186597125, Int.negSucc 800100500, Int.ofNat 1170439532, Int.negSucc 447955453, Int.negSucc 580915479, Int.ofNat 840382853, Int.negSucc 225016602, Int.negSucc 439346805,
    Int.ofNat 415331331, Int.ofNat 44872173, Int.negSucc 248174033, Int.ofNat 88112916, Int.ofNat 81588532, Int.negSucc 75088115, Int.negSucc 7958948, Int.ofNat 35496911,
    Int.negSucc 8807320, Int.negSucc 10478717, Int.ofNat 7378997, Int.ofNat 735459, Int.negSucc 3877598, Int.ofNat 1349548, Int.ofNat 1774606, Int.negSucc 1015129,
    Int.negSucc 792824, Int.ofNat 409621, Int.ofNat 307536, Int.negSucc 84935, Int.negSucc 54158, Int.ofNat 12433, Int.negSucc 21289, Int.negSucc 12773,
    Int.ofNat 7983, Int.ofNat 1111, Int.ofNat 1816, Int.ofNat 4082, Int.negSucc 126, Int.negSucc 496, Int.negSucc 24, Int.negSucc 337,
    Int.negSucc 49, Int.negSucc 11, Int.negSucc 21, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9609604112229, Int.negSucc 19250417891449, Int.ofNat 18510608046602, Int.negSucc 15514228410819, Int.ofNat 10021366842166, Int.negSucc 3715419414542, Int.negSucc 1027392385433, Int.ofNat 2940443044680,
    Int.negSucc 2523785814013, Int.ofNat 1226973229431, Int.negSucc 218014734474, Int.negSucc 168068335461, Int.ofNat 164353632982, Int.negSucc 71838479610, Int.ofNat 18912865923, Int.negSucc 3763773749,
    Int.ofNat 894783865, Int.negSucc 637438180, Int.ofNat 1203901868, Int.negSucc 1239250470, Int.ofNat 497395447, Int.ofNat 208395364, Int.negSucc 717529843, Int.ofNat 1066097157,
    Int.negSucc 893235795, Int.ofNat 38953965, Int.ofNat 931380001, Int.negSucc 1034303950, Int.ofNat 173186864, Int.ofNat 677961811, Int.negSucc 675495261, Int.negSucc 13090034,
    Int.ofNat 462403136, Int.negSucc 239502232, Int.negSucc 144175065, Int.ofNat 190705089, Int.negSucc 8273346, Int.negSucc 89433799, Int.ofNat 35748852, Int.ofNat 27995667,
    Int.negSucc 23189268, Int.negSucc 3746781, Int.ofNat 9884041, Int.negSucc 2419761, Int.negSucc 3232935, Int.ofNat 2493814, Int.ofNat 942521, Int.negSucc 1400708,
    Int.negSucc 352818, Int.ofNat 543628, Int.ofNat 164428, Int.negSucc 117090, Int.negSucc 34128, Int.ofNat 4350, Int.negSucc 17821, Int.negSucc 4099,
    Int.ofNat 5688, Int.ofNat 892, Int.ofNat 3487, Int.ofNat 2635, Int.negSucc 775, Int.negSucc 194, Int.negSucc 169, Int.negSucc 288,
    Int.ofNat 21, Int.negSucc 33, Int.negSucc 6, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc4_p3 : List (List Int) := [
  [
    Int.negSucc 2426458822571, Int.ofNat 3842989011705, Int.negSucc 457287202720, Int.negSucc 5233041009078, Int.ofNat 11152238852910, Int.negSucc 14015351989827, Int.ofNat 12123056245050, Int.negSucc 6957565317666,
    Int.ofNat 1767057215915, Int.ofNat 1155712973682, Int.negSucc 1712396617588, Int.ofNat 1121890030047, Int.negSucc 473637106282, Int.ofNat 137439681804, Int.negSucc 28766693580, Int.ofNat 4536481393,
    Int.negSucc 338284015, Int.negSucc 67197796, Int.ofNat 542291403, Int.negSucc 1222069453, Int.ofNat 1151326907, Int.negSucc 582398224, Int.negSucc 28688945, Int.ofNat 676450619,
    Int.negSucc 1103079613, Int.ofNat 847041617, Int.ofNat 144453662, Int.negSucc 996575956, Int.ofNat 827544743, Int.ofNat 89008656, Int.negSucc 711947922, Int.ofNat 433603366,
    Int.ofNat 214916045, Int.negSucc 378183685, Int.ofNat 60516631, Int.ofNat 171657273, Int.negSucc 101991245, Int.negSucc 43950763, Int.ofNat 62960610, Int.negSucc 741796,
    Int.negSucc 26101543, Int.ofNat 8440694, Int.ofNat 7422460, Int.negSucc 6286107, Int.negSucc 952872, Int.ofNat 3422833, Int.negSucc 337599, Int.negSucc 1598736,
    Int.ofNat 212586, Int.ofNat 619405, Int.negSucc 27525, Int.negSucc 153094, Int.ofNat 9006, Int.ofNat 6719, Int.negSucc 24003, Int.ofNat 2317,
    Int.ofNat 6905, Int.negSucc 176, Int.ofNat 3911, Int.ofNat 1667, Int.negSucc 1182, Int.negSucc 48, Int.negSucc 213, Int.negSucc 216,
    Int.ofNat 43, Int.negSucc 34, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12180368279845, Int.ofNat 24220330840672, Int.negSucc 22672856710439, Int.ofNat 17714826340061, Int.negSucc 9127687421041, Int.negSucc 434352588965, Int.ofNat 7179357345090, Int.negSucc 9053614745284,
    Int.ofNat 6994846561505, Int.negSucc 3644342765732, Int.ofNat 1137278918431, Int.negSucc 39141835526, Int.negSucc 161339879987, Int.ofNat 88759763011, Int.negSucc 26754636776, Int.ofNat 6402100372,
    Int.negSucc 1590430211, Int.ofNat 557543026, Int.negSucc 310399696, Int.negSucc 458075925, Int.ofNat 1134322858, Int.negSucc 1114886270, Int.ofNat 706745429, Int.negSucc 78640383,
    Int.negSucc 682495707, Int.ofNat 1163972635, Int.negSucc 769752138, Int.negSucc 323526329, Int.ofNat 1029538954, Int.negSucc 648241002, Int.negSucc 312359197, Int.ofNat 705027863,
    Int.negSucc 204055228, Int.negSucc 335944793, Int.ofNat 270563363, Int.ofNat 67862028, Int.negSucc 161446038, Int.ofNat 21720970, Int.ofNat 65760557, Int.negSucc 27071977,
    Int.negSucc 18382271, Int.ofNat 15034363, Int.ofNat 1669546, Int.negSucc 6307924, Int.ofNat 1986166, Int.ofNat 2321129, Int.negSucc 1639260, Int.negSucc 839614,
    Int.ofNat 727867, Int.ofNat 276129, Int.negSucc 174727, Int.negSucc 25059, Int.ofNat 4163, Int.negSucc 37792, Int.ofNat 9218, Int.ofNat 8936,
    Int.negSucc 8491, Int.ofNat 7309, Int.ofNat 4814, Int.negSucc 2688, Int.ofNat 524, Int.negSucc 125, Int.negSucc 604, Int.ofNat 160,
    Int.negSucc 70, Int.negSucc 14, Int.ofNat 15, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2864264592227, Int.negSucc 4821753012191, Int.ofNat 1489569451490, Int.ofNat 4641421735930, Int.negSucc 11545382196946, Int.ofNat 15439852350092, Int.negSucc 14023755960864, Int.ofNat 8602320393486,
    Int.negSucc 2743926631925, Int.negSucc 802391931666, Int.ofNat 1700849162368, Int.negSucc 1202115818237, Int.ofNat 532893033278, Int.negSucc 161370521266, Int.ofNat 33866629973, Int.negSucc 3971388183,
    Int.negSucc 1040692999, Int.ofNat 1192493659, Int.negSucc 993223644, Int.ofNat 609214745, Int.ofNat 251738797, Int.negSucc 955456150, Int.ofNat 1141872613, Int.negSucc 865155211,
    Int.ofNat 212037409, Int.ofNat 680947244, Int.negSucc 1196364035, Int.ofNat 703758860, Int.ofNat 404421459, Int.negSucc 1011852985, Int.ofNat 497355139, Int.ofNat 438313475,
    Int.negSucc 619397826, Int.ofNat 39270170, Int.ofNat 351959534, Int.negSucc 164232796, Int.negSucc 125971772, Int.ofNat 119106950, Int.ofNat 26650617, Int.negSucc 57155678,
    Int.ofNat 1523378, Int.ofNat 21050841, Int.negSucc 5408854, Int.negSucc 6041385, Int.ofNat 3791217, Int.ofNat 1315891, Int.negSucc 1900755, Int.negSucc 282855,
    Int.ofNat 692663, Int.ofNat 135072, Int.negSucc 118785, Int.negSucc 63543, Int.negSucc 28999, Int.ofNat 18269, Int.ofNat 10337, Int.negSucc 15631,
    Int.ofNat 4974, Int.ofNat 10594, Int.negSucc 2678, Int.negSucc 719, Int.ofNat 1090, Int.negSucc 1097, Int.negSucc 87, Int.ofNat 164,
    Int.negSucc 150, Int.ofNat 45, Int.negSucc 1, Int.negSucc 9, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2567779033702, Int.negSucc 5276094854487, Int.ofNat 5604742211574, Int.negSucc 5698227830495, Int.ofNat 4830005175170, Int.negSucc 2630605420870, Int.negSucc 258416144527, Int.ofNat 2513032386647,
    Int.negSucc 3232003949491, Int.ofNat 2601057145401, Int.negSucc 1490933200645, Int.ofNat 622744897004, Int.negSucc 187616662701, Int.ofNat 39453599045, Int.negSucc 4902649160, Int.negSucc 150387593,
    Int.negSucc 232951812, Int.ofNat 839305636, Int.negSucc 1116253929, Int.ofNat 1241458504, Int.negSucc 870825640, Int.ofNat 80901676, Int.ofNat 691103448, Int.negSucc 1082881354,
    Int.ofNat 987435654, Int.negSucc 339728286, Int.negSucc 634691625, Int.ofNat 1117667325, Int.negSucc 607909993, Int.negSucc 414391946, Int.ofNat 883404159, Int.negSucc 325949568,
    Int.negSucc 435561457, Int.ofNat 457357929, Int.ofNat 46791841, Int.negSucc 284298222, Int.ofNat 78554841, Int.ofNat 121249900, Int.negSucc 69458632, Int.negSucc 39284689,
    Int.ofNat 37566314, Int.ofNat 9031039, Int.negSucc 16655851, Int.negSucc 481564, Int.ofNat 6742175, Int.negSucc 836924, Int.negSucc 2638870, Int.ofNat 424494,
    Int.ofNat 988265, Int.negSucc 29891, Int.negSucc 312359, Int.negSucc 51264, Int.ofNat 84840, Int.ofNat 9098, Int.negSucc 39573, Int.ofNat 7486,
    Int.ofNat 18416, Int.negSucc 4980, Int.negSucc 1010, Int.ofNat 2806, Int.negSucc 1899, Int.negSucc 332, Int.ofNat 403, Int.negSucc 289,
    Int.ofNat 62, Int.ofNat 13, Int.negSucc 22, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4290530851705, Int.negSucc 8399421724170, Int.ofNat 7480576099469, Int.negSucc 5325711270732, Int.ofNat 2317344134826, Int.ofNat 285977990848, Int.negSucc 1422228713272, Int.ofNat 1102230163151,
    Int.negSucc 193338882176, Int.negSucc 458417897983, Int.ofNat 589312657966, Int.negSucc 406175153924, Int.ofNat 188738346869, Int.negSucc 61773839622, Int.ofNat 14898927725, Int.negSucc 3398736296,
    Int.ofNat 1062882918, Int.negSucc 275921266, Int.negSucc 277778388, Int.ofNat 898690520, Int.negSucc 1226691746, Int.ofNat 1012025221, Int.negSucc 352635427, Int.negSucc 428601622,
    Int.ofNat 980054634, Int.negSucc 1020734044, Int.ofNat 339400372, Int.ofNat 617175301, Int.negSucc 981365487, Int.ofNat 417903137, Int.ofNat 463983066, Int.negSucc 676157075,
    Int.ofNat 106153812, Int.ofNat 382945851, Int.negSucc 256500159, Int.negSucc 105376456, Int.ofNat 178588749, Int.negSucc 5069494, Int.negSucc 84473735, Int.ofNat 22936352,
    Int.ofNat 32293015, Int.negSucc 16495421, Int.negSucc 10814120, Int.ofNat 9107178, Int.ofNat 3391883, Int.negSucc 4389897, Int.negSucc 1152619, Int.ofNat 1800905,
    Int.ofNat 467781, Int.negSucc 578331, Int.negSucc 159843, Int.ofNat 150959, Int.ofNat 21015, Int.negSucc 53500, Int.ofNat 2149, Int.ofNat 20209,
    Int.negSucc 905, Int.negSucc 2063, Int.ofNat 2805, Int.negSucc 831, Int.negSucc 1201, Int.ofNat 402, Int.negSucc 106, Int.negSucc 103,
    Int.ofNat 77, Int.negSucc 30, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2837934622852, Int.negSucc 6101268902481, Int.ofNat 7187461161199, Int.negSucc 8268366524320, Int.ofNat 8306205848787, Int.negSucc 6604003443668, Int.ofNat 3561706744175, Int.negSucc 518382930718,
    Int.negSucc 1299817052799, Int.ofNat 1645896705354, Int.negSucc 1140580309015, Int.ofNat 531023414095, Int.negSucc 169160793347, Int.ofNat 35554847494, Int.negSucc 4122131643, Int.negSucc 933023001,
    Int.ofNat 1426259918, Int.negSucc 1091545002, Int.ofNat 766778689, Int.negSucc 173703466, Int.negSucc 631493338, Int.ofNat 1147728357, Int.negSucc 1120150751, Int.ofNat 575620421,
    Int.ofNat 240667454, Int.negSucc 984880025, Int.ofNat 1081636198, Int.negSucc 294390283, Int.negSucc 704106564, Int.ofNat 939021956, Int.negSucc 202213307, Int.negSucc 577087122,
    Int.ofNat 501275069, Int.ofNat 97428092, Int.negSucc 341511573, Int.ofNat 88767743, Int.ofNat 142389690, Int.negSucc 86807572, Int.negSucc 40742712, Int.ofNat 47176380,
    Int.ofNat 6515399, Int.negSucc 21095962, Int.ofNat 1611995, Int.ofNat 8959173, Int.negSucc 2193804, Int.negSucc 3737019, Int.ofNat 1209938, Int.ofNat 1432242,
    Int.negSucc 412992, Int.negSucc 418955, Int.ofNat 99043, Int.ofNat 68511, Int.negSucc 30157, Int.negSucc 11422, Int.ofNat 4883, Int.ofNat 8537,
    Int.ofNat 3079, Int.negSucc 2026, Int.ofNat 618, Int.negSucc 160, Int.negSucc 972, Int.ofNat 275, Int.negSucc 6, Int.negSucc 105,
    Int.ofNat 65, Int.negSucc 21, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11582330963342, Int.ofNat 22501322659535, Int.negSucc 19186023494645, Int.ofNat 11353022996678, Int.negSucc 189731168009, Int.negSucc 9693196093359, Int.ofNat 13869402177360, Int.negSucc 11728005473182,
    Int.ofNat 6422406426847, Int.negSucc 1754148676935, Int.negSucc 525430213713, Int.ofNat 880949131946, Int.negSucc 516023426605, Int.ofNat 185920582123, Int.negSucc 45090237559, Int.ofNat 7508224569,
    Int.negSucc 7263749, Int.negSucc 1132866940, Int.ofNat 1220967186, Int.negSucc 1225096821, Int.ofNat 705882602, Int.ofNat 223667029, Int.negSucc 1008075389, Int.ofNat 1267569516,
    Int.negSucc 936297937, Int.ofNat 27463446, Int.ofNat 1007969108, Int.negSucc 1260307559, Int.ofNat 387605463, Int.ofNat 793709911, Int.negSucc 1002292248, Int.ofNat 90404469,
    Int.ofNat 665502514, Int.negSucc 411508734, Int.negSucc 213568653, Int.ofNat 313006415, Int.ofNat 7272646, Int.negSucc 152600013, Int.ofNat 31408621, Int.ofNat 59132385,
    Int.negSucc 22480318, Int.negSucc 20624021, Int.ofNat 11762661, Int.ofNat 7035767, Int.negSucc 5546991, Int.negSucc 2518423, Int.ofNat 2269170, Int.ofNat 993789,
    Int.negSucc 701255, Int.negSucc 390804, Int.ofNat 153110, Int.ofNat 141988, Int.negSucc 54104, Int.negSucc 60724, Int.ofNat 38720, Int.ofNat 20595,
    Int.negSucc 18939, Int.ofNat 3096, Int.ofNat 4907, Int.negSucc 4696, Int.ofNat 639, Int.ofNat 725, Int.negSucc 664, Int.ofNat 232,
    Int.negSucc 7, Int.negSucc 39, Int.ofNat 25, Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1507186289009, Int.ofNat 4044480393951, Int.negSucc 7413114102016, Int.ofNat 12704394747302, Int.negSucc 17273975992833, Int.ofNat 17613489424427, Int.negSucc 12681639869535, Int.ofNat 5177316344255,
    Int.ofNat 858792168567, Int.negSucc 3335860187134, Int.ofNat 2969424538980, Int.negSucc 1644204920936, Int.ofNat 629093047860, Int.negSucc 168785404289, Int.ofNat 30882660144, Int.negSucc 2408096733,
    Int.negSucc 1032032956, Int.ofNat 303989158, Int.ofNat 386325510, Int.negSucc 996321332, Int.ofNat 1460158192, Int.negSucc 1286690442, Int.ofNat 452152100, Int.ofNat 531356894,
    Int.negSucc 1253236679, Int.ofNat 1348567902, Int.negSucc 495199421, Int.negSucc 814181534, Int.ofNat 1425859526, Int.negSucc 644023577, Int.negSucc 729370322, Int.ofNat 1064758938,
    Int.negSucc 122825681, Int.negSucc 658735998, Int.ofNat 383394965, Int.ofNat 228257242, Int.negSucc 281632825, Int.negSucc 35683854, Int.ofNat 139302900, Int.negSucc 9155356,
    Int.negSucc 57776853, Int.ofNat 9690341, Int.ofNat 23052991, Int.negSucc 4969538, Int.negSucc 9420724, Int.ofNat 1957438, Int.ofNat 3840453, Int.negSucc 546320,
    Int.negSucc 1462564, Int.ofNat 102817, Int.ofNat 528498, Int.negSucc 54907, Int.negSucc 210551, Int.ofNat 57210, Int.ofNat 77955, Int.negSucc 41878,
    Int.negSucc 10577, Int.ofNat 20925, Int.negSucc 7401, Int.negSucc 3911, Int.ofNat 4137, Int.negSucc 1402, Int.negSucc 287, Int.ofNat 532,
    Int.negSucc 278, Int.ofNat 68, Int.ofNat 10, Int.negSucc 19, Int.ofNat 11, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc4_p4 : List (List Int) := [
  [
    Int.ofNat 11890688383648, Int.negSucc 23366188677948, Int.ofNat 20793979445475, Int.negSucc 13925982416113, Int.ofNat 3185432287970, Int.ofNat 7517650537860, Int.negSucc 13567220483427, Int.ofNat 13289695730479,
    Int.negSucc 8846528166731, Int.ofNat 3907593313573, Int.negSucc 813641660552, Int.negSucc 272591752189, Int.ofNat 313622463570, Int.negSucc 136877968406, Int.ofNat 36137845355, Int.negSucc 5813558386,
    Int.negSucc 752041726, Int.ofNat 1545224664, Int.negSucc 1142892239, Int.ofNat 647285387, Int.ofNat 153609537, Int.negSucc 1080419266, Int.ofNat 1472031180, Int.negSucc 1112771262,
    Int.ofNat 264260396, Int.ofNat 817338741, Int.negSucc 1472746874, Int.ofNat 1008732468, Int.ofNat 351138956, Int.negSucc 1361004462, Int.ofNat 883178035, Int.ofNat 480645462,
    Int.negSucc 985209019, Int.ofNat 216867174, Int.ofNat 524311210, Int.negSucc 349339985, Int.negSucc 161831809, Int.ofNat 227727927, Int.ofNat 21510945, Int.negSucc 107263509,
    Int.ofNat 5495440, Int.ofNat 44444190, Int.negSucc 3821241, Int.negSucc 18329274, Int.ofNat 809112, Int.ofNat 7675818, Int.ofNat 174755, Int.negSucc 3092299,
    Int.negSucc 162444, Int.ofNat 1198224, Int.negSucc 15868, Int.negSucc 481700, Int.ofNat 86763, Int.ofNat 177831, Int.negSucc 80898, Int.negSucc 34986,
    Int.ofNat 46550, Int.negSucc 9514, Int.negSucc 11896, Int.ofNat 8730, Int.negSucc 1633, Int.negSucc 1428, Int.ofNat 1257, Int.negSucc 450,
    Int.ofNat 19, Int.ofNat 73, Int.negSucc 49, Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 260656951903, Int.negSucc 483170263182, Int.ofNat 4002507135467, Int.negSucc 10046743610094, Int.ofNat 16080579101337, Int.negSucc 18137514906647, Int.ofNat 14443726923142, Int.negSucc 7256034884133,
    Int.ofNat 756922700914, Int.ofNat 2453246787496, Int.negSucc 2652322229630, Int.ofNat 1595210413848, Int.negSucc 647159134394, Int.ofNat 183058995196, Int.negSucc 35668008896, Int.ofNat 3793442669,
    Int.ofNat 300513617, Int.ofNat 317159850, Int.negSucc 919422810, Int.ofNat 1220982741, Int.negSucc 1272712896, Int.ofNat 770721155, Int.ofNat 184230303, Int.negSucc 983815281,
    Int.ofNat 1297865175, Int.negSucc 939105679, Int.negSucc 106739908, Int.ofNat 1155470863, Int.negSucc 1262656398, Int.ofNat 172091142, Int.ofNat 1040513096, Int.negSucc 956679910,
    Int.negSucc 179114654, Int.ofNat 783967416, Int.negSucc 281152341, Int.negSucc 347615137, Int.ofNat 292943311, Int.ofNat 85604103, Int.negSucc 166994199, Int.negSucc 4203462,
    Int.ofNat 72707475, Int.negSucc 4327118, Int.negSucc 28487603, Int.ofNat 477019, Int.ofNat 11173210, Int.ofNat 1062961, Int.negSucc 4464749, Int.negSucc 730430,
    Int.ofNat 1810467, Int.ofNat 208283, Int.negSucc 763712, Int.ofNat 21624, Int.ofNat 305757, Int.negSucc 76670, Int.negSucc 91795, Int.ofNat 64091,
    Int.ofNat 9398, Int.negSucc 27969, Int.ofNat 9195, Int.ofNat 3904, Int.negSucc 4968, Int.ofNat 1745, Int.ofNat 265, Int.negSucc 601,
    Int.ofNat 326, Int.negSucc 84, Int.negSucc 9, Int.ofNat 22, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 7756720084169, Int.ofNat 15385946343988, Int.negSucc 14157725995470, Int.ofNat 10314460585202, Int.negSucc 3700318531824, Int.negSucc 3583055117002, Int.ofNat 8486994902021, Int.negSucc 9350841319690,
    Int.ofNat 6998478606022, Int.negSucc 3696530428116, Int.ofNat 1267485399682, Int.negSucc 166040984913, Int.negSucc 86979884495, Int.ofNat 59924933685, Int.negSucc 18129142364, Int.ofNat 2889339406,
    Int.ofNat 784217679, Int.negSucc 1135798444, Int.ofNat 651256712, Int.negSucc 131090555, Int.negSucc 478945619, Int.ofNat 1051553243, Int.negSucc 1112328500, Int.ofNat 599385368,
    Int.ofNat 160515276, Int.negSucc 897472693, Int.ofNat 1128004974, Int.negSucc 503644430, Int.negSucc 582343946, Int.ofNat 1142937399, Int.negSucc 508074954, Int.negSucc 601995280,
    Int.ofNat 812979536, Int.negSucc 53652587, Int.negSucc 507171552, Int.ofNat 278071634, Int.ofNat 172724222, Int.negSucc 215579187, Int.negSucc 20745981, Int.ofNat 106664669,
    Int.negSucc 9890368, Int.negSucc 41232521, Int.ofNat 5234941, Int.ofNat 14261215, Int.negSucc 292601, Int.negSucc 5050454, Int.negSucc 704220, Int.ofNat 2040598,
    Int.ofNat 348080, Int.negSucc 936107, Int.negSucc 44249, Int.ofNat 412313, Int.negSucc 68961, Int.negSucc 145196, Int.ofNat 78413, Int.ofNat 29203,
    Int.negSucc 41664, Int.ofNat 7285, Int.ofNat 9549, Int.negSucc 7329, Int.ofNat 1302, Int.ofNat 1185, Int.negSucc 1027, Int.ofNat 358,
    Int.negSucc 8, Int.negSucc 63, Int.ofNat 40, Int.negSucc 15, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 61099702278, Int.ofNat 502331468539, Int.negSucc 2704692918606, Int.ofNat 6517107255785, Int.negSucc 10364614065584, Int.ofNat 11737364955951, Int.negSucc 9468664173053, Int.ofNat 4931227786789,
    Int.negSucc 756066771076, Int.negSucc 1376293664757, Int.ofNat 1592495047280, Int.negSucc 978088586379, Int.ofNat 401255061820, Int.negSucc 114369221700, Int.ofNat 22488077210, Int.negSucc 2550773291,
    Int.ofNat 15125531, Int.negSucc 412409709, Int.ofNat 751296677, Int.negSucc 837184615, Int.ofNat 736698611, Int.negSucc 308866226, Int.negSucc 334234534, Int.ofNat 774240625,
    Int.negSucc 825352869, Int.ofNat 445565630, Int.ofNat 283147828, Int.negSucc 858701713, Int.ofNat 743475979, Int.ofNat 67643457, Int.negSucc 797348146, Int.ofNat 585340849,
    Int.ofNat 239151722, Int.negSucc 574129218, Int.ofNat 160112847, Int.ofNat 279475738, Int.negSucc 225758089, Int.negSucc 66211329, Int.ofNat 141850123, Int.negSucc 6915095,
    Int.negSucc 60625890, Int.ofNat 12146297, Int.ofNat 19606905, Int.negSucc 4672155, Int.negSucc 5276515, Int.ofNat 727128, Int.ofNat 1551743, Int.ofNat 138732,
    Int.negSucc 690638, Int.negSucc 119430, Int.ofNat 353490, Int.ofNat 11497, Int.negSucc 159730, Int.ofNat 38810, Int.ofNat 60270, Int.negSucc 35874,
    Int.negSucc 11550, Int.ofNat 17411, Int.negSucc 4375, Int.negSucc 3578, Int.ofNat 3361, Int.negSucc 933, Int.negSucc 351, Int.ofNat 468,
    Int.negSucc 226, Int.ofNat 48, Int.ofNat 13, Int.negSucc 19, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3785738045417, Int.negSucc 7521070632312, Int.ofNat 6931083706257, Int.negSucc 4993770120991, Int.ofNat 1571851193793, Int.ofNat 2279298199159, Int.negSucc 4930205229761, Int.ofNat 5419485610105,
    Int.negSucc 4120522812913, Int.ofNat 2248075337986, Int.negSucc 830131710721, Int.ofNat 155144499236, Int.ofNat 24260210884, Int.negSucc 26330162930, Int.ofNat 8548005178, Int.negSucc 1322323169,
    Int.negSucc 485808525, Int.ofNat 599882946, Int.negSucc 277712908, Int.negSucc 40525071, Int.ofNat 371763300, Int.negSucc 635233502, Int.ofNat 591041783, Int.negSucc 234061223,
    Int.negSucc 204730718, Int.ofNat 566969107, Int.negSucc 602557713, Int.ofNat 170483688, Int.ofNat 425742908, Int.negSucc 650181802, Int.ofNat 207083573, Int.ofNat 423743269,
    Int.negSucc 466062578, Int.negSucc 16810887, Int.ofNat 327074986, Int.negSucc 172366861, Int.negSucc 117020428, Int.ofNat 157171683, Int.ofNat 5675885, Int.negSucc 82714908,
    Int.ofNat 19386251, Int.ofNat 29598946, Int.negSucc 13227425, Int.negSucc 7045547, Int.ofNat 5288717, Int.ofNat 916637, Int.negSucc 1477005, Int.negSucc 42560,
    Int.ofNat 256873, Int.ofNat 50072, Int.negSucc 13184, Int.negSucc 65450, Int.ofNat 7674, Int.ofNat 48927, Int.negSucc 16929, Int.negSucc 19434,
    Int.ofNat 14161, Int.ofNat 704, Int.negSucc 5518, Int.ofNat 2740, Int.ofNat 113, Int.negSucc 831, Int.ofNat 475, Int.negSucc 97,
    Int.negSucc 42, Int.ofNat 45, Int.negSucc 20, Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 714953677716, Int.negSucc 1721416742008, Int.ofNat 2678165244141, Int.negSucc 4183087208897, Int.ofNat 5470737773959, Int.negSucc 5518267334621, Int.ofNat 4015579094310, Int.negSucc 1747067600603,
    Int.negSucc 98213844899, Int.ofNat 892138378391, Int.negSucc 831687956708, Int.ofNat 468090489258, Int.negSucc 180516171326, Int.ofNat 48648697454, Int.negSucc 9016176322, Int.ofNat 915460162,
    Int.negSucc 27043729, Int.ofNat 265144575, Int.negSucc 401982044, Int.ofNat 420173751, Int.negSucc 336088904, Int.ofNat 100564479, Int.ofNat 216645933, Int.negSucc 404467765,
    Int.ofNat 385143128, Int.negSucc 168811677, Int.negSucc 196101553, Int.ofNat 436376554, Int.negSucc 322270946, Int.negSucc 92071347, Int.ofNat 419660567, Int.negSucc 258505259,
    Int.negSucc 165976752, Int.ofNat 299826818, Int.negSucc 67916269, Int.negSucc 164765406, Int.ofNat 135280121, Int.ofNat 41324278, Int.negSucc 97662245, Int.ofNat 11574286,
    Int.ofNat 44486826, Int.negSucc 18241144, Int.negSucc 13074313, Int.ofNat 10961340, Int.ofNat 1698171, Int.negSucc 4453705, Int.ofNat 591831, Int.ofNat 1261080,
    Int.negSucc 504814, Int.negSucc 192931, Int.ofNat 191518, Int.negSucc 34116, Int.negSucc 21851, Int.ofNat 36963, Int.negSucc 21924, Int.negSucc 6506,
    Int.ofNat 14212, Int.negSucc 6171, Int.negSucc 1806, Int.ofNat 3396, Int.negSucc 1610, Int.ofNat 24, Int.ofNat 444, Int.negSucc 314,
    Int.ofNat 112, Int.negSucc 8, Int.negSucc 17, Int.ofNat 14, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1532814800604, Int.ofNat 2999340239963, Int.negSucc 2578400768888, Int.ofNat 1433983297474, Int.ofNat 383419938322, Int.negSucc 2209588065955, Int.ofNat 3210205705638, Int.negSucc 3042236546081,
    Int.ofNat 2075143148119, Int.negSucc 1002411033846, Int.ofNat 296695202905, Int.negSucc 11347227636, Int.negSucc 37067460707, Int.ofNat 19658447954, Int.negSucc 5441612640, Int.ofNat 792910311,
    Int.ofNat 226685596, Int.negSucc 261482900, Int.ofNat 108239149, Int.ofNat 34606102, Int.negSucc 182446742, Int.ofNat 286997432, Int.negSucc 253361791, Int.ofNat 82390921,
    Int.ofNat 103257985, Int.negSucc 250672314, Int.ofNat 248267782, Int.negSucc 43974101, Int.negSucc 198663160, Int.ofNat 268701141, Int.negSucc 57419985, Int.negSucc 205758317,
    Int.ofNat 190004654, Int.ofNat 30439075, Int.negSucc 157727802, Int.ofNat 79204170, Int.ofNat 68834918, Int.negSucc 91258936, Int.negSucc 4984507, Int.ofNat 56618959,
    Int.negSucc 17726013, Int.negSucc 22871588, Int.ofNat 16424180, Int.ofNat 5356912, Int.negSucc 8965946, Int.ofNat 252338, Int.ofNat 3441307, Int.negSucc 994002,
    Int.negSucc 907233, Int.ofNat 577661, Int.ofNat 97884, Int.negSucc 194927, Int.ofNat 56396, Int.ofNat 28433, Int.negSucc 35094, Int.ofNat 10304,
    Int.ofNat 5386, Int.negSucc 6738, Int.ofNat 2430, Int.ofNat 557, Int.negSucc 1060, Int.ofNat 521, Int.negSucc 60, Int.negSucc 88,
    Int.ofNat 72, Int.negSucc 28, Int.ofNat 4, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 979756393434, Int.ofNat 2074824425906, Int.negSucc 2376368566151, Int.ofNat 2674059953807, Int.negSucc 2631282104200, Int.ofNat 2008732029298, Int.negSucc 948632073734, Int.negSucc 75443785774,
    Int.ofNat 641431173952, Int.negSucc 686775733687, Int.ofNat 452432768238, Int.negSucc 207012432484, Int.ofNat 66470453087, Int.negSucc 14586628160, Int.ofNat 2016047951, Int.negSucc 35424530,
    Int.negSucc 15701765, Int.negSucc 125264704, Int.ofNat 166986638, Int.negSucc 178289199, Int.ofNat 140716596, Int.negSucc 42777669, Int.negSucc 86970899, Int.ofNat 156564478,
    Int.negSucc 147723134, Int.ofNat 67440672, Int.ofNat 76917892, Int.negSucc 159087537, Int.ofNat 108172338, Int.ofNat 44135448, Int.negSucc 155480724, Int.ofNat 76576976,
    Int.ofNat 79473436, Int.negSucc 112071236, Int.ofNat 14030239, Int.ofNat 81252932, Int.negSucc 60439511, Int.negSucc 30878069, Int.ofNat 56857453, Int.negSucc 4051241,
    Int.negSucc 32612343, Int.ofNat 15099519, Int.ofNat 12151362, Int.negSucc 11988715, Int.negSucc 2104330, Int.ofNat 5984461, Int.negSucc 837978, Int.negSucc 2069913,
    Int.ofNat 915342, Int.ofNat 422027, Int.negSucc 435998, Int.ofNat 36969, Int.ofNat 121920, Int.negSucc 71224, Int.negSucc 5013, Int.ofNat 25899,
    Int.negSucc 12994, Int.negSucc 695, Int.ofNat 4511, Int.negSucc 2656, Int.ofNat 432, Int.ofNat 441, Int.negSucc 415, Int.ofNat 182,
    Int.negSucc 34, Int.negSucc 14, Int.ofNat 16, Int.negSucc 9, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p5 : List (List Int) := [
  [
    Int.ofNat 549427480625, Int.negSucc 1027875074009, Int.ofNat 697512593103, Int.ofNat 50213913557, Int.negSucc 1079727457176, Int.ofNat 1927796593967, Int.negSucc 2156690804648, Int.ofNat 1723096403147,
    Int.negSucc 979617326956, Int.ofNat 347300293558, Int.negSucc 19023604060, Int.negSucc 63423619164, Int.ofNat 44181313904, Int.negSucc 16540626837, Int.ofNat 3959867932, Int.negSucc 551472442,
    Int.negSucc 92589040, Int.ofNat 106693397, Int.negSucc 48698634, Int.negSucc 5523648, Int.ofNat 66010951, Int.negSucc 109784561, Int.ofNat 100355859, Int.negSucc 38641625,
    Int.negSucc 22373638, Int.ofNat 81736998, Int.negSucc 85547904, Int.ofNat 17713036, Int.ofNat 56400124, Int.negSucc 78093216, Int.ofNat 8040688, Int.ofNat 67130913,
    Int.negSucc 47089616, Int.negSucc 23182759, Int.ofNat 58080389, Int.negSucc 21155094, Int.negSucc 40937836, Int.ofNat 41554452, Int.ofNat 11494708, Int.negSucc 35670488,
    Int.ofNat 8290622, Int.ofNat 19368641, Int.negSucc 12414326, Int.negSucc 6477330, Int.ofNat 8357550, Int.ofNat 519373, Int.negSucc 3738464, Int.ofNat 884775,
    Int.ofNat 1126908, Int.negSucc 657865, Int.negSucc 150690, Int.ofNat 269244, Int.negSucc 59057, Int.negSucc 62155, Int.ofNat 45753, Int.negSucc 2257,
    Int.negSucc 12826, Int.ofNat 7396, Int.negSucc 343, Int.negSucc 1887, Int.ofNat 1226, Int.negSucc 270, Int.negSucc 132, Int.ofNat 151,
    Int.negSucc 71, Int.ofNat 16, Int.ofNat 2, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 785792346040, Int.negSucc 1614964521617, Int.ofNat 1677797494072, Int.negSucc 1593628948219, Int.ofNat 1213407895105, Int.negSucc 557854696258, Int.negSucc 141032904445, Int.ofNat 595110082101,
    Int.negSucc 680092677620, Int.ofNat 501209454671, Int.negSucc 261368603183, Int.ofNat 95516042684, Int.negSucc 22564939779, Int.ofNat 2572519274, Int.ofNat 243905803, Int.negSucc 205229653,
    Int.ofNat 28809808, Int.ofNat 51369411, Int.negSucc 61877271, Int.ofNat 72891969, Int.negSucc 62390260, Int.ofNat 28217444, Int.ofNat 21727780, Int.negSucc 47104566,
    Int.ofNat 54151570, Int.negSucc 36265848, Int.negSucc 12210279, Int.ofNat 38297795, Int.negSucc 30533010, Int.negSucc 6727941, Int.ofNat 33274743, Int.negSucc 7579602,
    Int.negSucc 25811162, Int.ofNat 24747748, Int.ofNat 7466581, Int.negSucc 35915915, Int.ofNat 16871590, Int.ofNat 24944175, Int.negSucc 28409792, Int.negSucc 4541492,
    Int.ofNat 23046113, Int.negSucc 7368109, Int.negSucc 11530135, Int.ofNat 8395047, Int.ofNat 3195450, Int.negSucc 4999630, Int.ofNat 153935, Int.ofNat 1974330,
    Int.negSucc 680143, Int.negSucc 474020, Int.ofNat 403789, Int.ofNat 5082, Int.negSucc 137561, Int.ofNat 56660, Int.ofNat 18488, Int.negSucc 26944,
    Int.ofNat 8189, Int.ofNat 3655, Int.negSucc 4506, Int.ofNat 1698, Int.ofNat 140, Int.negSucc 523, Int.ofNat 314, Int.negSucc 94,
    Int.negSucc 1, Int.ofNat 19, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 168909836612, Int.ofNat 284296027293, Int.negSucc 62461283048, Int.negSucc 392856072776, Int.ofNat 960380704195, Int.negSucc 1346907939367, Int.ofNat 1326646488680, Int.negSucc 941835177827,
    Int.ofNat 449104127084, Int.negSucc 92158405846, Int.negSucc 55935181538, Int.ofNat 65943119125, Int.negSucc 34619694486, Int.ofNat 11511611225, Int.negSucc 2572373595, Int.ofNat 347457956,
    Int.ofNat 37857340, Int.negSucc 44712518, Int.ofNat 25648576, Int.negSucc 5473974, Int.negSucc 19057172, Int.ofNat 40849416, Int.negSucc 41355155, Int.ofNat 24456051,
    Int.negSucc 7831380, Int.negSucc 19556602, Int.ofNat 27572331, Int.negSucc 14849936, Int.negSucc 1619300, Int.ofNat 11530795, Int.ofNat 883545, Int.negSucc 8325488,
    Int.negSucc 1881806, Int.ofNat 12743553, Int.negSucc 15068360, Int.negSucc 2991780, Int.ofNat 23834285, Int.negSucc 14010458, Int.negSucc 13755755, Int.ofNat 20367648,
    Int.negSucc 68265, Int.negSucc 14748121, Int.ofNat 6120335, Int.ofNat 6406842, Int.negSucc 5423811, Int.negSucc 1342195, Int.ofNat 2825209, Int.negSucc 331011,
    Int.negSucc 974577, Int.ofNat 448871, Int.ofNat 185560, Int.negSucc 224682, Int.ofNat 24008, Int.ofNat 64168, Int.negSucc 35725, Int.negSucc 3700,
    Int.ofNat 12813, Int.negSucc 5566, Int.negSucc 648, Int.ofNat 1918, Int.negSucc 973, Int.ofNat 113, Int.ofNat 164, Int.negSucc 133,
    Int.ofNat 53, Int.negSucc 8, Int.negSucc 4, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 488648231975, Int.ofNat 993879617085, Int.negSucc 992545444977, Int.ofNat 862199017436, Int.negSucc 535218507173, Int.ofNat 76250067735, Int.ofNat 335439525104, Int.negSucc 534912298521,
    Int.ofNat 494058930548, Int.negSucc 320134763642, Int.ofNat 148103065655, Int.negSucc 46010437470, Int.ofNat 7517438003, Int.ofNat 465897963, Int.negSucc 595713412, Int.ofNat 188530299,
    Int.negSucc 22262185, Int.negSucc 20589466, Int.ofNat 23362275, Int.negSucc 30811460, Int.ofNat 29990982, Int.negSucc 18441297, Int.negSucc 1476297, Int.ofNat 11205372,
    Int.negSucc 22069594, Int.ofNat 21762139, Int.negSucc 6927479, Int.negSucc 2442657, Int.ofNat 8971467, Int.negSucc 6224885, Int.ofNat 4026568, Int.negSucc 7135085,
    Int.ofNat 3287107, Int.ofNat 2179454, Int.negSucc 10099556, Int.ofNat 14312064, Int.ofNat 219268, Int.negSucc 17311256, Int.ofNat 12154968, Int.ofNat 7704796,
    Int.negSucc 14215916, Int.ofNat 1234898, Int.ofNat 8807080, Int.negSucc 4072024, Int.negSucc 3261023, Int.ofNat 3064522, Int.ofNat 461673, Int.negSucc 1416704,
    Int.ofNat 297448, Int.ofNat 425755, Int.negSucc 265283, Int.negSucc 49002, Int.ofNat 110796, Int.negSucc 31257, Int.negSucc 21806, Int.ofNat 20485,
    Int.negSucc 3858, Int.negSucc 3956, Int.ofNat 3343, Int.negSucc 911, Int.negSucc 301, Int.ofNat 412, Int.negSucc 198, Int.ofNat 41,
    Int.ofNat 11, Int.negSucc 15, Int.ofNat 8, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 31332358168, Int.negSucc 30220291325, Int.negSucc 96982506494, Int.ofNat 344080656604, Int.negSucc 632425130551, Int.ofNat 798927991180, Int.negSucc 734056463606, Int.ofNat 483221953681,
    Int.negSucc 199985596558, Int.ofNat 13204163185, Int.ofNat 51596784095, Int.negSucc 44488170425, Int.ofNat 21264520304, Int.negSucc 6709388093, Int.ofNat 1446716844, Int.negSucc 190199590,
    Int.negSucc 16204585, Int.ofNat 19300547, Int.negSucc 13275335, Int.ofNat 5365857, Int.ofNat 4666696, Int.negSucc 16318377, Int.ofNat 17752631, Int.negSucc 14932926,
    Int.ofNat 10565811, Int.ofNat 3091270, Int.negSucc 9319824, Int.ofNat 11243133, Int.negSucc 8725096, Int.ofNat 3167535, Int.negSucc 354933, Int.negSucc 6656530,
    Int.ofNat 9151797, Int.negSucc 5331101, Int.ofNat 1377764, Int.ofNat 7184684, Int.negSucc 12238915, Int.ofNat 2803238, Int.ofNat 10780889, Int.negSucc 9988156,
    Int.negSucc 3386079, Int.ofNat 9128704, Int.negSucc 1601575, Int.negSucc 4849470, Int.ofNat 2572467, Int.ofNat 1534215, Int.negSucc 1671104, Int.negSucc 93244,
    Int.ofNat 704644, Int.negSucc 215565, Int.negSucc 183666, Int.ofNat 148173, Int.ofNat 3905, Int.negSucc 51677, Int.ofNat 22018, Int.ofNat 5904,
    Int.negSucc 9703, Int.ofNat 3355, Int.ofNat 919, Int.negSucc 1449, Int.ofNat 624, Int.negSucc 22, Int.negSucc 135, Int.ofNat 94,
    Int.negSucc 33, Int.ofNat 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 270089439110, Int.negSucc 546631142937, Int.ofNat 534095996291, Int.negSucc 437098837921, Int.ofNat 225017351274, Int.ofNat 49384404504, Int.negSucc 273594697988, Int.ofNat 358742450447,
    Int.negSucc 304562132773, Int.ofNat 185168545843, Int.negSucc 79833398394, Int.ofNat 22008176911, Int.negSucc 2246798820, Int.negSucc 907575043, Int.ofNat 476761885, Int.negSucc 125782388,
    Int.ofNat 13574846, Int.ofNat 8439835, Int.negSucc 9306583, Int.ofNat 12977012, Int.negSucc 14420981, Int.ofNat 9916165, Int.negSucc 1829667, Int.negSucc 1853763,
    Int.ofNat 9877399, Int.negSucc 11530442, Int.ofNat 7283098, Int.negSucc 3150456, Int.negSucc 3319021, Int.ofNat 6166568, Int.negSucc 8286645, Int.ofNat 5440636,
    Int.ofNat 2421610, Int.negSucc 5278614, Int.ofNat 6241460, Int.negSucc 4858377, Int.negSucc 3306490, Int.ofNat 9683996, Int.negSucc 4217355, Int.negSucc 6479893,
    Int.ofNat 7156977, Int.ofNat 1454121, Int.negSucc 5384183, Int.ofNat 1166499, Int.ofNat 2527444, Int.negSucc 1443700, Int.negSucc 673570, Int.ofNat 860999,
    Int.negSucc 33003, Int.negSucc 327749, Int.ofNat 138774, Int.ofNat 62935, Int.negSucc 75124, Int.ofNat 12161, Int.ofNat 18766, Int.negSucc 13047,
    Int.ofNat 1064, Int.ofNat 3217, Int.negSucc 2117, Int.ofNat 391, Int.ofNat 296, Int.negSucc 279, Int.ofNat 112, Int.negSucc 14,
    Int.negSucc 12, Int.ofNat 10, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8992807676, Int.negSucc 35680494671, Int.ofNat 102935016733, Int.negSucc 229202442798, Int.ofNat 369868196064, Int.negSucc 439916800963, Int.ofNat 387403717181, Int.negSucc 243128789298,
    Int.ofNat 90880794101, Int.ofNat 4006057510, Int.negSucc 32932986693, Int.ofNat 25523834205, Int.negSucc 11683831478, Int.ofNat 3585254241, Int.negSucc 757461811, Int.ofNat 97759860,
    Int.ofNat 6661659, Int.negSucc 8224869, Int.ofNat 6114745, Int.negSucc 3178502, Int.negSucc 890195, Int.ofNat 6810825, Int.negSucc 7211306, Int.ofNat 7789750,
    Int.negSucc 6364278, Int.ofNat 44360, Int.ofNat 3275833, Int.negSucc 6374135, Int.ofNat 6012441, Int.negSucc 3522658, Int.negSucc 363839, Int.ofNat 6105184,
    Int.negSucc 5596866, Int.ofNat 1546724, Int.ofNat 1250322, Int.negSucc 4499980, Int.ofNat 5204158, Int.ofNat 313027, Int.negSucc 6327506, Int.ofNat 3884443,
    Int.ofNat 3412015, Int.negSucc 4569599, Int.negSucc 467323, Int.ofNat 3004971, Int.negSucc 805309, Int.negSucc 1262842, Int.ofNat 831079, Int.ofNat 265459,
    Int.negSucc 452236, Int.ofNat 64965, Int.ofNat 148410, Int.negSucc 84560, Int.negSucc 16564, Int.ofNat 36180, Int.negSucc 11357, Int.negSucc 5968,
    Int.ofNat 6535, Int.negSucc 1731, Int.negSucc 892, Int.ofNat 993, Int.negSucc 367, Int.negSucc 18, Int.ofNat 98, Int.negSucc 61,
    Int.ofNat 19, Int.negSucc 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 147587829755, Int.ofNat 297997758917, Int.negSucc 287550981103, Int.ofNat 226204929730, Int.negSucc 99312222239, Int.negSucc 58270895687, Int.ofNat 180087477784, Int.negSucc 218142106496,
    Int.ofNat 177575442674, Int.negSucc 104156209488, Int.ofNat 42941184896, Int.negSucc 10814154018, Int.ofNat 539395004, Int.ofNat 734485236, Int.negSucc 315544187, Int.ofNat 76694183,
    Int.negSucc 8015876, Int.negSucc 3514555, Int.ofNat 3624952, Int.negSucc 5040996, Int.ofNat 6616319, Int.negSucc 4433837, Int.ofNat 1440557, Int.negSucc 175106,
    Int.negSucc 4224686, Int.ofNat 5090632, Int.negSucc 4103028, Int.ofNat 2111756, Int.ofNat 1159472, Int.negSucc 3267745, Int.ofNat 5029217, Int.negSucc 2286909,
    Int.negSucc 2233861, Int.ofNat 3020427, Int.negSucc 2426073, Int.ofNat 1271905, Int.ofNat 2085861, Int.negSucc 4369229, Int.ofNat 932284, Int.ofNat 3958684,
    Int.negSucc 2847368, Int.negSucc 1862677, Int.ofNat 2751785, Int.ofNat 153440, Int.negSucc 1636322, Int.ofNat 514913, Int.ofNat 609637, Int.negSucc 467354,
    Int.negSucc 82773, Int.ofNat 223581, Int.negSucc 59392, Int.negSucc 57626, Int.ofNat 46452, Int.negSucc 1698, Int.negSucc 14417, Int.ofNat 7794,
    Int.ofNat 260, Int.negSucc 2405, Int.ofNat 1305, Int.negSucc 140, Int.negSucc 239, Int.ofNat 183, Int.negSucc 64, Int.ofNat 3,
    Int.ofNat 9, Int.negSucc 7, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p6 : List (List Int) := [
  [
    Int.negSucc 10244959513, Int.ofNat 29935493356, Int.negSucc 66094502876, Int.ofNat 134274925280, Int.negSucc 210140123323, Int.ofNat 247137642684, Int.negSucc 216829928065, Int.ofNat 136225411071,
    Int.negSucc 51474205098, Int.negSucc 1436255293, Int.ofNat 17779990161, Int.negSucc 13919809908, Int.ofNat 6393527860, Int.negSucc 1965715528, Int.ofNat 416748494, Int.negSucc 54810117,
    Int.negSucc 2027480, Int.ofNat 3505602, Int.negSucc 2440619, Int.ofNat 1722412, Int.negSucc 41087, Int.negSucc 2725842, Int.ofNat 2567164, Int.negSucc 3538970,
    Int.ofNat 2946821, Int.negSucc 506001, Int.negSucc 1059550, Int.ofNat 2740908, Int.negSucc 2657565, Int.ofNat 1993826, Int.ofNat 318099, Int.negSucc 3062544,
    Int.ofNat 2273063, Int.negSucc 58385, Int.negSucc 958813, Int.ofNat 1653641, Int.negSucc 1752023, Int.negSucc 642337, Int.ofNat 2941333, Int.negSucc 1049238,
    Int.negSucc 2303532, Int.ofNat 1885976, Int.ofNat 961234, Int.negSucc 1618864, Int.ofNat 35869, Int.ofNat 874887, Int.negSucc 357128, Int.negSucc 274791,
    Int.ofNat 268368, Int.ofNat 5492, Int.negSucc 108949, Int.ofNat 45099, Int.ofNat 19230, Int.negSucc 24637, Int.ofNat 5556, Int.ofNat 5082,
    Int.negSucc 4396, Int.ofNat 916, Int.ofNat 721, Int.negSucc 674, Int.ofNat 225, Int.ofNat 24, Int.negSucc 68, Int.ofNat 39,
    Int.negSucc 12, Int.ofNat 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 85160786196, Int.negSucc 172248854408, Int.ofNat 167028850313, Int.negSucc 132661636536, Int.ofNat 60242378428, Int.ofNat 30528608570, Int.negSucc 101395696458, Int.ofNat 124352177109,
    Int.negSucc 101879006311, Int.ofNat 60069035597, Int.negSucc 24915627370, Int.ofNat 6346111286, Int.negSucc 353410554, Int.negSucc 413666714, Int.ofNat 180436801, Int.negSucc 43720523,
    Int.ofNat 4881083, Int.ofNat 1547658, Int.negSucc 1279686, Int.ofNat 1712138, Int.negSucc 2948159, Int.ofNat 1742022, Int.negSucc 873551, Int.ofNat 443759,
    Int.ofNat 1510369, Int.negSucc 1958164, Int.ofNat 1848881, Int.negSucc 945162, Int.negSucc 120268, Int.ofNat 1258090, Int.negSucc 2187109, Int.ofNat 764231,
    Int.ofNat 1175410, Int.negSucc 1155036, Int.ofNat 421172, Int.negSucc 197832, Int.negSucc 764537, Int.ofNat 1563991, Int.ofNat 62503, Int.negSucc 1976322,
    Int.ofNat 856264, Int.ofNat 1403973, Int.negSucc 1228013, Int.negSucc 485296, Int.ofNat 953075, Int.negSucc 105503, Int.negSucc 455240, Int.ofNat 237155,
    Int.ofNat 107494, Int.negSucc 146981, Int.ofNat 21132, Int.ofNat 46725, Int.negSucc 29631, Int.negSucc 1838, Int.ofNat 10783, Int.negSucc 5083,
    Int.negSucc 497, Int.ofNat 1751, Int.negSucc 886, Int.ofNat 76, Int.ofNat 172, Int.negSucc 126, Int.ofNat 43, Int.negSucc 2,
    Int.negSucc 6, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1868261630, Int.negSucc 1248796067, Int.ofNat 22145698597, Int.negSucc 64892659440, Int.ofNat 116712215964, Int.negSucc 148420491251, Int.ofNat 138951506153, Int.negSucc 94706400007,
    Int.ofNat 42646095252, Int.negSucc 6738156148, Int.negSucc 7132744662, Int.ofNat 7237496923, Int.negSucc 3646325731, Int.ofNat 1187448146, Int.negSucc 263833657, Int.ofNat 37645781,
    Int.negSucc 312012, Int.negSucc 1655077, Int.ofNat 795070, Int.negSucc 977462, Int.ofNat 217298, Int.ofNat 969410, Int.negSucc 812049, Int.ofNat 1422955,
    Int.negSucc 1256018, Int.ofNat 516409, Int.ofNat 282586, Int.negSucc 867227, Int.ofNat 966510, Int.negSucc 963377, Int.negSucc 27676, Int.ofNat 1158762,
    Int.negSucc 773685, Int.negSucc 318549, Int.ofNat 421791, Int.negSucc 267518, Int.ofNat 388747, Int.ofNat 346085, Int.negSucc 1111507, Int.ofNat 103502,
    Int.ofNat 1270540, Int.negSucc 654326, Int.negSucc 788723, Int.ofNat 807455, Int.ofNat 179229, Int.negSucc 554917, Int.ofNat 136298, Int.ofNat 221358,
    Int.negSucc 160159, Int.negSucc 26373, Int.ofNat 78463, Int.negSucc 26382, Int.negSucc 16489, Int.ofNat 17547, Int.negSucc 3456, Int.negSucc 3808,
    Int.ofNat 3148, Int.negSucc 664, Int.negSucc 492, Int.ofNat 472, Int.negSucc 165, Int.negSucc 9, Int.ofNat 44, Int.negSucc 26,
    Int.ofNat 8, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 49782495838, Int.ofNat 101498177367, Int.negSucc 101695586471, Int.ofNat 88079421553, Int.negSucc 53491782520, Int.ofNat 5118683968, Int.ofNat 37797205783, Int.negSucc 57938142152,
    Int.ofNat 52735264071, Int.negSucc 33830182547, Int.ofNat 15490648483, Int.negSucc 4733419864, Int.ofNat 731040928, Int.ofNat 70253719, Int.negSucc 67264989, Int.ofNat 19638154,
    Int.negSucc 2766177, Int.negSucc 776350, Int.ofNat 408473, Int.negSucc 514048, Int.ofNat 1284969, Int.negSucc 684163, Int.ofNat 490520, Int.negSucc 325619,
    Int.negSucc 365355, Int.ofNat 742435, Int.negSucc 735099, Int.ofNat 424758, Int.negSucc 198234, Int.negSucc 342949, Int.ofNat 802401, Int.negSucc 326001,
    Int.negSucc 505954, Int.ofNat 341001, Int.ofNat 170419, Int.negSucc 45569, Int.ofNat 120275, Int.negSucc 410351, Int.negSucc 167458, Int.ofNat 848559,
    Int.negSucc 161452, Int.negSucc 831395, Int.ofNat 507609, Int.ofNat 417291, Int.negSucc 530047, Int.negSucc 23789, Int.ofNat 308491, Int.negSucc 126489,
    Int.negSucc 90429, Int.ofNat 99101, Int.negSucc 9306, Int.negSucc 34819, Int.ofNat 21084, Int.ofNat 1444, Int.negSucc 7910, Int.ofNat 3906,
    Int.ofNat 196, Int.negSucc 1253, Int.ofNat 701, Int.negSucc 106, Int.negSucc 107, Int.ofNat 94, Int.negSucc 38, Int.ofNat 6,
    Int.ofNat 3, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 13776932710, Int.negSucc 25332823926, Int.ofNat 13445129451, Int.ofNat 15288960731, Int.negSucc 55477836951, Int.ofNat 87759577284, Int.negSucc 94081026488, Int.ofNat 73273546726,
    Int.negSucc 40639007517, Int.ofNat 13761855527, Int.negSucc 209346209, Int.negSucc 2952690513, Int.ofNat 1965955715, Int.negSucc 730471773, Int.ofNat 177466240, Int.negSucc 28473814,
    Int.ofNat 1362486, Int.ofNat 889788, Int.negSucc 155102, Int.ofNat 496660, Int.negSucc 200325, Int.negSucc 295799, Int.ofNat 273297, Int.negSucc 464149,
    Int.ofNat 553057, Int.negSucc 363243, Int.negSucc 44634, Int.ofNat 195530, Int.negSucc 327697, Int.ofNat 440888, Int.negSucc 160934, Int.negSucc 388443,
    Int.ofNat 301805, Int.ofNat 240439, Int.negSucc 169426, Int.negSucc 121102, Int.ofNat 17819, Int.negSucc 80253, Int.ofNat 328026, Int.ofNat 73951,
    Int.negSucc 593145, Int.ofNat 199239, Int.ofNat 487609, Int.negSucc 397156, Int.negSucc 169395, Int.ofNat 337536, Int.negSucc 58763, Int.negSucc 153924,
    Int.ofNat 102883, Int.ofNat 21052, Int.negSucc 54779, Int.ofNat 19117, Int.ofNat 11030, Int.negSucc 12717, Int.ofNat 3122, Int.ofNat 2381,
    Int.negSucc 2315, Int.ofNat 657, Int.ofNat 246, Int.negSucc 323, Int.ofNat 139, Int.negSucc 12, Int.negSucc 22, Int.ofNat 17,
    Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 22918122314, Int.negSucc 47586112219, Int.ofNat 51446269485, Int.negSucc 53100607989, Int.ofNat 46881374927, Int.negSucc 30530002895, Int.ofNat 8876692085, Int.ofNat 8871094377,
    Int.negSucc 16378137203, Int.ofNat 14454524680, Int.negSucc 8585597031, Int.ofNat 3603673141, Int.negSucc 1049485122, Int.ofNat 199939506, Int.negSucc 20777483, Int.negSucc 1276518,
    Int.ofNat 966577, Int.ofNat 344953, Int.negSucc 155501, Int.ofNat 150353, Int.negSucc 501581, Int.ofNat 322001, Int.negSucc 232971, Int.ofNat 176926,
    Int.ofNat 4328, Int.negSucc 283960, Int.ofNat 276696, Int.negSucc 216242, Int.ofNat 165299, Int.ofNat 19436, Int.negSucc 282341, Int.ofNat 218864,
    Int.ofNat 153489, Int.negSucc 114249, Int.negSucc 155142, Int.ofNat 68030, Int.ofNat 70054, Int.ofNat 38949, Int.ofNat 85059, Int.negSucc 294684,
    Int.negSucc 13284, Int.ofNat 414172, Int.negSucc 206302, Int.negSucc 261037, Int.ofNat 291119, Int.ofNat 29462, Int.negSucc 191785, Int.ofNat 80524,
    Int.ofNat 56553, Int.negSucc 66920, Int.ofNat 9993, Int.ofNat 22239, Int.negSucc 15868, Int.ofNat 616, Int.ofNat 5147, Int.negSucc 3182,
    Int.ofNat 282, Int.ofNat 770, Int.negSucc 559, Int.ofNat 150, Int.ofNat 43, Int.negSucc 64, Int.ofNat 33, Int.negSucc 9,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 15476578828, Int.ofNat 30399414083, Int.negSucc 25311288585, Int.ofNat 10114686450, Int.ofNat 14226867803, Int.negSucc 37761120969, Int.ofNat 48782443095, Int.negSucc 43440334445,
    Int.ofNat 28015791348, Int.negSucc 12520411321, Int.ofNat 3029965843, Int.ofNat 415851010, Int.negSucc 737426617, Int.ofNat 339689174, Int.negSucc 92138644, Int.ofNat 16508133,
    Int.negSucc 1205620, Int.negSucc 430092, Int.negSucc 20955, Int.negSucc 148346, Int.ofNat 116883, Int.ofNat 99962, Int.negSucc 125128, Int.ofNat 111276,
    Int.negSucc 235265, Int.ofNat 179454, Int.negSucc 9775, Int.negSucc 55654, Int.ofNat 111204, Int.negSucc 201717, Int.ofNat 171178, Int.ofNat 111495,
    Int.negSucc 167101, Int.negSucc 69151, Int.ofNat 69192, Int.ofNat 124621, Int.negSucc 71836, Int.negSucc 25124, Int.negSucc 39914, Int.negSucc 64377,
    Int.ofNat 231064, Int.negSucc 49527, Int.negSucc 255099, Int.ofNat 197186, Int.ofNat 98898, Int.negSucc 194228, Int.ofNat 41678, Int.ofNat 88459,
    Int.negSucc 68623, Int.negSucc 5776, Int.ofNat 33562, Int.negSucc 15839, Int.negSucc 4287, Int.ofNat 8179, Int.negSucc 3199, Int.negSucc 787,
    Int.ofNat 1446, Int.negSucc 647, Int.ofNat 4, Int.ofNat 163, Int.negSucc 104, Int.ofNat 30, Int.ofNat 2, Int.negSucc 7,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4361203412, Int.ofNat 9746838702, Int.negSucc 13534738575, Int.ofNat 20263556791, Int.negSucc 26851380818, Int.ofNat 28294883310, Int.negSucc 22330444161, Int.ofNat 11898437467,
    Int.negSucc 2496034901, Int.negSucc 2401991941, Int.ofNat 3113549643, Int.negSucc 1963741952, Int.ofNat 815884424, Int.negSucc 235316450, Int.ofNat 47387560, Int.negSucc 6123764,
    Int.ofNat 96338, Int.negSucc 66273, Int.ofNat 93058, Int.negSucc 46530, Int.ofNat 156139, Int.negSucc 153047, Int.ofNat 95091, Int.negSucc 63344,
    Int.ofNat 39443, Int.ofNat 93827, Int.negSucc 113569, Int.ofNat 104272, Int.negSucc 76511, Int.ofNat 34677, Int.ofNat 97349, Int.negSucc 151767,
    Int.ofNat 14139, Int.ofNat 51237, Int.ofNat 38415, Int.negSucc 29270, Int.negSucc 74963, Int.ofNat 51181, Int.negSucc 33999, Int.ofNat 61708,
    Int.ofNat 45008, Int.negSucc 180585, Int.ofNat 82215, Int.ofNat 131770, Int.negSucc 154759, Int.negSucc 3655, Int.ofNat 102997, Int.negSucc 57052,
    Int.negSucc 22337, Int.ofNat 40500, Int.negSucc 12872, Int.negSucc 9690, Int.ofNat 10645, Int.negSucc 2629, Int.negSucc 2144, Int.ofNat 2150,
    Int.negSucc 648, Int.negSucc 227, Int.ofNat 322, Int.negSucc 146, Int.ofNat 15, Int.ofNat 24, Int.negSucc 19, Int.ofNat 8,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc4_p7 : List (List Int) := [
  [
    Int.ofNat 7635259884, Int.negSucc 15282083440, Int.ofNat 14296518832, Int.negSucc 10427165445, Int.ofNat 3292735591, Int.ofNat 4828715191, Int.negSucc 10408769635, Int.ofNat 11394861640,
    Int.negSucc 8612434566, Int.ofNat 4655211943, Int.negSucc 1685122239, Int.ofNat 287881817, Int.ofNat 70839609, Int.negSucc 63747914, Int.ofNat 20956371, Int.negSucc 4326730,
    Int.ofNat 408435, Int.ofNat 117100, Int.ofNat 30485, Int.negSucc 5205, Int.negSucc 16155, Int.negSucc 48606, Int.ofNat 68488, Int.negSucc 33024,
    Int.ofNat 76759, Int.negSucc 54703, Int.ofNat 553, Int.ofNat 42330, Int.negSucc 58005, Int.ofNat 90465, Int.negSucc 98272, Int.negSucc 12029,
    Int.ofNat 86895, Int.negSucc 31547, Int.ofNat 567, Int.negSucc 60002, Int.ofNat 40536, Int.ofNat 32077, Int.negSucc 38624, Int.ofNat 51156,
    Int.negSucc 76685, Int.negSucc 1896, Int.ofNat 119463, Int.negSucc 94981, Int.negSucc 39629, Int.ofNat 98932, Int.negSucc 36224, Int.negSucc 36615,
    Int.ofNat 41570, Int.negSucc 6809, Int.negSucc 14783, Int.ofNat 11669, Int.negSucc 1208, Int.negSucc 3536, Int.ofNat 2571, Int.negSucc 449,
    Int.negSucc 497, Int.ofNat 442, Int.negSucc 149, Int.negSucc 14, Int.ofNat 45, Int.negSucc 26, Int.ofNat 8, Int.negSucc 0,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 973423705, Int.ofNat 1659959933, Int.negSucc 322533092, Int.negSucc 2625258818, Int.ofNat 6420679730, Int.negSucc 9044661455, Int.ofNat 8911549698, Int.negSucc 6292620568,
    Int.ofNat 2947471707, Int.negSucc 541898969, Int.negSucc 435685736, Int.ofNat 478745966, Int.negSucc 249430458, Int.ofNat 83548582, Int.negSucc 19018449, Int.ofNat 2911505,
    Int.negSucc 159802, Int.ofNat 15386, Int.negSucc 57661, Int.ofNat 35621, Int.negSucc 52543, Int.ofNat 55437, Int.negSucc 33381, Int.ofNat 1320,
    Int.negSucc 469, Int.negSucc 44960, Int.ofNat 57471, Int.negSucc 51648, Int.ofNat 28016, Int.negSucc 8043, Int.negSucc 42173, Int.ofNat 85282,
    Int.negSucc 50861, Int.negSucc 5850, Int.ofNat 7738, Int.negSucc 8782, Int.ofNat 51297, Int.negSucc 50821, Int.ofNat 18806, Int.ofNat 4968,
    Int.negSucc 43446, Int.ofNat 76701, Int.negSucc 31980, Int.negSucc 56817, Int.ofNat 76324, Int.negSucc 12248, Int.negSucc 43531, Int.ofNat 36435,
    Int.ofNat 179, Int.negSucc 18238, Int.ofNat 11394, Int.ofNat 557, Int.negSucc 4808, Int.ofNat 2811, Int.negSucc 134, Int.negSucc 809,
    Int.ofNat 556, Int.negSucc 130, Int.negSucc 61, Int.ofNat 71, Int.negSucc 32, Int.ofNat 6, Int.ofNat 2, Int.negSucc 2,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1322057902, Int.ofNat 2669982740, Int.negSucc 2737665943, Int.ofNat 2770928253, Int.negSucc 2597305633, Int.ofNat 2072966698, Int.negSucc 1264349228, Int.ofNat 452139016,
    Int.ofNat 82213650, Int.negSucc 262225388, Int.ofNat 214050063, Int.negSucc 108650454, Int.ofNat 37677712, Int.negSucc 9034277, Int.ofNat 1460585, Int.negSucc 101343,
    Int.negSucc 22534, Int.ofNat 5031, Int.negSucc 21829, Int.ofNat 27100, Int.negSucc 23202, Int.ofNat 29516, Int.negSucc 32618, Int.ofNat 21271,
    Int.negSucc 16855, Int.ofNat 4835, Int.ofNat 13928, Int.negSucc 34483, Int.ofNat 44239, Int.negSucc 45419, Int.ofNat 42617, Int.negSucc 6788,
    Int.negSucc 34761, Int.ofNat 44042, Int.negSucc 31699, Int.ofNat 30118, Int.negSucc 16025, Int.negSucc 20323, Int.ofNat 39373, Int.negSucc 39646,
    Int.ofNat 27130, Int.ofNat 11965, Int.negSucc 54042, Int.ofNat 45191, Int.ofNat 8544, Int.negSucc 42550, Int.ofNat 26415, Int.ofNat 6923,
    Int.negSucc 19310, Int.ofNat 9639, Int.ofNat 2395, Int.negSucc 5643, Int.ofNat 2771, Int.ofNat 229, Int.negSucc 1085, Int.ofNat 639,
    Int.negSucc 101, Int.negSucc 109, Int.ofNat 98, Int.negSucc 38, Int.ofNat 3, Int.ofNat 5, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 248074826, Int.negSucc 480710030, Int.ofNat 433299100, Int.negSucc 350992251, Int.ofNat 234651424, Int.negSucc 100741371, Int.negSucc 16361006, Int.ofNat 83239473,
    Int.negSucc 92355964, Int.ofNat 65503382, Int.negSucc 32965786, Int.ofNat 11865072, Int.negSucc 3001834, Int.ofNat 499441, Int.negSucc 30015, Int.negSucc 34063,
    Int.ofNat 27297, Int.negSucc 38364, Int.ofNat 37605, Int.negSucc 32497, Int.ofNat 26095, Int.negSucc 12926, Int.ofNat 696, Int.ofNat 19153,
    Int.negSucc 26027, Int.ofNat 39162, Int.negSucc 37202, Int.ofNat 29749, Int.negSucc 11512, Int.negSucc 8328, Int.ofNat 28463, Int.negSucc 44116,
    Int.ofNat 36800, Int.negSucc 13846, Int.negSucc 5254, Int.ofNat 18884, Int.negSucc 34439, Int.ofNat 32986, Int.negSucc 13261, Int.negSucc 9679,
    Int.ofNat 29491, Int.negSucc 36682, Int.ofNat 15410, Int.ofNat 21054, Int.negSucc 34733, Int.ofNat 14361, Int.ofNat 11960, Int.negSucc 17955,
    Int.ofNat 6776, Int.ofNat 4036, Int.negSucc 5928, Int.ofNat 2434, Int.ofNat 615, Int.negSucc 1294, Int.ofNat 677, Int.negSucc 58,
    Int.negSucc 156, Int.ofNat 122, Int.negSucc 43, Int.ofNat 0, Int.ofNat 9, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 7643235, Int.ofNat 12570284, Int.negSucc 4911428, Int.negSucc 6156831, Int.ofNat 17883140, Int.negSucc 26504855, Int.ofNat 28791184, Int.negSucc 24290178,
    Int.ofNat 15981851, Int.negSucc 8054318, Int.ofNat 3016342, Int.negSucc 797306, Int.ofNat 140460, Int.negSucc 5999, Int.negSucc 2207, Int.ofNat 960,
    Int.ofNat 6443, Int.negSucc 7819, Int.ofNat 14792, Int.negSucc 18571, Int.ofNat 21158, Int.negSucc 23925, Int.ofNat 21466, Int.negSucc 18242,
    Int.ofNat 9086, Int.negSucc 90, Int.negSucc 12987, Int.ofNat 23187, Int.negSucc 30166, Int.ofNat 28966, Int.negSucc 21866, Int.ofNat 5184,
    Int.ofNat 14325, Int.negSucc 26414, Int.ofNat 27832, Int.negSucc 21737, Int.ofNat 8725, Int.ofNat 11378, Int.negSucc 24470, Int.ofNat 25235,
    Int.negSucc 14516, Int.negSucc 5606, Int.ofNat 23792, Int.negSucc 22871, Int.ofNat 3251, Int.ofNat 14303, Int.negSucc 14616, Int.ofNat 3419,
    Int.ofNat 5209, Int.negSucc 5639, Int.ofNat 1847, Int.ofNat 981, Int.negSucc 1410, Int.ofNat 659, Int.negSucc 4, Int.negSucc 198,
    Int.ofNat 140, Int.negSucc 45, Int.negSucc 3, Int.ofNat 12, Int.negSucc 8, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3948216, Int.ofNat 7981661, Int.negSucc 8153152, Int.ofNat 8185593, Int.negSucc 7787086, Int.ofNat 6745778, Int.negSucc 5109138, Int.ofNat 3247532,
    Int.negSucc 1660980, Int.ofNat 653230, Int.negSucc 191176, Int.ofNat 45878, Int.negSucc 19578, Int.ofNat 19859, Int.negSucc 24813, Int.ofNat 27460,
    Int.negSucc 28986, Int.ofNat 28096, Int.negSucc 25071, Int.ofNat 19271, Int.negSucc 11269, Int.ofNat 1903, Int.ofNat 8283, Int.negSucc 17502,
    Int.ofNat 23874, Int.negSucc 26938, Int.ofNat 24548, Int.negSucc 17403, Int.ofNat 6195, Int.ofNat 6956, Int.negSucc 17753, Int.ofNat 24955,
    Int.negSucc 23001, Int.ofNat 13323, Int.negSucc 483, Int.negSucc 11930, Int.ofNat 20346, Int.negSucc 20381, Int.ofNat 10499, Int.ofNat 3282,
    Int.negSucc 14981, Int.ofNat 18765, Int.negSucc 10493, Int.negSucc 4679, Int.ofNat 13758, Int.negSucc 10116, Int.ofNat 249, Int.ofNat 5717,
    Int.negSucc 4848, Int.ofNat 1108, Int.ofNat 1278, Int.negSucc 1422, Int.ofNat 587, Int.ofNat 58, Int.negSucc 231, Int.ofNat 151,
    Int.negSucc 44, Int.negSucc 7, Int.ofNat 15, Int.negSucc 9, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 922220, Int.negSucc 1806865, Int.ofNat 1692044, Int.negSucc 1495256, Int.ofNat 1222205, Int.negSucc 898508, Int.ofNat 575149, Int.negSucc 309734,
    Int.ofNat 138060, Int.negSucc 54155, Int.ofNat 24999, Int.negSucc 17655, Int.ofNat 15439, Int.negSucc 13341, Int.ofNat 10278, Int.negSucc 6388,
    Int.ofNat 1549, Int.ofNat 3500, Int.negSucc 9036, Int.ofNat 13664, Int.negSucc 17515, Int.ofNat 19152, Int.negSucc 18645, Int.ofNat 15193,
    Int.negSucc 9181, Int.ofNat 1478, Int.ofNat 7200, Int.negSucc 14347, Int.ofNat 18933, Int.negSucc 18849, Int.ofNat 14081, Int.negSucc 5380,
    Int.negSucc 5301, Int.ofNat 13702, Int.negSucc 17172, Int.ofNat 14937, Int.negSucc 7302, Int.negSucc 3333, Int.ofNat 11895, Int.negSucc 14381,
    Int.ofNat 10009, Int.negSucc 638, Int.negSucc 8491, Int.ofNat 10927, Int.negSucc 5440, Int.negSucc 2168, Int.ofNat 5505, Int.negSucc 3710,
    Int.ofNat 343, Int.ofNat 1463, Int.negSucc 1329, Int.ofNat 469, Int.ofNat 122, Int.negSucc 252, Int.ofNat 152, Int.negSucc 40,
    Int.negSucc 11, Int.ofNat 18, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 126426, Int.ofNat 244165, Int.negSucc 219530, Int.ofNat 181688, Int.negSucc 136597, Int.ofNat 91041, Int.negSucc 52940, Int.ofNat 26182,
    Int.negSucc 11388, Int.ofNat 3849, Int.negSucc 119, Int.negSucc 3388, Int.ofNat 6325, Int.negSucc 9812, Int.ofNat 12493, Int.negSucc 15138,
    Int.ofNat 16429, Int.negSucc 16879, Int.ofNat 15611, Int.negSucc 12827, Int.ofNat 8569, Int.negSucc 2904, Int.negSucc 3030, Int.ofNat 9102,
    Int.negSucc 13462, Int.ofNat 15987, Int.negSucc 15304, Int.ofNat 11674, Int.negSucc 5495, Int.negSucc 2078, Int.ofNat 8928, Int.negSucc 13513,
    Int.ofNat 14015, Int.negSucc 10199, Int.ofNat 3381, Int.ofNat 4196, Int.negSucc 10026, Int.ofNat 11645, Int.negSucc 8251, Int.ofNat 1639,
    Int.ofNat 5052, Int.negSucc 8568, Int.ofNat 6928, Int.negSucc 1469, Int.negSucc 3524, Int.ofNat 4678, Int.negSucc 2433, Int.negSucc 323,
    Int.ofNat 1510, Int.negSucc 1148, Int.ofNat 324, Int.ofNat 179, Int.negSucc 258, Int.ofNat 144, Int.negSucc 33, Int.negSucc 15,
    Int.ofNat 20, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p8 : List (List Int) := [
  [
    Int.ofNat 7082, Int.negSucc 13157, Int.ofNat 9837, Int.negSucc 5378, Int.ofNat 190, Int.ofNat 4267, Int.negSucc 7796, Int.ofNat 9748,
    Int.negSucc 10807, Int.ofNat 11014, Int.negSucc 10949, Int.ofNat 10416, Int.negSucc 9519, Int.ofNat 8130, Int.negSucc 6168, Int.ofNat 3790,
    Int.negSucc 815, Int.negSucc 2246, Int.ofNat 5596, Int.negSucc 8401, Int.ofNat 10803, Int.negSucc 11900, Int.ofNat 11792, Int.negSucc 9965,
    Int.ofNat 6645, Int.negSucc 2186, Int.negSucc 2905, Int.ofNat 7398, Int.negSucc 10652, Int.ofNat 11437, Int.negSucc 9664, Int.ofNat 5428,
    Int.ofNat 187, Int.negSucc 5498, Int.ofNat 8885, Int.negSucc 9196, Int.ofNat 6365, Int.negSucc 1343, Int.negSucc 3687, Int.ofNat 6583,
    Int.negSucc 6221, Int.ofNat 2970, Int.ofNat 1236, Int.negSucc 3808, Int.ofNat 3461, Int.negSucc 1224, Int.negSucc 802, Int.ofNat 1418,
    Int.negSucc 908, Int.ofNat 172, Int.ofNat 222, Int.negSucc 250, Int.ofNat 128, Int.negSucc 23, Int.negSucc 19, Int.ofNat 21,
    Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4102, Int.negSucc 8177, Int.ofNat 8341, Int.negSucc 8312, Int.ofNat 8303, Int.negSucc 7830, Int.ofNat 7269, Int.negSucc 6088,
    Int.ofNat 4908, Int.negSucc 3064, Int.ofNat 1365, Int.ofNat 1012, Int.negSucc 3061, Int.ofNat 5644, Int.negSucc 7613, Int.ofNat 9725,
    Int.negSucc 10885, Int.ofNat 11604, Int.negSucc 11148, Int.ofNat 9719, Int.negSucc 7278, Int.ofNat 3793, Int.negSucc 48, Int.negSucc 4048,
    Int.ofNat 7202, Int.negSucc 9476, Int.ofNat 9854, Int.negSucc 8507, Int.ofNat 5481, Int.negSucc 1318, Int.negSucc 2866, Int.ofNat 6267,
    Int.negSucc 7769, Int.ofNat 7063, Int.negSucc 4333, Int.ofNat 488, Int.ofNat 3171, Int.negSucc 5324, Int.ofNat 5198, Int.negSucc 3037,
    Int.negSucc 41, Int.ofNat 2533, Int.negSucc 3261, Int.ofNat 2134, Int.negSucc 247, Int.negSucc 1050, Int.ofNat 1213, Int.negSucc 643,
    Int.ofNat 33, Int.ofNat 245, Int.negSucc 229, Int.ofNat 107, Int.negSucc 12, Int.negSucc 22, Int.ofNat 21, Int.negSucc 11,
    Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2189, Int.negSucc 4318, Int.ofNat 4516, Int.negSucc 4602, Int.ofNat 4936, Int.negSucc 5164, Int.ofNat 5591, Int.negSucc 5896,
    Int.ofNat 6296, Int.negSucc 6539, Int.ofNat 6727, Int.negSucc 6716, Int.ofNat 6461, Int.negSucc 5973, Int.ofNat 5058, Int.negSucc 3927,
    Int.ofNat 2286, Int.negSucc 562, Int.negSucc 1539, Int.ofNat 3424, Int.negSucc 5278, Int.ofNat 6495, Int.negSucc 7111, Int.ofNat 6779,
    Int.negSucc 5475, Int.ofNat 3378, Int.negSucc 583, Int.negSucc 2187, Int.ofNat 4667, Int.negSucc 6036, Int.ofNat 6132, Int.negSucc 4762,
    Int.ofNat 2280, Int.ofNat 606, Int.negSucc 3121, Int.ofNat 4432, Int.negSucc 4225, Int.ofNat 2603, Int.negSucc 308, Int.negSucc 1707,
    Int.ofNat 2648, Int.negSucc 2258, Int.ofNat 951, Int.ofNat 406, Int.negSucc 1078, Int.ofNat 936, Int.negSucc 389, Int.negSucc 75,
    Int.ofNat 247, Int.negSucc 197, Int.ofNat 82, Int.negSucc 2, Int.negSucc 24, Int.ofNat 21, Int.negSucc 10, Int.ofNat 3,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3954, Int.ofNat 7810, Int.negSucc 7781, Int.ofNat 7531, Int.negSucc 7350, Int.ofNat 6878, Int.negSucc 6478, Int.ofNat 5684,
    Int.negSucc 4975, Int.ofNat 3772, Int.negSucc 2697, Int.ofNat 1081, Int.ofNat 314, Int.negSucc 2172, Int.ofNat 3656, Int.negSucc 5346,
    Int.ofNat 6469, Int.negSucc 7383, Int.ofNat 7594, Int.negSucc 7170, Int.ofNat 6109, Int.negSucc 4246, Int.ofNat 2135, Int.ofNat 455,
    Int.negSucc 2646, Int.ofNat 4575, Int.negSucc 5536, Int.ofNat 5571, Int.negSucc 4607, Int.ofNat 2753, Int.negSucc 581, Int.negSucc 1617,
    Int.ofNat 3159, Int.negSucc 3782, Int.ofNat 3327, Int.negSucc 1985, Int.ofNat 246, Int.ofNat 1300, Int.negSucc 2124, Int.ofNat 2021,
    Int.negSucc 1178, Int.ofNat 79, Int.ofNat 728, Int.negSucc 938, Int.ofNat 639, Int.negSucc 173, Int.negSucc 147, Int.ofNat 230,
    Int.negSucc 158, Int.ofNat 56, Int.ofNat 6, Int.negSucc 24, Int.ofNat 19, Int.negSucc 9, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 99, Int.ofNat 185, Int.negSucc 333, Int.ofNat 459, Int.negSucc 734, Int.ofNat 1004, Int.negSucc 1387, Int.ofNat 1791,
    Int.negSucc 2240, Int.ofNat 2730, Int.negSucc 3159, Int.ofNat 3628, Int.negSucc 3891, Int.ofNat 4165, Int.negSucc 4071, Int.ofNat 3939,
    Int.negSucc 3326, Int.ofNat 2640, Int.negSucc 1500, Int.ofNat 333, Int.ofNat 1039, Int.negSucc 2272, Int.ofNat 3276, Int.negSucc 3906,
    Int.ofNat 3901, Int.negSucc 3416, Int.ofNat 2253, Int.negSucc 846, Int.negSucc 759, Int.ofNat 2068, Int.negSucc 2889, Int.ofNat 3008,
    Int.negSucc 2395, Int.ofNat 1292, Int.ofNat 35, Int.negSucc 1137, Int.ofNat 1752, Int.negSucc 1708, Int.ofNat 1128, Int.negSucc 296,
    Int.negSucc 425, Int.ofNat 776, Int.negSucc 703, Int.ofNat 366, Int.negSucc 14, Int.negSucc 180, Int.ofNat 197, Int.negSucc 118,
    Int.ofNat 33, Int.ofNat 13, Int.negSucc 24, Int.ofNat 17, Int.negSucc 7, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2651, Int.negSucc 5230, Int.ofNat 5264, Int.negSucc 5138, Int.ofNat 5115, Int.negSucc 4890, Int.ofNat 4762, Int.negSucc 4370,
    Int.ofNat 4068, Int.negSucc 3440, Int.ofNat 2902, Int.negSucc 2005, Int.ofNat 1219, Int.negSucc 112, Int.negSucc 834, Int.ofNat 1955,
    Int.negSucc 2841, Int.ofNat 3645, Int.negSucc 4146, Int.ofNat 4281, Int.negSucc 4115, Int.ofNat 3418, Int.negSucc 2550, Int.ofNat 1257,
    Int.negSucc 44, Int.negSucc 1214, Int.ofNat 2134, Int.negSucc 2665, Int.ofNat 2759, Int.negSucc 2302, Int.ofNat 1564, Int.negSucc 546,
    Int.negSucc 406, Int.ofNat 1146, Int.negSucc 1507, Int.ofNat 1410, Int.negSucc 965, Int.ofNat 329, Int.ofNat 252, Int.negSucc 602,
    Int.ofNat 645, Int.negSucc 444, Int.ofNat 149, Int.ofNat 84, Int.negSucc 180, Int.ofNat 155, Int.negSucc 80, Int.ofNat 14,
    Int.ofNat 17, Int.negSucc 22, Int.ofNat 14, Int.negSucc 6, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1240, Int.ofNat 2462, Int.negSucc 2384, Int.ofNat 2256, Int.negSucc 2078, Int.ofNat 1815, Int.negSucc 1526, Int.ofNat 1103,
    Int.negSucc 695, Int.ofNat 105, Int.ofNat 397, Int.negSucc 1106, Int.ofNat 1625, Int.negSucc 2325, Int.ofNat 2711, Int.negSucc 3186,
    Int.ofNat 3244, Int.negSucc 3257, Int.ofNat 2843, Int.negSucc 2271, Int.ofNat 1429, Int.negSucc 433, Int.negSucc 511, Int.ofNat 1458,
    Int.negSucc 2008, Int.ofNat 2354, Int.negSucc 2172, Int.ofNat 1726, Int.negSucc 973, Int.ofNat 142, Int.ofNat 581, Int.negSucc 1105,
    Int.ofNat 1270, Int.negSucc 1145, Int.ofNat 757, Int.negSucc 270, Int.negSucc 185, Int.ofNat 475, Int.negSucc 552, Int.ofNat 436,
    Int.negSucc 217, Int.ofNat 1, Int.ofNat 129, Int.negSucc 157, Int.ofNat 112, Int.negSucc 47, Int.ofNat 0, Int.ofNat 19,
    Int.negSucc 19, Int.ofNat 11, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 980, Int.ofNat 1923, Int.negSucc 1979, Int.ofNat 1956, Int.negSucc 2022, Int.ofNat 1998, Int.negSucc 2051, Int.ofNat 2001,
    Int.negSucc 2007, Int.ofNat 1896, Int.negSucc 1812, Int.ofNat 1606, Int.negSucc 1394, Int.ofNat 1075, Int.negSucc 724, Int.ofNat 314,
    Int.ofNat 134, Int.negSucc 554, Int.ofNat 992, Int.negSucc 1291, Int.ofNat 1562, Int.negSucc 1607, Int.ofNat 1572, Int.negSucc 1311,
    Int.ofNat 954, Int.negSucc 487, Int.negSucc 25, Int.ofNat 458, Int.negSucc 836, Int.ofNat 988, Int.negSucc 1003, Int.ofNat 803,
    Int.negSucc 490, Int.ofNat 133, Int.ofNat 198, Int.negSucc 400, Int.ofNat 468, Int.negSucc 389, Int.ofNat 229, Int.negSucc 52,
    Int.negSucc 78, Int.ofNat 133, Int.negSucc 121, Int.ofNat 72, Int.negSucc 22, Int.negSucc 8, Int.ofNat 19, Int.negSucc 16,
    Int.ofNat 9, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc4_p9 : List (List Int) := [
  [
    Int.ofNat 1421, Int.negSucc 2807, Int.ofNat 2791, Int.negSucc 2694, Int.ofNat 2619, Int.negSucc 2434, Int.ofNat 2282, Int.negSucc 1976,
    Int.ofNat 1722, Int.negSucc 1271, Int.ofNat 906, Int.negSucc 321, Int.negSucc 125, Int.ofNat 769, Int.negSucc 1210, Int.ofNat 1762,
    Int.negSucc 2054, Int.ofNat 2319, Int.negSucc 2317, Int.ofNat 2150, Int.negSucc 1805, Int.ofNat 1238, Int.negSucc 679, Int.negSucc 20,
    Int.ofNat 512, Int.negSucc 972, Int.ofNat 1144, Int.negSucc 1151, Int.ofNat 974, Int.negSucc 647, Int.ofNat 325, Int.ofNat 19,
    Int.negSucc 246, Int.ofNat 386, Int.negSucc 410, Int.ofNat 338, Int.negSucc 212, Int.ofNat 69, Int.ofNat 43, Int.negSucc 105,
    Int.ofNat 113, Int.negSucc 83, Int.ofNat 40, Int.negSucc 5, Int.negSucc 13, Int.ofNat 17, Int.negSucc 12, Int.ofNat 6,
    Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 461, Int.ofNat 923, Int.negSucc 880, Int.ofNat 830, Int.negSucc 743, Int.ofNat 634, Int.negSucc 503, Int.ofNat 325,
    Int.negSucc 151, Int.negSucc 93, Int.ofNat 294, Int.negSucc 581, Int.ofNat 770, Int.negSucc 1042, Int.ofNat 1155, Int.negSucc 1323,
    Int.ofNat 1287, Int.negSucc 1262, Int.ofNat 1040, Int.negSucc 792, Int.ofNat 434, Int.negSucc 49, Int.negSucc 292, Int.ofNat 618,
    Int.negSucc 760, Int.ofNat 840, Int.negSucc 708, Int.ofNat 526, Int.negSucc 249, Int.negSucc 8, Int.ofNat 206, Int.negSucc 329,
    Int.ofNat 337, Int.negSucc 287, Int.ofNat 178, Int.negSucc 69, Int.negSucc 26, Int.ofNat 81, Int.negSucc 97, Int.ofNat 81,
    Int.negSucc 49, Int.ofNat 16, Int.ofNat 5, Int.negSucc 14, Int.ofNat 14, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 444, Int.ofNat 868, Int.negSucc 888, Int.ofNat 866, Int.negSucc 882, Int.ofNat 852, Int.negSucc 855, Int.ofNat 805,
    Int.negSucc 783, Int.ofNat 700, Int.negSucc 638, Int.ofNat 516, Int.negSucc 407, Int.ofNat 249, Int.negSucc 99, Int.negSucc 71,
    Int.ofNat 234, Int.negSucc 374, Int.ofNat 503, Int.negSucc 563, Int.ofNat 608, Int.negSucc 558, Int.ofNat 498, Int.negSucc 359,
    Int.ofNat 221, Int.negSucc 63, Int.negSucc 82, Int.ofNat 182, Int.negSucc 263, Int.ofNat 268, Int.negSucc 255, Int.ofNat 189,
    Int.negSucc 114, Int.ofNat 38, Int.ofNat 31, Int.negSucc 68, Int.ofNat 85, Int.negSucc 73, Int.ofNat 50, Int.negSucc 23,
    Int.ofNat 1, Int.ofNat 10, Int.negSucc 13, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 644, Int.negSucc 1272, Int.ofNat 1263, Int.negSucc 1215, Int.ofNat 1177, Int.negSucc 1086, Int.ofNat 1011, Int.negSucc 863,
    Int.ofNat 743, Int.negSucc 529, Int.ofNat 361, Int.negSucc 90, Int.negSucc 106, Int.ofNat 396, Int.negSucc 580, Int.ofNat 817,
    Int.negSucc 923, Int.ofNat 1022, Int.negSucc 994, Int.ofNat 898, Int.negSucc 731, Int.ofNat 473, Int.negSucc 240, Int.negSucc 47,
    Int.ofNat 221, Int.negSucc 384, Int.ofNat 416, Int.negSucc 394, Int.ofNat 313, Int.negSucc 189, Int.ofNat 95, Int.ofNat 3,
    Int.negSucc 51, Int.ofNat 80, Int.negSucc 83, Int.ofNat 69, Int.negSucc 49, Int.ofNat 25, Int.negSucc 6, Int.negSucc 5,
    Int.ofNat 11, Int.negSucc 10, Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 375, Int.ofNat 745, Int.negSucc 726, Int.ofNat 694, Int.negSucc 651, Int.ofNat 584, Int.negSucc 514, Int.ofNat 404,
    Int.negSucc 306, Int.ofNat 151, Int.negSucc 30, Int.negSucc 157, Int.ofNat 281, Int.negSucc 469, Int.ofNat 561, Int.negSucc 695,
    Int.ofNat 711, Int.negSucc 736, Int.ofNat 648, Int.negSucc 538, Int.ofNat 368, Int.negSucc 165, Int.negSucc 9, Int.ofNat 197,
    Int.negSucc 282, Int.ofNat 352, Int.negSucc 312, Int.ofNat 251, Int.negSucc 148, Int.ofNat 46, Int.ofNat 22, Int.negSucc 73,
    Int.ofNat 78, Int.negSucc 72, Int.ofNat 49, Int.negSucc 28, Int.ofNat 9, Int.ofNat 2, Int.negSucc 8, Int.ofNat 9,
    Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 59, Int.negSucc 121, Int.ofNat 109, Int.negSucc 101, Int.ofNat 81, Int.negSucc 61, Int.ofNat 33, Int.negSucc 1,
    Int.negSucc 32, Int.ofNat 75, Int.negSucc 109, Int.ofNat 158, Int.negSucc 184, Int.ofNat 226, Int.negSucc 230, Int.ofNat 250,
    Int.negSucc 223, Int.ofNat 207, Int.negSucc 147, Int.ofNat 96, Int.negSucc 23, Int.negSucc 40, Int.ofNat 93, Int.negSucc 136,
    Int.ofNat 139, Int.negSucc 136, Int.ofNat 93, Int.negSucc 56, Int.ofNat 5, Int.ofNat 27, Int.negSucc 46, Int.ofNat 51,
    Int.negSucc 40, Int.ofNat 27, Int.negSucc 10, Int.ofNat 1, Int.ofNat 6, Int.negSucc 7, Int.ofNat 7, Int.negSucc 5,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 104, Int.negSucc 203, Int.ofNat 206, Int.negSucc 198, Int.ofNat 198, Int.negSucc 186, Int.ofNat 181, Int.negSucc 162,
    Int.ofNat 150, Int.negSucc 123, Int.ofNat 102, Int.negSucc 66, Int.ofNat 37, Int.ofNat 3, Int.negSucc 36, Int.ofNat 74,
    Int.negSucc 103, Int.ofNat 125, Int.negSucc 138, Int.ofNat 134, Int.negSucc 126, Int.ofNat 97, Int.negSucc 71, Int.ofNat 32,
    Int.negSucc 2, Int.negSucc 26, Int.ofNat 43, Int.negSucc 48, Int.ofNat 49, Int.negSucc 36, Int.ofNat 27, Int.negSucc 13,
    Int.ofNat 4, Int.ofNat 2, Int.negSucc 6, Int.ofNat 7, Int.negSucc 7, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 128, Int.ofNat 253, Int.negSucc 250, Int.ofNat 239, Int.negSucc 230, Int.ofNat 210, Int.negSucc 193, Int.ofNat 160,
    Int.negSucc 134, Int.ofNat 88, Int.negSucc 53, Int.negSucc 3, Int.ofNat 42, Int.negSucc 101, Int.ofNat 135, Int.negSucc 180,
    Int.ofNat 196, Int.negSucc 210, Int.ofNat 197, Int.negSucc 171, Int.ofNat 132, Int.negSucc 76, Int.ofNat 29, Int.ofNat 26,
    Int.negSucc 54, Int.ofNat 80, Int.negSucc 78, Int.ofNat 67, Int.negSucc 47, Int.ofNat 22, Int.negSucc 7, Int.negSucc 6,
    Int.ofNat 9, Int.negSucc 10, Int.ofNat 8, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_LL_ccc4_M : List (List Int) := st_LL_ccc4_p0 ++ st_LL_ccc4_p1 ++ st_LL_ccc4_p2 ++ st_LL_ccc4_p3 ++ st_LL_ccc4_p4 ++ st_LL_ccc4_p5 ++ st_LL_ccc4_p6 ++ st_LL_ccc4_p7 ++ st_LL_ccc4_p8 ++ st_LL_ccc4_p9
def st_LL_ccc4 : List (List Int) × Nat := (st_LL_ccc4_M, 1425934891892846)
private theorem cert_LL_ccc4_s0 :
    bsCheckConv80Slice (bsPrepC2 true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 0 (st_LL_ccc4).1 1308218342812064 = true := by decide +kernel
private theorem cert_LL_ccc4_s1 :
    bsCheckConv80Slice (bsPrepC2 true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 16 (st_LL_ccc4).1 54277581589 = true := by decide +kernel
private theorem cert_LL_ccc4_s2 :
    bsCheckConv80Slice (bsPrepC2 true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 32 (st_LL_ccc4).1 7183682323 = true := by decide +kernel
private theorem cert_LL_ccc4_s3 :
    bsCheckConv80Slice (bsPrepC2 true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 48 (st_LL_ccc4).1 32771642 = true := by decide +kernel
private theorem cert_LL_ccc4_s4 :
    bsCheckConv80Slice (bsPrepC2 true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) 64 (st_LL_ccc4).1 165975 = true := by decide +kernel
private theorem cert_LL_ccc4_sj :
    bsCheckConv80Join (bsPrepC2 true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_ccc4 1308218342812064 54277581589 7183682323 32771642 165975 = true := by decide +kernel

theorem cert_LL_ccc4 :
    bTube2DEq (fStageC2Chunk true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc4 = true :=
  cert_fStageC2Chunk_split5 true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs st_LL_ccc4
    1308218342812064 54277581589 7183682323 32771642 165975 cert_LL_ccc4_s0 cert_LL_ccc4_s1 cert_LL_ccc4_s2 cert_LL_ccc4_s3 cert_LL_ccc4_s4 cert_LL_ccc4_sj

end TruthMines.UnconditionalPrimeGaps

import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_Cd_l3a3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l3a_c4_fst_p0 : List (List Int) := [
  [
    Int.negSucc 20236990685705, Int.ofNat 16806559879747, Int.ofNat 20977644354567, Int.negSucc 25703080310294, Int.ofNat 2972653852409, Int.ofNat 11407541619309, Int.negSucc 6737988325958, Int.negSucc 1681053844505,
    Int.ofNat 3450657940160, Int.negSucc 1290662834282, Int.negSucc 226928963354, Int.ofNat 407676718961, Int.negSucc 189491448815, Int.ofNat 51878511277, Int.negSucc 9485129754, Int.ofNat 1141062677,
    Int.negSucc 82652136, Int.ofNat 18680849, Int.ofNat 49218884, Int.negSucc 20137352, Int.negSucc 38792963, Int.ofNat 19815965, Int.ofNat 4585523, Int.negSucc 22809745,
    Int.ofNat 9793588, Int.ofNat 23276353, Int.negSucc 5691424, Int.negSucc 17831506, Int.negSucc 1246183, Int.ofNat 10261804, Int.ofNat 4278351, Int.negSucc 4503094,
    Int.negSucc 4182641, Int.ofNat 1461101, Int.ofNat 3065104, Int.negSucc 327426, Int.negSucc 2023624, Int.ofNat 117925, Int.ofNat 1274729, Int.negSucc 190676,
    Int.negSucc 723363, Int.ofNat 258352, Int.ofNat 311056, Int.negSucc 248977, Int.negSucc 57248, Int.ofNat 153561, Int.negSucc 44122, Int.negSucc 39808,
    Int.ofNat 48907, Int.negSucc 7833, Int.negSucc 17825, Int.ofNat 22806, Int.ofNat 94, Int.negSucc 32583, Int.ofNat 61584, Int.negSucc 75034
],
  [
    Int.negSucc 35255943299037, Int.ofNat 27119914015878, Int.ofNat 39375148060654, Int.negSucc 42631257374659, Int.ofNat 49102127892, Int.ofNat 21271058478237, Int.negSucc 8852658495327, Int.negSucc 5555932807027,
    Int.ofNat 6233541640050, Int.negSucc 1309659769967, Int.negSucc 1128620976605, Int.ofNat 1001612118382, Int.negSucc 402715447225, Int.ofNat 102285590830, Int.negSucc 17726546471, Int.ofNat 1997231565,
    Int.negSucc 189613414, Int.negSucc 23066277, Int.ofNat 136949577, Int.negSucc 43041612, Int.negSucc 104350250, Int.ofNat 134041014, Int.ofNat 63229942, Int.negSucc 134412642,
    Int.negSucc 51854801, Int.ofNat 78908547, Int.ofNat 42752714, Int.negSucc 28343288, Int.negSucc 27011459, Int.ofNat 3114731, Int.ofNat 12524817, Int.ofNat 4006458,
    Int.negSucc 3992231, Int.negSucc 3891939, Int.ofNat 443019, Int.ofNat 2388319, Int.ofNat 525098, Int.negSucc 1282427, Int.negSucc 562180, Int.ofNat 739805,
    Int.ofNat 394649, Int.negSucc 526262, Int.negSucc 180748, Int.ofNat 373910, Int.negSucc 30940, Int.negSucc 198277, Int.ofNat 124941, Int.ofNat 40716,
    Int.negSucc 79187, Int.ofNat 39351, Int.ofNat 12378, Int.negSucc 16938, Int.ofNat 8305, Int.negSucc 5900, Int.ofNat 24535, Int.negSucc 42828
],
  [
    Int.negSucc 37430615914042, Int.ofNat 28479096739317, Int.ofNat 42214534457970, Int.negSucc 44948321485940, Int.negSucc 693709080251, Int.ofNat 22786313758701, Int.negSucc 8979017921513, Int.negSucc 6281004414943,
    Int.ofNat 6650767621730, Int.negSucc 1254231708816, Int.negSucc 1304729635549, Int.ofNat 1105721558201, Int.negSucc 438107660292, Int.ofNat 110324878382, Int.negSucc 18984931828, Int.ofNat 2120118351,
    Int.negSucc 206296514, Int.negSucc 35101207, Int.ofNat 143975406, Int.negSucc 38821629, Int.negSucc 110915669, Int.ofNat 146731423, Int.ofNat 75093554, Int.negSucc 148059344,
    Int.negSucc 66158888, Int.ofNat 83821961, Int.ofNat 53246001, Int.negSucc 26733228, Int.negSucc 31790514, Int.negSucc 121791, Int.ofNat 13430520, Int.ofNat 6408508,
    Int.negSucc 3314710, Int.negSucc 5166396, Int.negSucc 513349, Int.ofNat 2973109, Int.ofNat 1303069, Int.negSucc 1580458, Int.negSucc 1089588, Int.ofNat 954278,
    Int.ofNat 703172, Int.negSucc 716134, Int.negSucc 311757, Int.ofNat 526660, Int.negSucc 21792, Int.negSucc 284306, Int.ofNat 163713, Int.ofNat 59927,
    Int.negSucc 109461, Int.ofNat 49459, Int.ofNat 20259, Int.negSucc 27500, Int.ofNat 10463, Int.ofNat 2221, Int.ofNat 11555, Int.negSucc 29556
],
  [
    Int.negSucc 47314430775068, Int.ofNat 38754488696090, Int.ofNat 49752300502730, Int.negSucc 59555875397963, Int.ofNat 5665966074553, Int.ofNat 27021140724183, Int.negSucc 15031004220765, Int.negSucc 4589132568887,
    Int.ofNat 8124710725296, Int.negSucc 2783528923533, Int.negSucc 713723065231, Int.ofNat 1025973967032, Int.negSucc 461193079215, Int.ofNat 124268109597, Int.negSucc 22454102211, Int.ofNat 2667867613,
    Int.negSucc 201091039, Int.ofNat 25759679, Int.ofNat 107016890, Int.negSucc 32933620, Int.negSucc 86167943, Int.ofNat 48402470, Int.ofNat 21779325, Int.negSucc 56937677,
    Int.ofNat 5788106, Int.ofNat 50947413, Int.negSucc 1591755, Int.negSucc 34437325, Int.negSucc 6937290, Int.ofNat 17811813, Int.ofNat 9459023, Int.negSucc 6977171,
    Int.negSucc 7817499, Int.ofNat 1859746, Int.ofNat 5308621, Int.negSucc 187001, Int.negSucc 3364378, Int.ofNat 9289, Int.ofNat 2074685, Int.negSucc 212047,
    Int.negSucc 1158848, Int.ofNat 351370, Int.ofNat 493616, Int.negSucc 356337, Int.negSucc 103031, Int.ofNat 225625, Int.negSucc 51156, Int.negSucc 61048,
    Int.ofNat 68932, Int.negSucc 5783, Int.negSucc 27507, Int.ofNat 33901, Int.ofNat 5433, Int.negSucc 63357, Int.ofNat 120698, Int.negSucc 151196
],
  [
    Int.negSucc 47181430035800, Int.ofNat 37564867418250, Int.ofNat 51027785959118, Int.negSucc 58313231596798, Int.ofNat 3082327920864, Int.ofNat 27644660297637, Int.negSucc 13544067132947, Int.negSucc 5891701010109,
    Int.ofNat 8213416157555, Int.negSucc 2306031125933, Int.negSucc 1078645126006, Int.ofNat 1168904507569, Int.negSucc 496230781150, Int.ofNat 129877352153, Int.negSucc 22982459067, Int.ofNat 2663158139,
    Int.negSucc 221620308, Int.negSucc 4955746, Int.ofNat 123112435, Int.negSucc 28211529, Int.negSucc 99026906, Int.ofNat 87544522, Int.ofNat 49532398, Int.negSucc 95435951,
    Int.negSucc 30097327, Int.ofNat 64249072, Int.ofNat 25156583, Int.negSucc 29856506, Int.negSucc 18923959, Int.ofNat 8988854, Int.ofNat 11376735, Int.negSucc 536760,
    Int.negSucc 5691278, Int.negSucc 1496009, Int.ofNat 2558864, Int.ofNat 1318220, Int.negSucc 1162822, Int.negSucc 748270, Int.ofNat 584216, Int.ofNat 344503,
    Int.negSucc 283260, Int.negSucc 156954, Int.ofNat 116704, Int.ofNat 62181, Int.negSucc 68205, Int.negSucc 14270, Int.ofNat 52029, Int.negSucc 5310,
    Int.negSucc 15030, Int.ofNat 20796, Int.negSucc 4979, Int.ofNat 4308, Int.ofNat 9787, Int.negSucc 36360, Int.ofNat 76083, Int.negSucc 103048
],
  [
    Int.negSucc 51444189273959, Int.ofNat 39405903495479, Int.ofNat 57671618035339, Int.negSucc 62035870658914, Int.negSucc 330032511147, Int.ofNat 31147928542688, Int.negSucc 12691171922437, Int.negSucc 8315353736835,
    Int.ofNat 9116488375276, Int.negSucc 1839720499569, Int.negSucc 1703332448205, Int.ofNat 1484049765817, Int.negSucc 593283807863, Int.ofNat 150173525666, Int.negSucc 25900421233, Int.ofNat 2907499135,
    Int.negSucc 270745700, Int.negSucc 50248073, Int.ofNat 150057219, Int.negSucc 19087349, Int.negSucc 121200451, Int.ofNat 143722620, Int.ofNat 92045861, Int.negSucc 152068018,
    Int.negSucc 83376958, Int.ofNat 84509121, Int.ofNat 64647292, Int.negSucc 23811483, Int.negSucc 36719605, Int.negSucc 3544177, Int.ofNat 14389580, Int.ofNat 8709427,
    Int.negSucc 2727555, Int.negSucc 6326266, Int.negSucc 1372668, Int.ofNat 3477201, Int.ofNat 2008422, Int.negSucc 1826120, Int.negSucc 1575117, Int.ofNat 1139099,
    Int.ofNat 994311, Int.negSucc 893589, Int.negSucc 438374, Int.ofNat 674851, Int.negSucc 15787, Int.negSucc 366584, Int.ofNat 204491, Int.ofNat 76731,
    Int.negSucc 138644, Int.ofNat 60347, Int.ofNat 28556, Int.negSucc 40423, Int.ofNat 18860, Int.negSucc 1930, Int.ofNat 19490, Int.negSucc 44737
],
  [
    Int.negSucc 65327706164399, Int.ofNat 52775558005474, Int.ofNat 69653002333226, Int.negSucc 81495901709907, Int.ofNat 6075003633468, Int.ofNat 37785265817280, Int.negSucc 19769780868562, Int.negSucc 7234223797884,
    Int.ofNat 11296948989684, Int.negSucc 3525585726207, Int.negSucc 1234382016137, Int.ofNat 1515582835947, Int.negSucc 661483784088, Int.ofNat 175625005968, Int.negSucc 31353439534, Int.ofNat 3679748274,
    Int.negSucc 283898815, Int.ofNat 5055632, Int.ofNat 112144704, Int.negSucc 5163571, Int.negSucc 97634259, Int.ofNat 42098181, Int.ofNat 43730409, Int.negSucc 60014819,
    Int.negSucc 17071218, Int.ofNat 50216841, Int.ofNat 13407513, Int.negSucc 29625618, Int.negSucc 13198558, Int.ofNat 12861926, Int.ofNat 10460083, Int.negSucc 3798638,
    Int.negSucc 6845790, Int.ofNat 307950, Int.ofNat 4049298, Int.ofNat 466871, Int.negSucc 2356441, Int.negSucc 305325, Int.ofNat 1386086, Int.ofNat 31446,
    Int.negSucc 747034, Int.ofNat 111223, Int.ofNat 314122, Int.negSucc 153021, Int.negSucc 92249, Int.ofNat 111891, Int.ofNat 3758, Int.negSucc 37454,
    Int.ofNat 28869, Int.ofNat 8691, Int.negSucc 15812, Int.ofNat 15792, Int.ofNat 16844, Int.negSucc 68134, Int.ofNat 129595, Int.negSucc 169427
],
  [
    Int.negSucc 67140183594840, Int.ofNat 54397286512758, Int.ofNat 71378911819424, Int.negSucc 83912623252647, Int.ofNat 6616420775416, Int.ofNat 38732067537924, Int.negSucc 20527931381202, Int.negSucc 7244481896666,
    Int.ofNat 11594875095876, Int.negSucc 3692061513374, Int.negSucc 1215157063258, Int.ofNat 1536399786596, Int.negSucc 674555638097, Int.ofNat 179630971394, Int.negSucc 32122225578, Int.ofNat 3778827374,
    Int.negSucc 286152483, Int.ofNat 5692108, Int.ofNat 99111947, Int.ofNat 6534225, Int.negSucc 90365819, Int.ofNat 21952846, Int.ofNat 40840744, Int.negSucc 43016705,
    Int.negSucc 14064664, Int.ofNat 41072866, Int.ofNat 10235399, Int.negSucc 26493304, Int.negSucc 11063566, Int.ofNat 12493720, Int.ofNat 9536381, Int.negSucc 4159195,
    Int.negSucc 6652348, Int.ofNat 645609, Int.ofNat 4136872, Int.ofNat 275533, Int.negSucc 2496722, Int.negSucc 209640, Int.ofNat 1503398, Int.negSucc 27212,
    Int.negSucc 827053, Int.ofNat 163538, Int.ofNat 354703, Int.negSucc 198787, Int.negSucc 98367, Int.ofNat 140352, Int.negSucc 8384, Int.negSucc 45528,
    Int.ofNat 39537, Int.ofNat 5048, Int.negSucc 18288, Int.ofNat 18567, Int.ofNat 17361, Int.negSucc 72185, Int.ofNat 135747, Int.negSucc 176107
]
]

private def cd_HH_l3a_c4_fst_p1 : List (List Int) := [
  [
    Int.negSucc 68356673579525, Int.ofNat 53179380096261, Int.ofNat 75557864333751, Int.negSucc 83239757989212, Int.ofNat 1499481519746, Int.ofNat 40860633194804, Int.negSucc 17953486931716, Int.negSucc 10059142571828,
    Int.ofNat 12033172718229, Int.negSucc 2801553472124, Int.negSucc 1985313827691, Int.ofNat 1861561998462, Int.negSucc 760872441246, Int.ofNat 195034814763, Int.negSucc 33901786624, Int.ofNat 3852887380,
    Int.negSucc 333162319, Int.negSucc 57283049, Int.ofNat 126520392, Int.ofNat 20847370, Int.negSucc 112892437, Int.ofNat 94275787, Int.ofNat 96045617, Int.negSucc 114968577,
    Int.negSucc 86155873, Int.ofNat 64310184, Int.ofNat 63505529, Int.negSucc 15553376, Int.negSucc 34449217, Int.negSucc 5853453, Int.ofNat 12811433, Int.ofNat 8877038,
    Int.negSucc 2012987, Int.negSucc 6020879, Int.negSucc 1599005, Int.ofNat 3204487, Int.ofNat 2053654, Int.negSucc 1666082, Int.negSucc 1576349, Int.ofNat 1062642,
    Int.ofNat 988639, Int.negSucc 858110, Int.negSucc 432916, Int.ofNat 655510, Int.negSucc 19406, Int.negSucc 352545, Int.ofNat 200965, Int.ofNat 69977,
    Int.negSucc 132544, Int.ofNat 58721, Int.ofNat 29063, Int.negSucc 44262, Int.ofNat 28754, Int.negSucc 19924, Int.ofNat 48454, Int.negSucc 83545
],
  [
    Int.negSucc 80155790034766, Int.ofNat 64195924351587, Int.ofNat 86193113716835, Int.negSucc 99433001146854, Int.ofNat 6119642484537, Int.ofNat 46725947755132, Int.negSucc 23506151664210, Int.negSucc 9562709730528,
    Int.ofNat 13922868074132, Int.negSucc 4084288709790, Int.negSucc 1704176959623, Int.ofNat 1935040102088, Int.negSucc 830474016516, Int.ofNat 218572285741, Int.negSucc 38713776620, Int.ofNat 4509290760,
    Int.negSucc 349335566, Int.negSucc 21706433, Int.ofNat 88804302, Int.ofNat 41828292, Int.negSucc 89649803, Int.ofNat 8928647, Int.ofNat 61862461, Int.negSucc 38712712,
    Int.negSucc 40598584, Int.ofNat 32729815, Int.ofNat 27321646, Int.negSucc 15766775, Int.negSucc 16939021, Int.ofNat 4122233, Int.ofNat 9069563, Int.ofNat 505017,
    Int.negSucc 4231671, Int.negSucc 1361192, Int.ofNat 1808543, Int.ofNat 1002955, Int.negSucc 775035, Int.negSucc 535553, Int.ofNat 356266, Int.ofNat 266427,
    Int.negSucc 147100, Int.negSucc 164462, Int.ofNat 54839, Int.ofNat 96708, Int.negSucc 63706, Int.negSucc 31854, Int.ofNat 63566, Int.negSucc 6283,
    Int.negSucc 19410, Int.ofNat 22799, Int.ofNat 581, Int.negSucc 9160, Int.ofNat 30566, Int.negSucc 68124, Int.ofNat 127265, Int.negSucc 174272
],
  [
    Int.negSucc 76849083501183, Int.ofNat 62945385669368, Int.ofNat 80806149920418, Int.negSucc 96719689905419, Int.ofNat 9185569099861, Int.ofNat 43894492971840, Int.negSucc 24403226540244, Int.negSucc 7469318283180,
    Int.ofNat 13205757854338, Int.negSucc 4523707940863, Int.negSucc 1159289896539, Int.ofNat 1666652477727, Int.negSucc 749248219347, Int.ofNat 201851796132, Int.negSucc 36322647608, Int.ofNat 4314799296,
    Int.negSucc 302714582, Int.ofNat 11350804, Int.ofNat 37122430, Int.ofNat 58133232, Int.negSucc 53081589, Int.negSucc 72517058, Int.ofNat 22883389, Int.ofNat 38321625,
    Int.ofNat 4431125, Int.negSucc 2737509, Int.negSucc 7970878, Int.negSucc 11989126, Int.ofNat 892413, Int.ofNat 11466165, Int.ofNat 4313372, Int.negSucc 6552700,
    Int.negSucc 5421311, Int.ofNat 2757351, Int.ofNat 4446958, Int.negSucc 979815, Int.negSucc 3103697, Int.ofNat 469466, Int.ofNat 1993490, Int.negSucc 430631,
    Int.negSucc 1134917, Int.ofNat 454176, Int.ofNat 491254, Int.negSucc 410331, Int.negSucc 101353, Int.ofNat 260030, Int.negSucc 67280, Int.negSucc 75431,
    Int.ofNat 85066, Int.negSucc 12616, Int.negSucc 25880, Int.ofNat 25238, Int.ofNat 25277, Int.negSucc 96934, Int.ofNat 172126, Int.negSucc 219811
],
  [
    Int.negSucc 64199804008631, Int.ofNat 50601006443564, Int.ofNat 70103044205981, Int.negSucc 78824569950930, Int.ofNat 2958359159900, Int.ofNat 37954254504231, Int.negSucc 17733447677245, Int.negSucc 8656458254964,
    Int.ofNat 11238117568555, Int.negSucc 2917404847336, Int.negSucc 1641958847259, Int.ofNat 1659992859950, Int.negSucc 692634545588, Int.ofNat 179565172653, Int.negSucc 31411502529, Int.ofNat 3607931353,
    Int.negSucc 288766938, Int.negSucc 49926265, Int.ofNat 44346980, Int.ofNat 69931653, Int.negSucc 57311597, Int.negSucc 6774916, Int.ofNat 67869663, Int.negSucc 22820603,
    Int.negSucc 61951046, Int.ofNat 11893918, Int.ofNat 41198832, Int.ofNat 3484177, Int.negSucc 19500239, Int.negSucc 8508042, Int.ofNat 5701989, Int.ofNat 6770083,
    Int.ofNat 252117, Int.negSucc 3794186, Int.negSucc 1814568, Int.ofNat 1807594, Int.ofNat 1715651, Int.negSucc 909484, Int.negSucc 1228972, Int.ofNat 630934,
    Int.ofNat 749312, Int.negSucc 557809, Int.negSucc 322256, Int.ofNat 442683, Int.negSucc 9906, Int.negSucc 235736, Int.ofNat 134111, Int.ofNat 42723,
    Int.negSucc 86217, Int.ofNat 37623, Int.ofNat 22308, Int.negSucc 37374, Int.ofNat 31769, Int.negSucc 31750, Int.ofNat 60543, Int.negSucc 94394
],
  [
    Int.negSucc 62323774242751, Int.ofNat 49572543257230, Int.ofNat 67464241077315, Int.negSucc 76966528840197, Int.ofNat 3937921575178, Int.ofNat 36555240386128, Int.negSucc 17814972377132, Int.negSucc 7858880335152,
    Int.ofNat 10865428186470, Int.negSucc 3028499469595, Int.negSucc 1441075617514, Int.ofNat 1550776298259, Int.negSucc 657290083014, Int.ofNat 171836654655, Int.negSucc 30217738137, Int.ofNat 3498899560,
    Int.negSucc 267012798, Int.negSucc 40302292, Int.ofNat 9005531, Int.ofNat 86095496, Int.negSucc 31789300, Int.negSucc 52412263, Int.ofNat 49847801, Int.ofNat 20210151,
    Int.negSucc 44156909, Int.negSucc 11113889, Int.ofNat 26323741, Int.ofNat 9959889, Int.negSucc 10739606, Int.negSucc 7680072, Int.ofNat 2230895, Int.ofNat 4523808,
    Int.ofNat 884607, Int.negSucc 2123976, Int.negSucc 1447834, Int.ofNat 858303, Int.ofNat 1210548, Int.negSucc 392382, Int.negSucc 849899, Int.ofNat 314663,
    Int.ofNat 524593, Int.negSucc 332195, Int.negSucc 231758, Int.ofNat 285420, Int.negSucc 2485, Int.negSucc 152269, Int.ofNat 88483, Int.ofNat 25189,
    Int.negSucc 54734, Int.ofNat 24306, Int.ofNat 17109, Int.negSucc 31612, Int.ofNat 33869, Int.negSucc 42671, Int.ofNat 74883, Int.negSucc 110263
],
  [
    Int.negSucc 44862078796292, Int.ofNat 37827857121082, Int.ofNat 45752777512367, Int.negSucc 57532006436062, Int.ofNat 7924544174095, Int.ofNat 24927110398934, Int.negSucc 15687053502329, Int.negSucc 3051545997015,
    Int.ofNat 7602820315905, Int.negSucc 3112831773739, Int.negSucc 309205503536, Int.ofNat 827007915812, Int.negSucc 401086469213, Int.ofNat 111872949658, Int.negSucc 20526711900, Int.ofNat 2505653855,
    Int.negSucc 141900411, Int.ofNat 20028061, Int.negSucc 73189944, Int.ofNat 93065193, Int.ofNat 32133084, Int.negSucc 168315879, Int.negSucc 21938199, Int.ofNat 136179430,
    Int.ofNat 35942403, Int.negSucc 64124023, Int.negSucc 34731776, Int.ofNat 13683316, Int.ofNat 19629768, Int.ofNat 5515481, Int.negSucc 5810174, Int.negSucc 7558814,
    Int.negSucc 1088565, Int.ofNat 4844273, Int.ofNat 2940558, Int.negSucc 2485566, Int.negSucc 2654762, Int.ofNat 1305101, Int.ofNat 1861105, Int.negSucc 864444,
    Int.negSucc 1105985, Int.ofNat 709368, Int.ofNat 482966, Int.negSucc 561670, Int.negSucc 54761, Int.ofNat 330148, Int.negSucc 133689, Int.negSucc 85795,
    Int.ofNat 118064, Int.negSucc 35894, Int.negSucc 26667, Int.ofNat 26940, Int.ofNat 20033, Int.negSucc 80278, Int.ofNat 131442, Int.negSucc 161867
],
  [
    Int.negSucc 9629389609945, Int.ofNat 7884200849652, Int.ofNat 10127066520375, Int.negSucc 12108454849593, Int.ofNat 1133177551059, Int.ofNat 5505893190131, Int.negSucc 3047233462872, Int.negSucc 949487960024,
    Int.ofNat 1661197405662, Int.negSucc 567378426849, Int.negSucc 146221838477, Int.ofNat 209365418144, Int.negSucc 94086337274, Int.ofNat 25316526774, Int.negSucc 4454126559, Int.ofNat 527979465,
    Int.negSucc 21948690, Int.negSucc 19482935, Int.negSucc 86590927, Int.ofNat 82503225, Int.ofNat 50979558, Int.negSucc 110109711, Int.negSucc 4777241, Int.ofNat 91982295,
    Int.negSucc 3501433, Int.negSucc 57383682, Int.negSucc 4062987, Int.ofNat 27951176, Int.ofNat 7956869, Int.negSucc 10375553, Int.negSucc 6739695, Int.ofNat 2490599,
    Int.ofNat 4163032, Int.ofNat 92373, Int.negSucc 2239658, Int.negSucc 527377, Int.ofNat 1196801, Int.ofNat 333382, Int.negSucc 672513, Int.negSucc 94480,
    Int.ofNat 355228, Int.negSucc 28925, Int.negSucc 142389, Int.ofNat 63357, Int.ofNat 28777, Int.negSucc 38479, Int.ofNat 2998, Int.ofNat 5845,
    Int.negSucc 7323, Int.negSucc 3504, Int.ofNat 9025, Int.negSucc 16290, Int.ofNat 13662, Int.negSucc 7495, Int.ofNat 4713, Int.negSucc 8981
],
  [
    Int.ofNat 10591772008441, Int.negSucc 9167772789463, Int.negSucc 10494681034243, Int.ofNat 13828666858999, Int.negSucc 2447334650507, Int.negSucc 5726766697855, Int.ofNat 4028480328105, Int.ofNat 419395044607,
    Int.negSucc 1762439756195, Int.ofNat 835331499806, Int.negSucc 7265532641, Int.negSucc 163159058671, Int.ofNat 86606335161, Int.negSucc 25099887144, Int.ofNat 4840093535, Int.negSucc 605117466,
    Int.ofNat 48586657, Int.negSucc 35418677, Int.negSucc 93080275, Int.ofNat 70058690, Int.ofNat 63027412, Int.negSucc 77049457, Int.negSucc 1057706, Int.ofNat 68635470,
    Int.negSucc 18502008, Int.negSucc 53217903, Int.ofNat 8144505, Int.ofNat 34086800, Int.ofNat 3622089, Int.negSucc 17388845, Int.negSucc 7700442, Int.ofNat 6857489,
    Int.ofNat 6848559, Int.negSucc 1886242, Int.negSucc 4767622, Int.ofNat 221170, Int.ofNat 3062854, Int.negSucc 12954, Int.negSucc 1912733, Int.ofNat 206147,
    Int.ofNat 1086393, Int.negSucc 355036, Int.negSucc 468174, Int.ofNat 360545, Int.ofNat 83644, Int.negSucc 220871, Int.ofNat 65409, Int.ofNat 54269,
    Int.negSucc 69183, Int.ofNat 11104, Int.ofNat 27910, Int.negSucc 39310, Int.ofNat 11470, Int.ofNat 27986, Int.negSucc 58295, Int.ofNat 66364
]
]

private def cd_HH_l3a_c4_fst_p2 : List (List Int) := [
  [
    Int.ofNat 34221603219596, Int.negSucc 25710722923977, Int.negSucc 39023837480243, Int.ofNat 40771364267850, Int.ofNat 1408319112467, Int.negSucc 21043397882826, Int.ofNat 7773774332038, Int.ofNat 6138097576754,
    Int.negSucc 6112905699789, Int.ofNat 1004239325502, Int.ofNat 1303854005356, Int.negSucc 1054994619632, Int.ofNat 411513291965, Int.negSucc 102667234783, Int.ofNat 17556882713, Int.negSucc 1941399859,
    Int.ofNat 198263740, Int.ofNat 37543401, Int.negSucc 155717656, Int.ofNat 49072685, Int.ofNat 117859383, Int.negSucc 166988786, Int.negSucc 79416986, Int.ofNat 165426101,
    Int.ofNat 71261417, Int.negSucc 92675512, Int.negSucc 57969325, Int.ofNat 29141075, Int.ofNat 34632819, Int.ofNat 443953, Int.negSucc 14503453, Int.negSucc 7231761,
    Int.ofNat 3432990, Int.ofNat 5766078, Int.ofNat 713962, Int.negSucc 3309236, Int.negSucc 1527602, Int.ofNat 1763513, Int.ofNat 1252209, Int.negSucc 1067694,
    Int.negSucc 798533, Int.ofNat 798350, Int.ofNat 351010, Int.negSucc 585415, Int.ofNat 21279, Int.ofNat 316817, Int.negSucc 179219, Int.negSucc 67620,
    Int.ofNat 121471, Int.negSucc 53860, Int.negSucc 22357, Int.ofNat 29375, Int.negSucc 8104, Int.negSucc 9877, Int.ofNat 222, Int.ofNat 15007
],
  [
    Int.ofNat 74102941323631, Int.negSucc 58594590432658, Int.negSucc 80672696858051, Int.ofNat 91179244513211, Int.negSucc 3873118864648, Int.negSucc 43683080688380, Int.ofNat 20727513591573, Int.ofNat 9752119434684,
    Int.negSucc 12945642750565, Int.ofNat 3447230181171, Int.ofNat 1831415766730, Int.negSucc 1890534696368, Int.ofNat 793039618969, Int.negSucc 206217746899, Int.ofNat 36263093264, Int.negSucc 4178888501,
    Int.ofNat 347524876, Int.ofNat 28229516, Int.negSucc 149162199, Int.ofNat 4671845, Int.ofNat 126769337, Int.negSucc 97494817, Int.negSucc 80597077, Int.ofNat 115864501,
    Int.ofNat 59416450, Int.negSucc 74402940, Int.negSucc 45305152, Int.ofNat 29497202, Int.ofNat 28561338, Int.negSucc 5018351, Int.negSucc 14075682, Int.negSucc 2822250,
    Int.ofNat 5367642, Int.ofNat 3369866, Int.negSucc 1466325, Int.negSucc 2177767, Int.ofNat 154413, Int.ofNat 1162011, Int.ofNat 147036, Int.negSucc 642250,
    Int.negSucc 174950, Int.ofNat 446913, Int.ofNat 92376, Int.negSucc 309969, Int.ofNat 57047, Int.ofNat 154099, Int.negSucc 123155, Int.negSucc 24477,
    Int.ofNat 65757, Int.negSucc 40640, Int.negSucc 9134, Int.ofNat 17835, Int.negSucc 25476, Int.ofNat 47727, Int.negSucc 97833, Int.ofNat 140436
],
  [
    Int.ofNat 83580042154957, Int.negSucc 68286384831352, Int.negSucc 88109933956882, Int.ofNat 105022476448741, Int.negSucc 9584768336467, Int.negSucc 47849122954121, Int.ofNat 26312737051950, Int.ofNat 8329614988865,
    Int.negSucc 14377979589867, Int.ofNat 4844424940288, Int.ofNat 1319317170511, Int.negSucc 1835819105033, Int.ofNat 820625777408, Int.negSucc 220478370334, Int.ofNat 39632553421, Int.negSucc 4697326876,
    Int.ofNat 338108805, Int.negSucc 14402240, Int.negSucc 74650959, Int.negSucc 38277357, Int.ofNat 80031350, Int.ofNat 37649993, Int.negSucc 32375254, Int.negSucc 5199866,
    Int.negSucc 86706, Int.negSucc 18970850, Int.ofNat 3039262, Int.ofNat 22478606, Int.ofNat 3822711, Int.negSucc 15084392, Int.negSucc 7584697, Int.ofNat 7183668,
    Int.ofNat 7251580, Int.negSucc 2508103, Int.negSucc 5367161, Int.ofNat 658148, Int.ofNat 3571953, Int.negSucc 277685, Int.negSucc 2250307, Int.ofNat 355748,
    Int.ofNat 1269317, Int.negSucc 438343, Int.negSucc 547438, Int.ofNat 418406, Int.ofNat 120693, Int.negSucc 269471, Int.ofNat 60251, Int.ofNat 78849,
    Int.negSucc 85439, Int.ofNat 8698, Int.ofNat 29009, Int.negSucc 29791, Int.negSucc 24248, Int.ofNat 102380, Int.negSucc 185486, Int.ofNat 237108
],
  [
    Int.ofNat 71291728879949, Int.negSucc 56609573582361, Int.negSucc 77298831702151, Int.ofNat 87949933002573, Int.negSucc 4281929744532, Int.negSucc 41875255586617, Int.ofNat 20253299704567, Int.ofNat 9101391065036,
    Int.negSucc 12435408184336, Int.ofNat 3421443166560, Int.ofNat 1681134575712, Int.negSucc 1786833068632, Int.ofNat 755049811567, Int.negSucc 197090558209, Int.ofNat 34666875286, Int.negSucc 4007314397,
    Int.ofNat 314880056, Int.ofNat 40441381, Int.negSucc 56467287, Int.negSucc 64639281, Int.ofNat 67120930, Int.ofNat 7694916, Int.negSucc 65698886, Int.ofNat 23335790,
    Int.ofNat 54266468, Int.negSucc 16484754, Int.negSucc 35824420, Int.ofNat 2252905, Int.ofNat 18158521, Int.ofNat 4287201, Int.negSucc 6656370, Int.negSucc 4533525,
    Int.ofNat 1253621, Int.ofNat 2874476, Int.ofNat 540128, Int.negSucc 1482386, Int.negSucc 820426, Int.ofNat 755933, Int.ofNat 652793, Int.negSucc 490505,
    Int.negSucc 420589, Int.ofNat 409848, Int.ofNat 182384, Int.negSucc 312795, Int.ofNat 30385, Int.ofNat 158610, Int.negSucc 107296, Int.negSucc 23694,
    Int.ofNat 60646, Int.negSucc 31771, Int.negSucc 14275, Int.ofNat 27220, Int.negSucc 32055, Int.ofNat 46367, Int.negSucc 86924, Int.ofNat 126130
],
  [
    Int.ofNat 63505939313735, Int.negSucc 50151479203970, Int.negSucc 69217040826758, Int.ofNat 78066415333996, Int.negSucc 3153381475107, Int.negSucc 37482716875864, Int.ofNat 17669391467516, Int.ofNat 8448413176915,
    Int.negSucc 11109178862548, Int.ofNat 2928992673403, Int.ofNat 1591106601414, Int.negSucc 1628958515548, Int.ofNat 681914016885, Int.negSucc 177089302882, Int.ofNat 30981848621, Int.negSucc 3565034681,
    Int.ofNat 277966308, Int.ofNat 53098551, Int.negSucc 8339065, Int.negSucc 94972248, Int.ofNat 33037153, Int.ofNat 47418927, Int.negSucc 60019476, Int.negSucc 13659122,
    Int.ofNat 57737882, Int.ofNat 10771312, Int.negSucc 35889767, Int.negSucc 13757384, Int.ofNat 14592458, Int.ofNat 11669304, Int.negSucc 2488000, Int.negSucc 7060777,
    Int.negSucc 1923881, Int.ofNat 3352074, Int.ofNat 2584161, Int.negSucc 1381059, Int.negSucc 2078586, Int.ofNat 653771, Int.ofNat 1425685, Int.negSucc 515114,
    Int.negSucc 857724, Int.ofNat 518938, Int.ofNat 372587, Int.negSucc 439224, Int.negSucc 9915, Int.ofNat 239585, Int.negSucc 125839, Int.negSucc 44793,
    Int.ofNat 84875, Int.negSucc 33631, Int.negSucc 25536, Int.ofNat 43021, Int.negSucc 36329, Int.ofNat 33759, Int.negSucc 59772, Int.ofNat 94213
],
  [
    Int.ofNat 32130824670753, Int.negSucc 27727799795783, Int.negSucc 31935888351949, Int.ofNat 41832223300384, Int.negSucc 7177670535711, Int.negSucc 17444812308560, Int.ofNat 12080249967800, Int.ofNat 1418850382524,
    Int.negSucc 5383706784655, Int.ofNat 2506687774086, Int.ofNat 5773859188, Int.negSucc 506701715134, Int.ofNat 265973155180, Int.negSucc 76625695974, Int.ofNat 14298906831, Int.negSucc 1788152642,
    Int.ofNat 80731226, Int.negSucc 23475418, Int.ofNat 112904251, Int.negSucc 101954049, Int.negSucc 64864987, Int.ofNat 198815515, Int.ofNat 40000357, Int.negSucc 169272341,
    Int.negSucc 48378880, Int.ofNat 85693745, Int.ofNat 45040442, Int.negSucc 23003041, Int.negSucc 26926852, Int.negSucc 3282851, Int.ofNat 9908690, Int.ofNat 7954458,
    Int.negSucc 804415, Int.negSucc 5702867, Int.negSucc 2169423, Int.ofNat 3142497, Int.ofNat 2331048, Int.negSucc 1690685, Int.negSucc 1691161, Int.ofNat 1060233,
    Int.ofNat 1006917, Int.negSucc 798346, Int.negSucc 428341, Int.ofNat 591549, Int.ofNat 20900, Int.negSucc 334258, Int.ofNat 153656, Int.ofNat 81683,
    Int.negSucc 122806, Int.ofNat 43371, Int.ofNat 23515, Int.negSucc 22712, Int.negSucc 20541, Int.ofNat 74164, Int.negSucc 115334, Int.ofNat 140895
],
  [
    Int.negSucc 43564595346289, Int.ofNat 34282699592289, Int.ofNat 47644038448840, Int.negSucc 53445164276900, Int.ofNat 1892813984942, Int.ofNat 25785311108314, Int.negSucc 11970069766407, Int.negSucc 5927044405230,
    Int.ofNat 7623698624087, Int.negSucc 1953937524908, Int.negSucc 1132564500027, Int.ofNat 1133549688456, Int.negSucc 471682784642, Int.ofNat 122133356421, Int.negSucc 21483897486, Int.ofNat 2469718040,
    Int.negSucc 220243051, Int.negSucc 1960578, Int.ofNat 159429079, Int.negSucc 64078282, Int.negSucc 117643005, Int.ofNat 141487573, Int.ofNat 52777417, Int.negSucc 139693455,
    Int.negSucc 32538377, Int.ofNat 88987472, Int.ofNat 29603685, Int.negSucc 39713117, Int.negSucc 22758222, Int.ofNat 11514171, Int.ofNat 13392031, Int.negSucc 638320,
    Int.negSucc 6340291, Int.negSucc 1790149, Int.ofNat 2574013, Int.ofNat 1496526, Int.negSucc 982644, Int.negSucc 806225, Int.ofNat 380311, Int.ofNat 376796,
    Int.negSucc 111270, Int.negSucc 225422, Int.ofNat 9872, Int.ofNat 150341, Int.negSucc 39587, Int.negSucc 78262, Int.ofNat 75049, Int.ofNat 16503,
    Int.negSucc 39360, Int.ofNat 28239, Int.ofNat 2081, Int.negSucc 4317, Int.ofNat 11460, Int.negSucc 31904, Int.ofNat 69261, Int.negSucc 98541
],
  [
    Int.negSucc 60006482793441, Int.ofNat 48964275160067, Int.ofNat 63341406440955, Int.negSucc 75344706609252, Int.ofNat 6741757855712, Int.ofNat 34390090953893, Int.negSucc 18812520339825, Int.negSucc 6048566468012,
    Int.ofNat 10324257642805, Int.negSucc 3449456581698, Int.negSucc 968453957876, Int.ofNat 1326351534051, Int.negSucc 591197395826, Int.ofNat 158637016951, Int.negSucc 28542474832, Int.ofNat 3373677156,
    Int.negSucc 251638084, Int.ofNat 12936750, Int.ofNat 104590493, Int.negSucc 3450889, Int.negSucc 95091981, Int.ofNat 27701730, Int.ofNat 38518861, Int.negSucc 47388444,
    Int.negSucc 9586151, Int.ofNat 45877280, Int.ofNat 8080082, Int.negSucc 30566567, Int.negSucc 11446344, Int.ofNat 14860552, Int.ofNat 10968508, Int.negSucc 5032335,
    Int.negSucc 8064752, Int.ofNat 704007, Int.ofNat 5199274, Int.ofNat 487217, Int.negSucc 3248809, Int.negSucc 402066, Int.ofNat 2040666, Int.ofNat 35463,
    Int.negSucc 1189691, Int.ofNat 230216, Int.ofNat 548000, Int.negSucc 319948, Int.negSucc 147690, Int.ofNat 227572, Int.negSucc 34199, Int.negSucc 72032,
    Int.ofNat 69075, Int.negSucc 1181, Int.negSucc 31351, Int.ofNat 38413, Int.ofNat 4342, Int.negSucc 65507, Int.ofNat 128143, Int.negSucc 158963
]
]

private def cd_HH_l3a_c4_fst_p3 : List (List Int) := [
  [
    Int.negSucc 92605551366114, Int.ofNat 73418895100684, Int.ofNat 100560152342720, Int.negSucc 114132453498532, Int.ofNat 5291962691088, Int.ofNat 54468732316292, Int.negSucc 26157379047455, Int.negSucc 11959372327099,
    Int.ofNat 16163582686421, Int.negSucc 4394131505213, Int.negSucc 2222650091810, Int.ofNat 2336472744872, Int.negSucc 984599472460, Int.ofNat 256635989732, Int.negSucc 45150671680, Int.ofNat 5221213656,
    Int.negSucc 422020750, Int.negSucc 33946927, Int.ofNat 127390502, Int.ofNat 27267462, Int.negSucc 114222488, Int.ofNat 56301779, Int.ofNat 79453341, Int.negSucc 82968990,
    Int.negSucc 58328710, Int.ofNat 55276743, Int.ofNat 41334860, Int.negSucc 21362116, Int.negSucc 24189273, Int.ofNat 2960464, Int.ofNat 11035871, Int.ofNat 2489801,
    Int.negSucc 3714674, Int.negSucc 2492165, Int.ofNat 642074, Int.ofNat 1407570, Int.ofNat 315719, Int.negSucc 650139, Int.negSucc 489753, Int.ofNat 388927,
    Int.ofNat 435867, Int.negSucc 395183, Int.negSucc 252423, Int.ofNat 359320, Int.negSucc 2811, Int.negSucc 204180, Int.ofNat 130964, Int.ofNat 42513,
    Int.negSucc 81482, Int.ofNat 41810, Int.ofNat 21139, Int.negSucc 38783, Int.ofNat 46739, Int.negSucc 72595, Int.ofNat 134166, Int.negSucc 195501
],
  [
    Int.negSucc 68053759086901, Int.ofNat 53562392650077, Int.ofNat 74411100405513, Int.negSucc 83480947047572, Int.ofNat 2956407917334, Int.ofNat 40280167477531, Int.negSucc 18695853756759, Int.negSucc 9267546289635,
    Int.ofNat 11919147775063, Int.negSucc 3058642453823, Int.negSucc 1766651805973, Int.ofNat 1769978025162, Int.negSucc 736792484879, Int.ofNat 190778171253, Int.negSucc 33314959724, Int.ofNat 3809776049,
    Int.negSucc 301460043, Int.negSucc 74336420, Int.ofNat 26059661, Int.ofNat 112875005, Int.negSucc 58305777, Int.negSucc 34889659, Int.ofNat 91047350, Int.negSucc 7875711,
    Int.negSucc 88801825, Int.ofNat 115152, Int.ofNat 58900669, Int.ofNat 14071483, Int.negSucc 27043555, Int.negSucc 16374600, Int.ofNat 7269489, Int.ofNat 11572233,
    Int.ofNat 927328, Int.negSucc 6406833, Int.negSucc 2844722, Int.ofNat 3230174, Int.ofNat 2468115, Int.negSucc 1768352, Int.negSucc 1615836, Int.ofNat 1172706,
    Int.ofNat 860731, Int.negSucc 852135, Int.negSucc 285759, Int.ofNat 563964, Int.negSucc 79249, Int.negSucc 265174, Int.ofNat 170743, Int.ofNat 32110,
    Int.negSucc 95932, Int.ofNat 46188, Int.ofNat 17874, Int.negSucc 30083, Int.ofNat 21280, Int.negSucc 12608, Int.ofNat 33535, Int.negSucc 54721
],
  [
    Int.negSucc 67332237632590, Int.ofNat 56644697059521, Int.ofNat 68838932052652, Int.negSucc 86215644196169, Int.ofNat 11578312676171, Int.ofNat 37501284312503, Int.negSucc 23368735710544, Int.negSucc 4744025805812,
    Int.ofNat 11429025807206, Int.negSucc 4617469725850, Int.negSucc 507763126052, Int.ofNat 1258729372713, Int.negSucc 606355802483, Int.ofNat 168601560971, Int.negSucc 30892214286, Int.ofNat 3784941475,
    Int.negSucc 221850185, Int.ofNat 55784228, Int.negSucc 95779261, Int.ofNat 92367926, Int.ofNat 58881429, Int.negSucc 223259664, Int.negSucc 64215983, Int.ofNat 192100197,
    Int.ofNat 86998248, Int.negSucc 87774835, Int.negSucc 74945377, Int.ofNat 11674874, Int.ofNat 40916371, Int.ofNat 16066629, Int.negSucc 12871122, Int.negSucc 16908070,
    Int.negSucc 784286, Int.ofNat 10819037, Int.ofNat 4553031, Int.negSucc 5946692, Int.negSucc 4140651, Int.ofNat 3364992, Int.ofNat 2710047, Int.negSucc 2115660,
    Int.negSucc 1404904, Int.ofNat 1398593, Int.ofNat 459969, Int.negSucc 878597, Int.ofNat 68803, Int.ofNat 441084, Int.negSucc 224642, Int.negSucc 85138,
    Int.ofNat 158837, Int.negSucc 59633, Int.negSucc 19596, Int.ofNat 8867, Int.ofNat 57795, Int.negSucc 151720, Int.ofNat 238186, Int.negSucc 309999
],
  [
    Int.ofNat 97413482650510, Int.negSucc 78408566131564, Int.negSucc 104239866969650, Int.ofNat 121233788926177, Int.negSucc 8368311304070, Int.negSucc 56535809848672, Int.ofNat 29094318227459, Int.ofNat 11143538491132,
    Int.negSucc 16880624274084, Int.ofNat 5134677773290, Int.ofNat 1937655331564, Int.negSucc 2298676906254, Int.ofNat 996024844300, Int.negSucc 263434239984, Int.ofNat 46956109232, Int.negSucc 5527074408,
    Int.ofNat 442725095, Int.negSucc 49021648, Int.negSucc 214032433, Int.ofNat 98260506, Int.ofNat 146092678, Int.negSucc 137094075, Int.negSucc 22738882, Int.ofNat 134473011,
    Int.negSucc 22076674, Int.negSucc 103927013, Int.ofNat 11086961, Int.ofNat 64917243, Int.ofNat 5635081, Int.negSucc 33242309, Int.negSucc 11480912, Int.ofNat 14331360,
    Int.ofNat 10041572, Int.negSucc 5556737, Int.negSucc 6755409, Int.ofNat 2388588, Int.ofNat 3980437, Int.negSucc 1514376, Int.negSucc 2059124, Int.ofNat 1120992,
    Int.ofNat 788492, Int.negSucc 645442, Int.negSucc 93027, Int.ofNat 275972, Int.negSucc 80773, Int.negSucc 83455, Int.ofNat 24490, Int.negSucc 10299,
    Int.negSucc 13054, Int.negSucc 7135, Int.negSucc 5726, Int.ofNat 21154, Int.negSucc 64274, Int.ofNat 147340, Int.negSucc 255234, Int.ofNat 353993
],
  [
    Int.ofNat 31740661256732, Int.negSucc 25410544437793, Int.negSucc 34146804812056, Int.ofNat 39374488412636, Int.negSucc 2417858484046, Int.negSucc 18497514314122, Int.ofNat 9301150186014, Int.ofNat 3782058194441,
    Int.negSucc 5501133497971, Int.ofNat 1607592589032, Int.ofNat 679365976088, Int.negSucc 767687604809, Int.ofNat 329144641895, Int.negSucc 86653358869, Int.ofNat 15355255901, Int.negSucc 1740133699,
    Int.ofNat 132600444, Int.ofNat 62279171, Int.negSucc 53252051, Int.negSucc 83577996, Int.ofNat 89807783, Int.ofNat 452879, Int.negSucc 103183467, Int.ofNat 41319606,
    Int.ofNat 95102649, Int.negSucc 25839744, Int.negSucc 68736425, Int.ofNat 121029, Int.ofNat 38440059, Int.ofNat 11841056, Int.negSucc 16579304, Int.negSucc 12337099,
    Int.ofNat 5273752, Int.ofNat 8975485, Int.negSucc 1024211, Int.negSucc 5778575, Int.ofNat 141965, Int.ofNat 3581948, Int.negSucc 363890, Int.negSucc 2040004,
    Int.ofNat 612273, Int.ofNat 881059, Int.negSucc 589819, Int.negSucc 172620, Int.ofNat 361525, Int.negSucc 74335, Int.negSucc 99262, Int.ofNat 88931,
    Int.negSucc 17936, Int.negSucc 29561, Int.ofNat 43671, Int.negSucc 65856, Int.ofNat 51574, Int.negSucc 45387, Int.ofNat 41670, Int.negSucc 79562
],
  [
    Int.ofNat 144308556667331, Int.negSucc 115961369318660, Int.negSucc 154669508373144, Int.ofNat 179385249460220, Int.negSucc 11911002891706, Int.negSucc 83888579392986, Int.ofNat 42827173324301, Int.ofNat 16767974830346,
    Int.negSucc 25043105254083, Int.ofNat 7527800016791, Int.ofNat 2935612588260, Int.negSucc 3431564212096, Int.ofNat 1482229108422, Int.negSucc 391318321895, Int.ofNat 69466151819, Int.negSucc 8177205877,
    Int.ofNat 629856150, Int.negSucc 42411220, Int.negSucc 134849856, Int.ofNat 17083584, Int.ofNat 88759740, Int.negSucc 12371986, Int.ofNat 411418, Int.ofNat 26503184,
    Int.negSucc 42452415, Int.negSucc 40127466, Int.ofNat 35372002, Int.ofNat 39265566, Int.negSucc 14637406, Int.negSucc 28548941, Int.ofNat 933082, Int.ofNat 17274633,
    Int.ofNat 3877965, Int.negSucc 9710963, Int.negSucc 3926425, Int.ofNat 5707717, Int.ofNat 2439256, Int.negSucc 3676064, Int.negSucc 905497, Int.ofNat 2231253,
    Int.negSucc 133427, Int.negSucc 946155, Int.ofNat 502723, Int.ofNat 150221, Int.negSucc 309747, Int.ofNat 84872, Int.ofNat 18177, Int.negSucc 81471,
    Int.ofNat 38617, Int.negSucc 5214, Int.negSucc 49952, Int.ofNat 95976, Int.negSucc 136026, Int.ofNat 226416, Int.negSucc 365149, Int.ofNat 524682
],
  [
    Int.negSucc 6407773127550, Int.ofNat 6794388934691, Int.ofNat 4713255646142, Int.negSucc 9598734856220, Int.ofNat 4426138527296, Int.ofNat 2672502243866, Int.negSucc 4101501458304, Int.ofNat 1247705568372,
    Int.ofNat 952747858628, Int.negSucc 1054600515835, Int.ofNat 429868053269, Int.negSucc 69923839559, Int.negSucc 10415652210, Int.ofNat 8220259642, Int.negSucc 2318080833, Int.ofNat 451982767,
    Int.negSucc 31994128, Int.ofNat 167707499, Int.ofNat 104972615, Int.negSucc 239185353, Int.ofNat 5477585, Int.ofNat 116372712, Int.negSucc 153497985, Int.negSucc 47429931,
    Int.ofNat 187529216, Int.ofNat 56375362, Int.negSucc 128239601, Int.negSucc 67304105, Int.ofNat 55785668, Int.ofNat 55466150, Int.negSucc 11355863, Int.negSucc 35135095,
    Int.negSucc 5723679, Int.ofNat 19230087, Int.ofNat 8463605, Int.negSucc 10349760, Int.negSucc 6309166, Int.ofNat 6172645, Int.ofNat 3457846, Int.negSucc 3926156,
    Int.negSucc 1258886, Int.ofNat 2237973, Int.negSucc 16076, Int.negSucc 1038051, Int.ofNat 424459, Int.ofNat 336873, Int.negSucc 291899, Int.ofNat 31285,
    Int.ofNat 113662, Int.negSucc 68951, Int.ofNat 17434, Int.negSucc 37355, Int.ofNat 82662, Int.negSucc 172552, Int.ofNat 256466, Int.negSucc 360932
],
  [
    Int.ofNat 32022338826522, Int.negSucc 29938367378726, Int.negSucc 28806182471746, Int.ofNat 43962432318924, Int.negSucc 12590135203732, Int.negSucc 15918779610386, Int.ofNat 15106326106460, Int.negSucc 1356189849249,
    Int.negSucc 5154406718876, Int.ofNat 3510367044912, Int.negSucc 778759902698, Int.negSucc 193970100856, Int.ofNat 187716470029, Int.negSucc 63570291305, Int.ofNat 12951848902, Int.negSucc 1868957426,
    Int.ofNat 47865445, Int.negSucc 197708740, Int.ofNat 182091845, Int.ofNat 45941527, Int.negSucc 201573500, Int.ofNat 270980471, Int.ofNat 258456873, Int.negSucc 301456721,
    Int.negSucc 284752999, Int.ofNat 138841899, Int.ofNat 219084861, Int.negSucc 407525, Int.negSucc 116559956, Int.negSucc 49439738, Int.ofNat 40241593, Int.ofNat 46237002,
    Int.negSucc 3572878, Int.negSucc 29920196, Int.negSucc 7370801, Int.ofNat 17243901, Int.ofNat 7322262, Int.negSucc 10131294, Int.negSucc 4387982, Int.ofNat 6163537,
    Int.ofNat 1730335, Int.negSucc 3528208, Int.negSucc 69450, Int.ofNat 1747138, Int.negSucc 589085, Int.negSucc 663325, Int.ofNat 521718, Int.ofNat 23373,
    Int.negSucc 247656, Int.ofNat 141058, Int.negSucc 18137, Int.ofNat 55914, Int.negSucc 140492, Int.ofNat 277796, Int.negSucc 396016, Int.ofNat 543687
]
]

private def cd_HH_l3a_c4_fst_p4 : List (List Int) := [
  [
    Int.negSucc 210672994640608, Int.ofNat 171048452333417, Int.ofNat 223494900356874, Int.negSucc 263628440598936, Int.ofNat 21562318287610, Int.ofNat 121333336451079, Int.negSucc 64872984883266, Int.negSucc 22343049089188,
    Int.ofNat 36382706098338, Int.negSucc 11756105235656, Int.negSucc 3687904457475, Int.ofNat 4772262164938, Int.negSucc 2104725889806, Int.ofNat 561552974456, Int.negSucc 100478557518, Int.ofNat 11961661138,
    Int.negSucc 894586966, Int.ofNat 147543821, Int.ofNat 197078395, Int.negSucc 96755695, Int.negSucc 103166206, Int.negSucc 3583344, Int.negSucc 83222596, Int.ofNat 2875307,
    Int.ofNat 162466571, Int.ofNat 52724482, Int.negSucc 123636680, Int.negSucc 79409295, Int.ofNat 54082975, Int.ofNat 67522968, Int.negSucc 8325101, Int.negSucc 43195799,
    Int.negSucc 9136734, Int.ofNat 24057305, Int.ofNat 11115491, Int.negSucc 13385274, Int.negSucc 7828517, Int.ofNat 8222711, Int.ofNat 3979754, Int.negSucc 5139639,
    Int.negSucc 1131263, Int.ofNat 2658380, Int.negSucc 336941, Int.negSucc 1011009, Int.ofNat 553050, Int.ofNat 247419, Int.negSucc 236332, Int.ofNat 67316,
    Int.ofNat 73380, Int.negSucc 45282, Int.ofNat 54282, Int.negSucc 120381, Int.ofNat 220153, Int.negSucc 413158, Int.ofNat 658983, Int.negSucc 927261
],
  [
    Int.negSucc 11444360170453, Int.ofNat 9048148616991, Int.ofNat 12462654650199, Int.negSucc 14096195136168, Int.ofNat 628980521033, Int.ofNat 6721274932596, Int.negSucc 3207220003779, Int.negSucc 1477469025449,
    Int.ofNat 1973972102333, Int.negSucc 520731723693, Int.negSucc 285949179413, Int.ofNat 292467553511, Int.negSucc 122524043360, Int.ofNat 31985612717, Int.negSucc 5499289376, Int.ofNat 504858412,
    Int.negSucc 13031326, Int.negSucc 178474569, Int.negSucc 71136850, Int.ofNat 293884128, Int.negSucc 73861227, Int.negSucc 153560799, Int.ofNat 208672913, Int.ofNat 49621641,
    Int.negSucc 224249072, Int.negSucc 43299236, Int.ofNat 155231090, Int.ofNat 57318868, Int.negSucc 76124684, Int.negSucc 53091114, Int.ofNat 25289553, Int.ofNat 37617758,
    Int.negSucc 2919132, Int.negSucc 23214738, Int.negSucc 3222347, Int.ofNat 13951182, Int.ofNat 2814762, Int.negSucc 8677492, Int.negSucc 821616, Int.ofNat 5155979,
    Int.negSucc 695870, Int.negSucc 2353994, Int.ofNat 1187762, Int.ofNat 570879, Int.negSucc 838135, Int.ofNat 103442, Int.ofNat 230536, Int.negSucc 203518,
    Int.ofNat 32311, Int.ofNat 57043, Int.negSucc 96717, Int.ofNat 152327, Int.negSucc 148934, Int.ofNat 191195, Int.negSucc 254221, Int.ofNat 400199
],
  [
    Int.negSucc 22073491231405, Int.ofNat 18506884487880, Int.ofNat 22642417973025, Int.negSucc 28166881516993, Int.ofNat 3587555043450, Int.ofNat 12369008430108, Int.negSucc 7553187613524, Int.negSucc 1685308877677,
    Int.ofNat 3793050196217, Int.negSucc 1501712630524, Int.negSucc 185062121105, Int.ofNat 421118038011, Int.negSucc 201144288301, Int.ofNat 55512861699, Int.negSucc 10009304502, Int.ofNat 1342716498,
    Int.negSucc 72190320, Int.ofNat 129654853, Int.negSucc 171077535, Int.negSucc 60105543, Int.ofNat 215649354, Int.negSucc 165501375, Int.negSucc 225623832, Int.ofNat 216616076,
    Int.ofNat 221092752, Int.negSucc 119814654, Int.negSucc 171971946, Int.ofNat 19472749, Int.ofNat 100822989, Int.ofNat 26275786, Int.negSucc 44480225, Int.negSucc 32238991,
    Int.ofNat 14056298, Int.ofNat 24330743, Int.negSucc 2422912, Int.negSucc 15848290, Int.ofNat 55375, Int.ofNat 9843406, Int.negSucc 755178, Int.negSucc 5579125,
    Int.ofNat 1527632, Int.ofNat 2390037, Int.negSucc 1527156, Int.negSucc 474468, Int.ofNat 918214, Int.negSucc 168218, Int.negSucc 240732, Int.ofNat 210851,
    Int.negSucc 38072, Int.negSucc 71329, Int.ofNat 119078, Int.negSucc 195285, Int.ofNat 191126, Int.negSucc 225575, Int.ofNat 289570, Int.negSucc 453810
],
  [
    Int.ofNat 108184743408564, Int.negSucc 87300320960829, Int.negSucc 115469000246920, Int.ofNat 134831949331215, Int.negSucc 9775728701916, Int.negSucc 62668027255594, Int.ofNat 32588065560008, Int.ofNat 12146914939182,
    Int.negSucc 18754077919290, Int.ofNat 5809958190764, Int.ofNat 2074771287705, Int.negSucc 2522987150593, Int.ofNat 1098931808463, Int.negSucc 291277871809, Int.ofNat 51854003961, Int.negSucc 6191817208,
    Int.ofNat 473781667, Int.negSucc 115772720, Int.negSucc 74968185, Int.ofNat 108737411, Int.negSucc 9244349, Int.negSucc 6149480, Int.ofNat 116200353, Int.negSucc 24455692,
    Int.negSucc 151302987, Int.negSucc 10566692, Int.ofNat 113975130, Int.ofNat 40479680, Int.negSucc 57766282, Int.negSucc 43109538, Int.ofNat 18710348, Int.ofNat 31711341,
    Int.negSucc 1100366, Int.negSucc 19871088, Int.negSucc 3534935, Int.ofNat 12080063, Int.ofNat 2835735, Int.negSucc 7579778, Int.negSucc 899025, Int.ofNat 4486395,
    Int.negSucc 548599, Int.negSucc 1989472, Int.ofNat 1019186, Int.ofNat 436641, Int.negSucc 677069, Int.ofNat 100910, Int.ofNat 148624, Int.negSucc 159989,
    Int.ofNat 35733, Int.ofNat 32637, Int.negSucc 89376, Int.ofNat 156107, Int.negSucc 186807, Int.ofNat 277216, Int.negSucc 414260, Int.ofNat 611990
],
  [
    Int.ofNat 104772634244810, Int.negSucc 82627751716698, Int.negSucc 114349826055243, Int.ofNat 128715521123679, Int.negSucc 4988153893543, Int.negSucc 61883602487856, Int.ofNat 29024406586740, Int.ofNat 14026610075868,
    Int.negSucc 18304667063842, Int.ofNat 4770431030512, Int.ofNat 2665290500494, Int.negSucc 2702545485914, Int.ofNat 1128527961949, Int.negSucc 292852758398, Int.ofNat 51388917720, Int.negSucc 5822440396,
    Int.ofNat 478934258, Int.ofNat 149876366, Int.negSucc 212195019, Int.negSucc 142914914, Int.ofNat 257642415, Int.negSucc 99997243, Int.negSucc 257632020, Int.ofNat 184933419,
    Int.ofNat 234163316, Int.negSucc 109420595, Int.negSucc 171922660, Int.ofNat 18829702, Int.ofNat 96682618, Int.ofNat 23164321, Int.negSucc 40873025, Int.negSucc 28227676,
    Int.ofNat 11853934, Int.ofNat 20639117, Int.negSucc 1075656, Int.negSucc 12876600, Int.negSucc 1075462, Int.ofNat 7736330, Int.ofNat 425957, Int.negSucc 4472172,
    Int.ofNat 401714, Int.ofNat 2223859, Int.negSucc 745087, Int.negSucc 799424, Int.ofNat 663245, Int.ofNat 132179, Int.negSucc 330513, Int.ofNat 104830,
    Int.ofNat 69044, Int.negSucc 98524, Int.ofNat 57273, Int.negSucc 86966, Int.ofNat 73699, Int.negSucc 69260, Int.ofNat 41614, Int.negSucc 84218
],
  [
    Int.ofNat 32924525686973, Int.negSucc 27105354789282, Int.negSucc 34430596110954, Int.ofNat 41538319930756, Int.negSucc 4208005348557, Int.negSucc 18741700495817, Int.ofNat 10610780258486, Int.ofNat 3082691658975,
    Int.negSucc 5677445531063, Int.ofNat 2009474963463, Int.ofNat 448636162937, Int.negSucc 695818630376, Int.ofNat 316766975006, Int.negSucc 85697972853, Int.ofNat 15142387256, Int.negSucc 1853864262,
    Int.ofNat 80603802, Int.ofNat 4093379, Int.ofNat 303830715, Int.negSucc 201271228, Int.negSucc 224009868, Int.ofNat 362861342, Int.ofNat 100327707, Int.negSucc 333858754,
    Int.negSucc 75069090, Int.ofNat 203091159, Int.ofNat 76876864, Int.negSucc 84438440, Int.negSucc 60496582, Int.ofNat 18707012, Int.ofNat 35710988, Int.ofNat 5352769,
    Int.negSucc 17003886, Int.negSucc 9521546, Int.ofNat 7230185, Int.ofNat 7514107, Int.negSucc 3416356, Int.negSucc 4689665, Int.ofNat 2210268, Int.ofNat 2392922,
    Int.negSucc 1607138, Int.negSucc 823435, Int.ofNat 998961, Int.negSucc 8066, Int.negSucc 436677, Int.ofNat 181210, Int.ofNat 81239, Int.negSucc 100362,
    Int.ofNat 38413, Int.ofNat 36356, Int.negSucc 71768, Int.ofNat 121203, Int.negSucc 110664, Int.ofNat 104701, Int.negSucc 119570, Int.ofNat 193416
],
  [
    Int.negSucc 163363143189211, Int.ofNat 126855228935592, Int.ofNat 180880926980779, Int.negSucc 198690942172740, Int.ofNat 3014138432659, Int.ofNat 97807542923724, Int.negSucc 42585936659067, Int.negSucc 24335054675826,
    Int.ofNat 28786880961332, Int.negSucc 6594206919196, Int.negSucc 4824729725543, Int.ofNat 4480830620552, Int.negSucc 1826393747406, Int.ofNat 467410860702, Int.negSucc 81085342655, Int.ofNat 9203475679,
    Int.negSucc 790959863, Int.negSucc 153278132, Int.ofNat 246283536, Int.ofNat 94405271, Int.negSucc 232041235, Int.ofNat 169446092, Int.ofNat 225314512, Int.negSucc 225578017,
    Int.negSucc 210898939, Int.ofNat 119219351, Int.ofNat 151666708, Int.negSucc 17757690, Int.negSucc 77749479, Int.negSucc 22538400, Int.ofNat 25492304, Int.ofNat 23902096,
    Int.negSucc 1007288, Int.negSucc 14703361, Int.negSucc 6227736, Int.ofNat 7358809, Int.ofNat 6388555, Int.negSucc 3740439, Int.negSucc 4695798, Int.ofNat 2502360,
    Int.ofNat 2908727, Int.negSucc 2160301, Int.negSucc 1285656, Int.ofNat 1721676, Int.ofNat 10661, Int.negSucc 946002, Int.ofNat 504942, Int.ofNat 195019,
    Int.negSucc 348242, Int.ofNat 143479, Int.ofNat 85193, Int.negSucc 129395, Int.ofNat 80738, Int.negSucc 43751, Int.ofNat 101670, Int.negSucc 187552
],
  [
    Int.negSucc 189317430560473, Int.ofNat 157426549983080, Int.ofNat 195969619835198, Int.negSucc 240599367479848, Int.ofNat 28208467117948, Int.ofNat 106621871752739, Int.negSucc 63260225192758, Int.negSucc 15553899960951,
    Int.ofNat 32308126928959, Int.negSucc 12177398896537, Int.negSucc 2053162201953, Int.ofNat 3787304944980, Int.negSucc 1766549787983, Int.ofNat 484204399737, Int.negSucc 88075170471, Int.ofNat 10658496782,
    Int.negSucc 690655290, Int.ofNat 130478209, Int.negSucc 49024301, Int.ofNat 134788056, Int.ofNat 8282518, Int.negSucc 355343153, Int.negSucc 92769400, Int.ofNat 287695058,
    Int.ofNat 166910524, Int.negSucc 103144405, Int.negSucc 140650318, Int.negSucc 17845923, Int.ofNat 68554964, Int.ofNat 50138948, Int.negSucc 13905469, Int.negSucc 39550080,
    Int.negSucc 9648732, Int.ofNat 22573389, Int.ofNat 13953099, Int.negSucc 11636573, Int.negSucc 11093833, Int.ofNat 6549689, Int.ofNat 7043223, Int.negSucc 4310046,
    Int.negSucc 3653167, Int.ofNat 2986318, Int.ofNat 1248036, Int.negSucc 1950601, Int.ofNat 61996, Int.ofNat 1004616, Int.negSucc 455946, Int.negSucc 202998,
    Int.ofNat 348503, Int.negSucc 111969, Int.negSucc 55669, Int.ofNat 36200, Int.ofNat 128505, Int.negSucc 367635, Int.ofNat 599745, Int.negSucc 781540
]
]

private def cd_HH_l3a_c4_fst_p5 : List (List Int) := [
  [
    Int.ofNat 243145714324192, Int.negSucc 196863036784211, Int.negSucc 258672011779346, Int.ofNat 303744367590534, Int.negSucc 23620546074439, Int.negSucc 140372098124815, Int.ofNat 74158642808542, Int.ofNat 26417742391888,
    Int.negSucc 42020892381205, Int.ofNat 13319839146622, Int.ofNat 4444295286975, Int.negSucc 5581859297758, Int.ofNat 2447344796868, Int.negSucc 651162894788, Int.ofNat 116537072343, Int.negSucc 13802313276,
    Int.ofNat 1079571529, Int.negSucc 164627479, Int.negSucc 484774408, Int.ofNat 247824209, Int.ofNat 317928832, Int.negSucc 271952111, Int.negSucc 1831718, Int.ofNat 261338841,
    Int.negSucc 115291329, Int.negSucc 224621774, Int.ofNat 74035275, Int.ofNat 159993745, Int.negSucc 10318499, Int.negSucc 92815307, Int.negSucc 20651688, Int.ofNat 45200816,
    Int.ofNat 24836905, Int.negSucc 19837475, Int.negSucc 18868352, Int.ofNat 9260027, Int.ofNat 11856219, Int.negSucc 5654504, Int.negSucc 6387000, Int.ofNat 3968957,
    Int.ofNat 2590117, Int.negSucc 2365622, Int.negSucc 406421, Int.ofNat 1139605, Int.negSucc 275420, Int.negSucc 417070, Int.ofNat 189307, Int.ofNat 3726,
    Int.negSucc 109103, Int.ofNat 17078, Int.negSucc 6811, Int.ofNat 47401, Int.negSucc 177491, Int.ofNat 416182, Int.negSucc 706294, Int.ofNat 972520
],
  [
    Int.ofNat 129909331779630, Int.negSucc 103834336548826, Int.negSucc 139966778429631, Int.ofNat 160950073141600, Int.negSucc 9442307745598, Int.negSucc 75843039868322, Int.ofNat 37816659167292, Int.ofNat 15735022746818,
    Int.negSucc 22568734935644, Int.ofNat 6519824683931, Int.ofNat 2835537125889, Int.negSucc 3164814541074, Int.ofNat 1353122791490, Int.negSucc 355537690049, Int.ofNat 62619707091, Int.negSucc 7147472310,
    Int.ofNat 506799578, Int.ofNat 247861774, Int.ofNat 73237535, Int.negSucc 472769617, Int.ofNat 125330650, Int.ofNat 287995255, Int.negSucc 296394759, Int.negSucc 117384262,
    Int.ofNat 298637881, Int.ofNat 77926293, Int.negSucc 197198098, Int.negSucc 78670490, Int.ofNat 92633957, Int.ofNat 66227483, Int.negSucc 28906894, Int.negSucc 44651038,
    Int.ofNat 2043132, Int.ofNat 26456258, Int.ofNat 4911566, Int.negSucc 15324440, Int.negSucc 4217064, Int.ofNat 9354464, Int.ofNat 1771467, Int.negSucc 5668029,
    Int.ofNat 141451, Int.ofNat 2821961, Int.negSucc 974641, Int.negSucc 927305, Int.ofNat 891131, Int.ofNat 62471, Int.negSucc 354850, Int.ofNat 191607,
    Int.ofNat 28042, Int.negSucc 91412, Int.ofNat 78848, Int.negSucc 112295, Int.ofNat 92204, Int.negSucc 104600, Int.ofNat 101155, Int.negSucc 184404
],
  [
    Int.negSucc 135984032640753, Int.ofNat 107421176860042, Int.ofNat 148184809903045, Int.negSucc 167256683573953, Int.ofNat 6927500599910, Int.ofNat 80190217674529, Int.negSucc 37925081474885, Int.negSucc 17961159157827,
    Int.ofNat 23721672910332, Int.negSucc 6263458234786, Int.negSucc 3399113622076, Int.ofNat 3483278794343, Int.negSucc 1458479889098, Int.ofNat 379111979869, Int.negSucc 66795014408, Int.ofNat 7560600896,
    Int.negSucc 645863705, Int.negSucc 173364172, Int.ofNat 453148468, Int.ofNat 71705889, Int.negSucc 464909046, Int.ofNat 312635062, Int.ofNat 378579424, Int.negSucc 409871056,
    Int.negSucc 324815043, Int.ofNat 253292900, Int.ofNat 249794008, Int.negSucc 78205696, Int.negSucc 152184703, Int.negSucc 12160200, Int.ofNat 72160935, Int.ofNat 34611386,
    Int.negSucc 26457588, Int.negSucc 29437107, Int.ofNat 7269196, Int.ofNat 19577131, Int.negSucc 1891321, Int.negSucc 11905249, Int.ofNat 1532553, Int.ofNat 6633292,
    Int.negSucc 1847102, Int.negSucc 2996446, Int.ofNat 1662212, Int.ofNat 810466, Int.negSucc 1091598, Int.ofNat 40080, Int.ofNat 422731, Int.negSucc 211820,
    Int.negSucc 30661, Int.ofNat 136100, Int.negSucc 120372, Int.ofNat 184812, Int.negSucc 143989, Int.ofNat 108246, Int.negSucc 55008, Int.ofNat 131151
],
  [
    Int.negSucc 157479461556931, Int.ofNat 127106890643990, Int.ofNat 168042197633857, Int.negSucc 196284964463269, Int.ofNat 14286614348071, Int.ofNat 91201808511323, Int.negSucc 47462018282334, Int.negSucc 17657367823490,
    Int.ofNat 27299336191365, Int.negSucc 8468569140389, Int.negSucc 3011823062746, Int.ofNat 3669291481342, Int.negSucc 1598978527109, Int.ofNat 423926605107, Int.negSucc 75176956638, Int.ofNat 8914755844,
    Int.negSucc 630588507, Int.ofNat 35111921, Int.negSucc 158498735, Int.ofNat 165911120, Int.ofNat 127967228, Int.negSucc 318956995, Int.negSucc 94448620, Int.ofNat 281286799,
    Int.ofNat 108310495, Int.negSucc 150072044, Int.negSucc 103077010, Int.ofNat 42254022, Int.ofNat 69131617, Int.ofNat 8458191, Int.negSucc 33905079, Int.negSucc 20469277,
    Int.ofNat 12303483, Int.ofNat 17525195, Int.negSucc 3220628, Int.negSucc 12081512, Int.ofNat 1018280, Int.ofNat 7646295, Int.negSucc 1268454, Int.negSucc 4219788,
    Int.ofNat 1632216, Int.ofNat 1607034, Int.negSucc 1389971, Int.negSucc 119236, Int.ofNat 687130, Int.negSucc 250675, Int.negSucc 90416, Int.ofNat 168722,
    Int.negSucc 72580, Int.negSucc 28693, Int.ofNat 112080, Int.negSucc 199107, Int.ofNat 223908, Int.negSucc 297777, Int.ofNat 434194, Int.negSucc 644739
],
  [
    Int.ofNat 140493415561092, Int.negSucc 110477184112479, Int.negSucc 153748562389249, Int.ofNat 172238847306744, Int.negSucc 5852582589074, Int.negSucc 83235632324259, Int.ofNat 38464030394716, Int.ofNat 19265943204851,
    Int.negSucc 24629256462877, Int.ofNat 6277402068947, Int.ofNat 3679081896057, Int.negSucc 3667104296176, Int.ofNat 1524316694990, Int.negSucc 394300154671, Int.ofNat 68993990567, Int.negSucc 7977049934,
    Int.ofNat 667877624, Int.ofNat 13252252, Int.negSucc 205549791, Int.ofNat 44995887, Int.ofNat 135391914, Int.negSucc 143872177, Int.negSucc 57711528, Int.ofNat 147435483,
    Int.ofNat 29758298, Int.negSucc 92500196, Int.negSucc 21281433, Int.ofNat 41437538, Int.ofNat 13001786, Int.negSucc 14506006, Int.negSucc 5344250, Int.ofNat 5014071,
    Int.ofNat 803206, Int.negSucc 2860032, Int.ofNat 1129385, Int.ofNat 2523855, Int.negSucc 1837632, Int.negSucc 2084266, Int.ofNat 2068411, Int.ofNat 1093413,
    Int.negSucc 1922584, Int.ofNat 100793, Int.ofNat 1296877, Int.negSucc 726843, Int.negSucc 393049, Int.ofNat 596272, Int.negSucc 201155, Int.negSucc 205424,
    Int.ofNat 219938, Int.negSucc 63455, Int.negSucc 97816, Int.ofNat 157750, Int.negSucc 143755, Int.ofNat 169237, Int.negSucc 272321, Int.ofNat 426024
],
  [
    Int.ofNat 103170283958948, Int.negSucc 87527278622468, Int.negSucc 104524194712744, Int.ofNat 132857025462307, Int.negSucc 19519929840014, Int.negSucc 56967293007619, Int.ofNat 36803700402267, Int.ofNat 6342633607351,
    Int.negSucc 17412123329520, Int.ofNat 7384760108910, Int.ofNat 530527412428, Int.negSucc 1829697969606, Int.ofNat 904242987623, Int.negSucc 254345164020, Int.ofNat 47088118778, Int.negSucc 5758229832,
    Int.ofNat 339481370, Int.negSucc 67902682, Int.ofNat 15279009, Int.negSucc 121706988, Int.ofNat 43818648, Int.ofNat 240626118, Int.ofNat 10367917, Int.negSucc 173761799,
    Int.negSucc 65830044, Int.ofNat 52552427, Int.ofNat 57729076, Int.ofNat 16514375, Int.negSucc 21451256, Int.negSucc 29616244, Int.negSucc 4567745, Int.ofNat 19719180,
    Int.ofNat 13473868, Int.negSucc 8808336, Int.negSucc 12924720, Int.ofNat 2974828, Int.ofNat 9738531, Int.negSucc 1158246, Int.negSucc 6663466, Int.ofNat 1184424,
    Int.ofNat 4091056, Int.negSucc 1598374, Int.negSucc 1932206, Int.ofNat 1618631, Int.ofNat 387701, Int.negSucc 1041066, Int.ofNat 338651, Int.ofNat 295370,
    Int.negSucc 356198, Int.ofNat 81746, Int.ofNat 115762, Int.negSucc 145185, Int.ofNat 6813, Int.ofNat 167788, Int.negSucc 304071, Int.ofNat 349050
],
  [
    Int.negSucc 158012942321735, Int.ofNat 132877257564313, Int.ofNat 161631802020486, Int.negSucc 202317648156207, Int.ofNat 27104432384096, Int.ofNat 88016900258820, Int.negSucc 54803956016276, Int.negSucc 11141606398217,
    Int.ofNat 26789508291818, Int.negSucc 10800520880661, Int.negSucc 1210963990701, Int.ofNat 2960716595881, Int.negSucc 1424269187491, Int.ofNat 395954206564, Int.negSucc 73031833787, Int.ofNat 8923993154,
    Int.negSucc 599259171, Int.ofNat 207820372, Int.ofNat 242592578, Int.negSucc 127607354, Int.negSucc 178029416, Int.negSucc 16884819, Int.negSucc 72441850, Int.negSucc 1354123,
    Int.ofNat 183941972, Int.ofNat 87143564, Int.negSucc 130753453, Int.negSucc 117068530, Int.ofNat 40531595, Int.ofNat 89868790, Int.ofNat 12735791, Int.negSucc 50002558,
    Int.negSucc 27748510, Int.ofNat 22357121, Int.ofNat 24697462, Int.negSucc 9220046, Int.negSucc 17458122, Int.ofNat 4836268, Int.ofNat 11004698, Int.negSucc 3787979,
    Int.negSucc 6008772, Int.ofNat 3285585, Int.ofNat 2355942, Int.negSucc 2547153, Int.negSucc 207971, Int.ofNat 1419445, Int.negSucc 542309, Int.negSucc 315215,
    Int.ofNat 470378, Int.negSucc 118724, Int.negSucc 127517, Int.ofNat 150380, Int.ofNat 52302, Int.negSucc 342589, Int.ofNat 596085, Int.negSucc 745497
],
  [
    Int.ofNat 22208046596939, Int.negSucc 23420381739811, Int.negSucc 16503566913551, Int.ofNat 33156305727910, Int.negSucc 15076668214283, Int.negSucc 9310169910280, Int.ofNat 14049485346587, Int.negSucc 4204225543156,
    Int.negSucc 3283181745542, Int.ofNat 3584719912850, Int.negSucc 1442513477672, Int.ofNat 224495868582, Int.ofNat 40501329774, Int.negSucc 29396033317, Int.ofNat 7857954128, Int.negSucc 1345402918,
    Int.ofNat 37504582, Int.negSucc 298470900, Int.negSucc 138340949, Int.ofNat 317865529, Int.ofNat 8358278, Int.negSucc 60243572, Int.ofNat 243859753, Int.negSucc 14974769,
    Int.negSucc 321649570, Int.negSucc 60875064, Int.ofNat 223549160, Int.ofNat 112486452, Int.negSucc 92650032, Int.negSucc 99733457, Int.ofNat 11654552, Int.ofNat 62500244,
    Int.ofNat 18089412, Int.negSucc 32223246, Int.negSucc 21215880, Int.ofNat 15806784, Int.ofNat 15875531, Int.negSucc 8911789, Int.negSucc 9745058, Int.ofNat 6050961,
    Int.ofNat 4865685, Int.negSucc 4213402, Int.negSucc 1497217, Int.ofNat 2661629, Int.negSucc 279394, Int.negSucc 1261991, Int.ofNat 673988, Int.ofNat 179400,
    Int.negSucc 430483, Int.ofNat 162170, Int.ofNat 71465, Int.negSucc 79591, Int.negSucc 69320, Int.ofNat 294790, Int.negSucc 466587, Int.ofNat 599403
]
]

private def cd_HH_l3a_c4_fst_p6 : List (List Int) := [
  [
    Int.ofNat 71164357244792, Int.negSucc 54834169009334, Int.negSucc 79357774626581, Int.ofNat 86149255403047, Int.negSucc 336767754522, Int.negSucc 42857928628404, Int.ofNat 17992903714918, Int.ofNat 11086375971951,
    Int.negSucc 12557402343052, Int.ofNat 2676124928887, Int.ofNat 2248969123255, Int.negSucc 2009693142304, Int.ofNat 809881535065, Int.negSucc 206071763740, Int.ofNat 35551143439, Int.negSucc 3901144530,
    Int.ofNat 331540412, Int.ofNat 209889163, Int.negSucc 109150805, Int.negSucc 231571254, Int.ofNat 200241209, Int.negSucc 29440611, Int.negSucc 282628793, Int.ofNat 128290402,
    Int.ofNat 285900228, Int.negSucc 57843135, Int.negSucc 205453865, Int.negSucc 22342982, Int.ofNat 106202616, Int.ofNat 49387514, Int.negSucc 37593176, Int.negSucc 41880825,
    Int.ofNat 5396285, Int.ofNat 26851597, Int.ofNat 4417080, Int.negSucc 15732707, Int.negSucc 4755635, Int.ofNat 9394740, Int.ofNat 2550237, Int.negSucc 5650779,
    Int.negSucc 584975, Int.ofNat 3017084, Int.negSucc 483871, Int.negSucc 1265785, Int.ofNat 722368, Int.ofNat 339653, Int.negSucc 431467, Int.ofNat 82259,
    Int.ofNat 133823, Int.negSucc 117857, Int.ofNat 47732, Int.negSucc 80143, Int.ofNat 101989, Int.negSucc 156833, Int.ofNat 188680, Int.negSucc 281153
],
  [
    Int.negSucc 52440190860921, Int.ofNat 44741563442902, Int.ofNat 52805057311681, Int.negSucc 67812752593849, Int.ofNat 10572634170715, Int.ofNat 28765620899536, Int.negSucc 19067830234699, Int.negSucc 2869832230302,
    Int.ofNat 8791107767954, Int.negSucc 3851212503965, Int.negSucc 185760772394, Int.ofNat 895797394431, Int.negSucc 450837529094, Int.ofNat 127946673907, Int.negSucc 24019430868, Int.ofNat 2877657095,
    Int.negSucc 189243570, Int.negSucc 3721415, Int.ofNat 194513900, Int.ofNat 22378718, Int.negSucc 218302584, Int.ofNat 57912148, Int.ofNat 129290850, Int.negSucc 113355123,
    Int.negSucc 76960371, Int.ofNat 101494106, Int.ofNat 63197199, Int.negSucc 56844342, Int.negSucc 52417877, Int.ofNat 18471420, Int.ofNat 36864362, Int.ofNat 1492375,
    Int.negSucc 22548675, Int.negSucc 7776862, Int.ofNat 13162100, Int.ofNat 7557794, Int.negSucc 8298003, Int.negSucc 5177002, Int.ofNat 5897700, Int.ofNat 2450955,
    Int.negSucc 4148408, Int.negSucc 208944, Int.ofNat 2382808, Int.negSucc 931343, Int.negSucc 826606, Int.ofNat 865179, Int.negSucc 100313, Int.negSucc 332322,
    Int.ofNat 277554, Int.negSucc 11275, Int.negSucc 158703, Int.ofNat 230448, Int.negSucc 127268, Int.ofNat 15475, Int.ofNat 50074, Int.ofNat 13739
],
  [
    Int.negSucc 301047202300, Int.negSucc 5840773413006, Int.ofNat 8282621126558, Int.ofNat 5704053619303, Int.negSucc 14468057757785, Int.ofNat 4131764850159, Int.ofNat 8062103859718, Int.negSucc 7476330969992,
    Int.ofNat 705771449798, Int.ofNat 2618835635099, Int.negSucc 2070213678895, Int.ofNat 828076952259, Int.negSucc 207865156406, Int.ofNat 34324708180, Int.negSucc 3252282498, Int.ofNat 51809956,
    Int.negSucc 93054485, Int.negSucc 162208519, Int.negSucc 112172294, Int.ofNat 113818637, Int.ofNat 97811838, Int.ofNat 18251967, Int.ofNat 63143615, Int.negSucc 13486699,
    Int.negSucc 132056171, Int.negSucc 53780087, Int.ofNat 86973315, Int.ofNat 79449657, Int.negSucc 20124719, Int.negSucc 60217647, Int.negSucc 16814376, Int.ofNat 30902672,
    Int.ofNat 25322607, Int.negSucc 11022179, Int.negSucc 21428971, Int.ofNat 2309729, Int.ofNat 15426280, Int.negSucc 362389, Int.negSucc 10469610, Int.ofNat 1129619,
    Int.ofNat 6480525, Int.negSucc 2224004, Int.negSucc 3095914, Int.ofNat 2453434, Int.ofNat 612853, Int.negSucc 1579340, Int.ofNat 530418, Int.ofNat 429991,
    Int.negSucc 534068, Int.ofNat 125367, Int.ofNat 195117, Int.negSucc 274930, Int.ofNat 109390, Int.ofNat 88508, Int.negSucc 192046, Int.ofNat 158714
],
  [
    Int.ofNat 26761434443357, Int.negSucc 15327146749112, Int.negSucc 36770608676806, Int.ofNat 27110713818595, Int.ofNat 12480932853653, Int.negSucc 19558971226002, Int.negSucc 324042337835, Int.ofNat 10640445909046,
    Int.negSucc 5288567687962, Int.negSucc 1286853394317, Int.ofNat 2641873653308, Int.negSucc 1470048944548, Int.ofNat 482698457729, Int.negSucc 106643883773, Int.ofNat 16132041973, Int.negSucc 1510046818,
    Int.ofNat 215056303, Int.ofNat 201510182, Int.ofNat 2419956, Int.negSucc 132464767, Int.ofNat 19723900, Int.negSucc 89824844, Int.negSucc 157474270, Int.ofNat 111020920,
    Int.ofNat 211513523, Int.negSucc 8720729, Int.negSucc 148680901, Int.negSucc 58780699, Int.ofNat 58902880, Int.ofNat 62296014, Int.negSucc 2593233, Int.negSucc 39327373,
    Int.negSucc 17422344, Int.ofNat 18642921, Int.ofNat 18630985, Int.negSucc 7605549, Int.negSucc 14226533, Int.ofNat 3660171, Int.ofNat 9530640, Int.negSucc 2928314,
    Int.negSucc 5614858, Int.ofNat 2931406, Int.ofNat 2448180, Int.negSucc 2527022, Int.negSucc 272161, Int.ofNat 1468205, Int.negSucc 609046, Int.negSucc 343215,
    Int.ofNat 506930, Int.negSucc 152437, Int.negSucc 149017, Int.ofNat 204566, Int.negSucc 57050, Int.negSucc 125748, Int.ofNat 218451, Int.negSucc 217323
],
  [
    Int.negSucc 24537925266377, Int.ofNat 16014806713073, Int.ofNat 31149826905427, Int.negSucc 26821215992739, Int.negSucc 6765810342893, Int.ofNat 16655196266760, Int.negSucc 2333380912600, Int.negSucc 7352218016471,
    Int.ofNat 4634856382867, Int.ofNat 331867312106, Int.negSucc 1757101450613, Int.ofNat 1083225085705, Int.negSucc 376543856984, Int.ofNat 86987436950, Int.negSucc 13809638910, Int.ofNat 1366454051,
    Int.negSucc 169030297, Int.negSucc 139605020, Int.ofNat 52310693, Int.ofNat 85810719, Int.negSucc 69672033, Int.ofNat 91953455, Int.ofNat 140738040, Int.negSucc 116609934,
    Int.negSucc 166207189, Int.ofNat 37091458, Int.ofNat 120136556, Int.ofNat 24700213, Int.negSucc 55015516, Int.negSucc 38422460, Int.ofNat 11531215, Int.ofNat 27933612,
    Int.ofNat 6313805, Int.negSucc 15151195, Int.negSucc 9655251, Int.ofNat 7349135, Int.ofNat 7842641, Int.negSucc 3944305, Int.negSucc 5167704, Int.ofNat 2706409,
    Int.ofNat 2868269, Int.negSucc 2116432, Int.negSucc 1101499, Int.ofNat 1533301, Int.negSucc 20874, Int.negSucc 808123, Int.ofNat 400031, Int.ofNat 156530,
    Int.negSucc 284574, Int.ofNat 103676, Int.ofNat 63094, Int.negSucc 82113, Int.ofNat 2879, Int.ofNat 100087, Int.negSucc 153502, Int.ofNat 173965
],
  [
    Int.ofNat 11273535131957, Int.negSucc 8296947265602, Int.negSucc 13082814848887, Int.ofNat 13264073806802, Int.ofNat 865512835781, Int.negSucc 7037980022273, Int.ofNat 2332709257653, Int.ofNat 2224197203745,
    Int.negSucc 2025020944715, Int.ofNat 252978230089, Int.ofNat 488804731419, Int.negSucc 370916574492, Int.ofNat 141357359282, Int.negSucc 34800587166, Int.ofNat 5877100610, Int.negSucc 613152473,
    Int.ofNat 63431983, Int.ofNat 49487158, Int.negSucc 52735055, Int.negSucc 30981141, Int.ofNat 63990810, Int.negSucc 46517020, Int.negSucc 73253058, Int.ofNat 64258315,
    Int.ofNat 73427792, Int.negSucc 32795350, Int.negSucc 55039084, Int.ofNat 1907229, Int.ofNat 29939748, Int.ofNat 10431433, Int.negSucc 11406838, Int.negSucc 10523392,
    Int.ofNat 2214247, Int.ofNat 7136310, Int.ofNat 827818, Int.negSucc 4263793, Int.negSucc 1126992, Int.ofNat 2537199, Int.ofNat 630525, Int.negSucc 1507722,
    Int.negSucc 150578, Int.ofNat 805265, Int.negSucc 117215, Int.negSucc 345976, Int.ofNat 183513, Int.ofNat 101660, Int.negSucc 117519, Int.ofNat 15319,
    Int.ofNat 40903, Int.negSucc 33020, Int.ofNat 12069, Int.negSucc 22009, Int.ofNat 30763, Int.negSucc 48179, Int.ofNat 60134, Int.negSucc 87260
],
  [
    Int.ofNat 363627901661, Int.ofNat 856346107250, Int.negSucc 1892045539172, Int.negSucc 699166862938, Int.ofNat 2712680223798, Int.negSucc 962281116100, Int.negSucc 1433528951218, Int.ofNat 1452899557935,
    Int.negSucc 190739755307, Int.negSucc 476815288284, Int.ofNat 396817385917, Int.negSucc 163641308240, Int.ofNat 42421402303, Int.negSucc 7299735009, Int.ofNat 752084963, Int.negSucc 40474721,
    Int.ofNat 20093419, Int.ofNat 15153477, Int.ofNat 29821836, Int.negSucc 4036984, Int.negSucc 36908200, Int.negSucc 923703, Int.ofNat 12140688, Int.negSucc 8503285,
    Int.ofNat 1149296, Int.ofNat 16118541, Int.ofNat 1248732, Int.negSucc 14202429, Int.negSucc 6115097, Int.ofNat 7702702, Int.ofNat 7386269, Int.negSucc 2264536,
    Int.negSucc 6054770, Int.negSucc 477251, Int.ofNat 4245849, Int.ofNat 1218237, Int.negSucc 2924378, Int.negSucc 969083, Int.ofNat 2081884, Int.ofNat 377736,
    Int.negSucc 1413294, Int.ofNat 175335, Int.ofNat 766656, Int.negSucc 427778, Int.negSucc 219979, Int.ofNat 328124, Int.negSucc 78383, Int.negSucc 108301,
    Int.ofNat 109610, Int.negSucc 17460, Int.negSucc 50785, Int.ofNat 74000, Int.negSucc 40656, Int.ofNat 5447, Int.ofNat 8351, Int.ofNat 15330
],
  [
    Int.negSucc 5977193791774, Int.ofNat 3053924232299, Int.ofNat 8695741567385, Int.negSucc 5683756963764, Int.negSucc 3672093824608, Int.ofNat 4611664456013, Int.ofNat 568829856204, Int.negSucc 2832360959222,
    Int.ofNat 1223956857633, Int.ofNat 446166162115, Int.negSucc 715155154052, Int.ofNat 378172700921, Int.negSucc 120257132256, Int.ofNat 25842361377, Int.negSucc 3791024464, Int.ofNat 351344587,
    Int.negSucc 55761003, Int.negSucc 40582458, Int.negSucc 8086051, Int.ofNat 16549550, Int.ofNat 12767696, Int.ofNat 26463545, Int.ofNat 19620615, Int.negSucc 22797113,
    Int.negSucc 35329809, Int.negSucc 2158214, Int.ofNat 24134479, Int.ofNat 15208695, Int.negSucc 6761738, Int.negSucc 13720363, Int.negSucc 3398435, Int.ofNat 7491370,
    Int.ofNat 6138021, Int.negSucc 2712402, Int.negSucc 5431265, Int.ofNat 507969, Int.ofNat 4012861, Int.negSucc 6457, Int.negSucc 2786025, Int.ofNat 239880,
    Int.ofNat 1768379, Int.negSucc 582586, Int.negSucc 869984, Int.ofNat 675953, Int.ofNat 180839, Int.negSucc 443324, Int.ofNat 149410, Int.ofNat 123986,
    Int.negSucc 151554, Int.ofNat 36646, Int.ofNat 55705, Int.negSucc 79101, Int.ofNat 34945, Int.ofNat 15179, Int.negSucc 36776, Int.ofNat 20259
]
]

def cd_HH_l3a_c4_fst_M : List (List Int) := cd_HH_l3a_c4_fst_p0 ++ cd_HH_l3a_c4_fst_p1 ++ cd_HH_l3a_c4_fst_p2 ++ cd_HH_l3a_c4_fst_p3 ++ cd_HH_l3a_c4_fst_p4 ++ cd_HH_l3a_c4_fst_p5 ++ cd_HH_l3a_c4_fst_p6
def cd_HH_l3a_c4_fst : List (List Int) × Nat := (cd_HH_l3a_c4_fst_M, 401204882845510)

private def cd_HH_l3a_c4_snd_p0 : List (List Int) := [
  [
    Int.ofNat 2038381, Int.negSucc 5343424, Int.ofNat 4023468, Int.negSucc 5269184, Int.ofNat 3825924, Int.negSucc 5002749, Int.ofNat 3378324, Int.negSucc 4320551,
    Int.ofNat 2535530, Int.negSucc 2950107, Int.ofNat 1182005, Int.negSucc 724606, Int.negSucc 645330, Int.ofNat 2135182, Int.negSucc 2602237, Int.ofNat 4715575,
    Int.negSucc 3948939, Int.ofNat 5449559, Int.negSucc 3720779, Int.ofNat 3043546, Int.negSucc 1363281, Int.negSucc 1712885, Int.ofNat 2237874, Int.negSucc 4992092,
    Int.ofNat 4226667, Int.negSucc 2846670, Int.ofNat 1679188, Int.ofNat 2692144, Int.negSucc 3487208, Int.ofNat 3640894, Int.negSucc 3306376, Int.negSucc 1527268,
    Int.ofNat 3513202, Int.negSucc 2648838, Int.ofNat 2362675, Int.ofNat 1802583, Int.negSucc 5162679, Int.ofNat 781711, Int.ofNat 3696514, Int.negSucc 1605923,
    Int.negSucc 1502446, Int.ofNat 1064838, Int.ofNat 355078, Int.negSucc 431324, Int.negSucc 28400, Int.ofNat 120018, Int.negSucc 12052, Int.negSucc 23642,
    Int.ofNat 5348, Int.ofNat 3271, Int.negSucc 1093, Int.negSucc 273, Int.ofNat 103, Int.negSucc 34, Int.ofNat 64, Int.ofNat 14
],
  [
    Int.ofNat 495920, Int.ofNat 147037, Int.ofNat 957155, Int.ofNat 165491, Int.ofNat 840373, Int.ofNat 190057, Int.ofNat 609520, Int.ofNat 193475,
    Int.ofNat 237148, Int.ofNat 135335, Int.negSucc 253114, Int.negSucc 20290, Int.negSucc 725222, Int.negSucc 262662, Int.negSucc 905596, Int.negSucc 485987,
    Int.negSucc 503298, Int.negSucc 503207, Int.ofNat 444570, Int.negSucc 198440, Int.ofNat 1210973, Int.ofNat 255189, Int.ofNat 704216, Int.ofNat 449199,
    Int.negSucc 1011222, Int.ofNat 250387, Int.negSucc 1620037, Int.ofNat 18709, Int.ofNat 574735, Int.negSucc 201128, Int.ofNat 1978519, Int.negSucc 553431,
    Int.negSucc 997882, Int.ofNat 231166, Int.negSucc 1483353, Int.ofNat 1010725, Int.ofNat 2271977, Int.negSucc 1552306, Int.negSucc 1594188, Int.ofNat 1183909,
    Int.ofNat 772554, Int.negSucc 615940, Int.negSucc 305304, Int.ofNat 252664, Int.ofNat 107510, Int.negSucc 90818, Int.negSucc 33635, Int.ofNat 30290,
    Int.ofNat 8756, Int.negSucc 9401, Int.negSucc 1725, Int.ofNat 2758, Int.ofNat 103, Int.negSucc 807, Int.ofNat 238, Int.ofNat 166
],
  [
    Int.ofNat 3839591, Int.negSucc 10131393, Int.ofNat 7580382, Int.negSucc 9992815, Int.ofNat 7213184, Int.negSucc 9491538, Int.ofNat 6378438, Int.negSucc 8202448,
    Int.ofNat 4801996, Int.negSucc 5606755, Int.ofNat 2262988, Int.negSucc 1385495, Int.negSucc 1176283, Int.ofNat 4044270, Int.negSucc 4877712, Int.ofNat 8947959,
    Int.negSucc 7453713, Int.ofNat 10347589, Int.negSucc 7073259, Int.ofNat 5783318, Int.negSucc 2647949, Int.negSucc 3246697, Int.ofNat 4199256, Int.negSucc 9474588,
    Int.ofNat 8054261, Int.negSucc 5409838, Int.ofNat 3262840, Int.ofNat 5093200, Int.negSucc 6629170, Int.ofNat 6908230, Int.negSucc 6359213, Int.negSucc 2863642,
    Int.ofNat 6698871, Int.negSucc 5029980, Int.ofNat 4547865, Int.ofNat 3366652, Int.negSucc 9885822, Int.ofNat 1553820, Int.ofNat 7075578, Int.negSucc 3097318,
    Int.negSucc 2881217, Int.ofNat 2045714, Int.ofNat 686374, Int.negSucc 828756, Int.negSucc 58582, Int.ofNat 231540, Int.negSucc 21358, Int.negSucc 46172,
    Int.ofNat 9757, Int.ofNat 6622, Int.negSucc 2000, Int.negSucc 640, Int.ofNat 192, Int.negSucc 29, Int.ofNat 111, Int.ofNat 20
],
  [
    Int.ofNat 1097196, Int.negSucc 1001761, Int.ofNat 2129583, Int.negSucc 944293, Int.ofNat 1910510, Int.negSucc 819646, Int.ofNat 1473584, Int.negSucc 616064,
    Int.ofNat 755508, Int.negSucc 332953, Int.negSucc 228339, Int.ofNat 4593, Int.negSucc 1275394, Int.ofNat 337658, Int.negSucc 1931654, Int.ofNat 576030,
    Int.negSucc 1638994, Int.ofNat 608115, Int.negSucc 240411, Int.ofNat 333003, Int.ofNat 1393221, Int.negSucc 216839, Int.ofNat 1568848, Int.negSucc 645275,
    Int.negSucc 310524, Int.negSucc 274141, Int.negSucc 1819876, Int.ofNat 754987, Int.negSucc 157893, Int.ofNat 599561, Int.ofNat 1850243, Int.negSucc 1146260,
    Int.negSucc 391620, Int.negSucc 344350, Int.negSucc 1421721, Int.ofNat 1783778, Int.ofNat 1705000, Int.negSucc 1819751, Int.negSucc 1159405, Int.ofNat 1110564,
    Int.ofNat 638603, Int.negSucc 510070, Int.negSucc 319861, Int.ofNat 209054, Int.ofNat 140799, Int.negSucc 84863, Int.negSucc 50419, Int.ofNat 33121,
    Int.ofNat 13904, Int.negSucc 11529, Int.negSucc 2799, Int.ofNat 3602, Int.ofNat 208, Int.negSucc 1090, Int.ofNat 327, Int.ofNat 228
],
  [
    Int.ofNat 3002420, Int.negSucc 8134406, Int.ofNat 5931728, Int.negSucc 8028110, Int.ofNat 5657511, Int.negSucc 7634134, Int.ofNat 5027132, Int.negSucc 6607655,
    Int.ofNat 3824355, Int.negSucc 4526237, Int.ofNat 1867375, Int.negSucc 1127158, Int.negSucc 816101, Int.ofNat 3256841, Int.negSucc 3757488, Int.ofNat 7223480,
    Int.negSucc 5888879, Int.ofNat 8359751, Int.negSucc 5735361, Int.ofNat 4672690, Int.negSucc 2311616, Int.negSucc 2622052, Int.ofNat 3249206, Int.negSucc 7648407,
    Int.ofNat 6599760, Int.negSucc 4377847, Int.ofNat 2859722, Int.ofNat 4067565, Int.negSucc 5389795, Int.ofNat 5566013, Int.negSucc 5388566, Int.negSucc 2206635,
    Int.ofNat 5509566, Int.negSucc 4067048, Int.ofNat 3864237, Int.ofNat 2547700, Int.negSucc 8253314, Int.ofNat 1475989, Int.ofNat 5900688, Int.negSucc 2658669,
    Int.negSucc 2419309, Int.ofNat 1731673, Int.ofNat 592702, Int.negSucc 702052, Int.negSucc 61498, Int.ofNat 199061, Int.negSucc 12717, Int.negSucc 41422,
    Int.ofNat 6714, Int.ofNat 6646, Int.negSucc 1397, Int.negSucc 896, Int.ofNat 147, Int.ofNat 85, Int.ofNat 56, Int.negSucc 5
],
  [
    Int.ofNat 2206569, Int.negSucc 3180141, Int.ofNat 4294780, Int.negSucc 3053137, Int.ofNat 3893180, Int.negSucc 2746959, Int.ofNat 3086437, Int.negSucc 2174104,
    Int.ofNat 1744064, Int.negSucc 1252786, Int.negSucc 137491, Int.ofNat 17337, Int.negSucc 2240780, Int.ofNat 1449601, Int.negSucc 3789852, Int.ofNat 2581946,
    Int.negSucc 3740044, Int.ofNat 2728671, Int.negSucc 1562932, Int.ofNat 1365274, Int.ofNat 1648457, Int.negSucc 1093070, Int.ofNat 3137990, Int.negSucc 2719532,
    Int.ofNat 1060699, Int.negSucc 1287396, Int.negSucc 2092517, Int.ofNat 2123359, Int.negSucc 1554302, Int.ofNat 2118154, Int.ofNat 1494923, Int.negSucc 2221689,
    Int.ofNat 790686, Int.negSucc 1438683, Int.negSucc 1219243, Int.ofNat 3179324, Int.ofNat 521696, Int.negSucc 2241869, Int.negSucc 262871, Int.ofNat 915339,
    Int.ofNat 348018, Int.negSucc 282668, Int.negSucc 330980, Int.ofNat 115611, Int.ofNat 197203, Int.negSucc 69429, Int.negSucc 79923, Int.ofNat 36947,
    Int.ofNat 23031, Int.negSucc 15043, Int.negSucc 4707, Int.ofNat 5043, Int.ofNat 395, Int.negSucc 1578, Int.ofNat 482, Int.ofNat 334
],
  [
    Int.ofNat 1273877, Int.negSucc 3910891, Int.ofNat 2522615, Int.negSucc 3863681, Int.ofNat 2425050, Int.negSucc 3679287, Int.ofNat 2191327, Int.negSucc 3185675,
    Int.ofNat 1727558, Int.negSucc 2170446, Int.ofNat 941140, Int.negSucc 499539, Int.negSucc 194548, Int.ofNat 1662367, Int.negSucc 1537797, Int.ofNat 3612098,
    Int.negSucc 2666984, Int.ofNat 4142322, Int.negSucc 2868049, Int.ofNat 2272607, Int.negSucc 1453447, Int.negSucc 1354439, Int.ofNat 1360417, Int.negSucc 3802977,
    Int.ofNat 3470229, Int.negSucc 2160091, Int.ofNat 1844564, Int.ofNat 1956043, Int.negSucc 2774376, Int.ofNat 2729480, Int.negSucc 3175012, Int.negSucc 897206,
    Int.ofNat 2963001, Int.negSucc 2029119, Int.ofNat 2294610, Int.ofNat 920537, Int.negSucc 4659148, Int.ofNat 1193849, Int.ofNat 3325150, Int.negSucc 1658110,
    Int.negSucc 1395773, Int.ofNat 1034564, Int.ofNat 372508, Int.negSucc 420959, Int.negSucc 58234, Int.ofNat 125146, Int.ofNat 2221, Int.negSucc 29346,
    Int.ofNat 1196, Int.ofNat 5992, Int.negSucc 304, Int.negSucc 1220, Int.ofNat 66, Int.ofNat 265, Int.negSucc 42, Int.negSucc 48
],
  [
    Int.ofNat 3461024, Int.negSucc 5807700, Int.ofNat 6748856, Int.negSucc 5608987, Int.ofNat 6158303, Int.negSucc 5106428, Int.ofNat 4962605, Int.negSucc 4116350,
    Int.ofNat 2952365, Int.negSucc 2449668, Int.ofNat 92211, Int.negSucc 61970, Int.negSucc 3192504, Int.ofNat 2717877, Int.negSucc 5792435, Int.ofNat 4978953,
    Int.negSucc 6130851, Int.ofNat 5321985, Int.negSucc 3222250, Int.ofNat 2677438, Int.ofNat 1710076, Int.negSucc 2097723, Int.ofNat 4838193, Int.negSucc 5217463,
    Int.ofNat 2829580, Int.negSucc 2560167, Int.negSucc 2131938, Int.ofNat 3697400, Int.negSucc 3256959, Int.ofNat 3949973, Int.ofNat 761800, Int.negSucc 3385812,
    Int.ofNat 2304415, Int.negSucc 2766056, Int.negSucc 742317, Int.ofNat 4670727, Int.negSucc 1198471, Int.negSucc 2520383, Int.ofNat 1013483, Int.ofNat 528213,
    Int.negSucc 101658, Int.ofNat 63345, Int.negSucc 299478, Int.negSucc 25998, Int.ofNat 246837, Int.negSucc 39635, Int.negSucc 109136, Int.ofNat 37384,
    Int.ofNat 32296, Int.negSucc 17862, Int.negSucc 6655, Int.ofNat 6344, Int.ofNat 592, Int.negSucc 2037, Int.ofNat 632, Int.ofNat 435
]
]

private def cd_HH_l3a_c4_snd_p1 : List (List Int) := [
  [
    Int.negSucc 1466640, Int.ofNat 2946576, Int.negSucc 2890447, Int.ofNat 2912126, Int.negSucc 2732394, Int.ofNat 2783191, Int.negSucc 2377615, Int.ofNat 2446581,
    Int.negSucc 1721587, Int.ofNat 1763911, Int.negSucc 701806, Int.ofNat 645198, Int.ofNat 596339, Int.negSucc 817276, Int.ofNat 1833328, Int.negSucc 2197130,
    Int.ofNat 2428037, Int.negSucc 2726995, Int.ofNat 1847015, Int.negSucc 1704032, Int.ofNat 169369, Int.ofNat 621593, Int.negSucc 1519112, Int.ofNat 2416028,
    Int.negSucc 1696147, Int.ofNat 1496086, Int.negSucc 58166, Int.negSucc 1383586, Int.ofNat 1465258, Int.negSucc 1873974, Int.ofNat 671632, Int.ofNat 1104223,
    Int.negSucc 1223084, Int.ofNat 1283452, Int.negSucc 448376, Int.negSucc 1557994, Int.ofNat 1400987, Int.ofNat 550314, Int.negSucc 1000895, Int.ofNat 82668,
    Int.ofNat 339804, Int.negSucc 150343, Int.negSucc 19494, Int.ofNat 56622, Int.negSucc 38373, Int.negSucc 3226, Int.ofNat 21366, Int.negSucc 6531,
    Int.negSucc 6369, Int.ofNat 3824, Int.ofNat 1191, Int.negSucc 1406, Int.negSucc 42, Int.ofNat 459, Int.negSucc 176, Int.negSucc 97
],
  [
    Int.ofNat 4011638, Int.negSucc 7385774, Int.ofNat 7840292, Int.negSucc 7172407, Int.ofNat 7210392, Int.negSucc 6604544, Int.ofNat 5917133, Int.negSucc 5429324,
    Int.ofNat 3709246, Int.negSucc 3371080, Int.ofNat 511231, Int.negSucc 327563, Int.negSucc 3259866, Int.ofNat 3314282, Int.negSucc 6426227, Int.ofNat 6371847,
    Int.negSucc 7223705, Int.ofNat 6966458, Int.negSucc 4371636, Int.ofNat 3621616, Int.ofNat 1158288, Int.negSucc 2583414, Int.ofNat 5400140, Int.negSucc 6711944,
    Int.ofNat 4170838, Int.negSucc 3443166, Int.negSucc 1460054, Int.ofNat 4463202, Int.negSucc 4327667, Int.ofNat 5049874, Int.negSucc 413300, Int.negSucc 3766546,
    Int.ofNat 3428722, Int.negSucc 3580553, Int.ofNat 105319, Int.ofNat 5103360, Int.negSucc 2941399, Int.negSucc 2130142, Int.ofNat 2253624, Int.negSucc 71340,
    Int.negSucc 612877, Int.ofNat 444888, Int.negSucc 171311, Int.negSucc 181070, Int.ofNat 231871, Int.ofNat 5348, Int.negSucc 111151, Int.ofNat 27514,
    Int.ofNat 33603, Int.negSucc 16107, Int.negSucc 6959, Int.ofNat 6063, Int.ofNat 637, Int.negSucc 1996, Int.ofNat 635, Int.ofNat 430
],
  [
    Int.negSucc 4482463, Int.ofNat 10725847, Int.negSucc 8857594, Int.ofNat 10615969, Int.negSucc 8449476, Int.ofNat 10163868, Int.negSucc 7498850, Int.ofNat 8926682,
    Int.negSucc 5677253, Int.ofNat 6355704, Int.negSucc 2733576, Int.ofNat 2088157, Int.ofNat 1218522, Int.negSucc 3510559, Int.ofNat 5359479, Int.negSucc 8736510,
    Int.ofNat 8033635, Int.negSucc 10557443, Int.ofNat 7277108, Int.negSucc 6312219, Int.ofNat 2311791, Int.ofNat 2775479, Int.negSucc 4548154, Int.ofNat 9455014,
    Int.negSucc 7685936, Int.ofNat 5715041, Int.negSucc 2559038, Int.negSucc 5068781, Int.ofNat 6285431, Int.negSucc 7100657, Int.ofNat 5386837, Int.ofNat 3213816,
    Int.negSucc 6063280, Int.ofNat 5054604, Int.negSucc 3829334, Int.negSucc 4151086, Int.ofNat 8605722, Int.negSucc 443419, Int.negSucc 6124800, Int.ofNat 2231293,
    Int.ofNat 2417029, Int.negSucc 1577134, Int.negSucc 512358, Int.ofNat 631698, Int.ofNat 3510, Int.negSucc 161581, Int.ofNat 36508, Int.ofNat 24006,
    Int.negSucc 13191, Int.negSucc 181, Int.ofNat 2544, Int.negSucc 1153, Int.negSucc 142, Int.ofNat 544, Int.negSucc 289, Int.negSucc 124
],
  [
    Int.ofNat 2704406, Int.negSucc 5698857, Int.ofNat 5315836, Int.negSucc 5596670, Int.ofNat 4983444, Int.negSucc 5275036, Int.ofNat 4264990, Int.negSucc 4515518,
    Int.ofNat 2975105, Int.negSucc 3059142, Int.ofNat 1010192, Int.negSucc 759364, Int.negSucc 1457129, Int.ofNat 2148568, Int.negSucc 3782341, Int.ofNat 4758507,
    Int.negSucc 4866040, Int.ofNat 5524403, Int.negSucc 3675191, Int.ofNat 3136078, Int.negSucc 299435, Int.negSucc 1692961, Int.ofNat 3212298, Int.negSucc 5118914,
    Int.ofNat 3732705, Int.negSucc 2903089, Int.ofNat 257654, Int.ofNat 3040627, Int.negSucc 3378767, Int.ofNat 3876866, Int.negSucc 1748059, Int.negSucc 2253455,
    Int.ofNat 3010822, Int.negSucc 2775022, Int.ofNat 1176327, Int.ofNat 3014076, Int.negSucc 3603003, Int.negSucc 574493, Int.ofNat 2618259, Int.negSucc 736685,
    Int.negSucc 926319, Int.ofNat 657840, Int.ofNat 79640, Int.negSucc 265770, Int.ofNat 89505, Int.ofNat 53912, Int.negSucc 54182, Int.ofNat 2042,
    Int.ofNat 17181, Int.negSucc 5752, Int.negSucc 3576, Int.ofNat 2594, Int.ofNat 332, Int.negSucc 917, Int.ofNat 318, Int.ofNat 201
],
  [
    Int.negSucc 5551311, Int.ofNat 13917979, Int.negSucc 10986831, Int.ofNat 13798064, Int.negSucc 10534056, Int.ofNat 13251720, Int.negSucc 9445996, Int.ofNat 11691546,
    Int.negSucc 7307310, Int.ofNat 8382927, Int.negSucc 3773187, Int.ofNat 2827126, Int.ofNat 1089519, Int.negSucc 4517423, Int.ofNat 6369968, Int.negSucc 11415916,
    Int.ofNat 10076857, Int.negSucc 13860703, Int.ofNat 9639731, Int.negSucc 8323131, Int.ofNat 3659558, Int.ofNat 3596262, Int.negSucc 5449050, Int.ofNat 12374724,
    Int.negSucc 10403116, Int.ofNat 7548854, Int.negSucc 4147829, Int.negSucc 6466096, Int.ofNat 8346984, Int.negSucc 9273065, Int.ofNat 7938834, Int.ofNat 3837553,
    Int.negSucc 8273748, Int.ofNat 6647730, Int.negSucc 5685189, Int.negSucc 4856150, Int.ofNat 12197781, Int.negSucc 1332336, Int.negSucc 8657592, Int.ofNat 3455088,
    Int.ofNat 3479563, Int.negSucc 2334063, Int.negSucc 801303, Int.ofNat 937607, Int.ofNat 52766, Int.negSucc 252249, Int.ofNat 32431, Int.ofNat 45362,
    Int.negSucc 13329, Int.negSucc 4611, Int.ofNat 2595, Int.negSucc 235, Int.negSucc 158, Int.ofNat 345, Int.negSucc 268, Int.negSucc 88
],
  [
    Int.negSucc 707352, Int.ofNat 114421, Int.negSucc 1324883, Int.negSucc 7708, Int.negSucc 1039559, Int.negSucc 239762, Int.negSucc 523130, Int.negSucc 544510,
    Int.ofNat 237985, Int.negSucc 842520, Int.ofNat 1160263, Int.negSucc 1009029, Int.ofNat 1974191, Int.negSucc 911671, Int.ofNat 2204261, Int.negSucc 500129,
    Int.ofNat 1376381, Int.ofNat 98979, Int.negSucc 445141, Int.ofNat 590987, Int.negSucc 2106367, Int.ofNat 687688, Int.negSucc 1802341, Int.ofNat 305259,
    Int.ofNat 735133, Int.negSucc 388787, Int.ofNat 2395950, Int.negSucc 852980, Int.ofNat 113310, Int.negSucc 151635, Int.negSucc 2376957, Int.ofNat 1216457,
    Int.ofNat 445206, Int.ofNat 80528, Int.ofNat 1831928, Int.negSucc 1668134, Int.negSucc 2080091, Int.ofNat 1784287, Int.ofNat 1345004, Int.negSucc 1067998,
    Int.negSucc 714665, Int.ofNat 468683, Int.ofNat 354993, Int.negSucc 186121, Int.negSucc 157813, Int.ofNat 76862, Int.ofNat 57385, Int.negSucc 31352,
    Int.negSucc 16118, Int.ofNat 11330, Int.ofNat 3338, Int.negSucc 3606, Int.negSucc 316, Int.ofNat 1089, Int.negSucc 296, Int.negSucc 228
],
  [
    Int.negSucc 2028530, Int.ofNat 5702260, Int.negSucc 4036802, Int.ofNat 5685590, Int.negSucc 3938547, Int.ofNat 5521536, Int.negSucc 3653250, Int.ofNat 4955575,
    Int.negSucc 3017464, Int.ofNat 3660196, Int.negSucc 1864836, Int.ofNat 1394145, Int.negSucc 135431, Int.negSucc 1685257, Int.ofNat 1954269, Int.negSucc 4655248,
    Int.ofNat 3743452, Int.negSucc 5806784, Int.ofNat 4148573, Int.negSucc 3595979, Int.ofNat 2197389, Int.ofNat 1363685, Int.negSucc 1717978, Int.ofNat 5105397,
    Int.negSucc 4636661, Int.ofNat 3248208, Int.negSucc 2530566, Int.negSucc 2468832, Int.ofNat 3531105, Int.negSucc 3837288, Int.ofNat 4156784, Int.ofNat 1210725,
    Int.negSucc 3707503, Int.ofNat 2787709, Int.negSucc 3016407, Int.negSucc 1460203, Int.ofNat 5919207, Int.negSucc 1247707, Int.negSucc 4168631, Int.ofNat 1911032,
    Int.ofNat 1729698, Int.negSucc 1203422, Int.negSucc 454543, Int.ofNat 484839, Int.ofNat 68660, Int.negSucc 140451, Int.negSucc 1882, Int.ofNat 31395,
    Int.negSucc 1528, Int.negSucc 5947, Int.ofNat 317, Int.ofNat 1090, Int.negSucc 26, Int.negSucc 198, Int.negSucc 10, Int.ofNat 33
],
  [
    Int.negSucc 3736605, Int.ofNat 6128568, Int.negSucc 7263904, Int.ofNat 5871076, Int.negSucc 6559649, Int.ofNat 5248230, Int.negSucc 5160826, Int.ofNat 4076983,
    Int.negSucc 2854082, Int.ofNat 2183740, Int.ofNat 366689, Int.negSucc 431795, Int.ofNat 3983770, Int.negSucc 3361313, Int.ofNat 6723498, Int.negSucc 5595260,
    Int.ofNat 6833343, Int.negSucc 5670033, Int.ofNat 3304613, Int.negSucc 2570771, Int.negSucc 2321891, Int.ofNat 2609903, Int.negSucc 5625374, Int.ofNat 5742882,
    Int.negSucc 2983915, Int.ofNat 2571914, Int.ofNat 2742152, Int.negSucc 4247850, Int.ofNat 3673332, Int.negSucc 4263664, Int.negSucc 1165478, Int.ofNat 3890425,
    Int.negSucc 2582634, Int.ofNat 3016996, Int.ofNat 1076550, Int.negSucc 5270443, Int.ofNat 1142806, Int.ofNat 2860541, Int.negSucc 1037039, Int.negSucc 580581,
    Int.ofNat 62402, Int.negSucc 95515, Int.ofNat 368110, Int.ofNat 42572, Int.negSucc 294667, Int.ofNat 41013, Int.ofNat 129880, Int.negSucc 41959,
    Int.negSucc 38562, Int.ofNat 20435, Int.ofNat 8015, Int.negSucc 7313, Int.negSucc 755, Int.ofNat 2351, Int.negSucc 711, Int.negSucc 503
]
]

private def cd_HH_l3a_c4_snd_p2 : List (List Int) := [
  [
    Int.ofNat 4656895, Int.negSucc 10876212, Int.ofNat 9191383, Int.negSucc 10747441, Int.ofNat 8734284, Int.negSucc 10256723, Int.ofNat 7691630, Int.negSucc 8961718,
    Int.ofNat 5728024, Int.negSucc 6319290, Int.ofNat 2601860, Int.negSucc 1980777, Int.negSucc 1529174, Int.ofNat 3665821, Int.negSucc 5759394, Int.ofNat 8892348,
    Int.negSucc 8337114, Int.ofNat 10653904, Int.negSucc 7286388, Int.ofNat 6302486, Int.negSucc 2007534, Int.negSucc 2889470, Int.ofNat 4869365, Int.negSucc 9588552,
    Int.ofNat 7631997, Int.negSucc 5718749, Int.ofNat 2202873, Int.ofNat 5241445, Int.negSucc 6341656, Int.ofNat 7189823, Int.negSucc 5047868, Int.negSucc 3436425,
    Int.ofNat 6021537, Int.negSucc 5103991, Int.ofNat 3566770, Int.ofNat 4460375, Int.negSucc 8320588, Int.ofNat 133317, Int.ofNat 5940485, Int.negSucc 2047072,
    Int.negSucc 2316916, Int.ofNat 1494383, Int.ofNat 461766, Int.negSucc 598057, Int.ofNat 18916, Int.ofNat 147881, Int.negSucc 44501, Int.negSucc 18652,
    Int.ofNat 15357, Int.negSucc 1668, Int.negSucc 2964, Int.ofNat 1721, Int.ofNat 168, Int.negSucc 711, Int.ofNat 339, Int.ofNat 158
],
  [
    Int.negSucc 2170440, Int.ofNat 4699871, Int.negSucc 4284843, Int.ofNat 4653296, Int.negSucc 4073586, Int.ofNat 4461069, Int.negSucc 3586801, Int.ofNat 3934638,
    Int.negSucc 2664979, Int.ofNat 2840030, Int.negSucc 1197851, Int.ofNat 1019545, Int.ofNat 725441, Int.negSucc 1381578, Int.ofNat 2651402, Int.negSucc 3654772,
    Int.ofNat 3738606, Int.negSucc 4514781, Int.ofNat 3108058, Int.negSucc 2789606, Int.ofNat 642447, Int.ofNat 1083659, Int.negSucc 2254676, Int.ofNat 4039645,
    Int.negSucc 3079089, Int.ofNat 2500687, Int.negSucc 582998, Int.negSucc 2241790, Int.ofNat 2606303, Int.negSucc 3131902, Int.ofNat 1710331, Int.ofNat 1618965,
    Int.negSucc 2367026, Int.ofNat 2221845, Int.negSucc 1188305, Int.negSucc 2236471, Int.ofNat 3059068, Int.ofNat 325348, Int.negSucc 2179423, Int.ofNat 626644,
    Int.ofNat 793236, Int.negSucc 523173, Int.negSucc 101168, Int.ofNat 208795, Int.negSucc 50297, Int.negSucc 43964, Int.ofNat 34571, Int.ofNat 79,
    Int.negSucc 11107, Int.ofNat 3643, Int.ofNat 2279, Int.negSucc 1717, Int.negSucc 188, Int.ofNat 621, Int.negSucc 233, Int.negSucc 137
],
  [
    Int.ofNat 5511047, Int.negSucc 13779236, Int.ofNat 10920254, Int.negSucc 13689129, Int.ofNat 10509533, Int.negSucc 13204486, Int.ofNat 9490920, Int.negSucc 11739114,
    Int.ofNat 7443794, Int.negSucc 8552419, Int.ofNat 4008248, Int.negSucc 3123556, Int.negSucc 777794, Int.ofNat 4134335, Int.negSucc 6043536, Int.ofNat 11048874,
    Int.negSucc 9832969, Int.ofNat 13657795, Int.negSucc 9576350, Int.ofNat 8398156, Int.negSucc 3811115, Int.negSucc 3287260, Int.ofNat 5173656, Int.negSucc 12082686,
    Int.ofNat 10213350, Int.negSucc 7550568, Int.ofNat 4227228, Int.ofNat 6206971, Int.negSucc 8082614, Int.ofNat 9134572, Int.negSucc 7870342, Int.negSucc 3680165,
    Int.ofNat 8016431, Int.negSucc 6530070, Int.ofNat 5648557, Int.ofNat 4740339, Int.negSucc 11930350, Int.ofNat 1276948, Int.ofNat 8436433, Int.negSucc 3328973,
    Int.negSucc 3388852, Int.ofNat 2244696, Int.ofNat 784628, Int.negSucc 899506, Int.negSucc 55391, Int.ofNat 241238, Int.negSucc 29631, Int.negSucc 43159,
    Int.ofNat 12350, Int.ofNat 4318, Int.negSucc 2381, Int.ofNat 260, Int.ofNat 124, Int.negSucc 348, Int.ofNat 273, Int.ofNat 88
],
  [
    Int.ofNat 2843136, Int.negSucc 3750374, Int.ofNat 5467639, Int.negSucc 3457195, Int.ofNat 4752861, Int.negSucc 2818370, Int.ofNat 3394621, Int.negSucc 1762646,
    Int.ofNat 1262706, Int.negSucc 270888, Int.negSucc 1553557, Int.ofNat 1517845, Int.negSucc 4475714, Int.ofNat 3198858, Int.negSucc 6285252, Int.ofNat 4079989,
    Int.negSucc 5490678, Int.ofNat 3388379, Int.negSucc 1562852, Int.ofNat 846219, Int.ofNat 3473560, Int.negSucc 2486462, Int.ofNat 5246782, Int.negSucc 3927575,
    Int.ofNat 1265153, Int.negSucc 1131419, Int.negSucc 3912799, Int.ofNat 3543296, Int.negSucc 2554878, Int.ofNat 2786727, Int.ofNat 2807302, Int.negSucc 3561455,
    Int.ofNat 1406728, Int.negSucc 1994657, Int.negSucc 2287287, Int.ofNat 4752127, Int.ofNat 933299, Int.negSucc 3213172, Int.negSucc 373507, Int.ofNat 1123597,
    Int.ofNat 528468, Int.negSucc 234094, Int.negSucc 539961, Int.ofNat 85475, Int.ofNat 332781, Int.negSucc 77473, Int.negSucc 137653, Int.ofNat 50437,
    Int.ofNat 40410, Int.negSucc 22294, Int.negSucc 8487, Int.ofNat 7740, Int.ofNat 853, Int.negSucc 2447, Int.ofNat 695, Int.ofNat 523
],
  [
    Int.negSucc 4281751, Int.ofNat 9702123, Int.negSucc 8421996, Int.ofNat 9531766, Int.negSucc 7914934, Int.ofNat 8987219, Int.negSucc 6815136, Int.ofNat 7687740,
    Int.negSucc 4830855, Int.ofNat 5180909, Int.negSucc 1784199, Int.ofNat 1211275, Int.ofNat 2097103, Int.negSucc 3805543, Int.ofNat 5872267, Int.negSucc 8279891,
    Int.ofNat 7863908, Int.negSucc 9524400, Int.ofNat 6353249, Int.negSucc 5317916, Int.ofNat 1136484, Int.ofNat 2999792, Int.negSucc 4950396, Int.ofNat 8770720,
    Int.negSucc 6719420, Int.ofNat 4925414, Int.negSucc 1316205, Int.negSucc 5048252, Int.ofNat 5852944, Int.negSucc 6477708, Int.ofNat 3964515, Int.ofNat 3443807,
    Int.negSucc 5440411, Int.ofNat 4611879, Int.negSucc 2755366, Int.negSucc 4400204, Int.ofNat 7101409, Int.ofNat 225519, Int.negSucc 5131922, Int.ofNat 1683768,
    Int.ofNat 1963701, Int.negSucc 1295854, Int.negSucc 342573, Int.ofNat 521285, Int.negSucc 54410, Int.negSucc 123621, Int.ofNat 54633, Int.ofNat 11582,
    Int.negSucc 18045, Int.ofNat 3694, Int.ofNat 3559, Int.negSucc 2288, Int.negSucc 252, Int.ofNat 863, Int.negSucc 357, Int.negSucc 190
],
  [
    Int.ofNat 2018062, Int.negSucc 4282134, Int.ofNat 3974950, Int.negSucc 4222400, Int.ofNat 3751362, Int.negSucc 4013988, Int.ofNat 3254663, Int.negSucc 3489489,
    Int.ofNat 2341855, Int.negSucc 2445838, Int.ofNat 924318, Int.negSucc 756786, Int.negSucc 889325, Int.ofNat 1423698, Int.negSucc 2644157, Int.ofNat 3435426,
    Int.negSucc 3537753, Int.ofNat 4117191, Int.negSucc 2783736, Int.ofNat 2445920, Int.negSucc 380022, Int.negSucc 1116727, Int.ofNat 2241266, Int.negSucc 3744088,
    Int.ofNat 2772731, Int.negSucc 2221394, Int.ofNat 326971, Int.ofNat 2155874, Int.negSucc 2430073, Int.ofNat 2869199, Int.negSucc 1385851, Int.negSucc 1591944,
    Int.ofNat 2171321, Int.negSucc 2037816, Int.ofNat 946599, Int.ofNat 2167463, Int.negSucc 2677666, Int.negSucc 408943, Int.ofNat 1926640, Int.negSucc 519562,
    Int.negSucc 688462, Int.ofNat 460369, Int.ofNat 70871, Int.negSucc 184417, Int.ofNat 56879, Int.ofNat 36897, Int.negSucc 35800, Int.ofNat 1599,
    Int.ofNat 11352, Int.negSucc 4006, Int.negSucc 2331, Int.ofNat 1791, Int.ofNat 197, Int.negSucc 633, Int.ofNat 229, Int.ofNat 138
],
  [
    Int.negSucc 5487689, Int.ofNat 13526462, Int.negSucc 10866326, Int.ofNat 13426636, Int.negSucc 10434080, Int.ofNat 12929733, Int.negSucc 9380928, Int.ofNat 11464705,
    Int.negSucc 7291870, Int.ofNat 8313118, Int.negSucc 3821774, Int.ofNat 2975995, Int.ofNat 963766, Int.negSucc 4129991, Int.ofNat 6158693, Int.negSucc 10872053,
    Int.ofNat 9791060, Int.negSucc 13378914, Int.ofNat 9345044, Int.negSucc 8183272, Int.ofNat 3511693, Int.ofNat 3279685, Int.negSucc 5264350, Int.ofNat 11872728,
    Int.negSucc 9927094, Int.ofNat 7369001, Int.negSucc 3880137, Int.negSucc 6170385, Int.ofNat 7927712, Int.negSucc 8975542, Int.ofNat 7447088, Int.ofNat 3740280,
    Int.negSucc 7799510, Int.ofNat 6413127, Int.negSucc 5331179, Int.negSucc 4838044, Int.ofNat 11452851, Int.negSucc 1045451, Int.negSucc 8110609, Int.ofNat 3138291,
    Int.ofNat 3236856, Int.negSucc 2144959, Int.negSucc 727002, Int.ofNat 859642, Int.ofNat 35622, Int.negSucc 227366, Int.ofNat 35844, Int.ofNat 38599,
    Int.negSucc 14025, Int.negSucc 2890, Int.ofNat 2736, Int.negSucc 685, Int.negSucc 161, Int.ofNat 472, Int.negSucc 304, Int.negSucc 114
],
  [
    Int.negSucc 3349970, Int.ofNat 4328195, Int.negSucc 6443436, Int.ofNat 3987697, Int.negSucc 5604156, Int.ofNat 3247009, Int.negSucc 4007250, Int.ofNat 2025790,
    Int.negSucc 1497385, Int.ofNat 304635, Int.ofNat 1821739, Int.negSucc 1753920, Int.ofNat 5267512, Int.negSucc 3684231, Int.ofNat 7398185, Int.negSucc 4694349,
    Int.ofNat 6447467, Int.negSucc 3900414, Int.ofNat 1792510, Int.negSucc 978737, Int.negSucc 4153391, Int.ofNat 2867158, Int.negSucc 6194735, Int.ofNat 4549808,
    Int.negSucc 1407127, Int.ofNat 1317250, Int.ofNat 4711271, Int.negSucc 4142210, Int.ofNat 2963306, Int.negSucc 3268465, Int.negSucc 3441671, Int.ofNat 4210774,
    Int.negSucc 1595243, Int.ofNat 2355464, Int.ofNat 2795719, Int.negSucc 5662248, Int.negSucc 1241703, Int.ofNat 3851096, Int.ofNat 542516, Int.negSucc 1353877,
    Int.negSucc 684354, Int.ofNat 282726, Int.ofNat 671555, Int.negSucc 102524, Int.negSucc 409906, Int.ofNat 93290, Int.ofNat 169386, Int.negSucc 61062,
    Int.negSucc 49867, Int.ofNat 27113, Int.ofNat 10542, Int.negSucc 9456, Int.negSucc 1086, Int.ofNat 3003, Int.negSucc 846, Int.negSucc 643
]
]

private def cd_HH_l3a_c4_snd_p3 : List (List Int) := [
  [
    Int.ofNat 9301162, Int.negSucc 21743315, Int.ofNat 18330768, Int.negSucc 21427798, Int.ofNat 17337446, Int.negSucc 20332539, Int.ofNat 15126227, Int.negSucc 17582417,
    Int.ofNat 11042798, Int.negSucc 12117792, Int.ofNat 4639692, Int.negSucc 3295004, Int.negSucc 3708191, Int.ofNat 8029279, Int.negSucc 12116169, Int.ofNat 18317703,
    Int.negSucc 17030095, Int.ofNat 21463793, Int.negSucc 14531479, Int.ofNat 12298919, Int.negSucc 3589211, Int.negSucc 6353741, Int.ofNat 10274023, Int.negSucc 19576721,
    Int.ofNat 15478916, Int.negSucc 11316788, Int.ofNat 4098484, Int.ofNat 10934137, Int.negSucc 13130380, Int.ofNat 14554349, Int.negSucc 10042668, Int.negSucc 7171511,
    Int.ofNat 12474554, Int.negSucc 10404595, Int.ofNat 7063368, Int.ofNat 9159666, Int.negSucc 16987269, Int.ofNat 358864, Int.ofNat 12194905, Int.negSucc 4352509,
    Int.negSucc 4739835, Int.ofNat 3183393, Int.ofNat 912749, Int.negSucc 1281098, Int.ofNat 66091, Int.ofNat 319274, Int.negSucc 104183, Int.negSucc 40843,
    Int.ofNat 35755, Int.negSucc 3519, Int.negSucc 7121, Int.ofNat 3750, Int.ofNat 530, Int.negSucc 1551, Int.ofNat 691, Int.ofNat 349
],
  [
    Int.ofNat 1532110, Int.negSucc 326731, Int.ofNat 2870102, Int.negSucc 59809, Int.ofNat 2253319, Int.ofNat 450506, Int.ofNat 1135984, Int.ofNat 1129590,
    Int.negSucc 514096, Int.ofNat 1813713, Int.negSucc 2522261, Int.ofNat 2238885, Int.negSucc 4313824, Int.ofNat 2112302, Int.negSucc 4863712, Int.ofNat 1292808,
    Int.negSucc 3129537, Int.negSucc 6038, Int.ofNat 801495, Int.negSucc 1199720, Int.ofNat 4500876, Int.negSucc 1629826, Int.ofNat 4057326, Int.negSucc 939308,
    Int.negSucc 1298127, Int.ofNat 702220, Int.negSucc 5097820, Int.ofNat 2030737, Int.negSucc 566758, Int.ofNat 587510, Int.ofNat 4904559, Int.negSucc 2720745,
    Int.negSucc 592973, Int.negSucc 447126, Int.negSucc 3800991, Int.ofNat 3731063, Int.ofNat 4000464, Int.negSucc 3626351, Int.negSucc 2542565, Int.ofNat 1965913,
    Int.ofNat 1431566, Int.negSucc 780044, Int.negSucc 782111, Int.ofNat 302687, Int.ofNat 373902, Int.negSucc 138153, Int.negSucc 141874, Int.ofNat 63313,
    Int.ofNat 40989, Int.negSucc 24656, Int.negSucc 8762, Int.ofNat 8205, Int.ofNat 948, Int.negSucc 2550, Int.ofNat 672, Int.ofNat 544
],
  [
    Int.negSucc 6546393, Int.ofNat 14874261, Int.negSucc 12869711, Int.ofNat 14598021, Int.negSucc 12074543, Int.ofNat 13733156, Int.negSucc 10361161, Int.ofNat 11697429,
    Int.negSucc 7286926, Int.ofNat 7802622, Int.negSucc 2587101, Int.ofNat 1669717, Int.ofNat 3377945, Int.negSucc 6042312, Int.ofNat 9153483, Int.negSucc 12869641,
    Int.ofNat 12158701, Int.negSucc 14677097, Int.ofNat 9758902, Int.negSucc 8083620, Int.ofNat 1660312, Int.ofNat 4776700, Int.negSucc 7741661, Int.ofNat 13599935,
    Int.negSucc 10422112, Int.ofNat 7543889, Int.negSucc 1978955, Int.negSucc 7886117, Int.ofNat 9154661, Int.negSucc 10021893, Int.ofNat 6137645, Int.ofNat 5361101,
    Int.negSucc 8535501, Int.ofNat 7173444, Int.negSucc 4258141, Int.negSucc 6809719, Int.ofNat 11103704, Int.ofNat 248856, Int.negSucc 8041348, Int.ofNat 2735140,
    Int.ofNat 3070569, Int.negSucc 2092812, Int.negSucc 523783, Int.ofNat 844900, Int.negSucc 95620, Int.negSucc 202636, Int.ofNat 90710, Int.ofNat 20063,
    Int.negSucc 30059, Int.ofNat 5585, Int.ofNat 6048, Int.negSucc 3623, Int.negSucc 489, Int.ofNat 1383, Int.negSucc 554, Int.negSucc 306
],
  [
    Int.negSucc 112121, Int.negSucc 1441834, Int.negSucc 148159, Int.negSucc 1546802, Int.ofNat 85069, Int.negSucc 1710510, Int.ofNat 480563, Int.negSucc 1831140,
    Int.ofNat 1010175, Int.negSucc 1750145, Int.ofNat 1557033, Int.negSucc 1292745, Int.ofNat 1860875, Int.negSucc 385062, Int.ofNat 1539796, Int.ofNat 770345,
    Int.ofNat 319803, Int.ofNat 1610038, Int.negSucc 1475142, Int.ofNat 1474867, Int.negSucc 2537032, Int.ofNat 283004, Int.negSucc 1276853, Int.negSucc 1011561,
    Int.ofNat 1840280, Int.negSucc 1169113, Int.ofNat 2909318, Int.negSucc 183759, Int.negSucc 727903, Int.ofNat 776235, Int.negSucc 3281990, Int.ofNat 845085,
    Int.ofNat 1277610, Int.negSucc 541770, Int.ofNat 2487038, Int.negSucc 1245367, Int.negSucc 3368756, Int.ofNat 1915882, Int.ofNat 2257622, Int.negSucc 1359033,
    Int.negSucc 1111747, Int.ofNat 652157, Int.ofNat 479621, Int.negSucc 257013, Int.negSucc 190918, Int.ofNat 97010, Int.ofNat 66443, Int.negSucc 36376,
    Int.negSucc 18794, Int.ofNat 12687, Int.ofNat 4069, Int.negSucc 4033, Int.negSucc 460, Int.ofNat 1228, Int.negSucc 304, Int.negSucc 261
],
  [
    Int.ofNat 2925621, Int.negSucc 6484454, Int.ofNat 5741166, Int.negSucc 6344115, Int.ofNat 5354513, Int.negSucc 5929109, Int.ofNat 4537394, Int.negSucc 4991324,
    Int.ofNat 3097639, Int.negSucc 3243189, Int.ofNat 933492, Int.negSucc 539806, Int.negSucc 1761492, Int.ofNat 2808189, Int.negSucc 4293339, Int.ofNat 5714085,
    Int.negSucc 5481202, Int.ofNat 6391236, Int.negSucc 4190467, Int.ofNat 3416361, Int.negSucc 440978, Int.negSucc 2218278, Int.ofNat 3625828, Int.negSucc 5993233,
    Int.ofNat 4474055, Int.negSucc 3223666, Int.ofNat 561153, Int.ofNat 3574310, Int.negSucc 4041544, Int.ofNat 4392956, Int.negSucc 2399388, Int.negSucc 2499515,
    Int.ofNat 3707814, Int.negSucc 3147398, Int.ofNat 1640797, Int.ofNat 3171637, Int.negSucc 4633575, Int.negSucc 298839, Int.ofNat 3380587, Int.negSucc 1095044,
    Int.negSucc 1267933, Int.ofNat 876422, Int.ofNat 188303, Int.negSucc 354768, Int.ofNat 61336, Int.ofNat 81819, Int.negSucc 47074, Int.negSucc 5601,
    Int.ofNat 15277, Int.negSucc 3688, Int.negSucc 3097, Int.ofNat 1997, Int.ofNat 263, Int.negSucc 731, Int.ofNat 274, Int.ofNat 161
],
  [
    Int.negSucc 214854, Int.ofNat 1113378, Int.negSucc 446108, Int.ofNat 1135114, Int.negSucc 492320, Int.ofNat 1149599, Int.negSucc 557291, Int.ofNat 1097676,
    Int.negSucc 615199, Int.ofNat 897058, Int.negSucc 616751, Int.ofNat 474486, Int.negSucc 486981, Int.negSucc 162920, Int.negSucc 150170, Int.negSucc 836383,
    Int.ofNat 389075, Int.negSucc 1176824, Int.ofNat 914489, Int.negSucc 824945, Int.ofNat 953689, Int.ofNat 137002, Int.ofNat 119976, Int.ofNat 934608,
    Int.negSucc 1094828, Int.ofNat 706645, Int.negSucc 1115222, Int.negSucc 279297, Int.ofNat 656504, Int.negSucc 682781, Int.ofNat 1434270, Int.negSucc 75110,
    Int.negSucc 830438, Int.ofNat 485132, Int.negSucc 1069371, Int.ofNat 175450, Int.ofNat 1687276, Int.negSucc 693016, Int.negSucc 1161150, Int.ofNat 614633,
    Int.ofNat 536235, Int.negSucc 328505, Int.negSucc 198171, Int.ofNat 130605, Int.ofNat 66212, Int.negSucc 44469, Int.negSucc 20658, Int.ofNat 14328,
    Int.ofNat 5668, Int.negSucc 4470, Int.negSucc 1250, Int.ofNat 1346, Int.ofNat 149, Int.negSucc 400, Int.ofNat 91, Int.ofNat 84
],
  [
    Int.negSucc 936693, Int.ofNat 2025230, Int.negSucc 1835853, Int.ofNat 1977037, Int.negSucc 1705111, Int.ofNat 1839204, Int.negSucc 1431943, Int.ofNat 1535703,
    Int.negSucc 955984, Int.ofNat 979712, Int.negSucc 248486, Int.ofNat 130543, Int.ofNat 620654, Int.negSucc 910114, Int.ofNat 1418216, Int.negSucc 1801392,
    Int.ofNat 1759120, Int.negSucc 1990418, Int.ofNat 1291581, Int.negSucc 1043809, Int.ofNat 62336, Int.ofNat 718196, Int.negSucc 1196622, Int.ofNat 1882072,
    Int.negSucc 1371576, Int.ofNat 992001, Int.negSucc 89978, Int.negSucc 1146924, Int.ofNat 1267793, Int.negSucc 1377484, Int.ofNat 665598, Int.ofNat 823633,
    Int.negSucc 1144481, Int.ofNat 987104, Int.negSucc 447743, Int.negSucc 1049474, Int.ofNat 1376061, Int.ofNat 153710, Int.negSucc 1010231, Int.ofNat 307716,
    Int.ofNat 371094, Int.negSucc 259516, Int.negSucc 45806, Int.ofNat 105253, Int.negSucc 25185, Int.negSucc 23132, Int.ofNat 16956, Int.ofNat 687,
    Int.negSucc 5418, Int.ofNat 1555, Int.ofNat 1104, Int.negSucc 756, Int.negSucc 96, Int.ofNat 269, Int.negSucc 96, Int.negSucc 58
],
  [
    Int.ofNat 132503, Int.negSucc 472215, Int.ofNat 266014, Int.negSucc 473006, Int.ofNat 266835, Int.negSucc 463229, Int.ofNat 260751, Int.negSucc 420517,
    Int.ofNat 236336, Int.negSucc 315624, Int.ofNat 178495, Int.negSucc 126225, Int.ofNat 73049, Int.ofNat 135454, Int.negSucc 81655, Int.ofNat 390161,
    Int.negSucc 253775, Int.ofNat 490435, Int.negSucc 356524, Int.ofNat 305173, Int.negSucc 264333, Int.negSucc 109437, Int.ofNat 70207, Int.negSucc 418848,
    Int.ofNat 419986, Int.negSucc 271891, Int.ofNat 316106, Int.ofNat 178065, Int.negSucc 292809, Int.ofNat 301255, Int.negSucc 456602, Int.negSucc 48646,
    Int.ofNat 331984, Int.negSucc 215160, Int.ofNat 336084, Int.ofNat 34307, Int.negSucc 590693, Int.ofNat 185833, Int.ofNat 413249, Int.negSucc 201328,
    Int.negSucc 183496, Int.ofNat 115597, Int.ofNat 60454, Int.negSucc 46214, Int.negSucc 16913, Int.ofNat 14720, Int.ofNat 4540, Int.negSucc 4194,
    Int.negSucc 1185, Int.ofNat 1165, Int.ofNat 269, Int.negSucc 328, Int.negSucc 34, Int.ofNat 94, Int.negSucc 19, Int.negSucc 19
]
]

private def cd_HH_l3a_c4_snd_p4 : List (List Int) := [
  [
    Int.ofNat 227694, Int.negSucc 479232, Int.ofNat 445953, Int.negSucc 467265, Int.ofNat 413208, Int.negSucc 433631, Int.ofNat 345148, Int.negSucc 360618,
    Int.ofNat 227222, Int.negSucc 228182, Int.ofNat 53039, Int.negSucc 27332, Int.negSucc 159020, Int.ofNat 217452, Int.negSucc 350205, Int.ofNat 425879,
    Int.negSucc 425574, Int.ofNat 468477, Int.negSucc 302024, Int.ofNat 244159, Int.ofNat 684, Int.negSucc 171334, Int.ofNat 295323, Int.negSucc 444991,
    Int.ofNat 316688, Int.negSucc 232554, Int.ofNat 2122, Int.ofNat 275606, Int.negSucc 298278, Int.ofNat 326691, Int.negSucc 136776, Int.negSucc 203566,
    Int.ofNat 264457, Int.negSucc 233900, Int.ofNat 90145, Int.ofNat 262028, Int.negSucc 305401, Int.negSucc 52151, Int.ofNat 225353, Int.negSucc 62789,
    Int.negSucc 80576, Int.ofNat 56818, Int.ofNat 7374, Int.negSucc 23067, Int.ofNat 7456, Int.ofNat 4731, Int.negSucc 4553, Int.ofNat 133,
    Int.ofNat 1435, Int.negSucc 474, Int.negSucc 294, Int.ofNat 213, Int.ofNat 26, Int.negSucc 74, Int.ofNat 25, Int.ofNat 16
],
  [
    Int.negSucc 45292, Int.ofNat 139273, Int.negSucc 90026, Int.ofNat 138321, Int.negSucc 87561, Int.ofNat 133205, Int.negSucc 80896, Int.ofNat 117722,
    Int.negSucc 66566, Int.ofNat 84058, Int.negSucc 40942, Int.ofNat 26866, Int.negSucc 2399, Int.negSucc 48977, Int.ofNat 45083, Int.negSucc 119690,
    Int.ofNat 87698, Int.negSucc 143158, Int.ofNat 100534, Int.negSucc 83724, Int.ofNat 57526, Int.ofNat 39222, Int.negSucc 38177, Int.ofNat 126410,
    Int.negSucc 116984, Int.ofNat 76209, Int.negSucc 70128, Int.negSucc 60883, Int.ofNat 87983, Int.negSucc 90423, Int.ofNat 112032, Int.ofNat 26035,
    Int.negSucc 94384, Int.ofNat 64672, Int.negSucc 81631, Int.negSucc 26132, Int.ofNat 155125, Int.negSucc 38535, Int.negSucc 109658, Int.ofNat 50222,
    Int.ofNat 47408, Int.negSucc 30336, Int.negSucc 14296, Int.ofNat 12166, Int.ofNat 3339, Int.negSucc 3696, Int.negSucc 720, Int.ofNat 951,
    Int.ofNat 171, Int.negSucc 234, Int.negSucc 41, Int.ofNat 60, Int.ofNat 6, Int.negSucc 16, Int.ofNat 2, Int.ofNat 3
],
  [
    Int.negSucc 43521, Int.ofNat 88791, Int.negSucc 85220, Int.ofNat 86550, Int.negSucc 78894, Int.ofNat 80290, Int.negSucc 65753, Int.ofNat 66772,
    Int.negSucc 43012, Int.ofNat 42344, Int.negSucc 9511, Int.ofNat 5384, Int.ofNat 31050, Int.negSucc 39620, Int.ofNat 67130, Int.negSucc 78002,
    Int.ofNat 80375, Int.negSucc 86073, Int.ofNat 55324, Int.negSucc 45173, Int.negSucc 2778, Int.ofNat 31145, Int.negSucc 56597, Int.ofNat 81848,
    Int.negSucc 56759, Int.ofNat 42904, Int.ofNat 3277, Int.negSucc 51339, Int.ofNat 54349, Int.negSucc 60579, Int.ofNat 20997, Int.ofNat 39181,
    Int.negSucc 47124, Int.ofNat 43287, Int.negSucc 13425, Int.negSucc 51266, Int.ofNat 51875, Int.ofNat 13120, Int.negSucc 38447, Int.ofNat 9259,
    Int.ofNat 13216, Int.negSucc 9375, Int.negSucc 592, Int.ofNat 3806, Int.negSucc 1698, Int.negSucc 695, Int.ofNat 954, Int.negSucc 92,
    Int.negSucc 297, Int.ofNat 111, Int.ofNat 61, Int.negSucc 47, Int.negSucc 5, Int.ofNat 16, Int.negSucc 5, Int.negSucc 3
],
  [
    Int.ofNat 10980, Int.negSucc 31107, Int.ofNat 21737, Int.negSucc 30770, Int.ofNat 20866, Int.negSucc 29396, Int.ofNat 18789, Int.negSucc 25646,
    Int.ofNat 14709, Int.negSucc 17871, Int.ofNat 7902, Int.negSucc 5008, Int.negSucc 1681, Int.ofNat 11731, Int.negSucc 12585, Int.ofNat 27032,
    Int.negSucc 21147, Int.ofNat 31684, Int.negSucc 21863, Int.ofNat 18045, Int.negSucc 10309, Int.negSucc 9351, Int.ofNat 10613, Int.negSucc 28400,
    Int.ofNat 25073, Int.negSucc 16573, Int.ofNat 12675, Int.ofNat 14480, Int.negSucc 19628, Int.ofNat 20340, Int.negSucc 21952, Int.negSucc 7248,
    Int.ofNat 20363, Int.negSucc 14532, Int.ofNat 15875, Int.ofNat 7921, Int.negSucc 31847, Int.ofNat 6331, Int.ofNat 22645, Int.negSucc 9840,
    Int.negSucc 9601, Int.ofNat 6170, Int.ofNat 2703, Int.negSucc 2477, Int.negSucc 527, Int.ofNat 725, Int.ofNat 81, Int.negSucc 171,
    Int.negSucc 15, Int.ofNat 37, Int.ofNat 4, Int.negSucc 8, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 6701, Int.negSucc 13158, Int.ofNat 13121, Int.negSucc 12828, Int.ofNat 12145, Int.negSucc 11909, Int.ofNat 10114, Int.negSucc 9927,
    Int.ofNat 6595, Int.negSucc 6350, Int.ofNat 1417, Int.negSucc 936, Int.negSucc 4823, Int.ofNat 5666, Int.negSucc 10303, Int.ofNat 11333,
    Int.negSucc 12164, Int.ofNat 12609, Int.negSucc 8093, Int.ofNat 6723, Int.ofNat 857, Int.negSucc 4440, Int.ofNat 8688, Int.negSucc 11984,
    Int.ofNat 8042, Int.negSucc 6347, Int.negSucc 1137, Int.ofNat 7617, Int.negSucc 7850, Int.ofNat 8984, Int.negSucc 2312, Int.negSucc 6052,
    Int.ofNat 6604, Int.negSucc 6403, Int.ofNat 1388, Int.ofNat 8092, Int.negSucc 6791, Int.negSucc 2590, Int.ofNat 5061, Int.negSucc 921,
    Int.negSucc 1629, Int.ofNat 1168, Int.negSucc 59, Int.negSucc 473, Int.ofNat 311, Int.ofNat 68, Int.negSucc 162, Int.ofNat 26,
    Int.ofNat 50, Int.negSucc 21, Int.negSucc 10, Int.ofNat 8, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2055, Int.ofNat 5515, Int.negSucc 4063, Int.ofNat 5448, Int.negSucc 3880, Int.ofNat 5192, Int.negSucc 3457, Int.ofNat 4514,
    Int.negSucc 2647, Int.ofNat 3129, Int.negSucc 1326, Int.ofNat 858, Int.ofNat 482, Int.negSucc 2080, Int.ofNat 2462, Int.negSucc 4757,
    Int.ofNat 3897, Int.negSucc 5563, Int.ofNat 3813, Int.negSucc 3163, Int.ofNat 1572, Int.ofNat 1652, Int.negSucc 2071, Int.ofNat 5006,
    Int.negSucc 4291, Int.ofNat 2904, Int.negSucc 1918, Int.negSucc 2618, Int.ofNat 3424, Int.negSucc 3609, Int.ofNat 3521, Int.ofNat 1424,
    Int.negSucc 3472, Int.ofNat 2570, Int.negSucc 2533, Int.negSucc 1637, Int.ofNat 5263, Int.negSucc 833, Int.negSucc 3751, Int.ofNat 1549,
    Int.ofNat 1566, Int.negSucc 1000, Int.negSucc 417, Int.ofNat 401, Int.ofNat 68, Int.negSucc 114, Int.negSucc 5, Int.ofNat 24,
    Int.ofNat 0, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 845, Int.ofNat 1579, Int.negSucc 1655, Int.ofNat 1539, Int.negSucc 1530, Int.ofNat 1428, Int.negSucc 1270, Int.ofNat 1191,
    Int.negSucc 820, Int.ofNat 765, Int.negSucc 161, Int.ofNat 122, Int.ofNat 627, Int.negSucc 659, Int.ofNat 1306, Int.negSucc 1333,
    Int.ofNat 1508, Int.negSucc 1492, Int.ofNat 953, Int.negSucc 806, Int.negSucc 184, Int.ofNat 515, Int.negSucc 1102, Int.ofNat 1422,
    Int.negSucc 909, Int.ofNat 758, Int.ofNat 249, Int.negSucc 924, Int.ofNat 917, Int.negSucc 1083, Int.ofNat 145, Int.ofNat 772,
    Int.negSucc 738, Int.ofNat 770, Int.negSucc 66, Int.negSucc 1057, Int.ofNat 675, Int.ofNat 415, Int.negSucc 509, Int.ofNat 41,
    Int.ofNat 143, Int.negSucc 107, Int.ofNat 31, Int.ofNat 43, Int.negSucc 47, Int.negSucc 2, Int.ofNat 23, Int.negSucc 5,
    Int.negSucc 7, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 311, Int.negSucc 801, Int.ofNat 615, Int.negSucc 792, Int.ofNat 586, Int.negSucc 755, Int.ofNat 521, Int.negSucc 657,
    Int.ofNat 396, Int.negSucc 458, Int.ofNat 193, Int.negSucc 132, Int.negSucc 80, Int.ofNat 291, Int.negSucc 374, Int.ofNat 679,
    Int.negSucc 578, Int.ofNat 800, Int.negSucc 548, Int.ofNat 461, Int.negSucc 206, Int.negSucc 230, Int.ofNat 315, Int.negSucc 719,
    Int.ofNat 603, Int.negSucc 420, Int.ofNat 246, Int.ofNat 379, Int.negSucc 485, Int.ofNat 523, Int.negSucc 471, Int.negSucc 218,
    Int.ofNat 483, Int.negSucc 371, Int.ofNat 337, Int.ofNat 261, Int.negSucc 717, Int.ofNat 87, Int.ofNat 511, Int.negSucc 200,
    Int.negSucc 210, Int.ofNat 132, Int.ofNat 53, Int.negSucc 53, Int.negSucc 7, Int.ofNat 14, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def cd_HH_l3a_c4_snd_p5 : List (List Int) := [
  [
    Int.ofNat 88, Int.negSucc 153, Int.ofNat 172, Int.negSucc 149, Int.ofNat 158, Int.negSucc 137, Int.ofNat 130, Int.negSucc 113,
    Int.ofNat 81, Int.negSucc 71, Int.ofNat 10, Int.negSucc 9, Int.negSucc 72, Int.ofNat 65, Int.negSucc 141, Int.ofNat 129,
    Int.negSucc 156, Int.ofNat 143, Int.negSucc 89, Int.ofNat 76, Int.ofNat 32, Int.negSucc 51, Int.ofNat 119, Int.negSucc 138,
    Int.ofNat 81, Int.negSucc 72, Int.negSucc 42, Int.ofNat 94, Int.negSucc 88, Int.ofNat 107, Int.ofNat 5, Int.negSucc 83,
    Int.ofNat 66, Int.negSucc 76, Int.negSucc 8, Int.ofNat 116, Int.negSucc 47, Int.negSucc 55, Int.ofNat 36, Int.ofNat 4,
    Int.negSucc 6, Int.ofNat 6, Int.negSucc 6, Int.negSucc 2, Int.ofNat 6, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 39, Int.ofNat 97, Int.negSucc 77, Int.ofNat 96, Int.negSucc 74, Int.ofNat 92, Int.negSucc 65, Int.ofNat 80,
    Int.negSucc 49, Int.ofNat 56, Int.negSucc 23, Int.ofNat 17, Int.ofNat 10, Int.negSucc 34, Int.ofNat 47, Int.negSucc 81,
    Int.ofNat 71, Int.negSucc 96, Int.ofNat 66, Int.negSucc 56, Int.ofNat 22, Int.ofNat 26, Int.negSucc 39, Int.ofNat 86,
    Int.negSucc 71, Int.ofNat 51, Int.negSucc 26, Int.negSucc 46, Int.ofNat 57, Int.negSucc 63, Int.ofNat 53, Int.ofNat 27,
    Int.negSucc 56, Int.ofNat 45, Int.negSucc 37, Int.negSucc 34, Int.ofNat 82, Int.negSucc 7, Int.negSucc 58, Int.ofNat 21,
    Int.ofNat 23, Int.negSucc 14, Int.negSucc 5, Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 7, Int.ofNat 11, Int.negSucc 14, Int.ofNat 11, Int.negSucc 13, Int.ofNat 10, Int.negSucc 10, Int.ofNat 8,
    Int.negSucc 6, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 7, Int.negSucc 5, Int.ofNat 13, Int.negSucc 10,
    Int.ofNat 13, Int.negSucc 10, Int.ofNat 6, Int.negSucc 5, Int.negSucc 4, Int.ofNat 4, Int.negSucc 11, Int.ofNat 10,
    Int.negSucc 5, Int.ofNat 5, Int.ofNat 6, Int.negSucc 8, Int.ofNat 6, Int.negSucc 8, Int.negSucc 3, Int.ofNat 7,
    Int.negSucc 4, Int.ofNat 6, Int.ofNat 2, Int.negSucc 11, Int.ofNat 1, Int.ofNat 6, Int.negSucc 1, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4, Int.negSucc 10, Int.ofNat 8, Int.negSucc 10, Int.ofNat 7, Int.negSucc 9, Int.ofNat 7, Int.negSucc 8,
    Int.ofNat 5, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 3, Int.negSucc 5, Int.ofNat 8,
    Int.negSucc 7, Int.ofNat 10, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.negSucc 2, Int.ofNat 4, Int.negSucc 9,
    Int.ofNat 7, Int.negSucc 5, Int.ofNat 2, Int.ofNat 4, Int.negSucc 5, Int.ofNat 6, Int.negSucc 5, Int.negSucc 3,
    Int.ofNat 5, Int.negSucc 4, Int.ofNat 3, Int.ofNat 3, Int.negSucc 8, Int.ofNat 0, Int.ofNat 5, Int.negSucc 2,
    Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3a_c4_snd_p6 : List (List Int) := [
  [
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_HH_l3a_c4_snd_M : List (List Int) := cd_HH_l3a_c4_snd_p0 ++ cd_HH_l3a_c4_snd_p1 ++ cd_HH_l3a_c4_snd_p2 ++ cd_HH_l3a_c4_snd_p3 ++ cd_HH_l3a_c4_snd_p4 ++ cd_HH_l3a_c4_snd_p5 ++ cd_HH_l3a_c4_snd_p6
def cd_HH_l3a_c4_snd : List (List Int) × Nat := (cd_HH_l3a_c4_snd_M, 8289615487)

def cd_HH_l3a_c4 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l3a_c4_fst, cd_HH_l3a_c4_snd)
theorem cert_cd_HH_l3a_c4 :
    bTube2DPairEq (fBuildCdChunk false false 16 4 raw_sep_bH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      cd_HH_l3a_c4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

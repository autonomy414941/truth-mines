import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_Cd_l3a3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_LHA_l3a_c4_fst_p0 : List (List Int) := [
  [
    Int.negSucc 827660630456, Int.ofNat 32253540834019, Int.ofNat 12874194316529, Int.negSucc 29829796532739, Int.ofNat 613091593637, Int.ofNat 9218129977913, Int.negSucc 2916852771234, Int.negSucc 832321681767,
    Int.ofNat 843576062097, Int.negSucc 261135526155, Int.negSucc 586822025, Int.ofNat 58101180901, Int.negSucc 53272977428, Int.ofNat 8680129819, Int.ofNat 17747830239, Int.negSucc 70073275503,
    Int.ofNat 31317039572, Int.negSucc 20726729560, Int.negSucc 28900753432, Int.ofNat 88491382827, Int.ofNat 45792148645, Int.negSucc 8227959982, Int.ofNat 35227047835, Int.negSucc 5217408647,
    Int.negSucc 96425542972, Int.negSucc 70287356168, Int.ofNat 30253447291, Int.ofNat 67313082272, Int.ofNat 28716607510, Int.negSucc 12714456035, Int.negSucc 20559293765, Int.negSucc 9397154438,
    Int.ofNat 459322203, Int.ofNat 3502189153, Int.ofNat 2388207068, Int.ofNat 683832387, Int.negSucc 34777961, Int.negSucc 188296292, Int.negSucc 163151683, Int.negSucc 66432558,
    Int.negSucc 28452844, Int.negSucc 10897616, Int.negSucc 1333952, Int.negSucc 1426323, Int.ofNat 165011, Int.negSucc 149228, Int.ofNat 31278, Int.negSucc 11606,
    Int.ofNat 1827, Int.negSucc 303, Int.negSucc 1966, Int.ofNat 5608, Int.negSucc 5022, Int.negSucc 3105, Int.ofNat 11404, Int.negSucc 7259
],
  [
    Int.negSucc 5563810114310, Int.ofNat 58785097197748, Int.ofNat 27346386700351, Int.negSucc 51328129890000, Int.negSucc 792198674774, Int.ofNat 14657598170164, Int.negSucc 2830792943373, Int.negSucc 2639625562352,
    Int.ofNat 1713588338421, Int.negSucc 263433771461, Int.negSucc 316454726937, Int.ofNat 406735532630, Int.negSucc 253242188385, Int.ofNat 89688064656, Int.ofNat 175430991941, Int.negSucc 213976367326,
    Int.ofNat 191037473340, Int.negSucc 57403071805, Int.negSucc 226607962322, Int.ofNat 116310864843, Int.negSucc 46020227474, Int.negSucc 202623764753, Int.ofNat 134006682587, Int.ofNat 264508581658,
    Int.negSucc 5454715056, Int.negSucc 163606893218, Int.negSucc 59740133156, Int.ofNat 52882359911, Int.ofNat 47692283468, Int.ofNat 161147157, Int.negSucc 18349456129, Int.negSucc 11074720719,
    Int.negSucc 757154115, Int.ofNat 3821601657, Int.ofNat 2892117426, Int.ofNat 651305617, Int.negSucc 49673510, Int.negSucc 206828169, Int.negSucc 238900781, Int.negSucc 68897267,
    Int.negSucc 35626556, Int.negSucc 16694407, Int.ofNat 1405556, Int.negSucc 3352858, Int.ofNat 915767, Int.negSucc 433856, Int.ofNat 118017, Int.negSucc 36772,
    Int.ofNat 8458, Int.negSucc 2102, Int.ofNat 1650, Int.ofNat 62, Int.negSucc 5961, Int.ofNat 15421, Int.negSucc 18773, Int.ofNat 12544
],
  [
    Int.negSucc 6270274900821, Int.ofNat 62459547854420, Int.ofNat 29784533852694, Int.negSucc 54233234827861, Int.negSucc 1317225013433, Int.ofNat 15511058083606, Int.negSucc 2770198589556, Int.negSucc 2928322290652,
    Int.ofNat 1840283133557, Int.negSucc 261370478624, Int.negSucc 357329830773, Int.ofNat 446029932370, Int.negSucc 266576167901, Int.ofNat 91536817120, Int.ofNat 205719426964, Int.negSucc 226016060684,
    Int.ofNat 207504260595, Int.negSucc 53854526407, Int.negSucc 259635972767, Int.ofNat 101721482556, Int.negSucc 63266503141, Int.negSucc 234196287493, Int.ofNat 140927275041, Int.ofNat 314310309901,
    Int.ofNat 30349525964, Int.negSucc 169574623322, Int.negSucc 83886806620, Int.ofNat 38518183320, Int.ofNat 47655261535, Int.ofNat 5511582602, Int.negSucc 14588973262, Int.negSucc 10157319942,
    Int.negSucc 1224410148, Int.ofNat 3289924543, Int.ofNat 2640142948, Int.ofNat 574168555, Int.negSucc 39756164, Int.negSucc 183056116, Int.negSucc 228982479, Int.negSucc 62080578,
    Int.negSucc 33428820, Int.negSucc 16351634, Int.ofNat 1848319, Int.negSucc 3438561, Int.ofNat 980882, Int.negSucc 450659, Int.ofNat 124041, Int.negSucc 38331,
    Int.ofNat 9043, Int.negSucc 2308, Int.ofNat 2536, Int.negSucc 1652, Int.negSucc 5569, Int.ofNat 19381, Int.negSucc 25906, Int.ofNat 16918
],
  [
    Int.negSucc 2384410889564, Int.ofNat 75252184925430, Int.ofNat 31408868538947, Int.negSucc 69156967505088, Int.ofNat 456779652388, Int.ofNat 21574697681687, Int.negSucc 6474130189810, Int.negSucc 2138487364241,
    Int.ofNat 2007664414220, Int.negSucc 593087840703, Int.negSucc 17433807110, Int.ofNat 140036362565, Int.negSucc 107427793893, Int.ofNat 9607185505, Int.ofNat 69124033399, Int.negSucc 151351063547,
    Int.ofNat 74000619478, Int.negSucc 33235920265, Int.negSucc 92190540703, Int.ofNat 162067073892, Int.ofNat 81242549343, Int.negSucc 46247404528, Int.ofNat 73421655048, Int.ofNat 35440987997,
    Int.negSucc 159999028074, Int.negSucc 146598381329, Int.ofNat 40141790846, Int.ofNat 123986218722, Int.ofNat 57557719785, Int.negSucc 22419094006, Int.negSucc 39316348663, Int.negSucc 18265811722,
    Int.ofNat 1009460743, Int.ofNat 7075219559, Int.ofNat 4815646774, Int.ofNat 1335342893, Int.negSucc 110721539, Int.negSucc 407725600, Int.negSucc 349043259, Int.negSucc 141292004,
    Int.negSucc 60470653, Int.negSucc 23298301, Int.negSucc 2791040, Int.negSucc 3063277, Int.ofNat 357882, Int.negSucc 320105, Int.ofNat 66761, Int.negSucc 24831,
    Int.ofNat 4187, Int.negSucc 831, Int.negSucc 3009, Int.ofNat 9450, Int.negSucc 9725, Int.negSucc 2065, Int.ofNat 16051, Int.negSucc 11564
],
  [
    Int.negSucc 4197545877968, Int.ofNat 75999848885875, Int.ofNat 33820669261661, Int.negSucc 68470089458010, Int.negSucc 687496388088, Int.ofNat 20970721645505, Int.negSucc 5425033810418, Int.negSucc 2678400605789,
    Int.ofNat 2108307227118, Int.negSucc 504765981894, Int.negSucc 150220808263, Int.ofNat 261206544846, Int.negSucc 160486630475, Int.ofNat 31343075263, Int.ofNat 140098777815, Int.negSucc 181920290864,
    Int.ofNat 126112110221, Int.negSucc 32886453536, Int.negSucc 173669845041, Int.ofNat 125466582495, Int.ofNat 22400724954, Int.negSucc 131772422134, Int.ofNat 97092479406, Int.ofNat 166279476363,
    Int.negSucc 64743691337, Int.negSucc 156640894454, Int.negSucc 21189468177, Int.ofNat 82605431127, Int.ofNat 53727824897, Int.negSucc 8716060218, Int.negSucc 27907992037, Int.negSucc 14736457210,
    Int.negSucc 45311443, Int.ofNat 5416741876, Int.ofNat 3899493391, Int.ofNat 1024187829, Int.negSucc 87787787, Int.negSucc 322416336, Int.negSucc 304631715, Int.negSucc 112324212,
    Int.negSucc 50584984, Int.negSucc 20928169, Int.negSucc 1095238, Int.negSucc 3223193, Int.ofNat 584363, Int.negSucc 368586, Int.ofNat 87226, Int.negSucc 29721,
    Int.ofNat 6060, Int.negSucc 1449, Int.negSucc 430, Int.ofNat 4290, Int.negSucc 7977, Int.ofNat 8345, Int.negSucc 3698, Int.ofNat 1079
],
  [
    Int.negSucc 6967083103073, Int.ofNat 83934345400875, Int.ofNat 40496043747411, Int.negSucc 73779949079921, Int.negSucc 2591491761823, Int.ofNat 22227494903834, Int.negSucc 4514647153466, Int.negSucc 3667982958690,
    Int.ofNat 2444963048478, Int.negSucc 439945191162, Int.negSucc 329569320101, Int.ofNat 432317494634, Int.negSucc 231486720893, Int.ofNat 56261859864, Int.ofNat 250163148509, Int.negSucc 229285315303,
    Int.ofNat 201131543954, Int.negSucc 29063003547, Int.negSucc 298207116635, Int.ofNat 72756740606, Int.negSucc 58938034796, Int.negSucc 259128618587, Int.ofNat 130439904823, Int.ofNat 359662835599,
    Int.ofNat 73223436746, Int.negSucc 173931923215, Int.negSucc 109469411385, Int.ofNat 25443565888, Int.ofNat 48995759078, Int.ofNat 9615916722, Int.negSucc 12971420514, Int.negSucc 10037338422,
    Int.negSucc 1166618411, Int.ofNat 3519190178, Int.ofNat 2832258259, Int.ofNat 614318980, Int.negSucc 95785257, Int.negSucc 244596262, Int.negSucc 269433387, Int.negSucc 83253909,
    Int.negSucc 41294606, Int.negSucc 19204318, Int.ofNat 948598, Int.negSucc 3608027, Int.ofNat 898779, Int.negSucc 449760, Int.ofNat 117382, Int.negSucc 37454,
    Int.ofNat 8885, Int.negSucc 2402, Int.ofNat 3415, Int.negSucc 3335, Int.negSucc 5566, Int.ofNat 24057, Int.negSucc 32740, Int.ofNat 18707
],
  [
    Int.negSucc 3235364257184, Int.ofNat 102758889572920, Int.ofNat 45245724144340, Int.negSucc 94208242085190, Int.negSucc 1282841959461, Int.ofNat 30250873951117, Int.negSucc 8725018158806, Int.negSucc 3086375847932,
    Int.ofNat 2783790374328, Int.negSucc 825336190939, Int.ofNat 24588151349, Int.ofNat 114541410462, Int.negSucc 55208652658, Int.negSucc 39424567337, Int.ofNat 126493761787, Int.negSucc 151019017989,
    Int.ofNat 62159954597, Int.ofNat 1566242539, Int.negSucc 140667152477, Int.ofNat 118900165800, Int.ofNat 86216530806, Int.negSucc 77277682846, Int.ofNat 56527833751, Int.ofNat 93505286950,
    Int.negSucc 99217008280, Int.negSucc 148215901793, Int.ofNat 5689607754, Int.ofNat 103766815296, Int.ofNat 57806575154, Int.negSucc 16661734866, Int.negSucc 36366942743, Int.negSucc 17672619609,
    Int.ofNat 1127403788, Int.ofNat 7265346994, Int.ofNat 4979217846, Int.ofNat 1360197649, Int.negSucc 188439493, Int.negSucc 485670525, Int.negSucc 397505743, Int.negSucc 167716177,
    Int.negSucc 70060837, Int.negSucc 26698260, Int.negSucc 4002286, Int.negSucc 3215601, Int.ofNat 230592, Int.negSucc 309732, Int.ofNat 55465, Int.negSucc 22893,
    Int.ofNat 3827, Int.negSucc 929, Int.negSucc 1768, Int.ofNat 6975, Int.negSucc 9475, Int.ofNat 4180, Int.ofNat 6678, Int.negSucc 9128
],
  [
    Int.negSucc 2694899379608, Int.ofNat 104960733875021, Int.ofNat 46194560791566, Int.negSucc 96633373652310, Int.negSucc 1471304208355, Int.ofNat 31406608189176, Int.negSucc 9259667892402, Int.negSucc 3019549965283,
    Int.ofNat 2822988497783, Int.negSucc 875483442196, Int.ofNat 82518572474, Int.ofNat 53182526767, Int.negSucc 9183510814, Int.negSucc 66304611591, Int.ofNat 117351385995, Int.negSucc 128188791371,
    Int.ofNat 32716028345, Int.ofNat 17438954567, Int.negSucc 122555877935, Int.ofNat 102159905466, Int.ofNat 103203646108, Int.negSucc 54104896692, Int.ofNat 36131919806, Int.ofNat 67413179717,
    Int.negSucc 96242874651, Int.negSucc 135188188984, Int.ofNat 8235935024, Int.ofNat 99739859027, Int.ofNat 55891499600, Int.negSucc 15798241281, Int.negSucc 35345829509, Int.negSucc 17385798858,
    Int.ofNat 997417211, Int.ofNat 7020305669, Int.ofNat 4864588461, Int.ofNat 1382956187, Int.negSucc 178308859, Int.negSucc 481332397, Int.negSucc 386453691, Int.negSucc 169785928,
    Int.negSucc 69690654, Int.negSucc 26146499, Int.negSucc 4644752, Int.negSucc 2894924, Int.ofNat 75388, Int.negSucc 256280, Int.ofNat 37678, Int.negSucc 17956,
    Int.ofNat 2563, Int.negSucc 626, Int.negSucc 2123, Int.ofNat 7446, Int.negSucc 9447, Int.ofNat 2754, Int.ofNat 9172, Int.negSucc 11298
]
]

private def cd_LHA_l3a_c4_fst_p1 : List (List Int) := [
  [
    Int.negSucc 6224280229019, Int.ofNat 108501056438277, Int.ofNat 52155913688226, Int.negSucc 97206216107959, Int.negSucc 4033164231390, Int.ofNat 31013603746886, Int.negSucc 7407213433972, Int.negSucc 4150796370568,
    Int.ofNat 3085197052217, Int.negSucc 729819026595, Int.negSucc 160880537779, Int.ofNat 274432487325, Int.negSucc 98113014019, Int.negSucc 31855824217, Int.ofNat 259118886622, Int.negSucc 179809941834,
    Int.ofNat 128578970220, Int.ofNat 24377553316, Int.negSucc 282284465526, Int.ofNat 18413256772, Int.negSucc 13968446862, Int.negSucc 221960874416, Int.ofNat 75740403755, Int.ofNat 325034793611,
    Int.ofNat 102450761910, Int.negSucc 146459848959, Int.negSucc 113990532813, Int.ofNat 12408705222, Int.ofNat 44744642082, Int.ofNat 10873293230, Int.negSucc 11846457671, Int.negSucc 9516772627,
    Int.negSucc 641104506, Int.ofNat 3829248178, Int.ofNat 3003213860, Int.ofNat 715654402, Int.negSucc 175096653, Int.negSucc 337438858, Int.negSucc 307047642, Int.negSucc 117347251,
    Int.negSucc 51590128, Int.negSucc 21711298, Int.negSucc 1592025, Int.negSucc 3151648, Int.ofNat 475755, Int.negSucc 339508, Int.ofNat 73273, Int.negSucc 26396,
    Int.ofNat 6046, Int.negSucc 1842, Int.ofNat 3296, Int.negSucc 3588, Int.negSucc 5387, Int.ofNat 24029, Int.negSucc 31248, Int.ofNat 13528
],
  [
    Int.negSucc 3329960799273, Int.ofNat 124383807098404, Int.ofNat 57032272709196, Int.negSucc 114183432498174, Int.negSucc 3556883008330, Int.ofNat 37853576027994, Int.negSucc 10767470368579, Int.negSucc 3778614699001,
    Int.ofNat 3395959752564, Int.negSucc 1047158533335, Int.ofNat 131135399677, Int.ofNat 5839362751, Int.ofNat 63390329399, Int.negSucc 120181250211, Int.ofNat 171279838506, Int.negSucc 104648542478,
    Int.ofNat 10592926711, Int.ofNat 60273203686, Int.negSucc 163614927577, Int.ofNat 28519865350, Int.ofNat 92707546040, Int.negSucc 84373173443, Int.ofNat 6823627873, Int.ofNat 128662057888,
    Int.negSucc 2053347774, Int.negSucc 112520710320, Int.negSucc 35307510763, Int.ofNat 57431960589, Int.ofNat 45769152365, Int.negSucc 6953018252, Int.negSucc 26124033939, Int.negSucc 13565829216,
    Int.ofNat 1322447457, Int.ofNat 6321909297, Int.ofNat 4336585322, Int.ofNat 1176250368, Int.negSucc 276979446, Int.negSucc 524152444, Int.negSucc 396157590, Int.negSucc 180593219,
    Int.negSucc 72309799, Int.negSucc 26710661, Int.negSucc 5609783, Int.negSucc 2642354, Int.negSucc 112324, Int.negSucc 201583, Int.ofNat 16373, Int.negSucc 12498,
    Int.ofNat 1687, Int.negSucc 669, Int.negSucc 72, Int.ofNat 2775, Int.negSucc 7365, Int.ofNat 10470, Int.negSucc 4571, Int.negSucc 6724
],
  [
    Int.negSucc 123690251741, Int.ofNat 117014627726841, Int.ofNat 51557697757109, Int.negSucc 109598227435679, Int.negSucc 2558181707887, Int.ofNat 37458955696875, Int.negSucc 11934230835579, Int.negSucc 2775320382545,
    Int.ofNat 3075591895087, Int.negSucc 1145634721014, Int.ofNat 372099549407, Int.negSucc 243052085894, Int.ofNat 206921565553, Int.negSucc 186791113080, Int.ofNat 67050564499, Int.negSucc 16201141091,
    Int.negSucc 103090308750, Int.ofNat 87915848468, Int.negSucc 30906872807, Int.ofNat 25162450823, Int.ofNat 176016439292, Int.ofNat 54986687879, Int.negSucc 60247274210, Int.negSucc 65542287473,
    Int.negSucc 87132653941, Int.negSucc 63337072578, Int.ofNat 33581330425, Int.ofNat 83312706862, Int.ofNat 40343335926, Int.negSucc 18287806167, Int.negSucc 32650375930, Int.negSucc 14943693055,
    Int.ofNat 2122186814, Int.ofNat 6910499559, Int.ofNat 4593521722, Int.ofNat 1403732374, Int.negSucc 266506963, Int.negSucc 558538940, Int.negSucc 383541028, Int.negSucc 197998042,
    Int.negSucc 75033879, Int.negSucc 25530198, Int.negSucc 8140785, Int.negSucc 1577035, Int.negSucc 650992, Int.negSucc 23938, Int.negSucc 42486, Int.ofNat 3763,
    Int.negSucc 2921, Int.ofNat 613, Int.negSucc 3229, Int.ofNat 8312, Int.negSucc 8163, Int.negSucc 3464, Int.ofNat 19992, Int.negSucc 23014
],
  [
    Int.negSucc 2976118035872, Int.ofNat 98866173135950, Int.ofNat 47724627551892, Int.negSucc 90311123897999, Int.negSucc 4647647474286, Int.ofNat 30596089574961, Int.negSucc 8251928659386, Int.negSucc 3236626228858,
    Int.ofNat 2744197543774, Int.negSucc 822736957379, Int.ofNat 117657909987, Int.negSucc 37939692527, Int.ofNat 120792878820, Int.negSucc 139485984624, Int.ofNat 179653970577, Int.negSucc 41887239742,
    Int.negSucc 16783479763, Int.ofNat 90302872419, Int.negSucc 160098105615, Int.negSucc 73651369840, Int.ofNat 43834730532, Int.negSucc 95164857242, Int.negSucc 28244223216, Int.ofNat 168714016895,
    Int.ofNat 121025498489, Int.negSucc 49420865893, Int.negSucc 86055715826, Int.negSucc 19550058855, Int.ofNat 19632116132, Int.ofNat 11033356489, Int.negSucc 3054136355, Int.negSucc 4169426240,
    Int.ofNat 132086224, Int.ofNat 2346461373, Int.ofNat 1822747539, Int.ofNat 503704042, Int.negSucc 209145404, Int.negSucc 311898889, Int.negSucc 224541711, Int.negSucc 111381271,
    Int.negSucc 42896249, Int.negSucc 15836058, Int.negSucc 4194263, Int.negSucc 1237687, Int.negSucc 274549, Int.negSucc 52964, Int.negSucc 15370, Int.negSucc 815,
    Int.negSucc 97, Int.negSucc 411, Int.ofNat 2284, Int.negSucc 3491, Int.negSucc 2582, Int.ofNat 16197, Int.negSucc 20242, Int.ofNat 3182
],
  [
    Int.negSucc 1364544228364, Int.ofNat 94515495852294, Int.ofNat 45390887424031, Int.negSucc 87311357824131, Int.negSucc 4712938619513, Int.ofNat 30419210777402, Int.negSucc 8723544711855, Int.negSucc 2779884206340,
    Int.ofNat 2589160625944, Int.negSucc 877154574564, Int.ofNat 253188573328, Int.negSucc 182003339793, Int.ofNat 213151345108, Int.negSucc 181118585519, Int.ofNat 132056170099, Int.ofNat 18943592344,
    Int.negSucc 80798354860, Int.ofNat 113226015050, Int.negSucc 94687690213, Int.negSucc 101634341084, Int.ofNat 73122136449, Int.negSucc 30370206347, Int.negSucc 72416349495, Int.ofNat 80190320816,
    Int.ofNat 108856869627, Int.negSucc 5630025160, Int.negSucc 58880557218, Int.negSucc 23750190426, Int.ofNat 7906933434, Int.ofNat 6215976748, Int.negSucc 2331474924, Int.negSucc 2245137026,
    Int.ofNat 1252294849, Int.ofNat 2413203245, Int.ofNat 1599613367, Int.ofNat 436822682, Int.negSucc 274166348, Int.negSucc 349111803, Int.negSucc 215741584, Int.negSucc 119574432,
    Int.negSucc 43344922, Int.negSucc 14515427, Int.negSucc 5619240, Int.negSucc 525194, Int.negSucc 599407, Int.ofNat 59872, Int.negSucc 51737, Int.ofNat 9384,
    Int.negSucc 2625, Int.ofNat 184, Int.ofNat 1635, Int.negSucc 3035, Int.negSucc 1337, Int.ofNat 11390, Int.negSucc 12728, Int.negSucc 3571
],
  [
    Int.ofNat 3904763682019, Int.ofNat 64354911430791, Int.ofNat 27903955636221, Int.negSucc 62904962801915, Int.negSucc 2244714589145, Int.ofNat 23799747042991, Int.negSucc 8813749745914, Int.negSucc 673299456887,
    Int.ofNat 1583495876626, Int.negSucc 861033477241, Int.ofNat 580575707184, Int.negSucc 533750663340, Int.ofNat 392789606370, Int.negSucc 246481581055, Int.negSucc 58601308840, Int.ofNat 153482316673,
    Int.negSucc 240474315524, Int.ofNat 132136222336, Int.ofNat 132433671475, Int.negSucc 85407068627, Int.ofNat 186395027854, Int.ofNat 192614824344, Int.negSucc 161992635173, Int.negSucc 240682056468,
    Int.negSucc 47197597584, Int.ofNat 74214989402, Int.ofNat 63526868190, Int.ofNat 22215151498, Int.negSucc 3552327826, Int.negSucc 14267765211, Int.negSucc 12589335492, Int.negSucc 3715791380,
    Int.ofNat 2649563352, Int.ofNat 3096396701, Int.ofNat 1746586929, Int.ofNat 684567031, Int.negSucc 234002254, Int.negSucc 355196002, Int.negSucc 164376639, Int.negSucc 126925011,
    Int.negSucc 40540375, Int.negSucc 10234085, Int.negSucc 8530332, Int.ofNat 1188624, Int.negSucc 1314005, Int.ofNat 318995, Int.negSucc 131840, Int.ofNat 32376,
    Int.negSucc 9146, Int.ofNat 2098, Int.negSucc 3487, Int.ofNat 5905, Int.negSucc 2059, Int.negSucc 12505, Int.ofNat 27912, Int.negSucc 28572
],
  [
    Int.ofNat 2477153186566, Int.ofNat 11192280693259, Int.ofNat 6830789560852, Int.negSucc 11917315492918, Int.negSucc 2520656153215, Int.ofNat 6303210375375, Int.negSucc 2440020988903, Int.ofNat 118389646145,
    Int.ofNat 259885888033, Int.negSucc 263155568036, Int.ofNat 312434914848, Int.negSucc 344070613690, Int.ofNat 281218672192, Int.negSucc 159673466665, Int.negSucc 20439179577, Int.ofNat 150920244194,
    Int.negSucc 162448795327, Int.ofNat 106598267033, Int.ofNat 74311493361, Int.negSucc 156619637332, Int.ofNat 52169729013, Int.ofNat 93420072775, Int.negSucc 127575619085, Int.negSucc 88645829445,
    Int.ofNat 105797671740, Int.ofNat 107725358554, Int.negSucc 18799652882, Int.negSucc 69030545995, Int.negSucc 29771320965, Int.ofNat 10619831303, Int.ofNat 17055945602, Int.ofNat 7866366136,
    Int.ofNat 397188940, Int.negSucc 2313928676, Int.negSucc 1613278631, Int.negSucc 326923160, Int.negSucc 77015584, Int.ofNat 9662847, Int.ofNat 79675938, Int.negSucc 1851818,
    Int.ofNat 6829101, Int.ofNat 5230252, Int.negSucc 3384604, Int.ofNat 2093868, Int.negSucc 906198, Int.ofNat 330649, Int.negSucc 106640, Int.ofNat 30118,
    Int.negSucc 6914, Int.ofNat 1408, Int.ofNat 658, Int.negSucc 3547, Int.ofNat 3961, Int.negSucc 489, Int.negSucc 1578, Int.negSucc 5497
],
  [
    Int.ofNat 1824638541494, Int.negSucc 19352128566452, Int.negSucc 5594121572034, Int.ofNat 17255494013398, Int.negSucc 2490686645585, Int.negSucc 3713842514925, Int.ofNat 1122955873064, Int.ofNat 617280752860,
    Int.negSucc 498915859432, Int.ofNat 64367230783, Int.ofNat 171447374388, Int.negSucc 240421236485, Int.ofNat 211309572574, Int.negSucc 102205726377, Int.negSucc 11884107213, Int.ofNat 149345315489,
    Int.negSucc 116206486713, Int.ofNat 84631827615, Int.ofNat 52843575542, Int.negSucc 184050463337, Int.negSucc 22652583278, Int.ofNat 44651457617, Int.negSucc 105490356687, Int.negSucc 21558448492,
    Int.ofNat 172448379610, Int.ofNat 128984487110, Int.negSucc 49446359289, Int.negSucc 111045740656, Int.negSucc 46304373060, Int.ofNat 19107490773, Int.ofNat 30609373862, Int.ofNat 14223020464,
    Int.ofNat 120099495, Int.negSucc 4553647547, Int.negSucc 3206632758, Int.negSucc 893820666, Int.negSucc 55279015, Int.ofNat 157682754, Int.ofNat 185441850, Int.ofNat 56812943,
    Int.ofNat 28814832, Int.ofNat 12567307, Int.negSucc 746523, Int.ofNat 2446808, Int.negSucc 660169, Int.ofNat 319517, Int.negSucc 88374, Int.ofNat 27376,
    Int.negSucc 5347, Int.ofNat 942, Int.ofNat 2921, Int.negSucc 8756, Int.ofNat 7581, Int.ofNat 5158, Int.negSucc 16042, Int.ofNat 5429
]
]

private def cd_LHA_l3a_c4_fst_p2 : List (List Int) := [
  [
    Int.ofNat 6813818879636, Int.negSucc 58131542103202, Int.negSucc 27912951752551, Int.ofNat 49823423673865, Int.ofNat 1082025167938, Int.negSucc 13675803793903, Int.ofNat 2022150703150, Int.ofNat 2938751527308,
    Int.negSucc 1738647375975, Int.ofNat 185387790381, Int.ofNat 424093910478, Int.negSucc 510651757304, Int.ofNat 312530275395, Int.negSucc 117471942041, Int.negSucc 217066090936, Int.ofNat 248442240271,
    Int.negSucc 236245747559, Int.ofNat 68223951735, Int.ofNat 279649894372, Int.negSucc 114705115180, Int.ofNat 80931570049, Int.ofNat 258358553372, Int.negSucc 160972290891, Int.negSucc 345578488641,
    Int.negSucc 33330374958, Int.ofNat 183631322834, Int.ofNat 92455187168, Int.negSucc 38824009048, Int.negSucc 50538989468, Int.negSucc 7369559155, Int.ofNat 14020627431, Int.ofNat 10392810142,
    Int.ofNat 1685701110, Int.negSucc 3041616710, Int.negSucc 2562858485, Int.negSucc 547576033, Int.ofNat 3766684, Int.ofNat 146646270, Int.ofNat 216921396, Int.ofNat 50743071,
    Int.ofNat 30173200, Int.ofNat 15781520, Int.negSucc 2743748, Int.ofNat 3648664, Int.negSucc 1135798, Int.ofNat 493897, Int.negSucc 140208, Int.ofNat 42510,
    Int.negSucc 10140, Int.ofNat 2552, Int.negSucc 2815, Int.ofNat 1960, Int.ofNat 5752, Int.negSucc 20874, Int.ofNat 28771, Int.negSucc 20046
],
  [
    Int.ofNat 5862629789103, Int.negSucc 117767544413055, Int.negSucc 54245674158858, Int.ofNat 106315029883587, Int.ofNat 2753900505188, Int.negSucc 33637907070543, Int.ofNat 8658306933405, Int.ofNat 4160513237965,
    Int.negSucc 3292545995830, Int.ofNat 836770756829, Int.ofNat 132223876079, Int.negSucc 281191260837, Int.ofNat 135078675607, Int.ofNat 11554848082, Int.negSucc 224363545736, Int.ofNat 211271471132,
    Int.negSucc 138111224933, Int.ofNat 3261923354, Int.ofNat 254974801705, Int.negSucc 99240640724, Int.negSucc 25445905648, Int.ofNat 190462661742, Int.negSucc 96386341791, Int.negSucc 257890710644,
    Int.ofNat 7993825003, Int.ofNat 180678175078, Int.ofNat 59483290118, Int.negSucc 73418103328, Int.negSucc 60224707952, Int.ofNat 5620105992, Int.ofNat 29449442948, Int.ofNat 15930725881,
    Int.negSucc 616735967, Int.negSucc 6766260561, Int.negSucc 4746297950, Int.negSucc 1169004657, Int.ofNat 229463241, Int.ofNat 485607031, Int.ofNat 419466081, Int.ofNat 163037860,
    Int.ofNat 70754474, Int.ofNat 28443943, Int.ofNat 2610003, Int.ofNat 3982047, Int.negSucc 560272, Int.ofNat 427054, Int.negSucc 91968, Int.ofNat 33326,
    Int.negSucc 6936, Int.ofNat 1887, Int.negSucc 1138, Int.negSucc 1636, Int.ofNat 8513, Int.negSucc 16994, Int.ofNat 15541, Int.negSucc 3992
],
  [
    Int.ofNat 1294688972881, Int.negSucc 128625618608960, Int.negSucc 56346771992763, Int.ofNat 119752802349741, Int.ofNat 2198403818444, Int.negSucc 40092631998030, Int.ofNat 12486458275225, Int.ofNat 3266777877338,
    Int.negSucc 3404322442748, Int.ofNat 1189435614034, Int.negSucc 290446280361, Int.ofNat 135907792190, Int.negSucc 128377959000, Int.ofNat 153098793907, Int.negSucc 95045159676, Int.ofNat 75829674825,
    Int.ofNat 52201649416, Int.negSucc 62999320528, Int.ofNat 74415886281, Int.negSucc 76568957016, Int.negSucc 172096947103, Int.negSucc 15977000048, Int.ofNat 20195742681, Int.ofNat 21523849773,
    Int.ofNat 119375165595, Int.ofNat 111294198368, Int.negSucc 33642460881, Int.negSucc 111282998431, Int.negSucc 55772847227, Int.ofNat 21716210532, Int.ofNat 40866603945, Int.ofNat 19134725950,
    Int.negSucc 1980502958, Int.negSucc 8285964293, Int.negSucc 5591808917, Int.negSucc 1657183207, Int.ofNat 262543634, Int.ofNat 615460630, Int.ofNat 451368756, Int.ofNat 217605684,
    Int.ofNat 85242007, Int.ofNat 30198993, Int.ofNat 7738822, Int.ofNat 2523460, Int.ofNat 386900, Int.ofNat 148138, Int.ofNat 8106, Int.ofNat 6856,
    Int.ofNat 639, Int.negSucc 118, Int.ofNat 3500, Int.negSucc 9883, Int.ofNat 10401, Int.ofNat 2085, Int.negSucc 20016, Int.ofNat 21993
],
  [
    Int.ofNat 2970637404752, Int.negSucc 109931800068177, Int.negSucc 51973447341432, Int.ofNat 100747743424910, Int.ofNat 4391703735978, Int.negSucc 33947102692429, Int.ofNat 9422147603160, Int.ofNat 3452205003274,
    Int.negSucc 3024969054505, Int.ofNat 929495798306, Int.negSucc 142625690856, Int.ofNat 42571051888, Int.negSucc 116787079858, Int.ofNat 142987159799, Int.negSucc 176166473227, Int.ofNat 57242982203,
    Int.ofNat 16623328593, Int.negSucc 85916552719, Int.ofNat 157709017674, Int.ofNat 43991274459, Int.negSucc 66843089092, Int.ofNat 85375553048, Int.ofNat 22745710037, Int.negSucc 148534811514,
    Int.negSucc 80266268227, Int.ofNat 67974724670, Int.ofNat 68338010999, Int.negSucc 6025621617, Int.negSucc 28361592382, Int.negSucc 5006358571, Int.ofNat 10926764036, Int.ofNat 7419025486,
    Int.negSucc 545314882, Int.negSucc 3719709674, Int.negSucc 2700875577, Int.negSucc 752625238, Int.ofNat 235340888, Int.ofNat 391372844, Int.ofNat 285456119, Int.ofNat 138268365,
    Int.ofNat 53852214, Int.ofNat 19742972, Int.ofNat 4961781, Int.ofNat 1651251, Int.ofNat 270181, Int.ofNat 89465, Int.ofNat 9963, Int.ofNat 3407,
    Int.negSucc 139, Int.ofNat 415, Int.negSucc 1386, Int.ofNat 1213, Int.ofNat 4268, Int.negSucc 13967, Int.ofNat 14243, Int.ofNat 970
],
  [
    Int.ofNat 1830711870964, Int.negSucc 96394336732675, Int.negSucc 47114312016105, Int.ofNat 88682563681263, Int.ofNat 5331853901758, Int.negSucc 30923795776219, Int.ofNat 8609718482744, Int.ofNat 2981782470145,
    Int.negSucc 2663620354384, Int.ofNat 871694122895, Int.negSucc 231085200639, Int.ofNat 166342071349, Int.negSucc 217569476342, Int.ofNat 187571326195, Int.negSucc 157213825562, Int.negSucc 19304372804,
    Int.ofNat 75607774233, Int.negSucc 122681525557, Int.ofNat 119094636559, Int.ofNat 127218392040, Int.negSucc 57621412734, Int.ofNat 53680075077, Int.ofNat 74280891498, Int.negSucc 120962798022,
    Int.negSucc 151510264906, Int.ofNat 1972772939, Int.ofNat 83325965419, Int.ofNat 43798861906, Int.negSucc 4912337778, Int.negSucc 12353493621, Int.negSucc 3068429458, Int.ofNat 526274257,
    Int.negSucc 795343654, Int.negSucc 1605755598, Int.negSucc 1154100335, Int.negSucc 314112096, Int.ofNat 264405184, Int.ofNat 314613598, Int.ofNat 192684872, Int.ofNat 109342330,
    Int.ofNat 39264459, Int.ofNat 13288642, Int.ofNat 5295878, Int.ofNat 416318, Int.ofNat 593537, Int.negSucc 69486, Int.ofNat 53261, Int.negSucc 10113,
    Int.ofNat 2543, Int.negSucc 88, Int.negSucc 2561, Int.ofNat 5036, Int.ofNat 529, Int.negSucc 15074, Int.ofNat 19819, Int.negSucc 526
],
  [
    Int.negSucc 5294321957630, Int.negSucc 43548490881102, Int.negSucc 18708456871322, Int.ofNat 44289775915384, Int.ofNat 2197642961209, Int.negSucc 18280252045536, Int.ofNat 7447453321893, Int.negSucc 91118883640,
    Int.negSucc 1013347719277, Int.ofNat 745598894991, Int.negSucc 649388713393, Int.ofNat 630173730094, Int.negSucc 450736995854, Int.ofNat 258480424931, Int.ofNat 106817074975, Int.negSucc 215199921497,
    Int.ofNat 283106775628, Int.negSucc 142938621358, Int.negSucc 192158362907, Int.ofNat 124790125917, Int.negSucc 179930913199, Int.negSucc 237401593915, Int.ofNat 195672427981, Int.ofNat 302729528342,
    Int.ofNat 31175886842, Int.negSucc 129674660374, Int.negSucc 78861007423, Int.ofNat 1143876459, Int.ofNat 23681007362, Int.ofNat 15555128682, Int.ofNat 5511929391, Int.negSucc 1309169464,
    Int.negSucc 3685153519, Int.negSucc 2088583261, Int.negSucc 742946922, Int.negSucc 339492072, Int.ofNat 287738672, Int.ofNat 318835559, Int.ofNat 102185974, Int.ofNat 105739685,
    Int.ofNat 29931047, Int.ofNat 5166912, Int.ofNat 8655066, Int.negSucc 2096237, Int.ofNat 1521054, Int.negSucc 428513, Int.ofNat 159622, Int.negSucc 41383,
    Int.ofNat 10956, Int.negSucc 2487, Int.ofNat 3125, Int.negSucc 3983, Int.negSucc 968, Int.ofNat 15074, Int.negSucc 29181, Int.ofNat 30396
],
  [
    Int.negSucc 5570503788907, Int.ofNat 71956189013137, Int.ofNat 31982660645038, Int.negSucc 63748222738875, Int.negSucc 175577199099, Int.ofNat 18493900202433, Int.negSucc 4216247984065, Int.negSucc 2894057126667,
    Int.ofNat 2062419492695, Int.negSucc 402328822227, Int.negSucc 290510154687, Int.ofNat 419914909212, Int.negSucc 286736929371, Int.ofNat 108669997756, Int.ofNat 155930406153, Int.negSucc 242659364323,
    Int.ofNat 206872538058, Int.negSucc 80554245795, Int.negSucc 214598669573, Int.ofNat 179210784752, Int.negSucc 23221915257, Int.negSucc 189819412107, Int.ofNat 153033794222, Int.ofNat 222001094946,
    Int.negSucc 87008735127, Int.negSucc 187905505176, Int.negSucc 13931245439, Int.ofNat 101019877127, Int.ofNat 56225409841, Int.negSucc 16785173147, Int.negSucc 33695873983, Int.negSucc 15447948872,
    Int.ofNat 1512543026, Int.ofNat 7009605553, Int.ofNat 4542652192, Int.ofNat 954292254, Int.negSucc 204760985, Int.negSucc 409290540, Int.negSucc 375503913, Int.negSucc 122767739,
    Int.negSucc 57840436, Int.negSucc 24274714, Int.ofNat 217967, Int.negSucc 4273772, Int.ofNat 1007286, Int.negSucc 530973, Int.ofNat 138498, Int.negSucc 44447,
    Int.ofNat 9791, Int.negSucc 2372, Int.ofNat 639, Int.ofNat 2729, Int.negSucc 7641, Int.ofNat 11695, Int.negSucc 9269, Int.ofNat 4927
],
  [
    Int.negSucc 2499647900753, Int.ofNat 94423831160096, Int.ofNat 40425135781348, Int.negSucc 87053064720672, Int.negSucc 341542389763, Int.ofNat 27823640431337, Int.negSucc 8382296269668, Int.negSucc 2612617138145,
    Int.ofNat 2488772310931, Int.negSucc 754135441309, Int.ofNat 36158940437, Int.ofNat 85651951599, Int.negSucc 39999527913, Int.negSucc 51491056475, Int.ofNat 106010350753, Int.negSucc 144837367933,
    Int.ofNat 39194980576, Int.ofNat 5254915440, Int.negSucc 115635075660, Int.ofNat 129857763966, Int.ofNat 116218775613, Int.negSucc 43063496279, Int.ofNat 49415673751, Int.ofNat 58158734290,
    Int.negSucc 127172952753, Int.negSucc 159317412562, Int.ofNat 6948201456, Int.ofNat 113170928285, Int.ofNat 69024256570, Int.negSucc 10221959484, Int.negSucc 36072513876, Int.negSucc 20413450685,
    Int.negSucc 1549168220, Int.ofNat 5841573989, Int.ofNat 4696256259, Int.ofNat 1581635455, Int.ofNat 50619873, Int.negSucc 327085663, Int.negSucc 313722236, Int.negSucc 139165931,
    Int.negSucc 58607168, Int.negSucc 23122503, Int.negSucc 3553675, Int.negSucc 2739107, Int.ofNat 153004, Int.negSucc 253588, Int.ofNat 42119, Int.negSucc 18251,
    Int.ofNat 2327, Int.negSucc 364, Int.negSucc 3706, Int.ofNat 11157, Int.negSucc 11862, Int.negSucc 963, Int.ofNat 15821, Int.negSucc 10901
]
]

private def cd_LHA_l3a_c4_fst_p3 : List (List Int) := [
  [
    Int.negSucc 5348307858391, Int.ofNat 144723813173585, Int.ofNat 67532400719618, Int.negSucc 131700470392646, Int.negSucc 4705432943132, Int.ofNat 43180658187427, Int.negSucc 11591639292159, Int.negSucc 4839217081412,
    Int.ofNat 4055498723068, Int.negSucc 1170449576552, Int.ofNat 45049980529, Int.ofNat 131728410250, Int.negSucc 15704703979, Int.negSucc 80623512321, Int.ofNat 228082409098, Int.negSucc 158712090747,
    Int.ofNat 81527062759, Int.ofNat 39423500849, Int.negSucc 238073306184, Int.ofNat 45357210487, Int.ofNat 45490672133, Int.negSucc 166860524892, Int.ofNat 46435142960, Int.ofNat 222544565103,
    Int.ofNat 23842311588, Int.negSucc 134068126523, Int.negSucc 45366015756, Int.ofNat 59990874141, Int.ofNat 42195217926, Int.negSucc 15785004036, Int.negSucc 30984952582, Int.negSucc 12674410717,
    Int.ofNat 4506938699, Int.ofNat 8941837816, Int.ofNat 5318706430, Int.ofNat 1043709218, Int.negSucc 578847642, Int.negSucc 760647396, Int.negSucc 548646124, Int.negSucc 228978089,
    Int.negSucc 93546978, Int.negSucc 34504572, Int.negSucc 5760537, Int.negSucc 3952239, Int.ofNat 194900, Int.negSucc 366960, Int.ofNat 59741, Int.negSucc 26469,
    Int.ofNat 5421, Int.negSucc 1815, Int.ofNat 2540, Int.negSucc 2101, Int.negSucc 5735, Int.ofNat 19454, Int.negSucc 18817, Int.negSucc 2213
],
  [
    Int.negSucc 2871725934470, Int.ofNat 104264768016699, Int.ofNat 50907275746904, Int.negSucc 95479600982301, Int.negSucc 5342103243425, Int.ofNat 32691112604265, Int.negSucc 8896697699915, Int.negSucc 3314786915884,
    Int.ofNat 2824672054266, Int.negSucc 836381573537, Int.ofNat 141976986885, Int.negSucc 99406834819, Int.ofNat 208188213723, Int.negSucc 214715249750, Int.ofNat 224185747475, Int.negSucc 19003129171,
    Int.negSucc 67257448763, Int.ofNat 143885553953, Int.negSucc 185717251177, Int.negSucc 140598664233, Int.ofNat 75093105457, Int.negSucc 90010499530, Int.negSucc 63986373805, Int.ofNat 212376739647,
    Int.ofNat 197271997260, Int.negSucc 56075920003, Int.negSucc 153837579604, Int.negSucc 58693657141, Int.ofNat 32462416481, Int.ofNat 39218093827, Int.ofNat 11120864846, Int.negSucc 4921111987,
    Int.negSucc 5613621111, Int.negSucc 1928905380, Int.ofNat 402290973, Int.ofNat 661101262, Int.ofNat 199893167, Int.ofNat 3576320, Int.negSucc 47391545, Int.negSucc 54205547,
    Int.negSucc 18879003, Int.negSucc 8454549, Int.negSucc 3679825, Int.negSucc 86434, Int.negSucc 544841, Int.ofNat 98951, Int.negSucc 57163, Int.ofNat 12448,
    Int.negSucc 3399, Int.ofNat 481, Int.ofNat 1323, Int.negSucc 1448, Int.negSucc 4960, Int.ofNat 17661, Int.negSucc 23070, Int.ofNat 9081
],
  [
    Int.ofNat 5673377162684, Int.ofNat 96719786791654, Int.ofNat 42032956794122, Int.negSucc 94178670528410, Int.negSucc 3585326075512, Int.ofNat 35616846661057, Int.negSucc 12992432996351, Int.negSucc 1215855255938,
    Int.ofNat 2521062187108, Int.negSucc 1376010613552, Int.ofNat 891073927842, Int.negSucc 760357244844, Int.ofNat 507895054189, Int.negSucc 282894299448, Int.negSucc 142613961732, Int.ofNat 224119505505,
    Int.negSucc 303069832378, Int.ofNat 138795934998, Int.ofNat 233367471386, Int.negSucc 71404755988, Int.ofNat 220990071186, Int.ofNat 274979421214, Int.negSucc 211870905952, Int.negSucc 417045882464,
    Int.negSucc 138809621361, Int.ofNat 152883527149, Int.ofNat 189981562323, Int.ofNat 68666284223, Int.negSucc 39314892392, Int.negSucc 65450785763, Int.negSucc 36179567735, Int.negSucc 627661395,
    Int.ofNat 14546312920, Int.ofNat 11495397063, Int.ofNat 4559600116, Int.ofNat 549773813, Int.negSucc 1150341382, Int.negSucc 1113156247, Int.negSucc 552249196, Int.negSucc 295707036,
    Int.negSucc 103058074, Int.negSucc 27696869, Int.negSucc 14575904, Int.ofNat 179942, Int.negSucc 1704096, Int.ofNat 282763, Int.negSucc 148609, Int.ofNat 31909,
    Int.negSucc 9177, Int.ofNat 1701, Int.negSucc 2185, Int.ofNat 1868, Int.ofNat 3115, Int.negSucc 17089, Int.ofNat 38643, Int.negSucc 51257
],
  [
    Int.ofNat 5926263846095, Int.negSucc 154432825139187, Int.negSucc 67814921505643, Int.ofNat 140569236700860, Int.ofNat 1750358884150, Int.negSucc 44477832184846, Int.ofNat 12315914542669, Int.ofNat 5081461650039,
    Int.negSucc 4410223574572, Int.ofNat 1316861459064, Int.ofNat 16064876785, Int.negSucc 325896875397, Int.ofNat 277308079777, Int.negSucc 109882912577, Int.negSucc 120507112028, Int.ofNat 277951510402,
    Int.negSucc 223769798477, Int.ofNat 112336282927, Int.ofNat 185770054092, Int.negSucc 301841193826, Int.negSucc 27362670822, Int.ofNat 166842969360, Int.negSucc 165183717779, Int.negSucc 88499684413,
    Int.ofNat 272728531037, Int.ofNat 190496797730, Int.negSucc 151199596346, Int.negSucc 225301458418, Int.negSucc 44201873110, Int.ofNat 93127027993, Int.ofNat 84796201511, Int.ofNat 21223990678,
    Int.negSucc 17402363831, Int.negSucc 21805997837, Int.negSucc 10835395548, Int.negSucc 1419344194, Int.ofNat 1465572531, Int.ofNat 1607811159, Int.ofNat 1081093756, Int.ofNat 411470833,
    Int.ofNat 171241200, Int.ofNat 60352753, Int.ofNat 7850561, Int.ofNat 7824601, Int.negSucc 985004, Int.ofNat 848846, Int.negSucc 185335, Int.ofNat 67474,
    Int.negSucc 14436, Int.ofNat 3965, Int.negSucc 1871, Int.negSucc 692, Int.ofNat 6001, Int.negSucc 9668, Int.negSucc 4467, Int.ofNat 24378
],
  [
    Int.ofNat 2608934757537, Int.negSucc 50903739572181, Int.negSucc 22752079379127, Int.ofNat 46461337807548, Int.ofNat 190177354818, Int.negSucc 14289806735976, Int.ofNat 4038256074939, Int.ofNat 1425861358489,
    Int.negSucc 1122506534305, Int.ofNat 153028470607, Int.ofNat 154653584450, Int.negSucc 98554096826, Int.negSucc 63625648648, Int.ofNat 163718987303, Int.negSucc 218857641708, Int.ofNat 110118195628,
    Int.ofNat 34321010948, Int.negSucc 106218661841, Int.ofNat 199212219446, Int.ofNat 43893113802, Int.negSucc 133076993131, Int.ofNat 67862163811, Int.ofNat 381415221, Int.negSucc 245503706406,
    Int.negSucc 115132283529, Int.ofNat 192646810591, Int.ofNat 223534645588, Int.ofNat 26213811443, Int.negSucc 107214788484, Int.negSucc 89680076205, Int.negSucc 19789553102, Int.ofNat 19801251194,
    Int.ofNat 22618951093, Int.ofNat 11175225882, Int.ofNat 1651356018, Int.negSucc 1655285283, Int.negSucc 1640911247, Int.negSucc 1027754403, Int.negSucc 452217519, Int.negSucc 152039440,
    Int.negSucc 57202989, Int.negSucc 12587571, Int.negSucc 3198790, Int.negSucc 1262479, Int.ofNat 163445, Int.negSucc 168660, Int.ofNat 45325, Int.negSucc 15395,
    Int.ofNat 5477, Int.negSucc 2048, Int.ofNat 6419, Int.negSucc 17007, Int.ofNat 18240, Int.negSucc 3362, Int.negSucc 1839, Int.negSucc 20065
],
  [
    Int.ofNat 3800559420436, Int.negSucc 221613852011994, Int.negSucc 101579822709129, Int.ofNat 204199614154727, Int.ofNat 7495924487041, Int.negSucc 69174964531291, Int.ofNat 19991232359364, Int.ofNat 6727758377035,
    Int.negSucc 6372668600041, Int.ofNat 2250597376604, Int.negSucc 538894971292, Int.ofNat 142411719115, Int.negSucc 70583140404, Int.ofNat 66268628525, Int.negSucc 88318969024, Int.ofNat 95246970228,
    Int.negSucc 58097001553, Int.ofNat 3291168145, Int.ofNat 94789879191, Int.negSucc 143079165659, Int.negSucc 60152839728, Int.ofNat 81442117922, Int.negSucc 13588475813, Int.ofNat 63367017584,
    Int.ofNat 192862120165, Int.ofNat 11300333652, Int.negSucc 231695012801, Int.negSucc 185003864313, Int.ofNat 30835297301, Int.ofNat 138274791695, Int.ofNat 91172511753, Int.ofNat 7266442590,
    Int.negSucc 32896992470, Int.negSucc 29918955238, Int.negSucc 12609281014, Int.negSucc 696652580, Int.ofNat 2785818739, Int.ofNat 2586201639, Int.ofNat 1527840610, Int.ofNat 627372829,
    Int.ofNat 246142427, Int.ofNat 79459161, Int.ofNat 17636563, Int.ofNat 7813270, Int.ofNat 87719, Int.ofNat 685060, Int.negSucc 94532, Int.ofNat 48666,
    Int.negSucc 10698, Int.ofNat 4066, Int.negSucc 7263, Int.ofNat 13753, Int.negSucc 5887, Int.negSucc 16285, Int.ofNat 6003, Int.ofNat 45954
],
  [
    Int.ofNat 447968624657, Int.ofNat 11579844697121, Int.negSucc 130672032546, Int.negSucc 10865796983789, Int.ofNat 3128996195558, Int.ofNat 2309381461085, Int.negSucc 1217608240658, Int.negSucc 367351323787,
    Int.ofNat 684063054329, Int.negSucc 444354885592, Int.ofNat 106770463999, Int.ofNat 182021410777, Int.negSucc 403516793928, Int.ofNat 375341038155, Int.negSucc 293757240779, Int.negSucc 104223055295,
    Int.ofNat 234334165184, Int.negSucc 290226892466, Int.ofNat 200763427081, Int.ofNat 414508000689, Int.negSucc 111872722183, Int.ofNat 35226817829, Int.ofNat 169846230705, Int.negSucc 373066128287,
    Int.negSucc 529124177294, Int.ofNat 56425636834, Int.ofNat 472057543340, Int.ofNat 279885573528, Int.negSucc 78637385751, Int.negSucc 194351209640, Int.negSucc 103962689995, Int.ofNat 1020189322,
    Int.ofNat 39419582444, Int.ofNat 30727196761, Int.ofNat 10895256915, Int.negSucc 549230389, Int.negSucc 2853244761, Int.negSucc 2327688071, Int.negSucc 1309418038, Int.negSucc 462615591,
    Int.negSucc 188349971, Int.negSucc 57686904, Int.negSucc 7946228, Int.negSucc 7567820, Int.ofNat 1218152, Int.negSucc 905809, Int.ofNat 224124, Int.negSucc 76340,
    Int.ofNat 18285, Int.negSucc 5127, Int.ofNat 4793, Int.negSucc 10396, Int.ofNat 13593, Int.negSucc 13581, Int.ofNat 30389, Int.negSucc 52575
],
  [
    Int.negSucc 11694432547230, Int.negSucc 38091719689531, Int.negSucc 13013759687138, Int.ofNat 42683953243174, Int.ofNat 2207609801393, Int.negSucc 20756549729165, Int.ofNat 10039866587932, Int.negSucc 1091677459748,
    Int.negSucc 1239751587007, Int.ofNat 1455677338629, Int.negSucc 1342483610321, Int.ofNat 1074217425370, Int.negSucc 478470055717, Int.ofNat 64730657042, Int.ofNat 563309739373, Int.negSucc 416496221807,
    Int.ofNat 311363073869, Int.ofNat 27447936865, Int.negSucc 635925811290, Int.negSucc 67435106155, Int.negSucc 106635657027, Int.negSucc 485870958845, Int.ofNat 236763031946, Int.ofNat 972286391077,
    Int.ofNat 469474775827, Int.negSucc 450066819215, Int.negSucc 634450567827, Int.negSucc 186697642808, Int.ofNat 196276262879, Int.ofNat 232509950574, Int.ofNat 91058478300, Int.negSucc 23095305254,
    Int.negSucc 52943917391, Int.negSucc 33418036531, Int.negSucc 9540541557, Int.ofNat 1420355099, Int.ofNat 3892809115, Int.ofNat 3008710059, Int.ofNat 1434531879, Int.ofNat 620717221,
    Int.ofNat 225201248, Int.ofNat 57285554, Int.ofNat 23164226, Int.ofNat 2295198, Int.ofNat 1738010, Int.negSucc 19454, Int.ofNat 95337, Int.negSucc 9762,
    Int.ofNat 2275, Int.ofNat 939, Int.negSucc 4427, Int.ofNat 17433, Int.negSucc 28384, Int.ofNat 35411, Int.negSucc 63379, Int.ofNat 103096
]
]

private def cd_LHA_l3a_c4_fst_p4 : List (List Int) := [
  [
    Int.negSucc 2919241099841, Int.ofNat 322497773004674, Int.ofNat 144006780725943, Int.negSucc 298981974769382, Int.negSucc 8846385957167, Int.ofNat 101591486132631, Int.negSucc 30598731715673, Int.negSucc 9157257390816,
    Int.ofNat 9295165912093, Int.negSucc 3513579108278, Int.ofNat 1003342608692, Int.negSucc 330466387689, Int.ofNat 68656748916, Int.negSucc 18251482743, Int.negSucc 52877747698, Int.negSucc 113951507809,
    Int.ofNat 79015871726, Int.negSucc 85492337301, Int.ofNat 32477374944, Int.ofNat 359179398275, Int.ofNat 121288880794, Int.ofNat 3499268540, Int.ofNat 30223880286, Int.negSucc 373243874973,
    Int.negSucc 541242517219, Int.ofNat 30972003871, Int.ofNat 554602673456, Int.ofNat 393308406947, Int.negSucc 71185110440, Int.negSucc 276722128704, Int.negSucc 175320584711, Int.negSucc 12668757737,
    Int.ofNat 61603980461, Int.ofNat 54642138894, Int.ofNat 22473971177, Int.ofNat 1101669674, Int.negSucc 4988385023, Int.negSucc 4580061906, Int.negSucc 2665299231, Int.negSucc 1086495361,
    Int.negSucc 425747278, Int.negSucc 135010889, Int.negSucc 30341180, Int.negSucc 13229955, Int.negSucc 109196, Int.negSucc 1180151, Int.ofNat 171320, Int.negSucc 85222,
    Int.ofNat 18320, Int.negSucc 6649, Int.ofNat 9308, Int.negSucc 18134, Int.ofNat 11728, Int.ofNat 7328, Int.ofNat 22926, Int.negSucc 98215
],
  [
    Int.negSucc 407420011611, Int.ofNat 17149448789957, Int.ofNat 9328159223150, Int.negSucc 16921211821208, Int.negSucc 575949855851, Int.ofNat 5852837085288, Int.negSucc 2235001240822, Int.ofNat 283943910195,
    Int.negSucc 279450507917, Int.ofNat 377089548612, Int.negSucc 152190555317, Int.negSucc 191655676000, Int.ofNat 479453574875, Int.negSucc 522347400860, Int.ofNat 388779401157, Int.ofNat 23500508575,
    Int.negSucc 314662823995, Int.ofNat 366569529455, Int.negSucc 272469107568, Int.negSucc 378317472531, Int.ofNat 308191830843, Int.ofNat 15962068979, Int.negSucc 180409055887, Int.ofNat 427662315034,
    Int.ofNat 485161713090, Int.negSucc 241089482992, Int.negSucc 599484991588, Int.negSucc 240896464455, Int.ofNat 191819994350, Int.ofNat 264181812676, Int.ofNat 107975331445, Int.negSucc 25737771399,
    Int.negSucc 61107615381, Int.negSucc 40160155658, Int.negSucc 11583780569, Int.ofNat 2566046829, Int.ofNat 4543453114, Int.ofNat 3325706936, Int.ofNat 1749339891, Int.ofNat 603131381,
    Int.ofNat 241878223, Int.ofNat 70129557, Int.ofNat 10265222, Int.ofNat 9078246, Int.negSucc 1516605, Int.ofNat 1113340, Int.negSucc 281290, Int.ofNat 95051,
    Int.negSucc 25468, Int.ofNat 7935, Int.negSucc 15212, Int.ofNat 35502, Int.negSucc 34302, Int.ofNat 162, Int.ofNat 1506, Int.ofNat 56536
],
  [
    Int.ofNat 7578636498523, Int.ofNat 23993064880653, Int.ofNat 13939973448038, Int.negSucc 25791245037761, Int.negSucc 6641292949209, Int.ofNat 15081762828343, Int.negSucc 5733890777416, Int.negSucc 132943613047,
    Int.ofNat 1265327010740, Int.negSucc 1230115853884, Int.ofNat 1081082832126, Int.negSucc 810287127264, Int.ofNat 331548528657, Int.ofNat 60062986758, Int.negSucc 452799920716, Int.ofNat 404249622658,
    Int.negSucc 154061016714, Int.negSucc 62712524683, Int.ofNat 491279787034, Int.negSucc 53697116805, Int.negSucc 144201558337, Int.ofNat 260762900748, Int.negSucc 185118588506, Int.negSucc 701864029953,
    Int.negSucc 209034822497, Int.ofNat 544204707329, Int.ofNat 562815511417, Int.ofNat 59953668388, Int.negSucc 274623381601, Int.negSucc 240413794571, Int.negSucc 65012800573, Int.ofNat 46693544679,
    Int.ofNat 63289162772, Int.ofNat 34875292407, Int.ofNat 7647785265, Int.negSucc 3374311490, Int.negSucc 4843507008, Int.negSucc 3395931035, Int.negSucc 1582997795, Int.negSucc 635478196,
    Int.negSucc 232921087, Int.negSucc 58617138, Int.negSucc 20807380, Int.negSucc 3394314, Int.negSucc 1101232, Int.negSucc 190549, Int.negSucc 21998, Int.negSucc 10368,
    Int.ofNat 5828, Int.negSucc 3945, Int.ofNat 16742, Int.negSucc 44776, Int.ofNat 45077, Int.negSucc 2855, Int.negSucc 2377, Int.negSucc 75954
],
  [
    Int.ofNat 603574582359, Int.negSucc 163726447493000, Int.negSucc 75091489876664, Int.ofNat 151624371378299, Int.ofNat 6812294636888, Int.negSucc 52920952725090, Int.ofNat 15590646837315, Int.ofNat 4981001844917,
    Int.negSucc 5050646909117, Int.ofNat 2066680938391, Int.negSucc 717404766955, Int.ofNat 264240288253, Int.negSucc 7102120662, Int.negSucc 107083766952, Int.ofNat 161441063337, Int.negSucc 25764250123,
    Int.negSucc 85229720918, Int.ofNat 118711315596, Int.negSucc 135341211844, Int.negSucc 200946601491, Int.ofNat 68249778091, Int.negSucc 10158526117, Int.negSucc 11658842460, Int.ofNat 351745663293,
    Int.ofNat 338323847029, Int.negSucc 191688599472, Int.negSucc 479966927129, Int.negSucc 222098321270, Int.ofNat 141749645733, Int.ofNat 234511001112, Int.ofNat 113959873461, Int.negSucc 12652202390,
    Int.negSucc 56509618493, Int.negSucc 41722707594, Int.negSucc 14426415697, Int.ofNat 975724758, Int.ofNat 4477511544, Int.ofNat 3651581265, Int.ofNat 1994259695, Int.ofNat 784997949,
    Int.ofNat 305254387, Int.ofNat 92216533, Int.ofNat 21052701, Int.ofNat 9042718, Int.negSucc 56776, Int.ofNat 849864, Int.negSucc 138945, Int.ofNat 63816,
    Int.negSucc 16049, Int.ofNat 6052, Int.negSucc 13262, Int.ofNat 30101, Int.negSucc 24506, Int.negSucc 9882, Int.ofNat 2865, Int.ofNat 69403
],
  [
    Int.ofNat 10007581102038, Int.negSucc 168348404685414, Int.negSucc 77596941481019, Int.ofNat 151785153514060, Int.ofNat 2738933906460, Int.negSucc 46806145257399, Int.ofNat 12001441026963, Int.ofNat 5681289830871,
    Int.negSucc 4228222401164, Int.ofNat 741764445601, Int.ofNat 482965118288, Int.negSucc 475253346736, Int.ofNat 35782561009, Int.ofNat 272191025042, Int.negSucc 590951938366, Int.ofNat 370482926848,
    Int.negSucc 79562496164, Int.negSucc 179310506327, Int.ofNat 587809112463, Int.ofNat 25447599044, Int.negSucc 209724816963, Int.ofNat 314489773869, Int.negSucc 90100803681, Int.negSucc 708209204137,
    Int.negSucc 258293821204, Int.ofNat 480181945792, Int.ofNat 480639942532, Int.ofNat 21535639058, Int.negSucc 231552312838, Int.negSucc 165547889380, Int.negSucc 22534262951, Int.ofNat 44168940973,
    Int.ofNat 40870169061, Int.ofNat 16513868511, Int.ofNat 331005799, Int.negSucc 3545888472, Int.negSucc 2809999262, Int.negSucc 1579179746, Int.negSucc 557635921, Int.negSucc 185170331,
    Int.negSucc 62122988, Int.negSucc 5006394, Int.negSucc 5475475, Int.ofNat 651550, Int.negSucc 310787, Int.ofNat 41079, Int.negSucc 2697, Int.ofNat 341,
    Int.ofNat 3349, Int.negSucc 1875, Int.ofNat 9007, Int.negSucc 28245, Int.ofNat 37396, Int.negSucc 24509, Int.ofNat 20563, Int.negSucc 47834
],
  [
    Int.negSucc 9680967715260, Int.negSucc 36933944882395, Int.negSucc 22811689694928, Int.ofNat 39777936684589, Int.ofNat 9421607786161, Int.negSucc 22115451913308, Int.ofNat 8571969520345, Int.negSucc 334217059250,
    Int.negSucc 1123474777082, Int.ofNat 1164828091785, Int.negSucc 1261175334560, Int.ofNat 1246695570134, Int.negSucc 891810292239, Int.ofNat 408821801059, Int.ofNat 231328219598, Int.negSucc 569240147524,
    Int.ofNat 500734671220, Int.negSucc 265397213933, Int.negSucc 392583361598, Int.ofNat 450849785747, Int.negSucc 81600758477, Int.negSucc 353592693391, Int.ofNat 418846500953, Int.ofNat 509837216388,
    Int.negSucc 212833357103, Int.negSucc 506601688939, Int.negSucc 163987245165, Int.ofNat 168704363272, Int.ofNat 188691152892, Int.ofNat 63079328516, Int.negSucc 22621783018, Int.negSucc 40018520395,
    Int.negSucc 25461498582, Int.negSucc 6930005358, Int.ofNat 1596554038, Int.ofNat 2239878699, Int.ofNat 2074562276, Int.ofNat 1269515795, Int.ofNat 382730800, Int.ofNat 244965719,
    Int.ofNat 69180740, Int.ofNat 7627509, Int.ofNat 17066245, Int.negSucc 4459304, Int.ofNat 2885882, Int.negSucc 831460, Int.ofNat 299028, Int.negSucc 78276,
    Int.ofNat 16572, Int.negSucc 2305, Int.negSucc 8397, Int.ofNat 27312, Int.negSucc 28497, Int.ofNat 2171, Int.ofNat 6100, Int.ofNat 43579
],
  [
    Int.negSucc 13586998745705, Int.ofNat 257177211743434, Int.ofNat 125414919524755, Int.negSucc 230955026969623, Int.negSucc 11379014339865, Int.ofNat 75078337790124, Int.negSucc 18098200113573, Int.negSucc 9744947756948,
    Int.ofNat 7331159253160, Int.negSucc 1819769272753, Int.negSucc 229085842231, Int.ofNat 474942042139, Int.negSucc 85277302727, Int.negSucc 150702100881, Int.ofNat 605953078695, Int.negSucc 333851345073,
    Int.ofNat 225566460611, Int.ofNat 113879391798, Int.negSucc 633159649222, Int.negSucc 62370179018, Int.negSucc 33434217713, Int.negSucc 491333588100, Int.ofNat 109572170457, Int.ofNat 740478234303,
    Int.ofNat 332259504829, Int.negSucc 268128678972, Int.negSucc 286146801885, Int.negSucc 26799412700, Int.ofNat 77753228461, Int.ofNat 30902374393, Int.negSucc 14375105549, Int.negSucc 14766814331,
    Int.negSucc 95693375, Int.ofNat 7693898326, Int.ofNat 5809839480, Int.ofNat 1240296503, Int.negSucc 561070009, Int.negSucc 821539742, Int.negSucc 684197435, Int.negSucc 274807079,
    Int.negSucc 116654156, Int.negSucc 47572186, Int.negSucc 5321739, Int.negSucc 6259417, Int.ofNat 666667, Int.negSucc 625494, Int.ofNat 118281, Int.negSucc 46573,
    Int.ofNat 11086, Int.negSucc 3843, Int.ofNat 9554, Int.negSucc 13717, Int.negSucc 8263, Int.ofNat 59708, Int.negSucc 81827, Int.ofNat 31848
],
  [
    Int.ofNat 7343491065249, Int.ofNat 281197703941875, Int.ofNat 121744137428013, Int.negSucc 268065828280732, Int.negSucc 7148490969355, Int.ofNat 95704893641578, Int.negSucc 32768933711275, Int.negSucc 5281377768677,
    Int.ofNat 7456719600242, Int.negSucc 3394322917510, Int.ofNat 1670269338161, Int.negSucc 1258813826791, Int.ofNat 826923368594, Int.negSucc 516004901038, Int.negSucc 173171559363, Int.ofNat 242876248069,
    Int.negSucc 469111983698, Int.ofNat 221030037505, Int.ofNat 314595820974, Int.ofNat 47041616442, Int.ofNat 490000816507, Int.ofNat 439217803666, Int.negSucc 310444188685, Int.negSucc 723629443889,
    Int.negSucc 430879608537, Int.ofNat 128974393506, Int.ofNat 411015852541, Int.ofNat 270244418833, Int.negSucc 17605723184, Int.negSucc 158155242734, Int.negSucc 116246950331, Int.negSucc 20279090393,
    Int.ofNat 31573435389, Int.ofNat 31736970276, Int.ofNat 14700080709, Int.ofNat 2423090880, Int.negSucc 2557180676, Int.negSucc 2761482642, Int.negSucc 1548767005, Int.negSucc 759489925,
    Int.negSucc 279451117, Int.negSucc 83914168, Int.negSucc 31565570, Int.negSucc 3743958, Int.negSucc 2753918, Int.ofNat 106335, Int.negSucc 191634, Int.ofNat 27002,
    Int.negSucc 11123, Int.ofNat 1727, Int.negSucc 5941, Int.ofNat 10875, Int.negSucc 3308, Int.negSucc 30432, Int.ofNat 84532, Int.negSucc 110125
]
]

private def cd_LHA_l3a_c4_fst_p5 : List (List Int) := [
  [
    Int.ofNat 11745638301967, Int.negSucc 382946893322195, Int.negSucc 166661688343091, Int.ofNat 350492208472263, Int.ofNat 4150873136512, Int.negSucc 112272103482529, Int.ofNat 32181763698160, Int.ofNat 11985870268845,
    Int.negSucc 10923102711870, Int.ofNat 3490865049323, Int.negSucc 239710795286, Int.negSucc 563984100342, Int.ofNat 571921237419, Int.negSucc 245235863274, Int.negSucc 172268710399, Int.ofNat 595896804759,
    Int.negSucc 470323129115, Int.ofNat 276833091588, Int.ofNat 314336283436, Int.negSucc 761365030443, Int.negSucc 111353030327, Int.ofNat 289757044251, Int.negSucc 352656737953, Int.negSucc 841692618,
    Int.ofNat 781605883628, Int.ofNat 387147785486, Int.negSucc 497286979517, Int.negSucc 597187529802, Int.negSucc 77962495975, Int.ofNat 270279180421, Int.ofNat 226335464225, Int.ofNat 49608626285,
    Int.negSucc 51373792106, Int.negSucc 59250684034, Int.negSucc 28353812857, Int.negSucc 3374941409, Int.ofNat 4207646588, Int.ofNat 4441313247, Int.ofNat 2885744956, Int.ofNat 1116246084,
    Int.ofNat 458168185, Int.ofNat 157416975, Int.ofNat 23673020, Int.ofNat 19356798, Int.negSucc 2009826, Int.ofNat 2041310, Int.negSucc 426134, Int.ofNat 160420,
    Int.negSucc 33908, Int.ofNat 9523, Int.negSucc 4115, Int.negSucc 1199, Int.ofNat 10868, Int.negSucc 13256, Int.negSucc 29890, Int.ofNat 81711
],
  [
    Int.ofNat 1850398195280, Int.negSucc 196002806866145, Int.negSucc 94380443556166, Int.ofNat 183019792540292, Int.ofNat 9116161503188, Int.negSucc 64103499409302, Int.ofNat 19458009349459, Int.ofNat 4644787046243,
    Int.negSucc 4545636061418, Int.ofNat 1323623716691, Int.negSucc 412630928703, Int.ofNat 633809552301, Int.negSucc 951837093546, Int.ofNat 909281821897, Int.negSucc 615115925449, Int.negSucc 89423480179,
    Int.ofNat 520254116249, Int.negSucc 603764923872, Int.ofNat 413665209410, Int.ofNat 580862688690, Int.negSucc 492098747468, Int.negSucc 10947072181, Int.ofNat 347422610183, Int.negSucc 521941919066,
    Int.negSucc 671575535674, Int.ofNat 246228370375, Int.ofNat 705368186221, Int.ofNat 281053889127, Int.negSucc 213487945084, Int.negSucc 280645574715, Int.negSucc 103857589962, Int.ofNat 32006949060,
    Int.ofNat 60649439025, Int.ofNat 36634098300, Int.ofNat 8740835881, Int.negSucc 3613720975, Int.negSucc 4192568455, Int.negSucc 2762219950, Int.negSucc 1399889713, Int.negSucc 388229881,
    Int.negSucc 165923262, Int.negSucc 45001601, Int.ofNat 1036831, Int.negSucc 8733280, Int.ofNat 2901097, Int.negSucc 1325733, Int.ofNat 409963, Int.negSucc 121758,
    Int.ofNat 33005, Int.negSucc 9041, Int.ofNat 13975, Int.negSucc 33466, Int.ofNat 38691, Int.negSucc 16327, Int.ofNat 12646, Int.negSucc 45288
],
  [
    Int.negSucc 17966213885038, Int.ofNat 225622454074474, Int.ofNat 99674475105920, Int.negSucc 201059371572957, Int.ofNat 1324986303989, Int.ofNat 57489954443257, Int.negSucc 13861350689599, Int.negSucc 8134798306028,
    Int.ofNat 5610720760936, Int.negSucc 636695354967, Int.negSucc 1197766649358, Int.ofNat 1231896811432, Int.negSucc 503651500382, Int.negSucc 149800165424, Int.ofNat 875701640175, Int.negSucc 794949206207,
    Int.ofNat 360645682857, Int.ofNat 87841976694, Int.negSucc 955954895655, Int.ofNat 250993231086, Int.ofNat 266912487610, Int.negSucc 572756117045, Int.ofNat 338654274565, Int.ofNat 1134610723158,
    Int.ofNat 149495986066, Int.negSucc 904818491371, Int.negSucc 661634171183, Int.ofNat 107730253181, Int.ofNat 405847053615, Int.ofNat 228515396192, Int.ofNat 540090750, Int.negSucc 82608321299,
    Int.negSucc 63213112219, Int.negSucc 21115797890, Int.ofNat 2389084915, Int.ofNat 6122350465, Int.ofNat 4489298349, Int.ofNat 2423872972, Int.ofNat 740680187, Int.ofNat 289710919,
    Int.ofNat 85770994, Int.ofNat 280464, Int.ofNat 13664470, Int.negSucc 4144481, Int.ofNat 1873549, Int.negSucc 567800, Int.ofNat 169112, Int.negSucc 46821,
    Int.ofNat 5046, Int.ofNat 1027, Int.negSucc 16910, Int.ofNat 53119, Int.negSucc 64927, Int.ofNat 29863, Int.negSucc 14135, Int.ofNat 74865
],
  [
    Int.ofNat 5482032614570, Int.ofNat 229360862435766, Int.ofNat 110581601469384, Int.negSucc 216554858079848, Int.negSucc 15300726129792, Int.ofNat 81282143917500, Int.negSucc 25456779001020, Int.negSucc 5654218418015,
    Int.ofNat 6665015621562, Int.negSucc 3058991103494, Int.ofNat 1631786358205, Int.negSucc 1264137496114, Int.ofNat 873088745875, Int.negSucc 426125786356, Int.negSucc 137470770320, Int.ofNat 437400698315,
    Int.negSucc 402588137657, Int.ofNat 235845795888, Int.ofNat 277925570492, Int.negSucc 283797112862, Int.ofNat 121898449978, Int.ofNat 249820850304, Int.negSucc 369444711472, Int.negSucc 525740585638,
    Int.ofNat 21712073135, Int.ofNat 458276363975, Int.ofNat 361341118809, Int.ofNat 10314134866, Int.negSucc 203274631676, Int.negSucc 183170734923, Int.negSucc 60814548309, Int.ofNat 30807984442,
    Int.ofNat 53228665724, Int.ofNat 33273009924, Int.ofNat 9793840405, Int.negSucc 1487517097, Int.negSucc 4426178376, Int.negSucc 3491849259, Int.negSucc 1722813261, Int.negSucc 786150222,
    Int.negSucc 283824800, Int.negSucc 78035986, Int.negSucc 31329178, Int.negSucc 2931634, Int.negSucc 2699770, Int.ofNat 142032, Int.negSucc 186663, Int.ofNat 27467,
    Int.negSucc 5366, Int.negSucc 1601, Int.ofNat 14417, Int.negSucc 37882, Int.ofNat 31898, Int.ofNat 12723, Int.negSucc 11573, Int.negSucc 80952
],
  [
    Int.ofNat 8726309257583, Int.negSucc 219239689030316, Int.negSucc 104319175600447, Int.ofNat 198360636672536, Int.ofNat 9027312324845, Int.negSucc 65503140968380, Int.ofNat 16768514621025, Int.ofNat 7980022300526,
    Int.negSucc 6517398268299, Int.ofNat 1970406029679, Int.negSucc 132371749129, Int.negSucc 259438613166, Int.ofNat 164311981804, Int.negSucc 53902233559, Int.negSucc 243452318408, Int.ofNat 221433602874,
    Int.negSucc 241754327775, Int.ofNat 51584061811, Int.ofNat 296236716423, Int.negSucc 132319820136, Int.ofNat 94850922299, Int.ofNat 305110719668, Int.negSucc 118648377833, Int.negSucc 247719251421,
    Int.ofNat 36637887448, Int.ofNat 70102900332, Int.negSucc 118262221497, Int.negSucc 127046239690, Int.ofNat 31723243821, Int.ofNat 118408705248, Int.ofNat 75418391450, Int.ofNat 2101752878,
    Int.negSucc 31814784656, Int.negSucc 28126145495, Int.negSucc 11516073932, Int.negSucc 92891543, Int.ofNat 2809167004, Int.ofNat 2481021103, Int.ofNat 1503031568, Int.ofNat 577920356,
    Int.ofNat 233016232, Int.ofNat 78025114, Int.ofNat 12887261, Int.ofNat 9189622, Int.negSucc 790276, Int.ofNat 944737, Int.negSucc 186813, Int.ofNat 73180,
    Int.negSucc 18040, Int.ofNat 6142, Int.negSucc 12978, Int.ofNat 24426, Int.negSucc 8898, Int.negSucc 39258, Int.ofNat 48575, Int.ofNat 17526
],
  [
    Int.negSucc 5060939986432, Int.negSucc 154154993162853, Int.negSucc 62407704719579, Int.ofNat 148576936921676, Int.ofNat 303062302102, Int.negSucc 51959864740892, Int.ofNat 19090346479778, Int.ofNat 2016763940714,
    Int.negSucc 3681559972812, Int.ofNat 1687395953569, Int.negSucc 850949441362, Int.ofNat 715880184413, Int.negSucc 525393643098, Int.ofNat 411738417620, Int.ofNat 43063138026, Int.negSucc 78116947592,
    Int.ofNat 350414936734, Int.negSucc 187882155090, Int.negSucc 144728201336, Int.negSucc 58228752868, Int.negSucc 457917700261, Int.negSucc 323432209103, Int.ofNat 186407834328, Int.ofNat 382820215932,
    Int.ofNat 288839334109, Int.ofNat 93834134272, Int.negSucc 105087862255, Int.negSucc 177899613698, Int.negSucc 98099029728, Int.ofNat 12713248130, Int.ofNat 53944154767, Int.ofNat 33995266272,
    Int.ofNat 5699096116, Int.negSucc 6068795324, Int.negSucc 6341287219, Int.negSucc 3183763357, Int.negSucc 438031698, Int.ofNat 345304979, Int.ofNat 293538109, Int.ofNat 227353660,
    Int.ofNat 80159796, Int.ofNat 26582444, Int.ofNat 13688053, Int.negSucc 213814, Int.ofNat 1825513, Int.negSucc 333174, Int.ofNat 172039, Int.negSucc 38253,
    Int.ofNat 14291, Int.negSucc 4128, Int.ofNat 14396, Int.negSucc 32059, Int.ofNat 21881, Int.ofNat 34219, Int.negSucc 82626, Int.ofNat 55719
],
  [
    Int.ofNat 76938537855, Int.ofNat 245240040109628, Int.ofNat 97014904775450, Int.negSucc 230697087291209, Int.ofNat 3143669425621, Int.ofNat 75139842829911, Int.negSucc 25581406119955, Int.negSucc 5189538745529,
    Int.ofNat 6444019600412, Int.negSucc 2496962296739, Int.ofNat 649695130455, Int.negSucc 157501395905, Int.negSucc 72863050078, Int.negSucc 35643436531, Int.negSucc 112354801381, Int.negSucc 276348320153,
    Int.ofNat 23087684249, Int.negSucc 113580867139, Int.ofNat 85312537208, Int.ofNat 604709798458, Int.ofNat 410924340772, Int.ofNat 189477804166, Int.ofNat 104663143058, Int.negSucc 472903689732,
    Int.negSucc 849048096281, Int.negSucc 293892943121, Int.ofNat 455685012327, Int.ofNat 533434602239, Int.ofNat 125487379983, Int.negSucc 172595247596, Int.negSucc 175633118271, Int.negSucc 57120839565,
    Int.ofNat 22164496657, Int.ofNat 36176065144, Int.ofNat 19985921872, Int.ofNat 4371727860, Int.negSucc 1628398330, Int.negSucc 2406169098, Int.negSucc 1637885458, Int.negSucc 698698426,
    Int.negSucc 280941319, Int.negSucc 95871849, Int.negSucc 19611686, Int.negSucc 9957315, Int.ofNat 92254, Int.negSucc 891855, Int.ofNat 135410, Int.negSucc 64204,
    Int.ofNat 8428, Int.negSucc 1597, Int.negSucc 13413, Int.ofNat 34827, Int.negSucc 25031, Int.negSucc 39585, Int.ofNat 111762, Int.negSucc 95378
],
  [
    Int.negSucc 4465931739243, Int.negSucc 35384458198345, Int.negSucc 1601067261132, Int.ofNat 36617632697035, Int.negSucc 8390307731855, Int.negSucc 10457808358216, Int.ofNat 6341343332310, Int.negSucc 489465569080,
    Int.negSucc 1089579718792, Int.ofNat 890200466180, Int.negSucc 412333046960, Int.ofNat 4741862229, Int.ofNat 415770629601, Int.negSucc 397952206609, Int.ofNat 510078005171, Int.ofNat 135178753171,
    Int.negSucc 174974679298, Int.ofNat 367895084987, Int.negSucc 413943222994, Int.negSucc 693707575145, Int.negSucc 87510831032, Int.negSucc 262500901643, Int.negSucc 185949501667, Int.ofNat 777177322986,
    Int.ofNat 987209336396, Int.ofNat 12772515839, Int.negSucc 727927807753, Int.negSucc 513830263826, Int.ofNat 34348228690, Int.ofNat 264937312488, Int.ofNat 171251305488, Int.ofNat 21443898201,
    Int.negSucc 45469179375, Int.negSucc 41901391399, Int.negSucc 17224220422, Int.negSucc 1134639043, Int.ofNat 3107941769, Int.ofNat 2916632953, Int.ofNat 1709345838, Int.ofNat 642352335,
    Int.ofNat 259653835, Int.ofNat 80629372, Int.ofNat 13714848, Int.ofNat 9623610, Int.negSucc 1073059, Int.ofNat 1070097, Int.negSucc 242314, Int.ofNat 87615,
    Int.negSucc 17811, Int.ofNat 4317, Int.ofNat 4999, Int.negSucc 11505, Int.negSucc 2931, Int.ofNat 49605, Int.negSucc 105000, Int.ofNat 99987
]
]

private def cd_LHA_l3a_c4_fst_p6 : List (List Int) := [
  [
    Int.ofNat 8280268665326, Int.negSucc 114401464780333, Int.negSucc 56126486035904, Int.ofNat 102345170249548, Int.ofNat 3715691733353, Int.negSucc 31717549643778, Int.ofNat 7457777734124, Int.ofNat 4058395294672,
    Int.negSucc 2668561808678, Int.ofNat 228096499786, Int.ofNat 484820445615, Int.negSucc 314603017652, Int.negSucc 156372768412, Int.ofNat 387520726596, Int.negSucc 617662296215, Int.ofNat 236595828641,
    Int.ofNat 43319668428, Int.negSucc 283175941091, Int.ofNat 571484365290, Int.ofNat 244416730091, Int.negSucc 196411539567, Int.ofNat 280994514485, Int.ofNat 9723434949, Int.negSucc 771383749043,
    Int.negSucc 499887180051, Int.ofNat 398318229732, Int.ofNat 632606064802, Int.ofNat 176934199008, Int.negSucc 216716593553, Int.negSucc 233914634356, Int.negSucc 76534074304, Int.ofNat 32947061555,
    Int.ofNat 52693829214, Int.ofNat 29758200230, Int.ofNat 6503910274, Int.negSucc 2866743406, Int.negSucc 3700536143, Int.negSucc 2505878803, Int.negSucc 1158445023, Int.negSucc 407725218,
    Int.negSucc 154903017, Int.negSucc 36678569, Int.negSucc 9395246, Int.negSucc 3564216, Int.ofNat 301813, Int.negSucc 436004, Int.ofNat 108044, Int.negSucc 38528,
    Int.ofNat 11603, Int.negSucc 3984, Int.ofNat 8806, Int.negSucc 25814, Int.ofNat 35142, Int.negSucc 28080, Int.ofNat 36742, Int.negSucc 68661
],
  [
    Int.negSucc 3899562595410, Int.ofNat 87511700522132, Int.ofNat 30663079049925, Int.negSucc 81168932910485, Int.ofNat 6355306599499, Int.ofNat 22292305301328, Int.negSucc 7757302107694, Int.negSucc 1684277491701,
    Int.ofNat 1731876645039, Int.negSucc 225935363909, Int.negSucc 383424134674, Int.ofNat 370297156376, Int.negSucc 153822405636, Int.negSucc 136611333335, Int.ofNat 259575906045, Int.negSucc 360184920197,
    Int.ofNat 37637724672, Int.ofNat 42186053319, Int.negSucc 274455266351, Int.ofNat 259973023927, Int.ofNat 343442947486, Int.negSucc 38177329446, Int.ofNat 127580115643, Int.ofNat 242486919383,
    Int.negSucc 210183627589, Int.negSucc 507819471532, Int.negSucc 223848486488, Int.ofNat 176052921827, Int.ofNat 261599995209, Int.ofNat 113725681472, Int.negSucc 22798697990, Int.negSucc 60234010146,
    Int.negSucc 40096413727, Int.negSucc 12328797165, Int.ofNat 2278953386, Int.ofNat 4581672836, Int.ofNat 3115855159, Int.ofNat 1635025084, Int.ofNat 571245222, Int.ofNat 192248647,
    Int.ofNat 63347889, Int.ofNat 6793537, Int.ofNat 5936419, Int.negSucc 589141, Int.ofNat 426974, Int.negSucc 67167, Int.ofNat 21009, Int.negSucc 4222,
    Int.negSucc 4884, Int.ofNat 3382, Int.negSucc 20280, Int.ofNat 52029, Int.negSucc 45853, Int.negSucc 21078, Int.ofNat 60593, Int.ofNat 10218
],
  [
    Int.negSucc 3874888608971, Int.negSucc 2875202444630, Int.ofNat 14885546199925, Int.ofNat 7299912517925, Int.negSucc 12165381854024, Int.ofNat 1073472654011, Int.ofNat 3606338155564, Int.negSucc 2203580374550,
    Int.ofNat 574740128796, Int.negSucc 20499359005, Int.ofNat 1855397181, Int.negSucc 53275140565, Int.ofNat 184446989744, Int.negSucc 41809281045, Int.ofNat 192513178793, Int.ofNat 206495268906,
    Int.ofNat 26592508557, Int.ofNat 115754488376, Int.negSucc 167411434375, Int.negSucc 475963285295, Int.negSucc 363651118664, Int.negSucc 271256053613, Int.negSucc 108309219397, Int.ofNat 380082333095,
    Int.ofNat 657933282309, Int.ofNat 324539874470, Int.negSucc 184111864828, Int.negSucc 345069810935, Int.negSucc 180209100769, Int.ofNat 11531080538, Int.ofNat 76945979988, Int.ofNat 53799415649,
    Int.ofNat 17309736307, Int.negSucc 2146800661, Int.negSucc 6208367377, Int.negSucc 3936758649, Int.negSucc 1699757971, Int.negSucc 590409818, Int.negSucc 99543619, Int.negSucc 14543832,
    Int.ofNat 2530375, Int.ofNat 7162690, Int.negSucc 736214, Int.ofNat 1444208, Int.negSucc 290444, Int.ofNat 158072, Int.negSucc 39765, Int.ofNat 12562,
    Int.ofNat 3305, Int.negSucc 3065, Int.ofNat 22990, Int.negSucc 54080, Int.ofNat 35073, Int.ofNat 59295, Int.negSucc 122973, Int.ofNat 43093
],
  [
    Int.ofNat 7882136863063, Int.negSucc 42081406038020, Int.negSucc 33635746285212, Int.ofNat 32747529401333, Int.ofNat 10747971828816, Int.negSucc 11817183262122, Int.negSucc 931457302580, Int.ofNat 3728420644691,
    Int.negSucc 1594005075898, Int.ofNat 53910655121, Int.ofNat 323648184084, Int.negSucc 255639644244, Int.negSucc 57287200560, Int.ofNat 85203448701, Int.negSucc 401221001982, Int.negSucc 3877695758,
    Int.negSucc 103366487732, Int.negSucc 139283110473, Int.ofNat 394289057777, Int.ofNat 401857491612, Int.ofNat 271929423679, Int.ofNat 391471132276, Int.ofNat 23453671765, Int.negSucc 649807124846,
    Int.negSucc 676504172738, Int.negSucc 77337708477, Int.ofNat 361721415942, Int.ofNat 312903280862, Int.ofNat 63469402139, Int.negSucc 80270706485, Int.negSucc 79610083223, Int.negSucc 30008247068,
    Int.ofNat 2380248484, Int.ofNat 9668179498, Int.ofNat 6156730010, Int.ofNat 2168896913, Int.ofNat 245827133, Int.negSucc 250038299, Int.negSucc 206856827, Int.negSucc 103417072,
    Int.negSucc 41578834, Int.negSucc 12456254, Int.negSucc 3799298, Int.negSucc 945574, Int.negSucc 156425, Int.negSucc 69688, Int.ofNat 7186, Int.negSucc 4986,
    Int.negSucc 3208, Int.ofNat 2237, Int.negSucc 16727, Int.ofNat 36240, Int.negSucc 15889, Int.negSucc 62278, Int.ofNat 118751, Int.negSucc 62581
],
  [
    Int.negSucc 6634700156120, Int.ofNat 40545070589637, Int.ofNat 26079886244297, Int.negSucc 33057066739830, Int.negSucc 5340749496745, Int.ofNat 10138744248270, Int.negSucc 126601030537, Int.negSucc 2773306715286,
    Int.ofNat 1256846327126, Int.ofNat 26426858189, Int.negSucc 380442970054, Int.ofNat 320912962232, Int.negSucc 40439663396, Int.negSucc 65611878630, Int.ofNat 340204374879, Int.negSucc 101273457241,
    Int.ofNat 102718423444, Int.ofNat 91189587720, Int.negSucc 346622937214, Int.negSucc 199948660599, Int.negSucc 117832126207, Int.negSucc 292183988537, Int.ofNat 32160810078, Int.ofNat 524384144977,
    Int.ofNat 411918859636, Int.negSucc 81582729764, Int.negSucc 309659441180, Int.negSucc 172288415472, Int.ofNat 23075204076, Int.ofNat 85908041029, Int.ofNat 50636113665, Int.ofNat 5742795185,
    Int.negSucc 12323021370, Int.negSucc 10333365336, Int.negSucc 3944436388, Int.negSucc 402863030, Int.ofNat 672850370, Int.ofNat 648417229, Int.ofNat 320121912, Int.ofNat 139413360,
    Int.ofNat 51429525, Int.ofNat 12260804, Int.ofNat 5156971, Int.ofNat 481543, Int.ofNat 346373, Int.ofNat 7659, Int.ofNat 12410, Int.negSucc 279,
    Int.ofNat 1726, Int.negSucc 823, Int.ofNat 6495, Int.negSucc 11918, Int.negSucc 562, Int.ofNat 37837, Int.negSucc 67833, Int.ofNat 48341
],
  [
    Int.ofNat 2938206025313, Int.negSucc 19790975046484, Int.negSucc 9719871050144, Int.ofNat 16807966408219, Int.ofNat 124557192462, Int.negSucc 4229039861991, Int.ofNat 497065701208, Int.ofNat 956300609073,
    Int.negSucc 450318062595, Int.negSucc 83100356649, Int.ofNat 242554412095, Int.negSucc 202166637035, Int.ofNat 58598513513, Int.ofNat 39127541367, Int.negSucc 162909199330, Int.ofNat 106113882102,
    Int.negSucc 46231031855, Int.negSucc 35008057638, Int.ofNat 169898814388, Int.ofNat 17980053368, Int.negSucc 21525911273, Int.ofNat 106909743731, Int.negSucc 40339246449, Int.negSucc 232356961406,
    Int.negSucc 104310242316, Int.ofNat 130281346669, Int.ofNat 159179665462, Int.ofNat 30459895370, Int.negSucc 61341755624, Int.negSucc 57481428512, Int.negSucc 16455964487, Int.ofNat 9716426353,
    Int.ofNat 13563449109, Int.ofNat 7241436388, Int.ofNat 1434569384, Int.negSucc 732594008, Int.negSucc 969834449, Int.negSucc 660951367, Int.negSucc 289357016, Int.negSucc 114740292,
    Int.negSucc 41247370, Int.negSucc 9060587, Int.negSucc 3887932, Int.negSucc 335078, Int.negSucc 242431, Int.negSucc 8528, Int.negSucc 8206, Int.negSucc 158,
    Int.ofNat 583, Int.negSucc 511, Int.ofNat 2097, Int.negSucc 6842, Int.ofNat 9537, Int.negSucc 8040, Int.ofNat 10990, Int.negSucc 20863
],
  [
    Int.ofNat 258327869286, Int.ofNat 701776727313, Int.negSucc 2996814618117, Int.negSucc 1392784607441, Int.ofNat 2769595892730, Int.negSucc 621907678998, Int.negSucc 536802604657, Int.ofNat 435395665555,
    Int.negSucc 184917019171, Int.ofNat 92284115038, Int.negSucc 73908706290, Int.ofNat 51195905583, Int.negSucc 32925189030, Int.negSucc 22003876243, Int.ofNat 10141165638, Int.negSucc 65369992453,
    Int.negSucc 11239230053, Int.negSucc 551094323, Int.negSucc 11692438654, Int.ofNat 79057300797, Int.ofNat 96751440066, Int.ofNat 37876163010, Int.ofNat 24015242237, Int.negSucc 9954132959,
    Int.negSucc 93411832554, Int.negSucc 110534001690, Int.negSucc 28186310257, Int.ofNat 53081190148, Int.ofNat 62435835393, Int.ofNat 25597864057, Int.negSucc 6043171075, Int.negSucc 14898331037,
    Int.negSucc 10354143677, Int.negSucc 3677489119, Int.ofNat 210837885, Int.ofNat 1122448413, Int.ofNat 859017053, Int.ofNat 488075021, Int.ofNat 201627653, Int.ofNat 70872448,
    Int.ofNat 25411305, Int.ofNat 5507813, Int.ofNat 1904989, Int.ofNat 356396, Int.ofNat 49904, Int.ofNat 34282, Int.negSucc 4573, Int.ofNat 2775,
    Int.negSucc 2264, Int.ofNat 1239, Int.negSucc 6341, Int.ofNat 15251, Int.negSucc 11474, Int.negSucc 11495, Int.ofNat 24549, Int.negSucc 1085
],
  [
    Int.negSucc 1779108711210, Int.ofNat 8928220211515, Int.ofNat 8352351647907, Int.negSucc 6605994478537, Int.negSucc 3356092607837, Int.ofNat 2803466780716, Int.ofNat 414706858817, Int.negSucc 1004129073580,
    Int.ofNat 451443268428, Int.negSucc 73564338166, Int.negSucc 31697787023, Int.ofNat 43018520529, Int.ofNat 3575827694, Int.ofNat 13332114756, Int.ofNat 64715560190, Int.ofNat 24249874831,
    Int.ofNat 40711394627, Int.ofNat 13478047464, Int.negSucc 67890814417, Int.negSucc 98268594337, Int.negSucc 108440121792, Int.negSucc 99047471398, Int.negSucc 6000564584, Int.ofNat 123002334040,
    Int.ofNat 157334612577, Int.ofNat 69369883557, Int.negSucc 38540912374, Int.negSucc 75368202404, Int.negSucc 46067027237, Int.negSucc 5082975432, Int.ofNat 14043422831, Int.ofNat 13200861143,
    Int.ofNat 6322811293, Int.ofNat 1271622144, Int.negSucc 818646609, Int.negSucc 1002396422, Int.negSucc 595814696, Int.negSucc 293197118, Int.negSucc 117901492, Int.negSucc 34763094,
    Int.negSucc 12747750, Int.negSucc 2937993, Int.negSucc 453551, Int.negSucc 375834, Int.ofNat 82006, Int.negSucc 51163, Int.ofNat 13244, Int.negSucc 4472,
    Int.ofNat 2736, Int.negSucc 1323, Int.ofNat 6699, Int.negSucc 15196, Int.ofNat 9326, Int.ofNat 17734, Int.negSucc 34787, Int.ofNat 11029
]
]

def cd_LHA_l3a_c4_fst_M : List (List Int) := cd_LHA_l3a_c4_fst_p0 ++ cd_LHA_l3a_c4_fst_p1 ++ cd_LHA_l3a_c4_fst_p2 ++ cd_LHA_l3a_c4_fst_p3 ++ cd_LHA_l3a_c4_fst_p4 ++ cd_LHA_l3a_c4_fst_p5 ++ cd_LHA_l3a_c4_fst_p6
def cd_LHA_l3a_c4_fst : List (List Int) × Nat := (cd_LHA_l3a_c4_fst_M, 329548757728868)

private def cd_LHA_l3a_c4_snd_p0 : List (List Int) := [
  [
    Int.negSucc 1178675914883, Int.ofNat 2192412594909, Int.negSucc 1756058370881, Int.ofNat 1193562569437, Int.negSucc 665963271195, Int.ofNat 281678193820, Int.negSucc 67522070802, Int.negSucc 14199545842,
    Int.ofNat 24585422385, Int.negSucc 12828638893, Int.ofNat 2954391481, Int.ofNat 465533074, Int.negSucc 509395872, Int.ofNat 66503951, Int.ofNat 41829387, Int.negSucc 1332241,
    Int.negSucc 10005504, Int.negSucc 1775216, Int.ofNat 3160326, Int.ofNat 941715, Int.negSucc 877846, Int.negSucc 290892, Int.ofNat 30875, Int.ofNat 138154,
    Int.ofNat 93122, Int.negSucc 90103, Int.negSucc 35403, Int.ofNat 40656, Int.ofNat 3053, Int.negSucc 11746, Int.ofNat 1956, Int.ofNat 2134,
    Int.negSucc 932, Int.negSucc 187, Int.ofNat 220, Int.negSucc 18, Int.negSucc 33, Int.ofNat 9, Int.ofNat 3, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20190574411835, Int.negSucc 37261863611149, Int.ofNat 29118462061542, Int.negSucc 18905966013532, Int.ofNat 9743093810208, Int.negSucc 3507392703306, Int.ofNat 398429050609, Int.ofNat 525411351043,
    Int.negSucc 449128556297, Int.ofNat 179851860749, Int.negSucc 24776588949, Int.negSucc 12870264557, Int.ofNat 7004408741, Int.negSucc 374984688, Int.negSucc 487648796, Int.negSucc 62392582,
    Int.ofNat 82804031, Int.ofNat 40964606, Int.negSucc 19902612, Int.negSucc 16725195, Int.ofNat 3671882, Int.ofNat 6864162, Int.ofNat 268774, Int.negSucc 2948583,
    Int.negSucc 615285, Int.ofNat 1270209, Int.ofNat 259658, Int.negSucc 485177, Int.negSucc 47808, Int.ofNat 150150, Int.negSucc 4603, Int.negSucc 36001,
    Int.ofNat 5811, Int.ofNat 6460, Int.negSucc 1987, Int.negSucc 809, Int.ofNat 428, Int.ofNat 53, Int.negSucc 65, Int.ofNat 3,
    Int.ofNat 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3089046591675, Int.ofNat 5733388797953, Int.negSucc 4561507183829, Int.ofNat 3062916571589, Int.negSucc 1674900852861, Int.ofNat 682460255602, Int.negSucc 144878778237, Int.negSucc 49153071331,
    Int.ofNat 65616850683, Int.negSucc 31932689400, Int.ofNat 6649820692, Int.ofNat 1427197949, Int.negSucc 1262173293, Int.ofNat 141957714, Int.ofNat 99940675, Int.ofNat 113838,
    Int.negSucc 22474261, Int.negSucc 5098749, Int.ofNat 6834322, Int.ofNat 2492849, Int.negSucc 1819249, Int.negSucc 842231, Int.ofNat 46694, Int.ofNat 387081,
    Int.ofNat 202782, Int.negSucc 224788, Int.negSucc 78154, Int.ofNat 97684, Int.ofNat 7817, Int.negSucc 28642, Int.ofNat 3904, Int.ofNat 5574,
    Int.negSucc 2014, Int.negSucc 629, Int.ofNat 502, Int.ofNat 0, Int.negSucc 81, Int.ofNat 16, Int.ofNat 8, Int.negSucc 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26032314396159, Int.negSucc 48037235756654, Int.ofNat 37524949600366, Int.negSucc 24346664073559, Int.ofNat 12530306012659, Int.negSucc 4497045005305, Int.ofNat 499236249872, Int.ofNat 682816068376,
    Int.negSucc 579610262352, Int.ofNat 231126786782, Int.negSucc 31451667906, Int.negSucc 16687736408, Int.ofNat 8998135935, Int.negSucc 468860913, Int.negSucc 624367428, Int.negSucc 82089529,
    Int.ofNat 105078891, Int.ofNat 53043059, Int.negSucc 25016348, Int.negSucc 21571928, Int.ofNat 4510098, Int.ofNat 8857843, Int.ofNat 386127, Int.negSucc 3794570,
    Int.negSucc 793074, Int.ofNat 1626541, Int.ofNat 335977, Int.negSucc 620291, Int.negSucc 63837, Int.ofNat 192445, Int.negSucc 4868, Int.negSucc 46391,
    Int.ofNat 7203, Int.ofNat 8391, Int.negSucc 2512, Int.negSucc 1065, Int.ofNat 547, Int.ofNat 73, Int.negSucc 84, Int.ofNat 3,
    Int.ofNat 9, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5215293317312, Int.ofNat 9651115932165, Int.negSucc 7607377819826, Int.ofNat 5020995796634, Int.negSucc 2665375565711, Int.ofNat 1023674223258, Int.negSucc 170642617474, Int.negSucc 110509899705,
    Int.ofNat 113511446412, Int.negSucc 50020422837, Int.ofNat 8707359600, Int.ofNat 2887072164, Int.negSucc 1963030448, Int.ofNat 165130316, Int.ofNat 146405381, Int.ofNat 8502302,
    Int.negSucc 29302582, Int.negSucc 9635291, Int.ofNat 8199086, Int.ofNat 4266397, Int.negSucc 1962537, Int.negSucc 1608291, Int.ofNat 2183, Int.ofNat 712505,
    Int.ofNat 245592, Int.negSucc 353735, Int.negSucc 97555, Int.ofNat 144547, Int.ofNat 12582, Int.negSucc 43423, Int.ofNat 3813, Int.ofNat 9363,
    Int.negSucc 2417, Int.negSucc 1380, Int.ofNat 674, Int.ofNat 109, Int.negSucc 123, Int.ofNat 5, Int.ofNat 15, Int.negSucc 3,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 36040478260573, Int.negSucc 66496967412341, Int.ofNat 51924424286608, Int.negSucc 33663507451543, Int.ofNat 17300808446065, Int.negSucc 6188895992060, Int.ofNat 669847408785, Int.ofNat 953263705779,
    Int.negSucc 803231066289, Int.ofNat 318861671726, Int.negSucc 42816156756, Int.negSucc 23241434894, Int.ofNat 12409069235, Int.negSucc 627577779, Int.negSucc 857964126, Int.negSucc 116071350,
    Int.ofNat 142996019, Int.ofNat 73767136, Int.negSucc 33683030, Int.negSucc 29877136, Int.ofNat 5914806, Int.ofNat 12276525, Int.ofNat 590476, Int.negSucc 5243949,
    Int.negSucc 1095965, Int.ofNat 2235656, Int.ofNat 466232, Int.negSucc 851033, Int.negSucc 91428, Int.ofNat 264734, Int.negSucc 5209, Int.negSucc 64186,
    Int.ofNat 9552, Int.ofNat 11709, Int.negSucc 3406, Int.negSucc 1507, Int.ofNat 751, Int.ofNat 108, Int.negSucc 116, Int.ofNat 3,
    Int.ofNat 12, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 8355077523742, Int.ofNat 15432709867950, Int.negSucc 12093255625772, Int.ofNat 7893424616544, Int.negSucc 4107417253045, Int.ofNat 1511255716356, Int.negSucc 199319660054, Int.negSucc 204600105496,
    Int.ofNat 184581897215, Int.negSucc 76237278212, Int.ofNat 11426665453, Int.ofNat 5103258230, Int.negSucc 2976704688, Int.ofNat 189914222, Int.ofNat 212192724, Int.ofNat 21937307,
    Int.negSucc 38288480, Int.negSucc 16458287, Int.ofNat 9788624, Int.ofNat 6894149, Int.negSucc 2036433, Int.negSucc 2770234, Int.negSucc 65940, Int.ofNat 1204771,
    Int.ofNat 291290, Int.negSucc 542137, Int.negSucc 119681, Int.ofNat 211379, Int.ofNat 18919, Int.negSucc 64642, Int.ofNat 3466, Int.ofNat 14951,
    Int.negSucc 2914, Int.negSucc 2528, Int.ofNat 911, Int.ofNat 284, Int.negSucc 184, Int.negSucc 12, Int.ofNat 26, Int.negSucc 2,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 45195234054706, Int.negSucc 83380193009150, Int.ofNat 65088103126200, Int.negSucc 42173199473746, Int.ofNat 21650798316526, Int.negSucc 7725614778102, Int.ofNat 819656882377, Int.ofNat 1202977946462,
    Int.negSucc 1008014723630, Int.ofNat 398786245447, Int.negSucc 52998403163, Int.negSucc 29276746222, Int.ofNat 15514951096, Int.negSucc 766447862, Int.negSucc 1069754159, Int.negSucc 147862330,
    Int.ofNat 176949402, Int.ofNat 92816569, Int.negSucc 41329066, Int.negSucc 37479263, Int.ofNat 7106145, Int.ofNat 15413227, Int.ofNat 787025, Int.negSucc 6570048,
    Int.negSucc 1367763, Int.ofNat 2788862, Int.ofNat 583817, Int.negSucc 1059918, Int.negSucc 117028, Int.ofNat 330353, Int.negSucc 5189, Int.negSucc 80445,
    Int.ofNat 11599, Int.ofNat 14769, Int.negSucc 4207, Int.negSucc 1920, Int.ofNat 936, Int.ofNat 141, Int.negSucc 146, Int.ofNat 3,
    Int.ofNat 16, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_LHA_l3a_c4_snd_p1 : List (List Int) := [
  [
    Int.negSucc 11342443697775, Int.ofNat 20925503944751, Int.negSucc 16334717967708, Int.ofNat 10583786436035, Int.negSucc 5433365464558, Int.ofNat 1938687853185, Int.negSucc 205615605260, Int.negSucc 301933033977,
    Int.ofNat 252976455136, Int.negSucc 100077053209, Int.ofNat 13299176710, Int.ofNat 7347244801, Int.negSucc 3893521965, Int.ofNat 192355294, Int.ofNat 268454441, Int.ofNat 37068616,
    Int.negSucc 44379642, Int.negSucc 23228613, Int.ofNat 10347184, Int.ofNat 9414021, Int.negSucc 1798173, Int.negSucc 3943743, Int.negSucc 136664, Int.ofNat 1698791,
    Int.ofNat 295970, Int.negSucc 716659, Int.negSucc 126323, Int.ofNat 269605, Int.ofNat 23440, Int.negSucc 83457, Int.ofNat 2642, Int.ofNat 20249,
    Int.negSucc 3161, Int.negSucc 3708, Int.ofNat 1096, Int.ofNat 480, Int.negSucc 240, Int.negSucc 35, Int.ofNat 37, Int.negSucc 1,
    Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 43559033484254, Int.negSucc 80354907391453, Int.ofNat 62709851850219, Int.negSucc 40611423529855, Int.ofNat 20829146756814, Int.negSucc 7415978528599, Int.ofNat 772748939384, Int.ofNat 1165842169926,
    Int.negSucc 972158874114, Int.ofNat 383442177517, Int.negSucc 50492242693, Int.negSucc 28328310234, Int.ofNat 14914138654, Int.negSucc 721305116, Int.negSucc 1025824168, Int.negSucc 144455932,
    Int.ofNat 168529611, Int.ofNat 89709589, Int.negSucc 39056129, Int.negSucc 36136717, Int.ofNat 6591414, Int.ofNat 14883468, Int.ofNat 783437, Int.negSucc 6334340,
    Int.negSucc 1302485, Int.ofNat 2677387, Int.ofNat 557844, Int.negSucc 1015626, Int.negSucc 113634, Int.ofNat 317011, Int.negSucc 4121, Int.negSucc 77484,
    Int.ofNat 10905, Int.ofNat 14304, Int.negSucc 4006, Int.negSucc 1876, Int.ofNat 898, Int.ofNat 141, Int.negSucc 141, Int.ofNat 3,
    Int.ofNat 15, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11761002497258, Int.ofNat 21675284793950, Int.negSucc 16864096284738, Int.ofNat 10856945544309, Int.negSucc 5506924065959, Int.ofNat 1909754556410, Int.negSucc 155393821497, Int.negSucc 334587016579,
    Int.ofNat 264444302978, Int.negSucc 100728204235, Int.ofNat 11821079770, Int.ofNat 7991326018, Int.negSucc 3905960169, Int.ofNat 141221080, Int.ofNat 260919120, Int.ofNat 44909924,
    Int.negSucc 39248579, Int.negSucc 24859582, Int.ofNat 8104696, Int.ofNat 9814255, Int.negSucc 1012062, Int.negSucc 4268857, Int.negSucc 165338, Int.ofNat 1827430,
    Int.ofNat 205425, Int.negSucc 728623, Int.negSucc 93533, Int.ofNat 264518, Int.ofNat 20802, Int.negSucc 82728, Int.ofNat 1239, Int.ofNat 20943,
    Int.negSucc 2633, Int.negSucc 4087, Int.ofNat 1020, Int.ofNat 582, Int.negSucc 241, Int.negSucc 52, Int.ofNat 40, Int.ofNat 1,
    Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 19842190966448, Int.negSucc 36596588445214, Int.ofNat 28542887246675, Int.negSucc 18462754448752, Int.ofNat 9448463542997, Int.negSucc 3346720430524, Int.ofNat 333916303365, Int.ofNat 537802059402,
    Int.negSucc 443510132347, Int.ofNat 173715563225, Int.negSucc 22384230075, Int.negSucc 13021031835, Int.ofNat 6752691103, Int.negSucc 310334531, Int.negSucc 461834221, Int.negSucc 67831087,
    Int.ofNat 74645530, Int.ofNat 41110616, Int.negSucc 16965935, Int.negSucc 16481589, Int.ofNat 2742297, Int.ofNat 6832988, Int.ofNat 357754, Int.negSucc 2901456,
    Int.negSucc 558800, Int.ofNat 1212503, Int.ofNat 241685, Int.negSucc 457041, Int.negSucc 50547, Int.ofNat 142987, Int.negSucc 1420, Int.negSucc 35233,
    Int.ofNat 4766, Int.ofNat 6583, Int.negSucc 1788, Int.negSucc 879, Int.ofNat 406, Int.ofNat 69, Int.negSucc 64, Int.ofNat 0,
    Int.ofNat 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6445467743419, Int.ofNat 11856288104369, Int.negSucc 9168211582872, Int.ofNat 5831750284628, Int.negSucc 2890131448108, Int.ofNat 945411756566, Int.negSucc 26933411333, Int.negSucc 205033349216,
    Int.ofNat 147073014927, Int.negSucc 52139089002, Int.ofNat 4495547401, Int.ofNat 4755072128, Int.negSucc 2008427795, Int.ofNat 18753030, Int.ofNat 125430388, Int.ofNat 31122079,
    Int.negSucc 14684027, Int.negSucc 14389681, Int.ofNat 1790927, Int.ofNat 5436121, Int.ofNat 296109, Int.negSucc 2536590, Int.negSucc 95772, Int.ofNat 1077023,
    Int.negSucc 2639, Int.negSucc 387154, Int.negSucc 8268, Int.ofNat 130137, Int.ofNat 6376, Int.negSucc 41495, Int.negSucc 502, Int.ofNat 11411,
    Int.negSucc 853, Int.negSucc 2479, Int.ofNat 451, Int.ofNat 402, Int.negSucc 125, Int.negSucc 45, Int.ofNat 23, Int.ofNat 2,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 23458760230156, Int.ofNat 43285313743655, Int.negSucc 33805530780139, Int.ofNat 21924227003582, Int.negSucc 11274760722039, Int.ofNat 4039158055735, Int.negSucc 442214485596, Int.negSucc 618171499663,
    Int.ofNat 522595596286, Int.negSucc 207873319781, Int.ofNat 28079538568, Int.ofNat 15088273530, Int.negSucc 8091143762, Int.ofNat 414695857, Int.ofNat 560306040, Int.ofNat 74893439,
    Int.negSucc 93829400, Int.negSucc 47981528, Int.ofNat 22231287, Int.ofNat 19427271, Int.negSucc 3915631, Int.negSucc 7913149, Int.negSucc 445784, Int.ofNat 3372552,
    Int.ofNat 769505, Int.negSucc 1447340, Int.negSucc 325933, Int.ofNat 554155, Int.ofNat 65146, Int.negSucc 172678, Int.ofNat 2386, Int.ofNat 41818,
    Int.negSucc 6072, Int.negSucc 7608, Int.ofNat 2196, Int.ofNat 975, Int.negSucc 485, Int.negSucc 69, Int.ofNat 75, Int.negSucc 2,
    Int.negSucc 8, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5307555357759, Int.negSucc 9810738785023, Int.ofNat 7705561521329, Int.negSucc 5051604877482, Int.ofNat 2649574949161, Int.negSucc 991949644894, Int.ofNat 144983210406, Int.ofNat 123139587052,
    Int.negSucc 116578717770, Int.ofNat 49395537419, Int.negSucc 7883569567, Int.negSucc 3123674607, Int.ofNat 1932625023, Int.negSucc 139110261, Int.negSucc 140323619, Int.negSucc 11905323,
    Int.ofNat 26492519, Int.ofNat 10243381, Int.negSucc 7070289, Int.negSucc 4352055, Int.ofNat 1545006, Int.ofNat 1662378, Int.ofNat 80566, Int.negSucc 721677,
    Int.negSucc 249569, Int.ofNat 342902, Int.ofNat 101004, Int.negSucc 138251, Int.negSucc 16845, Int.ofNat 42285, Int.negSucc 1858, Int.negSucc 9547,
    Int.ofNat 1905, Int.ofNat 1540, Int.negSucc 592, Int.negSucc 156, Int.ofNat 116, Int.ofNat 3, Int.negSucc 16, Int.ofNat 2,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 50840828966801, Int.ofNat 93793473764507, Int.negSucc 73211371548361, Int.ofNat 47429680302263, Int.negSucc 24342756583177, Int.ofNat 8680709863382, Int.negSucc 916309599263, Int.negSucc 1355387251644,
    Int.ofNat 1134145504323, Int.negSucc 448298763839, Int.ofNat 59422281795, Int.ofNat 32971445824, Int.negSucc 17439978095, Int.ofNat 856346368, Int.ofNat 1201641113, Int.ofNat 167014129,
    Int.negSucc 198400793, Int.negSucc 104539447, Int.ofNat 46251499, Int.ofNat 42156757, Int.negSucc 7891058, Int.negSucc 17296719, Int.negSucc 942729, Int.ofNat 7359794,
    Int.ofNat 1569432, Int.negSucc 3123952, Int.negSucc 670137, Int.ofNat 1188522, Int.ofNat 136266, Int.negSucc 370955, Int.ofNat 4573, Int.ofNat 90473,
    Int.negSucc 12777, Int.negSucc 16642, Int.ofNat 4688, Int.ofNat 2170, Int.negSucc 1047, Int.negSucc 161, Int.ofNat 164, Int.negSucc 4,
    Int.negSucc 18, Int.ofNat 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3a_c4_snd_p2 : List (List Int) := [
  [
    Int.ofNat 15545592870847, Int.negSucc 28658956878931, Int.ofNat 22319477499824, Int.negSucc 14396453410951, Int.ofNat 7328563185884, Int.negSucc 2563520050839, Int.ofNat 227964059391, Int.ofNat 433857870273,
    Int.negSucc 348708174100, Int.ofNat 134328908921, Int.negSucc 16393264841, Int.negSucc 10417416934, Int.ofNat 5214088304, Int.negSucc 209381807, Int.negSucc 351684571, Int.negSucc 56844982,
    Int.ofNat 54527552, Int.ofNat 32570606, Int.negSucc 11743818, Int.negSucc 12948037, Int.ofNat 1663615, Int.ofNat 5556617, Int.ofNat 226487, Int.negSucc 2380561,
    Int.negSucc 323310, Int.ofNat 966152, Int.ofNat 143220, Int.negSucc 355113, Int.negSucc 30282, Int.ofNat 110820, Int.negSucc 1909, Int.negSucc 27712,
    Int.ofNat 3674, Int.ofNat 5311, Int.negSucc 1385, Int.negSucc 737, Int.ofNat 321, Int.ofNat 63, Int.negSucc 52, Int.negSucc 0,
    Int.ofNat 6, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14368239048358, Int.ofNat 26501116421679, Int.negSucc 20670565610782, Int.ofNat 13372442794097, Int.negSucc 6845219735451, Int.ofNat 2426099106321, Int.negSucc 243328035398, Int.negSucc 388864275978,
    Int.ofNat 321099378661, Int.negSucc 125872784235, Int.ofNat 16261853247, Int.ofNat 9418632694, Int.negSucc 4893284403, Int.ofNat 226302131, Int.ofNat 334897620, Int.ofNat 48920722,
    Int.negSucc 54216530, Int.negSucc 29714489, Int.ofNat 12339568, Int.ofNat 11941413, Int.negSucc 2023405, Int.negSucc 4983083, Int.negSucc 217993, Int.ofNat 2123261,
    Int.ofNat 378110, Int.negSucc 885527, Int.negSucc 163952, Int.ofNat 332587, Int.ofNat 33230, Int.negSucc 103749, Int.ofNat 1840, Int.ofNat 25507,
    Int.negSucc 3611, Int.negSucc 4755, Int.ofNat 1320, Int.ofNat 633, Int.negSucc 297, Int.negSucc 49, Int.ofNat 47, Int.negSucc 0,
    Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 7495500913601, Int.negSucc 13796024044351, Int.ofNat 10688745161047, Int.negSucc 6824887166346, Int.ofNat 3407551125254, Int.negSucc 1136304790429, Int.ofNat 52539581715, Int.ofNat 230538820780,
    Int.negSucc 170249753911, Int.ofNat 61749889503, Int.negSucc 5950932297, Int.negSucc 5392675768, Int.ofNat 2383802781, Int.negSucc 43197222, Int.negSucc 152273555, Int.negSucc 33802453,
    Int.ofNat 19549480, Int.ofNat 16432125, Int.negSucc 3035593, Int.negSucc 6308545, Int.negSucc 20192, Int.ofNat 2905116, Int.ofNat 77133, Int.negSucc 1239814,
    Int.negSucc 16530, Int.ofNat 458462, Int.ofNat 16270, Int.negSucc 157168, Int.negSucc 6697, Int.ofNat 49617, Int.negSucc 406, Int.negSucc 13265,
    Int.ofNat 1310, Int.ofNat 2787, Int.negSucc 580, Int.negSucc 435, Int.ofNat 150, Int.ofNat 46, Int.negSucc 26, Int.negSucc 2,
    Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51484210211306, Int.negSucc 94983139408839, Int.ofNat 74146776047938, Int.negSucc 48044166948972, Int.ofNat 24666231709482, Int.negSucc 8802757637154, Int.ofNat 934912928371, Int.ofNat 1369936924025,
    Int.negSucc 1148242167038, Int.ofNat 454340070758, Int.negSucc 60411471533, Int.negSucc 33344211901, Int.ofNat 17676565619, Int.negSucc 874160232, Int.negSucc 1218944888, Int.negSucc 168394307,
    Int.ofNat 201759386, Int.ofNat 105836244, Int.negSucc 47182971, Int.negSucc 42669918, Int.ofNat 8067932, Int.ofNat 17415580, Int.ofNat 1027078, Int.negSucc 7396685,
    Int.negSucc 1656808, Int.ofNat 3150371, Int.ofNat 706112, Int.negSucc 1202625, Int.negSucc 145050, Int.ofNat 375807, Int.negSucc 3328, Int.negSucc 91620,
    Int.ofNat 12742, Int.ofNat 16832, Int.negSucc 4717, Int.negSucc 2191, Int.ofNat 1056, Int.ofNat 162, Int.negSucc 165, Int.ofNat 4,
    Int.ofNat 18, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 17796311171770, Int.ofNat 32812748454362, Int.negSucc 25565658995512, Int.ofNat 16504348312375, Int.negSucc 8415062155511, Int.ofNat 2954811116889, Int.negSucc 272550245600, Int.negSucc 492366826081,
    Int.ofNat 398769521628, Int.negSucc 154386159225, Int.ofNat 19159999242, Int.ofNat 11851515125, Int.negSucc 5995266093, Int.ofNat 251300228, Int.ofNat 406081462, Int.ofNat 63819026,
    Int.negSucc 63801581, Int.negSucc 37184803, Int.ofNat 13993376, Int.ofNat 14799929, Int.negSucc 2052475, Int.negSucc 6262880, Int.negSucc 316736, Int.ofNat 2674306,
    Int.ofNat 435566, Int.negSucc 1097599, Int.negSucc 190108, Int.ofNat 407537, Int.ofNat 40739, Int.negSucc 127439, Int.ofNat 1288, Int.ofNat 31742,
    Int.negSucc 4114, Int.negSucc 6040, Int.ofNat 1573, Int.ofNat 830, Int.negSucc 364, Int.negSucc 70, Int.ofNat 59, Int.ofNat 0,
    Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 14258663629093, Int.negSucc 26299437446942, Int.ofNat 20514317344692, Int.negSucc 13272684213154, Int.ofNat 6795418844436, Int.negSucc 2409497500920, Int.ofNat 242565039361, Int.ofNat 385492425535,
    Int.negSucc 318610347423, Int.ofNat 124970139978, Int.negSucc 16174848334, Int.negSucc 9339838646, Int.ofNat 4858440586, Int.negSucc 225669324, Int.negSucc 332668471, Int.negSucc 48433223,
    Int.ofNat 53938179, Int.ofNat 29483468, Int.negSucc 12301583, Int.negSucc 11845272, Int.ofNat 2016760, Int.ofNat 4929372, Int.ofNat 231713, Int.negSucc 2099411,
    Int.negSucc 387899, Int.ofNat 877562, Int.ofNat 167693, Int.negSucc 330236, Int.negSucc 34246, Int.ofNat 103073, Int.negSucc 1591, Int.negSucc 25332,
    Int.ofNat 3547, Int.ofNat 4719, Int.negSucc 1305, Int.negSucc 627, Int.ofNat 294, Int.ofNat 49, Int.negSucc 46, Int.ofNat 0,
    Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10245023481596, Int.ofNat 18870057125069, Int.negSucc 14653292550490, Int.ofNat 9398253887521, Int.negSucc 4733030024662, Int.ofNat 1612888085390, Int.negSucc 106191935409, Int.negSucc 302314918003,
    Int.ofNat 231434397457, Int.negSucc 86209921384, Int.ofNat 9304058883, Int.ofNat 7149389628, Int.negSucc 3336275673, Int.ofNat 93634486, Int.ofNat 218495304, Int.ofNat 42377286,
    Int.negSucc 30759658, Int.negSucc 22032677, Int.ofNat 5723659, Int.ofNat 8584321, Int.negSucc 466304, Int.negSucc 3825734, Int.negSucc 128417, Int.ofNat 1631877,
    Int.ofNat 110053, Int.negSucc 628035, Int.negSucc 55772, Int.ofNat 222435, Int.ofNat 14490, Int.negSucc 69940, Int.ofNat 721, Int.ofNat 18162,
    Int.negSucc 2039, Int.negSucc 3670, Int.ofNat 841, Int.ofNat 547, Int.negSucc 207, Int.negSucc 53, Int.ofNat 35, Int.ofNat 1,
    Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 63305484596526, Int.ofNat 116791921067965, Int.negSucc 91170713078103, Int.ofNat 59074159499474, Int.negSucc 30328303482365, Int.ofNat 10822736145188, Int.negSucc 1148871368643, Int.negSucc 1684753729310,
    Int.ofNat 1411917846175, Int.negSucc 558624071989, Int.ofNat 74258022625, Int.ofNat 41005211901, Int.negSucc 21733681528, Int.ofNat 1074125248, Int.ofNat 1498617018, Int.ofNat 207151215,
    Int.negSucc 247998576, Int.negSucc 130164522, Int.ofNat 57983562, Int.ofNat 52471572, Int.negSucc 9915372, Int.negSucc 21397829, Int.negSucc 1266599, Int.ofNat 9079955,
    Int.ofNat 2041623, Int.negSucc 3866858, Int.negSucc 870814, Int.ofNat 1476684, Int.ofNat 179319, Int.negSucc 461642, Int.ofNat 3827, Int.ofNat 112584,
    Int.negSucc 15610, Int.negSucc 20690, Int.ofNat 5791, Int.ofNat 2694, Int.negSucc 1297, Int.negSucc 199, Int.ofNat 203, Int.negSucc 5,
    Int.negSucc 22, Int.ofNat 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3a_c4_snd_p3 : List (List Int) := [
  [
    Int.ofNat 31561093667237, Int.negSucc 58178460945941, Int.ofNat 45294792020903, Int.negSucc 29197950720168, Int.ofNat 14846057851214, Int.negSucc 5178711542935, Int.ofNat 447948555099, Int.ofNat 886373246185,
    Int.negSucc 708510968011, Int.ofNat 271935334317, Int.negSucc 32773333952, Int.negSucc 21246860854, Int.ofNat 10552008364, Int.negSucc 409972881, Int.negSucc 709494451, Int.negSucc 117151293,
    Int.ofNat 108994086, Int.ofNat 66428223, Int.negSucc 23202990, Int.negSucc 26286224, Int.ofNat 3128956, Int.ofNat 11209414, Int.ofNat 566385, Int.negSucc 4773442,
    Int.negSucc 706786, Int.ofNat 1932579, Int.ofNat 313549, Int.negSucc 711836, Int.negSucc 70065, Int.ofNat 223254, Int.negSucc 1348, Int.negSucc 56178,
    Int.ofNat 6894, Int.ofNat 10847, Int.negSucc 2718, Int.negSucc 1521, Int.ofNat 640, Int.ofNat 134, Int.negSucc 105, Int.negSucc 1,
    Int.ofNat 12, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 53745797440192, Int.negSucc 99162798030473, Int.ofNat 77427655073222, Int.negSucc 50192659936697, Int.ofNat 25790861974959, Int.negSucc 9221959223123, Int.ofNat 994680011677, Int.ofNat 1423163453994,
    Int.negSucc 1197996152289, Int.ofNat 475282340959, Int.negSucc 63700866467, Int.negSucc 34689000489, Int.ofNat 18495513173, Int.negSucc 931308979, Int.negSucc 1278131182, Int.negSucc 173735117,
    Int.ofNat 212815838, Int.ofNat 110285773, Int.negSucc 50113294, Int.negSucc 44527314, Int.ofNat 8696228, Int.ofNat 18066610, Int.ofNat 1097120, Int.negSucc 7659503,
    Int.negSucc 1790851, Int.ofNat 3278272, Int.ofNat 762065, Int.negSucc 1256558, Int.negSucc 156452, Int.ofNat 392844, Int.negSucc 3056, Int.negSucc 95556,
    Int.ofNat 13338, Int.ofNat 17481, Int.negSucc 4934, Int.negSucc 2259, Int.ofNat 1101, Int.ofNat 164, Int.negSucc 171, Int.ofNat 5,
    Int.ofNat 19, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 27667954207306, Int.ofNat 51011337541739, Int.negSucc 39738138432973, Int.ofNat 25645202673017, Int.negSucc 13067617646952, Int.ofNat 4581734128884, Int.negSucc 416754586559, Int.negSucc 768086260858,
    Int.ofNat 620228420437, Int.negSucc 239657121279, Int.ofNat 29549210950, Int.ofNat 18471238050, Int.negSucc 9305001874, Int.ofNat 383588126, Int.ofNat 629224220, Int.ofNat 100039453,
    Int.negSucc 98385753, Int.negSucc 57956040, Int.ofNat 21452320, Int.ofNat 23011896, Int.negSucc 3079313, Int.negSucc 9700897, Int.negSucc 537458, Int.ofNat 4126183,
    Int.ofNat 698719, Int.negSucc 1690871, Int.negSucc 305716, Int.ofNat 628626, Int.ofNat 67276, Int.negSucc 197140, Int.ofNat 825, Int.ofNat 49275,
    Int.negSucc 6131, Int.negSucc 9415, Int.ofNat 2402, Int.ofNat 1301, Int.negSucc 561, Int.negSucc 111, Int.ofNat 91, Int.ofNat 0,
    Int.negSucc 10, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 26279342149248, Int.ofNat 48490502442271, Int.negSucc 37872604743781, Int.ofNat 24564197028949, Int.negSucc 12634586325675, Int.ofNat 4528114854512, Int.negSucc 497273526097, Int.negSucc 691803019891,
    Int.ofNat 585365877260, Int.negSucc 232966946858, Int.ofNat 31518609447, Int.ofNat 16891089095, Int.negSucc 9068288955, Int.ofNat 466350200, Int.ofNat 628246765, Int.ofNat 83731432,
    Int.negSucc 105333381, Int.negSucc 53786086, Int.ofNat 24997681, Int.ofNat 21764071, Int.negSucc 4416434, Int.negSucc 8792330, Int.negSucc 531865, Int.ofNat 3725875,
    Int.ofNat 896308, Int.negSucc 1602657, Int.negSucc 380658, Int.ofNat 616356, Int.ofNat 77505, Int.negSucc 192605, Int.ofNat 1689, Int.ofNat 46696,
    Int.negSucc 6625, Int.negSucc 8496, Int.ofNat 2431, Int.ofNat 1088, Int.negSucc 539, Int.negSucc 77, Int.ofNat 83, Int.negSucc 2,
    Int.negSucc 9, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14585513593199, Int.negSucc 26894432457724, Int.ofNat 20958806593867, Int.negSucc 13535734005845, Int.ofNat 6906642096992, Int.negSucc 2429470086895, Int.ofNat 227837468641, Int.ofNat 401878444749,
    Int.negSucc 326661623912, Int.ofNat 126766547521, Int.negSucc 15854202973, Int.negSucc 9684973200, Int.ofNat 4923726871, Int.negSucc 210396666, Int.negSucc 334156991, Int.negSucc 51834883,
    Int.ofNat 52822540, Int.ofNat 30455656, Int.negSucc 11682873, Int.negSucc 12121580, Int.ofNat 1739458, Int.ofNat 5074523, Int.ofNat 292500, Int.negSucc 2156836,
    Int.negSucc 392031, Int.ofNat 890480, Int.ofNat 170397, Int.negSucc 332913, Int.negSucc 37113, Int.ofNat 104381, Int.negSucc 386, Int.negSucc 25977,
    Int.ofNat 3274, Int.ofNat 4930, Int.negSucc 1274, Int.negSucc 674, Int.ofNat 295, Int.ofNat 56, Int.negSucc 47, Int.negSucc 0,
    Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8814908822056, Int.negSucc 16267049454117, Int.ofNat 12709632043254, Int.negSucc 8249163472293, Int.ofNat 4248377762770, Int.negSucc 1527057454072, Int.ofNat 171510811247, Int.ofNat 230300083106,
    Int.negSucc 196176530279, Int.ofNat 78392291014, Int.negSucc 10732702789, Int.negSucc 5635439964, Int.ofNat 3052481930, Int.negSucc 161167860, Int.negSucc 212156396, Int.negSucc 27558923,
    Int.ofNat 35881027, Int.ofNat 17978958, Int.negSucc 8596969, Int.negSucc 7297703, Int.ofNat 1553665, Int.ofNat 2934490, Int.ofNat 173025, Int.negSucc 1243286,
    Int.negSucc 307145, Int.ofNat 537980, Int.ofNat 130166, Int.negSucc 207667, Int.negSucc 26150, Int.ofNat 64834, Int.negSucc 713, Int.negSucc 15650,
    Int.ofNat 2278, Int.ofNat 2827, Int.negSucc 825, Int.negSucc 357, Int.ofNat 181, Int.ofNat 24, Int.negSucc 27, Int.ofNat 1,
    Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5419135409821, Int.ofNat 9993417167434, Int.negSucc 7790350764569, Int.ofNat 5034323368825, Int.negSucc 2571759415097, Int.ofNat 907122107600, Int.negSucc 87223416808, Int.negSucc 148357940585,
    Int.ofNat 121273888493, Int.negSucc 47234490409, Int.ofNat 5978063781, Int.ofNat 3581809794, Int.negSucc 1835212480, Int.ofNat 80758871, Int.ofNat 124929498, Int.ofNat 18972271,
    Int.negSucc 19927118, Int.negSucc 11283093, Int.ofNat 4457772, Int.ofNat 4501347, Int.negSucc 684165, Int.negSucc 1875253, Int.negSucc 108850, Int.ofNat 796840,
    Int.ofNat 151251, Int.negSucc 330903, Int.negSucc 65465, Int.ofNat 124212, Int.ofNat 14094, Int.negSucc 38923, Int.ofNat 175, Int.ofNat 9649,
    Int.negSucc 1238, Int.negSucc 1820, Int.ofNat 477, Int.ofNat 246, Int.negSucc 110, Int.negSucc 20, Int.ofNat 17, Int.negSucc 0,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2172726202831, Int.ofNat 4010138198056, Int.negSucc 3134626186392, Int.ofNat 2036344587014, Int.negSucc 1050467327431, Int.ofNat 379016625504, Int.negSucc 43783361579, Int.negSucc 56203748185,
    Int.ofNat 48298653009, Int.negSucc 19401807134, Int.ofNat 2696813338, Int.ofNat 1379314255, Int.negSucc 755811887, Int.ofNat 41243639, Int.ofNat 52748889, Int.ofNat 6623780,
    Int.negSucc 9019805, Int.negSucc 4411294, Int.ofNat 2186805, Int.ofNat 1797982, Int.negSucc 406223, Int.negSucc 718789, Int.negSucc 40659, Int.ofNat 304477,
    Int.ofNat 77607, Int.negSucc 132756, Int.negSucc 32807, Int.ofNat 51483, Int.ofNat 6474, Int.negSucc 16053, Int.ofNat 227, Int.ofNat 3853,
    Int.negSucc 580, Int.negSucc 689, Int.ofNat 206, Int.ofNat 85, Int.negSucc 45, Int.negSucc 5, Int.ofNat 6, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3a_c4_snd_p4 : List (List Int) := [
  [
    Int.ofNat 1524414115155, Int.negSucc 2811434534091, Int.ofNat 2192311200515, Int.negSucc 1417555922737, Int.ofNat 724944449535, Int.negSucc 256365018061, Int.ofNat 25220570132, Int.ofNat 41478742913,
    Int.negSucc 34089380697, Int.ofNat 13323185575, Int.negSucc 1704950843, Int.negSucc 1003157199, Int.ofNat 517803269, Int.negSucc 23406688, Int.negSucc 35349616, Int.negSucc 5260288,
    Int.ofNat 5685431, Int.ofNat 3164805, Int.negSucc 1284866, Int.negSucc 1265774, Int.ofNat 202824, Int.ofNat 525418, Int.ofNat 29980, Int.negSucc 223293,
    Int.negSucc 43555, Int.ofNat 93190, Int.ofNat 18794, Int.negSucc 35092, Int.negSucc 3990, Int.ofNat 10986, Int.negSucc 70, Int.negSucc 2713,
    Int.ofNat 356, Int.ofNat 508, Int.negSucc 135, Int.negSucc 68, Int.ofNat 31, Int.ofNat 5, Int.negSucc 4, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 405427919070, Int.negSucc 748431275291, Int.ofNat 585390934202, Int.negSucc 380736898079, Int.ofNat 196834965035, Int.negSucc 71372263875, Int.ofNat 8542834831, Int.ofNat 10348821010,
    Int.negSucc 8998742885, Int.ofNat 3639983534, Int.negSucc 515919221, Int.negSucc 254975512, Int.ofNat 141880414, Int.negSucc 8071167, Int.negSucc 9955540, Int.negSucc 1194289,
    Int.ofNat 1726548, Int.ofNat 818247, Int.negSucc 424845, Int.negSucc 335295, Int.ofNat 81525, Int.ofNat 132893, Int.ofNat 7192, Int.negSucc 56251,
    Int.negSucc 15025, Int.ofNat 24784, Int.ofNat 6332, Int.negSucc 9674, Int.negSucc 1224, Int.ofNat 3012, Int.negSucc 53, Int.negSucc 717,
    Int.ofNat 112, Int.ofNat 126, Int.negSucc 39, Int.negSucc 15, Int.ofNat 8, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 338604219712, Int.ofNat 624534745144, Int.negSucc 487142854891, Int.ofNat 315164253088, Int.negSucc 161344782060, Int.ofNat 57196884543, Int.negSucc 5747495994, Int.negSucc 9159163929,
    Int.ofNat 7566602245, Int.negSucc 2967016117, Int.ofNat 383661018, Int.ofNat 221883462, Int.negSucc 115345304, Int.ofNat 5345637, Int.ofNat 7895847, Int.ofNat 1152074,
    Int.negSucc 1279793, Int.negSucc 700955, Int.ofNat 291922, Int.ofNat 281078, Int.negSucc 47296, Int.negSucc 116342, Int.negSucc 6427, Int.ofNat 49460,
    Int.ofNat 9822, Int.negSucc 20734, Int.negSucc 4228, Int.ofNat 7828, Int.ofNat 884, Int.negSucc 2448, Int.ofNat 21, Int.ofNat 602,
    Int.negSucc 81, Int.negSucc 112, Int.ofNat 30, Int.ofNat 14, Int.negSucc 6, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 57338392945, Int.ofNat 105877640785, Int.negSucc 82886165868, Int.ofNat 54000221396, Int.negSucc 28004027377, Int.ofNat 10225539680, Int.negSucc 1283876286, Int.negSucc 1435448016,
    Int.ofNat 1269880551, Int.negSucc 518775641, Int.ofNat 75540984, Int.ofNat 35573214, Int.negSucc 20237580, Int.ofNat 1217565, Int.ofNat 1430838, Int.ofNat 160475,
    Int.negSucc 253017, Int.negSucc 114774, Int.ofNat 63509, Int.ofNat 47370, Int.negSucc 12676, Int.negSucc 18492, Int.negSucc 984, Int.ofNat 7807,
    Int.ofNat 2270, Int.negSucc 3497, Int.negSucc 953, Int.ofNat 1379, Int.ofNat 180, Int.negSucc 429, Int.ofNat 8, Int.ofNat 101,
    Int.negSucc 16, Int.negSucc 17, Int.ofNat 5, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 61091947204, Int.negSucc 112689596021, Int.ofNat 87921981723, Int.negSucc 56911248931, Int.ofNat 29162630262, Int.negSucc 10361052671, Int.ofNat 1060813803, Int.ofNat 1643654592,
    Int.negSucc 1364309995, Int.ofNat 536572328, Int.negSucc 70033149, Int.negSucc 39879069, Int.ofNat 20865061, Int.negSucc 988478, Int.negSucc 1431795, Int.negSucc 205181,
    Int.ofNat 233676, Int.ofNat 126137, Int.negSucc 53736, Int.negSucc 50702, Int.ofNat 8903, Int.ofNat 20932, Int.ofNat 1117, Int.negSucc 8901,
    Int.negSucc 1793, Int.ofNat 3746, Int.ofNat 770, Int.negSucc 1417, Int.negSucc 158, Int.ofNat 442, Int.negSucc 4, Int.negSucc 108,
    Int.ofNat 14, Int.ofNat 20, Int.negSucc 5, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5858828201, Int.negSucc 10823990184, Int.ofNat 8487076216, Int.negSucc 5546168833, Int.ofNat 2892186739, Int.negSucc 1069168126, Int.ofNat 145176456, Int.ofNat 141471011,
    Int.negSucc 129242213, Int.ofNat 53744774, Int.negSucc 8194710, Int.negSucc 3544932, Int.ofNat 2099639, Int.negSucc 138460, Int.negSucc 150425, Int.negSucc 14847,
    Int.ofNat 27490, Int.ofNat 11562, Int.negSucc 7126, Int.negSucc 4829, Int.ofNat 1503, Int.ofNat 1821, Int.ofNat 105, Int.negSucc 763,
    Int.negSucc 266, Int.ofNat 353, Int.ofNat 111, Int.negSucc 142, Int.negSucc 20, Int.ofNat 44, Int.negSucc 0, Int.negSucc 10,
    Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 9137129043, Int.ofNat 16855384265, Int.negSucc 13153616388, Int.ofNat 8517753443, Int.negSucc 4368050618, Int.ofNat 1554688177, Int.negSucc 161565531, Int.negSucc 244749599,
    Int.ofNat 203944089, Int.negSucc 80404676, Int.ofNat 10573376, Int.ofNat 5945724, Int.negSucc 3127253, Int.ofNat 150764, Int.ofNat 215022, Int.ofNat 30362,
    Int.negSucc 35288, Int.negSucc 18826, Int.ofNat 8167, Int.ofNat 7581, Int.negSucc 1376, Int.negSucc 3121, Int.negSucc 163, Int.ofNat 1327,
    Int.ofNat 272, Int.negSucc 560, Int.negSucc 116, Int.ofNat 212, Int.ofNat 23, Int.negSucc 66, Int.ofNat 0, Int.ofNat 16,
    Int.negSucc 2, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 336437308, Int.ofNat 622624109, Int.negSucc 490857465, Int.ofNat 324073289, Int.negSucc 172124019, Int.ofNat 66177592, Int.negSucc 11086685, Int.negSucc 7101187,
    Int.ofNat 7320617, Int.negSucc 3230978, Int.ofNat 564105, Int.ofNat 185898, Int.negSucc 126813, Int.ofNat 10711, Int.ofNat 9467, Int.ofNat 548,
    Int.negSucc 1900, Int.negSucc 632, Int.ofNat 534, Int.ofNat 274, Int.negSucc 126, Int.negSucc 90, Int.negSucc 8, Int.ofNat 36,
    Int.ofNat 23, Int.negSucc 19, Int.negSucc 9, Int.ofNat 8, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3a_c4_snd_p5 : List (List Int) := [
  [
    Int.ofNat 1149388956, Int.negSucc 2120390799, Int.ofNat 1654955514, Int.negSucc 1071986862, Int.ofNat 550023752, Int.negSucc 196006450, Int.ofNat 20575282, Int.ofNat 30694355,
    Int.negSucc 25645560, Int.ofNat 10127598, Int.negSucc 1338609, Int.negSucc 746317, Int.ofNat 393958, Int.negSucc 19217, Int.negSucc 27124, Int.negSucc 3791,
    Int.ofNat 4468, Int.ofNat 2365, Int.negSucc 1038, Int.negSucc 953, Int.ofNat 176, Int.ofNat 391, Int.ofNat 20, Int.negSucc 166,
    Int.negSucc 34, Int.ofNat 70, Int.ofNat 14, Int.negSucc 26, Int.negSucc 3, Int.ofNat 8, Int.negSucc 0, Int.negSucc 2,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 15684537, Int.ofNat 28728330, Int.negSucc 21907273, Int.ofNat 13546943, Int.negSucc 6336635, Int.ofNat 1749748, Int.ofNat 251180, Int.negSucc 616657,
    Int.ofNat 369488, Int.negSucc 110204, Int.ofNat 176, Int.ofNat 13600, Int.negSucc 4168, Int.negSucc 271, Int.ofNat 209, Int.ofNat 110,
    Int.ofNat 1, Int.negSucc 38, Int.negSucc 10, Int.ofNat 13, Int.ofNat 5, Int.negSucc 8, Int.ofNat 0, Int.ofNat 3,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 122718148, Int.ofNat 226395922, Int.negSucc 176715191, Int.ofNat 114483849, Int.negSucc 58757202, Int.ofNat 20952690, Int.negSucc 2211402, Int.negSucc 3271753,
    Int.ofNat 2737598, Int.negSucc 1082074, Int.ofNat 143416, Int.ofNat 79590, Int.negSucc 42095, Int.ofNat 2066, Int.ofNat 2900, Int.ofNat 403,
    Int.negSucc 478, Int.negSucc 252, Int.ofNat 111, Int.ofNat 101, Int.negSucc 19, Int.negSucc 41, Int.negSucc 2, Int.ofNat 17,
    Int.ofNat 3, Int.negSucc 7, Int.negSucc 1, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7317117, Int.negSucc 13479375, Int.ofNat 10472619, Int.negSucc 6723653, Int.ofNat 3392630, Int.negSucc 1161653, Int.ofNat 81445, Int.ofNat 213822,
    Int.negSucc 165079, Int.ofNat 61866, Int.negSucc 6837, Int.negSucc 5069, Int.ofNat 2395, Int.negSucc 72, Int.negSucc 157, Int.negSucc 29,
    Int.ofNat 22, Int.ofNat 15, Int.negSucc 4, Int.negSucc 6, Int.ofNat 0, Int.ofNat 2, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11158873, Int.negSucc 20586671, Int.ofNat 16069799, Int.negSucc 10411599, Int.ofNat 5344441, Int.negSucc 1906506, Int.ofNat 201806, Int.ofNat 297236,
    Int.negSucc 248906, Int.ofNat 98431, Int.negSucc 13065, Int.negSucc 7232, Int.ofNat 3829, Int.negSucc 188, Int.negSucc 263, Int.negSucc 36,
    Int.ofNat 43, Int.ofNat 22, Int.negSucc 10, Int.negSucc 9, Int.ofNat 1, Int.ofNat 3, Int.ofNat 0, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1165961, Int.ofNat 2149287, Int.negSucc 1673325, Int.ofNat 1078660, Int.negSucc 548459, Int.ofNat 191319, Int.negSucc 16550, Int.negSucc 32743,
    Int.ofNat 26173, Int.negSucc 10046, Int.ofNat 1210, Int.ofNat 784, Int.negSucc 389, Int.ofNat 15, Int.ofNat 26, Int.ofNat 4,
    Int.negSucc 4, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 861831, Int.ofNat 1590002, Int.negSucc 1241234, Int.ofNat 804305, Int.negSucc 412970, Int.ofNat 147405, Int.negSucc 15678, Int.negSucc 22922,
    Int.ofNat 19220, Int.negSucc 7607, Int.ofNat 1012, Int.ofNat 558, Int.negSucc 295, Int.ofNat 14, Int.ofNat 20, Int.ofNat 2,
    Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 130711, Int.negSucc 240999, Int.ofNat 187757, Int.negSucc 121192, Int.ofNat 61774, Int.negSucc 21676, Int.ofNat 1987, Int.ofNat 3621,
    Int.negSucc 2929, Int.ofNat 1133, Int.negSucc 140, Int.negSucc 87, Int.ofNat 44, Int.negSucc 1, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_LHA_l3a_c4_snd_p6 : List (List Int) := [
  [
    Int.ofNat 56001, Int.negSucc 103323, Int.ofNat 80675, Int.negSucc 52296, Int.ofNat 26870, Int.negSucc 9606, Int.ofNat 1035, Int.ofNat 1483,
    Int.negSucc 1248, Int.ofNat 495, Int.negSucc 66, Int.negSucc 36, Int.ofNat 19, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 11535, Int.ofNat 21270, Int.negSucc 16577, Int.ofNat 10707, Int.negSucc 5464, Int.ofNat 1923, Int.negSucc 181, Int.negSucc 317,
    Int.ofNat 258, Int.negSucc 100, Int.ofNat 12, Int.ofNat 7, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3006, Int.ofNat 5547, Int.negSucc 4333, Int.ofNat 2811, Int.negSucc 1446, Int.ofNat 519, Int.negSucc 57, Int.negSucc 78,
    Int.ofNat 66, Int.negSucc 26, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 831, Int.negSucc 1533, Int.ofNat 1195, Int.negSucc 772, Int.ofNat 394, Int.negSucc 139, Int.ofNat 13, Int.ofNat 22,
    Int.negSucc 18, Int.ofNat 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 128, Int.negSucc 237, Int.ofNat 185, Int.negSucc 120, Int.ofNat 62, Int.negSucc 22, Int.ofNat 2, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 49, Int.ofNat 91, Int.negSucc 71, Int.ofNat 46, Int.negSucc 23, Int.ofNat 8, Int.negSucc 0, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4, Int.ofNat 7, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2, Int.negSucc 4, Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
]

def cd_LHA_l3a_c4_snd_M : List (List Int) := cd_LHA_l3a_c4_snd_p0 ++ cd_LHA_l3a_c4_snd_p1 ++ cd_LHA_l3a_c4_snd_p2 ++ cd_LHA_l3a_c4_snd_p3 ++ cd_LHA_l3a_c4_snd_p4 ++ cd_LHA_l3a_c4_snd_p5 ++ cd_LHA_l3a_c4_snd_p6
def cd_LHA_l3a_c4_snd : List (List Int) × Nat := (cd_LHA_l3a_c4_snd_M, 25847603235)

def cd_LHA_l3a_c4 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LHA_l3a_c4_fst, cd_LHA_l3a_c4_snd)
theorem cert_cd_LHA_l3a_c4 :
    bTube2DPairEq (fBuildCdChunk false false 16 4 raw_sep_bH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      cd_LHA_l3a_c4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

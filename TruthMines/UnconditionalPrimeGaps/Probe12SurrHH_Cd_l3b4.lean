import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_Cd_l3b3

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l3b_c4_fst_p0 : List (List Int) := [
  [
    Int.negSucc 57931175007892, Int.ofNat 75589359477762, Int.ofNat 9089612135122, Int.negSucc 66163150848247, Int.ofNat 59874335418346, Int.negSucc 18741845615395, Int.negSucc 9806816465401, Int.ofNat 11651611495522,
    Int.negSucc 2975971682619, Int.negSucc 1782079894802, Int.ofNat 1696593943909, Int.negSucc 577524189022, Int.ofNat 64823808553, Int.ofNat 21153929841, Int.negSucc 10969971010, Int.ofNat 2489928442,
    Int.negSucc 427100775, Int.ofNat 2471218, Int.ofNat 2113727, Int.ofNat 45748127, Int.ofNat 63894011, Int.negSucc 77329372, Int.negSucc 61978160, Int.ofNat 88524539,
    Int.ofNat 22896543, Int.negSucc 66032458, Int.ofNat 9053301, Int.ofNat 30835078, Int.negSucc 17197486, Int.negSucc 5583336, Int.ofNat 10141106, Int.negSucc 3386007,
    Int.negSucc 1920645, Int.ofNat 2367163, Int.negSucc 857778, Int.negSucc 111815, Int.ofNat 295528, Int.negSucc 254674, Int.ofNat 228474, Int.negSucc 5600,
    Int.negSucc 372454, Int.ofNat 30749, Int.ofNat 817631, Int.ofNat 343992, Int.negSucc 4214965, Int.ofNat 22805204, Int.negSucc 111982589, Int.ofNat 275520319,
    Int.negSucc 167922471, Int.negSucc 835285378, Int.ofNat 2577316963, Int.negSucc 3247377403, Int.ofNat 884404299, Int.ofNat 3822832774, Int.negSucc 7722628231, Int.ofNat 8778241514
],
  [
    Int.ofNat 62949029675929, Int.negSucc 78844061820766, Int.negSucc 15828502442096, Int.ofNat 72433125815415, Int.negSucc 58793163270325, Int.ofNat 14586524964035, Int.ofNat 11313346993559, Int.negSucc 10539484941346,
    Int.ofNat 1825132809505, Int.ofNat 2007650269149, Int.negSucc 1485765505205, Int.ofNat 397492370971, Int.ofNat 5655568918, Int.negSucc 38450257505, Int.ofNat 13833408251, Int.negSucc 2799859313,
    Int.ofNat 427952048, Int.negSucc 10187660, Int.ofNat 405124, Int.negSucc 36476566, Int.negSucc 50700850, Int.ofNat 62850757, Int.ofNat 46610398, Int.negSucc 70525632,
    Int.negSucc 15575500, Int.ofNat 51405164, Int.negSucc 8306990, Int.negSucc 23309409, Int.ofNat 13587309, Int.ofNat 3828724, Int.negSucc 7695584, Int.ofNat 2810197,
    Int.ofNat 1344987, Int.negSucc 1876079, Int.ofNat 718926, Int.ofNat 118402, Int.negSucc 247144, Int.ofNat 107570, Int.negSucc 151974, Int.ofNat 263395,
    Int.ofNat 230608, Int.negSucc 603686, Int.negSucc 1159072, Int.ofNat 3260921, Int.negSucc 4503363, Int.negSucc 5575474, Int.ofNat 155218596, Int.negSucc 695448808,
    Int.ofNat 1328703498, Int.negSucc 384103483, Int.negSucc 3805225672, Int.ofNat 9233301817, Int.negSucc 9773777047, Int.ofNat 1495751070, Int.ofNat 11427404896, Int.negSucc 20050698755
],
  [
    Int.ofNat 87562119725095, Int.negSucc 111481568608036, Int.negSucc 18746592819236, Int.ofNat 100457938454967, Int.negSucc 85225898155159, Int.ofNat 23466642331462, Int.ofNat 15375064508165, Int.negSucc 15826493964797,
    Int.ofNat 3313560427587, Int.ofNat 2753005820233, Int.negSucc 2263122360162, Int.ofNat 679293356466, Int.negSucc 33943742849, Int.negSucc 44985767925, Int.ofNat 18190923187, Int.negSucc 3843243190,
    Int.ofNat 614297801, Int.negSucc 9736984, Int.negSucc 1114487, Int.negSucc 57371512, Int.negSucc 80347740, Int.ofNat 97605588, Int.ofNat 76612356, Int.negSucc 111000045,
    Int.negSucc 27665209, Int.ofNat 82185455, Int.negSucc 11731768, Int.negSucc 37937880, Int.ofNat 21424139, Int.ofNat 6548478, Int.negSucc 12450967, Int.ofNat 4400362,
    Int.ofNat 2254185, Int.negSucc 3004287, Int.ofNat 1129014, Int.ofNat 172810, Int.negSucc 390866, Int.ofNat 232247, Int.negSucc 259836, Int.ofNat 263979,
    Int.ofNat 401139, Int.negSucc 621356, Int.negSucc 1513524, Int.ofNat 3097058, Int.negSucc 2629336, Int.negSucc 15584004, Int.ofNat 203949096, Int.negSucc 814390971,
    Int.ofNat 1398354060, Int.negSucc 15526919, Int.negSucc 4926851285, Int.ofNat 10632899180, Int.negSucc 10133341261, Int.negSucc 187495155, Int.ofNat 14784000060, Int.negSucc 23844371688
],
  [
    Int.negSucc 89819396809153, Int.ofNat 117183196423356, Int.ofNat 14119092948133, Int.negSucc 102585294906923, Int.ofNat 92804560276929, Int.negSucc 29032190565492, Int.negSucc 15208450045808, Int.ofNat 18055792539586,
    Int.negSucc 4607387701022, Int.negSucc 2763750193079, Int.ofNat 2629088432619, Int.negSucc 894457672616, Int.ofNat 100180033841, Int.ofNat 32865793806, Int.negSucc 17016686206, Int.ofNat 3860656642,
    Int.negSucc 662665688, Int.ofNat 4021470, Int.ofNat 3190866, Int.ofNat 71259594, Int.ofNat 99371581, Int.negSucc 120784512, Int.negSucc 95895756, Int.ofNat 138056957,
    Int.ofNat 34960656, Int.negSucc 102731879, Int.ofNat 14444831, Int.ofNat 47862850, Int.negSucc 26815567, Int.negSucc 8651253, Int.ofNat 15747954, Int.negSucc 5242058,
    Int.negSucc 2979486, Int.ofNat 3659804, Int.negSucc 1326158, Int.negSucc 168780, Int.ofNat 454580, Int.negSucc 398166, Int.ofNat 355417, Int.ofNat 6151,
    Int.negSucc 579926, Int.ofNat 7003, Int.ofNat 1240541, Int.ofNat 767563, Int.negSucc 7081340, Int.ofNat 36380048, Int.negSucc 170275935, Int.ofNat 398386680,
    Int.negSucc 183587274, Int.negSucc 1370732542, Int.ofNat 3902820953, Int.negSucc 4626649648, Int.ofNat 783709720, Int.ofNat 6259005285, Int.negSucc 11696533685, Int.ofNat 12832500600
],
  [
    Int.ofNat 4757982695185, Int.negSucc 2597343362554, Int.negSucc 7273766952534, Int.ofNat 6025793696210, Int.ofNat 1956253898042, Int.negSucc 4799827705708, Int.ofNat 1527201982368, Int.ofNat 1369912055244,
    Int.negSucc 1301490899925, Int.ofNat 225271026338, Int.ofNat 252708589750, Int.negSucc 204789303457, Int.ofNat 78115367780, Int.negSucc 18696902321, Int.ofNat 2999077121, Int.negSucc 307192124,
    Int.negSucc 3212491, Int.negSucc 8906650, Int.ofNat 3079026, Int.ofNat 9759974, Int.ofNat 14533052, Int.negSucc 14578526, Int.negSucc 18212140, Int.ofNat 18951341,
    Int.ofNat 9692895, Int.negSucc 16075143, Int.negSucc 102294, Int.ofNat 8499346, Int.negSucc 3745672, Int.negSucc 1984707, Int.ofNat 2689936, Int.negSucc 695300,
    Int.negSucc 620544, Int.ofNat 587841, Int.negSucc 180613, Int.negSucc 4371, Int.ofNat 66713, Int.negSucc 149081, Int.ofNat 80160, Int.ofNat 223963,
    Int.negSucc 138102, Int.negSucc 483827, Int.negSucc 286669, Int.ofNat 3111718, Int.negSucc 7565551, Int.ofNat 15090055, Int.ofNat 36018312, Int.negSucc 358596191,
    Int.ofNat 997807968, Int.negSucc 1059634769, Int.negSucc 1028110746, Int.ofNat 5117561594, Int.negSucc 7643321838, Int.ofNat 4619210311, Int.ofNat 3109370930, Int.negSucc 9614763728
],
  [
    Int.ofNat 114073050400627, Int.negSucc 145814630204744, Int.negSucc 23373955926095, Int.ofNat 130778426908576, Int.negSucc 112133567217391, Int.ofNat 31589314863644, Int.ofNat 19914589905719, Int.negSucc 20991899438876,
    Int.ofNat 4564751717296, Int.ofNat 3574135793638, Int.negSucc 3011417461448, Int.ofNat 925506594283, Int.negSucc 57629221804, Int.negSucc 55881627314, Int.ofNat 23361442542, Int.negSucc 4990138859,
    Int.ofNat 806894850, Int.negSucc 11428389, Int.negSucc 1894876, Int.negSucc 77227651, Int.negSucc 108120492, Int.ofNat 131271678, Int.ofNat 103408635, Int.negSucc 149479638,
    Int.negSucc 37478762, Int.ofNat 110817994, Int.negSucc 15717756, Int.negSucc 51256569, Int.ofNat 28878057, Int.ofNat 8927204, Int.negSucc 16822673, Int.ofNat 5883833,
    Int.ofNat 3070128, Int.negSucc 4033608, Int.ofNat 1506917, Int.ofNat 223910, Int.negSucc 520879, Int.ofNat 334154, Int.negSucc 356195, Int.ofNat 291606,
    Int.ofNat 555023, Int.negSucc 690676, Int.negSucc 1912646, Int.ofNat 3287761, Int.negSucc 1572997, Int.negSucc 24169446, Int.ofNat 258363772, Int.negSucc 978336863,
    Int.ofNat 1585046998, Int.ofNat 242467742, Int.negSucc 6201468204, Int.ofNat 12664532523, Int.negSucc 11382681236, Int.negSucc 1393566989, Int.ofNat 18605861100, Int.negSucc 28865688156
],
  [
    Int.negSucc 55660676810151, Int.ofNat 72031772432197, Int.ofNat 9809450504298, Int.negSucc 63668296955760, Int.ofNat 56394114245622, Int.negSucc 16960126742026, Int.negSucc 9543063627677, Int.ofNat 10810937283124,
    Int.negSucc 2603017782051, Int.negSucc 1726374534419, Int.ofNat 1565941029108, Int.negSucc 513428990604, Int.ofNat 48548339808, Int.ofNat 23120420414, Int.negSucc 10885651399, Int.ofNat 2408540956,
    Int.negSucc 405765113, Int.ofNat 4237688, Int.ofNat 1292517, Int.ofNat 42786543, Int.ofNat 59197785, Int.negSucc 73538671, Int.negSucc 55418673, Int.ofNat 83247115,
    Int.ofNat 18728990, Int.negSucc 61112371, Int.ofNat 9728159, Int.ofNat 28081354, Int.negSucc 16149557, Int.negSucc 4973701, Int.ofNat 9269869, Int.negSucc 3082150,
    Int.negSucc 1729997, Int.ofNat 2125421, Int.negSucc 775150, Int.negSucc 92666, Int.ofNat 259949, Int.negSucc 227651, Int.ofNat 207546, Int.ofNat 1133,
    Int.negSucc 338604, Int.negSucc 8636, Int.ofNat 744317, Int.ofNat 493661, Int.negSucc 4339277, Int.ofNat 22118418, Int.negSucc 102472459, Int.ofNat 236935123,
    Int.negSucc 100898745, Int.negSucc 837650803, Int.ofNat 2344540357, Int.negSucc 2739639146, Int.ofNat 393332817, Int.ofNat 3829410464, Int.negSucc 7035640616, Int.ofNat 7655743179
],
  [
    Int.negSucc 43349462650786, Int.ofNat 60231619717521, Int.ofNat 169925198692, Int.negSucc 48907990549322, Int.ofNat 51787641386831, Int.negSucc 20465831912013, Int.negSucc 6604509215054, Int.ofNat 11083170728708,
    Int.negSucc 3798137281309, Int.negSucc 1252924960462, Int.ofNat 1667706899242, Int.negSucc 688375995421, Int.ofNat 133275415939, Int.negSucc 1401682203, Int.negSucc 6077164528, Int.ofNat 1759342949,
    Int.negSucc 357702923, Int.negSucc 7369839, Int.ofNat 5146313, Int.ofNat 47265319, Int.ofNat 67515760, Int.negSucc 77648107, Int.negSucc 70612067, Int.ofNat 91776511,
    Int.ofNat 29905588, Int.negSucc 70863478, Int.ofNat 6713474, Int.ofNat 34236369, Int.negSucc 17810924, Int.negSucc 6652239, Int.ofNat 11069079, Int.negSucc 3542739,
    Int.negSucc 2189748, Int.ofNat 2579352, Int.negSucc 914872, Int.negSucc 103667, Int.ofNat 321302, Int.negSucc 349419, Int.ofNat 265301, Int.ofNat 171430,
    Int.negSucc 426384, Int.negSucc 345525, Int.ofNat 445690, Int.ofNat 2735307, Int.negSucc 9437102, Int.ofNat 30692028, Int.negSucc 64111465, Int.negSucc 54487252,
    Int.ofNat 645844109, Int.negSucc 1522723196, Int.ofNat 1319715580, Int.ofNat 1341816651, Int.negSucc 5277598492, Int.ofNat 6784999500, Int.negSucc 3927209960, Int.negSucc 316106942
]
]

private def cd_HH_l3b_c4_fst_p1 : List (List Int) := [
  [
    Int.ofNat 113576593018091, Int.negSucc 144521453250358, Int.negSucc 24462974413027, Int.ofNat 130317595087468, Int.negSucc 110391382431736, Int.ofNat 30294272645378, Int.ofNat 19960451272453, Int.negSucc 20475828449703,
    Int.ofNat 4262078684833, Int.ofNat 3573586471983, Int.negSucc 2927046836477, Int.ofNat 875531674211, Int.negSucc 42168135004, Int.negSucc 58732095850, Int.ofNat 23642373735, Int.negSucc 4986727410,
    Int.ofNat 797349884, Int.negSucc 13232092, Int.negSucc 1154852, Int.negSucc 75046616, Int.negSucc 104617955, Int.ofNat 128411266, Int.ofNat 98480218, Int.negSucc 145430861,
    Int.negSucc 34388520, Int.ofNat 107058850, Int.negSucc 16191438, Int.negSucc 49159825, Int.ofNat 28087897, Int.ofNat 8449691, Int.negSucc 16173906, Int.ofNat 5672345,
    Int.ofNat 2927061, Int.negSucc 3861629, Int.ofNat 1448055, Int.ofNat 213449, Int.negSucc 496464, Int.ofNat 309169, Int.negSucc 339662, Int.ofNat 302099,
    Int.ofNat 529707, Int.negSucc 699850, Int.negSucc 1898094, Int.ofNat 3405915, Int.negSucc 1964668, Int.negSucc 22986114, Int.ofNat 256342965, Int.negSucc 982574647,
    Int.ofNat 1614382656, Int.ofNat 181339663, Int.negSucc 6160332303, Int.ofNat 12743370497, Int.negSucc 11616650377, Int.negSucc 1126350968, Int.ofNat 18490189340, Int.negSucc 28941898825
],
  [
    Int.negSucc 9064323451014, Int.ofNat 10430872476481, Int.ofNat 3947210243642, Int.negSucc 10582434237442, Int.ofNat 6708750442449, Int.negSucc 476866967754, Int.negSucc 1816265961317, Int.ofNat 922314655756,
    Int.ofNat 134739738571, Int.negSucc 311195956824, Int.ofNat 114572051123, Int.ofNat 7008976318, Int.negSucc 22100591662, Int.ofNat 9869857971, Int.negSucc 2527628626, Int.ofNat 428121380,
    Int.negSucc 54808242, Int.ofNat 4460851, Int.negSucc 1265875, Int.ofNat 3665866, Int.ofNat 4079369, Int.negSucc 8395070, Int.negSucc 189372, Int.ofNat 7797376,
    Int.negSucc 3132928, Int.negSucc 3978546, Int.ofNat 3026807, Int.ofNat 997681, Int.negSucc 1475292, Int.ofNat 51878, Int.ofNat 400897, Int.negSucc 135027,
    Int.negSucc 22322, Int.ofNat 34999, Int.negSucc 23881, Int.ofNat 8165, Int.negSucc 3797, Int.ofNat 7540, Int.ofNat 4772, Int.negSucc 14993,
    Int.negSucc 8065, Int.negSucc 4006, Int.ofNat 85604, Int.negSucc 30419, Int.negSucc 250327, Int.ofNat 2019734, Int.negSucc 12188720, Int.ofNat 35330059,
    Int.negSucc 37476984, Int.negSucc 62349880, Int.ofNat 280110184, Int.negSucc 429448897, Int.ofNat 238573337, Int.ofNat 304027514, Int.negSucc 859547278, Int.ofNat 1098033417
],
  [
    Int.negSucc 78199126303439, Int.ofNat 104813430100192, Int.ofNat 7247706245893, Int.negSucc 88855822818043, Int.ofNat 86111097245711, Int.negSucc 30176854954591, Int.negSucc 12682201385587, Int.ofNat 17518621516140,
    Int.negSucc 5207049317466, Int.negSucc 2344525252512, Int.ofNat 2591684362327, Int.negSucc 973607386158, Int.ofNat 151695801900, Int.ofNat 15506362596, Int.negSucc 13193800678, Int.ofNat 3282733753,
    Int.negSucc 605140973, Int.negSucc 3967074, Int.ofNat 5826080, Int.ofNat 71164202, Int.ofNat 101170827, Int.negSucc 118642304, Int.negSucc 102680752, Int.ofNat 138565795,
    Int.ofNat 41333540, Int.negSucc 105462000, Int.ofNat 11740731, Int.ofNat 50157355, Int.negSucc 26775452, Int.negSucc 9404942, Int.ofNat 16237417, Int.negSucc 5358476,
    Int.negSucc 3113155, Int.ofNat 3815879, Int.negSucc 1386907, Int.negSucc 168446, Int.ofNat 481263, Int.negSucc 449577, Int.ofNat 373096, Int.ofNat 73101,
    Int.negSucc 584268, Int.negSucc 123768, Int.ofNat 1019687, Int.ofNat 1660185, Int.negSucc 8724953, Int.ofNat 37414834, Int.negSucc 142226835, Int.ofNat 248326564,
    Int.ofNat 141910157, Int.negSucc 1560799776, Int.ofNat 3198567990, Int.negSucc 2591795323, Int.negSucc 1645589112, Int.ofNat 7054826624, Int.negSucc 9569726843, Int.ofNat 8588762968
],
  [
    Int.ofNat 87130109915385, Int.negSucc 109395951099401, Int.negSucc 21430674040694, Int.ofNat 100215077304222, Int.negSucc 81880846368839, Int.ofNat 20651128212562, Int.ofNat 15608642610061, Int.negSucc 14757950768674,
    Int.ofNat 2637387367935, Int.ofNat 2774701819480, Int.negSucc 2085902463184, Int.ofNat 568833216149, Int.ofNat 1685674106, Int.negSucc 51977536149, Int.ofNat 18993252116, Int.negSucc 3866729766,
    Int.ofNat 597675011, Int.negSucc 14173313, Int.ofNat 694401, Int.negSucc 53132155, Int.negSucc 73152517, Int.ofNat 92590140, Int.ofNat 65606924, Int.negSucc 103211412,
    Int.negSucc 20231349, Int.ofNat 74432939, Int.negSucc 13298663, Int.negSucc 33437561, Int.ofNat 19920276, Int.ofNat 5497263, Int.negSucc 11089243, Int.ofNat 3938537,
    Int.ofNat 1952151, Int.negSucc 2622858, Int.ofNat 995821, Int.ofNat 146259, Int.negSucc 333923, Int.ofNat 181444, Int.negSucc 225846, Int.ofNat 270345,
    Int.ofNat 353004, Int.negSucc 597829, Int.negSucc 1464881, Int.ofNat 3104036, Int.negSucc 2852995, Int.negSucc 14372276, Int.ofNat 197431731, Int.negSucc 796729893,
    Int.ofNat 1383363982, Int.negSucc 58183314, Int.negSucc 4771741556, Int.ofNat 10415214320, Int.negSucc 10034466548, Int.negSucc 3903413, Int.ofNat 14337492547, Int.negSucc 23301019836
],
  [
    Int.ofNat 36787022203109, Int.negSucc 50320048325880, Int.negSucc 1577663271827, Int.ofNat 41632946274417, Int.negSucc 42438644016615, Int.ofNat 15978444342632, Int.ofNat 5760854927868, Int.negSucc 8894873808297,
    Int.ofNat 2885719513713, Int.ofNat 1078965223460, Int.negSucc 1328459851270, Int.ofNat 528600484330, Int.negSucc 94744865451, Int.negSucc 2535611145, Int.ofNat 5618318699, Int.negSucc 1516484933,
    Int.ofNat 292777271, Int.ofNat 4837653, Int.negSucc 3841845, Int.negSucc 35793513, Int.negSucc 51421351, Int.ofNat 57713586, Int.ofNat 54973550, Int.negSucc 68624671,
    Int.negSucc 24508551, Int.ofNat 53650572, Int.negSucc 4091326, Int.negSucc 26209860, Int.ofNat 13366798, Int.ofNat 5093469, Int.negSucc 8498705, Int.ofNat 2799222,
    Int.ofNat 1686898, Int.negSucc 2042523, Int.ofNat 723969, Int.ofNat 102052, Int.negSucc 263168, Int.ofNat 248786, Int.negSucc 199684, Int.negSucc 53546,
    Int.ofNat 323657, Int.ofNat 61112, Int.negSucc 521896, Int.negSucc 907237, Int.ofNat 4622400, Int.negSucc 19375705, Int.ofNat 71757221, Int.negSucc 119469721,
    Int.negSucc 92497556, Int.ofNat 818497305, Int.negSucc 1614024691, Int.ofNat 1224599718, Int.ofNat 985621807, Int.negSucc 3682196513, Int.ofNat 4809005980, Int.negSucc 4179974503
],
  [
    Int.negSucc 93818248531445, Int.ofNat 123032814717015, Int.ofNat 13604360123657, Int.negSucc 107048949130273, Int.ofNat 98140670429347, Int.negSucc 31435452305751, Int.negSucc 15759096960687, Int.ofNat 19267508752556,
    Int.negSucc 5083586277116, Int.negSucc 2872817849246, Int.ofNat 2814760778091, Int.negSucc 978451431409, Int.ofNat 119253806172, Int.ofNat 31358271051, Int.negSucc 17406870414, Int.ofNat 4015375769,
    Int.negSucc 698099230, Int.ofNat 1873337, Int.ofNat 4565455, Int.ofNat 75601225, Int.ofNat 107133673, Int.negSucc 127814445, Int.negSucc 105838479, Int.ofNat 147869409,
    Int.ofNat 40470258, Int.negSucc 111116635, Int.ofNat 14050083, Int.ofNat 52082162, Int.negSucc 28431866, Int.negSucc 9450143, Int.ofNat 16849156, Int.negSucc 5702640,
    Int.negSucc 3131760, Int.ofNat 3982369, Int.negSucc 1482123, Int.negSucc 185717, Int.ofNat 507001, Int.negSucc 410518, Int.ofNat 372288, Int.negSucc 81827,
    Int.negSucc 563472, Int.ofNat 202888, Int.ofNat 1364298, Int.negSucc 319373, Int.negSucc 4568400, Int.ofNat 31997845, Int.negSucc 188255414, Int.ofNat 539614642,
    Int.negSucc 549742887, Int.negSucc 1027202242, Int.ofNat 4387466997, Int.negSucc 6610812557, Int.ofNat 3569801705, Int.ofNat 4769696262, Int.negSucc 13157463117, Int.ofNat 16676599246
],
  [
    Int.ofNat 38815551003962, Int.negSucc 46544555492962, Int.negSucc 13506956444293, Int.ofNat 45004762313703, Int.negSucc 32306422840227, Int.ofNat 5351079845342, Int.ofNat 7393675285774, Int.negSucc 5162253802755,
    Int.ofNat 234931346905, Int.ofNat 1285628334402, Int.negSucc 692099338393, Int.ofNat 100572008526, Int.ofNat 51339710618, Int.negSucc 33443574692, Int.ofNat 9733723650, Int.negSucc 1783665043,
    Int.ofNat 245657502, Int.negSucc 12377569, Int.ofNat 2711455, Int.negSucc 17243054, Int.negSucc 22151632, Int.ofNat 32838412, Int.ofNat 14343356, Int.negSucc 33880511,
    Int.ofNat 368199, Int.ofNat 21849791, Int.negSucc 7407469, Int.negSucc 8564083, Int.ofNat 6530318, Int.ofNat 986946, Int.negSucc 3002061, Int.ofNat 1136880,
    Int.ofNat 440454, Int.negSucc 660421, Int.ofNat 269318, Int.ofNat 37449, Int.negSucc 77240, Int.ofNat 825, Int.negSucc 50227, Int.ofNat 167111,
    Int.ofNat 82210, Int.negSucc 330969, Int.negSucc 652096, Int.ofNat 1960370, Int.negSucc 2900292, Int.negSucc 2301794, Int.ofNat 87357337, Int.negSucc 401144572,
    Int.ofNat 782496132, Int.negSucc 266891843, Int.negSucc 2143462388, Int.ofNat 5337880952, Int.negSucc 5762110594, Int.ofNat 1047902231, Int.ofNat 6463112259, Int.negSucc 11541230351
],
  [
    Int.ofNat 71050724987672, Int.negSucc 95611295149641, Int.negSucc 5899369568171, Int.ofNat 80670460463116, Int.negSucc 78961825869066, Int.ofNat 28085940998001, Int.ofNat 11445735621014, Int.negSucc 16161908980124,
    Int.ofNat 4894577292544, Int.ofNat 2121042379431, Int.negSucc 2395590871561, Int.ofNat 911011135248, Int.negSucc 146579031049, Int.negSucc 12307320992, Int.ofNat 11767462708, Int.negSucc 2972168641,
    Int.ofNat 552711411, Int.ofNat 4588785, Int.negSucc 5568616, Int.negSucc 65630372, Int.negSucc 93168869, Int.ofNat 108495983, Int.ofNat 95421485, Int.negSucc 126917212,
    Int.negSucc 39212732, Int.ofNat 97070541, Int.negSucc 10207211, Int.negSucc 46452481, Int.ofNat 24647805, Int.ofNat 8797080, Int.negSucc 15111589, Int.ofNat 4959790,
    Int.ofNat 2940652, Int.negSucc 3557723, Int.ofNat 1274190, Int.ofNat 162275, Int.negSucc 448509, Int.ofNat 429658, Int.negSucc 351537, Int.negSucc 99015,
    Int.ofNat 566744, Int.ofNat 164785, Int.negSucc 929411, Int.negSucc 1866013, Int.ofNat 8929251, Int.negSucc 36460155, Int.ofNat 128938789, Int.negSucc 194594749,
    Int.negSucc 235694363, Int.ofNat 1566497481, Int.negSucc 2879651076, Int.ofNat 1891523957, Int.ofNat 2322523185, Int.negSucc 7055963745, Int.ofNat 8602906306, Int.negSucc 7016023042
]
]

private def cd_HH_l3b_c4_fst_p2 : List (List Int) := [
  [
    Int.negSucc 91561131498562, Int.ofNat 116366740118916, Int.ofNat 19976722087628, Int.negSucc 105081438127244, Int.ofNat 88723902087308, Int.negSucc 24170968381381, Int.negSucc 16122036393348, Int.ofNat 16415324727345,
    Int.negSucc 3373420754678, Int.negSucc 2885561313611, Int.ofNat 2344998918896, Int.negSucc 696119800110, Int.ofNat 30757268036, Int.ofNat 48011069387, Int.negSucc 19141411499, Int.ofNat 4023678654,
    Int.negSucc 643272233, Int.ofNat 11026061, Int.ofNat 1017151, Int.ofNat 60629997, Int.ofNat 85075358, Int.negSucc 105179336, Int.negSucc 79287513, Int.ofNat 119277485,
    Int.ofNat 26723010, Int.negSucc 87325983, Int.ofNat 13839000, Int.ofNat 39732674, Int.negSucc 22783065, Int.negSucc 6723077, Int.ofNat 12892425, Int.negSucc 4562943,
    Int.negSucc 2257491, Int.ofNat 3070007, Int.negSucc 1187438, Int.negSucc 158178, Int.ofNat 395814, Int.negSucc 231657, Int.ofNat 263756, Int.negSucc 286548,
    Int.negSucc 377187, Int.ofNat 624751, Int.ofNat 1505709, Int.negSucc 3149259, Int.ofNat 2786376, Int.ofNat 15377560, Int.negSucc 205129429, Int.ofNat 822497158,
    Int.negSucc 1419082375, Int.ofNat 35580193, Int.ofNat 4951742435, Int.negSucc 10739342500, Int.ofNat 10280530147, Int.ofNat 118377444, Int.negSucc 14883184285, Int.ofNat 24074469141
],
  [
    Int.negSucc 13116322183110, Int.ofNat 20975705585305, Int.negSucc 4923162714815, Int.negSucc 14345591761859, Int.ofNat 20909147084481, Int.negSucc 11028588452191, Int.negSucc 1444542477204, Int.ofNat 5127892710384,
    Int.negSucc 2330885336982, Int.negSucc 316282181275, Int.ofNat 802274559166, Int.negSucc 400225158542, Int.ofNat 103867368804, Int.negSucc 13348545421, Int.negSucc 240427106, Int.ofNat 456173924,
    Int.negSucc 133061990, Int.negSucc 10268940, Int.ofNat 4848403, Int.ofNat 21538444, Int.ofNat 32980729, Int.negSucc 32205864, Int.negSucc 40623478, Int.ofNat 41487590,
    Int.ofNat 22009872, Int.negSucc 35064251, Int.negSucc 692627, Int.ofNat 18220043, Int.negSucc 7972887, Int.negSucc 3839827, Int.ofNat 5674274, Int.negSucc 1868070,
    Int.negSucc 1164727, Int.ofNat 1434444, Int.negSucc 513452, Int.negSucc 74192, Int.ofNat 195757, Int.negSucc 191593, Int.ofNat 137158, Int.ofNat 55698,
    Int.negSucc 200212, Int.negSucc 54393, Int.ofNat 201690, Int.ofNat 779152, Int.negSucc 3010857, Int.ofNat 10602951, Int.negSucc 28809312, Int.ofNat 14293020,
    Int.ofNat 155334582, Int.negSucc 496453398, Int.ofNat 627380470, Int.ofNat 11775240, Int.negSucc 1309856300, Int.ofNat 2202921371, Int.negSucc 1843685564, Int.ofNat 819613225
],
  [
    Int.ofNat 73570544066653, Int.negSucc 100504559914572, Int.negSucc 3393664527988, Int.ofNat 83286577920503, Int.negSucc 84620969562850, Int.ofNat 31715531639668, Int.ofNat 11554058545819, Int.negSucc 17702459789897,
    Int.ofNat 5708997153897, Int.ofNat 2165176904138, Int.negSucc 2644359322010, Int.ofNat 1048420641976, Int.negSucc 186516214281, Int.negSucc 5689010885, Int.ofNat 11311742318, Int.negSucc 3034218881,
    Int.ofNat 590517105, Int.ofNat 8198826, Int.negSucc 7221950, Int.negSucc 74519239, Int.negSucc 106350507, Int.ofNat 124101062, Int.ofNat 109063984, Int.negSucc 145798249,
    Int.negSucc 44460946, Int.ofNat 111448777, Int.negSucc 11928642, Int.negSucc 53233052, Int.ofNat 28126995, Int.ofNat 10135508, Int.negSucc 17145264, Int.ofNat 5560093,
    Int.ofNat 3313830, Int.negSucc 3991543, Int.ofNat 1445850, Int.ofNat 157942, Int.negSucc 498235, Int.ofNat 510573, Int.negSucc 401603, Int.negSucc 183005,
    Int.ofNat 624231, Int.ofNat 379479, Int.negSucc 815040, Int.negSucc 3256003, Int.ofNat 12382332, Int.negSucc 43847684, Int.ofNat 116698080, Int.negSucc 45410846,
    Int.negSucc 669689985, Int.ofNat 2058488666, Int.negSucc 2505398105, Int.negSucc 264574711, Int.ofNat 5667580956, Int.negSucc 9219849016, Int.ofNat 7486850068, Int.negSucc 3065852805
],
  [
    Int.negSucc 45574654470672, Int.ofNat 56143332116114, Int.ofNat 13158795594636, Int.negSucc 52597034449286, Int.ofNat 40776057698004, Int.negSucc 8905581677766, Int.negSucc 8382676085510, Int.ofNat 7024118929765,
    Int.negSucc 915656535699, Int.negSucc 1476718044387, Int.ofNat 974764295792, Int.negSucc 222421127256, Int.negSucc 25763593356, Int.ofNat 32251316553, Int.negSucc 10560869189, Int.ofNat 2052915679,
    Int.negSucc 303285864, Int.ofNat 9809057, Int.negSucc 899108, Int.ofNat 24191224, Int.ofNat 34089035, Int.negSucc 44517236, Int.negSucc 28750273, Int.ofNat 49480996,
    Int.ofNat 7025886, Int.negSucc 34703747, Int.ofNat 7391789, Int.ofNat 14864061, Int.negSucc 9144373, Int.negSucc 2149931, Int.ofNat 4677798, Int.negSucc 1818339,
    Int.negSucc 672091, Int.ofNat 1130071, Int.negSucc 495719, Int.negSucc 58788, Int.ofNat 151042, Int.negSucc 21514, Int.ofNat 76787, Int.negSucc 283903,
    Int.negSucc 63566, Int.ofNat 583595, Int.ofNat 823045, Int.negSucc 3357451, Int.ofNat 6079323, Int.negSucc 2972292, Int.negSucc 112492341, Int.ofNat 588274593,
    Int.negSucc 1258468470, Int.ofNat 696940401, Int.ofNat 2812446466, Int.negSucc 7955261410, Int.ofNat 9375463658, Int.negSucc 2905962664, Int.negSucc 8482924502, Int.ofNat 16657650640
],
  [
    Int.negSucc 96958038882019, Int.ofNat 123949989229423, Int.ofNat 19843152634949, Int.negSucc 111153622627187, Int.ofNat 95335096097341, Int.negSucc 26876224824766, Int.negSucc 16921443535651, Int.ofNat 17851408003770,
    Int.negSucc 3887762903888, Int.negSucc 3035835976275, Int.ofNat 2560282993361, Int.negSucc 787377347066, Int.ofNat 49254637075, Int.ofNat 47436013996, Int.negSucc 19849113719, Int.ofNat 4241877676,
    Int.negSucc 683537049, Int.ofNat 9346319, Int.ofNat 1653779, Int.ofNat 64508183, Int.ofNat 90294925, Int.negSucc 108192158, Int.negSucc 87735255, Int.ofNat 123486261,
    Int.ofNat 33244741, Int.negSucc 92285013, Int.ofNat 12035816, Int.ofNat 43093526, Int.negSucc 24007000, Int.negSucc 7583671, Int.ofNat 14235137, Int.negSucc 4996561,
    Int.negSucc 2643553, Int.ofNat 3453598, Int.negSucc 1270421, Int.negSucc 207525, Int.ofNat 450379, Int.negSucc 282553, Int.ofNat 303366, Int.negSucc 260360,
    Int.negSucc 490604, Int.ofNat 650654, Int.ofNat 1702596, Int.negSucc 3139342, Int.ofNat 2007376, Int.ofNat 19748690, Int.negSucc 228219863, Int.ofNat 883613102,
    Int.negSucc 1467433034, Int.negSucc 121066993, Int.ofNat 5496836811, Int.negSucc 11484651669, Int.ofNat 10587024037, Int.ofNat 807570767, Int.negSucc 16475373930, Int.ofNat 25980836310
],
  [
    Int.ofNat 128684258804320, Int.negSucc 161602522349235, Int.negSucc 31591499761611, Int.ofNat 148004852134704, Int.negSucc 120994198449721, Int.ofNat 30556395023333, Int.ofNat 23047447960619, Int.negSucc 21817239975296,
    Int.ofNat 3908083904971, Int.ofNat 4098286857356, Int.negSucc 3084724079984, Int.ofNat 842540097879, Int.ofNat 1705620082, Int.negSucc 76610747786, Int.ofNat 28032011655, Int.negSucc 5708978749,
    Int.ofNat 884797283, Int.negSucc 21526819, Int.ofNat 1426897, Int.negSucc 79949408, Int.negSucc 109155712, Int.ofNat 139965659, Int.ofNat 96237169, Int.negSucc 155122963,
    Int.negSucc 28093388, Int.ofNat 111112170, Int.negSucc 21043361, Int.negSucc 49649632, Int.ofNat 30053369, Int.ofNat 8157032, Int.negSucc 16585152, Int.ofNat 5794423,
    Int.ofNat 2947523, Int.negSucc 3855400, Int.ofNat 1445655, Int.ofNat 202976, Int.negSucc 480106, Int.ofNat 292625, Int.negSucc 344536, Int.ofNat 310622,
    Int.ofNat 558607, Int.negSucc 669877, Int.negSucc 2054869, Int.ofNat 3327063, Int.negSucc 1144608, Int.negSucc 27440432, Int.ofNat 277443891, Int.negSucc 1032231000,
    Int.ofNat 1638742546, Int.ofNat 347112123, Int.negSucc 6639025278, Int.ofNat 13315495832, Int.negSucc 11717286020, Int.negSucc 1901273048, Int.ofNat 19950480025, Int.negSucc 30552272301
],
  [
    Int.negSucc 96645764996587, Int.ofNat 107130525633011, Int.ofNat 49463055039656, Int.negSucc 113489245880150, Int.ofNat 63765990056402, Int.ofNat 2047783900595, Int.negSucc 20155759537268, Int.ofNat 7209836191960,
    Int.ofNat 3161490000391, Int.negSucc 3389734155087, Int.ofNat 771106262848, Int.ofNat 361686079106, Int.negSucc 330272934614, Int.ofNat 124408401114, Int.negSucc 29325420098, Int.ofNat 4690621579,
    Int.negSucc 515638062, Int.ofNat 52245813, Int.negSucc 15302485, Int.ofNat 9505392, Int.ofNat 4575730, Int.negSucc 27514228, Int.ofNat 22918873, Int.ofNat 15774780,
    Int.negSucc 28862653, Int.ofNat 1031735, Int.ofNat 15961103, Int.negSucc 6440646, Int.negSucc 3356145, Int.ofNat 3475064, Int.negSucc 961634, Int.negSucc 395498,
    Int.ofNat 614712, Int.negSucc 240985, Int.ofNat 13833, Int.negSucc 80788, Int.negSucc 33905, Int.ofNat 375898, Int.negSucc 96975, Int.negSucc 842942,
    Int.ofNat 97485, Int.ofNat 1797193, Int.ofNat 2167875, Int.negSucc 11281727, Int.ofNat 23021327, Int.negSucc 27162109, Int.negSucc 280557087, Int.ofNat 1704590196,
    Int.negSucc 3966818975, Int.ofNat 2899051774, Int.ofNat 7202521328, Int.negSucc 23435086300, Int.ofNat 29859211664, Int.negSucc 12388964332, Int.negSucc 21712117469, Int.ofNat 47526785492
],
  [
    Int.ofNat 38615152967031, Int.negSucc 29176115939356, Int.negSucc 44397011699156, Int.ofNat 47576515469874, Int.ofNat 464536409520, Int.negSucc 24739651638799, Int.ofNat 10774442347313, Int.ofNat 5901184779454,
    Int.negSucc 7095894191624, Int.ofNat 1650706319934, Int.ofNat 1172185073205, Int.negSucc 1096590798893, Int.ofNat 446894902972, Int.negSucc 113714206253, Int.ofNat 19635488246, Int.negSucc 2260190992,
    Int.ofNat 61120876, Int.negSucc 55691600, Int.ofNat 20282936, Int.ofNat 45017708, Int.ofNat 74279982, Int.negSucc 65906856, Int.negSucc 101994978, Int.ofNat 93949329,
    Int.ofNat 59345037, Int.negSucc 83840172, Int.negSucc 5858506, Int.ofNat 45220118, Int.negSucc 17333450, Int.negSucc 10582255, Int.ofNat 13131701, Int.negSucc 3689233,
    Int.negSucc 2809560, Int.ofNat 3089997, Int.negSucc 1119335, Int.negSucc 20698, Int.ofNat 396205, Int.negSucc 691821, Int.ofNat 364478, Int.ofNat 824328,
    Int.negSucc 446899, Int.negSucc 1791787, Int.negSucc 1468141, Int.ofNat 11886304, Int.negSucc 27564208, Int.ofNat 49710454, Int.ofNat 178908918, Int.negSucc 1476787717,
    Int.ofNat 3891181114, Int.negSucc 3762236366, Int.negSucc 4888135596, Int.ofNat 20832307338, Int.negSucc 29668616347, Int.ofNat 16343929413, Int.ofNat 14750829864, Int.negSucc 40116859349
]
]

private def cd_HH_l3b_c4_fst_p3 : List (List Int) := [
  [
    Int.negSucc 130255519766141, Int.ofNat 143667143969490, Int.ofNat 67960548146709, Int.negSucc 153067865955100, Int.ofNat 84577933977201, Int.ofNat 4003379235249, Int.negSucc 27295768866679, Int.ofNat 9257246951905,
    Int.ofNat 4557453426635, Int.negSucc 4575846618776, Int.ofNat 957835327102, Int.ofNat 538481278277, Int.negSucc 461858340248, Int.ofNat 171043923310, Int.negSucc 39942090312, Int.ofNat 6344900166,
    Int.negSucc 676676041, Int.ofNat 71772655, Int.negSucc 22165901, Int.ofNat 6244113, Int.negSucc 5755385, Int.negSucc 19191626, Int.ofNat 39226795, Int.negSucc 385541,
    Int.negSucc 37660683, Int.ofNat 15437335, Int.ofNat 16720625, Int.negSucc 13626923, Int.negSucc 1535874, Int.ofNat 5210104, Int.negSucc 2025867, Int.negSucc 210663,
    Int.ofNat 645733, Int.negSucc 406793, Int.ofNat 207662, Int.negSucc 178943, Int.negSucc 53692, Int.ofNat 494954, Int.negSucc 123350, Int.negSucc 1043975,
    Int.negSucc 37963, Int.ofNat 2394422, Int.ofNat 3176080, Int.negSucc 14926225, Int.ofNat 29348377, Int.negSucc 29963029, Int.negSucc 402185873, Int.ofNat 2336088641,
    Int.negSucc 5307710230, Int.ofNat 3614126847, Int.ofNat 10269795324, Int.negSucc 31997721846, Int.ofNat 39889007240, Int.negSucc 15442489426, Int.negSucc 30856757951, Int.ofNat 65405344138
],
  [
    Int.ofNat 322686489065085, Int.negSucc 382862868957056, Int.negSucc 119647112220558, Int.ofNat 374790775293813, Int.negSucc 260829107598451, Int.ofNat 37379905891817, Int.ofNat 62246164234137, Int.negSucc 40298878287557,
    Int.ofNat 238920901434, Int.ofNat 10754027841648, Int.negSucc 5301943040760, Int.ofNat 549219608942, Int.ofNat 521311804053, Int.negSucc 297157511973, Int.ofNat 83290323054, Int.negSucc 14954693438,
    Int.ofNat 1967436749, Int.negSucc 108155773, Int.ofNat 25615830, Int.negSucc 112521458, Int.negSucc 140201334, Int.ofNat 204195786, Int.ofNat 90279542, Int.negSucc 204605014,
    Int.negSucc 1807474, Int.ofNat 131819875, Int.negSucc 43428878, Int.negSucc 52185443, Int.ofNat 41150283, Int.ofNat 5277402, Int.negSucc 19937730, Int.ofNat 8266146,
    Int.ofNat 3153291, Int.negSucc 4902505, Int.ofNat 1824933, Int.ofNat 519348, Int.negSucc 638543, Int.negSucc 221765, Int.negSucc 304616, Int.ofNat 1849385,
    Int.ofNat 707954, Int.negSucc 4216872, Int.negSucc 6701340, Int.ofNat 24909474, Int.negSucc 43251603, Int.ofNat 13594640, Int.ofNat 873201977, Int.negSucc 4452873947,
    Int.ofNat 9362352404, Int.negSucc 4812213353, Int.negSucc 21819799296, Int.ofNat 60111327472, Int.negSucc 69721028309, Int.ofNat 20117569429, Int.ofNat 65554033253, Int.negSucc 126418648544
],
  [
    Int.negSucc 462039546245858, Int.ofNat 546832765503124, Int.ofNat 173797337315476, Int.negSucc 536874170459626, Int.ofNat 370855221370296, Int.negSucc 51102309527709, Int.negSucc 89410559905730, Int.ofNat 56815813548682,
    Int.ofNat 253235128903, Int.negSucc 15434351060968, Int.ofNat 7445236846684, Int.negSucc 691228316800, Int.negSucc 778031904733, Int.ofNat 431928061360, Int.negSucc 120055305110, Int.ofNat 21448392983,
    Int.negSucc 2811585038, Int.ofNat 160062881, Int.negSucc 38635274, Int.ofNat 161134975, Int.ofNat 199086721, Int.negSucc 298138677, Int.negSucc 119771916, Int.ofNat 296396436,
    Int.negSucc 8204841, Int.negSucc 187331283, Int.ofNat 67545569, Int.ofNat 72141932, Int.negSucc 59314393, Int.negSucc 6685997, Int.ofNat 27671922, Int.negSucc 11441051,
    Int.negSucc 4220587, Int.ofNat 6625083, Int.negSucc 2507349, Int.negSucc 673202, Int.ofNat 839622, Int.ofNat 342416, Int.ofNat 412799, Int.negSucc 2569333,
    Int.negSucc 953686, Int.ofNat 5737753, Int.ofNat 9313563, Int.negSucc 34091657, Int.ofNat 58637995, Int.negSucc 14665707, Int.negSucc 1216655340, Int.ofNat 6152149726,
    Int.negSucc 12864250719, Int.ofNat 6455998322, Int.ofNat 30349158880, Int.negSucc 82952664979, Int.ofNat 95711971945, Int.negSucc 26889297256, Int.negSucc 91237365730, Int.ofNat 174855099458
],
  [
    Int.ofNat 525464173089950, Int.negSucc 602454499501411, Int.negSucc 232798876168242, Int.ofNat 613756230975788, Int.negSucc 384752278901789, Int.ofNat 23987675993170, Int.ofNat 105568183791641, Int.negSucc 52086471491468,
    Int.negSucc 8610314717156, Int.ofNat 17976783874799, Int.negSucc 6355848894426, Int.negSucc 572048420906, Int.ofNat 1334114691968, Int.negSucc 582534039306, Int.ofNat 147832247502, Int.negSucc 24944913341,
    Int.ofNat 2990688598, Int.negSucc 229856302, Int.ofNat 62430211, Int.negSucc 111387415, Int.negSucc 118828755, Int.ofNat 226787931, Int.ofNat 8154559, Int.negSucc 194515421,
    Int.ofNat 73533862, Int.ofNat 95715738, Int.negSucc 74096117, Int.negSucc 22020524, Int.ofNat 39987780, Int.negSucc 5539818, Int.negSucc 12772633, Int.ofNat 7678701,
    Int.ofNat 809639, Int.negSucc 3305410, Int.ofNat 1411072, Int.ofNat 695013, Int.negSucc 445985, Int.negSucc 1253166, Int.ofNat 38365, Int.ofNat 3942899,
    Int.ofNat 298783, Int.negSucc 8743292, Int.negSucc 11671283, Int.ofNat 53421710, Int.negSucc 103445276, Int.ofNat 95094482, Int.ofNat 1511876044, Int.negSucc 8570372373,
    Int.ofNat 19220462337, Int.negSucc 12574100644, Int.negSucc 38398639633, Int.ofNat 117045047690, Int.negSucc 144161753567, Int.ofNat 53462002001, Int.ofNat 115520225973, Int.negSucc 240563208949
],
  [
    Int.negSucc 515912895076265, Int.ofNat 577592742198112, Int.ofNat 253710325814346, Int.negSucc 604874758210405, Int.ofNat 351280861878979, Int.ofNat 856744044968, Int.negSucc 106420540945743, Int.ofNat 42177410141704,
    Int.ofNat 14401958992894, Int.negSucc 17948402277070, Int.ofNat 4727705799968, Int.ofNat 1533855278745, Int.negSucc 1631384446073, Int.ofNat 637276248246, Int.negSucc 153228072692, Int.ofNat 24887015652,
    Int.negSucc 2783082420, Int.ofNat 260817895, Int.negSucc 76007569, Int.ofNat 57345030, Int.ofNat 35108720, Int.negSucc 137023440, Int.ofNat 88101368, Int.ofNat 80498102,
    Int.negSucc 118773334, Int.negSucc 4134110, Int.ofNat 69664163, Int.negSucc 23190669, Int.negSucc 19125661, Int.ofNat 14846690, Int.negSucc 544057, Int.negSucc 3565704,
    Int.ofNat 1691565, Int.ofNat 231155, Int.negSucc 196077, Int.negSucc 665209, Int.ofNat 56573, Int.ofNat 1770931, Int.negSucc 361580, Int.negSucc 4337854,
    Int.ofNat 45018, Int.ofNat 9697092, Int.ofNat 12203963, Int.negSucc 60002474, Int.ofNat 119894000, Int.negSucc 130652487, Int.negSucc 1565703308, Int.ofNat 9262880993,
    Int.negSucc 21256716878, Int.ofNat 14918395729, Int.ofNat 40068573575, Int.negSucc 127073450809, Int.ofNat 159862142112, Int.negSucc 63761066976, Int.negSucc 120525534019, Int.ofNat 258868780059
],
  [
    Int.ofNat 635993134533592, Int.negSucc 720434657378063, Int.negSucc 297564471809862, Int.ofNat 744278512809446, Int.negSucc 449049893618391, Int.ofNat 13718376251596, Int.ofNat 129498572539148, Int.negSucc 57415193593657,
    Int.negSucc 14144263343114, Int.ofNat 21934246317780, Int.negSucc 6737589738957, Int.negSucc 1304449034741, Int.ofNat 1816965249275, Int.negSucc 746119095745, Int.ofNat 184009209503, Int.negSucc 30446449144,
    Int.ofNat 3507260405, Int.negSucc 297353183, Int.ofNat 83944864, Int.negSucc 93438505, Int.negSucc 81821121, Int.ofNat 196718090, Int.negSucc 50469915, Int.negSucc 141858971,
    Int.ofNat 107797567, Int.ofNat 46855110, Int.negSucc 78182462, Int.ofNat 4601178, Int.ofNat 31732777, Int.negSucc 12713067, Int.negSucc 6536608, Int.ofNat 6802973,
    Int.negSucc 501007, Int.negSucc 2270997, Int.ofNat 941701, Int.ofNat 946310, Int.negSucc 362874, Int.negSucc 1904767, Int.ofNat 264629, Int.ofNat 5277286,
    Int.ofNat 192939, Int.negSucc 11975867, Int.negSucc 15194156, Int.ofNat 73334057, Int.negSucc 145368197, Int.ofNat 152925348, Int.ofNat 1951366258, Int.negSucc 11426359922,
    Int.ofNat 26077604356, Int.negSucc 18002848874, Int.negSucc 49868308179, Int.ofNat 156610092225, Int.negSucc 196033027025, Int.ofNat 76924787192, Int.ofNat 149907094698, Int.negSucc 319619999024
],
  [
    Int.negSucc 779949243521794, Int.ofNat 903962825799793, Int.ofNat 327936705922749, Int.negSucc 909394283395254, Int.ofNat 589637748337867, Int.negSucc 52737224146462, Int.negSucc 154723831647832, Int.ofNat 83595237071251,
    Int.ofNat 8588020059112, Int.negSucc 26453020105720, Int.ofNat 10484398995734, Int.ofNat 170541979834, Int.negSucc 1755467182073, Int.ofNat 818914220428, Int.negSucc 213772400417, Int.ofNat 36759722330,
    Int.negSucc 4516494605, Int.ofNat 311392300, Int.negSucc 80989826, Int.ofNat 185993755, Int.ofNat 213518405, Int.negSucc 352698541, Int.negSucc 78941486, Int.ofNat 321458754,
    Int.negSucc 57715771, Int.negSucc 181624569, Int.ofNat 94747162, Int.ofNat 58245874, Int.negSucc 66149387, Int.ofNat 1810459, Int.ofNat 26891129, Int.negSucc 14170958,
    Int.negSucc 3134826, Int.ofNat 7314698, Int.negSucc 2873833, Int.negSucc 1256871, Int.ofNat 1039980, Int.ofNat 1559386, Int.ofNat 148215, Int.negSucc 5875773,
    Int.negSucc 787044, Int.ofNat 13393661, Int.ofNat 17881484, Int.negSucc 80741293, Int.ofNat 155341491, Int.negSucc 138728712, Int.negSucc 2312906166, Int.ofNat 13032028387,
    Int.negSucc 29122429403, Int.ofNat 18825766262, Int.ofNat 58724876338, Int.negSucc 177906677662, Int.ofNat 218415253231, Int.negSucc 80106749580, Int.negSucc 176481060866, Int.ofNat 365952469155
],
  [
    Int.ofNat 842765825044564, Int.negSucc 980746567043681, Int.negSucc 347157446917289, Int.ofNat 981987301936392, Int.negSucc 644699728790448, Int.ofNat 63962511694296, Int.ofNat 166395542504145, Int.negSucc 92891115930116,
    Int.negSucc 7580511479084, Int.ofNat 28499925125354, Int.negSucc 11762188993447, Int.ofNat 93985597993, Int.ofNat 1804859706686, Int.negSucc 866183100894, Int.ofNat 228677431496, Int.negSucc 39607820939,
    Int.ofNat 4925421155, Int.negSucc 325299908, Int.ofNat 82096118, Int.negSucc 214958893, Int.negSucc 255730609, Int.ofNat 405796297, Int.ofNat 116056215, Int.negSucc 381416895,
    Int.ofNat 46974667, Int.ofNat 224315341, Int.negSucc 102625015, Int.negSucc 76636203, Int.ofNat 76973007, Int.ofNat 722630, Int.negSucc 32479531, Int.ofNat 16564439,
    Int.ofNat 3843385, Int.negSucc 8782688, Int.ofNat 3557909, Int.ofNat 1356517, Int.negSucc 1254891, Int.negSucc 1593998, Int.negSucc 221929, Int.ofNat 6439505,
    Int.ofNat 791347, Int.negSucc 14604620, Int.negSucc 19220175, Int.ofNat 87813101, Int.negSucc 169720785, Int.ofNat 155105574, Int.ofNat 2494260402, Int.negSucc 14120184953,
    Int.ofNat 31639333523, Int.negSucc 20634596927, Int.negSucc 63366697792, Int.ofNat 192845384068, Int.negSucc 237343428273, Int.ofNat 87824204479, Int.ofNat 190472141372, Int.negSucc 396312353430
]
]

private def cd_HH_l3b_c4_fst_p4 : List (List Int) := [
  [
    Int.negSucc 706791730716816, Int.ofNat 807025262842255, Int.ofNat 319135736784683, Int.negSucc 826086199873200, Int.ofNat 511207777913515, Int.negSucc 26466302443073, Int.negSucc 142639058672115, Int.ofNat 67927501127582,
    Int.ofNat 12981778806274, Int.negSucc 24236455639008, Int.ofNat 8181794507325, Int.ofNat 1003110252627, Int.negSucc 1871523225931, Int.ofNat 799156412149, Int.negSucc 200779865295, Int.ofNat 33661352242,
    Int.negSucc 3960146821, Int.ofNat 307442475, Int.negSucc 81013977, Int.ofNat 117064609, Int.ofNat 126306821, Int.negSucc 239109355, Int.negSucc 1119176, Int.ofNat 198440456,
    Int.negSucc 81584068, Int.negSucc 92488329, Int.ofNat 77937049, Int.ofNat 16450622, Int.negSucc 40180258, Int.ofNat 9931674, Int.ofNat 11429790, Int.negSucc 9851190,
    Int.ofNat 362357, Int.ofNat 4110235, Int.negSucc 2024973, Int.negSucc 1128721, Int.ofNat 717762, Int.ofNat 2161194, Int.negSucc 280076, Int.negSucc 6715044,
    Int.ofNat 214210, Int.ofNat 15159260, Int.ofNat 17478949, Int.negSucc 92106681, Int.ofNat 188507096, Int.negSucc 227753803, Int.negSucc 2261859358, Int.ofNat 13853779523,
    Int.negSucc 32359220324, Int.ofNat 23873525001, Int.ofNat 58238234284, Int.negSucc 190709141486, Int.ofNat 243832286763, Int.negSucc 102380321232, Int.negSucc 175139534837, Int.ofNat 385758056388
],
  [
    Int.ofNat 396171125738358, Int.negSucc 432297004950073, Int.negSucc 215131752519517, Int.ofNat 466315847880737, Int.negSucc 248371119696882, Int.negSucc 20346998441631, Int.ofNat 83942223764218, Int.negSucc 25156340782387,
    Int.negSucc 15845888770369, Int.ofNat 14010669942229, Int.negSucc 2403443860910, Int.negSucc 1964369213247, Int.ofNat 1512653504180, Int.negSucc 542134419588, Int.ofNat 124196126600, Int.negSucc 19445415437,
    Int.ofNat 1988658945, Int.negSucc 216787462, Int.ofNat 61981929, Int.ofNat 19979818, Int.ofNat 50959938, Int.negSucc 10154175, Int.negSucc 127421051, Int.ofNat 61653331,
    Int.ofNat 96933007, Int.negSucc 81273782, Int.negSucc 28688444, Int.ofNat 55315170, Int.negSucc 10925197, Int.negSucc 19254251, Int.ofNat 14106655, Int.ofNat 168917,
    Int.negSucc 4532713, Int.ofNat 1841836, Int.negSucc 236258, Int.ofNat 690306, Int.ofNat 20845, Int.negSucc 2237604, Int.ofNat 735933, Int.ofNat 5342770,
    Int.negSucc 1068135, Int.negSucc 12162782, Int.negSucc 11762692, Int.ofNat 74757322, Int.negSucc 162566722, Int.ofNat 245075756, Int.ofNat 1506437966, Int.negSucc 10352397014,
    Int.ofNat 25483579289, Int.negSucc 21425199047, Int.negSucc 39642001603, Int.ofNat 144021668756, Int.negSucc 193093758172, Int.ofNat 92590700390, Int.ofNat 119217342771, Int.negSucc 285189755276
],
  [
    Int.negSucc 141775220721174, Int.ofNat 141203972009525, Int.ofNat 101380053384756, Int.negSucc 169075693867038, Int.ofNat 63202454846522, Int.ofNat 30931848115845, Int.negSucc 32707656491615, Int.ofNat 315038316145,
    Int.ofNat 11420508347036, Int.negSucc 5287803929173, Int.negSucc 613780492988, Int.ofNat 1647759385268, Int.negSucc 853525599281, Int.ofNat 257394722611, Int.negSucc 52290997548, Int.ofNat 7358222968,
    Int.negSucc 535156645, Int.ofNat 99969480, Int.negSucc 28715997, Int.negSucc 80421737, Int.negSucc 111920760, Int.ofNat 136583109, Int.ofNat 122752319, Int.negSucc 168404428,
    Int.negSucc 47555527, Int.ofNat 131276514, Int.negSucc 16113441, Int.negSucc 65522277, Int.ofNat 33245609, Int.ofNat 16280476, Int.negSucc 20793588, Int.ofNat 3216405,
    Int.ofNat 5109298, Int.negSucc 3153034, Int.ofNat 728507, Int.negSucc 444436, Int.negSucc 136421, Int.ofNat 1738908, Int.negSucc 759684, Int.negSucc 3909285,
    Int.ofNat 1379640, Int.ofNat 9108017, Int.ofNat 6750012, Int.negSucc 55761731, Int.ofNat 129074648, Int.negSucc 232026106, Int.negSucc 856917181, Int.ofNat 7006378779,
    Int.negSucc 18399045848, Int.ofNat 17669115540, Int.ofNat 23406609979, Int.negSucc 98820273561, Int.ofNat 140328717617, Int.negSucc 76917647625, Int.negSucc 70334099506, Int.ofNat 190249046128
],
  [
    Int.negSucc 86310502289385, Int.ofNat 100796653153960, Int.ofNat 34922501224829, Int.negSucc 100525290266909, Int.ofNat 66680471735184, Int.negSucc 7117597706375, Int.negSucc 17004428351544, Int.ofNat 9727385354642,
    Int.ofNat 659349904271, Int.negSucc 2935706648264, Int.ofNat 1252694589976, Int.negSucc 36564141906, Int.negSucc 176326558741, Int.ofNat 87061746442, Int.negSucc 23210379803, Int.ofNat 4023187439,
    Int.negSucc 550916014, Int.ofNat 49377708, Int.negSucc 18973438, Int.ofNat 57096330, Int.ofNat 51105737, Int.negSucc 118797527, Int.ofNat 7994913, Int.ofNat 102141776,
    Int.negSucc 51038149, Int.negSucc 49200369, Int.ofNat 45383963, Int.ofNat 12873545, Int.negSucc 22974142, Int.negSucc 699418, Int.ofNat 8057924, Int.negSucc 994183,
    Int.negSucc 1924694, Int.ofNat 337907, Int.ofNat 307320, Int.ofNat 186255, Int.negSucc 211421, Int.negSucc 435602, Int.ofNat 286767, Int.ofNat 1545045,
    Int.negSucc 1005416, Int.negSucc 3798496, Int.negSucc 719209, Int.ofNat 22218296, Int.negSucc 58827491, Int.ofNat 138478128, Int.ofNat 95247481, Int.negSucc 2139332690,
    Int.ofNat 6797931808, Int.negSucc 8641620417, Int.negSucc 3637955035, Int.ofNat 31547608298, Int.negSucc 52718038538, Int.ofNat 38080626111, Int.ofNat 10864882086, Int.negSucc 55234811254
],
  [
    Int.ofNat 285633644421610, Int.negSucc 318618467953425, Int.negSucc 142573947142059, Int.ofNat 335082221718337, Int.negSucc 192259286197962, Int.negSucc 2540888390771, Int.ofNat 59164430697963, Int.negSucc 22593604108741,
    Int.negSucc 8486960321287, Int.ofNat 9972678315220, Int.negSucc 2494931636221, Int.negSucc 929689241255, Int.ofNat 929982460631, Int.negSucc 358301182440, Int.ofNat 85508734854, Int.negSucc 13795987606,
    Int.ofNat 1550725608, Int.negSucc 160547572, Int.ofNat 53055308, Int.negSucc 50316101, Int.negSucc 22348082, Int.ofNat 114162395, Int.negSucc 78720290, Int.negSucc 66009869,
    Int.ofNat 103894746, Int.ofNat 3471284, Int.negSucc 61217175, Int.ofNat 16432572, Int.ofNat 18493663, Int.negSucc 8740664, Int.negSucc 2103058, Int.ofNat 858423,
    Int.ofNat 396791, Int.ofNat 557204, Int.negSucc 703999, Int.ofNat 183834, Int.ofNat 270314, Int.negSucc 507164, Int.negSucc 7096, Int.ofNat 533937,
    Int.ofNat 900114, Int.negSucc 1102718, Int.negSucc 4903940, Int.ofNat 7984581, Int.negSucc 3623137, Int.negSucc 58453666, Int.ofNat 614011957, Int.negSucc 2308857192,
    Int.ofNat 3708473497, Int.ofNat 661178186, Int.negSucc 14732944222, Int.ofNat 29855285431, Int.negSucc 26594524751, Int.negSucc 3713258441, Int.ofNat 44278570170, Int.negSucc 68328217664
],
  [
    Int.negSucc 526564353502134, Int.ofNat 605405121175108, Int.ofNat 230226965220200, Int.negSucc 614754339809219, Int.ofNat 388778283154339, Int.negSucc 27026679246940, Int.negSucc 105433521617734, Int.ofNat 53286201667104,
    Int.ofNat 7892340007914, Int.negSucc 17967489120311, Int.ofNat 6548482951320, Int.ofNat 456229760098, Int.negSucc 1298002211234, Int.ofNat 575810035350, Int.negSucc 147159846210, Int.ofNat 24943776252,
    Int.negSucc 3008460784, Int.ofNat 234424270, Int.negSucc 69449400, Int.ofNat 125527659, Int.ofNat 118617072, Int.negSucc 239773966, Int.ofNat 3274657, Int.ofNat 194406598,
    Int.negSucc 84179836, Int.negSucc 91921506, Int.ofNat 80513925, Int.ofNat 21721868, Int.negSucc 44965526, Int.ofNat 4309655, Int.ofNat 16755363, Int.negSucc 7358495,
    Int.negSucc 2906875, Int.ofNat 3536355, Int.negSucc 765757, Int.negSucc 727638, Int.ofNat 327845, Int.ofNat 732820, Int.ofNat 221494, Int.negSucc 2278852,
    Int.negSucc 1437040, Int.ofNat 5337567, Int.ofNat 10728448, Int.negSucc 32733967, Int.ofNat 49861029, Int.ofNat 23617968, Int.negSucc 1365211146, Int.ofNat 6419783577,
    Int.negSucc 12738324601, Int.ofNat 4840217008, Int.ofNat 33743234442, Int.negSucc 85829365823, Int.ofNat 94235821460, Int.negSucc 19689978427, Int.negSucc 101275301977, Int.ofNat 184073757117
],
  [
    Int.ofNat 732533641417160, Int.negSucc 855056046694781, Int.negSucc 297065037312325, Int.ofNat 853113383063721, Int.negSucc 565307319953317, Int.ofNat 60160083594171, Int.ofNat 144100038033504, Int.negSucc 82411694104879,
    Int.negSucc 5470314266976, Int.ofNat 24707763567265, Int.negSucc 10501670359058, Int.ofNat 261798756555, Int.ofNat 1509055971048, Int.negSucc 740719343719, Int.ofNat 197262212339, Int.negSucc 34350782944,
    Int.ofNat 4302592265, Int.negSucc 281470527, Int.ofNat 74391683, Int.negSucc 200451786, Int.negSucc 228898264, Int.ofNat 366701496, Int.ofNat 103067069, Int.negSucc 339206746,
    Int.ofNat 41648599, Int.ofNat 199795802, Int.negSucc 92422257, Int.negSucc 70583797, Int.ofNat 71748602, Int.ofNat 2433207, Int.negSucc 32176083, Int.ofNat 14581998,
    Int.ofNat 5033791, Int.negSucc 8121829, Int.ofNat 2772659, Int.ofNat 1218466, Int.negSucc 1058247, Int.negSucc 980988, Int.negSucc 401018, Int.ofNat 4442596,
    Int.ofNat 1502122, Int.negSucc 10350874, Int.negSucc 16056774, Int.ofNat 61968727, Int.negSucc 110290892, Int.ofNat 52196651, Int.ofNat 2067755666, Int.negSucc 10785623077,
    Int.ofNat 23008285489, Int.negSucc 12561500697, Int.negSucc 51885078419, Int.ofNat 146020297400, Int.negSucc 171694076029, Int.ofNat 52873212128, Int.ofNat 155775712343, Int.negSucc 305412490676
],
  [
    Int.negSucc 638968622918612, Int.ofNat 742836700856699, Int.ofNat 264550990564226, Int.negSucc 744636880276497, Int.ofNat 487387200371865, Int.negSucc 47213170236948, Int.negSucc 126288335232101, Int.ofNat 69953074531167,
    Int.ofNat 6050104396044, Int.negSucc 21612163249961, Int.ofNat 8832030499785, Int.negSucc 18030582693, Int.negSucc 1385807666455, Int.ofNat 660217151368, Int.negSucc 173813159827, Int.ofNat 30056493271,
    Int.negSucc 3709779105, Int.ofNat 246232048, Int.negSucc 62798385, Int.ofNat 152215381, Int.ofNat 178262247, Int.negSucc 279764528, Int.negSucc 81269720, Int.ofNat 258633892,
    Int.negSucc 28988968, Int.negSucc 151929667, Int.ofNat 68692899, Int.ofNat 52266050, Int.negSucc 53523096, Int.ofNat 42944, Int.ofNat 23405899, Int.negSucc 12294260,
    Int.negSucc 2987316, Int.ofNat 6648571, Int.negSucc 2559538, Int.negSucc 1143146, Int.ofNat 980768, Int.ofNat 1252546, Int.ofNat 152139, Int.negSucc 5000772,
    Int.negSucc 702274, Int.ofNat 11580535, Int.ofNat 15137955, Int.negSucc 69429332, Int.ofNat 134490884, Int.negSucc 125627897, Int.negSucc 1954521821, Int.ofNat 11114905864,
    Int.negSucc 24964565436, Int.ofNat 16400291384, Int.ofNat 49722161979, Int.negSucc 151904222819, Int.ofNat 187373273097, Int.negSucc 69925943531, Int.negSucc 149339570422, Int.ofNat 311778303212
]
]

private def cd_HH_l3b_c4_fst_p5 : List (List Int) := [
  [
    Int.ofNat 293877645692869, Int.negSucc 321446668687621, Int.negSucc 158183662304606, Int.ofNat 345775356055367, Int.negSucc 185719088858698, Int.negSucc 13708727197959, Int.ofNat 62094187297063, Int.negSucc 19165022526293,
    Int.negSucc 11405368112026, Int.ofNat 10362650918499, Int.negSucc 1861305236331, Int.negSucc 1404495167792, Int.ofNat 1104432346142, Int.negSucc 398519496816, Int.ofNat 91681328764, Int.negSucc 14412394288,
    Int.ofNat 1462041144, Int.negSucc 152584278, Int.ofNat 41797517, Int.ofNat 26324067, Int.ofNat 46251319, Int.negSucc 37858619, Int.negSucc 83454806, Int.ofNat 71035575,
    Int.ofNat 50259526, Int.negSucc 69748195, Int.negSucc 6217331, Int.ofNat 41594209, Int.negSucc 13374373, Int.negSucc 13922826, Int.ofNat 11325390, Int.ofNat 554757,
    Int.negSucc 3544268, Int.ofNat 926735, Int.ofNat 57262, Int.ofNat 673174, Int.negSucc 136582, Int.negSucc 1811179, Int.ofNat 602898, Int.ofNat 4637368,
    Int.negSucc 977810, Int.negSucc 10765227, Int.negSucc 9763793, Int.ofNat 65559975, Int.negSucc 144640306, Int.ofNat 228425097, Int.ofNat 1248684326, Int.negSucc 8887155513,
    Int.ofNat 22190413179, Int.negSucc 19252546873, Int.negSucc 33109326268, Int.ofNat 124023118146, Int.negSucc 168418064751, Int.ofNat 83404850113, Int.ofNat 99480514415, Int.negSucc 244032105226
],
  [
    Int.ofNat 173910123847043, Int.negSucc 231673262468958, Int.negSucc 18710012634994, Int.ofNat 197864252283590, Int.negSucc 188763758138607, Int.ofNat 64532246780658, Int.ofNat 28536542239230, Int.negSucc 38022219296420,
    Int.ofNat 10922381825924, Int.ofNat 5278854085043, Int.negSucc 5621993872026, Int.ofNat 2068599148231, Int.negSucc 304846394776, Int.negSucc 41208528369, Int.ofNat 30166659974, Int.negSucc 7311507770,
    Int.ofNat 1387512339, Int.negSucc 15806538, Int.ofNat 1574989, Int.negSucc 196276435, Int.negSucc 248515892, Int.ofNat 353883942, Int.ofNat 192813796, Int.negSucc 378749393,
    Int.negSucc 27170337, Int.ofNat 259413236, Int.negSucc 70792535, Int.negSucc 113036896, Int.ofNat 76338242, Int.ofNat 20444656, Int.negSucc 40189751, Int.ofNat 10583051,
    Int.ofNat 8311822, Int.negSucc 7357302, Int.ofNat 2165735, Int.negSucc 62126, Int.negSucc 596536, Int.ofNat 1641959, Int.negSucc 1098081, Int.negSucc 2745089,
    Int.ofNat 2293689, Int.ofNat 6575715, Int.ofNat 1036946, Int.negSucc 40619599, Int.ofNat 109085182, Int.negSucc 263202274, Int.negSucc 112856184, Int.ofNat 3728429382,
    Int.negSucc 12224751697, Int.ofNat 16101202793, Int.ofNat 5210420513, Int.negSucc 55406891199, Int.ofNat 95009334164, Int.negSucc 70985044226, Int.negSucc 15628423809, Int.ofNat 95460726311
],
  [
    Int.negSucc 515696792782527, Int.ofNat 610932729789986, Int.ofNat 192914473555002, Int.negSucc 599138479231778, Int.ofNat 415035320296296, Int.negSucc 58027037154552, Int.negSucc 99708013654139, Int.ofNat 63782676778750,
    Int.ofNat 62312818033, Int.negSucc 17238037523202, Int.ofNat 8383877613283, Int.negSucc 815188792619, Int.negSucc 854318648385, Int.ofNat 479311351548, Int.negSucc 133648318534, Int.ofNat 23897522717,
    Int.negSucc 3187967029, Int.ofNat 195957427, Int.negSucc 55085778, Int.ofNat 218252874, Int.ofNat 248010974, Int.negSucc 414812086, Int.negSucc 111334875, Int.ofNat 396302206,
    Int.negSucc 58749997, Int.negSucc 235756973, Int.ofNat 112545711, Int.ofNat 85669689, Int.negSucc 82573113, Int.negSucc 8279948, Int.ofNat 36351305, Int.negSucc 11989478,
    Int.negSucc 6594290, Int.ofNat 6839381, Int.negSucc 2008450, Int.negSucc 417379, Int.ofNat 566573, Int.negSucc 313457, Int.ofNat 771487, Int.negSucc 341098,
    Int.negSucc 2184621, Int.ofNat 418960, Int.ofNat 7464428, Int.negSucc 2681085, Int.negSucc 21334851, Int.ofNat 160796318, Int.negSucc 972226664, Int.ofNat 2834290929,
    Int.negSucc 3005912258, Int.negSucc 5064676704, Int.ofNat 22677544070, Int.negSucc 34834136137, Int.ofNat 19693799552, Int.ofNat 23685056500, Int.negSucc 68216934787, Int.ofNat 87529610121
],
  [
    Int.ofNat 553565695320830, Int.negSucc 627922840896321, Int.negSucc 257449197968595, Int.ofNat 647680543868980, Int.negSucc 392475316384942, Int.ofNat 13423448434799, Int.ofNat 112556796460355, Int.negSucc 50518834383299,
    Int.negSucc 11960197474863, Int.ofNat 19084188806843, Int.negSucc 5962021848999, Int.negSucc 1074410606342, Int.ofNat 1561472293093, Int.negSucc 645390384577, Int.ofNat 159659088325, Int.negSucc 26456934401,
    Int.ofNat 3087911920, Int.negSucc 273136454, Int.ofNat 84630052, Int.negSucc 112325037, Int.negSucc 86400410, Int.ofNat 230048094, Int.negSucc 66471146, Int.negSucc 164560590,
    Int.ofNat 133037093, Int.ofNat 54711945, Int.negSucc 95798700, Int.ofNat 1757742, Int.ofNat 40399746, Int.negSucc 10159843, Int.negSucc 10886736, Int.ofNat 5149228,
    Int.ofNat 1742365, Int.negSucc 1638276, Int.negSucc 38998, Int.ofNat 613813, Int.negSucc 3185, Int.negSucc 961141, Int.negSucc 91225, Int.ofNat 2133269,
    Int.ofNat 1439624, Int.negSucc 4846121, Int.negSucc 10827986, Int.ofNat 30628439, Int.negSucc 43775473, Int.negSucc 40052915, Int.ofNat 1372137946, Int.negSucc 6254246963,
    Int.ofNat 12111962761, Int.negSucc 3897420690, Int.negSucc 33753651873, Int.ofNat 83259448164, Int.negSucc 89298642692, Int.ofNat 15473800982, Int.ofNat 101375658860, Int.negSucc 180083484000
],
  [
    Int.negSucc 451970454407564, Int.ofNat 497170345224795, Int.ofNat 238219022482471, Int.negSucc 531326870105799, Int.ofNat 290947395705666, Int.ofNat 16182098462812, Int.negSucc 94942295477880, Int.ofNat 31270802326162,
    Int.ofNat 16352986841265, Int.negSucc 15882509157841, Int.ofNat 3168829906088, Int.ofNat 1964048681477, Int.negSucc 1633788542263, Int.ofNat 599757841079, Int.negSucc 139372130992, Int.ofNat 22062337168,
    Int.negSucc 2302466538, Int.ofNat 250357045, Int.negSucc 79994594, Int.ofNat 4319062, Int.negSucc 50304169, Int.negSucc 17431814, Int.ofNat 153687764, Int.negSucc 59077544,
    Int.negSucc 122811825, Int.ofNat 89466118, Int.ofNat 43225522, Int.negSucc 59085927, Int.ofNat 2695040, Int.ofNat 19111759, Int.negSucc 8638117, Int.negSucc 60947,
    Int.ofNat 1680991, Int.negSucc 1466132, Int.ofNat 1157269, Int.negSucc 831740, Int.negSucc 174175, Int.ofNat 1686155, Int.negSucc 403892, Int.negSucc 3445139,
    Int.negSucc 576864, Int.ofNat 8421180, Int.ofNat 11815959, Int.negSucc 52088272, Int.ofNat 99786428, Int.negSucc 90781736, Int.negSucc 1474713906, Int.ofNat 8337753437,
    Int.negSucc 18656563618, Int.ofNat 12095793060, Int.ofNat 37552196298, Int.negSucc 113951496533, Int.ofNat 140085830751, Int.negSucc 51714318874, Int.negSucc 112560085524, Int.ofNat 234023087838
],
  [
    Int.ofNat 248074335200471, Int.negSucc 273269430261235, Int.negSucc 130036086793552, Int.ofNat 291541497203008, Int.negSucc 160459117971141, Int.negSucc 8115008355767, Int.ofNat 51977260522038, Int.negSucc 17433089678662,
    Int.negSucc 8756176182005, Int.ofNat 8670125767053, Int.negSucc 1766031185751, Int.negSucc 1054486266771, Int.ofNat 888311240840, Int.negSucc 327343878090, Int.ofNat 76276793790, Int.negSucc 12124861239,
    Int.ofNat 1207936934, Int.negSucc 120005329, Int.ofNat 35099955, Int.ofNat 34951858, Int.ofNat 61964716, Int.negSucc 84154379, Int.negSucc 68171164, Int.ofNat 116996932,
    Int.ofNat 15336332, Int.negSucc 87704075, Int.ofNat 17449570, Int.ofNat 40109851, Int.negSucc 18218105, Int.negSucc 10662774, Int.ofNat 8504512, Int.ofNat 638862,
    Int.negSucc 1557746, Int.negSucc 13309, Int.negSucc 221572, Int.ofNat 899573, Int.negSucc 258411, Int.negSucc 1363959, Int.ofNat 397082, Int.ofNat 3643443,
    Int.negSucc 128473, Int.negSucc 9227617, Int.negSucc 9344098, Int.ofNat 55349876, Int.negSucc 118086311, Int.ofNat 171415556, Int.ofNat 1166277935, Int.negSucc 7798113666,
    Int.ofNat 18957829770, Int.negSucc 15461725249, Int.negSucc 30642871981, Int.ofNat 108347829683, Int.negSucc 143661644851, Int.ofNat 67058090062, Int.ofNat 91674188997, Int.negSucc 215197133284
],
  [
    Int.ofNat 58071645066757, Int.negSucc 63672261220039, Int.negSucc 31006473030778, Int.ofNat 68337526650245, Int.negSucc 36945123958790, Int.negSucc 2566095731455, Int.ofNat 12318472574973, Int.negSucc 3855447446717,
    Int.negSucc 2265199638594, Int.ofNat 2099238591606, Int.negSucc 405730765309, Int.negSucc 262037635801, Int.ofNat 214018117560, Int.negSucc 78078420618, Int.ofNat 18022402655, Int.negSucc 2802102546,
    Int.ofNat 378175131, Int.negSucc 57367951, Int.ofNat 23764137, Int.negSucc 56194148, Int.negSucc 43002614, Int.ofNat 138326181, Int.negSucc 43889429, Int.negSucc 113673090,
    Int.ofNat 91289152, Int.ofNat 43553332, Int.negSucc 65224827, Int.negSucc 3606235, Int.ofNat 24386546, Int.negSucc 1961875, Int.negSucc 4932196, Int.negSucc 879125,
    Int.ofNat 1017874, Int.ofNat 1301607, Int.negSucc 827047, Int.negSucc 520219, Int.ofNat 542403, Int.ofNat 490021, Int.negSucc 239046, Int.negSucc 2308357,
    Int.ofNat 880292, Int.ofNat 6002380, Int.ofNat 2707293, Int.negSucc 34612912, Int.ofNat 85596037, Int.negSucc 179662165, Int.negSucc 342239118, Int.ofNat 3851340031,
    Int.negSucc 11020988595, Int.ofNat 12198902181, Int.ofNat 10200897161, Int.negSucc 55437305339, Int.ofNat 84815450670, Int.negSucc 53621106833, Int.negSucc 30369347829, Int.ofNat 102268325902
],
  [
    Int.negSucc 364108025249055, Int.ofNat 419808870060835, Int.ofNat 157066678987569, Int.negSucc 424909005877323, Int.ofNat 271064756858341, Int.negSucc 20712938996792, Int.negSucc 72700589871921, Int.ofNat 37594437195202,
    Int.ofNat 4984424859481, Int.negSucc 12422043542403, Int.ofNat 4665849431485, Int.ofNat 230723877655, Int.negSucc 869880060236, Int.ofNat 392618501432, Int.negSucc 101066742487, Int.ofNat 17189455406,
    Int.negSucc 2136019116, Int.ofNat 178324985, Int.negSucc 59817950, Int.ofNat 127686070, Int.ofNat 110560423, Int.negSucc 251233385, Int.ofNat 21786862, Int.ofNat 203482758,
    Int.negSucc 106544645, Int.negSucc 93047542, Int.ofNat 93136188, Int.ofNat 21709251, Int.negSucc 48387767, Int.ofNat 1760566, Int.ofNat 17722413, Int.negSucc 4432172,
    Int.negSucc 4096481, Int.ofNat 2012546, Int.ofNat 253166, Int.negSucc 173140, Int.negSucc 135697, Int.negSucc 235667, Int.ofNat 489263, Int.ofNat 1054364,
    Int.negSucc 2187808, Int.negSucc 2508077, Int.ofNat 4417912, Int.ofNat 14065958, Int.negSucc 55727080, Int.ofNat 201014633, Int.negSucc 548361585, Int.ofNat 267492077,
    Int.ofNat 2960824322, Int.negSucc 9415792083, Int.ofNat 11825208118, Int.ofNat 422346444, Int.negSucc 25180710962, Int.ofNat 42232066487, Int.negSucc 35463096038, Int.ofNat 15983561642
]
]

private def cd_HH_l3b_c4_fst_p6 : List (List Int) := [
  [
    Int.ofNat 598693992349805, Int.negSucc 701253636660853, Int.negSucc 238405563284654, Int.ofNat 696838707245885, Int.negSucc 466632833763717, Int.ofNat 53431766209000, Int.ofNat 117277178840954, Int.negSucc 68913864537640,
    Int.negSucc 3429360792251, Int.ofNat 20136469097942, Int.negSucc 8844209549754, Int.ofNat 382739959702, Int.ofNat 1177402813702, Int.negSucc 593998797005, Int.ofNat 159811633405, Int.negSucc 27992747406,
    Int.ofNat 3547637347, Int.negSucc 238559638, Int.ofNat 71457578, Int.negSucc 191629808, Int.negSucc 196140633, Int.ofNat 339314382, Int.ofNat 67770776, Int.negSucc 298334290,
    Int.ofNat 58560522, Int.ofNat 168904692, Int.negSucc 93166505, Int.negSucc 59991431, Int.ofNat 69287350, Int.ofNat 3855842, Int.negSucc 32602698, Int.ofNat 11429997,
    Int.ofNat 7044839, Int.negSucc 6810228, Int.ofNat 1353523, Int.ofNat 935667, Int.negSucc 637424, Int.negSucc 8196, Int.negSucc 713700, Int.ofNat 1041475,
    Int.ofNat 2819075, Int.negSucc 2922067, Int.negSucc 11193448, Int.ofNat 17267819, Int.negSucc 5176044, Int.negSucc 140865514, Int.ofNat 1411448705, Int.negSucc 5235034562,
    Int.ofNat 8262622132, Int.ofNat 1916356097, Int.negSucc 33891538810, Int.ofNat 67621057491, Int.negSucc 59226731746, Int.negSucc 10016815939, Int.ofNat 101455038654, Int.negSucc 155040577997
],
  [
    Int.negSucc 505768388362766, Int.ofNat 589949149966386, Int.ofNat 205834415971451, Int.negSucc 589062202309301, Int.ofNat 389547841713894, Int.negSucc 40892385768899, Int.negSucc 99520133198193, Int.ofNat 56649767977471,
    Int.ofNat 3905605152001, Int.negSucc 17032874448126, Int.ofNat 7191957300161, Int.negSucc 148689741860, Int.negSucc 1051904354597, Int.ofNat 513329584829, Int.negSucc 136439353214, Int.ofNat 23742424037,
    Int.negSucc 2919625223, Int.ofNat 190972509, Int.negSucc 53101802, Int.ofNat 116676056, Int.ofNat 122407538, Int.negSucc 187139771, Int.negSucc 58822641, Int.ofNat 160213239,
    Int.negSucc 8716135, Int.negSucc 95368731, Int.ofNat 40475908, Int.ofNat 36678856, Int.negSucc 39179303, Int.negSucc 1186266, Int.ofNat 20937224, Int.negSucc 9625128,
    Int.negSucc 4371296, Int.ofNat 5901766, Int.negSucc 1497580, Int.negSucc 1164528, Int.ofNat 818891, Int.ofNat 632003, Int.ofNat 320170, Int.negSucc 2975292,
    Int.negSucc 1603573, Int.ofNat 7671424, Int.ofNat 12354385, Int.negSucc 45264314, Int.ofNat 78379557, Int.negSucc 28042287, Int.negSucc 1560784902, Int.ofNat 8007134369,
    Int.negSucc 16887033010, Int.ofNat 8773916292, Int.ofNat 39155154454, Int.negSucc 108288820659, Int.ofNat 126001743857, Int.negSucc 37054056744, Int.negSucc 117186700194, Int.ofNat 227058769076
],
  [
    Int.negSucc 3468899308150, Int.ofNat 19732181175147, Int.negSucc 26913838669697, Int.negSucc 1512553756861, Int.ofNat 32485224973540, Int.negSucc 27678498939257, Int.ofNat 2362130543102, Int.ofNat 10466202580112,
    Int.negSucc 6604721250588, Int.ofNat 165240566243, Int.ofNat 1776174108673, Int.negSucc 1102095260587, Int.ofNat 356013245592, Int.negSucc 70098346466, Int.ofNat 8183118751, Int.negSucc 317520248,
    Int.negSucc 274661701, Int.negSucc 17891528, Int.ofNat 6628980, Int.ofNat 109940833, Int.ofNat 143839816, Int.negSucc 226192306, Int.negSucc 95076807, Int.ofNat 245741441,
    Int.negSucc 12487643, Int.negSucc 159853161, Int.ofNat 57908838, Int.ofNat 63837853, Int.negSucc 45679162, Int.negSucc 11178390, Int.ofNat 19973977, Int.negSucc 4039325,
    Int.negSucc 3434733, Int.ofNat 2482490, Int.negSucc 992729, Int.ofNat 571115, Int.ofNat 7043, Int.negSucc 1125422, Int.ofNat 572358, Int.ofNat 2562596,
    Int.negSucc 792168, Int.negSucc 6785712, Int.negSucc 4445170, Int.ofNat 40541585, Int.negSucc 95793531, Int.ofNat 184300132, Int.ofNat 535356420, Int.negSucc 4855117353,
    Int.ofNat 13152560032, Int.negSucc 13334982399, Int.negSucc 15079699030, Int.ofNat 69055815218, Int.negSucc 100769007874, Int.ofNat 58479364175, Int.ofNat 44919468278, Int.negSucc 130722668163
],
  [
    Int.ofNat 516260579674888, Int.negSucc 629225988740168, Int.negSucc 161277618911081, Int.ofNat 596923744081908, Int.negSucc 449021338260418, Int.ofNat 88973088311936, Int.ofNat 96332899004452, Int.negSucc 75197428058774,
    Int.ofNat 7447675905041, Int.ofNat 16897609155898, Int.negSucc 10316835695035, Int.ofNat 2049520008742, Int.ofNat 447648956896, Int.negSucc 397076935833, Int.ofNat 123551451654, Int.negSucc 23408564368,
    Int.ofNat 3415420876, Int.negSucc 160835385, Int.ofNat 41642070, Int.negSucc 304852054, Int.negSucc 369180819, Int.ofNat 572803165, Int.ofNat 224040817, Int.negSucc 579837059,
    Int.ofNat 27216566, Int.ofNat 369223910, Int.negSucc 138127795, Int.negSucc 146491343, Int.ofNat 117207437, Int.ofNat 20438846, Int.negSucc 55302784, Int.ofNat 16703292,
    Int.ofNat 10289463, Int.negSucc 10278540, Int.ofNat 3244703, Int.ofNat 217687, Int.negSucc 859265, Int.ofNat 1274900, Int.negSucc 1298522, Int.negSucc 1308609,
    Int.ofNat 2956583, Int.ofNat 3675467, Int.negSucc 4978305, Int.negSucc 22578465, Int.ofNat 82176069, Int.negSucc 281977190, Int.ofNat 673815237, Int.ofNat 93120937,
    Int.negSucc 5100629243, Int.ofNat 13595076833, Int.negSucc 14126832303, Int.negSucc 6975300222, Int.ofNat 42489361503, Int.negSucc 61056792236, Int.ofNat 42637538154, Int.negSucc 9065374791
],
  [
    Int.negSucc 638188352393675, Int.ofNat 753237856375029, Int.ofNat 243800895491263, Int.negSucc 741892866267119, Int.ofNat 508287419155791, Int.negSucc 66930430611631, Int.negSucc 123918801644925, Int.ofNat 77132580941381,
    Int.ofNat 1250165252577, Int.negSucc 21372540668741, Int.ofNat 10062006025164, Int.negSucc 810763727487, Int.negSucc 1122385823559, Int.ofNat 606327053350, Int.negSucc 167025545364, Int.ofNat 29659273713,
    Int.negSucc 3889172323, Int.ofNat 249300554, Int.negSucc 73800784, Int.ofNat 251170794, Int.ofNat 271312018, Int.negSucc 464511561, Int.negSucc 108257471, Int.ofNat 429249774,
    Int.negSucc 75029039, Int.negSucc 250047311, Int.ofNat 128290625, Int.ofNat 90228132, Int.negSucc 93764984, Int.negSucc 8262943, Int.ofNat 42443265, Int.negSucc 13682336,
    Int.negSucc 8562430, Int.ofNat 8016349, Int.negSucc 1869875, Int.negSucc 683099, Int.ofNat 636204, Int.negSucc 415463, Int.ofNat 967040, Int.negSucc 89503,
    Int.negSucc 3179464, Int.ofNat 231055, Int.ofNat 9813703, Int.negSucc 1384532, Int.negSucc 33771457, Int.ofNat 222490586, Int.negSucc 1253162086, Int.ofNat 3471334058,
    Int.negSucc 3230357947, Int.negSucc 7457176882, Int.ofNat 29159225020, Int.negSucc 42218786289, Int.ofNat 20463398943, Int.ofNat 34442583198, Int.negSucc 87458904635, Int.ofNat 108190317703
],
  [
    Int.ofNat 280745425109796, Int.negSucc 299115887869358, Int.negSucc 165499963102567, Int.ofNat 331602624008940, Int.negSucc 162269568313877, Int.negSucc 27016639181887, Int.ofNat 60862702985505, Int.negSucc 13182413995815,
    Int.negSucc 14269859686102, Int.ofNat 10045522583202, Int.negSucc 901783483135, Int.negSucc 1900899688449, Int.ofNat 1239527242659, Int.negSucc 418101095383, Int.ofNat 92212848056, Int.negSucc 13985625460,
    Int.ofNat 1290028576, Int.negSucc 182096416, Int.ofNat 65787560, Int.ofNat 41868884, Int.ofNat 114963682, Int.negSucc 87509151, Int.negSucc 181834338, Int.ofNat 166159876,
    Int.ofNat 104692387, Int.negSucc 151892827, Int.negSucc 13532268, Int.ofNat 78035315, Int.negSucc 20424508, Int.negSucc 18511994, Int.ofNat 13683446, Int.negSucc 3411576,
    Int.negSucc 1133835, Int.ofNat 2855319, Int.negSucc 2246230, Int.ofNat 724434, Int.ofNat 407465, Int.negSucc 1121543, Int.ofNat 316117, Int.ofNat 1464738,
    Int.ofNat 1117817, Int.negSucc 4413314, Int.negSucc 8133228, Int.ofNat 27537934, Int.negSucc 45999418, Int.ofNat 10543050, Int.ofNat 973753158, Int.negSucc 4911759756,
    Int.ofNat 10231619598, Int.negSucc 5016390211, Int.negSucc 24449691793, Int.ofNat 66378098540, Int.negSucc 76368720779, Int.ofNat 21314842784, Int.ofNat 72901710283, Int.negSucc 139545144634
],
  [
    Int.ofNat 319200584328436, Int.negSucc 412918416603624, Int.negSucc 56599467904552, Int.ofNat 365215896639749, Int.negSucc 323022380544573, Int.ofNat 96761552773881, Int.ofNat 54898333162034, Int.negSucc 61847653545746,
    Int.ofNat 14731581416387, Int.ofNat 9994827632881, Int.negSucc 8997911450688, Int.ofNat 2940938522799, Int.negSucc 275715264089, Int.negSucc 133451958700, Int.ofNat 62517053687, Int.negSucc 13774068332,
    Int.ofNat 2451226468, Int.negSucc 44138753, Int.negSucc 3764625, Int.negSucc 308291336, Int.negSucc 424206149, Int.ofNat 602682486, Int.ofNat 324482051, Int.negSucc 665257005,
    Int.negSucc 32701408, Int.ofNat 450351184, Int.negSucc 126591412, Int.negSucc 186160548, Int.ofNat 122099685, Int.ofNat 29100612, Int.negSucc 57484657, Int.ofNat 17873247,
    Int.ofNat 8621003, Int.negSucc 10946342, Int.ofNat 4858809, Int.negSucc 363708, Int.negSucc 1066956, Int.ofNat 1502719, Int.negSucc 1218421, Int.negSucc 1035130,
    Int.ofNat 1207382, Int.ofNat 4149164, Int.negSucc 16211, Int.negSucc 25566118, Int.ofNat 72061335, Int.negSucc 195058760, Int.ofNat 101986091, Int.ofNat 1856483075,
    Int.negSucc 7182892470, Int.ofNat 10995825103, Int.negSucc 541588718, Int.negSucc 29096257217, Int.ofNat 56807071312, Int.negSucc 49295548690, Int.ofNat 2433126088, Int.ofNat 44678494690
],
  [
    Int.negSucc 602616701987272, Int.ofNat 714420691878118, Int.ofNat 224519586848776, Int.negSucc 700072269921169, Int.ofNat 485936610895401, Int.negSucc 68605371431526, Int.negSucc 116482147046821, Int.ofNat 74843450124582,
    Int.negSucc 83415218820, Int.negSucc 20179355442299, Int.ofNat 9871540460302, Int.negSucc 992887984477, Int.negSucc 985788873725, Int.ofNat 557715809350, Int.negSucc 155871410924, Int.ofNat 27888755735,
    Int.negSucc 3795899770, Int.ofNat 237445575, Int.negSucc 65393416, Int.ofNat 289409229, Int.ofNat 337096405, Int.negSucc 581293639, Int.negSucc 138250488, Int.ofNat 564675625,
    Int.negSucc 104598120, Int.negSucc 331033777, Int.ofNat 167857935, Int.ofNat 115088224, Int.negSucc 112441035, Int.negSucc 10376541, Int.ofNat 45206175, Int.negSucc 14303888,
    Int.negSucc 7101566, Int.ofNat 7488065, Int.negSucc 2630249, Int.negSucc 28140, Int.ofNat 465031, Int.negSucc 479657, Int.ofNat 924573, Int.ofNat 109968,
    Int.negSucc 2163367, Int.negSucc 1582563, Int.ofNat 6528553, Int.ofNat 8377609, Int.negSucc 48676868, Int.ofNat 221720021, Int.negSucc 886652260, Int.ofNat 1675277514,
    Int.ofNat 422381849, Int.negSucc 9025598289, Int.ofNat 19881355466, Int.negSucc 17911153038, Int.negSucc 6923545224, Int.ofNat 41399274800, Int.negSucc 60275361280, Int.ofNat 57153860098
]
]

def cd_HH_l3b_c4_fst_M : List (List Int) := cd_HH_l3b_c4_fst_p0 ++ cd_HH_l3b_c4_fst_p1 ++ cd_HH_l3b_c4_fst_p2 ++ cd_HH_l3b_c4_fst_p3 ++ cd_HH_l3b_c4_fst_p4 ++ cd_HH_l3b_c4_fst_p5 ++ cd_HH_l3b_c4_fst_p6
def cd_HH_l3b_c4_fst : List (List Int) × Nat := (cd_HH_l3b_c4_fst_M, 57411705589939708)

private def cd_HH_l3b_c4_snd_p0 : List (List Int) := [
  [
    Int.ofNat 1027070, Int.negSucc 2299854, Int.ofNat 2090535, Int.negSucc 2349000, Int.ofNat 2167644, Int.negSucc 2369001, Int.ofNat 2197265, Int.negSucc 2226916,
    Int.ofNat 2058364, Int.negSucc 1794899, Int.ofNat 1635411, Int.negSucc 1045424, Int.ofNat 864820, Int.negSucc 125200, Int.negSucc 189347, Int.ofNat 681187,
    Int.negSucc 1153857, Int.ofNat 1060982, Int.negSucc 1214713, Int.ofNat 677814, Int.ofNat 91810, Int.negSucc 524645, Int.ofNat 1121872, Int.negSucc 960008,
    Int.negSucc 153634, Int.ofNat 907420, Int.negSucc 676112, Int.negSucc 95349, Int.ofNat 524830, Int.negSucc 245858, Int.negSucc 158247, Int.ofNat 172434,
    Int.ofNat 3289, Int.negSucc 59345, Int.ofNat 14925, Int.ofNat 12054, Int.negSucc 6301, Int.negSucc 1222, Int.ofNat 1473, Int.negSucc 72,
    Int.negSucc 225, Int.ofNat 51, Int.ofNat 21, Int.negSucc 10, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1981292, Int.ofNat 4177816, Int.negSucc 4046594, Int.ofNat 4325842, Int.negSucc 4228746, Int.ofNat 4470882, Int.negSucc 4313015, Int.ofNat 4343980,
    Int.negSucc 4028003, Int.ofNat 3655902, Int.negSucc 3135137, Int.ofNat 2277941, Int.negSucc 1580002, Int.ofNat 431482, Int.ofNat 361337, Int.negSucc 1282783,
    Int.ofNat 1957486, Int.negSucc 2078204, Int.ofNat 2058618, Int.negSucc 1259806, Int.ofNat 89722, Int.ofNat 959639, Int.negSucc 1779883, Int.ofNat 1623573,
    Int.negSucc 178412, Int.negSucc 1477305, Int.ofNat 1508517, Int.ofNat 100257, Int.negSucc 1080680, Int.ofNat 452642, Int.ofNat 347112, Int.negSucc 311206,
    Int.negSucc 31298, Int.ofNat 109330, Int.negSucc 19087, Int.negSucc 23543, Int.ofNat 9696, Int.ofNat 2885, Int.negSucc 2438, Int.negSucc 31,
    Int.ofNat 397, Int.negSucc 67, Int.negSucc 42, Int.ofNat 15, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2087721, Int.negSucc 4624005, Int.ofNat 4259582, Int.negSucc 4748305, Int.ofNat 4444235, Int.negSucc 4835799, Int.ofNat 4541258, Int.negSucc 4608637,
    Int.ofNat 4288786, Int.negSucc 3788555, Int.ofNat 3434682, Int.negSucc 2289392, Int.ofNat 1845562, Int.negSucc 380161, Int.negSucc 329302, Int.ofNat 1356573,
    Int.negSucc 2314952, Int.ofNat 2219880, Int.negSucc 2487427, Int.ofNat 1444233, Int.ofNat 90893, Int.negSucc 1059223, Int.ofNat 2244099, Int.negSucc 1965059,
    Int.negSucc 182157, Int.ofNat 1807854, Int.negSucc 1456200, Int.negSucc 161406, Int.ofNat 1093970, Int.negSucc 509301, Int.negSucc 329669, Int.ofNat 351076,
    Int.ofNat 9895, Int.negSucc 120426, Int.ofNat 29091, Int.ofNat 24564, Int.negSucc 12463, Int.negSucc 2555, Int.ofNat 2931, Int.negSucc 122,
    Int.negSucc 450, Int.ofNat 100, Int.ofNat 43, Int.negSucc 20, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2041925, Int.ofNat 4204407, Int.negSucc 4190926, Int.ofNat 4406294, Int.negSucc 4435013, Int.ofNat 4650509, Int.negSucc 4596455, Int.ofNat 4644620,
    Int.negSucc 4364023, Int.ofNat 4053591, Int.negSucc 3457258, Int.ofNat 2683621, Int.negSucc 1810965, Int.ofNat 702740, Int.ofNat 254689, Int.negSucc 1263580,
    Int.ofNat 1955829, Int.negSucc 2272567, Int.ofNat 2165381, Int.negSucc 1437248, Int.ofNat 289609, Int.ofNat 975103, Int.negSucc 1767248, Int.ofNat 1704774,
    Int.negSucc 447632, Int.negSucc 1449544, Int.ofNat 1724293, Int.ofNat 35373, Int.negSucc 1171045, Int.ofNat 488397, Int.ofNat 374330, Int.negSucc 323146,
    Int.negSucc 38570, Int.ofNat 112625, Int.negSucc 17283, Int.negSucc 24450, Int.ofNat 9337, Int.ofNat 3121, Int.negSucc 2394, Int.negSucc 81,
    Int.ofNat 397, Int.negSucc 59, Int.negSucc 43, Int.ofNat 15, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2167441, Int.negSucc 4648271, Int.ofNat 4452168, Int.negSucc 4849474, Int.ofNat 4726046, Int.negSucc 5078868, Int.ofNat 4934944, Int.negSucc 5025530,
    Int.ofNat 4760159, Int.negSucc 4346171, Int.ofNat 3889096, Int.negSucc 2861881, Int.ofNat 2172006, Int.negSucc 765521, Int.negSucc 178586, Int.ofNat 1325603,
    Int.negSucc 2310542, Int.ofNat 2490471, Int.negSucc 2632817, Int.ofNat 1693726, Int.negSucc 189797, Int.negSucc 1077893, Int.ofNat 2218928, Int.negSucc 2077426,
    Int.ofNat 198265, Int.ofNat 1766057, Int.negSucc 1754598, Int.negSucc 71345, Int.ofNat 1216361, Int.negSucc 556654, Int.negSucc 366272, Int.ofNat 365983,
    Int.ofNat 19983, Int.negSucc 124389, Int.ofNat 26435, Int.ofNat 25691, Int.negSucc 11898, Int.negSucc 2869, Int.ofNat 2854, Int.negSucc 51,
    Int.negSucc 448, Int.ofNat 88, Int.ofNat 45, Int.negSucc 19, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2123058, Int.ofNat 4174514, Int.negSucc 4396903, Int.ofNat 4479651, Int.negSucc 4759149, Int.ofNat 4916504, Int.negSucc 5070401, Int.ofNat 5151675,
    Int.negSucc 4946251, Int.ofNat 4765490, Int.negSucc 4028658, Int.ofNat 3438267, Int.negSucc 2233029, Int.ofNat 1228482, Int.ofNat 38084, Int.negSucc 1201005,
    Int.ofNat 1912326, Int.negSucc 2614522, Int.ofNat 2333196, Int.negSucc 1760947, Int.ofNat 682969, Int.ofNat 986692, Int.negSucc 1705381, Int.ofNat 1830945,
    Int.negSucc 976952, Int.negSucc 1364179, Int.ofNat 2121213, Int.negSucc 94959, Int.negSucc 1328684, Int.ofNat 550017, Int.ofNat 421599, Int.negSucc 340592,
    Int.negSucc 52476, Int.ofNat 117008, Int.negSucc 13298, Int.negSucc 25794, Int.ofNat 8428, Int.ofNat 3537, Int.negSucc 2258, Int.negSucc 181,
    Int.ofNat 390, Int.negSucc 42, Int.negSucc 45, Int.ofNat 13, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2227218, Int.negSucc 4526042, Int.ofNat 4622704, Int.negSucc 4848753, Int.ofNat 5035045, Int.negSucc 5307330, Int.ofNat 5421397, Int.negSucc 5546386,
    Int.ofNat 5378978, Int.negSucc 5125697, Int.ofNat 4505884, Int.negSucc 3717234, Int.ofNat 2633107, Int.negSucc 1380111, Int.ofNat 75382, Int.ofNat 1229960,
    Int.negSucc 2216852, Int.ofNat 2854130, Int.negSucc 2774760, Int.ofNat 2045956, Int.negSucc 654948, Int.negSucc 1071288, Int.ofNat 2090980, Int.negSucc 2185062,
    Int.ofNat 834269, Int.ofNat 1628997, Int.negSucc 2195217, Int.ofNat 82448, Int.ofNat 1380416, Int.negSucc 615738, Int.negSucc 416070, Int.ofNat 377865,
    Int.ofNat 36833, Int.negSucc 126693, Int.ofNat 20856, Int.ofNat 26725, Int.negSucc 10494, Int.negSucc 3312, Int.ofNat 2620, Int.ofNat 72,
    Int.negSucc 428, Int.ofNat 65, Int.ofNat 46, Int.negSucc 16, Int.negSucc 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2139796, Int.ofNat 3924663, Int.negSucc 4487435, Int.ofNat 4367519, Int.negSucc 5006015, Int.ofNat 5067868, Int.negSucc 5522322, Int.ofNat 5648114,
    Int.negSucc 5562562, Int.ofNat 5583931, Int.negSucc 4672063, Int.ofNat 4384943, Int.negSucc 2743229, Int.ofNat 1944693, Int.negSucc 282528, Int.negSucc 1050447,
    Int.ofNat 1750623, Int.negSucc 2991096, Int.ofNat 2462242, Int.negSucc 2150489, Int.ofNat 1233202, Int.ofNat 955239, Int.negSucc 1525906, Int.ofNat 1923607,
    Int.negSucc 1716008, Int.negSucc 1167728, Int.ofNat 2606243, Int.negSucc 283830, Int.negSucc 1497874, Int.ofNat 614061, Int.ofNat 471616, Int.negSucc 349642,
    Int.negSucc 70832, Int.ofNat 117788, Int.negSucc 6642, Int.negSucc 26546, Int.ofNat 6649, Int.ofNat 3988, Int.negSucc 1944, Int.negSucc 322,
    Int.ofNat 359, Int.negSucc 14, Int.negSucc 46, Int.ofNat 9, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c4_snd_p1 : List (List Int) := [
  [
    Int.ofNat 2152337, Int.negSucc 4024020, Int.ofNat 4531390, Int.negSucc 4493087, Int.ofNat 5105304, Int.negSucc 5238708, Int.ofNat 5707580, Int.negSucc 5869139,
    Int.ofNat 5846817, Int.negSucc 5840263, Int.ofNat 5026970, Int.negSucc 4638868, Int.ofNat 3069644, Int.negSucc 2133357, Int.ofNat 416872, Int.ofNat 1011053,
    Int.negSucc 1914105, Int.ofNat 3151166, Int.negSucc 2753732, Int.ofNat 2378625, Int.negSucc 1261825, Int.negSucc 983536, Int.ofNat 1743806, Int.negSucc 2162098,
    Int.ofNat 1675283, Int.ofNat 1308538, Int.negSucc 2656318, Int.ofNat 292551, Int.ofNat 1512347, Int.negSucc 652013, Int.negSucc 457821, Int.ofNat 366311,
    Int.ofNat 58958, Int.negSucc 120674, Int.ofNat 11131, Int.ofNat 26299, Int.negSucc 7681, Int.negSucc 3722, Int.ofNat 2092, Int.ofNat 247,
    Int.negSucc 369, Int.ofNat 27, Int.ofNat 45, Int.negSucc 10, Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1963416, Int.ofNat 3235964, Int.negSucc 4188888, Int.ofNat 3815567, Int.negSucc 4860627, Int.ofNat 4791247, Int.negSucc 5592625, Int.ofNat 5763405,
    Int.negSucc 5839526, Int.ofNat 6121134, Int.negSucc 5064528, Int.ofNat 5198937, Int.negSucc 3141958, Int.ofNat 2687359, Int.negSucc 667814, Int.negSucc 759541,
    Int.ofNat 1375565, Int.negSucc 3198119, Int.ofNat 2394181, Int.negSucc 2450212, Int.ofNat 1830602, Int.ofNat 825499, Int.negSucc 1146744, Int.ofNat 1859744,
    Int.negSucc 2515175, Int.negSucc 801999, Int.ofNat 2991776, Int.negSucc 501701, Int.negSucc 1577932, Int.ofNat 639086, Int.ofNat 493080, Int.negSucc 328534,
    Int.negSucc 88351, Int.ofNat 107811, Int.ofNat 2708, Int.negSucc 25067, Int.ofNat 3702, Int.ofNat 4209, Int.negSucc 1354, Int.negSucc 476,
    Int.ofNat 286, Int.ofNat 22, Int.negSucc 42, Int.ofNat 3, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1792639, Int.negSucc 2881530, Int.ofNat 3857145, Int.negSucc 3477642, Int.ofNat 4562000, Int.negSucc 4494288, Int.ofNat 5358133, Int.negSucc 5542437,
    Int.ofNat 5702493, Int.negSucc 6013592, Int.ofNat 5043204, Int.negSucc 5223046, Int.ofNat 3218697, Int.negSucc 2814690, Int.ofNat 786838, Int.ofNat 612575,
    Int.negSucc 1278356, Int.ofNat 3128982, Int.negSucc 2360003, Int.ofNat 2489165, Int.negSucc 1878072, Int.negSucc 748396, Int.ofNat 1064282, Int.negSucc 1844437,
    Int.ofNat 2547721, Int.ofNat 725837, Int.negSucc 2913893, Int.ofNat 523121, Int.ofNat 1493591, Int.negSucc 613948, Int.negSucc 456306, Int.ofNat 304689,
    Int.ofNat 81193, Int.negSucc 97818, Int.negSucc 3124, Int.ofNat 22539, Int.negSucc 3035, Int.negSucc 3815, Int.ofNat 1144, Int.ofNat 449,
    Int.negSucc 247, Int.negSucc 25, Int.ofNat 37, Int.negSucc 2, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1448916, Int.ofNat 1915826, Int.negSucc 3183519, Int.ofNat 2567448, Int.negSucc 3932668, Int.ofNat 3717812, Int.negSucc 4806853, Int.ofNat 5003213,
    Int.negSucc 5260292, Int.ofNat 5804916, Int.negSucc 4741800, Int.ofNat 5353405, Int.negSucc 3123853, Int.ofNat 3147491, Int.negSucc 1017409, Int.negSucc 297608,
    Int.ofNat 718329, Int.negSucc 2944666, Int.ofNat 1938075, Int.negSucc 2422332, Int.ofNat 2250978, Int.ofNat 542983, Int.negSucc 515962, Int.ofNat 1493562,
    Int.negSucc 3069718, Int.negSucc 244112, Int.ofNat 2980180, Int.negSucc 679979, Int.negSucc 1425466, Int.ofNat 567594, Int.ofNat 441328, Int.negSucc 251564,
    Int.negSucc 95390, Int.ofNat 78956, Int.ofNat 13430, Int.negSucc 19363, Int.negSucc 388, Int.ofNat 3811, Int.negSucc 438, Int.negSucc 585,
    Int.ofNat 154, Int.ofNat 63, Int.negSucc 31, Int.negSucc 3, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1019595, Int.negSucc 964881, Int.ofNat 2311203, Int.negSucc 1595161, Int.ofNat 3032533, Int.negSucc 2734409, Int.ofNat 3900371, Int.negSucc 4072456,
    Int.ofNat 4415686, Int.negSucc 5042748, Int.ofNat 4068603, Int.negSucc 4890781, Int.ofNat 2752803, Int.negSucc 3065470, Int.ofNat 1061567, Int.ofNat 25658,
    Int.negSucc 270330, Int.ofNat 2487853, Int.negSucc 1417079, Int.ofNat 2124043, Int.negSucc 2240587, Int.negSucc 323191, Int.ofNat 36911, Int.negSucc 1096615,
    Int.ofNat 3090676, Int.negSucc 112598, Int.negSucc 2649842, Int.ofNat 692453, Int.ofNat 1179802, Int.negSucc 445870, Int.negSucc 366609, Int.ofNat 170774,
    Int.ofNat 92593, Int.negSucc 51343, Int.negSucc 19756, Int.ofNat 13679, Int.ofNat 3146, Int.negSucc 3196, Int.negSucc 216, Int.ofNat 605,
    Int.negSucc 53, Int.negSucc 85, Int.ofNat 21, Int.ofNat 7, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 515065, Int.negSucc 36148, Int.negSucc 1274152, Int.ofNat 539200, Int.negSucc 1931847, Int.ofNat 1608307, Int.negSucc 2759093, Int.ofNat 2935523,
    Int.negSucc 3340891, Int.ofNat 4042766, Int.negSucc 3240603, Int.ofNat 4230085, Int.negSucc 2355272, Int.ofNat 2903028, Int.negSucc 1163097, Int.ofNat 295949,
    Int.negSucc 184491, Int.negSucc 1945341, Int.ofNat 960768, Int.negSucc 1807897, Int.ofNat 2168425, Int.ofNat 92578, Int.ofNat 315097, Int.ofNat 727667,
    Int.negSucc 2937528, Int.ofNat 434557, Int.ofNat 2232968, Int.negSucc 710205, Int.negSucc 900794, Int.ofNat 346057, Int.ofNat 272825, Int.negSucc 102113,
    Int.negSucc 79264, Int.ofNat 26618, Int.ofNat 22095, Int.negSucc 8046, Int.negSucc 4899, Int.ofNat 2398, Int.ofNat 705, Int.negSucc 560,
    Int.negSucc 33, Int.ofNat 93, Int.negSucc 11, Int.negSucc 10, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 152793, Int.ofNat 1478337, Int.negSucc 111242, Int.ofNat 991774, Int.ofNat 422789, Int.ofNat 43792, Int.ofNat 1125575, Int.negSucc 1233970,
    Int.ofNat 1691771, Int.negSucc 2486343, Int.ofNat 1803777, Int.negSucc 3099220, Int.ofNat 1442795, Int.negSucc 2462014, Int.ofNat 1065852, Int.negSucc 646980,
    Int.ofNat 932043, Int.ofNat 1044095, Int.ofNat 46024, Int.ofNat 1103762, Int.negSucc 1989617, Int.ofNat 250776, Int.negSucc 1123306, Int.ofNat 52561,
    Int.ofNat 2791624, Int.negSucc 1014820, Int.negSucc 1571523, Int.ofNat 677523, Int.ofNat 476014, Int.negSucc 124564, Int.negSucc 155359, Int.negSucc 31145,
    Int.ofNat 77328, Int.ofNat 16588, Int.negSucc 32509, Int.negSucc 486, Int.ofNat 9175, Int.negSucc 1524, Int.negSucc 1689, Int.ofNat 598,
    Int.ofNat 182, Int.negSucc 126, Int.negSucc 3, Int.ofNat 17, Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 718371, Int.negSucc 2211542, Int.ofNat 1322229, Int.negSucc 1920704, Int.ofNat 989373, Int.negSucc 1312876, Int.ofNat 491526, Int.negSucc 399139,
    Int.negSucc 45651, Int.ofNat 665666, Int.negSucc 459899, Int.ofNat 1503572, Int.negSucc 700998, Int.ofNat 1623876, Int.negSucc 924848, Int.ofNat 863084,
    Int.negSucc 1106016, Int.negSucc 151253, Int.negSucc 446849, Int.negSucc 504767, Int.ofNat 1301802, Int.negSucc 445080, Int.ofNat 1119138, Int.negSucc 359924,
    Int.negSucc 1738690, Int.ofNat 1022573, Int.ofNat 596201, Int.negSucc 486780, Int.ofNat 14934, Int.negSucc 27384, Int.negSucc 17916, Int.ofNat 103484,
    Int.negSucc 31254, Int.negSucc 42471, Int.ofNat 23602, Int.ofNat 7821, Int.negSucc 8192, Int.negSucc 109, Int.ofNat 1745, Int.negSucc 322,
    Int.negSucc 235, Int.ofNat 93, Int.ofNat 16, Int.negSucc 15, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3b_c4_snd_p2 : List (List Int) := [
  [
    Int.negSucc 1415966, Int.ofNat 3599580, Int.negSucc 2800722, Int.ofNat 3471576, Int.negSucc 2684147, Int.ofNat 3123539, Int.negSucc 2434000, Int.ofNat 2434277,
    Int.negSucc 2014381, Int.ofNat 1376935, Int.negSucc 1406414, Int.ofNat 155793, Int.negSucc 545538, Int.negSucc 800854, Int.ofNat 660487, Int.negSucc 1149913,
    Int.ofNat 1847428, Int.negSucc 983490, Int.ofNat 1597079, Int.negSucc 446437, Int.negSucc 870950, Int.ofNat 788521, Int.negSucc 1902589, Int.ofNat 1257795,
    Int.ofNat 1261569, Int.negSucc 1564503, Int.ofNat 304434, Int.ofNat 374082, Int.negSucc 523153, Int.ofNat 284155, Int.ofNat 155746, Int.negSucc 243840,
    Int.ofNat 23517, Int.ofNat 86437, Int.negSucc 31958, Int.negSucc 16580, Int.ofNat 11875, Int.ofNat 1120, Int.negSucc 2615, Int.ofNat 313,
    Int.ofNat 372, Int.negSucc 116, Int.negSucc 30, Int.ofNat 20, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1805275, Int.negSucc 3693588, Int.ofNat 3689935, Int.negSucc 3850455, Int.ofNat 3861798, Int.negSucc 4028548, Int.ofNat 3940094, Int.negSucc 3981544,
    Int.ofNat 3670063, Int.negSucc 3431857, Int.ofNat 2840171, Int.negSucc 2227023, Int.ofNat 1433970, Int.negSucc 524004, Int.negSucc 259155, Int.ofNat 1132198,
    Int.negSucc 1625195, Int.ofNat 1934241, Int.negSucc 1802825, Int.ofNat 1164358, Int.negSucc 271586, Int.negSucc 856481, Int.ofNat 1503915, Int.negSucc 1393406,
    Int.ofNat 417353, Int.ofNat 1206925, Int.negSucc 1539541, Int.negSucc 9511, Int.ofNat 1058699, Int.negSucc 440399, Int.negSucc 347133, Int.ofNat 292106,
    Int.ofNat 40042, Int.negSucc 102946, Int.ofNat 14082, Int.ofNat 22738, Int.negSucc 8179, Int.negSucc 3008, Int.ofNat 2146, Int.ofNat 109,
    Int.negSucc 362, Int.ofNat 49, Int.ofNat 40, Int.negSucc 13, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2127690, Int.ofNat 4107009, Int.negSucc 4419761, Int.ofNat 4448880, Int.negSucc 4819288, Int.ofNat 4957139, Int.negSucc 5180143, Int.ofNat 5288924,
    Int.negSucc 5099194, Int.ofNat 4998878, Int.negSucc 4199868, Int.ofNat 3719517, Int.negSucc 2393144, Int.ofNat 1453377, Int.negSucc 91801, Int.negSucc 1145773,
    Int.ofNat 1843477, Int.negSucc 2734080, Int.ofNat 2401105, Int.negSucc 1890687, Int.ofNat 877961, Int.ofNat 981356, Int.negSucc 1688330, Int.ofNat 1865493,
    Int.negSucc 1207007, Int.negSucc 1299019, Int.ofNat 2300162, Int.negSucc 174352, Int.negSucc 1402110, Int.ofNat 590725, Int.ofNat 442943, Int.negSucc 354202,
    Int.negSucc 57813, Int.ofNat 120686, Int.negSucc 12080, Int.negSucc 26716, Int.ofNat 8208, Int.ofNat 3751, Int.negSucc 2236, Int.negSucc 223,
    Int.ofNat 391, Int.negSucc 36, Int.negSucc 46, Int.ofNat 12, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2044559, Int.negSucc 3378819, Int.ofNat 4331706, Int.negSucc 3929129, Int.ofNat 4944998, Int.negSucc 4847560, Int.ofNat 5583232, Int.negSucc 5740963,
    Int.ofNat 5718564, Int.negSucc 6015028, Int.ofNat 4855649, Int.negSucc 5032641, Int.ofNat 2927555, Int.negSucc 2518539, Int.ofNat 561943, Int.ofNat 849471,
    Int.negSucc 1323021, Int.ofNat 3148981, Int.negSucc 2283896, Int.ofNat 2315020, Int.negSucc 1809735, Int.negSucc 855021, Int.ofNat 1113210, Int.negSucc 1746685,
    Int.ofNat 2514392, Int.ofNat 764741, Int.negSucc 3029081, Int.ofNat 504469, Int.ofNat 1632731, Int.negSucc 651624, Int.negSucc 524597, Int.ofNat 342419,
    Int.ofNat 97824, Int.negSucc 114768, Int.negSucc 3990, Int.ofNat 27164, Int.negSucc 3838, Int.negSucc 4621, Int.ofNat 1460, Int.ofNat 527,
    Int.negSucc 312, Int.negSucc 24, Int.ofNat 46, Int.negSucc 4, Int.negSucc 4, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1620327, Int.ofNat 2159376, Int.negSucc 3510761, Int.ofNat 2794603, Int.negSucc 4207478, Int.ofNat 3907079, Int.negSucc 4978873, Int.ofNat 5124778,
    Int.negSucc 5272459, Int.ofNat 5823762, Int.negSucc 4566359, Int.ofNat 5246958, Int.negSucc 2827169, Int.ofNat 2945364, Int.negSucc 794379, Int.negSucc 472752,
    Int.ofNat 670973, Int.negSucc 2927342, Int.ofNat 1714834, Int.negSucc 2228744, Int.ofNat 2231973, Int.ofNat 591456, Int.negSucc 356471, Int.ofNat 1309687,
    Int.negSucc 3172030, Int.negSucc 177820, Int.ofNat 3061907, Int.negSucc 658870, Int.negSucc 1507737, Int.ofNat 552751, Int.ofNat 494159, Int.negSucc 254540,
    Int.negSucc 116089, Int.ofNat 84254, Int.ofNat 18513, Int.negSucc 21779, Int.negSucc 1101, Int.ofNat 4459, Int.negSucc 425, Int.negSucc 701,
    Int.ofNat 173, Int.ofNat 77, Int.negSucc 36, Int.negSucc 4, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 960274, Int.negSucc 911446, Int.ofNat 2162619, Int.negSucc 1481707, Int.ofNat 2801905, Int.negSucc 2512456, Int.ofNat 3562154, Int.negSucc 3722797,
    Int.ofNat 3993407, Int.negSucc 4598569, Int.ofNat 3646985, Int.negSucc 4452519, Int.ofNat 2451982, Int.negSucc 2780428, Int.ofNat 962276, Int.ofNat 42606,
    Int.negSucc 193119, Int.ofNat 2272303, Int.negSucc 1257521, Int.ofNat 1908368, Int.negSucc 2091589, Int.negSucc 303640, Int.ofNat 12712, Int.negSucc 953024,
    Int.ofNat 2881826, Int.negSucc 144088, Int.negSucc 2481939, Int.ofNat 658435, Int.ofNat 1120326, Int.negSucc 425090, Int.negSucc 354149, Int.ofNat 166285,
    Int.ofNat 90056, Int.negSucc 51109, Int.negSucc 18883, Int.ofNat 13698, Int.ofNat 2856, Int.negSucc 3162, Int.negSucc 152, Int.ofNat 586,
    Int.negSucc 61, Int.negSucc 80, Int.ofNat 21, Int.ofNat 7, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 78488, Int.negSucc 1296234, Int.negSucc 11772, Int.negSucc 859734, Int.negSucc 470930, Int.negSucc 10096, Int.negSucc 1059014, Int.ofNat 1131533,
    Int.negSucc 1496070, Int.ofNat 2240194, Int.negSucc 1510576, Int.ofNat 2759189, Int.negSucc 1138793, Int.ofNat 2150493, Int.negSucc 867194, Int.ofNat 521112,
    Int.negSucc 920090, Int.negSucc 918601, Int.negSucc 198739, Int.negSucc 889601, Int.ofNat 1824566, Int.negSucc 219845, Int.ofNat 1150919, Int.negSucc 177511,
    Int.negSucc 2628102, Int.ofNat 997678, Int.ofNat 1471881, Int.negSucc 616448, Int.negSucc 468553, Int.ofNat 100861, Int.ofNat 167406, Int.ofNat 31303,
    Int.negSucc 82280, Int.negSucc 13866, Int.ofNat 33051, Int.negSucc 565, Int.negSucc 8990, Int.ofNat 1724, Int.ofNat 1598, Int.negSucc 615,
    Int.negSucc 163, Int.ofNat 125, Int.ofNat 1, Int.negSucc 16, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 927497, Int.ofNat 2258569, Int.negSucc 1820922, Int.ofNat 2162900, Int.negSucc 1703443, Int.ofNat 1917036, Int.negSucc 1472137, Int.ofNat 1451247,
    Int.negSucc 1113949, Int.ofNat 757226, Int.negSucc 651047, Int.negSucc 27121, Int.negSucc 109093, Int.negSucc 618413, Int.ofNat 508581, Int.negSucc 775157,
    Int.ofNat 1029274, Int.negSucc 545934, Int.ofNat 804291, Int.negSucc 128428, Int.negSucc 516273, Int.ofNat 492795, Int.negSucc 1044113, Int.ofNat 613699,
    Int.ofNat 695174, Int.negSucc 868245, Int.ofNat 234841, Int.ofNat 218399, Int.negSucc 367685, Int.ofNat 171925, Int.ofNat 127047, Int.negSucc 152775,
    Int.ofNat 1589, Int.ofNat 56577, Int.negSucc 16346, Int.negSucc 11742, Int.ofNat 6806, Int.ofNat 1109, Int.negSucc 1589, Int.ofNat 116,
    Int.ofNat 239, Int.negSucc 62, Int.negSucc 21, Int.ofNat 11, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c4_snd_p3 : List (List Int) := [
  [
    Int.ofNat 1685293, Int.negSucc 3326192, Int.ofNat 3465620, Int.negSucc 3525244, Int.ofNat 3683185, Int.negSucc 3793042, Int.ofNat 3830387, Int.negSucc 3883983,
    Int.ofNat 3635943, Int.negSucc 3499498, Int.ofNat 2868232, Int.negSucc 2430916, Int.ofNat 1509554, Int.negSucc 759707, Int.negSucc 123190, Int.ofNat 995976,
    Int.negSucc 1430237, Int.ofNat 1936984, Int.negSucc 1702488, Int.ofNat 1219513, Int.negSucc 473734, Int.negSucc 781581, Int.ofNat 1306775, Int.negSucc 1311202,
    Int.ofNat 691843, Int.ofNat 1029626, Int.negSucc 1625151, Int.ofNat 67529, Int.ofNat 1052930, Int.negSucc 432736, Int.negSucc 344788, Int.ofNat 274199,
    Int.ofNat 45834, Int.negSucc 95936, Int.ofNat 9998, Int.ofNat 21508, Int.negSucc 6800, Int.negSucc 3010, Int.ofNat 1858, Int.ofNat 165,
    Int.negSucc 324, Int.ofNat 33, Int.ofNat 38, Int.negSucc 10, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1914044, Int.ofNat 3203918, Int.negSucc 4033116, Int.ofNat 3675522, Int.negSucc 4545151, Int.ofNat 4453911, Int.negSucc 5055622, Int.ofNat 5187661,
    Int.negSucc 5101150, Int.ofNat 5353990, Int.negSucc 4261335, Int.ofNat 4405561, Int.negSucc 2507845, Int.ofNat 2129111, Int.negSucc 418914, Int.negSucc 844692,
    Int.ofNat 1207559, Int.negSucc 2812915, Int.ofNat 2020703, Int.negSucc 2002474, Int.ofNat 1576480, Int.ofNat 803197, Int.negSucc 1026884, Int.ofNat 1531595,
    Int.negSucc 2208271, Int.negSucc 707936, Int.ofNat 2732818, Int.negSucc 439103, Int.negSucc 1502840, Int.ofNat 595393, Int.ofNat 490552, Int.negSucc 319827,
    Int.negSucc 92140, Int.ofNat 108670, Int.ofNat 3447, Int.negSucc 25878, Int.ofNat 3819, Int.ofNat 4388, Int.negSucc 1434, Int.negSucc 490,
    Int.ofNat 304, Int.ofNat 20, Int.negSucc 44, Int.ofNat 4, Int.ofNat 4, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1445017, Int.negSucc 1667924, Int.ofNat 3137212, Int.negSucc 2275558, Int.ofNat 3770651, Int.negSucc 3352410, Int.ofNat 4455475, Int.negSucc 4560289,
    Int.ofNat 4671998, Int.negSucc 5310458, Int.ofNat 3956286, Int.negSucc 4863959, Int.ofNat 2362280, Int.negSucc 2765061, Int.ofNat 697683, Int.ofNat 398226,
    Int.negSucc 294824, Int.ofNat 2607373, Int.negSucc 1207797, Int.ofNat 1894680, Int.negSucc 2253224, Int.negSucc 474893, Int.negSucc 74995, Int.negSucc 898881,
    Int.ofNat 3292703, Int.negSucc 136143, Int.negSucc 2933388, Int.ofNat 677802, Int.ofNat 1420791, Int.negSucc 476547, Int.negSucc 488075, Int.ofNat 209597,
    Int.ofNat 130045, Int.negSucc 71792, Int.negSucc 26310, Int.ofNat 20216, Int.ofNat 3361, Int.negSucc 4594, Int.ofNat 8, Int.ofNat 805,
    Int.negSucc 125, Int.negSucc 101, Int.ofNat 34, Int.ofNat 7, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 651982, Int.ofNat 480706, Int.negSucc 1487665, Int.ofNat 916998, Int.negSucc 1973711, Int.ofNat 1711490, Int.negSucc 2553853, Int.ofNat 2657770,
    Int.negSucc 2886868, Int.ofNat 3367794, Int.negSucc 2634479, Int.ofNat 3313094, Int.negSucc 1758263, Int.ofNat 2100089, Int.negSucc 710236, Int.ofNat 11277,
    Int.ofNat 35194, Int.negSucc 1632689, Int.ofNat 791072, Int.negSucc 1366824, Int.ofNat 1598750, Int.ofNat 180839, Int.ofNat 157640, Int.ofNat 605234,
    Int.negSucc 2246253, Int.ofNat 211652, Int.ofNat 1827194, Int.negSucc 498442, Int.negSucc 800963, Int.ofNat 283528, Int.ofNat 257883, Int.negSucc 101907,
    Int.negSucc 71769, Int.ofNat 31098, Int.ofNat 17377, Int.negSucc 9040, Int.negSucc 3203, Int.ofNat 2327, Int.ofNat 332, Int.negSucc 474,
    Int.ofNat 17, Int.ofNat 70, Int.negSucc 14, Int.negSucc 6, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 559531, Int.ofNat 1652672, Int.negSucc 1058166, Int.ofNat 1487979, Int.negSucc 878491, Int.ofNat 1132079, Int.negSucc 602901, Int.ofNat 573832,
    Int.negSucc 293124, Int.negSucc 110609, Int.negSucc 26511, Int.negSucc 700632, Int.ofNat 198655, Int.negSucc 895008, Int.ofNat 509326, Int.negSucc 581214,
    Int.ofNat 852567, Int.negSucc 95149, Int.ofNat 542661, Int.ofNat 133696, Int.negSucc 770120, Int.ofNat 344720, Int.negSucc 918673, Int.ofNat 424279,
    Int.ofNat 1084798, Int.negSucc 775101, Int.negSucc 241953, Int.ofNat 287399, Int.negSucc 91233, Int.ofNat 74770, Int.ofNat 28449, Int.negSucc 96936,
    Int.ofNat 23245, Int.ofNat 36235, Int.negSucc 18332, Int.negSucc 6553, Int.ofNat 6324, Int.ofNat 163, Int.negSucc 1339, Int.ofNat 233,
    Int.ofNat 180, Int.negSucc 69, Int.negSucc 12, Int.ofNat 11, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1426212, Int.negSucc 2659045, Int.ofNat 2947709, Int.negSucc 2876103, Int.ofNat 3171123, Int.negSucc 3199233, Int.ofNat 3342598, Int.negSucc 3410336,
    Int.ofNat 3207385, Int.negSucc 3222540, Int.ofNat 2553559, Int.negSucc 2392257, Int.ofNat 1387938, Int.negSucc 913312, Int.ofNat 30299, Int.ofNat 775173,
    Int.negSucc 1039536, Int.ofNat 1755282, Int.negSucc 1410867, Int.ofNat 1133842, Int.negSucc 683512, Int.negSucc 638366, Int.ofNat 970197, Int.negSucc 1059270,
    Int.ofNat 961350, Int.ofNat 710498, Int.negSucc 1620598, Int.ofNat 169202, Int.ofNat 990020, Int.negSucc 404945, Int.negSucc 328179, Int.ofNat 241602,
    Int.ofNat 52220, Int.negSucc 84214, Int.ofNat 4310, Int.ofNat 19442, Int.negSucc 4833, Int.negSucc 2960, Int.ofNat 1443, Int.ofNat 237,
    Int.negSucc 268, Int.ofNat 12, Int.ofNat 34, Int.negSucc 7, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1528442, Int.ofNat 1984224, Int.negSucc 3260945, Int.ofNat 2497482, Int.negSucc 3771815, Int.ofNat 3389942, Int.negSucc 4280949, Int.ofNat 4346671,
    Int.negSucc 4323712, Int.ofNat 4842620, Int.negSucc 3511570, Int.ofNat 4252216, Int.negSucc 1950103, Int.ofNat 2244022, Int.negSucc 422381, Int.negSucc 573828,
    Int.ofNat 395135, Int.negSucc 2394770, Int.ofNat 1085750, Int.negSucc 1597817, Int.ofNat 1915078, Int.ofNat 529577, Int.negSucc 24016, Int.ofNat 795925,
    Int.negSucc 2870183, Int.ofNat 19666, Int.ofNat 2697716, Int.negSucc 561492, Int.negSucc 1373610, Int.ofNat 449056, Int.ofNat 485321, Int.negSucc 215747,
    Int.negSucc 126726, Int.ofNat 76896, Int.ofNat 23322, Int.negSucc 21410, Int.negSucc 2186, Int.ofNat 4644, Int.negSucc 279, Int.negSucc 760,
    Int.ofNat 164, Int.ofNat 86, Int.negSucc 36, Int.negSucc 5, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1045453, Int.negSucc 1299745, Int.ofNat 2276978, Int.negSucc 1740387, Int.ofNat 2757978, Int.negSucc 2517668, Int.ofNat 3293476, Int.negSucc 3381818,
    Int.ofNat 3504254, Int.negSucc 3905645, Int.ofNat 3033262, Int.negSucc 3561529, Int.ofNat 1868620, Int.negSucc 2028206, Int.ofNat 540975, Int.ofNat 281816,
    Int.negSucc 364251, Int.ofNat 1939363, Int.negSucc 1050521, Int.ofNat 1472524, Int.negSucc 1552982, Int.negSucc 363898, Int.ofNat 110202, Int.negSucc 806255,
    Int.ofNat 2235936, Int.ofNat 34755, Int.negSucc 2063957, Int.ofNat 456831, Int.ofNat 997427, Int.negSucc 350546, Int.negSucc 330610, Int.ofNat 155844,
    Int.ofNat 82393, Int.negSucc 51749, Int.negSucc 15152, Int.ofNat 13868, Int.ofNat 1593, Int.negSucc 3004, Int.ofNat 116, Int.ofNat 505,
    Int.negSucc 95, Int.negSucc 61, Int.ofNat 23, Int.ofNat 4, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3b_c4_snd_p4 : List (List Int) := [
  [
    Int.ofNat 159300, Int.negSucc 659889, Int.ofNat 249611, Int.negSucc 497398, Int.ofNat 55023, Int.negSucc 176105, Int.negSucc 218190, Int.ofNat 268757,
    Int.negSucc 476659, Int.ofNat 728396, Int.negSucc 606040, Int.ofNat 1001128, Int.negSucc 559781, Int.ofNat 866624, Int.negSucc 432370, Int.ofNat 303164,
    Int.negSucc 307374, Int.negSucc 302259, Int.ofNat 32273, Int.negSucc 410038, Int.ofNat 634513, Int.negSucc 120735, Int.ofNat 339245, Int.ofNat 29855,
    Int.negSucc 846686, Int.ofNat 322411, Int.ofNat 429251, Int.negSucc 219959, Int.negSucc 88925, Int.ofNat 29827, Int.ofNat 18338, Int.ofNat 21215,
    Int.negSucc 15423, Int.negSucc 10953, Int.ofNat 8909, Int.ofNat 1898, Int.negSucc 2940, Int.ofNat 127, Int.ofNat 610, Int.negSucc 142,
    Int.negSucc 78, Int.ofNat 36, Int.ofNat 4, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1193905, Int.ofNat 2169512, Int.negSucc 2471235, Int.ofNat 2364226, Int.negSucc 2667426, Int.ofNat 2660622, Int.negSucc 2819763, Int.ofNat 2873031,
    Int.negSucc 2706218, Int.ofNat 2751149, Int.negSucc 2144982, Int.ofNat 2072893, Int.negSucc 1154940, Int.ofNat 817144, Int.negSucc 34720, Int.negSucc 638868,
    Int.ofNat 812372, Int.negSucc 1483301, Int.ofNat 1128855, Int.negSucc 948197, Int.ofNat 637842, Int.ofNat 523479, Int.negSucc 734516, Int.ofNat 843638,
    Int.negSucc 914037, Int.negSucc 536200, Int.ofNat 1408588, Int.negSucc 163385, Int.negSucc 846863, Int.ofNat 337226, Int.ofNat 284330, Int.negSucc 198801,
    Int.negSucc 49001, Int.ofNat 69684, Int.negSucc 1599, Int.negSucc 16386, Int.ofNat 3541, Int.ofNat 2595, Int.negSucc 1126, Int.negSucc 235,
    Int.ofNat 217, Int.negSucc 3, Int.negSucc 28, Int.ofNat 5, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1214642, Int.negSucc 1381934, Int.ofNat 2607525, Int.negSucc 1841503, Int.ofNat 3055043, Int.negSucc 2652845, Int.ofNat 3504742, Int.negSucc 3552739,
    Int.ofNat 3553559, Int.negSucc 4084259, Int.ofNat 2871422, Int.negSucc 3679822, Int.ofNat 1579380, Int.negSucc 2011405, Int.ofNat 399355, Int.ofNat 409071,
    Int.negSucc 122361, Int.ofNat 1980911, Int.negSucc 722248, Int.ofNat 1306044, Int.negSucc 1774783, Int.negSucc 385015, Int.negSucc 226641, Int.negSucc 513216,
    Int.ofNat 2679565, Int.negSucc 210933, Int.negSucc 2348805, Int.ofNat 532147, Int.ofNat 1163793, Int.negSucc 360022, Int.negSucc 419592, Int.ofNat 163074,
    Int.ofNat 118186, Int.negSucc 59066, Int.negSucc 25088, Int.ofNat 17475, Int.ofNat 3386, Int.negSucc 4091, Int.negSucc 47, Int.ofNat 726,
    Int.negSucc 107, Int.negSucc 91, Int.ofNat 30, Int.ofNat 6, Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 559492, Int.ofNat 510072, Int.negSucc 1242237, Int.ofNat 806306, Int.negSucc 1562761, Int.ofNat 1338655, Int.negSucc 1924680, Int.ofNat 1953450,
    Int.negSucc 2078241, Int.ofNat 2372789, Int.negSucc 1789862, Int.ofNat 2238254, Int.negSucc 1072772, Int.ofNat 1320929, Int.negSucc 325066, Int.negSucc 112023,
    Int.ofNat 67390, Int.negSucc 1127603, Int.ofNat 433287, Int.negSucc 841923, Int.ofNat 1033796, Int.ofNat 158137, Int.ofNat 193891, Int.ofNat 347031,
    Int.negSucc 1557800, Int.ofNat 136327, Int.ofNat 1258106, Int.negSucc 295020, Int.negSucc 570661, Int.ofNat 165224, Int.ofNat 197173, Int.negSucc 61967,
    Int.negSucc 58918, Int.ofNat 21066, Int.ofNat 14748, Int.negSucc 6768, Int.negSucc 2717, Int.ofNat 1825, Int.ofNat 278, Int.negSucc 375,
    Int.ofNat 13, Int.ofNat 55, Int.negSucc 11, Int.negSucc 5, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 508473, Int.ofNat 420109, Int.negSucc 1056785, Int.ofNat 567405, Int.negSucc 1140979, Int.ofNat 829071, Int.negSucc 1165274, Int.ofNat 1118580,
    Int.negSucc 990153, Int.ofNat 1276879, Int.negSucc 554837, Int.ofNat 1103146, Int.negSucc 50807, Int.ofNat 504300, Int.ofNat 85784, Int.negSucc 257236,
    Int.negSucc 264085, Int.negSucc 552566, Int.negSucc 246086, Int.negSucc 125048, Int.ofNat 717994, Int.ofNat 115456, Int.ofNat 512275, Int.negSucc 238293,
    Int.negSucc 1242153, Int.ofNat 363152, Int.ofNat 930275, Int.negSucc 217019, Int.negSucc 483521, Int.ofNat 86976, Int.ofNat 211125, Int.negSucc 41014,
    Int.negSucc 74538, Int.ofNat 20933, Int.ofNat 19455, Int.negSucc 8261, Int.negSucc 3397, Int.ofNat 2316, Int.ofNat 288, Int.negSucc 461,
    Int.ofNat 30, Int.ofNat 64, Int.negSucc 15, Int.negSucc 5, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1219270, Int.negSucc 1790927, Int.ofNat 2576828, Int.negSucc 2128140, Int.ofNat 2918692, Int.negSucc 2698133, Int.ofNat 3243481, Int.negSucc 3267171,
    Int.ofNat 3221012, Int.negSucc 3468424, Int.ofNat 2573407, Int.negSucc 2899331, Int.ofNat 1365502, Int.negSucc 1399086, Int.ofNat 150053, Int.ofNat 552323,
    Int.negSucc 520139, Int.ofNat 1734848, Int.negSucc 884180, Int.ofNat 1111854, Int.negSucc 1150289, Int.negSucc 453185, Int.ofNat 195521, Int.negSucc 677071,
    Int.ofNat 1783273, Int.ofNat 184784, Int.negSucc 1825979, Int.ofNat 303638, Int.ofNat 969767, Int.negSucc 310621, Int.negSucc 342358, Int.ofNat 162227,
    Int.ofNat 84184, Int.negSucc 58537, Int.negSucc 13118, Int.ofNat 15761, Int.ofNat 458, Int.negSucc 3214, Int.ofNat 417, Int.ofNat 482,
    Int.negSucc 143, Int.negSucc 47, Int.ofNat 27, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 519659, Int.ofNat 1113939, Int.negSucc 1111496, Int.ofNat 1243337, Int.negSucc 1303301, Int.ofNat 1448691, Int.negSucc 1538658, Int.ofNat 1624353,
    Int.negSucc 1689957, Int.ofNat 1628657, Int.negSucc 1596320, Int.ofNat 1330353, Int.negSucc 1119367, Int.ofNat 681699, Int.negSucc 255195, Int.negSucc 197325,
    Int.ofNat 694248, Int.negSucc 919814, Int.ofNat 1046185, Int.negSucc 834554, Int.ofNat 275693, Int.ofNat 274814, Int.negSucc 744390, Int.ofNat 832874,
    Int.negSucc 247856, Int.negSucc 527380, Int.ofNat 641035, Int.negSucc 62585, Int.negSucc 358713, Int.ofNat 202728, Int.ofNat 82998, Int.negSucc 110335,
    Int.ofNat 5174, Int.ofNat 32909, Int.negSucc 9888, Int.negSucc 5856, Int.ofNat 3528, Int.ofNat 458, Int.negSucc 750, Int.ofNat 64,
    Int.ofNat 106, Int.negSucc 28, Int.negSucc 9, Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 676336, Int.ofNat 1060993, Int.negSucc 1402847, Int.ofNat 1191870, Int.negSucc 1518094, Int.ofNat 1401904, Int.negSucc 1594664, Int.ofNat 1580859,
    Int.negSucc 1485845, Int.ofNat 1567245, Int.negSucc 1086235, Int.ofNat 1203563, Int.negSucc 467486, Int.ofNat 465960, Int.ofNat 74364, Int.negSucc 377748,
    Int.ofNat 285725, Int.negSucc 785306, Int.ofNat 347124, Int.negSucc 404973, Int.ofNat 447433, Int.ofNat 256394, Int.negSucc 96770, Int.ofNat 260006,
    Int.negSucc 760464, Int.negSucc 119578, Int.ofNat 843608, Int.negSucc 104389, Int.negSucc 484504, Int.ofNat 141207, Int.ofNat 181350, Int.negSucc 83498,
    Int.negSucc 45400, Int.ofNat 32114, Int.ofNat 6620, Int.negSucc 8807, Int.ofNat 26, Int.ofNat 1762, Int.negSucc 300, Int.negSucc 250,
    Int.ofNat 89, Int.ofNat 21, Int.negSucc 15, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c4_snd_p5 : List (List Int) := [
  [
    Int.ofNat 697005, Int.negSucc 1315358, Int.ofNat 1466277, Int.negSucc 1464747, Int.ofNat 1649206, Int.negSucc 1701535, Int.ofNat 1841476, Int.negSucc 1900195,
    Int.ofNat 1887408, Int.negSucc 1887267, Int.ofNat 1629384, Int.negSucc 1499415, Int.ofNat 1006745, Int.negSucc 693061, Int.ofNat 149478, Int.ofNat 323905,
    Int.negSucc 624742, Int.ofNat 1025397, Int.negSucc 916865, Int.ofNat 781396, Int.negSucc 411437, Int.negSucc 322042, Int.ofNat 593601, Int.negSucc 714806,
    Int.ofNat 530203, Int.ofNat 433031, Int.negSucc 866465, Int.ofNat 100120, Int.ofNat 495610, Int.negSucc 219898, Int.negSucc 148788, Int.ofNat 123304,
    Int.ofNat 18006, Int.negSucc 40451, Int.ofNat 4261, Int.ofNat 8735, Int.negSucc 2689, Int.negSucc 1209, Int.ofNat 717, Int.ofNat 73,
    Int.negSucc 124, Int.ofNat 10, Int.ofNat 14, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 105617, Int.negSucc 162726, Int.ofNat 205206, Int.negSucc 157485, Int.ofNat 183391, Int.negSucc 142625, Int.ofNat 136356, Int.negSucc 110484,
    Int.ofNat 56483, Int.negSucc 54203, Int.negSucc 46182, Int.ofNat 22705, Int.negSucc 126567, Int.ofNat 92241, Int.negSucc 115749, Int.ofNat 100253,
    Int.ofNat 105, Int.ofNat 15059, Int.ofNat 89788, Int.negSucc 80840, Int.ofNat 9484, Int.negSucc 33548, Int.negSucc 63922, Int.ofNat 72707,
    Int.ofNat 54319, Int.negSucc 16471, Int.negSucc 54566, Int.negSucc 13331, Int.ofNat 50060, Int.ofNat 4647, Int.negSucc 29098, Int.ofNat 3570,
    Int.ofNat 10575, Int.negSucc 3371, Int.negSucc 2404, Int.ofNat 1357, Int.ofNat 289, Int.negSucc 340, Int.ofNat 10, Int.ofNat 57,
    Int.negSucc 12, Int.negSucc 6, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 396455, Int.ofNat 745971, Int.negSucc 826495, Int.ofNat 817499, Int.negSucc 908972, Int.ofNat 927409, Int.negSucc 986543, Int.ofNat 1009657,
    Int.negSucc 979395, Int.ofNat 975509, Int.negSucc 812878, Int.ofNat 746413, Int.negSucc 470723, Int.ofNat 312464, Int.negSucc 36565, Int.negSucc 203734,
    Int.ofNat 327536, Int.negSucc 529331, Int.ofNat 449913, Int.negSucc 372140, Int.ofNat 199660, Int.ofNat 180091, Int.negSucc 299727, Int.ofNat 347836,
    Int.negSucc 273234, Int.negSucc 225418, Int.ofNat 459696, Int.negSucc 45685, Int.negSucc 272619, Int.ofNat 114383, Int.ofNat 86273, Int.negSucc 66724,
    Int.negSucc 12187, Int.ofNat 22635, Int.negSucc 1764, Int.negSucc 5064, Int.ofNat 1407, Int.ofNat 737, Int.negSucc 396, Int.negSucc 52,
    Int.ofNat 71, Int.negSucc 4, Int.negSucc 8, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 82899, Int.negSucc 147579, Int.ofNat 180809, Int.negSucc 178514, Int.ofNat 220763, Int.negSucc 231493, Int.ofNat 269828, Int.negSucc 287134,
    Int.ofNat 301763, Int.negSucc 315373, Int.ofNat 286261, Int.negSucc 281536, Int.ofNat 204235, Int.negSucc 163497, Int.ofNat 66042, Int.ofNat 18412,
    Int.negSucc 81395, Int.ofNat 171001, Int.negSucc 162548, Int.ofNat 155153, Int.negSucc 96974, Int.negSucc 39276, Int.ofNat 91964, Int.negSucc 125792,
    Int.ofNat 111666, Int.ofNat 55175, Int.negSucc 147803, Int.ofNat 29995, Int.ofNat 74633, Int.negSucc 38499, Int.negSucc 19543, Int.ofNat 18704,
    Int.ofNat 1635, Int.negSucc 5563, Int.ofNat 760, Int.ofNat 1108, Int.negSucc 368, Int.negSucc 142, Int.ofNat 89, Int.ofNat 7,
    Int.negSucc 14, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 135344, Int.negSucc 262076, Int.ofNat 279322, Int.negSucc 280473, Int.ofNat 299543, Int.negSucc 306610, Int.ofNat 314989, Int.negSucc 320013,
    Int.ofNat 302314, Int.negSucc 294891, Int.ofNat 241222, Int.negSucc 211495, Int.ofNat 129894, Int.negSucc 73467, Int.negSucc 4350, Int.ofNat 77193,
    Int.negSucc 111788, Int.ofNat 161820, Int.negSucc 138543, Int.ofNat 104518, Int.negSucc 47580, Int.negSucc 62054, Int.ofNat 101366, Int.negSucc 106635,
    Int.ofNat 68489, Int.ofNat 79026, Int.negSucc 138678, Int.ofNat 8668, Int.ofNat 87284, Int.negSucc 35725, Int.negSucc 28494, Int.ofNat 22090,
    Int.ofNat 4000, Int.negSucc 7688, Int.ofNat 679, Int.ofNat 1734, Int.negSucc 512, Int.negSucc 248, Int.ofNat 143, Int.ofNat 15,
    Int.negSucc 25, Int.ofNat 2, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 68235, Int.ofNat 121570, Int.negSucc 144592, Int.ofNat 139091, Int.negSucc 165346, Int.ofNat 167932, Int.negSucc 187843, Int.ofNat 195071,
    Int.negSucc 195246, Int.ofNat 201459, Int.negSucc 170670, Int.ofNat 167312, Int.negSucc 108355, Int.ofNat 84191, Int.negSucc 23047, Int.negSucc 27681,
    Int.ofNat 54501, Int.negSucc 108252, Int.ofNat 91556, Int.negSucc 84523, Int.ofNat 54975, Int.ofNat 30579, Int.negSucc 53409, Int.ofNat 70290,
    Int.negSucc 70740, Int.negSucc 35847, Int.ofNat 97712, Int.negSucc 15493, Int.negSucc 53508, Int.ofNat 23770, Int.ofNat 16175, Int.negSucc 12645,
    Int.negSucc 2301, Int.ofNat 4109, Int.negSucc 251, Int.negSucc 906, Int.ofNat 225, Int.ofNat 135, Int.negSucc 64, Int.negSucc 11,
    Int.ofNat 11, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 26812, Int.ofNat 56264, Int.negSucc 54242, Int.ofNat 57407, Int.negSucc 55219, Int.ofNat 57810, Int.negSucc 54186, Int.ofNat 54225,
    Int.negSucc 48128, Int.ofNat 43416, Int.negSucc 34935, Int.ofNat 24509, Int.negSucc 15128, Int.ofNat 1215, Int.ofNat 7199, Int.negSucc 18329,
    Int.ofNat 24051, Int.negSucc 24970, Int.ofNat 23697, Int.negSucc 12788, Int.ofNat 10, Int.ofNat 12820, Int.negSucc 22042, Int.ofNat 18214,
    Int.negSucc 1391, Int.negSucc 18259, Int.ofNat 19289, Int.ofNat 1494, Int.negSucc 14594, Int.ofNat 5875, Int.ofNat 4977, Int.negSucc 4197,
    Int.negSucc 569, Int.ofNat 1520, Int.negSucc 221, Int.negSucc 339, Int.ofNat 127, Int.ofNat 44, Int.negSucc 33, Int.negSucc 1,
    Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 27383, Int.negSucc 49717, Int.ofNat 57416, Int.negSucc 55515, Int.ofNat 64021, Int.negSucc 64770, Int.ofNat 70589, Int.negSucc 72693,
    Int.ofNat 71135, Int.negSucc 72544, Int.ofNat 60015, Int.negSucc 57800, Int.ofNat 35988, Int.negSucc 26554, Int.ofNat 5210, Int.ofNat 12835,
    Int.negSucc 21127, Int.ofNat 39095, Int.negSucc 32268, Int.ofNat 28463, Int.negSucc 17947, Int.negSucc 12234, Int.ofNat 19933, Int.negSucc 24666,
    Int.ofNat 23985, Int.ofNat 14071, Int.negSucc 35441, Int.ofNat 4771, Int.ofNat 20247, Int.negSucc 8624, Int.negSucc 6371, Int.ofNat 4812,
    Int.ofNat 961, Int.negSucc 1613, Int.ofNat 87, Int.ofNat 363, Int.negSucc 89, Int.negSucc 54, Int.ofNat 26, Int.ofNat 4,
    Int.negSucc 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3b_c4_snd_p6 : List (List Int) := [
  [
    Int.ofNat 896, Int.negSucc 4138, Int.ofNat 1312, Int.negSucc 2997, Int.negSucc 35, Int.negSucc 753, Int.negSucc 1914, Int.ofNat 2332,
    Int.negSucc 3671, Int.ofNat 5486, Int.negSucc 4520, Int.ofNat 7288, Int.negSucc 4139, Int.ofNat 6186, Int.negSucc 3140, Int.ofNat 2028,
    Int.negSucc 2032, Int.negSucc 2388, Int.ofNat 576, Int.negSucc 3077, Int.ofNat 4603, Int.negSucc 723, Int.ofNat 2036, Int.ofNat 415,
    Int.negSucc 6018, Int.ofNat 2132, Int.ofNat 3335, Int.negSucc 1633, Int.negSucc 846, Int.ofNat 351, Int.ofNat 196, Int.ofNat 67,
    Int.negSucc 111, Int.negSucc 50, Int.ofNat 57, Int.ofNat 7, Int.negSucc 18, Int.ofNat 1, Int.ofNat 3, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7241, Int.ofNat 13509, Int.negSucc 15059, Int.ofNat 14773, Int.negSucc 16458, Int.ofNat 16710, Int.negSucc 17714, Int.ofNat 18145,
    Int.negSucc 17418, Int.ofNat 17497, Int.negSucc 14302, Int.ofNat 13358, Int.negSucc 8188, Int.ofNat 5543, Int.negSucc 634, Int.negSucc 3734,
    Int.ofNat 5635, Int.negSucc 9509, Int.ofNat 7915, Int.negSucc 6550, Int.ofNat 3797, Int.ofNat 3267, Int.negSucc 5280, Int.ofNat 6031,
    Int.negSucc 5184, Int.negSucc 3857, Int.ofNat 8534, Int.negSucc 939, Int.negSucc 5084, Int.ofNat 2132, Int.ofNat 1634, Int.negSucc 1242,
    Int.negSucc 243, Int.ofNat 424, Int.negSucc 27, Int.negSucc 96, Int.ofNat 25, Int.ofNat 14, Int.negSucc 7, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1407, Int.negSucc 1950, Int.ofNat 3060, Int.negSucc 2517, Int.ofNat 3697, Int.negSucc 3510, Int.ofNat 4423, Int.negSucc 4603,
    Int.ofNat 4756, Int.negSucc 5244, Int.ofNat 4223, Int.negSucc 4763, Int.ofNat 2740, Int.negSucc 2736, Int.ofNat 860, Int.ofNat 354,
    Int.negSucc 680, Int.ofNat 2681, Int.negSucc 1774, Int.ofNat 2146, Int.negSucc 2011, Int.negSucc 539, Int.ofNat 543, Int.negSucc 1344,
    Int.ofNat 2735, Int.ofNat 257, Int.negSucc 2749, Int.ofNat 616, Int.ofNat 1352, Int.negSucc 544, Int.negSucc 425, Int.ofNat 250,
    Int.ofNat 90, Int.negSucc 80, Int.negSucc 11, Int.ofNat 19, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1290, Int.negSucc 2519, Int.ofNat 2656, Int.negSucc 2682, Int.ofNat 2830, Int.negSucc 2908, Int.ofNat 2953, Int.negSucc 3008,
    Int.ofNat 2813, Int.negSucc 2748, Int.ofNat 2234, Int.negSucc 1952, Int.ofNat 1204, Int.negSucc 660, Int.negSucc 37, Int.ofNat 739,
    Int.negSucc 1053, Int.ofNat 1522, Int.negSucc 1328, Int.ofNat 977, Int.negSucc 445, Int.negSucc 596, Int.ofNat 1000, Int.negSucc 1009,
    Int.ofNat 619, Int.ofNat 755, Int.negSucc 1321, Int.ofNat 90, Int.ofNat 841, Int.negSucc 353, Int.negSucc 274, Int.ofNat 218,
    Int.ofNat 37, Int.negSucc 76, Int.ofNat 7, Int.ofNat 17, Int.negSucc 5, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 564, Int.ofNat 920, Int.negSucc 1196, Int.ofNat 1074, Int.negSucc 1365, Int.ofNat 1332, Int.negSucc 1540, Int.ofNat 1586,
    Int.negSucc 1575, Int.ofNat 1670, Int.negSucc 1335, Int.ofNat 1405, Int.negSucc 805, Int.ofNat 709, Int.negSucc 164, Int.negSucc 230,
    Int.ofNat 344, Int.negSucc 873, Int.ofNat 622, Int.negSucc 640, Int.ofNat 523, Int.ofNat 234, Int.negSucc 295, Int.ofNat 471,
    Int.negSucc 724, Int.negSucc 193, Int.ofNat 858, Int.negSucc 150, Int.negSucc 461, Int.ofNat 184, Int.ofNat 149, Int.negSucc 96,
    Int.negSucc 28, Int.ofNat 32, Int.ofNat 1, Int.negSucc 7, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 121, Int.ofNat 271, Int.negSucc 243, Int.ofNat 270, Int.negSucc 240, Int.ofNat 260, Int.negSucc 228, Int.ofNat 229,
    Int.negSucc 195, Int.ofNat 166, Int.negSucc 137, Int.ofNat 75, Int.negSucc 56, Int.negSucc 20, Int.ofNat 38, Int.negSucc 87,
    Int.ofNat 119, Int.negSucc 102, Int.ofNat 114, Int.negSucc 49, Int.negSucc 20, Int.ofNat 61, Int.negSucc 120, Int.ofNat 87,
    Int.ofNat 28, Int.negSucc 95, Int.ofNat 70, Int.ofNat 12, Int.negSucc 61, Int.ofNat 27, Int.ofNat 20, Int.negSucc 20,
    Int.negSucc 1, Int.ofNat 7, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 118, Int.negSucc 204, Int.ofNat 249, Int.negSucc 231, Int.ofNat 278, Int.negSucc 274, Int.ofNat 306, Int.negSucc 313,
    Int.ofNat 305, Int.negSucc 318, Int.ofNat 253, Int.negSucc 257, Int.ofNat 147, Int.negSucc 119, Int.ofNat 21, Int.ofNat 55,
    Int.negSucc 77, Int.ofNat 168, Int.negSucc 124, Int.ofNat 118, Int.negSucc 88, Int.negSucc 50, Int.ofNat 68, Int.negSucc 94,
    Int.ofNat 124, Int.ofNat 47, Int.negSucc 162, Int.ofNat 24, Int.ofNat 90, Int.negSucc 36, Int.negSucc 29, Int.ofNat 19,
    Int.ofNat 5, Int.negSucc 6, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8, Int.ofNat 4, Int.negSucc 18, Int.ofNat 10, Int.negSucc 25, Int.ofNat 21, Int.negSucc 33, Int.ofNat 35,
    Int.negSucc 38, Int.ofNat 45, Int.negSucc 35, Int.ofNat 45, Int.negSucc 24, Int.ofNat 29, Int.negSucc 10, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 22, Int.ofNat 9, Int.negSucc 18, Int.ofNat 22, Int.ofNat 2, Int.ofNat 3, Int.ofNat 7,
    Int.negSucc 32, Int.ofNat 4, Int.ofNat 25, Int.negSucc 7, Int.negSucc 10, Int.ofNat 3, Int.ofNat 3, Int.negSucc 1,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

def cd_HH_l3b_c4_snd_M : List (List Int) := cd_HH_l3b_c4_snd_p0 ++ cd_HH_l3b_c4_snd_p1 ++ cd_HH_l3b_c4_snd_p2 ++ cd_HH_l3b_c4_snd_p3 ++ cd_HH_l3b_c4_snd_p4 ++ cd_HH_l3b_c4_snd_p5 ++ cd_HH_l3b_c4_snd_p6
def cd_HH_l3b_c4_snd : List (List Int) × Nat := (cd_HH_l3b_c4_snd_M, 1475323441)

def cd_HH_l3b_c4 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l3b_c4_fst, cd_HH_l3b_c4_snd)
theorem cert_cd_HH_l3b_c4 :
    bTube2DPairEq (fBuildCdChunk false false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      cd_HH_l3b_c4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps

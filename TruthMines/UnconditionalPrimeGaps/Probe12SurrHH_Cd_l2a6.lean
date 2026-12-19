import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_Cd_l2a5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l2a_c6_fst_p0 : List (List Int) := [
  [
    Int.ofNat 22215113360168, Int.negSucc 12830755364892, Int.negSucc 31426693097331, Int.ofNat 25090495742780, Int.ofNat 8736337083759, Int.negSucc 17699564518004, Int.ofNat 2781184739793, Int.ofNat 6472912911205,
    Int.negSucc 3445498846853, Int.negSucc 800540300922, Int.ofNat 1271865077537, Int.negSucc 335097765579, Int.negSucc 98384805831, Int.ofNat 95615609557, Int.negSucc 33012421016, Int.ofNat 6861601999,
    Int.negSucc 906913664, Int.ofNat 73482879, Int.negSucc 5955217, Int.negSucc 4982055, Int.negSucc 3136501, Int.ofNat 1123667, Int.ofNat 5970585, Int.ofNat 2487379,
    Int.negSucc 4763836, Int.negSucc 2260251, Int.ofNat 2655177, Int.ofNat 591683, Int.negSucc 1130245, Int.ofNat 586034, Int.ofNat 520708, Int.negSucc 770000,
    Int.negSucc 388498, Int.ofNat 187982, Int.negSucc 39734, Int.ofNat 357773, Int.ofNat 1505527, Int.ofNat 692434, Int.negSucc 3753101, Int.negSucc 5652358,
    Int.ofNat 2782765, Int.ofNat 14203243, Int.ofNat 8777428, Int.ofNat 1477093, Int.negSucc 137284500, Int.ofNat 363836907, Int.negSucc 616205825, Int.negSucc 1538201640,
    Int.ofNat 12792496680, Int.negSucc 32795398288, Int.ofNat 38165801136, Int.negSucc 488721756, Int.negSucc 67355596103, Int.ofNat 111669461358, Int.negSucc 103675957947, Int.ofNat 75465556846
],
  [
    Int.ofNat 68905141585036, Int.negSucc 38849583240677, Int.negSucc 98381506798508, Int.ofNat 76295845310440, Int.ofNat 29145921698665, Int.negSucc 54517085044786, Int.ofNat 6954557466114, Int.ofNat 20624447423086,
    Int.negSucc 10149717780082, Int.negSucc 2933183241919, Int.ofNat 3989123077866, Int.negSucc 952783921492, Int.negSucc 356097574087, Int.ofNat 310704554697, Int.negSucc 104610173122, Int.ofNat 21417703232,
    Int.negSucc 2799156489, Int.ofNat 225343727, Int.negSucc 15778167, Int.negSucc 12916621, Int.negSucc 8152215, Int.ofNat 3550798, Int.ofNat 17393087, Int.ofNat 6409167,
    Int.negSucc 15688935, Int.negSucc 6850179, Int.ofNat 9624000, Int.ofNat 2945305, Int.negSucc 4329607, Int.negSucc 245327, Int.ofNat 966008, Int.negSucc 874082,
    Int.ofNat 1159650, Int.ofNat 1635471, Int.negSucc 2891161, Int.negSucc 3030636, Int.ofNat 4457868, Int.ofNat 6591249, Int.negSucc 4509023, Int.negSucc 14388554,
    Int.negSucc 2176399, Int.ofNat 25384112, Int.ofNat 23926815, Int.ofNat 27670785, Int.negSucc 406683757, Int.ofNat 1338519492, Int.negSucc 3154509771, Int.negSucc 187464651,
    Int.ofNat 28642209752, Int.negSucc 89532520707, Int.ofNat 126467717760, Int.negSucc 50389344211, Int.negSucc 127532266986, Int.ofNat 263085579294, Int.negSucc 254227083446, Int.ofNat 177105084307
],
  [
    Int.ofNat 74757009128393, Int.negSucc 42022147665810, Int.negSucc 106857661734231, Int.ofNat 82570956867949, Int.ofNat 31895085688576, Int.negSucc 59095808437088, Int.ofNat 7321555307463, Int.ofNat 22449116791164,
    Int.negSucc 10939783270222, Int.negSucc 3242484900400, Int.ofNat 4333788804993, Int.negSucc 1022107897648, Int.negSucc 393154888633, Int.ofNat 338981748018, Int.negSucc 113790838604, Int.ofNat 23254556082,
    Int.negSucc 3034933503, Int.ofNat 244461832, Int.negSucc 16381723, Int.negSucc 13602450, Int.negSucc 8872316, Int.ofNat 3419795, Int.ofNat 18478907, Int.ofNat 7245798,
    Int.negSucc 16741991, Int.negSucc 7744733, Int.ofNat 10402277, Int.ofNat 3542156, Int.negSucc 4782553, Int.negSucc 644373, Int.ofNat 1029259, Int.negSucc 706677,
    Int.ofNat 1459616, Int.ofNat 1938503, Int.negSucc 3297501, Int.negSucc 3910037, Int.ofNat 4363572, Int.ofNat 7671218, Int.negSucc 3117270, Int.negSucc 14414502,
    Int.negSucc 4666142, Int.ofNat 22812062, Int.ofNat 24873158, Int.ofNat 34306225, Int.negSucc 421644623, Int.ofNat 1437126673, Int.negSucc 3531874743, Int.ofNat 669218415,
    Int.ofNat 27772577576, Int.negSucc 90837212267, Int.ofNat 132671653735, Int.negSucc 60541210888, Int.negSucc 118820571211, Int.ofNat 259063234834, Int.negSucc 251745981142, Int.ofNat 172538576672
],
  [
    Int.ofNat 51018625647457, Int.negSucc 29271037483187, Int.negSucc 72360441630474, Int.ofNat 57306608351633, Int.ofNat 20486499114506, Int.negSucc 40569335712281, Int.ofNat 6041973240073, Int.ofNat 14978426500281,
    Int.negSucc 7801852544677, Int.negSucc 1931432450348, Int.ofNat 2930025839991, Int.negSucc 751686217727, Int.negSucc 236467375704, Int.ofNat 222506021746, Int.negSucc 76273085592, Int.ofNat 15785852330,
    Int.negSucc 2079823187, Int.ofNat 168658424, Int.negSucc 12600125, Int.negSucc 10802065, Int.negSucc 7195775, Int.ofNat 1982791, Int.ofNat 13119300, Int.ofNat 6068104,
    Int.negSucc 10539568, Int.negSucc 5595135, Int.ofNat 6046340, Int.ofNat 1850263, Int.negSucc 2708107, Int.ofNat 784870, Int.ofNat 1138316, Int.negSucc 1408940,
    Int.negSucc 574058, Int.ofNat 670885, Int.negSucc 316905, Int.negSucc 46670, Int.ofNat 2751926, Int.ofNat 2184575, Int.negSucc 6175824, Int.negSucc 10985414,
    Int.ofNat 3627695, Int.ofNat 25920303, Int.ofNat 17589308, Int.ofNat 9499226, Int.negSucc 298488900, Int.ofNat 871667793, Int.negSucc 1746209339, Int.negSucc 2000034588,
    Int.ofNat 24914740311, Int.negSucc 68694311240, Int.ofNat 86429288916, Int.negSucc 15089182501, Int.negSucc 125294831208, Int.ofNat 222557137593, Int.negSucc 209280879959, Int.ofNat 149677445909
],
  [
    Int.ofNat 61721101017179, Int.negSucc 35085404524776, Int.negSucc 87850995685206, Int.ofNat 68802643936000, Int.ofNat 25488443079738, Int.negSucc 48948333994030, Int.ofNat 6734444668550, Int.ofNat 18308692233548,
    Int.negSucc 9253689094802, Int.negSucc 2491398230054, Int.ofNat 3559844724970, Int.negSucc 879584258510, Int.negSucc 303591120145, Int.ofNat 274042361122, Int.negSucc 93035171128, Int.ofNat 19143670437,
    Int.negSucc 2511304402, Int.ofNat 203341369, Int.negSucc 14099638, Int.negSucc 12155677, Int.negSucc 8302111, Int.ofNat 2166240, Int.ofNat 15347384, Int.ofNat 7163628,
    Int.negSucc 12835362, Int.negSucc 6909030, Int.ofNat 7664640, Int.ofNat 2735793, Int.negSucc 3547136, Int.ofNat 180343, Int.ofNat 1194727, Int.negSucc 1160502,
    Int.ofNat 53371, Int.ofNat 1187970, Int.negSucc 1219122, Int.negSucc 1526823, Int.ofNat 3003464, Int.ofNat 4147274, Int.negSucc 4529917, Int.negSucc 11784238,
    Int.ofNat 118153, Int.ofNat 23626517, Int.ofNat 19858561, Int.ofNat 20151976, Int.negSucc 343760560, Int.ofNat 1097255421, Int.negSucc 2493979023, Int.negSucc 712912263,
    Int.ofNat 25260749973, Int.negSucc 76010245932, Int.ofNat 103671264047, Int.negSucc 34263063874, Int.negSucc 118638446036, Int.ofNat 231424242175, Int.negSucc 220801188540, Int.ofNat 154147020602
],
  [
    Int.ofNat 82434985368875, Int.negSucc 46288777918062, Int.negSucc 117879500167651, Int.ofNat 90971922769749, Int.ofNat 35277206854682, Int.negSucc 65145137408844, Int.ofNat 7986621246844, Int.ofNat 24782981837248,
    Int.negSucc 12035305510833, Int.negSucc 3598875859417, Int.ofNat 4781133622825, Int.negSucc 1122558362639, Int.negSucc 436187611128, Int.ofNat 374531522392, Int.negSucc 125593751194, Int.ofNat 25649542053,
    Int.negSucc 3345642948, Int.ofNat 270463793, Int.negSucc 16700653, Int.negSucc 14605995, Int.negSucc 10457399, Int.ofNat 2337524, Int.ofNat 19489389, Int.ofNat 9406085,
    Int.negSucc 17145380, Int.negSucc 9576812, Int.ofNat 10765589, Int.ofNat 4588107, Int.negSucc 5196117, Int.negSucc 1139500, Int.ofNat 1292673, Int.negSucc 585796,
    Int.ofNat 1339863, Int.ofNat 2250592, Int.negSucc 3003654, Int.negSucc 4611547, Int.ofNat 3275200, Int.ofNat 8075085, Int.negSucc 675902, Int.negSucc 12745064,
    Int.negSucc 7388645, Int.ofNat 17339568, Int.ofNat 23472067, Int.ofNat 42387310, Int.negSucc 426726897, Int.ofNat 1544104426, Int.negSucc 4033579948, Int.ofNat 2205198725,
    Int.ofNat 24689132367, Int.negSucc 88333603496, Int.ofNat 136713454721, Int.negSucc 75262071419, Int.negSucc 97598272550, Int.ofNat 239201758491, Int.negSucc 235143538400, Int.ofNat 156288334296
],
  [
    Int.ofNat 62115772506638, Int.negSucc 35375782847881, Int.negSucc 88349632121253, Int.ofNat 69348918623601, Int.ofNat 25508537883777, Int.negSucc 49287623167018, Int.ofNat 6894008277623, Int.ofNat 18387368309333,
    Int.negSucc 9350150255493, Int.negSucc 2475933216729, Int.ofNat 3579469419442, Int.negSucc 891214734870, Int.negSucc 301989988879, Int.ofNat 274809873103, Int.negSucc 93476704540, Int.ofNat 19256211433,
    Int.negSucc 2528009012, Int.ofNat 206015808, Int.negSucc 12951498, Int.negSucc 12101428, Int.negSucc 9343091, Int.ofNat 500748, Int.ofNat 14551804, Int.ofNat 9025167,
    Int.negSucc 11256941, Int.negSucc 8176546, Int.ofNat 6704903, Int.ofNat 3400940, Int.negSucc 3366734, Int.negSucc 48208, Int.ofNat 1466682, Int.negSucc 1141372,
    Int.negSucc 571143, Int.ofNat 1187780, Int.negSucc 116410, Int.negSucc 1328338, Int.ofNat 1248853, Int.ofNat 3097113, Int.negSucc 2307112, Int.negSucc 8535638,
    Int.negSucc 937620, Int.ofNat 17156610, Int.ofNat 15577736, Int.ofNat 22512600, Int.negSucc 306347561, Int.ofNat 1041544345, Int.negSucc 2544856735, Int.ofNat 447290150,
    Int.ofNat 20019868692, Int.negSucc 64830614881, Int.ofNat 93225177819, Int.negSucc 39120142231, Int.negSucc 90903297959, Int.ofNat 190591712486, Int.negSucc 182856734569, Int.ofNat 124038371508
],
  [
    Int.ofNat 57013662380055, Int.negSucc 32667530404766, Int.negSucc 80904201790684, Int.ofNat 63970946132723, Int.ofNat 22986493296049, Int.negSucc 45318642256969, Int.ofNat 6676068570597, Int.ofNat 16762909996575,
    Int.negSucc 8694003556038, Int.negSucc 2178768763417, Int.ofNat 3276228373127, Int.negSucc 836039472718, Int.negSucc 266576381961, Int.ofNat 249293164731, Int.negSucc 85337661548, Int.ofNat 17646209092,
    Int.negSucc 2323096136, Int.ofNat 190180883, Int.negSucc 11796656, Int.negSucc 11497618, Int.negSucc 9307786, Int.negSucc 319797, Int.ofNat 13151392, Int.ofNat 9348416,
    Int.negSucc 9417946, Int.negSucc 8097195, Int.ofNat 5452718, Int.ofNat 3224038, Int.negSucc 2856082, Int.ofNat 213615, Int.ofNat 1584794, Int.negSucc 1301387,
    Int.negSucc 1225268, Int.ofNat 902813, Int.ofNat 879402, Int.negSucc 407851, Int.ofNat 380866, Int.ofNat 1605725, Int.negSucc 2316926, Int.negSucc 6918229,
    Int.ofNat 445646, Int.ofNat 15970835, Int.ofNat 13043091, Int.ofNat 17666228, Int.negSucc 264527870, Int.ofNat 880845664, Int.negSucc 2104979163, Int.ofNat 93612557,
    Int.ofNat 17791399355, Int.negSucc 55899831089, Int.ofNat 78184823422, Int.negSucc 28543283180, Int.negSucc 84877975417, Int.ofNat 169501710875, Int.negSucc 160660845788, Int.ofNat 108838364200
]
]

private def cd_HH_l2a_c6_fst_p1 : List (List Int) := [
  [
    Int.ofNat 82357721240430, Int.negSucc 46339879418240, Int.negSucc 117678673188575, Int.ofNat 91038791672742, Int.ofNat 35039635921301, Int.negSucc 65121663365604, Int.ofNat 8145857271914, Int.ofNat 24704770008616,
    Int.negSucc 12077369968119, Int.negSucc 3550568563902, Int.ofNat 4772153033016, Int.negSucc 1130097735561, Int.negSucc 430710157202, Int.ofNat 372771133379, Int.negSucc 125256616480, Int.ofNat 25611343437,
    Int.negSucc 3343402542, Int.ofNat 272267057, Int.negSucc 14814110, Int.negSucc 14388869, Int.negSucc 11927152, Int.negSucc 183602, Int.ofNat 18136048, Int.ofNat 12123777,
    Int.negSucc 14656537, Int.negSucc 11412836, Int.ofNat 9260025, Int.ofNat 5565854, Int.negSucc 4900145, Int.negSucc 1495702, Int.ofNat 1692199, Int.negSucc 535062,
    Int.ofNat 417202, Int.ofNat 2246221, Int.negSucc 1371355, Int.negSucc 4348346, Int.ofNat 629236, Int.ofNat 6565069, Int.ofNat 2805839, Int.negSucc 7844402,
    Int.negSucc 9291640, Int.ofNat 7198972, Int.ofNat 17234088, Int.ofNat 45938752, Int.negSucc 362366963, Int.ofNat 1427810662, Int.negSucc 4024763443, Int.ofNat 3878588201,
    Int.ofNat 16366000162, Int.negSucc 69713694758, Int.ofNat 117932522174, Int.negSucc 80397179939, Int.negSucc 54617514448, Int.ofNat 173284544290, Int.negSucc 173092170855, Int.ofNat 107260590608
],
  [
    Int.ofNat 70396224610363, Int.negSucc 39841912165818, Int.negSucc 100365350449852, Int.ofNat 78190898673545, Int.ofNat 29448204507184, Int.negSucc 55756801748741, Int.ofNat 7372656031248, Int.ofNat 20982227619461,
    Int.negSucc 10454824773891, Int.negSucc 2924501093395, Int.ofNat 4068160337398, Int.negSucc 987163040519, Int.negSucc 355674769469, Int.ofNat 315165812689, Int.negSucc 106522680846, Int.ofNat 21857972454,
    Int.negSucc 2860841637, Int.ofNat 234735195, Int.negSucc 11670045, Int.negSucc 12558350, Int.negSucc 11595615, Int.negSucc 2114405, Int.ofNat 14643487, Int.ofNat 12676270,
    Int.negSucc 10443415, Int.negSucc 11192431, Int.ofNat 6509882, Int.ofNat 5322220, Int.negSucc 3810992, Int.negSucc 1203707, Int.ofNat 1854458, Int.negSucc 677611,
    Int.negSucc 759612, Int.ofNat 1734955, Int.ofNat 586066, Int.negSucc 2771614, Int.negSucc 1496704, Int.ofNat 3570056, Int.ofNat 3788729, Int.negSucc 3290945,
    Int.negSucc 7202043, Int.ofNat 1617895, Int.ofNat 9879543, Int.ofNat 37967104, Int.negSucc 270029968, Int.ofNat 1128200544, Int.negSucc 3320051977, Int.ofNat 3976705734,
    Int.ofNat 9639048819, Int.negSucc 48743913196, Int.ofNat 87994048173, Int.negSucc 67432394742, Int.negSucc 26863478235, Int.ofNat 114011946447, Int.negSucc 115101992569, Int.ofNat 66354381419
],
  [
    Int.ofNat 47904236956846, Int.negSucc 27642459579896, Int.negSucc 67791854235710, Int.ofNat 54063068643674, Int.ofNat 18893210300945, Int.negSucc 38155466136613, Int.ofNat 5952409701572, Int.ofNat 13971739619042,
    Int.negSucc 7414812661322, Int.negSucc 1738235631577, Int.ofNat 2743571159362, Int.negSucc 720165314981, Int.negSucc 213548583704, Int.ofNat 206562504328, Int.negSucc 71250394898, Int.ofNat 14798075344,
    Int.negSucc 1954071307, Int.ofNat 162895337, Int.negSucc 7400688, Int.negSucc 9522532, Int.negSucc 10034084, Int.negSucc 3880164, Int.ofNat 9200421, Int.ofNat 11834414,
    Int.negSucc 4305064, Int.negSucc 9448078, Int.ofNat 2345269, Int.ofNat 4042394, Int.negSucc 1924591, Int.negSucc 201538, Int.ofNat 1940670, Int.negSucc 1118216,
    Int.negSucc 2499800, Int.ofNat 686571, Int.ofNat 3261701, Int.ofNat 310389, Int.negSucc 3465405, Int.negSucc 1145244, Int.ofNat 2544366, Int.ofNat 1073371,
    Int.negSucc 1490573, Int.ofNat 157591, Int.ofNat 1966497, Int.ofNat 18451766, Int.negSucc 135054603, Int.ofNat 578182642, Int.negSucc 1729513120, Int.ofNat 2259775939,
    Int.ofNat 3852969825, Int.negSucc 21884754469, Int.ofNat 39932711227, Int.negSucc 29818834418, Int.negSucc 14791985348, Int.ofNat 54840244232, Int.negSucc 52415755469, Int.ofNat 26407933369
],
  [
    Int.ofNat 65266882552533, Int.negSucc 36889854814039, Int.negSucc 93098986774430, Int.ofNat 72414444866861, Int.ofNat 27408149641151, Int.negSucc 51673978637279, Int.ofNat 6749040304422, Int.ofNat 19481333453101,
    Int.negSucc 9665088367942, Int.negSucc 2734637547607, Int.ofNat 3773941568176, Int.negSucc 910722947332, Int.negSucc 332400198137, Int.ofNat 292931920999, Int.negSucc 98876601057, Int.ofNat 20271754264,
    Int.negSucc 2651294686, Int.ofNat 218880617, Int.negSucc 9048827, Int.negSucc 11173382, Int.negSucc 11684478, Int.negSucc 3872586, Int.ofNat 12429677, Int.ofNat 13676792,
    Int.negSucc 7932316, Int.negSucc 11777492, Int.ofNat 5087637, Int.ofNat 5831921, Int.negSucc 3429545, Int.negSucc 1655620, Int.ofNat 1951923, Int.negSucc 392427,
    Int.negSucc 1098589, Int.ofNat 1747114, Int.ofNat 1401022, Int.negSucc 2946512, Int.negSucc 3404006, Int.ofNat 2855393, Int.ofNat 7170855, Int.ofNat 925285,
    Int.negSucc 9882997, Int.negSucc 8742108, Int.ofNat 4556335, Int.ofNat 41066402, Int.negSucc 193131863, Int.ofNat 955829597, Int.negSucc 3147328374, Int.ofNat 5422868133,
    Int.ofNat 1005941023, Int.negSucc 28178544469, Int.ofNat 65652861874, Int.negSucc 70043215698, Int.ofNat 17856208348, Int.ofNat 42520988469, Int.negSucc 47633869753, Int.ofNat 14321174188
],
  [
    Int.ofNat 61684058917404, Int.negSucc 34717523323102, Int.negSucc 88128749252123, Int.ofNat 68201757401045, Int.ofNat 26221578345443, Int.negSucc 48777649707719, Int.ofNat 6118839257529, Int.ofNat 18496648773205,
    Int.negSucc 9050914133087, Int.negSucc 2654411096681, Int.ofNat 3573566065076, Int.negSucc 847248384248, Int.negSucc 322072216594, Int.ofNat 279046426463, Int.negSucc 93793795681, Int.ofNat 19179406911,
    Int.negSucc 2503275895, Int.ofNat 207695010, Int.negSucc 6662260, Int.negSucc 9845693, Int.negSucc 11702963, Int.negSucc 5378132, Int.ofNat 10566316, Int.ofNat 14500659,
    Int.negSucc 5987160, Int.negSucc 12354174, Int.ofNat 4079984, Int.ofNat 6431055, Int.negSucc 3216443, Int.negSucc 2269887, Int.ofNat 1968123, Int.negSucc 174,
    Int.negSucc 1146937, Int.ofNat 1881195, Int.ofNat 1847114, Int.negSucc 3502016, Int.negSucc 5100756, Int.ofNat 2573603, Int.ofNat 10703812, Int.ofNat 5048331,
    Int.negSucc 12815892, Int.negSucc 19311076, Int.negSucc 1099082, Int.ofNat 46327802, Int.negSucc 138459295, Int.ofNat 892000451, Int.negSucc 3309592121, Int.ofNat 7393171693,
    Int.negSucc 7095356770, Int.negSucc 12077235574, Int.ofNat 52949229983, Int.negSucc 82606958435, Int.ofNat 64839340053, Int.negSucc 21931266593, Int.ofNat 10258762928, Int.negSucc 30989457395
],
  [
    Int.ofNat 24151833422028, Int.negSucc 14158556589380, Int.negSucc 33966243718933, Int.ofNat 27614537941335, Int.ofNat 9044755373779, Int.negSucc 19325235908966, Int.ofNat 3392875847046, Int.ofNat 6914962806960,
    Int.negSucc 3863740355626, Int.negSucc 770762015844, Int.ofNat 1372666242018, Int.negSucc 383286189238, Int.negSucc 95749582296, Int.ofNat 100829932291, Int.negSucc 35406324170, Int.ofNat 7427551445,
    Int.negSucc 987363025, Int.ofNat 86700437, Int.ofNat 366466, Int.negSucc 4378950, Int.negSucc 8345514, Int.negSucc 7525251, Int.ofNat 1690519, Int.ofNat 12001483,
    Int.ofNat 3324024, Int.negSucc 8831941, Int.negSucc 2155337, Int.ofNat 4187518, Int.negSucc 304424, Int.negSucc 859439, Int.ofNat 1864928, Int.negSucc 477454,
    Int.negSucc 3335287, Int.ofNat 321507, Int.ofNat 5311349, Int.ofNat 824774, Int.negSucc 7608046, Int.negSucc 4064610, Int.ofNat 8799840, Int.ofNat 11432325,
    Int.negSucc 4511526, Int.negSucc 21923532, Int.negSucc 13172685, Int.ofNat 16768461, Int.ofNat 67959073, Int.ofNat 59501563, Int.negSucc 915770407, Int.ofNat 4885974733,
    Int.negSucc 16088138526, Int.ofNat 28657505760, Int.negSucc 18902074585, Int.negSucc 28123770381, Int.ofNat 86494957040, Int.negSucc 114331651009, Int.ofNat 106499558134, Int.negSucc 91707653801
],
  [
    Int.ofNat 22383789406653, Int.negSucc 12871380313295, Int.negSucc 31718943816293, Int.ofNat 25188860646798, Int.ofNat 8924274450916, Int.negSucc 17809371455919, Int.ofNat 2702326159556, Int.ofNat 6553400593830,
    Int.negSucc 3438753899630, Int.negSucc 833374601631, Int.ofNat 1283835768385, Int.negSucc 332316049032, Int.negSucc 102213297768, Int.ofNat 97186030788, Int.negSucc 33400338158, Int.ofNat 6919404003,
    Int.negSucc 911342872, Int.ofNat 79928387, Int.ofNat 1340381, Int.negSucc 3339419, Int.negSucc 7505694, Int.negSucc 7295064, Int.ofNat 1095850, Int.ofNat 11144313,
    Int.ofNat 3132690, Int.negSucc 8409760, Int.negSucc 1791210, Int.ofNat 4331616, Int.negSucc 490686, Int.negSucc 1423272, Int.ofNat 1616330, Int.negSucc 8956,
    Int.negSucc 2549003, Int.ofNat 598637, Int.ofNat 4327363, Int.negSucc 417074, Int.negSucc 7428178, Int.negSucc 2555665, Int.ofNat 10740570, Int.ofNat 11905952,
    Int.negSucc 7975720, Int.negSucc 27068823, Int.negSucc 13154613, Int.ofNat 22698811, Int.ofNat 85605917, Int.ofNat 55475552, Int.negSucc 1069429201, Int.ofNat 5843690647,
    Int.negSucc 19372895369, Int.ofNat 34355385484, Int.negSucc 21746129041, Int.negSucc 36458203062, Int.ofNat 108066353651, Int.negSucc 141500601189, Int.ofNat 130564148392, Int.negSucc 111239326272
],
  [
    Int.ofNat 24469668951172, Int.negSucc 13532956060343, Int.negSucc 35188082066038, Int.ofNat 26669143708343, Int.ofNat 10918227973309, Int.negSucc 19252266967616, Int.ofNat 2005412227868, Int.ofNat 7474720620213,
    Int.negSucc 3454371044330, Int.negSucc 1166472137678, Int.ofNat 1428544502833, Int.negSucc 314152381160, Int.negSucc 140639621191, Int.ofNat 114261486756, Int.negSucc 37769311819, Int.ofNat 7640901669,
    Int.negSucc 988512339, Int.ofNat 85549348, Int.ofNat 2560415, Int.negSucc 2304646, Int.negSucc 7043529, Int.negSucc 7428959, Int.ofNat 853537, Int.ofNat 10917167,
    Int.ofNat 2422519, Int.negSucc 8733398, Int.negSucc 894036, Int.ofNat 5144582, Int.negSucc 1047507, Int.negSucc 2612949, Int.ofNat 1331549, Int.ofNat 809141,
    Int.negSucc 1305258, Int.ofNat 1231394, Int.ofNat 2882837, Int.negSucc 2778644, Int.negSucc 7698652, Int.negSucc 45805, Int.ofNat 14948712, Int.ofNat 13730993,
    Int.negSucc 14282790, Int.negSucc 37772237, Int.negSucc 14872633, Int.ofNat 36740135, Int.ofNat 91687905, Int.ofNat 195965390, Int.negSucc 1842133824, Int.ofNat 8545079326,
    Int.negSucc 25556153560, Int.ofNat 40602804607, Int.negSucc 15835650940, Int.negSucc 65287010081, Int.ofNat 153959167455, Int.negSucc 187200476206, Int.ofNat 167391513515, Int.negSucc 143141673056
]
]

private def cd_HH_l2a_c6_fst_p2 : List (List Int) := [
  [
    Int.negSucc 18892697540304, Int.ofNat 10428961955135, Int.ofNat 27187957977354, Int.negSucc 20560207652691, Int.negSucc 8474182406930, Int.ofNat 14859357130169, Int.negSucc 1513346219771, Int.negSucc 5784935796784,
    Int.ofNat 2657144335832, Int.ofNat 910313896711, Int.negSucc 1104437261757, Int.ofNat 240990169755, Int.ofNat 109591884856, Int.negSucc 88516697987, Int.ofNat 29199265998, Int.negSucc 5906328697,
    Int.ofNat 765711380, Int.negSucc 55630004, Int.ofNat 10305821, Int.ofNat 4368281, Int.negSucc 2214050, Int.negSucc 8756088, Int.negSucc 8999417, Int.ofNat 6559453,
    Int.ofNat 11905919, Int.negSucc 3793751, Int.negSucc 7181869, Int.ofNat 2299637, Int.ofNat 2045194, Int.negSucc 1182464, Int.ofNat 912699, Int.ofNat 499409,
    Int.negSucc 3002746, Int.negSucc 386937, Int.ofNat 5672338, Int.ofNat 1393197, Int.negSucc 9444551, Int.negSucc 6301643, Int.ofNat 12387455, Int.ofNat 19502351,
    Int.negSucc 5576960, Int.negSucc 39426879, Int.negSucc 26801468, Int.ofNat 4947973, Int.ofNat 302180502, Int.negSucc 665360854, Int.ofNat 669221304, Int.ofNat 5743933587,
    Int.negSucc 34046599326, Int.ofNat 80884613853, Int.negSucc 87896909991, Int.negSucc 9620463865, Int.ofNat 173964954693, Int.negSucc 277841239182, Int.ofNat 261076465818, Int.negSucc 200101223073
],
  [
    Int.negSucc 41363560612292, Int.ofNat 23048716092736, Int.ofNat 59318630042551, Int.negSucc 45361163667008, Int.negSucc 18085925727964, Int.ofNat 32617643283990, Int.negSucc 3693883979651, Int.negSucc 12539086270491,
    Int.ofNat 5938794660624, Int.ofNat 1890360110097, Int.negSucc 2407564027555, Int.ofNat 547137370361, Int.ofNat 228393145619, Int.negSucc 190580278751, Int.ofNat 63431195321, Int.negSucc 12897296895,
    Int.ofNat 1677376566, Int.negSucc 130694611, Int.ofNat 13260846, Int.ofNat 7999820, Int.ofNat 1620919, Int.negSucc 7510023, Int.negSucc 13208076, Int.ofNat 2064125,
    Int.ofNat 14765682, Int.ofNat 167426, Int.negSucc 9074881, Int.ofNat 242203, Int.ofNat 3284669, Int.negSucc 459497, Int.ofNat 321399, Int.ofNat 517398,
    Int.negSucc 2840284, Int.negSucc 1066751, Int.ofNat 5426032, Int.ofNat 2691866, Int.negSucc 8303957, Int.negSucc 7522308, Int.ofNat 9577828, Int.ofNat 18864935,
    Int.negSucc 1875807, Int.negSucc 35406464, Int.negSucc 27500931, Int.negSucc 10719395, Int.ofNat 377799678, Int.negSucc 1057672730, Int.ofNat 1978378315, Int.ofNat 3371701832,
    Int.negSucc 34030148712, Int.ofNat 92082314342, Int.negSucc 115703842111, Int.ofNat 22205044989, Int.ofNat 162029238650, Int.negSucc 291282745354, Int.ofNat 278724085496, Int.negSucc 205732854932
],
  [
    Int.negSucc 31843030883749, Int.ofNat 18377464015504, Int.ofNat 45060546481146, Int.negSucc 35942158412364, Int.negSucc 12553532534550, Int.ofNat 25365534821547, Int.negSucc 3961617434761, Int.negSucc 9287006069611,
    Int.ofNat 4931095522631, Int.ofNat 1154269873517, Int.negSucc 1823886561912, Int.ofNat 479101806336, Int.ofNat 141767737414, Int.negSucc 137265766467, Int.ofNat 47350775103, Int.negSucc 9838407305,
    Int.ofNat 1300465051, Int.negSucc 102694613, Int.ofNat 11572979, Int.ofNat 7751620, Int.ofNat 2564602, Int.negSucc 5224509, Int.negSucc 10609538, Int.ofNat 198236,
    Int.ofNat 10250535, Int.ofNat 594650, Int.negSucc 5764752, Int.ofNat 712854, Int.ofNat 1921368, Int.negSucc 1622155, Int.negSucc 244730, Int.ofNat 1374118,
    Int.negSucc 458791, Int.negSucc 132273, Int.ofNat 2016880, Int.negSucc 712740, Int.negSucc 5962922, Int.negSucc 2472899, Int.ofNat 11384257, Int.ofNat 15401144,
    Int.negSucc 8450393, Int.negSucc 37438894, Int.negSucc 21451129, Int.ofNat 6171657, Int.ofNat 296532282, Int.negSucc 685703252, Int.ofNat 806589659, Int.ofNat 5090866045,
    Int.negSucc 31860720710, Int.ofNat 76401395178, Int.negSucc 82913538185, Int.negSucc 10689244729, Int.ofNat 168384788498, Int.negSucc 267408530675, Int.ofNat 249125494872, Int.negSucc 188128871512
],
  [
    Int.negSucc 61755032745798, Int.ofNat 35043298956923, Int.ofNat 87958039794460, Int.negSucc 68741665458566, Int.negSucc 25635427692942, Int.ofNat 48950960025031, Int.negSucc 6629801249087, Int.negSucc 18354601474813,
    Int.ofNat 9224172890994, Int.ofNat 2521981842071, Int.negSucc 3564752141182, Int.ofNat 874496487146, Int.ofNat 307049029923, Int.negSucc 275108989945, Int.ofNat 93228468760, Int.negSucc 19163616643,
    Int.ofNat 2512246143, Int.negSucc 201565260, Int.ofNat 15987619, Int.ofNat 12443202, Int.ofNat 6939550, Int.negSucc 4584986, Int.negSucc 16684321, Int.negSucc 4598125,
    Int.ofNat 15203376, Int.ofNat 5156314, Int.negSucc 9073587, Int.negSucc 1764797, Int.ofNat 3812899, Int.negSucc 584749, Int.negSucc 838013, Int.ofNat 1253150,
    Int.negSucc 869851, Int.negSucc 1162603, Int.ofNat 2722677, Int.ofNat 1682110, Int.negSucc 5569691, Int.negSucc 5547661, Int.ofNat 8027426, Int.ofNat 16698354,
    Int.negSucc 2010955, Int.negSucc 33839488, Int.negSucc 26360337, Int.negSucc 16132075, Int.ofNat 401473184, Int.negSucc 1179614211, Int.ofNat 2397383377, Int.ofNat 2559878679,
    Int.negSucc 33444737330, Int.ofNat 93243970870, Int.negSucc 119340375444, Int.ofNat 25752996320, Int.ofNat 162673235472, Int.negSucc 295391029204, Int.ofNat 279900769781, Int.negSucc 200961947728
],
  [
    Int.negSucc 88373346197484, Int.ofNat 49657834645779, Int.ofNat 126338165336571, Int.negSucc 97580931260198, Int.negSucc 37743736481897, Int.ofNat 69851831775626, Int.negSucc 8622916248806, Int.negSucc 26548243392503,
    Int.ofNat 12921841386059, Int.ofNat 3841706063700, Int.negSucc 5123924727632, Int.ofNat 1206573854018, Int.ofNat 465753816466, Int.negSucc 400996300231, Int.ofNat 134560633943, Int.negSucc 27492210261,
    Int.ofNat 3587071128, Int.negSucc 290362275, Int.ofNat 17619782, Int.ofNat 15668788, Int.ofNat 11504137, Int.negSucc 2054752, Int.negSucc 20675307, Int.negSucc 10594589,
    Int.ofNat 17921056, Int.ofNat 10598707, Int.negSucc 11247522, Int.negSucc 5073070, Int.ofNat 5502576, Int.ofNat 1246784, Int.negSucc 1469105, Int.ofNat 647430,
    Int.negSucc 1227461, Int.negSucc 2392463, Int.ofNat 2876161, Int.ofNat 4818569, Int.negSucc 3042032, Int.negSucc 8300880, Int.ofNat 239321, Int.ofNat 12842817,
    Int.ofNat 8046545, Int.negSucc 17133659, Int.negSucc 24093090, Int.negSucc 45644838, Int.ofNat 446626044, Int.negSucc 1632016313, Int.ofNat 4303295876, Int.negSucc 2582630457,
    Int.negSucc 25198214583, Int.ofNat 91663015310, Int.negSucc 143182631134, Int.ofNat 80803418203, Int.ofNat 98473310610, Int.negSucc 246344945745, Int.ofNat 242420143286, Int.negSucc 159978185496
],
  [
    Int.negSucc 64009110707371, Int.ofNat 36519950434136, Int.ofNat 90979547901169, Int.negSucc 71568753822658, Int.negSucc 26143346478313, Int.ofNat 50815990962983, Int.negSucc 7220416832169, Int.negSucc 18909348368184,
    Int.ofNat 9672277464127, Int.ofNat 2520048296698, Int.negSucc 3685404808494, Int.ofNat 924357115571, Int.ofNat 307663443165, Int.negSucc 282203256220, Int.ofNat 96173492991, Int.negSucc 19832993263,
    Int.ofNat 2605508535, Int.negSucc 214441001, Int.ofNat 11177989, Int.ofNat 12130451, Int.ofNat 11183410, Int.ofNat 2255476, Int.negSucc 13457375, Int.negSucc 12232336,
    Int.ofNat 8885663, Int.ofNat 10429831, Int.negSucc 5295791, Int.negSucc 4620484, Int.ofNat 3162590, Int.ofNat 520677, Int.negSucc 1911743, Int.ofNat 1066097,
    Int.ofNat 1517326, Int.negSucc 1255091, Int.negSucc 1609782, Int.ofNat 1182654, Int.ofNat 1670809, Int.negSucc 1531433, Int.negSucc 1604674, Int.ofNat 3057491,
    Int.ofNat 2953858, Int.negSucc 5983654, Int.negSucc 8241839, Int.negSucc 27817059, Int.ofNat 253449428, Int.negSucc 999189733, Int.ofNat 2794976473, Int.negSucc 2680298487,
    Int.negSucc 11332417957, Int.ofNat 47875610586, Int.negSucc 79941283913, Int.ofNat 52025566644, Int.ofNat 42663190238, Int.negSucc 124368144742, Int.ofNat 122602781219, Int.negSucc 75650607439
],
  [
    Int.negSucc 51493560986502, Int.ofNat 29561920828517, Int.ofNat 73016057489974, Int.negSucc 57869287757488, Int.negSucc 20636597117370, Int.ofNat 40953129167286, Int.negSucc 6130826530828, Int.negSucc 15106134440141,
    Int.ofNat 7884366454144, Int.ofNat 1940510999952, Int.negSucc 2956192149385, Int.ofNat 760260154195, Int.ofNat 237702404026, Int.negSucc 224301340001, Int.ofNat 76943520062, Int.negSucc 15928413920,
    Int.ofNat 2098229611, Int.negSucc 174791343, Int.ofNat 7420229, Int.ofNat 9822783, Int.ofNat 10608685, Int.ofNat 4281670, Int.negSucc 9663763, Int.negSucc 12656885,
    Int.ofNat 4688836, Int.ofNat 10241652, Int.negSucc 2701882, Int.negSucc 4586856, Int.ofNat 2211444, Int.ofNat 579982, Int.negSucc 2014415, Int.ofNat 943267,
    Int.ofNat 2331752, Int.negSucc 920879, Int.negSucc 3078106, Int.ofNat 409571, Int.ofNat 3845963, Int.ofNat 372171, Int.negSucc 4228600, Int.negSucc 1662387,
    Int.ofNat 4070434, Int.ofNat 3619450, Int.negSucc 2167496, Int.negSucc 24101645, Int.ofNat 129254209, Int.negSucc 603215185, Int.ofNat 1925746121, Int.negSucc 3061165235,
    Int.negSucc 1611365566, Int.ofNat 18490476128, Int.negSucc 38945801418, Int.ofNat 36035362793, Int.ofNat 950970881, Int.negSucc 38091651713, Int.ofNat 36885907330, Int.negSucc 12366087788
],
  [
    Int.negSucc 66528984185847, Int.ofNat 37403673175785, Int.ofNat 95089609422548, Int.negSucc 73492992894295, Int.negSucc 28369113526310, Int.ofNat 52592460538689, Int.negSucc 6527628744639, Int.negSucc 19972974278854,
    Int.ofNat 9738743732297, Int.ofNat 2882234907692, Int.negSucc 3856148950905, Int.ofNat 910077132090, Int.ofNat 349556419248, Int.negSucc 301570836842, Int.ofNat 101255859905, Int.negSucc 20691639565,
    Int.ofNat 2699310415, Int.negSucc 223870509, Int.ofNat 7095568, Int.ofNat 10510695, Int.ofNat 12535022, Int.ofNat 5767813, Int.negSucc 11357236, Int.negSucc 15546202,
    Int.ofNat 6515143, Int.ofNat 13288283, Int.negSucc 4468315, Int.negSucc 6967176, Int.ofNat 3500112, Int.ofNat 2528113, Int.negSucc 2085583, Int.negSucc 60264,
    Int.ofNat 1130564, Int.negSucc 2069825, Int.negSucc 1873676, Int.ofNat 3929107, Int.ofNat 5492381, Int.negSucc 2914054, Int.negSucc 11751832, Int.negSucc 5598371,
    Int.ofNat 14056386, Int.ofNat 21414149, Int.ofNat 1543188, Int.negSucc 50793839, Int.ofNat 152468695, Int.negSucc 987721476, Int.ofNat 3666763762, Int.negSucc 8212321183,
    Int.ofNat 7913041230, Int.ofNat 13435485263, Int.negSucc 59113848272, Int.ofNat 92491974612, Int.negSucc 72996346357, Int.ofNat 25052629682, Int.negSucc 11380790507, Int.ofNat 33821242551
]
]

private def cd_HH_l2a_c6_fst_p3 : List (List Int) := [
  [
    Int.negSucc 14502598465241, Int.ofNat 8271006972863, Int.ofNat 20615907340881, Int.negSucc 16209374074885, Int.negSucc 5929368187045, Int.ofNat 11510290694927, Int.negSucc 1630246920092, Int.negSucc 4284708291940,
    Int.ofNat 2188806147126, Int.ofNat 572331755906, Int.negSucc 834811079033, Int.ofNat 208981718412, Int.ofNat 69918541584, Int.negSucc 63986560362, Int.ofNat 21802653436, Int.negSucc 4491589380,
    Int.ofNat 588583546, Int.negSucc 54853939, Int.negSucc 4920593, Int.ofNat 1166084, Int.ofNat 7139816, Int.ofNat 9251711, Int.ofNat 1967363, Int.negSucc 11818299,
    Int.negSucc 6241332, Int.ofNat 8747799, Int.ofNat 3493579, Int.negSucc 4863055, Int.ofNat 12317, Int.ofNat 2089418, Int.negSucc 1615207, Int.negSucc 469910,
    Int.ofNat 2711492, Int.negSucc 654228, Int.negSucc 5016194, Int.ofNat 887535, Int.ofNat 9608035, Int.ofNat 3133896, Int.negSucc 15116127, Int.negSucc 17182754,
    Int.ofNat 11666922, Int.ofNat 40620679, Int.ofNat 20058663, Int.negSucc 27159732, Int.negSucc 181028743, Int.ofNat 144759383, Int.ofNat 919664153, Int.negSucc 7847272645,
    Int.ofNat 30471173548, Int.negSucc 59946110568, Int.ofNat 48155100326, Int.ofNat 42896491604, Int.negSucc 167549702156, Int.ofNat 233323669360, Int.negSucc 216051599628, Int.ofNat 176950890564
],
  [
    Int.ofNat 23313130858433, Int.negSucc 12685340469808, Int.negSucc 33724458172481, Int.ofNat 25074423404235, Int.ofNat 10853629289379, Int.negSucc 18261493514741, Int.ofNat 1543399842750, Int.ofNat 7244100832034,
    Int.negSucc 3174479470469, Int.negSucc 1210494349651, Int.ofNat 1371302657810, Int.negSucc 280546178992, Int.negSucc 145116680287, Int.ofNat 111966265434, Int.negSucc 36461721755, Int.ofNat 7313801997,
    Int.negSucc 941724183, Int.ofNat 69769353, Int.negSucc 10307452, Int.negSucc 4528678, Int.ofNat 1847115, Int.ofNat 8602459, Int.ofNat 9663488, Int.negSucc 6015685,
    Int.negSucc 12834583, Int.ofNat 3049428, Int.ofNat 7987926, Int.negSucc 1634654, Int.negSucc 2544933, Int.ofNat 549803, Int.negSucc 920737, Int.negSucc 130776,
    Int.ofNat 3581049, Int.ofNat 792741, Int.negSucc 6452988, Int.negSucc 2817690, Int.ofNat 9355706, Int.ofNat 8139131, Int.negSucc 9879116, Int.negSucc 19407980,
    Int.ofNat 850721, Int.ofNat 33978732, Int.ofNat 28629727, Int.ofNat 4195587, Int.negSucc 289891615, Int.ofNat 675137711, Int.negSucc 869018067, Int.negSucc 4767456276,
    Int.ofNat 30905825124, Int.negSucc 75364607489, Int.ofNat 84626431500, Int.ofNat 2994364556, Int.negSucc 155105639635, Int.ofNat 252795823530, Int.negSucc 236905907998, Int.ofNat 178417197129
],
  [
    Int.ofNat 43106715330159, Int.negSucc 24576525646264, Int.negSucc 61287364620299, Int.ofNat 48169801485176, Int.ofNat 17645603756989, Int.negSucc 34216492973129, Int.ofNat 4831105429936, Int.ofNat 12746192462174,
    Int.negSucc 6504473594735, Int.negSucc 1705756876228, Int.ofNat 2483098484449, Int.negSucc 621031761842, Int.negSucc 208115653179, Int.ofNat 190314982277, Int.negSucc 64804711348, Int.ofNat 13361249775,
    Int.negSucc 1756038169, Int.ofNat 138503144, Int.negSucc 14367550, Int.negSucc 9529603, Int.negSucc 3197960, Int.ofNat 6570598, Int.ofNat 13601357, Int.negSucc 225866,
    Int.negSucc 13544062, Int.negSucc 1036969, Int.ofNat 7860910, Int.negSucc 431779, Int.negSucc 2731351, Int.ofNat 1447884, Int.ofNat 127077, Int.negSucc 1364870,
    Int.ofNat 1188384, Int.ofNat 495119, Int.negSucc 3116382, Int.negSucc 74954, Int.ofNat 7274626, Int.ofNat 3699855, Int.negSucc 12903557, Int.negSucc 17728059,
    Int.ofNat 9892637, Int.ofNat 43188599, Int.ofNat 22833216, Int.negSucc 999705, Int.negSucc 422553911, Int.ofNat 1175796479, Int.negSucc 2095904815, Int.negSucc 4125409654,
    Int.ofNat 38975695059, Int.negSucc 104444462304, Int.ofNat 129757469500, Int.negSucc 21466244670, Int.negSucc 189170652636, Int.ofNat 336841268494, Int.negSucc 324269130568, Int.ofNat 243253890309
],
  [
    Int.ofNat 41727240063957, Int.negSucc 23922302458191, Int.negSucc 59199525281712, Int.ofNat 46841156462062, Int.ofNat 16794445538110, Int.negSucc 33173830315803, Int.ofNat 4909929924503, Int.ofNat 12261063782049,
    Int.negSucc 6370867595029, Int.negSucc 1588229025681, Int.ofNat 2397275464956, Int.negSucc 613159147054, Int.negSucc 194365678941, Int.ofNat 182252317136, Int.negSucc 62423361168, Int.ofNat 12914110976,
    Int.negSucc 1701056143, Int.ofNat 136602749, Int.negSucc 11920817, Int.negSucc 9243446, Int.negSucc 4899224, Int.ofNat 3585233, Int.ofNat 12003110, Int.ofNat 3043139,
    Int.negSucc 10702652, Int.negSucc 3301879, Int.ofNat 6196280, Int.ofNat 757066, Int.negSucc 2536032, Int.ofNat 1001695, Int.ofNat 765361, Int.negSucc 1235247,
    Int.ofNat 178900, Int.ofNat 553079, Int.negSucc 1711837, Int.negSucc 495063, Int.ofNat 4610918, Int.ofNat 4054076, Int.negSucc 7168911, Int.negSucc 14662658,
    Int.ofNat 1044137, Int.ofNat 28692243, Int.ofNat 25553677, Int.ofNat 5564488, Int.negSucc 229228396, Int.ofNat 467318570, Int.negSucc 417583236, Int.negSucc 4608288138,
    Int.ofNat 25395157699, Int.negSucc 56860003772, Int.ofNat 54700685204, Int.ofNat 24099012442, Int.negSucc 144437135589, Int.ofNat 211262139555, Int.negSucc 186814656144, Int.ofNat 134844188019
],
  [
    Int.ofNat 119487339717855, Int.negSucc 67326573451591, Int.negSucc 170641681319033, Int.ofNat 132235772677569, Int.ofNat 50631735495248, Int.negSucc 94519929971859, Int.ofNat 11985944181049, Int.ofNat 35788368686687,
    Int.negSucc 17576548386800, Int.negSucc 5106230083643, Int.ofNat 6919348278276, Int.negSucc 1648347606469, Int.negSucc 619761650726, Int.ofNat 539411194528, Int.negSucc 181502792234, Int.ofNat 37144954466,
    Int.negSucc 4852767360, Int.ofNat 393242845, Int.negSucc 23992093, Int.negSucc 21463686, Int.negSucc 15981028, Int.ofNat 2337326, Int.ofNat 27699065, Int.ofNat 14836996,
    Int.negSucc 23359671, Int.negSucc 14453359, Int.ofNat 14474158, Int.ofNat 6721611, Int.negSucc 7044146, Int.negSucc 1320902, Int.ofNat 2018063, Int.negSucc 1201020,
    Int.ofNat 984946, Int.ofNat 2956028, Int.negSucc 2637032, Int.negSucc 5034044, Int.ofNat 3304349, Int.ofNat 8278193, Int.negSucc 2432673, Int.negSucc 14752437,
    Int.negSucc 3609812, Int.ofNat 26895327, Int.ofNat 23552310, Int.ofNat 55460620, Int.negSucc 688640383, Int.ofNat 2600983923, Int.negSucc 6911336121, Int.ofNat 4906959059,
    Int.ofNat 37584781060, Int.negSucc 143255007509, Int.ofNat 231023782161, Int.negSucc 142640829651, Int.negSucc 135251704109, Int.ofNat 374483590100, Int.negSucc 380455876539, Int.ofNat 258849230097
],
  [
    Int.ofNat 40898234812573, Int.negSucc 23232044481780, Int.negSucc 58227756158596, Int.ofNat 45563168751110, Int.ofNat 16923740979667, Int.negSucc 32425707200857, Int.ofNat 4433477930090, Int.ofNat 12139530722142,
    Int.negSucc 6121429096472, Int.negSucc 1658460197588, Int.ofNat 2359189565459, Int.negSucc 581141639843, Int.negSucc 202098324211, Int.ofNat 181833777413, Int.negSucc 61691314706, Int.ofNat 12685140457,
    Int.negSucc 1661951802, Int.ofNat 141089447, Int.negSucc 1942028, Int.negSucc 6633098, Int.negSucc 10158631, Int.negSucc 7189444, Int.ofNat 5490125, Int.ofNat 13888507,
    Int.negSucc 730190, Int.negSucc 11151671, Int.ofNat 754734, Int.ofNat 5727585, Int.negSucc 1915795, Int.negSucc 1926273, Int.ofNat 2139877, Int.ofNat 33878,
    Int.negSucc 2149117, Int.ofNat 1279876, Int.ofNat 3143988, Int.negSucc 2552936, Int.negSucc 6625274, Int.ofNat 1745563, Int.ofNat 13442447, Int.ofNat 6948199,
    Int.negSucc 18009889, Int.negSucc 28679220, Int.ofNat 2173133, Int.ofNat 37687124, Int.ofNat 123173235, Int.negSucc 200908128, Int.negSucc 306731561, Int.ofNat 4299372715,
    Int.negSucc 19718520353, Int.ofNat 45055658766, Int.negSucc 49183835079, Int.negSucc 2514909618, Int.ofNat 90998887494, Int.negSucc 153054247033, Int.ofNat 159275684523, Int.negSucc 141091954557
],
  [
    Int.ofNat 60100481644037, Int.negSucc 34577582807532, Int.negSucc 85149511075761, Int.ofNat 67662259119288, Int.ofNat 23925425920644, Int.negSucc 47829066277667, Int.ofNat 7286879015396, Int.ofNat 17588717155790,
    Int.negSucc 9244762553546, Int.negSucc 2229579945865, Int.ofNat 3446993549348, Int.negSucc 894205793623, Int.negSucc 273416084558, Int.ofNat 260680822249, Int.negSucc 89630286860, Int.ofNat 18579994448,
    Int.negSucc 2450307348, Int.ofNat 204088699, Int.negSucc 8608452, Int.negSucc 11293847, Int.negSucc 12439854, Int.negSucc 5328594, Int.ofNat 10671490, Int.ofNat 14800751,
    Int.negSucc 4456515, Int.negSucc 11716093, Int.ofNat 2357387, Int.ofNat 5172031, Int.negSucc 2048247, Int.negSucc 461372, Int.ofNat 2107624, Int.negSucc 1334836,
    Int.negSucc 3207245, Int.ofNat 805209, Int.ofNat 5048785, Int.ofNat 1372550, Int.negSucc 5696393, Int.negSucc 5122180, Int.ofNat 1754249, Int.ofNat 7557278,
    Int.ofNat 8265638, Int.ofNat 381946, Int.negSucc 17021176, Int.ofNat 21005564, Int.negSucc 348290899, Int.ofNat 1676094716, Int.negSucc 5082406480, Int.ofNat 7808892624,
    Int.ofNat 8082187128, Int.negSucc 64972717946, Int.ofNat 135721026712, Int.negSucc 130929475107, Int.ofNat 10480223333, Int.ofNat 125004779128, Int.negSucc 152907504205, Int.ofNat 102034779057
],
  [
    Int.negSucc 25596021221346, Int.ofNat 14607830507592, Int.ofNat 36378166944606, Int.negSucc 28626962529105, Int.negSucc 10447533351014, Int.ofNat 20325563055298, Int.negSucc 2894241775237, Int.negSucc 7562124867316,
    Int.ofNat 3871624858962, Int.ofNat 1006189131355, Int.negSucc 1474229440327, Int.ofNat 370304557440, Int.ofNat 122742215506, Int.negSucc 112787880206, Int.ofNat 38441450230, Int.negSucc 7933582541,
    Int.ofNat 1044759401, Int.negSucc 76536304, Int.ofNat 14917533, Int.ofNat 6677879, Int.negSucc 2270602, Int.negSucc 11331885, Int.negSucc 11770695, Int.ofNat 8282371,
    Int.ofNat 14318174, Int.negSucc 5371088, Int.negSucc 8053049, Int.ofNat 3786271, Int.ofNat 1703069, Int.negSucc 2707078, Int.ofNat 1310323, Int.ofNat 1596412,
    Int.negSucc 2446504, Int.ofNat 263883, Int.ofNat 4547839, Int.negSucc 2311249, Int.negSucc 11158535, Int.negSucc 268622, Int.ofNat 23933589, Int.ofNat 19795005,
    Int.negSucc 29799977, Int.negSucc 66965614, Int.negSucc 10431287, Int.ofNat 25601953, Int.ofNat 689069613, Int.negSucc 2162175255, Int.ofNat 4340757667, Int.ofNat 3693767764,
    Int.negSucc 58908902861, Int.ofNat 174114302043, Int.negSucc 240507813087, Int.ofNat 90822545552, Int.ofNat 250935452985, Int.negSucc 519541181559, Int.ofNat 531192372564, Int.negSucc 413922801468
]
]

private def cd_HH_l2a_c6_fst_p4 : List (List Int) := [
  [
    Int.ofNat 18561715844938, Int.negSucc 10291406647632, Int.negSucc 26668178822391, Int.ofNat 20272378988227, Int.ofNat 8227448976144, Int.negSucc 14616102557487, Int.ofNat 1566550495804, Int.ofNat 5656591238899,
    Int.negSucc 2635704432264, Int.negSucc 872798965626, Int.ofNat 1082776329838, Int.negSucc 240803797507, Int.negSucc 105266220279, Int.ofNat 86288419944, Int.negSucc 28589175188, Int.ofNat 5792581998,
    Int.negSucc 751044560, Int.ofNat 63519185, Int.ofNat 862680, Int.negSucc 1483496, Int.negSucc 4363916, Int.negSucc 4484113, Int.ofNat 454485, Int.ofNat 6406753,
    Int.ofNat 1879120, Int.negSucc 4938219, Int.negSucc 985698, Int.ofNat 2958315, Int.negSucc 97662, Int.negSucc 1446601, Int.ofNat 282772, Int.ofNat 233900,
    Int.negSucc 1108300, Int.ofNat 508546, Int.ofNat 3498118, Int.ofNat 775147, Int.negSucc 6146343, Int.negSucc 7009319, Int.ofNat 3692261, Int.ofNat 17008529,
    Int.ofNat 12765729, Int.negSucc 14441500, Int.negSucc 41315405, Int.ofNat 13923146, Int.negSucc 318449651, Int.ofNat 1934480164, Int.negSucc 6405461466, Int.ofNat 12925390976,
    Int.negSucc 3320338020, Int.negSucc 57213670166, Int.ofNat 158821962040, Int.negSucc 203264216022, Int.ofNat 111024394737, Int.ofNat 40292517300, Int.negSucc 104544299552, Int.ofNat 75611085323
],
  [
    Int.negSucc 149868817809588, Int.ofNat 84465004962136, Int.ofNat 214012136832108, Int.negSucc 165891312882472, Int.negSucc 63465107610574, Int.ofNat 118563739382365, Int.negSucc 15067774576641, Int.negSucc 44879194948005,
    Int.ofNat 22057940931439, Int.ofNat 6395618874083, Int.negSucc 8678339494991, Int.ofNat 2069484879448, Int.ofNat 776243532131, Int.negSucc 676273330595, Int.ofNat 227602938106, Int.negSucc 46588656161,
    Int.ofNat 6088852770, Int.negSucc 487714193, Int.ofNat 36093782, Int.ofNat 27721087, Int.ofNat 16022128, Int.negSucc 9885473, Int.negSucc 37929170, Int.negSucc 10766867,
    Int.ofNat 34820612, Int.ofNat 12260008, Int.negSucc 21035417, Int.negSucc 4991243, Int.ofNat 8665430, Int.negSucc 153978, Int.negSucc 1053591, Int.ofNat 2328326,
    Int.negSucc 2734976, Int.negSucc 3069722, Int.ofNat 5234664, Int.ofNat 3240079, Int.negSucc 10066966, Int.negSucc 6257214, Int.ofNat 20052095, Int.ofNat 24364255,
    Int.negSucc 24786477, Int.negSucc 75085371, Int.negSucc 16282481, Int.negSucc 42697444, Int.ofNat 1385586391, Int.negSucc 5177626429, Int.ofNat 13151518961, Int.negSucc 7320364174,
    Int.negSucc 84261829124, Int.ofNat 309237083089, Int.negSucc 493597147669, Int.ofNat 301587357415, Int.ofNat 293664301195, Int.negSucc 814918332319, Int.ofNat 856502870580, Int.negSucc 626483266744
],
  [
    Int.negSucc 25982388675527, Int.ofNat 14776124213847, Int.ofNat 36974671602266, Int.negSucc 28972445014735, Int.negSucc 10713128102545, Int.ofNat 20604093907376, Int.negSucc 2846857551462, Int.negSucc 7700098938077,
    Int.ofNat 3897427874471, Int.ofNat 1045203068472, Int.negSucc 1497463379964, Int.ofNat 370531144613, Int.ofNat 127524778751, Int.negSucc 115265276764, Int.ofNat 39154339845, Int.negSucc 8055681776,
    Int.ofNat 1054658843, Int.negSucc 92780976, Int.negSucc 1446759, Int.ofNat 4415413, Int.ofNat 8707004, Int.ofNat 7734638, Int.negSucc 2878905, Int.negSucc 13085568,
    Int.negSucc 1060671, Int.ofNat 10538291, Int.ofNat 54559, Int.negSucc 5550832, Int.ofNat 1975682, Int.ofNat 2193472, Int.negSucc 2589510, Int.negSucc 579324,
    Int.ofNat 1775980, Int.negSucc 1394258, Int.negSucc 1253652, Int.ofNat 5374216, Int.ofNat 5496988, Int.negSucc 9571066, Int.negSucc 21135212, Int.ofNat 1286160,
    Int.ofNat 44529374, Int.ofNat 44026175, Int.negSucc 37770254, Int.negSucc 45236388, Int.negSucc 641656225, Int.ofNat 2602589399, Int.negSucc 6535842844, Int.ofNat 4819265989,
    Int.ofNat 39584363270, Int.negSucc 159088608872, Int.ofNat 273043229573, Int.negSucc 201477705041, Int.negSucc 93898890316, Int.ofNat 385549328020, Int.negSucc 453110329020, Int.ofNat 369449953924
],
  [
    Int.negSucc 94989657228168, Int.ofNat 54358482126838, Int.ofNat 134859500529943, Int.negSucc 106471626415049, Int.negSucc 38447101050764, Int.ofNat 75479687828532, Int.negSucc 11001784895251, Int.negSucc 27970204516967,
    Int.ofNat 14447227804972, Int.ofNat 3662869298603, Int.negSucc 5462185226440, Int.ofNat 1386871630570, Int.ofNat 447773776892, Int.negSucc 416361979798, Int.ofNat 142340424381, Int.negSucc 29409088571,
    Int.ofNat 3870338970, Int.negSucc 316621512, Int.ofNat 18123565, Int.ofNat 17613340, Int.ofNat 15435847, Int.ofNat 2153301, Int.negSucc 19154184, Int.negSucc 15752330,
    Int.ofNat 12042136, Int.ofNat 12993597, Int.negSucc 6558470, Int.negSucc 5350412, Int.ofNat 3173366, Int.negSucc 275628, Int.negSucc 1653396, Int.ofNat 2411371,
    Int.ofNat 3036028, Int.negSucc 961282, Int.negSucc 5779438, Int.negSucc 4211120, Int.ofNat 4111181, Int.ofNat 12070072, Int.ofNat 11466645, Int.negSucc 9828495,
    Int.negSucc 41006729, Int.negSucc 33577460, Int.ofNat 47647651, Int.negSucc 14118632, Int.ofNat 1096709037, Int.negSucc 4847774981, Int.ofNat 13659552979, Int.negSucc 16653278490,
    Int.negSucc 45200254859, Int.ofNat 233511944312, Int.negSucc 438407503891, Int.ofNat 370502510161, Int.ofNat 63630477957, Int.negSucc 514720020314, Int.ofNat 606867739218, Int.negSucc 450719694548
],
  [
    Int.ofNat 14079062665893, Int.negSucc 8139461623571, Int.negSucc 19911374715307, Int.ofNat 15915867188452, Int.ofNat 5523576869186, Int.negSucc 11225936749602, Int.ofNat 1775622803402, Int.ofNat 4102571648866,
    Int.negSucc 2190372774074, Int.negSucc 504374127329, Int.ofNat 806801247316, Int.negSucc 213539307822, Int.negSucc 61837425867, Int.ofNat 60481762058, Int.negSucc 20897587564, Int.ofNat 4350207189,
    Int.negSucc 578338699, Int.ofNat 37430604, Int.negSucc 13050185, Int.negSucc 3891333, Int.ofNat 4638875, Int.ofNat 11513273, Int.ofNat 7974939, Int.negSucc 11227176,
    Int.negSucc 10701121, Int.ofNat 8387131, Int.ofNat 5454495, Int.negSucc 5280058, Int.ofNat 162767, Int.ofNat 3316362, Int.negSucc 2467258, Int.negSucc 1931339,
    Int.ofNat 1835515, Int.negSucc 1134747, Int.negSucc 1553370, Int.ofNat 7127050, Int.ofNat 8881641, Int.negSucc 11912990, Int.negSucc 33168959, Int.negSucc 5135840,
    Int.ofNat 65112948, Int.ofNat 79536798, Int.negSucc 42414840, Int.negSucc 48982931, Int.negSucc 1191496400, Int.ofNat 4651466923, Int.negSucc 11583598896, Int.ofNat 7166390458,
    Int.ofNat 74932645491, Int.negSucc 286507414727, Int.ofNat 475196397429, Int.negSucc 323646181607, Int.negSucc 216982046465, Int.ofNat 725325810109, Int.negSucc 816588159864, Int.ofNat 645117498503
],
  [
    Int.negSucc 8806376634648, Int.ofNat 4876915299106, Int.ofNat 12658423530049, Int.negSucc 9609329717687, Int.negSucc 3917004191609, Int.ofNat 6933854484684, Int.negSucc 732817556360, Int.negSucc 2688573928297,
    Int.ofNat 1247960955116, Int.ofNat 417061910153, Int.negSucc 514342482488, Int.ofNat 113869950509, Int.ofNat 50220804092, Int.negSucc 41020202459, Int.ofNat 13580446664, Int.negSucc 2746868491,
    Int.ofNat 356229484, Int.negSucc 33522142, Int.negSucc 5959678, Int.negSucc 1639083, Int.ofNat 4644789, Int.ofNat 8685947, Int.ofNat 5426953, Int.negSucc 8306223,
    Int.negSucc 9425251, Int.ofNat 5335175, Int.ofNat 5869048, Int.negSucc 3400041, Int.negSucc 2105841, Int.ofNat 1706223, Int.ofNat 228384, Int.negSucc 129930,
    Int.ofNat 3072267, Int.ofNat 216062, Int.negSucc 9061417, Int.negSucc 5588286, Int.ofNat 13082761, Int.ofNat 21418972, Int.negSucc 1172100, Int.negSucc 40634351,
    Int.negSucc 44079152, Int.ofNat 21095958, Int.ofNat 106008202, Int.ofNat 72678, Int.ofNat 726375064, Int.negSucc 4331609710, Int.ofNat 14018715171, Int.negSucc 27514797467,
    Int.ofNat 2227312546, Int.ofNat 139968844327, Int.negSucc 369518171383, Int.ofNat 457122065349, Int.negSucc 227861901457, Int.negSucc 131011177892, Int.ofNat 284939935408, Int.negSucc 222791284577
],
  [
    Int.ofNat 138751684962739, Int.negSucc 78286287887803, Int.negSucc 198054409088061, Int.ofNat 153725935261125, Int.ofNat 58570486858739, Int.negSucc 109804839088509, Int.ofNat 14102980626066, Int.ofNat 41500942373103,
    Int.negSucc 20471353929652, Int.negSucc 5880131232460, Int.ofNat 8030771295325, Int.negSucc 1923993744202, Int.negSucc 713979875878, Int.ofNat 624810737039, Int.negSucc 210519763667, Int.ofNat 43118470855,
    Int.negSucc 5638227876, Int.ofNat 455106089, Int.negSucc 28595893, Int.negSucc 23966359, Int.negSucc 17490122, Int.ofNat 3151157, Int.ofNat 30389110, Int.ofNat 15169177,
    Int.negSucc 24750901, Int.negSucc 14409679, Int.ofNat 14726460, Int.ofNat 6487461, Int.negSucc 6254538, Int.negSucc 669341, Int.ofNat 921092, Int.negSucc 2196110,
    Int.ofNat 108391, Int.ofNat 2448488, Int.ofNat 1515172, Int.ofNat 1196202, Int.ofNat 604088, Int.negSucc 8517707, Int.negSucc 17784252, Int.ofNat 3619052,
    Int.ofNat 50805629, Int.ofNat 55337983, Int.negSucc 51583311, Int.ofNat 35028132, Int.negSucc 1681085806, Int.ofNat 7260136819, Int.negSucc 20244850849, Int.ofNat 23142666218,
    Int.ofNat 74339280685, Int.negSucc 362129051975, Int.ofNat 666078773546, Int.negSucc 546298867264, Int.negSucc 126851945198, Int.ofNat 811920210381, Int.negSucc 942810413341, Int.ofNat 699303569427
],
  [
    Int.ofNat 61148857080382, Int.negSucc 34599760454881, Int.negSucc 87188036776894, Int.ofNat 67904781870183, Int.ofNat 25595575416088, Int.negSucc 48425479312187, Int.ofNat 6389864154365, Int.ofNat 18227628780198,
    Int.negSucc 9075157420347, Int.negSucc 2543835609930, Int.ofNat 3533409722997, Int.negSucc 856415692666, Int.negSucc 309467648009, Int.ofNat 273893769965, Int.negSucc 92548724204, Int.ofNat 18988804992,
    Int.negSucc 2483629284, Int.ofNat 204248449, Int.negSucc 11622450, Int.negSucc 12710223, Int.negSucc 10221202, Int.ofNat 14785, Int.ofNat 16208048, Int.ofNat 11055342,
    Int.negSucc 13873727, Int.negSucc 10705977, Int.ofNat 9111346, Int.ofNat 4957699, Int.negSucc 5581789, Int.negSucc 1254330, Int.ofNat 2975702, Int.negSucc 48647,
    Int.ofNat 875419, Int.ofNat 2398785, Int.negSucc 5599301, Int.negSucc 9725086, Int.ofNat 4864491, Int.ofNat 24025209, Int.ofNat 15410774, Int.negSucc 31494938,
    Int.negSucc 64232343, Int.negSucc 12396568, Int.ofNat 104112010, Int.ofNat 57913350, Int.ofNat 695634227, Int.negSucc 3738137174, Int.ofNat 11152528318, Int.negSucc 18747642534,
    Int.negSucc 16165255944, Int.ofNat 158554512955, Int.negSucc 356447909065, Int.ofNat 385840722618, Int.negSucc 114585324693, Int.negSucc 247288386836, Int.ofNat 393089704754, Int.negSucc 334360429030
]
]

private def cd_HH_l2a_c6_fst_p5 : List (List Int) := [
  [
    Int.ofNat 37919743476029, Int.negSucc 22186680027664, Int.negSucc 53370917713613, Int.ofNat 43287873703352, Int.ofNat 14295720703671, Int.negSucc 30327053994664, Int.ofNat 5250585491420, Int.ofNat 10884167593577,
    Int.negSucc 6043016504876, Int.negSucc 1230977863528, Int.ofNat 2157732015223, Int.negSucc 598073158589, Int.negSucc 152600795044, Int.ofNat 158946932477, Int.negSucc 55693254739, Int.ofNat 11665836893,
    Int.negSucc 1550083047, Int.ofNat 138379210, Int.ofNat 5385829, Int.negSucc 4321418, Int.negSucc 14879686, Int.negSucc 17392631, Int.negSucc 2940845, Int.ofNat 22665283,
    Int.ofNat 13378727, Int.negSucc 15687916, Int.negSucc 8676399, Int.ofNat 7970229, Int.ofNat 1969682, Int.negSucc 2113965, Int.ofNat 2095192, Int.negSucc 880200,
    Int.negSucc 7618593, Int.negSucc 136884, Int.ofNat 16091401, Int.ofNat 7846498, Int.negSucc 21898142, Int.negSucc 27787113, Int.ofNat 8947522, Int.ofNat 53429007,
    Int.ofNat 43330712, Int.negSucc 40376121, Int.negSucc 122270332, Int.ofNat 12625349, Int.negSucc 683296346, Int.ofNat 4481047386, Int.negSucc 15128031666, Int.ofNat 32413694520,
    Int.negSucc 16601653822, Int.negSucc 116811544998, Int.ofNat 358288903164, Int.negSucc 487690690128, Int.ofNat 304887352609, Int.ofNat 35528071036, Int.negSucc 197488956109, Int.ofNat 145668937384
],
  [
    Int.negSucc 4277569025599, Int.ofNat 2721760327657, Int.ofNat 5812477911031, Int.negSucc 5236995511216, Int.negSucc 1141337906289, Int.ofNat 3512004734721, Int.negSucc 978092626315, Int.negSucc 1103751888931,
    Int.ofNat 806925393979, Int.ofNat 35252583193, Int.negSucc 233755708800, Int.ofNat 87693196596, Int.ofNat 5402431268, Int.negSucc 14663733505, Int.ofNat 5771216648, Int.negSucc 1284225813,
    Int.ofNat 179044664, Int.negSucc 15710041, Int.negSucc 805946, Int.negSucc 187382, Int.ofNat 1757829, Int.ofNat 2997337, Int.ofNat 2417096, Int.negSucc 2489948,
    Int.negSucc 4884054, Int.ofNat 863508, Int.ofNat 3617368, Int.negSucc 269848, Int.negSucc 2022520, Int.negSucc 446850, Int.ofNat 646828, Int.ofNat 855029,
    Int.ofNat 2413432, Int.ofNat 909275, Int.negSucc 6680697, Int.negSucc 7123305, Int.ofNat 6541562, Int.ofNat 19121903, Int.ofNat 9881945, Int.negSucc 25361226,
    Int.negSucc 49596335, Int.negSucc 11128613, Int.ofNat 81271566, Int.ofNat 22527090, Int.ofNat 762019058, Int.negSucc 3880335764, Int.ofNat 11557474944, Int.negSucc 18404572216,
    Int.negSucc 19529231605, Int.ofNat 163612464909, Int.negSucc 353732084975, Int.ofNat 363976072094, Int.negSucc 75623663911, Int.negSucc 282375446575, Int.ofNat 402443666250, Int.negSucc 319446869261
],
  [
    Int.negSucc 69416884499199, Int.ofNat 39457089662866, Int.ofNat 98808142044562, Int.negSucc 77377092728141, Int.negSucc 28673811607728, Int.ofNat 55051698314158, Int.negSucc 7568794133392, Int.negSucc 20594377516994,
    Int.ofNat 10406390268712, Int.ofNat 2803607222485, Int.negSucc 4004097607853, Int.ofNat 989090990873, Int.ofNat 341580244994, Int.negSucc 308262767289, Int.ofNat 104632438773, Int.negSucc 21536590491,
    Int.ofNat 2827023976, Int.negSucc 216265982, Int.ofNat 31775477, Int.ofNat 17953137, Int.ofNat 139233, Int.negSucc 21186469, Int.negSucc 29504638, Int.ofNat 10153011,
    Int.ofNat 34020807, Int.negSucc 4492823, Int.negSucc 20205868, Int.ofNat 4402663, Int.ofNat 6806168, Int.negSucc 4037618, Int.ofNat 204043, Int.ofNat 2400330,
    Int.negSucc 5784660, Int.negSucc 1142958, Int.ofNat 14505724, Int.ofNat 4978312, Int.negSucc 25758130, Int.negSucc 24538487, Int.ofNat 27352951, Int.ofNat 66830531,
    Int.ofNat 13329159, Int.negSucc 102603364, Int.negSucc 125116954, Int.ofNat 3956571, Int.ofNat 296319330, Int.ofNat 911876513, Int.negSucc 6378475744, Int.ofNat 28991796023,
    Int.negSucc 79880001397, Int.ofNat 104826819996, Int.ofNat 15425033509, Int.negSucc 296596040495, Int.ofNat 546145792163, Int.negSucc 574355391437, Int.ofNat 436833204025, Int.negSucc 323701615972
],
  [
    Int.negSucc 126275206490342, Int.ofNat 71181087155006, Int.ofNat 180306129847587, Int.negSucc 139794908637133, Int.negSucc 53441753821543, Int.ofNat 99898621796363, Int.negSucc 12719739330925, Int.negSucc 37801816534139,
    Int.ofNat 18590739400928, Int.ofNat 5381797036760, Int.negSucc 7310485452490, Int.ofNat 1744481746864, Int.ofNat 653417158147, Int.negSucc 569604457997, Int.ofNat 191753567276, Int.negSucc 39245738319,
    Int.ofNat 5125740787, Int.negSucc 428132170, Int.ofNat 10261916, Int.ofNat 19252464, Int.ofNat 26121062, Int.ofNat 15370603, Int.negSucc 18589285, Int.negSucc 33797248,
    Int.ofNat 7193870, Int.ofNat 27841414, Int.negSucc 5172479, Int.negSucc 14621435, Int.ofNat 5550750, Int.ofNat 5217841, Int.negSucc 4244644, Int.ofNat 11544,
    Int.ofNat 4085578, Int.negSucc 3645374, Int.negSucc 7836243, Int.ofNat 4936953, Int.ofNat 16181172, Int.ofNat 2571507, Int.negSucc 24214123, Int.negSucc 25764158,
    Int.ofNat 13754810, Int.ofNat 52002031, Int.ofNat 37983246, Int.negSucc 94436606, Int.ofNat 438716003, Int.negSucc 2946627450, Int.ofNat 10648737920, Int.negSucc 23942656786,
    Int.ofNat 20969979553, Int.ofNat 50707602391, Int.negSucc 198338142042, Int.ofNat 300340316218, Int.negSucc 226529107348, Int.ofNat 54214552534, Int.ofNat 16288816424, Int.ofNat 33506446604
],
  [
    Int.negSucc 48935423187000, Int.ofNat 28027897927823, Int.ofNat 69451531363207, Int.negSucc 54889348151644, Int.negSucc 19753543604706, Int.ofNat 38893406243608, Int.negSucc 5710702047110, Int.negSucc 14394452579836,
    Int.ofNat 7456082564484, Int.ofNat 1875329002584, Int.negSucc 2812608828399, Int.ofNat 716608500841, Int.ofNat 229389381735, Int.negSucc 214134445559, Int.ofNat 73271930134, Int.negSucc 15147404594,
    Int.ofNat 1993912490, Int.negSucc 163144911, Int.ofNat 9968285, Int.ofNat 9661138, Int.ofNat 7938109, Int.ofNat 429213, Int.negSucc 10940605, Int.negSucc 7971273,
    Int.ofNat 7640815, Int.ofNat 6826486, Int.negSucc 4366218, Int.negSucc 2734024, Int.ofNat 2235660, Int.negSucc 185492, Int.negSucc 1210666, Int.ofNat 1154891,
    Int.ofNat 1168239, Int.negSucc 697034, Int.negSucc 1318395, Int.negSucc 336552, Int.ofNat 263501, Int.ofNat 659102, Int.ofNat 3170661, Int.ofNat 3080547,
    Int.negSucc 6118821, Int.negSucc 15010654, Int.negSucc 1619968, Int.negSucc 12869926, Int.ofNat 321228560, Int.negSucc 1234639330, Int.ofNat 3233404463, Int.negSucc 2345836893,
    Int.negSucc 17717385830, Int.ofNat 68287063700, Int.negSucc 110991311643, Int.ofNat 69711205021, Int.ofNat 63276906537, Int.negSucc 180205312077, Int.ofNat 187517866101, Int.negSucc 132824457749
],
  [
    Int.ofNat 70561583955341, Int.negSucc 39689055018834, Int.negSucc 100838365840006, Int.ofNat 77979416889126, Int.ofNat 30054046881903, Int.negSucc 55794557534564, Int.ofNat 6954462542764, Int.ofNat 21179117116398,
    Int.negSucc 10342273923553, Int.negSucc 3049208782533, Int.ofNat 4090413732402, Int.negSucc 967467144784, Int.negSucc 369647577405, Int.ofNat 319585176961, Int.negSucc 107337041982, Int.ofNat 21950254549,
    Int.negSucc 2868853662, Int.ofNat 218484140, Int.negSucc 29267922, Int.negSucc 15126901, Int.ofNat 590078, Int.ofNat 19317906, Int.ofNat 25594466, Int.negSucc 10684019,
    Int.negSucc 29599351, Int.ofNat 5500695, Int.ofNat 17320293, Int.negSucc 4217784, Int.negSucc 4835209, Int.ofNat 3337587, Int.negSucc 1926907, Int.negSucc 2313789,
    Int.ofNat 5230533, Int.ofNat 692342, Int.negSucc 9308647, Int.ofNat 893137, Int.ofNat 19203859, Int.ofNat 4424196, Int.negSucc 37126440, Int.negSucc 35293225,
    Int.ofNat 43360384, Int.ofNat 109392794, Int.ofNat 22676861, Int.negSucc 19689902, Int.negSucc 1282007278, Int.ofNat 4211753898, Int.negSucc 9124873493, Int.negSucc 3395693634,
    Int.ofNat 101511550972, Int.negSucc 314163496641, Int.ofNat 449770938560, Int.negSucc 197658961045, Int.negSucc 415316825623, Int.ofNat 909420108819, Int.negSucc 934582421601, Int.ofNat 717476535189
],
  [
    Int.ofNat 57055995838325, Int.negSucc 32297193710361, Int.negSucc 81339562153674, Int.ofNat 63381089180318, Int.ofNat 23853576915687, Int.negSucc 45189421740764, Int.ofNat 5985619131855, Int.ofNat 16999800729588,
    Int.negSucc 8475195223916, Int.negSucc 2367242393257, Int.ofNat 3296261191898, Int.negSucc 800295018612, Int.negSucc 288043013683, Int.ofNat 255362156303, Int.negSucc 86324635641, Int.ofNat 17715094572,
    Int.negSucc 2317205079, Int.ofNat 192481111, Int.negSucc 8464138, Int.negSucc 11226733, Int.negSucc 10942602, Int.negSucc 2834881, Int.ofNat 13251443, Int.ofNat 13076595,
    Int.negSucc 9923881, Int.negSucc 11827830, Int.ofNat 6695502, Int.ofNat 5734100, Int.negSucc 4745418, Int.negSucc 1718044, Int.ofNat 3002143, Int.ofNat 92823,
    Int.negSucc 96041, Int.ofNat 2242505, Int.negSucc 3134779, Int.negSucc 8439400, Int.ofNat 1095230, Int.ofNat 19111734, Int.ofNat 17492514, Int.negSucc 21012092,
    Int.negSucc 57064537, Int.negSucc 22608303, Int.ofNat 80554175, Int.ofNat 57439800, Int.ofNat 624063363, Int.negSucc 3110838268, Int.ofNat 8870672418, Int.negSucc 13040227177,
    Int.negSucc 22397349000, Int.ofNat 148285704315, Int.negSucc 307616692161, Int.ofNat 304843982378, Int.negSucc 44720858251, Int.negSucc 272798952795, Int.ofNat 388373496128, Int.negSucc 329173909332
],
  [
    Int.ofNat 99314165664809, Int.negSucc 56963702987036, Int.negSucc 140875031412889, Int.ofNat 111529642677807, Int.ofNat 39916385941448, Int.negSucc 78969879097772, Int.ofNat 11732599563863, Int.ofNat 29169399308573,
    Int.negSucc 15179461702247, Int.negSucc 3767842991209, Int.ofNat 5705047948197, Int.negSucc 1462040080527, Int.negSucc 461125284453, Int.ofNat 433370631255, Int.negSucc 148516374477, Int.ofNat 30728834440,
    Int.negSucc 4048823897, Int.ofNat 331733035, Int.negSucc 18138178, Int.negSucc 17915784, Int.negSucc 16650509, Int.negSucc 3678661, Int.ofNat 18398241, Int.ofNat 17333076,
    Int.negSucc 9912938, Int.negSucc 13713280, Int.ofNat 4928913, Int.ofNat 5609338, Int.negSucc 2248346, Int.ofNat 494720, Int.ofNat 1365016, Int.negSucc 2884017,
    Int.negSucc 4287637, Int.ofNat 537623, Int.ofNat 9207998, Int.ofNat 7822714, Int.negSucc 7442793, Int.negSucc 21814302, Int.negSucc 16619051, Int.ofNat 22642647,
    Int.ofNat 66537906, Int.ofNat 39832980, Int.negSucc 89096803, Int.ofNat 3363788, Int.negSucc 1500746480, Int.ofNat 6888716847, Int.negSucc 19721989039, Int.ofNat 26194659097,
    Int.ofNat 55928214509, Int.negSucc 320198096604, Int.ofNat 624360822617, Int.negSucc 560067607872, Int.negSucc 27331647015, Int.ofNat 666754893768, Int.negSucc 820727881687, Int.ofNat 619737432054
]
]

private def cd_HH_l2a_c6_fst_p6 : List (List Int) := [
  [
    Int.ofNat 43494662054684, Int.negSucc 24044819559965, Int.negSucc 62554701617067, Int.ofNat 47386930314506, Int.ofNat 19425716905329, Int.negSucc 34212838729950, Int.ofNat 3547808090724, Int.ofNat 13288454055686,
    Int.negSucc 6132852658893, Int.negSucc 2077535310563, Int.ofNat 2538870813802, Int.negSucc 557169486617, Int.negSucc 250584467241, Int.ofNat 203251435452, Int.negSucc 67154725442, Int.ofNat 13585433096,
    Int.negSucc 1756025141, Int.ofNat 149607425, Int.negSucc 874184, Int.negSucc 7208771, Int.negSucc 10573626, Int.negSucc 6696927, Int.ofNat 8452513, Int.ofNat 15255892,
    Int.negSucc 5869881, Int.negSucc 13852465, Int.ofNat 5155247, Int.ofNat 7811649, Int.negSucc 5186996, Int.negSucc 4003817, Int.ofNat 3617883, Int.ofNat 1820390,
    Int.ofNat 807679, Int.ofNat 3193847, Int.negSucc 5100284, Int.negSucc 14308257, Int.negSucc 1257614, Int.ofNat 29149574, Int.ofNat 35705681, Int.negSucc 21692650,
    Int.negSucc 96780202, Int.negSucc 65837465, Int.ofNat 109817869, Int.ofNat 88514974, Int.ofNat 1279535800, Int.negSucc 5704877388, Int.ofNat 15380381013, Int.negSucc 17473508767,
    Int.negSucc 62444410993, Int.ofNat 304346786025, Int.negSucc 568543541390, Int.ofNat 484837467928, Int.ofNat 70862968095, Int.negSucc 668159240069, Int.ofNat 834805509219, Int.negSucc 681456575660
],
  [
    Int.negSucc 98050695339580, Int.ofNat 55231241942581, Int.ofNat 140043075829139, Int.negSucc 108484842728455, Int.negSucc 41582949488712, Int.ofNat 77554535085023, Int.negSucc 9806710425867, Int.negSucc 29376021438298,
    Int.ofNat 14413262679098, Int.ofNat 4197787832285, Int.negSucc 5678442708582, Int.ofNat 1350990646413, Int.ofNat 509485710722, Int.negSucc 442894194858, Int.ofNat 148968309615, Int.negSucc 30489710556,
    Int.ofNat 3983638610, Int.negSucc 310193329, Int.ofNat 37125176, Int.ofNat 23359986, Int.ofNat 3783041, Int.negSucc 22559930, Int.negSucc 37939362, Int.ofNat 6475234,
    Int.ofNat 42925239, Int.ofNat 33793, Int.negSucc 26406909, Int.ofNat 1891003, Int.ofNat 10408643, Int.negSucc 2673969, Int.negSucc 1105557, Int.ofNat 1685226,
    Int.negSucc 7868252, Int.negSucc 2916053, Int.ofNat 20316055, Int.ofNat 13090730, Int.negSucc 30365729, Int.negSucc 43176121, Int.ofNat 15519524, Int.ofNat 88880553,
    Int.ofNat 61094513, Int.negSucc 89367969, Int.negSucc 197612919, Int.negSucc 37411601, Int.negSucc 237554527, Int.ofNat 3665527016, Int.negSucc 14449264444, Int.ofNat 41792248737,
    Int.negSucc 64815200646, Int.negSucc 16022417347, Int.ofNat 276118501295, Int.negSucc 565431520558, Int.ofNat 603262544010, Int.negSucc 364459991834, Int.ofNat 128707299388, Int.negSucc 66991385014
],
  [
    Int.negSucc 152901515483784, Int.ofNat 86319246048015, Int.ofNat 218203278819931, Int.negSucc 169480834788741, Int.negSucc 64433819442338, Int.ofNat 121018088605567, Int.negSucc 15628810094642, Int.negSucc 45700826531751,
    Int.ofNat 22585095618361, Int.ofNat 6455768720187, Int.negSucc 8846563478388, Int.ofNat 2124346384341, Int.ofNat 784216959356, Int.negSucc 687786702946, Int.ofNat 231885028975, Int.negSucc 47502432101,
    Int.ofNat 6209647070, Int.negSucc 517474847, Int.ofNat 12888950, Int.ofNat 22576949, Int.ofNat 30980549, Int.ofNat 18564218, Int.negSucc 20912604, Int.negSucc 39600699,
    Int.ofNat 6412811, Int.ofNat 31983604, Int.negSucc 4313450, Int.negSucc 16701179, Int.ofNat 5067556, Int.ofNat 5581414, Int.negSucc 4034698, Int.ofNat 718840,
    Int.ofNat 5992783, Int.negSucc 3566589, Int.negSucc 13562043, Int.negSucc 6811, Int.ofNat 22585045, Int.ofNat 18425929, Int.negSucc 17158373, Int.negSucc 48848382,
    Int.negSucc 28907010, Int.ofNat 43696797, Int.ofNat 111886252, Int.negSucc 89775408, Int.ofNat 1252342890, Int.negSucc 7050816219, Int.ofNat 22951614474, Int.negSucc 43467347757,
    Int.ofNat 696598382, Int.ofNat 221292114834, Int.negSucc 566345424340, Int.ofNat 677323611437, Int.negSucc 301943478113, Int.negSucc 240515125436, Int.ofNat 428287645020, Int.negSucc 284723330029
],
  [
    Int.ofNat 2088243730705, Int.negSucc 419997842647, Int.negSucc 3705403015922, Int.ofNat 1092410472053, Int.ofNat 2522041101224, Int.negSucc 1350027015930, Int.negSucc 1125622671527, Int.ofNat 1065076408259,
    Int.ofNat 120385742781, Int.negSucc 448990036427, Int.ofNat 156805671248, Int.ofNat 40060871115, Int.negSucc 51437654056, Int.ofNat 20707013857, Int.negSucc 4938272167, Int.ofNat 757422526,
    Int.negSucc 75371562, Int.ofNat 1650987, Int.negSucc 780192, Int.ofNat 2075320, Int.ofNat 3232303, Int.ofNat 2991695, Int.negSucc 301171, Int.negSucc 5038252,
    Int.negSucc 1939916, Int.ofNat 3478255, Int.ofNat 1362710, Int.negSucc 979932, Int.ofNat 328347, Int.negSucc 633326, Int.negSucc 1906004, Int.ofNat 524048,
    Int.ofNat 2050247, Int.ofNat 160339, Int.negSucc 562418, Int.ofNat 1515719, Int.ofNat 272076, Int.negSucc 7950100, Int.negSucc 8876295, Int.ofNat 12139462,
    Int.ofNat 33200549, Int.ofNat 13768836, Int.negSucc 52732454, Int.negSucc 5998763, Int.negSucc 698906554, Int.ofNat 3385959662, Int.negSucc 9908760441, Int.ofNat 14512178245,
    Int.ofNat 22761493019, Int.negSucc 153352246690, Int.ofNat 316536689852, Int.negSucc 309782122998, Int.ofNat 38574314620, Int.ofNat 281443954436, Int.negSucc 379403675894, Int.ofNat 298221711142
],
  [
    Int.ofNat 101457708071504, Int.negSucc 57713643206751, Int.negSucc 144372950122399, Int.ofNat 113163613851407, Int.ofNat 41813392021953, Int.negSucc 80480165677992, Int.ofNat 11140316672723, Int.ofNat 30074943835676,
    Int.negSucc 15234927600339, Int.negSucc 4076712343964, Int.ofNat 5850302232152, Int.negSucc 1449707028026, Int.negSucc 496858655661, Int.ofNat 449882221003, Int.negSucc 152831025456, Int.ofNat 31466974227,
    Int.negSucc 4131246567, Int.ofNat 324277497, Int.negSucc 35535489, Int.negSucc 22896412, Int.negSucc 6287776, Int.ofNat 17948433, Int.ofNat 33883439, Int.negSucc 2782847,
    Int.negSucc 35099997, Int.negSucc 1192967, Int.ofNat 20633301, Int.negSucc 1660572, Int.negSucc 7268982, Int.ofNat 3528480, Int.ofNat 278156, Int.negSucc 3035224,
    Int.ofNat 4047473, Int.ofNat 1445815, Int.negSucc 10305392, Int.negSucc 2421112, Int.ofNat 20754453, Int.ofNat 15327649, Int.negSucc 29777161, Int.negSucc 52546643,
    Int.ofNat 9902946, Int.ofNat 105335420, Int.ofNat 82134972, Int.ofNat 2202576, Int.negSucc 815186165, Int.ofNat 1706451983, Int.negSucc 1540725384, Int.negSucc 16281818674,
    Int.ofNat 91728447053, Int.negSucc 210434745405, Int.ofNat 213957592927, Int.ofNat 60660591390, Int.negSucc 497686684134, Int.ofNat 755425572689, Int.negSucc 687389262349, Int.ofNat 511839925961
],
  [
    Int.ofNat 76670452425183, Int.negSucc 43316225007943, Int.negSucc 109382607325849, Int.ofNat 85034977453632, Int.ofNat 32236084562920, Int.negSucc 60691706439133, Int.ofNat 7895002976556, Int.ofNat 22893417823644,
    Int.negSucc 11341634979739, Int.negSucc 3221086223926, Int.ofNat 4433586780471, Int.negSucc 1067841503792, Int.negSucc 391558636694, Int.ofNat 344397368548, Int.negSucc 116201202606, Int.ofNat 23814529956,
    Int.negSucc 3112153504, Int.ofNat 262986306, Int.negSucc 4386596, Int.negSucc 12402947, Int.negSucc 17992871, Int.negSucc 11782286, Int.ofNat 11460866, Int.ofNat 24365768,
    Int.negSucc 3790234, Int.negSucc 20105365, Int.ofNat 3151939, Int.ofNat 10507236, Int.negSucc 4354371, Int.negSucc 3868523, Int.ofNat 3945901, Int.ofNat 439838,
    Int.negSucc 2781794, Int.ofNat 2782609, Int.ofNat 3292212, Int.negSucc 7179033, Int.negSucc 9859536, Int.ofNat 9069983, Int.ofNat 27174743, Int.ofNat 5411909,
    Int.negSucc 46360361, Int.negSucc 54853554, Int.ofNat 25603414, Int.ofNat 78221260, Int.ofNat 385515570, Int.negSucc 1210383604, Int.ofNat 1960522821, Int.ofNat 3680740499,
    Int.negSucc 39645237284, Int.ofNat 116960060319, Int.negSucc 166640830085, Int.ofNat 76510611063, Int.ofNat 145994372674, Int.negSucc 337474722125, Int.ofNat 377118056466, Int.negSucc 327744674816
],
  [
    Int.ofNat 53603671636516, Int.negSucc 31200265701482, Int.negSucc 75601719769697, Int.ofNat 60929936158406, Int.ofNat 20561873090338, Int.negSucc 42806545589108, Int.ofNat 7134595695796, Int.ofNat 15481463567297,
    Int.negSucc 8450769988640, Int.negSucc 1817728336060, Int.ofNat 3058096394980, Int.negSucc 830681696022, Int.negSucc 224447642120, Int.ofNat 227124210543, Int.negSucc 79100936805, Int.ofNat 16518743041,
    Int.negSucc 2191264857, Int.ofNat 184483946, Int.negSucc 5353412, Int.negSucc 9095883, Int.negSucc 12869152, Int.negSucc 8774112, Int.ofNat 5656616, Int.ofNat 16219058,
    Int.ofNat 2644776, Int.negSucc 11514095, Int.negSucc 2581676, Int.ofNat 5005893, Int.ofNat 543146, Int.negSucc 27969, Int.ofNat 1338950, Int.negSucc 1997727,
    Int.negSucc 5675119, Int.negSucc 301567, Int.ofNat 11865193, Int.ofNat 8595825, Int.negSucc 12672940, Int.negSucc 24371110, Int.negSucc 6853993, Int.ofNat 34110700,
    Int.ofNat 55823372, Int.ofNat 6731858, Int.negSucc 98481595, Int.negSucc 4425030, Int.negSucc 1012724711, Int.ofNat 5178978423, Int.negSucc 15656220552, Int.ofNat 25504994770,
    Int.ofNat 22081112920, Int.negSucc 207120237155, Int.ofNat 454101647482, Int.negSucc 471648236789, Int.ofNat 103981039839, Int.ofNat 352379234379, Int.negSucc 496621175592, Int.ofNat 378615134902
],
  [
    Int.negSucc 71747104955121, Int.ofNat 41628073544382, Int.ofNat 101318939809007, Int.negSucc 81340734550663, Int.negSucc 27811002581355, Int.ofNat 57246169207886, Int.negSucc 9314950376564, Int.negSucc 20801749217034,
    Int.ofNat 11237713719987, Int.ofNat 2496521370497, Int.negSucc 4100189238651, Int.ofNat 1100067782769, Int.ofNat 307472864996, Int.negSucc 305982897441, Int.ofNat 106173818364, Int.negSucc 22134339032,
    Int.ofNat 2934930213, Int.negSucc 232300623, Int.ofNat 23616838, Int.ofNat 15308428, Int.ofNat 6529052, Int.negSucc 8022808, Int.negSucc 18633120, Int.negSucc 977230,
    Int.ofNat 15115352, Int.ofNat 850000, Int.negSucc 7247794, Int.ofNat 1812728, Int.ofNat 890938, Int.negSucc 4140982, Int.ofNat 1049208, Int.ofNat 4088649,
    Int.ofNat 1940098, Int.ofNat 1127443, Int.negSucc 5188682, Int.negSucc 12628838, Int.negSucc 3677319, Int.ofNat 25007237, Int.ofNat 42152153, Int.negSucc 6843561,
    Int.negSucc 100704911, Int.negSucc 102149453, Int.ofNat 86861143, Int.ofNat 50970985, Int.ofNat 1936079824, Int.negSucc 8019303696, Int.ofNat 21125648308, Int.negSucc 19389257123,
    Int.negSucc 104025165190, Int.ofNat 445213957217, Int.negSucc 779036646277, Int.ofNat 588057216963, Int.ofNat 246884723540, Int.negSucc 1068576491181, Int.ofNat 1230538218702, Int.negSucc 956647429714
]
]

def cd_HH_l2a_c6_fst_M : List (List Int) := cd_HH_l2a_c6_fst_p0 ++ cd_HH_l2a_c6_fst_p1 ++ cd_HH_l2a_c6_fst_p2 ++ cd_HH_l2a_c6_fst_p3 ++ cd_HH_l2a_c6_fst_p4 ++ cd_HH_l2a_c6_fst_p5 ++ cd_HH_l2a_c6_fst_p6
def cd_HH_l2a_c6_fst : List (List Int) × Nat := (cd_HH_l2a_c6_fst_M, 27290649170011518)

private def cd_HH_l2a_c6_snd_p0 : List (List Int) := [
  [
    Int.negSucc 545372, Int.ofNat 454674, Int.negSucc 1118247, Int.ofNat 468224, Int.negSucc 1190999, Int.ofNat 496976, Int.negSucc 1276673, Int.ofNat 545768,
    Int.negSucc 1316835, Int.ofNat 620203, Int.negSucc 1229208, Int.ofNat 713600, Int.negSucc 931396, Int.ofNat 778576, Int.negSucc 404377, Int.ofNat 702232,
    Int.ofNat 218797, Int.ofNat 346811, Int.ofNat 626351, Int.negSucc 280768, Int.ofNat 516871, Int.negSucc 814358, Int.ofNat 1872, Int.negSucc 659879,
    Int.negSucc 260470, Int.ofNat 196160, Int.ofNat 153312, Int.ofNat 593967, Int.ofNat 448584, Int.negSucc 229568, Int.negSucc 267586, Int.negSucc 439131,
    Int.negSucc 690620, Int.ofNat 924519, Int.ofNat 366368, Int.negSucc 86970, Int.ofNat 527923, Int.negSucc 1512025, Int.negSucc 415658, Int.ofNat 2132393,
    Int.negSucc 264553, Int.negSucc 1549690, Int.ofNat 574000, Int.ofNat 707077, Int.negSucc 442873, Int.negSucc 202538, Int.ofNat 215097, Int.ofNat 25741,
    Int.negSucc 74810, Int.ofNat 7461, Int.ofNat 19658, Int.negSucc 6388, Int.negSucc 3514, Int.ofNat 2867, Int.negSucc 454, Int.negSucc 713
],
  [
    Int.ofNat 77061, Int.ofNat 226416, Int.ofNat 190404, Int.ofNat 179215, Int.ofNat 297328, Int.ofNat 76284, Int.ofNat 465150, Int.negSucc 96073,
    Int.ofNat 666999, Int.negSucc 345499, Int.ofNat 847095, Int.negSucc 650062, Int.ofNat 917783, Int.negSucc 924190, Int.ofNat 786375, Int.negSucc 1000474,
    Int.ofNat 423973, Int.negSucc 689456, Int.negSucc 54267, Int.ofNat 29352, Int.negSucc 400920, Int.ofNat 776779, Int.negSucc 426964, Int.ofNat 871046,
    Int.negSucc 224588, Int.ofNat 84356, Int.negSucc 44895, Int.negSucc 631132, Int.ofNat 108233, Int.negSucc 201490, Int.ofNat 304449, Int.ofNat 376768,
    Int.ofNat 132058, Int.negSucc 269431, Int.negSucc 332069, Int.negSucc 72075, Int.negSucc 74337, Int.ofNat 758373, Int.ofNat 183221, Int.negSucc 1106450,
    Int.ofNat 89388, Int.ofNat 857851, Int.negSucc 269760, Int.negSucc 419353, Int.ofNat 229835, Int.ofNat 131847, Int.negSucc 118905, Int.negSucc 22007,
    Int.ofNat 43568, Int.negSucc 2219, Int.negSucc 12080, Int.ofNat 3397, Int.ofNat 2293, Int.negSucc 1743, Int.ofNat 295, Int.ofNat 456
],
  [
    Int.negSucc 1064094, Int.ofNat 869834, Int.negSucc 2184332, Int.ofNat 900516, Int.negSucc 2333710, Int.ofNat 965608, Int.negSucc 2512929, Int.ofNat 1075168,
    Int.negSucc 2606689, Int.ofNat 1239895, Int.negSucc 2451232, Int.ofNat 1443972, Int.negSucc 1879984, Int.ofNat 1587680, Int.negSucc 848405, Int.ofNat 1438868,
    Int.ofNat 389034, Int.ofNat 717717, Int.ofNat 1220480, Int.negSucc 559424, Int.ofNat 1041816, Int.negSucc 1648732, Int.ofNat 48713, Int.negSucc 1346234,
    Int.negSucc 484315, Int.ofNat 383747, Int.ofNat 286123, Int.ofNat 1210141, Int.ofNat 844390, Int.negSucc 429311, Int.negSucc 532016, Int.negSucc 890883,
    Int.negSucc 1326042, Int.ofNat 1804187, Int.ofNat 722549, Int.negSucc 150470, Int.ofNat 1011338, Int.negSucc 2978698, Int.negSucc 795902, Int.ofNat 4191514,
    Int.negSucc 529826, Int.negSucc 3046498, Int.ofNat 1132264, Int.ofNat 1390768, Int.negSucc 872417, Int.negSucc 398638, Int.ofNat 423719, Int.ofNat 50719,
    Int.negSucc 147421, Int.ofNat 14687, Int.ofNat 38761, Int.negSucc 12593, Int.negSucc 6934, Int.ofNat 5657, Int.negSucc 899, Int.negSucc 1408
],
  [
    Int.negSucc 70883, Int.ofNat 459207, Int.negSucc 97669, Int.ofNat 390039, Int.ofNat 35214, Int.ofNat 240454, Int.ofNat 253894, Int.negSucc 5974,
    Int.ofNat 539329, Int.negSucc 354369, Int.ofNat 838115, Int.negSucc 768183, Int.ofNat 1049175, Int.negSucc 1130758, Int.ofNat 1039627, Int.negSucc 1232479,
    Int.ofNat 713906, Int.negSucc 852238, Int.ofNat 125672, Int.ofNat 17383, Int.negSucc 460926, Int.ofNat 918170, Int.negSucc 695719, Int.ofNat 1053233,
    Int.negSucc 439150, Int.ofNat 136541, Int.ofNat 68073, Int.negSucc 779521, Int.ofNat 408446, Int.negSucc 377071, Int.ofNat 298591, Int.ofNat 461683,
    Int.negSucc 172361, Int.negSucc 27645, Int.negSucc 287858, Int.negSucc 206564, Int.ofNat 172394, Int.ofNat 532727, Int.negSucc 8062, Int.negSucc 737495,
    Int.ofNat 96442, Int.ofNat 593889, Int.negSucc 191524, Int.negSucc 304182, Int.ofNat 163709, Int.ofNat 100784, Int.negSucc 87071, Int.negSucc 18575,
    Int.ofNat 32884, Int.negSucc 973, Int.negSucc 9421, Int.ofNat 2490, Int.ofNat 1847, Int.negSucc 1378, Int.ofNat 249, Int.ofNat 370
],
  [
    Int.negSucc 965393, Int.ofNat 733383, Int.negSucc 1989614, Int.ofNat 774580, Int.negSucc 2148737, Int.ofNat 861974, Int.negSucc 2349622, Int.ofNat 1006729,
    Int.negSucc 2483551, Int.ofNat 1217928, Int.negSucc 2391691, Int.ofNat 1472570, Int.negSucc 1904458, Int.ofNat 1657309, Int.negSucc 957932, Int.ofNat 1523844,
    Int.ofNat 233081, Int.ofNat 782903, Int.ofNat 1101940, Int.negSucc 542361, Int.ofNat 1049732, Int.negSucc 1684362, Int.ofNat 185377, Int.negSucc 1408128,
    Int.negSucc 364035, Int.ofNat 349751, Int.ofNat 220696, Int.ofNat 1259153, Int.ofNat 670883, Int.negSucc 330420, Int.negSucc 515960, Int.negSucc 914866,
    Int.negSucc 1138815, Int.ofNat 1639508, Int.ofNat 682348, Int.negSucc 77566, Int.ofNat 861126, Int.negSucc 2795159, Int.negSucc 678169, Int.ofNat 3906004,
    Int.negSucc 522407, Int.negSucc 2840781, Int.ofNat 1066681, Int.ofNat 1299438, Int.negSucc 818631, Int.negSucc 373389, Int.ofNat 397686, Int.ofNat 47736,
    Int.negSucc 138551, Int.ofNat 13726, Int.ofNat 36503, Int.negSucc 11841, Int.negSucc 6544, Int.ofNat 5340, Int.negSucc 854, Int.negSucc 1331
],
  [
    Int.negSucc 367647, Int.ofNat 918081, Int.negSucc 676584, Int.ofNat 806585, Int.negSucc 494832, Int.ofNat 567123, Int.negSucc 179324, Int.ofNat 178099,
    Int.ofNat 267180, Int.negSucc 360558, Int.ofNat 797455, Int.negSucc 984051, Int.ofNat 1286020, Int.negSucc 1516343, Int.ofNat 1522493, Int.negSucc 1668243,
    Int.ofNat 1279608, Int.negSucc 1160149, Int.ofNat 485881, Int.negSucc 10160, Int.negSucc 567896, Int.ofNat 1177122, Int.negSucc 1216968, Int.ofNat 1393337,
    Int.negSucc 859835, Int.ofNat 240580, Int.ofNat 290829, Int.negSucc 1056217, Int.ofNat 999604, Int.negSucc 721453, Int.ofNat 281383, Int.ofNat 618464,
    Int.negSucc 776750, Int.ofNat 458889, Int.negSucc 194261, Int.negSucc 469544, Int.ofNat 661581, Int.ofNat 66001, Int.negSucc 388176, Int.ofNat 19814,
    Int.ofNat 105768, Int.ofNat 51332, Int.negSucc 28942, Int.negSucc 66730, Int.ofNat 26901, Int.ofNat 36452, Int.negSucc 21134, Int.negSucc 11372,
    Int.ofNat 10693, Int.ofNat 1579, Int.negSucc 3877, Int.ofNat 607, Int.ofNat 911, Int.negSucc 615, Int.ofNat 150, Int.ofNat 189
],
  [
    Int.negSucc 742663, Int.ofNat 452190, Int.negSucc 1546054, Int.ofNat 509680, Int.negSucc 1714741, Int.ofNat 631751, Int.negSucc 1944310, Int.ofNat 831187,
    Int.negSucc 2142992, Int.ofNat 1114158, Int.negSucc 2168388, Int.ofNat 1446623, Int.negSucc 1853833, Int.ofNat 1697157, Int.negSucc 1104310, Int.ofNat 1600973,
    Int.negSucc 54327, Int.ofNat 865025, Int.ofNat 836603, Int.negSucc 478948, Int.ofNat 1008250, Int.negSucc 1660813, Int.ofNat 413103, Int.negSucc 1450143,
    Int.negSucc 134115, Int.ofNat 267009, Int.ofNat 101353, Int.ofNat 1280038, Int.ofNat 338601, Int.negSucc 138528, Int.negSucc 467887, Int.negSucc 907568,
    Int.negSucc 762710, Int.ofNat 1271741, Int.ofNat 584897, Int.ofNat 49151, Int.ofNat 561597, Int.negSucc 2338921, Int.negSucc 448665, Int.ofNat 3223440,
    Int.negSucc 478477, Int.negSucc 2349839, Int.ofNat 898971, Int.ofNat 1080549, Int.negSucc 685318, Int.negSucc 312604, Int.ofNat 333398, Int.ofNat 40589,
    Int.negSucc 116573, Int.ofNat 11323, Int.ofNat 30867, Int.negSucc 9958, Int.negSucc 5564, Int.ofNat 4536, Int.negSucc 737, Int.negSucc 1136
],
  [
    Int.negSucc 792236, Int.ofNat 1554134, Int.negSucc 1507565, Int.ofNat 1386448, Int.negSucc 1263981, Int.ofNat 1027723, Int.negSucc 823029, Int.ofNat 449768,
    Int.negSucc 162716, Int.negSucc 340281, Int.ofNat 682135, Int.negSucc 1239854, Int.ofNat 1557471, Int.negSucc 1995474, Int.ofNat 2149946, Int.negSucc 2216927,
    Int.ofNat 2048931, Int.negSucc 1553551, Int.ofNat 999353, Int.negSucc 58277, Int.negSucc 687264, Int.ofNat 1485494, Int.negSucc 1917871, Int.ofNat 1815916,
    Int.negSucc 1437253, Int.ofNat 387636, Int.ofNat 600078, Int.negSucc 1399343, Int.ofNat 1817790, Int.negSucc 1194417, Int.ofNat 242778, Int.ofNat 808749,
    Int.negSucc 1626089, Int.ofNat 1159005, Int.negSucc 47693, Int.negSucc 828883, Int.ofNat 1347304, Int.negSucc 637529, Int.negSucc 923410, Int.ofNat 1147285,
    Int.ofNat 107129, Int.negSucc 758358, Int.ofNat 217944, Int.ofNat 289465, Int.negSucc 179416, Int.negSucc 60774, Int.ofNat 78508, Int.negSucc 247,
    Int.negSucc 22991, Int.ofNat 5362, Int.ofNat 4596, Int.negSucc 2247, Int.negSucc 530, Int.ofNat 559, Int.negSucc 6, Int.negSucc 90
]
]

private def cd_HH_l2a_c6_snd_p1 : List (List Int) := [
  [
    Int.negSucc 330252, Int.negSucc 27038, Int.negSucc 718344, Int.ofNat 49167, Int.negSucc 885552, Int.ofNat 211333, Int.negSucc 1137041, Int.ofNat 473881,
    Int.negSucc 1415656, Int.ofNat 838685, Int.negSucc 1617648, Int.ofNat 1259205, Int.negSucc 1596734, Int.ofNat 1590066, Int.negSucc 1219833, Int.ofNat 1566755,
    Int.negSucc 486936, Int.ofNat 916428, Int.ofNat 348733, Int.negSucc 323553, Int.ofNat 840129, Int.negSucc 1457033, Int.ofNat 710606, Int.negSucc 1377075,
    Int.ofNat 227575, Int.ofNat 104912, Int.negSucc 76484, Int.ofNat 1180527, Int.negSucc 185731, Int.ofNat 168447, Int.negSucc 360151, Int.negSucc 799635,
    Int.negSucc 137116, Int.ofNat 596449, Int.ofNat 393506, Int.ofNat 225916, Int.ofNat 67253, Int.negSucc 1428854, Int.negSucc 78634, Int.ofNat 1899485,
    Int.negSucc 355586, Int.negSucc 1398646, Int.ofNat 557975, Int.ofNat 655024, Int.negSucc 419902, Int.negSucc 194008, Int.ofNat 205712, Int.ofNat 26675,
    Int.negSucc 72809, Int.ofNat 6514, Int.ofNat 19585, Int.negSucc 6183, Int.negSucc 3591, Int.ofNat 2909, Int.negSucc 491, Int.negSucc 738
],
  [
    Int.negSucc 1259192, Int.ofNat 2211997, Int.negSucc 2426918, Int.ofNat 1991271, Int.negSucc 2131640, Int.ofNat 1520097, Int.negSucc 1579122, Int.ofNat 764664,
    Int.negSucc 717215, Int.negSucc 259935, Int.ofNat 440121, Int.negSucc 1414849, Int.ofNat 1720189, Int.negSucc 2376502, Int.ofNat 2712325, Int.negSucc 2669433,
    Int.ofNat 2814378, Int.negSucc 1890476, Int.ofNat 1560100, Int.negSucc 127814, Int.negSucc 751234, Int.ofNat 1699981, Int.negSucc 2599050, Int.ofNat 2151380,
    Int.negSucc 2023102, Int.ofNat 544953, Int.ofNat 922228, Int.negSucc 1670974, Int.ofNat 2663143, Int.negSucc 1674670, Int.ofNat 171255, Int.ofNat 950176,
    Int.negSucc 2530859, Int.ofNat 1937713, Int.ofNat 140122, Int.negSucc 1190942, Int.ofNat 2074181, Int.negSucc 1484225, Int.negSucc 1496556, Int.ofNat 2478080,
    Int.ofNat 85261, Int.negSucc 1718171, Int.ofNat 518353, Int.ofNat 715397, Int.negSucc 427971, Int.negSucc 178498, Int.ofNat 198985, Int.ofNat 13716,
    Int.negSucc 64021, Int.ofNat 9783, Int.ofNat 15028, Int.negSucc 5715, Int.negSucc 2328, Int.ofNat 2018, Int.negSucc 208, Int.negSucc 442
],
  [
    Int.ofNat 299699, Int.negSucc 704775, Int.ofNat 554234, Int.negSucc 614618, Int.ofNat 414024, Int.negSucc 422069, Int.ofNat 169262, Int.negSucc 112022,
    Int.negSucc 179965, Int.ofNat 312115, Int.negSucc 599562, Int.ofNat 794754, Int.negSucc 993702, Int.ofNat 1194183, Int.negSucc 1196230, Int.ofNat 1285993,
    Int.negSucc 1019706, Int.ofNat 863636, Int.negSucc 391748, Int.negSucc 39399, Int.ofNat 466998, Int.negSucc 940704, Int.ofNat 1006904, Int.negSucc 1070600,
    Int.ofNat 697933, Int.negSucc 152361, Int.negSucc 295098, Int.ofNat 851894, Int.negSucc 872248, Int.ofNat 574935, Int.negSucc 169474, Int.negSucc 514806,
    Int.ofNat 731181, Int.negSucc 429299, Int.ofNat 84527, Int.ofNat 423568, Int.negSucc 613245, Int.ofNat 47461, Int.ofNat 420094, Int.negSucc 205454,
    Int.negSucc 116117, Int.ofNat 113090, Int.negSucc 2433, Int.negSucc 23348, Int.ofNat 10200, Int.negSucc 4275, Int.negSucc 942, Int.ofNat 4379,
    Int.negSucc 1818, Int.negSucc 1283, Int.ofNat 1207, Int.negSucc 33, Int.negSucc 362, Int.ofNat 239, Int.negSucc 81, Int.negSucc 83
],
  [
    Int.negSucc 1575680, Int.ofNat 2571654, Int.negSucc 3061176, Int.ofNat 2332706, Int.negSucc 2764180, Int.ofNat 1823252, Int.negSucc 2189965, Int.ofNat 1009097,
    Int.negSucc 1259904, Int.negSucc 89034, Int.ofNat 40945, Int.negSucc 1318198, Int.ofNat 1553383, Int.negSucc 2337822, Int.ofNat 2833207, Int.negSucc 2667468,
    Int.ofNat 3168872, Int.negSucc 1921263, Int.ofNat 1931681, Int.negSucc 206077, Int.negSucc 658889, Int.ofNat 1592575, Int.negSucc 2880086, Int.ofNat 2114172,
    Int.negSucc 2320271, Int.ofNat 640252, Int.ofNat 1107240, Int.negSucc 1641045, Int.ofNat 3128507, Int.negSucc 1918539, Int.ofNat 60854, Int.ofNat 909706,
    Int.negSucc 3089404, Int.ofNat 2485395, Int.ofNat 325056, Int.negSucc 1371553, Int.ofNat 2515157, Int.negSucc 2209824, Int.negSucc 1858962, Int.ofNat 3572281,
    Int.ofNat 25046, Int.negSucc 2516137, Int.ofNat 781340, Int.ofNat 1076938, Int.negSucc 641629, Int.negSucc 281362, Int.ofNat 303499, Int.ofNat 26926,
    Int.negSucc 100207, Int.ofNat 13299, Int.ofNat 24441, Int.negSucc 8749, Int.negSucc 3994, Int.ofNat 3358, Int.negSucc 409, Int.negSucc 773
],
  [
    Int.ofNat 1044081, Int.negSucc 1431511, Int.ofNat 2068867, Int.negSucc 1343751, Int.ofNat 1993143, Int.negSucc 1155221, Int.ofNat 1809242, Int.negSucc 852613,
    Int.ofNat 1444229, Int.negSucc 444281, Int.ofNat 835833, Int.ofNat 16088, Int.negSucc 5204, Int.ofNat 423392, Int.negSucc 906404, Int.ofNat 652779,
    Int.negSucc 1481887, Int.ofNat 623809, Int.negSucc 1259749, Int.ofNat 351391, Int.negSucc 122828, Int.negSucc 65108, Int.ofNat 1154944, Int.negSucc 450974,
    Int.ofNat 1147216, Int.negSucc 463808, Int.negSucc 491438, Int.ofNat 235697, Int.negSucc 1541770, Int.ofNat 973049, Int.ofNat 96047, Int.negSucc 25581,
    Int.ofNat 1654697, Int.negSucc 1638872, Int.negSucc 309988, Int.ofNat 568645, Int.negSucc 1328741, Int.ofNat 1912022, Int.ofNat 934972, Int.negSucc 2817491,
    Int.ofNat 229664, Int.ofNat 1990582, Int.negSucc 717677, Int.negSucc 869385, Int.ofNat 553248, Int.ofNat 233603, Int.negSucc 261868, Int.negSucc 23836,
    Int.ofNat 88088, Int.negSucc 11069, Int.negSucc 22180, Int.ofNat 7771, Int.ofNat 3768, Int.negSucc 3180, Int.ofNat 454, Int.ofNat 758
],
  [
    Int.negSucc 1454824, Int.ofNat 2188783, Int.negSucc 2850397, Int.ofNat 2006363, Int.negSucc 2647953, Int.ofNat 1617728, Int.negSucc 2233927, Int.ofNat 998686,
    Int.negSucc 1522733, Int.ofNat 168862, Int.negSucc 468774, Int.negSucc 753151, Int.ofNat 837238, Int.negSucc 1518665, Int.ofNat 2055030, Int.negSucc 1797851,
    Int.ofNat 2571660, Int.negSucc 1348325, Int.ofNat 1765125, Int.negSucc 257488, Int.negSucc 315915, Int.ofNat 925691, Int.negSucc 2269666, Int.ofNat 1381926,
    Int.negSucc 1926793, Int.ofNat 566750, Int.ofNat 950315, Int.negSucc 1053936, Int.ofNat 2656259, Int.negSucc 1595295, Int.negSucc 77202, Int.ofNat 546209,
    Int.negSucc 2734089, Int.ofNat 2337184, Int.ofNat 424206, Int.negSucc 1126673, Int.ofNat 2210472, Int.negSucc 2366614, Int.negSucc 1659929, Int.ofNat 3711578,
    Int.negSucc 74629, Int.negSucc 2640198, Int.ofNat 849142, Int.ofNat 1151052, Int.negSucc 689634, Int.negSucc 309426, Int.ofNat 329397, Int.ofNat 32924,
    Int.negSucc 110548, Int.ofNat 13398, Int.ofNat 27608, Int.negSucc 9549, Int.negSucc 4650, Int.ofNat 3857, Int.negSucc 514, Int.negSucc 912
],
  [
    Int.ofNat 1572909, Int.negSucc 1822192, Int.ofNat 3162527, Int.negSucc 1765832, Int.ofNat 3185341, Int.negSucc 1643198, Int.ofNat 3130211, Int.negSucc 1446903,
    Int.ofNat 2863122, Int.negSucc 1187593, Int.ofNat 2230401, Int.negSucc 898530, Int.ofNat 1141116, Int.negSucc 607943, Int.negSucc 280204, Int.negSucc 285763,
    Int.negSucc 1542381, Int.ofNat 156801, Int.negSucc 1863687, Int.ofNat 703932, Int.negSucc 773614, Int.ofNat 976531, Int.ofNat 946687, Int.ofNat 407387,
    Int.ofNat 1297938, Int.negSucc 685956, Int.negSucc 547437, Int.negSucc 560495, Int.negSucc 1807731, Int.ofNat 1123171, Int.ofNat 361995, Int.ofNat 557667,
    Int.ofNat 2171919, Int.negSucc 2505417, Int.negSucc 653753, Int.ofNat 543071, Int.negSucc 1714581, Int.ofNat 3445515, Int.ofNat 1208351, Int.negSucc 4909612,
    Int.ofNat 565738, Int.ofNat 3501469, Int.negSucc 1313890, Int.negSucc 1557493, Int.ofNat 1000436, Int.ofNat 429830, Int.negSucc 477422, Int.negSucc 47963,
    Int.ofNat 162921, Int.negSucc 18898, Int.negSucc 41852, Int.ofNat 14256, Int.ofNat 7284, Int.negSucc 6082, Int.ofNat 923, Int.ofNat 1479
],
  [
    Int.negSucc 672692, Int.ofNat 767106, Int.negSucc 1350539, Int.ofNat 735562, Int.negSucc 1354236, Int.ofNat 668536, Int.negSucc 1320378, Int.ofNat 564344,
    Int.negSucc 1191973, Int.ofNat 431723, Int.negSucc 905058, Int.ofNat 293288, Int.negSucc 425326, Int.ofNat 173286, Int.ofNat 185269, Int.ofNat 69679,
    Int.ofNat 704964, Int.negSucc 57204, Int.ofNat 792449, Int.negSucc 226556, Int.ofNat 261137, Int.negSucc 322392, Int.negSucc 505003, Int.negSucc 132645,
    Int.negSucc 593500, Int.ofNat 241593, Int.ofNat 322262, Int.ofNat 150164, Int.ofNat 889721, Int.negSucc 497885, Int.negSucc 202685, Int.negSucc 158656,
    Int.negSucc 1071717, Int.ofNat 1124289, Int.ofNat 346195, Int.negSucc 314800, Int.ofNat 845712, Int.negSucc 1518716, Int.negSucc 658424, Int.ofNat 2235309,
    Int.negSucc 179650, Int.negSucc 1615795, Int.ofNat 562793, Int.ofNat 726979, Int.negSucc 444617, Int.negSucc 204470, Int.ofNat 215301, Int.ofNat 24947,
    Int.negSucc 74123, Int.ofNat 7760, Int.ofNat 19191, Int.negSucc 6325, Int.negSucc 3375, Int.ofNat 2756, Int.negSucc 415, Int.negSucc 676
]
]

private def cd_HH_l2a_c6_snd_p2 : List (List Int) := [
  [
    Int.ofNat 1372179, Int.negSucc 1339821, Int.ofNat 2793124, Int.negSucc 1347293, Int.ofNat 2915268, Int.negSucc 1360833, Int.ofNat 3032924, Int.negSucc 1383465,
    Int.ofNat 3011169, Int.negSucc 1423066, Int.ofNat 2671253, Int.negSucc 1473127, Int.ofNat 1853865, Int.negSucc 1461116, Int.ofNat 566571, Int.negSucc 1197812,
    Int.negSucc 829529, Int.negSucc 448765, Int.negSucc 1599738, Int.ofNat 743865, Int.negSucc 1114164, Int.ofNat 1654515, Int.ofNat 233126, Int.ofNat 1167830,
    Int.ofNat 810052, Int.negSucc 587956, Int.negSucc 334161, Int.negSucc 1172651, Int.negSucc 1192121, Int.ofNat 722981, Int.ofNat 479099, Int.ofNat 931108,
    Int.ofNat 1655251, Int.negSucc 2212252, Int.negSucc 710845, Int.ofNat 240261, Int.negSucc 1281380, Int.ofNat 3426994, Int.ofNat 905784, Int.negSucc 4779789,
    Int.ofNat 656634, Int.ofNat 3430551, Int.negSucc 1319576, Int.negSucc 1544216, Int.ofNat 997394, Int.ofNat 433371, Int.negSucc 478454, Int.negSucc 50911,
    Int.ofNat 164723, Int.negSucc 18131, Int.negSucc 42824, Int.ofNat 14341, Int.ofNat 7557, Int.negSucc 6271, Int.ofNat 983, Int.ofNat 1543
],
  [
    Int.ofNat 607485, Int.negSucc 1323263, Int.ofNat 1135883, Int.negSucc 1158974, Int.ofNat 888891, Int.negSucc 808653, Int.ofNat 452905, Int.negSucc 246294,
    Int.negSucc 178737, Int.ofNat 519409, Int.negSucc 953500, Int.ofNat 1385235, Int.negSucc 1706215, Int.ofNat 2095906, Int.negSucc 2135552, Int.ofNat 2255625,
    Int.negSucc 1882634, Int.ofNat 1509568, Int.negSucc 777334, Int.negSucc 70777, Int.ofNat 811106, Int.negSucc 1639024, Int.ofNat 1856502, Int.negSucc 1866149,
    Int.ofNat 1301803, Int.negSucc 272190, Int.negSucc 591064, Int.ofNat 1503882, Int.negSucc 1673823, Int.ofNat 1067297, Int.negSucc 248060, Int.negSucc 913504,
    Int.ofNat 1461773, Int.negSucc 903315, Int.ofNat 75062, Int.ofNat 813365, Int.negSucc 1216560, Int.ofNat 279834, Int.ofNat 873005, Int.negSucc 681675,
    Int.negSucc 209688, Int.ofNat 441253, Int.negSucc 70819, Int.negSucc 154440, Int.ofNat 77900, Int.ofNat 26285, Int.negSucc 32216, Int.ofNat 2596,
    Int.ofNat 7670, Int.negSucc 2996, Int.negSucc 775, Int.ofNat 796, Int.negSucc 108, Int.ofNat 16, Int.negSucc 82, Int.negSucc 45
],
  [
    Int.ofNat 135486, Int.ofNat 239832, Int.ofNat 325610, Int.ofNat 157802, Int.ofNat 486631, Int.negSucc 16893, Int.ofNat 739606, Int.negSucc 298976,
    Int.ofNat 1044757, Int.negSucc 688411, Int.ofNat 1319072, Int.negSucc 1134700, Int.ofNat 1430254, Int.negSucc 1491059, Int.ofNat 1232600, Int.negSucc 1501655,
    Int.ofNat 665834, Int.negSucc 911225, Int.negSucc 117720, Int.ofNat 242155, Int.negSucc 736751, Int.ofNat 1318441, Int.negSucc 821283, Int.ofNat 1301371,
    Int.negSucc 384204, Int.negSucc 26597, Int.ofNat 151718, Int.negSucc 1097118, Int.ofNat 415174, Int.negSucc 302645, Int.ofNat 303035, Int.ofNat 723299,
    Int.negSucc 146863, Int.negSucc 273053, Int.negSucc 297954, Int.negSucc 295499, Int.ofNat 155914, Int.ofNat 972549, Int.negSucc 86270, Int.negSucc 1245095,
    Int.ofNat 286102, Int.ofNat 928835, Int.negSucc 385959, Int.negSucc 444492, Int.ofNat 287252, Int.ofNat 135208, Int.negSucc 141960, Int.negSucc 19767,
    Int.ofNat 50930, Int.negSucc 4112, Int.negSucc 13931, Int.ofNat 4291, Int.ofNat 2599, Int.negSucc 2090, Int.ofNat 366, Int.ofNat 538
],
  [
    Int.ofNat 1585536, Int.negSucc 2707188, Int.ofNat 3065282, Int.negSucc 2443299, Int.ofNat 2721484, Int.negSucc 1880316, Int.ofNat 2070966, Int.negSucc 978929,
    Int.ofNat 1042776, Int.ofNat 240871, Int.negSucc 358188, Int.ofNat 1611826, Int.negSucc 1936533, Int.ofNat 2750805, Int.negSucc 3201796, Int.ofNat 3103070,
    Int.negSucc 3410992, Int.ofNat 2207260, Int.negSucc 1958087, Int.ofNat 174558, Int.ofNat 840357, Int.negSucc 1938536, Int.ofNat 3136055, Int.negSucc 2487663,
    Int.ofNat 2470533, Int.negSucc 668346, Int.negSucc 1148378, Int.ofNat 1934407, Int.negSucc 3284521, Int.ofNat 2043591, Int.negSucc 154423, Int.negSucc 1091227,
    Int.ofNat 3168425, Int.negSucc 2470790, Int.negSucc 237744, Int.ofNat 1457761, Int.negSucc 2589844, Int.ofNat 2014657, Int.ofNat 1887671, Int.negSucc 3318009,
    Int.negSucc 77203, Int.ofNat 2316450, Int.negSucc 706563, Int.negSucc 976296, Int.ofNat 582413, Int.ofNat 248717, Int.negSucc 272908, Int.negSucc 21281,
    Int.ofNat 88831, Int.negSucc 12753, Int.negSucc 21219, Int.ofNat 7847, Int.ofNat 3370, Int.negSucc 2878, Int.ofNat 322, Int.ofNat 645
],
  [
    Int.negSucc 1529888, Int.ofNat 2072880, Int.negSucc 3038338, Int.ofNat 1959512, Int.negSucc 2947919, Int.ofNat 1714468, Int.negSucc 2712161, Int.ofNat 1318212,
    Int.negSucc 2221249, Int.ofNat 778796, Int.negSucc 1375759, Int.ofNat 161792, Int.negSucc 175477, Int.negSucc 404355, Int.ofNat 1149684, Int.negSucc 770446,
    Int.ofNat 2054946, Int.negSucc 839550, Int.ofNat 1847477, Int.negSucc 604652, Int.ofNat 309725, Int.negSucc 110541, Int.negSucc 1512796, Int.ofNat 505024,
    Int.negSucc 1599575, Int.ofNat 728216, Int.ofNat 615461, Int.negSucc 161815, Int.ofNat 2094378, Int.negSucc 1373526, Int.negSucc 117862, Int.negSucc 103155,
    Int.negSucc 2255554, Int.ofNat 2356888, Int.ofNat 410412, Int.negSucc 720682, Int.ofNat 1810240, Int.negSucc 2821924, Int.negSucc 1213645, Int.ofNat 4073413,
    Int.negSucc 420402, Int.negSucc 2859575, Int.ofNat 1076721, Int.ofNat 1243011, Int.negSucc 813183, Int.negSucc 331065, Int.ofNat 382234, Int.ofNat 31972,
    Int.negSucc 128142, Int.ofNat 16784, Int.ofNat 32187, Int.negSucc 11450, Int.negSucc 5448, Int.ofNat 4652, Int.negSucc 671, Int.negSucc 1105
],
  [
    Int.ofNat 1221144, Int.negSucc 1773814, Int.ofNat 2405662, Int.negSucc 1647395, Int.ofNat 2275045, Int.negSucc 1376457, Int.ofNat 1991749, Int.negSucc 941805,
    Int.ofNat 1477818, Int.negSucc 354311, Int.ofNat 678739, Int.ofNat 307842, Int.negSucc 360013, Int.ofNat 881006, Int.negSucc 1394851, Int.ofNat 1152089,
    Int.negSucc 1945990, Int.ofNat 963984, Int.negSucc 1482306, Int.ofNat 348954, Int.ofNat 42517, Int.negSucc 411638, Int.ofNat 1601410, Int.negSucc 859508,
    Int.ofNat 1474985, Int.negSucc 539175, Int.negSucc 643981, Int.ofNat 562647, Int.negSucc 1971590, Int.ofNat 1242379, Int.ofNat 53500, Int.negSucc 220063,
    Int.ofNat 2048668, Int.negSucc 1910839, Int.negSucc 315118, Int.ofNat 770173, Int.negSucc 1653697, Int.ofNat 2069471, Int.ofNat 1171661, Int.negSucc 3109700,
    Int.ofNat 193717, Int.ofNat 2190369, Int.negSucc 768548, Int.negSucc 949454, Int.ofNat 598414, Int.ofNat 252308, Int.negSucc 282522, Int.negSucc 24832,
    Int.ofNat 94438, Int.negSucc 12220, Int.negSucc 23554, Int.ofNat 8343, Int.ofNat 3955, Int.negSucc 3348, Int.ofNat 462, Int.ofNat 790
],
  [
    Int.negSucc 1907581, Int.ofNat 2171556, Int.negSucc 3845219, Int.ofNat 2124577, Int.negSucc 3902311, Int.ofNat 2019779, Int.negSucc 3883722, Int.ofNat 1848404,
    Int.negSucc 3622684, Int.ofNat 1617882, Int.negSucc 2921091, Int.ofNat 1350539, Int.negSucc 1645856, Int.ofNat 1044678, Int.ofNat 84452, Int.ofNat 615439,
    Int.ofNat 1703195, Int.negSucc 76480, Int.ofNat 2259847, Int.negSucc 973708, Int.ofNat 1118743, Int.negSucc 1474628, Int.negSucc 896376, Int.negSucc 720308,
    Int.negSucc 1456637, Int.ofNat 893349, Int.ofNat 524066, Int.ofNat 937413, Int.ofNat 1964582, Int.negSucc 1284624, Int.negSucc 415212, Int.negSucc 870288,
    Int.negSucc 2405110, Int.ofNat 2977922, Int.ofNat 740881, Int.negSucc 506493, Int.ofNat 1893631, Int.negSucc 4211835, Int.negSucc 1258342, Int.ofNat 5891743,
    Int.negSucc 797707, Int.negSucc 4180076, Int.ofNat 1629084, Int.ofNat 1853154, Int.negSucc 1219050, Int.negSucc 508259, Int.ofNat 578445, Int.ofNat 54644,
    Int.negSucc 196907, Int.ofNat 23659, Int.ofNat 50509, Int.negSucc 17413, Int.negSucc 8770, Int.ofNat 7391, Int.negSucc 1132, Int.negSucc 1794
],
  [
    Int.negSucc 463924, Int.ofNat 1140587, Int.negSucc 844311, Int.ofNat 970769, Int.negSucc 586350, Int.ofNat 610707, Int.negSucc 140371, Int.ofNat 37152,
    Int.ofNat 487500, Int.negSucc 736222, Int.ofNat 1228008, Int.negSucc 1597237, Int.ofNat 1900903, Int.negSucc 2275706, Int.ofNat 2203674, Int.negSucc 2357430,
    Int.ofNat 1805794, Int.negSucc 1481683, Int.ofNat 599278, Int.ofNat 241512, Int.negSucc 981929, Int.ofNat 1864727, Int.negSucc 1911947, Int.ofNat 1962817,
    Int.negSucc 1236254, Int.ofNat 134677, Int.ofNat 666913, Int.negSucc 1683521, Int.ofNat 1672931, Int.negSucc 988073, Int.ofNat 212034, Int.ofNat 1079781,
    Int.negSucc 1465101, Int.ofNat 746828, Int.negSucc 39236, Int.negSucc 882223, Int.ofNat 1218703, Int.negSucc 24871, Int.negSucc 964793, Int.ofNat 421744,
    Int.ofNat 351936, Int.negSucc 287359, Int.negSucc 49682, Int.ofNat 98030, Int.negSucc 9409, Int.negSucc 16304, Int.ofNat 4066, Int.negSucc 620,
    Int.ofNat 984, Int.ofNat 779, Int.negSucc 1228, Int.ofNat 193, Int.ofNat 406, Int.negSucc 354, Int.ofNat 137, Int.ofNat 118
]
]

private def cd_HH_l2a_c6_snd_p3 : List (List Int) := [
  [
    Int.ofNat 140808, Int.negSucc 517454, Int.ofNat 233555, Int.negSucc 429099, Int.ofNat 87365, Int.negSucc 241212, Int.negSucc 158015, Int.ofNat 60012,
    Int.negSucc 488698, Int.ofNat 470388, Int.negSucc 853922, Int.ofNat 933607, Int.negSucc 1145922, Int.ofNat 1304408, Int.negSucc 1206220, Int.ofNat 1348812,
    Int.negSucc 890831, Int.ofNat 850306, Int.negSucc 203198, Int.negSucc 144408, Int.ofNat 580268, Int.negSucc 1090193, Int.ofNat 963328, Int.negSucc 1139850,
    Int.ofNat 589464, Int.negSucc 61666, Int.negSucc 279951, Int.ofNat 955349, Int.negSucc 747537, Int.ofNat 474051, Int.negSucc 187973, Int.negSucc 610027,
    Int.ofNat 579293, Int.negSucc 202031, Int.ofNat 123748, Int.ofNat 406949, Int.negSucc 493515, Int.negSucc 281221, Int.ofNat 361652, Int.ofNat 232266,
    Int.negSucc 200734, Int.negSucc 190602, Int.ofNat 130232, Int.ofNat 108633, Int.negSucc 84017, Int.negSucc 39219, Int.ofNat 42767, Int.ofNat 7430,
    Int.negSucc 16488, Int.ofNat 752, Int.ofNat 4922, Int.negSucc 1383, Int.negSucc 996, Int.ofNat 793, Int.negSucc 167, Int.negSucc 216
],
  [
    Int.negSucc 1543897, Int.ofNat 2610350, Int.negSucc 2987038, Int.ofNat 2355684, Int.negSucc 2658971, Int.ofNat 1812792, Int.negSucc 2036229, Int.ofNat 944705,
    Int.negSucc 1048260, Int.negSucc 227810, Int.ofNat 303445, Int.negSucc 1542066, Int.ofNat 1833952, Int.negSucc 2629134, Int.ofNat 3071337, Int.negSucc 2959037,
    Int.ofNat 3293724, Int.negSucc 2096436, Int.ofNat 1903754, Int.negSucc 155919, Int.negSucc 804374, Int.ofNat 1851792, Int.negSucc 3038173, Int.ofNat 2367917,
    Int.negSucc 2392614, Int.ofNat 633103, Int.ofNat 1135802, Int.negSucc 1855828, Int.ofNat 3206516, Int.negSucc 1975263, Int.ofNat 120973, Int.ofNat 1051188,
    Int.negSucc 3114525, Int.ofNat 2427792, Int.ofNat 265465, Int.negSucc 1427243, Int.ofNat 2542728, Int.negSucc 2015331, Int.negSucc 1873329, Int.ofNat 3321485,
    Int.ofNat 81405, Int.negSucc 2328939, Int.ofNat 703982, Int.ofNat 987428, Int.negSucc 583896, Int.negSucc 254170, Int.ofNat 274961, Int.ofNat 22962,
    Int.negSucc 89974, Int.ofNat 12468, Int.ofNat 21644, Int.negSucc 7886, Int.negSucc 3472, Int.ofNat 2939, Int.negSucc 336, Int.negSucc 665
],
  [
    Int.ofNat 2355504, Int.negSucc 2993813, Int.ofNat 4704764, Int.negSucc 2863282, Int.ofNat 4645581, Int.negSucc 2579776, Int.ofNat 4412330, Int.negSucc 2120825,
    Int.ofNat 3821823, Int.negSucc 1498105, Int.ofNat 2686001, Int.negSucc 785320, Int.ofNat 941972, Int.negSucc 104681, Int.negSucc 1135230, Int.ofNat 441747,
    Int.negSucc 2759254, Int.ofNat 828866, Int.negSucc 2821805, Int.ofNat 1026062, Int.negSucc 816735, Int.ofNat 795100, Int.ofNat 1868917, Int.negSucc 138995,
    Int.ofNat 2209492, Int.negSucc 1106648, Int.negSucc 842892, Int.negSucc 282182, Int.negSucc 2929027, Int.ofNat 1911310, Int.ofNat 316270, Int.ofNat 501103,
    Int.ofNat 3294858, Int.negSucc 3651517, Int.negSucc 750186, Int.ofNat 933727, Int.negSucc 2626613, Int.ofNat 4676995, Int.ofNat 1765171, Int.negSucc 6672145,
    Int.ofNat 768238, Int.ofNat 4708412, Int.negSucc 1792984, Int.negSucc 2065334, Int.ofNat 1351072, Int.ofNat 557744, Int.negSucc 638139, Int.negSucc 56870,
    Int.ofNat 215466, Int.negSucc 27074, Int.negSucc 54649, Int.ofNat 19142, Int.ofNat 9361, Int.negSucc 7938, Int.ofNat 1177, Int.ofNat 1905
],
  [
    Int.negSucc 284116, Int.ofNat 68084, Int.negSucc 614078, Int.ofNat 136837, Int.negSucc 746454, Int.ofNat 280167, Int.negSucc 945199, Int.ofNat 504540,
    Int.negSucc 1164768, Int.ofNat 801955, Int.negSucc 1322797, Int.ofNat 1121476, Int.negSucc 1302620, Int.ofNat 1333920, Int.negSucc 994907, Int.ofNat 1227781,
    Int.negSucc 389962, Int.ofNat 612841, Int.ofNat 322473, Int.negSucc 423732, Int.ofNat 777328, Int.negSucc 1273838, Int.ofNat 692861, Int.negSucc 1071984,
    Int.ofNat 197267, Int.ofNat 220638, Int.negSucc 239887, Int.ofNat 1053595, Int.negSucc 331218, Int.ofNat 113967, Int.negSucc 149641, Int.negSucc 767743,
    Int.ofNat 154621, Int.ofNat 389788, Int.ofNat 140340, Int.ofNat 333353, Int.negSucc 149866, Int.negSucc 1026631, Int.ofNat 233271, Int.ofNat 1195926,
    Int.negSucc 418308, Int.negSucc 831040, Int.ofNat 438494, Int.ofNat 372479, Int.negSucc 291935, Int.negSucc 102728, Int.ofNat 135496, Int.ofNat 9843,
    Int.negSucc 46470, Int.ofNat 6054, Int.ofNat 12185, Int.negSucc 4319, Int.negSucc 2162, Int.ofNat 1892, Int.negSucc 328, Int.negSucc 467
],
  [
    Int.ofNat 632310, Int.negSucc 518893, Int.ofNat 1305325, Int.negSucc 557925, Int.ofNat 1416277, Int.negSucc 638266, Int.ofNat 1559713, Int.negSucc 763734,
    Int.ofNat 1664807, Int.negSucc 931891, Int.ofNat 1626466, Int.negSucc 1112590, Int.ofNat 1328725, Int.negSucc 1212126, Int.ofNat 717512, Int.negSucc 1054622,
    Int.negSucc 86868, Int.negSucc 462328, Int.negSucc 730888, Int.ofNat 498719, Int.negSucc 804922, Int.ofNat 1253538, Int.negSucc 294168, Int.ofNat 964368,
    Int.ofNat 175451, Int.negSucc 332997, Int.ofNat 25909, Int.negSucc 969590, Int.negSucc 221421, Int.ofNat 192369, Int.ofNat 233766, Int.ofNat 735989,
    Int.ofNat 467501, Int.negSucc 962604, Int.negSucc 305791, Int.negSucc 103107, Int.negSucc 346213, Int.ofNat 1712770, Int.ofNat 165908, Int.negSucc 2253553,
    Int.ofNat 457699, Int.ofNat 1599271, Int.negSucc 686034, Int.negSucc 717524, Int.ofNat 494812, Int.ofNat 199687, Int.negSucc 234383, Int.negSucc 21877,
    Int.ofNat 80476, Int.negSucc 9519, Int.negSucc 20948, Int.ofNat 7183, Int.ofNat 3696, Int.negSucc 3130, Int.ofNat 508, Int.ofNat 770
],
  [
    Int.ofNat 1324656, Int.negSucc 2406962, Int.ofNat 2535463, Int.negSucc 2137994, Int.ofNat 2171926, Int.negSucc 1566373, Int.ofNat 1504075, Int.negSucc 655343,
    Int.ofNat 484994, Int.ofNat 571011, Int.negSucc 849142, Int.ofNat 1936776, Int.negSucc 2275570, Int.ofNat 3039559, Int.negSucc 3305029, Int.ofNat 3292681,
    Int.negSucc 3255051, Int.ofNat 2210791, Int.negSucc 1643866, Int.negSucc 54437, Int.ofNat 1097257, Int.negSucc 2290838, Int.ofNat 3159904, Int.negSucc 2672091,
    Int.ofNat 2330845, Int.negSucc 483495, Int.negSucc 1189552, Int.ofNat 2201164, Int.negSucc 3172421, Int.ofNat 1899418, Int.negSucc 160085, Int.negSucc 1327006,
    Int.ofNat 3021438, Int.negSucc 2124488, Int.negSucc 211022, Int.ofNat 1498840, Int.negSucc 2475199, Int.ofNat 1472146, Int.ofNat 1893272, Int.negSucc 2651558,
    Int.negSucc 269668, Int.ofNat 1869651, Int.negSucc 476254, Int.negSucc 787722, Int.ofNat 429908, Int.ofNat 201493, Int.negSucc 204291, Int.negSucc 18785,
    Int.ofNat 66218, Int.negSucc 9039, Int.negSucc 15581, Int.ofNat 5650, Int.ofNat 2430, Int.negSucc 2010, Int.ofNat 184, Int.ofNat 441
],
  [
    Int.negSucc 2674733, Int.ofNat 3457933, Int.negSucc 5332262, Int.ofNat 3290572, Int.negSucc 5234762, Int.ofNat 2928659, Int.negSucc 4920551, Int.ofNat 2345091,
    Int.negSucc 4186580, Int.ofNat 1555987, Int.negSucc 2832113, Int.ofNat 659267, Int.negSucc 809407, Int.negSucc 173796, Int.ofNat 1537773, Int.negSucc 778534,
    Int.ofNat 3292401, Int.negSucc 1086738, Int.ofNat 3206354, Int.negSucc 1086632, Int.ofNat 771367, Int.negSucc 637948, Int.negSucc 2333761, Int.ofNat 392305,
    Int.negSucc 2612553, Int.ofNat 1226816, Int.ofNat 1047151, Int.ofNat 89523, Int.ofNat 3492269, Int.negSucc 2244766, Int.negSucc 346870, Int.negSucc 404552,
    Int.negSucc 3886028, Int.ofNat 4167164, Int.ofNat 856333, Int.negSucc 1170920, Int.ofNat 3103078, Int.negSucc 5223031, Int.negSucc 2127772, Int.ofNat 7523016,
    Int.negSucc 790605, Int.negSucc 5316741, Int.ofNat 1989436, Int.ofNat 2332603, Int.negSucc 1510717, Int.negSucc 630439, Int.ofNat 714770, Int.ofNat 64942,
    Int.negSucc 241351, Int.ofNat 30082, Int.ofNat 61169, Int.negSucc 21365, Int.negSucc 10472, Int.ofNat 8852, Int.negSucc 1302, Int.negSucc 2124
],
  [
    Int.ofNat 138305, Int.ofNat 255039, Int.ofNat 345017, Int.ofNat 137741, Int.ofNat 547454, Int.negSucc 108086, Int.ofNat 868645, Int.negSucc 494554,
    Int.ofNat 1263289, Int.negSucc 1008226, Int.ofNat 1632337, Int.negSucc 1564764, Int.ofNat 1811129, Int.negSucc 1958533, Int.ofNat 1605312, Int.negSucc 1865072,
    Int.ofNat 906208, Int.negSucc 1001206, Int.negSucc 139141, Int.ofNat 506716, Int.negSucc 1052340, Int.ofNat 1788251, Int.negSucc 1249976, Int.ofNat 1598951,
    Int.negSucc 556702, Int.negSucc 196164, Int.ofNat 459122, Int.negSucc 1524355, Int.ofNat 844554, Int.negSucc 397139, Int.ofNat 180314, Int.ofNat 1076160,
    Int.negSucc 629373, Int.negSucc 135606, Int.negSucc 113738, Int.negSucc 607170, Int.ofNat 540849, Int.ofNat 952018, Int.negSucc 562370, Int.negSucc 958520,
    Int.ofNat 528200, Int.ofNat 656257, Int.negSucc 432170, Int.negSucc 299125, Int.ofNat 268074, Int.ofNat 83716, Int.negSucc 122927, Int.negSucc 7483,
    Int.ofNat 42533, Int.negSucc 5708, Int.negSucc 11368, Int.ofNat 4069, Int.ofNat 2056, Int.negSucc 1832, Int.ofNat 342, Int.ofNat 458
]
]

private def cd_HH_l2a_c6_snd_p4 : List (List Int) := [
  [
    Int.ofNat 167452, Int.negSucc 438878, Int.ofNat 298059, Int.negSucc 363119, Int.ofNat 184840, Int.negSucc 203387, Int.negSucc 9122, Int.ofNat 48939,
    Int.negSucc 278718, Int.ofNat 385356, Int.negSucc 590935, Int.ofNat 753316, Int.negSucc 865149, Int.ofNat 1030966, Int.negSucc 970056, Int.ofNat 1035685,
    Int.negSucc 766637, Int.ofNat 615070, Int.negSucc 217697, Int.negSucc 166177, Int.ofNat 475962, Int.negSucc 869992, Int.ofNat 860574, Int.negSucc 864418,
    Int.ofNat 527153, Int.negSucc 9648, Int.negSucc 332800, Int.ofNat 782018, Int.negSucc 757051, Int.ofNat 410879, Int.negSucc 63578, Int.negSucc 519606,
    Int.ofNat 681008, Int.negSucc 310256, Int.negSucc 17448, Int.ofNat 419186, Int.negSucc 563592, Int.negSucc 14651, Int.ofNat 483895, Int.negSucc 189759,
    Int.negSucc 200098, Int.ofNat 143944, Int.ofNat 41968, Int.negSucc 56898, Int.negSucc 1178, Int.ofNat 13718, Int.negSucc 1342, Int.negSucc 1928,
    Int.negSucc 112, Int.ofNat 197, Int.ofNat 342, Int.negSucc 164, Int.negSucc 117, Int.ofNat 146, Int.negSucc 59, Int.negSucc 45
],
  [
    Int.negSucc 1061456, Int.ofNat 1846936, Int.negSucc 2043355, Int.ofNat 1651265, Int.negSucc 1786952, Int.ofNat 1235294, Int.negSucc 1308409, Int.ofNat 572498,
    Int.negSucc 564022, Int.negSucc 318900, Int.ofNat 432444, Int.negSucc 1310945, Int.ofNat 1529836, Int.negSucc 2115186, Int.ofNat 2370896, Int.negSucc 2317112,
    Int.ofNat 2432445, Int.negSucc 1579538, Int.ofNat 1311147, Int.negSucc 10659, Int.negSucc 723040, Int.ofNat 1556022, Int.negSucc 2322986, Int.ofNat 1867103,
    Int.negSucc 1758222, Int.ofNat 393177, Int.ofNat 892531, Int.negSucc 1524142, Int.ofNat 2400591, Int.negSucc 1437014, Int.ofNat 82746, Int.ofNat 902918,
    Int.negSucc 2323500, Int.ofNat 1707188, Int.ofNat 204671, Int.negSucc 1110771, Int.ofNat 1898062, Int.negSucc 1317902, Int.negSucc 1446792, Int.ofNat 2274630,
    Int.ofNat 150695, Int.negSucc 1608085, Int.ofNat 440968, Int.ofNat 684521, Int.negSucc 384409, Int.negSucc 177825, Int.ofNat 182993, Int.ofNat 17333,
    Int.negSucc 59996, Int.ofNat 7877, Int.ofNat 14405, Int.negSucc 5138, Int.negSucc 2308, Int.ofNat 1911, Int.negSucc 204, Int.negSucc 431
],
  [
    Int.ofNat 2789389, Int.negSucc 3532097, Int.ofNat 5571307, Int.negSucc 3375301, Int.ofNat 5500956, Int.negSucc 3035520, Int.ofNat 5224136, Int.negSucc 2487243,
    Int.ofNat 4523695, Int.negSucc 1746525, Int.ofNat 3176759, Int.negSucc 904080, Int.ofNat 1109107, Int.negSucc 108149, Int.negSucc 1352039, Int.ofNat 519763,
    Int.negSucc 3272001, Int.ofNat 956021, Int.negSucc 3334484, Int.ofNat 1177900, Int.negSucc 942517, Int.ofNat 916105, Int.ofNat 2244601, Int.negSucc 158528,
    Int.ofNat 2621226, Int.negSucc 1278674, Int.negSucc 1042047, Int.negSucc 307440, Int.negSucc 3513468, Int.ofNat 2259303, Int.ofNat 409039, Int.ofNat 561465,
    Int.ofNat 3966598, Int.negSucc 4346328, Int.negSucc 931688, Int.ofNat 1144764, Int.negSucc 3160491, Int.ofNat 5566201, Int.ofNat 2163548, Int.negSucc 7980881,
    Int.ofNat 876627, Int.ofNat 5647064, Int.negSucc 2125314, Int.negSucc 2483449, Int.ofNat 1610972, Int.ofNat 673549, Int.negSucc 762976, Int.negSucc 70206,
    Int.ofNat 258112, Int.negSucc 31856, Int.negSucc 65591, Int.ofNat 22828, Int.ofNat 11264, Int.negSucc 9510, Int.ofNat 1410, Int.ofNat 2288
],
  [
    Int.ofNat 569829, Int.negSucc 1612291, Int.ofNat 998926, Int.negSucc 1330169, Int.ofNat 567815, Int.negSucc 734623, Int.negSucc 166274, Int.ofNat 208270,
    Int.negSucc 1177424, Int.ofNat 1469678, Int.negSucc 2332657, Int.ofNat 2856164, Int.negSucc 3321428, Int.ofNat 3911185, Int.negSucc 3652572, Int.ofNat 3941398,
    Int.negSucc 2826225, Int.ofNat 2357021, Int.negSucc 744769, Int.negSucc 612831, Int.ofNat 1808208, Int.negSucc 3305847, Int.ofNat 3169906, Int.negSucc 3296265,
    Int.ofNat 1919609, Int.negSucc 39155, Int.negSucc 1182997, Int.ofNat 2954874, Int.negSucc 2715518, Int.ofNat 1499054, Int.negSucc 291455, Int.negSucc 1961823,
    Int.ofNat 2388397, Int.negSucc 1017252, Int.ofNat 10265, Int.ofNat 1521305, Int.negSucc 1985141, Int.negSucc 272839, Int.ofNat 1690733, Int.negSucc 373269,
    Int.negSucc 754017, Int.ofNat 286580, Int.ofNat 230746, Int.negSucc 95444, Int.negSucc 68312, Int.ofNat 16442, Int.ofNat 27224, Int.negSucc 2023,
    Int.negSucc 11851, Int.ofNat 1551, Int.ofNat 4328, Int.negSucc 1521, Int.negSucc 995, Int.ofNat 976, Int.negSucc 287, Int.negSucc 278
],
  [
    Int.negSucc 3254103, Int.ofNat 4321795, Int.negSucc 6464582, Int.ofNat 4072743, Int.negSucc 6277920, Int.ofNat 3538185, Int.negSucc 5784576, Int.ofNat 2682849,
    Int.negSucc 4748262, Int.ofNat 1535291, Int.negSucc 2953072, Int.ofNat 250446, Int.negSucc 394056, Int.negSucc 886474, Int.ofNat 2438346, Int.negSucc 1565063,
    Int.ofNat 4369971, Int.negSucc 1620193, Int.ofNat 3900101, Int.negSucc 1104266, Int.ofNat 561117, Int.negSucc 152932, Int.negSucc 3352027, Int.ofNat 997701,
    Int.negSucc 3420065, Int.ofNat 1391722, Int.ofNat 1525425, Int.negSucc 439134, Int.ofNat 4676830, Int.negSucc 2896830, Int.negSucc 431665, Int.negSucc 89024,
    Int.negSucc 5129390, Int.ofNat 5146689, Int.ofNat 1099485, Int.negSucc 1715965, Int.ofNat 4105242, Int.negSucc 6196189, Int.negSucc 2948045, Int.ofNat 9130599,
    Int.negSucc 743900, Int.negSucc 6486430, Int.ofNat 2321099, Int.ofNat 2853439, Int.negSucc 1799362, Int.negSucc 775433, Int.ofNat 856330, Int.ofNat 82983,
    Int.negSucc 289694, Int.ofNat 34939, Int.ofNat 73452, Int.negSucc 25359, Int.negSucc 12590, Int.ofNat 10538, Int.negSucc 1527, Int.negSucc 2531
],
  [
    Int.ofNat 90791, Int.ofNat 583040, Int.ofNat 289647, Int.ofNat 394356, Int.ofNat 611565, Int.negSucc 2463, Int.ofNat 1129531, Int.negSucc 629254,
    Int.ofNat 1781588, Int.negSucc 1467344, Int.ofNat 2421336, Int.negSucc 2384708, Int.ofNat 2792857, Int.negSucc 3055767, Int.ofNat 2577282, Int.negSucc 2964856,
    Int.ofNat 1566560, Int.negSucc 1656181, Int.negSucc 60546, Int.ofNat 691531, Int.negSucc 1579781, Int.ofNat 2737649, Int.negSucc 2021922, Int.ofNat 2532093,
    Int.negSucc 983968, Int.negSucc 207868, Int.ofNat 707719, Int.negSucc 2348388, Int.ofNat 1419621, Int.negSucc 729304, Int.ofNat 312235, Int.ofNat 1625960,
    Int.negSucc 1073455, Int.negSucc 54624, Int.negSucc 196902, Int.negSucc 953622, Int.ofNat 919558, Int.ofNat 1295796, Int.negSucc 879397, Int.negSucc 1270862,
    Int.ofNat 748375, Int.ofNat 884357, Int.negSucc 590631, Int.negSucc 413804, Int.ofNat 366773, Int.ofNat 120105, Int.negSucc 170113, Int.negSucc 12576,
    Int.ofNat 59688, Int.negSucc 7321, Int.negSucc 16212, Int.ofNat 5624, Int.ofNat 2985, Int.negSucc 2617, Int.ofNat 499, Int.ofNat 664
],
  [
    Int.ofNat 2125071, Int.negSucc 2903198, Int.ofNat 4207120, Int.negSucc 2712581, Int.ofNat 4041669, Int.negSucc 2305171, Int.ofNat 3648504, Int.negSucc 1655889,
    Int.ofNat 2880374, Int.negSucc 787958, Int.ofNat 1614603, Int.ofNat 176269, Int.negSucc 118021, Int.ofNat 1003099, Int.negSucc 1951703, Int.ofNat 1419586,
    Int.negSucc 3084154, Int.ofNat 1262090, Int.negSucc 2549154, Int.ofNat 600659, Int.negSucc 137116, Int.negSucc 286303, Int.ofNat 2500380, Int.negSucc 987698,
    Int.ofNat 2384385, Int.negSucc 859900, Int.negSucc 1134691, Int.ofNat 624247, Int.negSucc 3303683, Int.ofNat 1998803, Int.ofNat 270968, Int.negSucc 184455,
    Int.ofNat 3572128, Int.negSucc 3396834, Int.negSucc 733109, Int.ofNat 1287550, Int.negSucc 2865344, Int.ofNat 3927831, Int.ofNat 2117756, Int.negSucc 5904504,
    Int.ofNat 362128, Int.ofNat 4209029, Int.negSucc 1450023, Int.negSucc 1853433, Int.ofNat 1144035, Int.ofNat 504989, Int.negSucc 546726, Int.negSucc 55291,
    Int.ofNat 185072, Int.negSucc 21838, Int.negSucc 46884, Int.ofNat 16064, Int.ofNat 8032, Int.negSucc 6674, Int.ofNat 951, Int.ofNat 1602
],
  [
    Int.negSucc 279125, Int.negSucc 17892, Int.negSucc 613468, Int.ofNat 64898, Int.negSucc 773911, Int.ofNat 238633, Int.negSucc 1018251, Int.ofNat 513266,
    Int.negSucc 1296087, Int.ofNat 882101, Int.negSucc 1512853, Int.ofNat 1286967, Int.negSucc 1530082, Int.ofNat 1574572, Int.negSucc 1211385, Int.ofNat 1489168,
    Int.negSucc 530274, Int.ofNat 793024, Int.ofNat 307096, Int.negSucc 429134, Int.ofNat 877368, Int.negSucc 1471361, Int.ofNat 831201, Int.negSucc 1296682,
    Int.ofNat 281412, Int.ofNat 193803, Int.negSucc 247593, Int.ofNat 1219209, Int.negSucc 402838, Int.ofNat 186763, Int.negSucc 217363, Int.negSucc 865964,
    Int.ofNat 172810, Int.ofNat 412625, Int.ofNat 208241, Int.ofNat 370512, Int.negSucc 171953, Int.negSucc 1161893, Int.ofNat 222068, Int.ofNat 1387234,
    Int.negSucc 439577, Int.negSucc 982904, Int.ofNat 487021, Int.ofNat 448914, Int.negSucc 333369, Int.negSucc 127572, Int.ofNat 157308, Int.ofNat 14265,
    Int.negSucc 54617, Int.ofNat 6359, Int.ofNat 14492, Int.negSucc 4943, Int.negSucc 2609, Int.ofNat 2228, Int.negSucc 387, Int.negSucc 556
]
]

private def cd_HH_l2a_c6_snd_p5 : List (List Int) := [
  [
    Int.negSucc 980142, Int.ofNat 1374144, Int.negSucc 1934549, Int.ofNat 1275248, Int.negSucc 1840594, Int.ofNat 1064366, Int.negSucc 1630543, Int.ofNat 728930,
    Int.negSucc 1239411, Int.ofNat 281162, Int.negSucc 618131, Int.negSucc 214464, Int.ofNat 205288, Int.negSucc 631501, Int.ofNat 1043938, Int.negSucc 815743,
    Int.ofNat 1514126, Int.negSucc 668235, Int.ofNat 1176793, Int.negSucc 233786, Int.negSucc 25973, Int.ofNat 284255, Int.negSucc 1273415, Int.ofNat 591847,
    Int.negSucc 1158646, Int.ofNat 380851, Int.ofNat 572813, Int.negSucc 420362, Int.ofNat 1616297, Int.negSucc 964508, Int.negSucc 116073, Int.ofNat 179029,
    Int.negSucc 1726339, Int.ofNat 1575979, Int.ofNat 338244, Int.negSucc 655831, Int.ofNat 1387490, Int.negSucc 1756838, Int.negSucc 1043696, Int.ofNat 2685096,
    Int.negSucc 120948, Int.negSucc 1918255, Int.ofNat 640882, Int.ofNat 844698, Int.negSucc 512900, Int.negSucc 230337, Int.ofNat 245808, Int.ofNat 25547,
    Int.negSucc 83198, Int.ofNat 9687, Int.ofNat 21044, Int.negSucc 7177, Int.negSucc 3600, Int.ofNat 2976, Int.negSucc 417, Int.negSucc 713
],
  [
    Int.ofNat 190369, Int.negSucc 89943, Int.ofNat 401936, Int.negSucc 116344, Int.ofNat 462069, Int.negSucc 171730, Int.ofNat 548530, Int.negSucc 259749,
    Int.ofNat 635185, Int.negSucc 379363, Int.ofNat 678575, Int.negSucc 512353, Int.ofNat 622787, Int.negSucc 605350, Int.ofNat 425293, Int.negSucc 563078,
    Int.ofNat 105381, Int.negSucc 291143, Int.negSucc 215594, Int.ofNat 183370, Int.negSucc 356355, Int.ofNat 584844, Int.negSucc 239008, Int.ofNat 499861,
    Int.negSucc 26873, Int.negSucc 98881, Int.ofNat 44210, Int.negSucc 468790, Int.ofNat 27952, Int.negSucc 5330, Int.ofNat 111605, Int.ofNat 338091,
    Int.ofNat 83825, Int.negSucc 302294, Int.negSucc 128056, Int.negSucc 91728, Int.negSucc 52767, Int.ofNat 632869, Int.ofNat 12813, Int.negSucc 816496,
    Int.ofNat 182257, Int.ofNat 584579, Int.negSucc 254327, Int.negSucc 266213, Int.ofNat 183068, Int.ofNat 75683, Int.negSucc 87371, Int.negSucc 8917,
    Int.ofNat 30308, Int.negSucc 3343, Int.negSucc 7991, Int.ofNat 2679, Int.ofNat 1431, Int.negSucc 1200, Int.ofNat 200, Int.ofNat 298
],
  [
    Int.ofNat 351241, Int.negSucc 506666, Int.ofNat 691235, Int.negSucc 467788, Int.ofNat 651509, Int.negSucc 384931, Int.ofNat 566416, Int.negSucc 253086,
    Int.ofNat 413738, Int.negSucc 76821, Int.ofNat 178543, Int.ofNat 118503, Int.negSucc 124375, Int.ofNat 281687, Int.negSucc 422014, Int.ofNat 347846,
    Int.negSucc 572814, Int.ofNat 272581, Int.negSucc 422525, Int.ofNat 74293, Int.ofNat 36421, Int.negSucc 150254, Int.ofNat 492307, Int.negSucc 259356,
    Int.ofNat 433805, Int.negSucc 135244, Int.negSucc 215854, Int.ofNat 192146, Int.negSucc 603367, Int.ofNat 360012, Int.ofNat 33954, Int.negSucc 92129,
    Int.ofNat 635287, Int.negSucc 563496, Int.negSucc 115263, Int.ofNat 250788, Int.negSucc 511778, Int.ofNat 605031, Int.ofNat 386323, Int.negSucc 935744,
    Int.ofNat 31710, Int.ofNat 668160, Int.negSucc 219149, Int.negSucc 293431, Int.ofNat 176775, Int.ofNat 79722, Int.negSucc 84709, Int.negSucc 8773,
    Int.ofNat 28605, Int.negSucc 3356, Int.negSucc 7208, Int.ofNat 2465, Int.ofNat 1227, Int.negSucc 1014, Int.ofNat 139, Int.ofNat 242
],
  [
    Int.negSucc 82598, Int.ofNat 55186, Int.negSucc 171681, Int.ofNat 61581, Int.negSucc 189645, Int.ofNat 75022, Int.negSucc 213927, Int.ofNat 96625,
    Int.negSucc 234535, Int.ofNat 126631, Int.negSucc 236060, Int.ofNat 160834, Int.negSucc 200597, Int.ofNat 184679, Int.negSucc 118082, Int.ofNat 169896,
    Int.negSucc 3221, Int.ofNat 86395, Int.ofNat 94285, Int.negSucc 59774, Int.ofNat 113573, Int.negSucc 183550, Int.ofNat 48094, Int.negSucc 153788,
    Int.negSucc 15869, Int.ofNat 35944, Int.ofNat 3463, Int.ofNat 142356, Int.ofNat 30814, Int.negSucc 17697, Int.negSucc 43994, Int.negSucc 103606,
    Int.negSucc 72827, Int.ofNat 135814, Int.ofNat 55305, Int.ofNat 11427, Int.ofNat 53406, Int.negSucc 249846, Int.negSucc 36141, Int.ofNat 336959,
    Int.negSucc 58200, Int.negSucc 243057, Int.ofNat 97704, Int.ofNat 110773, Int.negSucc 72707, Int.negSucc 31605, Int.ofNat 34995, Int.ofNat 3870,
    Int.negSucc 12153, Int.ofNat 1278, Int.ofNat 3198, Int.negSucc 1056, Int.negSucc 572, Int.ofNat 473, Int.negSucc 77, Int.negSucc 117
],
  [
    Int.negSucc 103906, Int.ofNat 154840, Int.negSucc 203919, Int.ofNat 142529, Int.negSucc 190478, Int.ofNat 116257, Int.negSucc 162583, Int.ofNat 74327,
    Int.negSucc 113987, Int.ofNat 17992, Int.negSucc 41043, Int.negSucc 44846, Int.ofNat 50540, Int.negSucc 97636, Int.ofNat 137586, Int.negSucc 118539,
    Int.ofNat 177363, Int.negSucc 91521, Int.ofNat 125466, Int.negSucc 21787, Int.negSucc 16733, Int.ofNat 56206, Int.negSucc 153310, Int.ofNat 90169,
    Int.negSucc 132842, Int.ofNat 41604, Int.ofNat 63882, Int.negSucc 66626, Int.ofNat 181821, Int.negSucc 110455, Int.negSucc 5782, Int.ofNat 33082,
    Int.negSucc 187882, Int.ofNat 164385, Int.ofNat 29673, Int.negSucc 76059, Int.ofNat 151822, Int.negSucc 169613, Int.negSucc 112837, Int.ofNat 263420,
    Int.negSucc 8090, Int.negSucc 187149, Int.ofNat 61506, Int.ofNat 81585, Int.negSucc 49458, Int.negSucc 21912, Int.ofNat 23577, Int.ofNat 2305,
    Int.negSucc 7913, Int.ofNat 969, Int.ofNat 1978, Int.negSucc 686, Int.negSucc 333, Int.ofNat 277, Int.negSucc 37, Int.negSucc 65
],
  [
    Int.ofNat 27234, Int.negSucc 21330, Int.ofNat 56099, Int.negSucc 22511, Int.ofNat 60503, Int.negSucc 24995, Int.ofNat 66040, Int.negSucc 29058,
    Int.ofNat 69668, Int.negSucc 34889, Int.ofNat 66959, Int.negSucc 41769, Int.ofNat 53196, Int.negSucc 46477, Int.ofNat 26616, Int.negSucc 42126,
    Int.negSucc 6783, Int.negSucc 20868, Int.negSucc 31222, Int.ofNat 16275, Int.negSucc 29955, Int.ofNat 47612, Int.negSucc 5768, Int.ofNat 38925,
    Int.ofNat 10250, Int.negSucc 10736, Int.negSucc 5055, Int.negSucc 35740, Int.negSucc 17755, Int.ofNat 9520, Int.ofNat 13474, Int.ofNat 26312,
    Int.ofNat 30265, Int.negSucc 45377, Int.negSucc 17908, Int.ofNat 1266, Int.negSucc 22875, Int.ofNat 77404, Int.ofNat 17102, Int.negSucc 107141,
    Int.ofNat 15469, Int.ofNat 77568, Int.negSucc 29781, Int.negSucc 35344, Int.ofNat 22606, Int.ofNat 10094, Int.negSucc 10930, Int.negSucc 1257,
    Int.ofNat 3796, Int.negSucc 389, Int.negSucc 997, Int.ofNat 327, Int.ofNat 178, Int.negSucc 146, Int.ofNat 23, Int.ofNat 36
],
  [
    Int.ofNat 26514, Int.negSucc 40889, Int.ofNat 51909, Int.negSucc 37613, Int.ofNat 48109, Int.negSucc 30602, Int.ofNat 40398, Int.negSucc 19353,
    Int.ofNat 27261, Int.negSucc 4119, Int.ofNat 7946, Int.ofNat 13062, Int.negSucc 15796, Int.ofNat 27728, Int.negSucc 37733, Int.ofNat 33736,
    Int.negSucc 46853, Int.ofNat 26237, Int.negSucc 32199, Int.ofNat 6243, Int.ofNat 5106, Int.negSucc 16417, Int.ofNat 40121, Int.negSucc 26050,
    Int.ofNat 34703, Int.negSucc 11546, Int.negSucc 15442, Int.ofNat 18625, Int.negSucc 46136, Int.ofNat 29050, Int.negSucc 97, Int.negSucc 9136,
    Int.ofNat 46557, Int.negSucc 40876, Int.negSucc 5777, Int.ofNat 19070, Int.negSucc 37770, Int.ofNat 40496, Int.ofNat 27032, Int.negSucc 62518,
    Int.ofNat 2366, Int.ofNat 43938, Int.negSucc 14856, Int.negSucc 18896, Int.ofNat 11742, Int.ofNat 4962, Int.negSucc 5532, Int.negSucc 470,
    Int.ofNat 1836, Int.negSucc 244, Int.negSucc 453, Int.ofNat 162, Int.ofNat 75, Int.negSucc 63, Int.ofNat 8, Int.ofNat 14
],
  [
    Int.negSucc 7494, Int.ofNat 6677, Int.negSucc 15330, Int.ofNat 6826, Int.negSucc 16219, Int.ofNat 7134, Int.negSucc 17219, Int.ofNat 7647,
    Int.negSucc 17553, Int.ofNat 8418, Int.negSucc 16144, Int.ofNat 9360, Int.negSucc 11947, Int.ofNat 9888, Int.negSucc 4795, Int.ofNat 8619,
    Int.ofNat 3458, Int.ofNat 3891, Int.ofNat 8652, Int.negSucc 4095, Int.ofNat 6876, Int.negSucc 10605, Int.negSucc 219, Int.negSucc 8172,
    Int.negSucc 3786, Int.ofNat 2988, Int.ofNat 1809, Int.ofNat 7709, Int.ofNat 6012, Int.negSucc 3390, Int.negSucc 3190, Int.negSucc 5849,
    Int.negSucc 8989, Int.ofNat 12330, Int.ofNat 4470, Int.negSucc 1062, Int.ofNat 6896, Int.negSucc 19876, Int.negSucc 5119, Int.ofNat 27782,
    Int.negSucc 3738, Int.negSucc 20067, Int.ofNat 7619, Int.ofNat 9101, Int.negSucc 5804, Int.negSucc 2583, Int.ofNat 2801, Int.ofNat 316,
    Int.negSucc 969, Int.ofNat 101, Int.ofNat 253, Int.negSucc 83, Int.negSucc 45, Int.ofNat 37, Int.negSucc 5, Int.negSucc 9
]
]

private def cd_HH_l2a_c6_snd_p6 : List (List Int) := [
  [
    Int.negSucc 5984, Int.ofNat 9516, Int.negSucc 11694, Int.ofNat 8761, Int.negSucc 10772, Int.ofNat 7139, Int.negSucc 8930, Int.ofNat 4522,
    Int.negSucc 5841, Int.ofNat 946, Int.negSucc 1367, Int.negSucc 3136, Int.ofNat 4045, Int.negSucc 6688, Int.ofNat 8940, Int.negSucc 8227,
    Int.ofNat 10827, Int.negSucc 6507, Int.ofNat 7315, Int.negSucc 1654, Int.negSucc 1214, Int.ofNat 3976, Int.negSucc 9111, Int.ofNat 6422,
    Int.negSucc 7942, Int.ofNat 2870, Int.ofNat 3185, Int.negSucc 4392, Int.ofNat 10198, Int.negSucc 6708, Int.ofNat 407, Int.ofNat 2078,
    Int.negSucc 10031, Int.ofNat 8946, Int.ofNat 848, Int.negSucc 4113, Int.ofNat 8173, Int.negSucc 8537, Int.negSucc 5544, Int.ofNat 12996,
    Int.negSucc 691, Int.negSucc 8995, Int.ofNat 3191, Int.ofNat 3797, Int.negSucc 2454, Int.negSucc 965, Int.ofNat 1137, Int.ofNat 76,
    Int.negSucc 372, Int.ofNat 55, Int.ofNat 90, Int.negSucc 33, Int.negSucc 14, Int.ofNat 12, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 1836, Int.negSucc 1865, Int.ofNat 3731, Int.negSucc 1867, Int.ofNat 3873, Int.negSucc 1867, Int.ofNat 3998, Int.negSucc 1865,
    Int.ofNat 3927, Int.negSucc 1870, Int.ofNat 3433, Int.negSucc 1874, Int.ofNat 2319, Int.negSucc 1796, Int.ofNat 612, Int.negSucc 1413,
    Int.negSucc 1196, Int.negSucc 451, Int.negSucc 2145, Int.ofNat 1019, Int.negSucc 1435, Int.ofNat 2091, Int.ofNat 374, Int.ofNat 1399,
    Int.ofNat 1125, Int.negSucc 824, Int.negSucc 415, Int.negSucc 1470, Int.negSucc 1591, Int.ofNat 1009, Int.ofNat 569, Int.ofNat 1194,
    Int.ofNat 2157, Int.negSucc 2903, Int.negSucc 870, Int.ofNat 318, Int.negSucc 1675, Int.ofNat 4434, Int.ofNat 1142, Int.negSucc 6158,
    Int.ofNat 879, Int.ofNat 4402, Int.negSucc 1717, Int.negSucc 1973, Int.ofNat 1288, Int.ofNat 549, Int.negSucc 615, Int.negSucc 62,
    Int.ofNat 211, Int.negSucc 23, Int.negSucc 54, Int.ofNat 18, Int.ofNat 9, Int.negSucc 8, Int.ofNat 1, Int.ofNat 1
],
  [
    Int.ofNat 1194, Int.negSucc 1942, Int.ofNat 2331, Int.negSucc 1789, Int.ofNat 2137, Int.negSucc 1459, Int.ofNat 1753, Int.negSucc 924,
    Int.ofNat 1117, Int.negSucc 188, Int.ofNat 206, Int.ofNat 657, Int.negSucc 882, Int.ofNat 1403, Int.negSucc 1851, Int.ofNat 1737,
    Int.negSucc 2202, Int.ofNat 1387, Int.negSucc 1468, Int.ofNat 365, Int.ofNat 253, Int.negSucc 837, Int.ofNat 1831, Int.negSucc 1366,
    Int.ofNat 1604, Int.negSucc 612, Int.negSucc 593, Int.ofNat 908, Int.negSucc 2008, Int.ofNat 1364, Int.negSucc 138, Int.negSucc 419,
    Int.ofNat 1936, Int.negSucc 1747, Int.negSucc 101, Int.ofNat 794, Int.negSucc 1583, Int.ofNat 1616, Int.ofNat 1026, Int.negSucc 2432,
    Int.ofNat 160, Int.ofNat 1661, Int.negSucc 613, Int.negSucc 689, Int.ofNat 461, Int.ofNat 170, Int.negSucc 210, Int.negSucc 10,
    Int.ofNat 68, Int.negSucc 11, Int.negSucc 16, Int.ofNat 6, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 411, Int.ofNat 470, Int.negSucc 831, Int.ofNat 464, Int.negSucc 847, Int.ofNat 450, Int.negSucc 850, Int.ofNat 424,
    Int.negSucc 803, Int.ofNat 387, Int.negSucc 661, Int.ofNat 340, Int.negSucc 394, Int.ofNat 276, Int.negSucc 22, Int.ofNat 169,
    Int.ofNat 339, Int.negSucc 11, Int.ofNat 488, Int.negSucc 243, Int.ofNat 277, Int.negSucc 370, Int.negSucc 140, Int.negSucc 186,
    Int.negSucc 291, Int.ofNat 213, Int.ofNat 73, Int.ofNat 250, Int.ofNat 366, Int.negSucc 264, Int.negSucc 73, Int.negSucc 227,
    Int.negSucc 453, Int.ofNat 618, Int.ofNat 134, Int.negSucc 71, Int.ofNat 356, Int.negSucc 892, Int.negSucc 209, Int.ofNat 1218,
    Int.negSucc 199, Int.negSucc 856, Int.ofNat 352, Int.ofNat 376, Int.negSucc 257, Int.negSucc 101, Int.ofNat 120, Int.ofNat 10,
    Int.negSucc 40, Int.ofNat 5, Int.ofNat 10, Int.negSucc 3, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 206, Int.ofNat 340, Int.negSucc 402, Int.ofNat 313, Int.negSucc 367, Int.ofNat 253, Int.negSucc 297, Int.ofNat 157,
    Int.negSucc 183, Int.ofNat 25, Int.negSucc 22, Int.negSucc 126, Int.ofNat 168, Int.negSucc 260, Int.ofNat 335, Int.negSucc 318,
    Int.ofNat 390, Int.negSucc 251, Int.ofNat 254, Int.negSucc 60, Int.negSucc 51, Int.ofNat 159, Int.negSucc 327, Int.ofNat 251,
    Int.negSucc 283, Int.ofNat 106, Int.ofNat 104, Int.negSucc 169, Int.ofNat 354, Int.negSucc 240, Int.ofNat 27, Int.ofNat 80,
    Int.negSucc 339, Int.ofNat 301, Int.ofNat 14, Int.negSucc 141, Int.ofNat 277, Int.negSucc 272, Int.negSucc 179, Int.ofNat 411,
    Int.negSucc 25, Int.negSucc 280, Int.ofNat 103, Int.ofNat 115, Int.negSucc 77, Int.negSucc 28, Int.ofNat 35, Int.ofNat 1,
    Int.negSucc 11, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 82, Int.negSucc 102, Int.ofNat 166, Int.negSucc 99, Int.ofNat 167, Int.negSucc 94, Int.ofNat 163, Int.negSucc 85,
    Int.ofNat 149, Int.negSucc 72, Int.ofNat 116, Int.negSucc 55, Int.ofNat 59, Int.negSucc 35, Int.negSucc 13, Int.negSucc 11,
    Int.negSucc 79, Int.ofNat 18, Int.negSucc 99, Int.ofNat 50, Int.negSucc 48, Int.ofNat 58, Int.ofNat 38, Int.ofNat 17,
    Int.ofNat 64, Int.negSucc 46, Int.negSucc 13, Int.negSucc 37, Int.negSucc 76, Int.ofNat 59, Int.ofNat 7, Int.ofNat 38,
    Int.ofNat 88, Int.negSucc 120, Int.negSucc 18, Int.ofNat 15, Int.negSucc 70, Int.ofNat 165, Int.ofNat 37, Int.negSucc 222,
    Int.ofNat 39, Int.ofNat 154, Int.negSucc 66, Int.negSucc 66, Int.ofNat 47, Int.ofNat 17, Int.negSucc 21, Int.negSucc 1,
    Int.ofNat 7, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31, Int.negSucc 52, Int.ofNat 60, Int.negSucc 48, Int.ofNat 54, Int.negSucc 38, Int.ofNat 43, Int.negSucc 23,
    Int.ofNat 25, Int.negSucc 1, Int.negSucc 0, Int.ofNat 22, Int.negSucc 29, Int.ofNat 43, Int.negSucc 54, Int.ofNat 52,
    Int.negSucc 61, Int.ofNat 40, Int.negSucc 38, Int.ofNat 8, Int.ofNat 10, Int.negSucc 28, Int.ofNat 52, Int.negSucc 41,
    Int.ofNat 44, Int.negSucc 16, Int.negSucc 16, Int.ofNat 29, Int.negSucc 55, Int.ofNat 37, Int.negSucc 4, Int.negSucc 14,
    Int.ofNat 52, Int.negSucc 45, Int.negSucc 1, Int.ofNat 22, Int.negSucc 43, Int.ofNat 39, Int.ofNat 28, Int.negSucc 60,
    Int.ofNat 2, Int.ofNat 41, Int.negSucc 14, Int.negSucc 16, Int.ofNat 11, Int.ofNat 4, Int.negSucc 5, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14, Int.ofNat 18, Int.negSucc 29, Int.ofNat 18, Int.negSucc 29, Int.ofNat 16, Int.negSucc 27, Int.ofNat 14,
    Int.negSucc 24, Int.ofNat 11, Int.negSucc 18, Int.ofNat 7, Int.negSucc 8, Int.ofNat 3, Int.ofNat 4, Int.negSucc 0,
    Int.ofNat 15, Int.negSucc 4, Int.ofNat 17, Int.negSucc 8, Int.ofNat 7, Int.negSucc 8, Int.negSucc 8, Int.negSucc 0,
    Int.negSucc 12, Int.ofNat 8, Int.ofNat 2, Int.ofNat 4, Int.ofNat 14, Int.negSucc 11, Int.negSucc 0, Int.negSucc 5,
    Int.negSucc 16, Int.ofNat 21, Int.ofNat 2, Int.negSucc 3, Int.ofNat 13, Int.negSucc 27, Int.negSucc 7, Int.ofNat 37,
    Int.negSucc 6, Int.negSucc 26, Int.ofNat 11, Int.ofNat 11, Int.negSucc 7, Int.negSucc 2, Int.ofNat 3, Int.ofNat 0,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

def cd_HH_l2a_c6_snd_M : List (List Int) := cd_HH_l2a_c6_snd_p0 ++ cd_HH_l2a_c6_snd_p1 ++ cd_HH_l2a_c6_snd_p2 ++ cd_HH_l2a_c6_snd_p3 ++ cd_HH_l2a_c6_snd_p4 ++ cd_HH_l2a_c6_snd_p5 ++ cd_HH_l2a_c6_snd_p6
def cd_HH_l2a_c6_snd : List (List Int) × Nat := (cd_HH_l2a_c6_snd_M, 364519263194)

def cd_HH_l2a_c6 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l2a_c6_fst, cd_HH_l2a_c6_snd)
theorem cert_cd_HH_l2a_c6 :
    bTube2DPairEq (fBuildCdChunk false true 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      cd_HH_l2a_c6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
